; MIT License
;
; Copyright (c) 2026 Mohammad Bin Monjil and Sandip Ray
;
; Permission is hereby granted, free of charge, to any person obtaining a copy
; of this software and associated documentation files (the "Software"), to deal
; in the Software without restriction, including without limitation the rights
; to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
; copies of the Software, and to permit persons to whom the Software is
; furnished to do so, subject to the following conditions:
;
; The above copyright notice and this permission notice shall be included in all
; copies or substantial portions of the Software.
;
; THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
; IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
; FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
; AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
; LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
; OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
; SOFTWARE.

(in-package "ACL2")
(include-book "model")


(defun make-nop-input (input)
  (update input :ttype :nop))

(defun convert-to-spec-compatible-input (input st)
  ;; Convert any implementation-only input into a spec no-op.
  ;; Keep:
  ;;   :normal
  ;;   :receive only when the consumed msg is :normal
  ;; Convert to :nop:
  ;;   :start-checkpoint, :recover, :crash
  ;;   :receive when the consumed msg is :marker or :recovery
  (cond
   ((equal (ttype input) :normal)
    input)

   ((equal (ttype input) :receive)
    (let ((msg (current-msg-for-receive input st)))
      (if (equal (msg-type msg) :normal)
          input
        (make-nop-input input))))

   (t
    (make-nop-input input))))


(defun convert-to-spec-compatible-input-sequence (st inputs)
  ;; Convert each implementation input using the implementation
  ;; state immediately before that input executes.
  (declare
   (xargs :measure (acl2-count inputs)))

  (if (endp inputs)
      nil

    (let* ((input   (first inputs))
           (st-next (system-step st input)))

      (cons
       (convert-to-spec-compatible-input input st)

       (convert-to-spec-compatible-input-sequence
        st-next
        (rest inputs))))))

;; ------------------------------------------------------------------
;; High-level algorithm for compressed input generation
;;
;; Goal:
;;   Build compressed segments while preserving raw before-cut inputs
;;   for spec conversion in the correspondence theorem.
;;
;; Overall pipeline:
;;
;;   1. Run the implementation from the initial state to obtain the
;;      full execution trace.
;;
;;   2. Scan the input sequence to locate each recovery input.  For
;;      each recovery input, identify:
;;        - the checkpoint-start index of the snapshot that will be
;;          used for that recovery,
;;        - the recovery-start index itself, and
;;        - the snapshot id (sid) being recovered.
;;
;;   3. For each (checkpoint-start, recovery-start, sid) segment:
;;        a. Scan forward from checkpoint-start until checkpointing
;;           for sid is complete, building cut metadata:
;;             - inputs-before-cut
;;             - buffered inputs-after-cut
;;        b. Scan forward from recovery-start until recovery is done,
;;           building recovery metadata:
;;             - target SID, process IDs, started processes, outstanding senders
;;             - inputs-during-recovery
;;        c. Build one compressed segment input by concatenating:
;;             - inputs-before-cut
;;             - replayed buffered inputs-after-cut in recovery replay order
;;             - preserved inputs-during-recovery
;;
;;   4. Replace each original checkpoint-to-recovery region by its
;;      compressed segment.  Stitch left to right after resolving segments
;;      superseded by a later rollback.
;;
;;   5. For untouched regions copied directly from the original input
;;      sequence, convert implementation-only inputs into spec no-ops
;;      (:nop).  In particular, receives of marker or recovery messages
;;      must not remain as spec receives.
;;
;; Result:
;;   Before-cut inputs retain their original implementation representation.
;; ------------------------------------------------------------------


;; ------------------------------------------------------------------
;; Subsection A: Recovery-segment discovery
;;
;; This block identifies the recovery episodes in the implementation
;; run.  For each recovery input, it determines which checkpoint that
;; recovery rolls back to and packages the information into a recovery-
;; segment record.
;;
;; Main idea:
;;   - look at the pre-state of a recovery input,
;;   - extract the most recent snapshot id used by that process,
;;   - find the matching start-checkpoint input that created that sid,
;;   - return a record describing the segment.
;;
;; These records are later used to drive the cut scan, the recovery
;; scan, and the final compressed-segment generation.
;; ------------------------------------------------------------------

(defmacro rs-checkpoint-start (r)
  `(g :checkpoint-start ,r))

(defmacro rs-recovery-start (r)
  `(g :recovery-start ,r))

(defmacro rs-sid (r)
  `(g :sid ,r))


(defun latest-snapshot-id-for-proc (st i)
  ;; Return the most recent snapshot-id stored for process i.
  ;; This is the snapshot that recovery will use.
  (let* ((procs (procs st))
         (p     (g i procs)))
    (car (snapshot-ids p))))

(defun recover-input-p (input)
  ;; Check whether INPUT is a recovery input.
  (equal (ttype input) :recover))

(defun checkpoint-start-match-p (input st sid)
  ;; Check whether this input/state position corresponds to the
  ;; start-checkpoint step that created SID.
  ;;
  ;; We match:
  ;;   1. input type is :start-checkpoint
  ;;   2. pid of the input matches the pid inside SID
  ;;   3. (pid, counter-at-that-state) = SID
  ;;
  ;; This works because snapshot ids are created as (list pid counter).
  (let* ((i     (pid input))
         (procs (procs st))
         (p     (g i procs)))
    (and (equal (ttype input) :start-checkpoint)
         (equal i (car sid))
         (equal sid
                (list i
                      (counter p))))))

(defun find-checkpoint-start-left (inputs trace idx sid)
  ;; Scan left from input/trace index IDX down to 0 to find the
  ;; checkpoint-start position whose created snapshot-id matches SID.
  ;;
  ;; INPUTS[k] is checked together with TRACE[k], where TRACE[k]
  ;; is the pre-state for INPUTS[k].
  (let ((input (nth idx inputs))
        (st    (nth idx trace)))
    (if (checkpoint-start-match-p input st sid)
        idx
      (if (zp idx)
          nil
        (find-checkpoint-start-left
         inputs trace (- idx 1) sid)))))

(defun recovery-segment-for-index (inputs trace x)
  ;; Assume INPUTS[x] is a :recover input.
  ;;
  ;; Build a record with fields:
  ;;   :checkpoint-start
  ;;   :recovery-start
  ;;   :sid
  ;;
  ;; where:
  ;;   checkpoint-start = input index of the matching start-checkpoint
  ;;                    = 0 for the distinguished :init snapshot
  ;;   recovery-start   = input index x of the recover input
  ;;   sid              = snapshot id used by that recovery
  (let* ((input            (nth x inputs))
         (i                (pid input))
         (pre-state        (nth x trace))
         (sid              (latest-snapshot-id-for-proc pre-state i))
         (checkpoint-start
          (cond ((equal sid :init) 0)
                ((zp x) nil)
                (t (find-checkpoint-start-left inputs trace (1- x) sid)))))
    (if (natp checkpoint-start)
        (>_ :checkpoint-start checkpoint-start
            :recovery-start x
            :sid sid)
      (hard-error 'recovery-segment-for-index
                  "Recovery at ~x0 uses ~x1 whose checkpoint start is absent from this trace."
                  (list (cons #\0 x) (cons #\1 sid))))))

(defun collect-recovery-segments-aux (full-inputs trace inputs idx)
  ;; Scan INPUTS from left to right.
  ;;
  ;; For every recover input encountered, collect a record with fields:
  ;;   :checkpoint-start
  ;;   :recovery-start
  ;;   :sid
  (if (endp inputs)
      nil
    (if (recover-input-p (first inputs))
        (cons (recovery-segment-for-index full-inputs trace idx)
              (collect-recovery-segments-aux
               full-inputs trace (rest inputs) (+ 1 idx)))
      (collect-recovery-segments-aux
       full-inputs trace (rest inputs) (+ 1 idx)))))

(defun collect-recovery-segments-from-trace (inputs trace)
  ;; INPUTS and TRACE must be aligned so that:
  ;;   TRACE[x]   = pre-state of INPUTS[x]
  ;;   TRACE[x+1] = post-state of INPUTS[x]
  ;;
  ;; Extracts all recovery segments as records.
  (collect-recovery-segments-aux inputs trace inputs 0))

(defun collect-recovery-segments (st inputs)
  ;; Wrapper that first executes the implementation to get the trace,
  ;; then extracts all recovery segments as records.
  (let ((trace (run-imp-trace st inputs)))
    (collect-recovery-segments-from-trace inputs trace)))


;; ------------------------------------------------------------------
;; Subsection B: Cut metadata and checkpoint-side compression
;;
;; This block defines the metadata used while scanning from a checkpoint
;; start until the corresponding checkpoint is complete.
;;
;; The cut metadata records:
;;   - sid                     = snapshot being tracked
;;   - proc-ids                = all process ids
;;   - cut-not-taken           = processes that have not yet taken their cut
;;   - waiting-marker-from     = per-process list of senders whose marker
;;                               has not yet arrived
;;   - inputs-before-cut       = inputs that occur before the receiver
;;                               (or process) has taken its cut
;;   - inputs-after-cut        = buffered normal receives that must later
;;                               be replayed during recovery
;;
;; Intuition:
;;   - before a process takes its cut, normal behavior is preserved
;;     immediately;
;;   - after a process has taken its cut, only those receives that are
;;     still on channels waiting for a marker are buffered for replay;
;;   - once checkpointing completes, the cut metadata contains exactly
;;     the prefix and buffered replay information needed to reconstruct
;;     the recovered computation.
;; ------------------------------------------------------------------



;; ------------------------------------------------------------------
;; Existing metadata accessors
;; ------------------------------------------------------------------


(defmacro cm-sid (m)
  `(g :sid ,m))

(defun cm-proc-ids (m)
  (g :proc-ids m))

(defun cm-cut-not-taken (m)
  (g :cut-not-taken m))

(defun cm-waiting-marker-from (m)
  (g :waiting-marker-from m))

;; Receiver i -> incoming sender j -> normal receive-input list.
(defun cm-after-cut-receives (m)
  (g :after-cut-receives m))

(defun cm-after-cut-receives-get (m i j)
  (g j (g i (cm-after-cut-receives m))))

(defun cm-after-cut-receives-append (m i j input)
  (let* ((all   (cm-after-cut-receives m))
         (rec-i (g i all))
         (old   (g j rec-i))
         (rec-i (s j (append old (list input)) rec-i))
         (all   (s i rec-i all)))
    (s :after-cut-receives all m)))

;; ------------------------------------------------------------------
;; New accessor: global post-cut ordinary-input sequence
;; ------------------------------------------------------------------

(defun cm-after-cut-input-sequence (m)
  (g :after-cut-input-sequence m))


(defun cm-before-cut-input-sequence (m)
  (g :before-cut-input-sequence m))


(defun cm-waiting-marker-for (m i)
  (g i (cm-waiting-marker-from m)))

(defun cm-set-waiting-marker-for (m i xs)
  (s :waiting-marker-from
     (s i xs (cm-waiting-marker-from m))
     m))

(defun cm-cut-not-taken-p (m i)
  (memberp i (cm-cut-not-taken m)))

(defun cm-remove-cut-not-taken (m i)
  (s :cut-not-taken
     (remove1-equal i (cm-cut-not-taken m))
     m))


(defun cm-add-after-cut-input-sequence (m input)
  (s :after-cut-input-sequence
     (append
      (cm-after-cut-input-sequence m)
      (list input))
     m))


(defun cm-add-before-cut-input-sequence (m input)
  (s :before-cut-input-sequence
     (append
      (cm-before-cut-input-sequence m)
      (list input))
     m))




(defun make-after-cut-receives-for-proc (nbrs)
  (if (endp nbrs)
      nil
    (s (first nbrs)
       nil
       (make-after-cut-receives-for-proc (rest nbrs)))))

(defun make-after-cut-receives (proc-ids procs)
  (if (endp proc-ids)
      nil
    (let* ((i         (first proc-ids))
           (p         (g i procs))
           (nbrs      (nbrs-from p))
           (entry-i   (make-after-cut-receives-for-proc nbrs))
           (rest-recs (make-after-cut-receives (rest proc-ids) procs)))
      (s i entry-i rest-recs))))

(defun make-empty-waiting-marker-from (proc-ids)
  (if (endp proc-ids)
      nil
    (s (first proc-ids)
       nil
       (make-empty-waiting-marker-from (rest proc-ids)))))



(defun make-cut-meta (sid initiator st)
  ;; Initial cut metadata before processing the target :start-checkpoint input.
  (declare (ignore initiator))
  (let* (
         (procs    (procs st))
         (proc-ids (proc-ids st))
         (m        nil)

         ;; Global input sequences.
         (m        (s :after-cut-input-sequence nil m))
         (m        (s :before-cut-input-sequence nil m))

         ;; Receive inputs consumed after a local cut and before the
         ;; corresponding channel marker.  No messages are stored here.
         (m        (s :after-cut-receives
                      (make-after-cut-receives proc-ids procs)
                      m))

         ;; No process has taken its cut yet, so nobody is
         ;; waiting for checkpoint markers yet.
         (m        (s :waiting-marker-from
                      (make-empty-waiting-marker-from proc-ids)
                      m))

         ;; Initially every process has not taken its cut.
         (m        (s :cut-not-taken
                      proc-ids
                      m))

         (m        (s :proc-ids proc-ids m))
         (m        (s :sid sid m)))

    m))

;; ------------------------------------------------------------------
;; Full checkpoint-completion predicate
;; ------------------------------------------------------------------

(defun all-waiting-marker-empty-p (ids m)
  (if (endp ids)
      t
    (and (endp (cm-waiting-marker-for m (first ids)))
         (all-waiting-marker-empty-p (rest ids) m))))

(defun checkpoint-collection-complete-p (m)
  (if (equal (cm-sid m) :init)
      t
    (and (endp (cm-cut-not-taken m))
         (all-waiting-marker-empty-p
          (cm-proc-ids m)
          m))))

;; Keep the old name available.  It now denotes full checkpoint collection
;; completion, rather than only "all local cuts have occurred."
(defun cut-done-p (m)
  (checkpoint-collection-complete-p m))

;; ------------------------------------------------------------------
;; One-step processing
;; ------------------------------------------------------------------

;; (defun process-cut-normal (input m)
;;   ;; Every ordinary local step belongs to exactly one global list.
;;   (let ((i (pid input)))
;;     (if (cm-cut-not-taken-p m i)
;;         (cm-add-before-cut m input)
;;       (cm-add-after-cut-input-sequence m input))))

(defun process-cut-marker-receive (i j st m)
  (let ((procs (procs st)))
    (if (cm-cut-not-taken-p m i)
        ;; First marker for i: i takes its cut.  The channel j -> i is
        ;; closed immediately, while the other incoming channels remain open.
        (let* ((p    (g i procs))
               (nbrs (nbrs-from p))
               (ws   (remove1-equal j nbrs))
               (m    (cm-remove-cut-not-taken m i)))
          (cm-set-waiting-marker-for m i ws))
      ;; Later marker for i: close only j -> i.
      (cm-set-waiting-marker-for
       m i
       (remove1-equal j
                      (cm-waiting-marker-for m i))))))



(defun process-cut-normal-receive (input i j m)
  ;; Buffer only normal receives on channels whose marker is still pending.
  (if (and (not (cm-cut-not-taken-p m i))
           (memberp j (cm-waiting-marker-for m i)))
      (cm-after-cut-receives-append m i j input)
    m))

(defun process-cut-receive (input st m)
  (let* ((i   (pid input))
         (j   (sender input))
         (msg (current-msg-for-receive input st))
         (sid (cm-sid m)))
    (cond
     ;; Matching checkpoint marker: update cut/open-channel metadata only.
     ((and (equal (msg-type msg) :marker)
           (equal (sid msg) sid))
      (process-cut-marker-receive i j st m))

     ;; The global sequence was updated by PROCESS-CUT-STEP.  Collect
     ;; this normal receive separately when its channel is still open.
     ((equal (msg-type msg) :normal)
      (process-cut-normal-receive input i j m))

     ;; Recovery messages, markers for another SID, and empty receives are
     ;; protocol/nonordinary steps for this scan.
     (t m))))



(defun process-cut-checkpoint (input st m)
  (let* ((i          (pid input))
         (p          (g i (procs st)))
         ;; SID started by this input, using the pre-step counter.
         (input-sid  (list i (counter p)))
         (target-sid (cm-sid m)))

    (if (equal input-sid target-sid)

        ;; This input starts the checkpoint tracked by M:
        ;; I takes its cut and waits for markers from all incoming neighbors.
        (let ((m (cm-remove-cut-not-taken m i)))
          (cm-set-waiting-marker-for
           m
           i
           (nbrs-from p)))

      ;; Starting another checkpoint does not affect this cut.
      m)))

(defun process-cut-step (input st m)

  (let*
      ((i
        (pid input))

       ;; Classify INPUT before performing its cut update.
       (m
        (if
            (cm-cut-not-taken-p m i)

            (cm-add-before-cut-input-sequence
             m input)

          (cm-add-after-cut-input-sequence
           m input))))

    ;; Now perform the input-specific metadata update.
    (cond
     ((equal (ttype input) :start-checkpoint)
      (process-cut-checkpoint input st m))

     ((equal (ttype input) :normal)
       m)

     ((equal (ttype input) :receive)
      (process-cut-receive input st m))

     (t
      m))))



;; Existing recursive segment function; old lemmas can continue to use it.
(defun process-cut-segment (inputs st m)
  (declare (xargs :measure (acl2-count inputs)))
  (if (endp inputs)
      m
    (let* ((input   (first inputs))
           (m-next  (process-cut-step input st m))
           (st-next (system-step st input)))
      (process-cut-segment (rest inputs)
                           st-next
                           m-next))))

;; ------------------------------------------------------------------
;; Existing scan result names
;; ------------------------------------------------------------------

(defmacro cut-result-idx (r)
  `(g :cut-done-index ,r))

(defmacro cut-result-meta (r)
  `(g :cut-meta ,r))

;; ------------------------------------------------------------
;; Existing scan names, now scanning through full checkpoint completion
;; ------------------------------------------------------------


(defun scan-until-cut-done-aux (inputs trace idx m)
  (declare (xargs :measure (acl2-count inputs)))
  (if (or (endp inputs)
          (checkpoint-collection-complete-p m))
      (>_ :cut-done-index idx
          :cut-meta m)
    (let* ((input (first inputs))
           (st    (nth idx trace))
           (m     (process-cut-step input st m)))
      (scan-until-cut-done-aux (rest inputs)
                               trace
                               (+ 1 idx)
                               m))))

(defun scan-until-checkpoint-done-with-index (inputs trace cp-start sid initiator)
  ;; Existing name and argument order are unchanged.
  (let* ((st (nth cp-start trace))
         (m0 (make-cut-meta sid initiator st)))
    (scan-until-cut-done-aux (nthcdr cp-start inputs)
                             trace
                             cp-start
                             m0)))



;; SCAN UNTIL CHECKPOINT COLLECTION IS COMPLETE

;; Scan until checkpoint collection completes, returning only metadata.
(defun scan-until-checkpoint-done (inputs st m)
  (declare (xargs :measure (acl2-count inputs)))
  (if (or (endp inputs)
          (checkpoint-collection-complete-p m))
      m
    (let* ((input   (first inputs))
           (next-m  (process-cut-step input st m))
           (next-st (system-step st input)))
      (scan-until-checkpoint-done
       (rest inputs) next-st next-m))))










(defmacro recovery-result-idx (r)
  `(g :recovery-done-index ,r))

(defmacro recovery-result-meta (r)
  `(g :recovery-meta ,r))


;; ------------------------------------------------------------------
;; Subsection C: Recovery metadata and recovery-side compression
;;
(defmacro rm-sid (m)
  `(g :sid ,m))

(defmacro rm-proc-ids (m)
  `(g :proc-ids ,m))

(defmacro rm-recovery-started-procs (m)
  `(g :recovery-started-procs ,m))

(defmacro rm-waiting-recovery-from (m)
  `(g :waiting-recovery-from ,m))

(defmacro rm-inputs-during-recovery (m)
  `(g :inputs-during-recovery ,m))

(defun rm-recovery-started-p (m i)
  (memberp i (rm-recovery-started-procs m)))

(defun rm-add-recovery-started-proc (m i)
  (s :recovery-started-procs
     (add-to-set-equal1 i (rm-recovery-started-procs m))
     m))

(defun rm-waiting-recovery-for (m i)
  (g i (rm-waiting-recovery-from m)))

(defun rm-set-waiting-recovery-for (m i xs)
  (s :waiting-recovery-from
     (s i xs (rm-waiting-recovery-from m))
     m))

(defun rm-add-input-during-recovery (m input)
  (s :inputs-during-recovery
     (append (rm-inputs-during-recovery m) (list input))
     m))

(defun make-empty-waiting-recovery-from (proc-ids)
  (if (endp proc-ids)
      nil
    (s (first proc-ids) nil
       (make-empty-waiting-recovery-from (rest proc-ids)))))

(defun all-waiting-recovery-empty-p (proc-ids m)
  (if (endp proc-ids)
      t
    (and (endp (rm-waiting-recovery-for m (first proc-ids)))
         (all-waiting-recovery-empty-p (rest proc-ids) m))))

(defun recovery-done-p (m)
  (and (subsetp-equal (rm-proc-ids m) (rm-recovery-started-procs m))
       (all-waiting-recovery-empty-p (rm-proc-ids m) m)))

(defun make-recovery-meta (sid initiator st)
  (let* ((ids (proc-ids st))
         (p (g initiator (procs st)))
         (waiting (s initiator (nbrs-from p)
                     (make-empty-waiting-recovery-from ids))))
    (>_ :sid sid
        :proc-ids ids
        :recovery-started-procs (list initiator)
        :waiting-recovery-from waiting
        :inputs-during-recovery nil)))

(defun rm-handle-first-recovery-receive (m i j st)
  (let* ((p (g i (procs st)))
         (m (rm-add-recovery-started-proc m i)))
    (rm-set-waiting-recovery-for m i (remove1-equal j (nbrs-from p)))))

(defun rm-handle-later-recovery-receive (m i j)
  (rm-set-waiting-recovery-for m i
                               (remove1-equal j (rm-waiting-recovery-for m i))))

(defun process-recovery-recovery-receive (i j st m)
  (if (rm-recovery-started-p m i)
      (rm-handle-later-recovery-receive m i j)
    (rm-handle-first-recovery-receive m i j st)))

(defun process-recovery-normal-receive (input i j m)
  (if (and (rm-recovery-started-p m i)
           (not (memberp j (rm-waiting-recovery-for m i))))
      (rm-add-input-during-recovery m input)
    m))

(defun process-recovery-receive (input st m)
  (let ((i (pid input))
        (j (sender input))
        (msg (current-msg-for-receive input st)))
    (cond ((and (equal (msg-type msg) :recovery)
                (equal (sid msg) (rm-sid m)))
           (process-recovery-recovery-receive i j st m))
          ((equal (msg-type msg) :normal)
           (process-recovery-normal-receive input i j m))
          (t m))))

(defun process-recovery-normal (input m)
  (if (rm-recovery-started-p m (pid input))
      (rm-add-input-during-recovery m input)
    m))

(defun process-recovery-step (input st m)
  (cond ((equal (ttype input) :receive)
         (process-recovery-receive input st m))
        ((equal (ttype input) :normal)
         (process-recovery-normal input m))
        (t m)))

(defun scan-until-recovery-done-aux (inputs trace idx m)
  ;; TRACE is the full run; IDX is the absolute index of the next input.
  (if (or (endp inputs)
          (recover-input-p (first inputs))
          (recovery-done-p m))
      (>_ :recovery-done-index idx :recovery-meta m)
    (scan-until-recovery-done-aux
     (rest inputs) trace (1+ idx)
     (process-recovery-step (first inputs) (nth idx trace) m))))

(defun scan-until-recovery (inputs trace recovery-start sid initiator)
  (let ((next-idx (1+ recovery-start))
        (m (make-recovery-meta sid initiator (nth recovery-start trace))))
    (scan-until-recovery-done-aux (nthcdr next-idx inputs) trace next-idx m)))

;; ------------------------------------------------------------------
;; Subsection D: Build one compressed segment input
;;
;; Once cut metadata and recovery metadata have been computed for one
;; recovery segment, the compressed input for that segment is built in
;; three pieces:
;;
;;   1. inputs-before-cut
;;        raw inputs classified before each process took its checkpoint cut;
;;
;;   2. replayed inputs-after-cut
;;        buffered receives replayed in the same order that the
;;        implementation recovery uses to replay channel snapshots;
;;
;;   3. inputs-during-recovery
;;        normal behavior that survives after rollback has started.
;;
;; The concatenation of these three pieces is the compressed input
;; sequence corresponding to one checkpoint-recovery segment.
;; ------------------------------------------------------------------


(defun replay-inputs-for-one-proc (i nbrs-from-i cm-meta)
  ;; Collect buffered receive inputs for process i, in nbrs-from order.
  (if (endp nbrs-from-i)
      nil
    (append (cm-after-cut-receives-get cm-meta i (first nbrs-from-i))
            (replay-inputs-for-one-proc i
                                        (rest nbrs-from-i)
                                        cm-meta))))

(defun replay-inputs-from-cut-meta-aux (proc-ids procs cm-meta)
  ;; Collect all buffered receive inputs in replay order.
  ;; Outer order: processes in PROC-IDS
  ;; Inner order: nbrs-from order for each process
  (if (endp proc-ids)
      nil
      (let* ((i            (first proc-ids))
	     (p            (g i procs))
           (nbrs-from-i  (nbrs-from p)))
      (append (replay-inputs-for-one-proc i
                                          nbrs-from-i
                                          cm-meta)
              (replay-inputs-from-cut-meta-aux (rest proc-ids)
                                               procs
                                               cm-meta)))))

(defun replay-inputs-from-cut-meta (st cm-meta)
  (let* ((proc-ids (cm-proc-ids cm-meta))
         (procs    (procs st)))
    (replay-inputs-from-cut-meta-aux proc-ids
                                     procs
                                     cm-meta)))

(defun generate-segment-inputs (st cm-meta rm-meta)
  ;; Final compressed input sequence for one checkpoint-recovery segment:
  ;;   1. inputs-before-cut
  ;;   2. replayed buffered inputs from cut-meta
  ;;   3. preserved inputs during recovery
  (let spec-before-inputs
    (convert-to-spec-compatible-input-sequence st
					       (cm-before-cut-input-sequence cm-meta))
  (append spec-before-inputs
          (append (replay-inputs-from-cut-meta st cm-meta)
                  (rm-inputs-during-recovery rm-meta)))))


;; ------------------------------------------------------------------
;; Subsection E: Generate compressed segment records
;;
;; For each discovered recovery-segment record
;;   (:checkpoint-start, :recovery-start, :sid),
;; compute:
;;   - the cut metadata,
;;   - the recovery metadata,
;;   - the compressed segment input sequence, and
;;   - the index at which the covered recovery finishes.
;;
;; The output is a list of records with fields:
;;   :checkpoint-start-index
;;   :recovery-done-index
;;   :compressed-seg
;;
;; These records are the units used by the final stitching phase.
;; ------------------------------------------------------------------

(defmacro cis-recovery-done-index (r)
  `(g :recovery-done-index ,r))

(defmacro cis-checkpoint-start-index (r)
  `(g :checkpoint-start-index ,r))

(defmacro cis-compressed-seg (r)
  `(g :compressed-seg ,r))

(defun generate-compressed-input-segments (inputs trace cp-rc-sid-record-list)
  ;; For each recovery-segment record with fields:
  ;;   :checkpoint-start
  ;;   :recovery-start
  ;;   :sid
  ;;
  ;; compute:
  ;;   :recovery-done-index
  ;;   :compressed-seg
  ;;
  ;; Returns a list of such records.
  (if (endp cp-rc-sid-record-list)
      nil
    (let* ((cp-rc-sid-record   (first cp-rc-sid-record-list))
           (cp-start          (rs-checkpoint-start cp-rc-sid-record))
           (recovery-start    (rs-recovery-start cp-rc-sid-record))
           (sid               (rs-sid cp-rc-sid-record))
           (initiator-rc      (pid (nth recovery-start inputs)))
           ;; If sid = :init, there may be no actual checkpoint input.
           ;; In that case, use the recovery initiator as a harmless
           ;; initiator for the cut meta, and cut-done-p will make the
           ;; cut phase finish immediately.
           (initiator-cp      (if (equal sid :init)
                                  initiator-rc
                                (pid (nth cp-start inputs))))
           (cut-result        (scan-until-checkpoint-done-with-index
                               inputs trace cp-start sid initiator-cp))
           (cut-meta          (cut-result-meta cut-result))
           (recovery-result   (scan-until-recovery inputs
                                                   trace
                                                   recovery-start
                                                   sid
                                                   initiator-rc))
           (recovery-done     (recovery-result-idx recovery-result))
           (recovery-meta     (recovery-result-meta recovery-result))
           ;; Use the state at cp-start for replay-order information.
           (st-cp             (nth cp-start trace))
           (compressed-seg    (generate-segment-inputs st-cp
                                                       cut-meta
                                                       recovery-meta))
           (result-rec        (>_ :recovery-done-index recovery-done
                                  :compressed-seg compressed-seg
				  :checkpoint-start-index cp-start)))
      (cons result-rec
            (generate-compressed-input-segments inputs
                                                trace
                                                (rest cp-rc-sid-record-list))))))


;; ------------------------------------------------------------------
;; Subsection F: Convert untouched original inputs into spec-compatible
;; form and stitch compressed segments left to right
;;
;; Insert compressed segments verbatim, including their raw before-cut inputs.
;;
;; This block has two responsibilities:
;;
;;   1. Convert untouched original inputs into spec-compatible form:
;;        - keep :normal as-is,
;;        - keep :receive only when the consumed message is :normal,
;;        - turn implementation-only inputs into :nop.
;;
;;      In particular, receives of marker or recovery messages must
;;      not be preserved as spec receives.
;;
;;   2. Build the final transformed input sequence by stitching
;;      compressed segments from left to right.
;;
;;      A later rollback supersedes earlier segments it overlaps,
;;      including repeated recoveries to the same checkpoint.
;;
;;      After this filtering step, stitching proceeds left to right:
;;        - copy untouched inputs from the current index up to the
;;          next checkpoint-start,
;;        - insert the compressed segment,
;;        - continue from that segment's recovery-done index.
;;
;; Result:
;;   Untouched regions are converted to spec-level inputs or :nop,
;;   and each retained checkpoint/recovery region is replaced by its
;;   compressed segment input.
;; ------------------------------------------------------------------



;; (defun normal-receive-applied-p (input st)
;;   ;; STEP-RCV dispatches on the FIFO head. HANDLE-NORMAL-MSG discards
;;   ;; traffic from a sender still outstanding at a recovering receiver.
;;   (let ((p (g (pid input) (procs st))))
;;     (and (equal (msg-type (current-msg-for-receive input st)) :normal)
;;          (not (and (equal (proc-status p) :recovering)
;;                    (memberp (sender input) (waiting-recovery-from p)))))))

;; (defun spec-compatible-input (input st)
;;   (if (or (equal (ttype input) :normal)
;;           (and (equal (ttype input) :receive)
;;                (normal-receive-applied-p input st)))
;;       input
;;     (s :ttype :nop input)))





(defun take-input-range-aux (inputs trace idx stop)
  ;; INPUTS is assumed to be aligned with absolute index IDX.
  ;; Collect spec-compatible inputs from absolute index IDX up to STOP-1.
  (if (or (endp inputs)
          (>= idx stop))
      nil
    (let* ((input (first inputs))
           (st    (nth idx trace))
           (input (spec-compatible-input input st)))
      (cons input
            (take-input-range-aux (rest inputs)
                                  trace
                                  (+ 1 idx)
                                  stop)))))

(defun take-input-range (inputs trace start stop)
  ;; Collect spec-compatible inputs from absolute index START up to STOP-1.
  (take-input-range-aux (nthcdr start inputs)
                        trace
                        start
                        stop))

(defun keep-last-segments-by-checkpoint-start (seg-records)
  ;; Records are in recovery order. When a later retained snapshot was
  ;; taken before this recovery finished, it restores a history preceding
  ;; this rollback. Let the stitcher copy the original prefix to that
  ;; snapshot. Nonoverlapping half-open intervals remain in order.
  (if (endp seg-records)
      nil
    (let* ((seg (first seg-records))
           (later (keep-last-segments-by-checkpoint-start (rest seg-records))))
      (if (and (consp later)
               (< (cis-checkpoint-start-index (first later))
                  (cis-recovery-done-index seg)))
          later
        (cons seg later)))))

(defun stitch-compressed-inputs (inputs trace compressed-seg-records idx)
  ;; Build final transformed input list starting from absolute index IDX,
  ;; moving left to right.
  ;;
  ;; Each retained segment record contributes:
  ;;   - spec-compatible untouched inputs from IDX to checkpoint-start-1,
  ;;   - then the compressed segment itself,
  ;;   - then continue from recovery-done-index.
  ;;
  ;; recovery-done-index is treated as the first index after the region
  ;; covered by that checkpoint/recovery segment.
  (if (endp compressed-seg-records)
      (take-input-range inputs trace idx (len inputs))
    (let* ((seg-record     (first compressed-seg-records))
           (cp-start       (cis-checkpoint-start-index seg-record))
           (recovery-done  (cis-recovery-done-index seg-record))
           (compressed-seg (cis-compressed-seg seg-record)))
      (append (take-input-range inputs trace idx cp-start)
              (append compressed-seg
                      (stitch-compressed-inputs inputs
                                                trace
                                                (rest compressed-seg-records)
                                                recovery-done))))))

;; (defun spec-input-generation (inputs)
;;   (let* ((st0                        (make-initial-state))
;;          (trace                      (run-imp-trace st0 inputs))
;;          (cp-rc-sid-record-list      (collect-recovery-segments-from-trace
;;                                       inputs trace))
;;          (compressed-seg-records-raw (generate-compressed-input-segments
;;                                       inputs trace cp-rc-sid-record-list))
;;          (compressed-seg-records     (keep-last-segments-by-checkpoint-start
;;                                       compressed-seg-records-raw)))
;;     (stitch-compressed-inputs inputs
;;                               trace
;;                               compressed-seg-records
;;                               0)))


(defun spec-input-generation-from-state (st inputs)
  (let* ((trace                      (run-imp-trace st inputs))
         (cp-rc-sid-record-list      (collect-recovery-segments-from-trace
                                      inputs trace))
         (compressed-seg-records-raw (generate-compressed-input-segments
                                      inputs trace cp-rc-sid-record-list))
         (compressed-seg-records     (keep-last-segments-by-checkpoint-start
                                      compressed-seg-records-raw)))
    (stitch-compressed-inputs inputs
                              trace
                              compressed-seg-records
                              0)))


