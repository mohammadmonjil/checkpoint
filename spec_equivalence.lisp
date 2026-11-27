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
(include-book "snapshots_correspondence")
(include-book "global_reorder")


;; We will now prove that if we have a implementation state, imp-st, a good and consistent
;; cut meta, recovery free state, legal and checkpointbody inputs, a specification state
;; which is good-spec-st and is equivalent with imp-st then if we run imp-st with the
;; before-cut inputs, and run the spec-st with spec converted before-cut inputs then
;; they will remain equivalent.....
;; This will help us use the snapshot correspondence theorems with specification state

;; Okay, we can prove this theorem for the general case, but we don't really need that
;; We really need the specific case, when the input segment is a checkpoint-state-end-segment-p
;; Even if we prove the general case, we will later need it instantiate to prove the
;; specific case. Hence, we will prove the specific case as we already have all the
;; required infrastructure.

;; Okay, I got carried away. I need to first prove that, the before-cut-inputs are
;; legal w.r.t. starting imp-st and they contain only checkpoint-body-inputs


;; But before that, I would like to prove another thing. In our snapshot
;; correspondence theorems we proved them for checkpoint-start-end-segement-p
;; which itself is defined with scan-unti-checkpoint-done function. But
;; in the refinement theorem we will need the scan-until-checkpoint-done-
;; -with-index function.
;; So, first we will prove that the meta data returned by scan-until-checkpoint-done
;; is the same meta-data returned by scan-until-checkpoint-done-with-index
;; and the index returned is (+starting index + len(input-seg))


;; Scan the checkpoint segment from index 0.  Use both the completion
;; metadata returned by SCAN-UNTIL-CHECKPOINT-DONE-WITH-INDEX.
;; The segment predicate guarantees that the returned completion index is
;; LEN of INPUT-SEG, so the final state runs the entire segment.
;; RUN-IMP-TRACE is used only to supply the scanner's argument.
(encapsulate ()

(local-defthm indexed-snapshot-nth-is-car-of-nthcdr
  (implies (natp idx)
           (equal (nth idx xs) (car (nthcdr idx xs))))
  :hints (("Goal" :induct (nthcdr idx xs))))

(local-defthm indexed-snapshot-nthcdr-successor
  (implies (natp idx)
           (equal (nthcdr (+ 1 idx) xs) (cdr (nthcdr idx xs))))
  :hints (("Goal" :induct (nthcdr idx xs))))

(local-defthm indexed-snapshot-initial-trace-state
  (equal (car (run-imp-trace st inputs)) st)
  :hints (("Goal" :in-theory (disable system-step))))

(local
 (defun indexed-snapshot-scan-induct (inputs st idx m)
   (declare (xargs :measure (acl2-count inputs)))
   (if (endp inputs)
       (list st idx m)
     (indexed-snapshot-scan-induct
      (rest inputs)
      (system-step st (first inputs))
      (+ 1 idx)
      (process-cut-step (first inputs) st m)))))

;; Connect the indexed scanner to the metadata-only scanner.  The trace
;; relation is generalized over IDX solely for this induction.
(local-defthm indexed-snapshot-scan-through-complete-segment
  (implies
   (and (natp idx)
        (equal (nthcdr idx trace) (run-imp-trace st inputs))
        (checkpoint-completes-at-segment-end-p inputs st m))
   (let ((result (scan-until-cut-done-aux inputs trace idx m)))
     (and
      (equal (cut-result-idx result) (+ idx (len inputs)))
      (equal (cut-result-meta result)
             (scan-until-checkpoint-done inputs st m)))))
  :hints
  (("Goal"
    :induct (indexed-snapshot-scan-induct inputs st idx m)
    :in-theory
    (e/d (indexed-snapshot-scan-induct
          scan-until-cut-done-aux scan-until-checkpoint-done
          checkpoint-completes-at-segment-end-p
          run-imp run-imp-trace)
         (system-step process-cut-step checkpoint-collection-complete-p)))))




;;we get the desire correspondence between the two scan functions

(local-defthm indexed-snapshot-checkpoint-segment-scan-facts
  (implies
   (checkpoint-start-end-segment-p st input-seg)
   (let ((result
          (scan-until-checkpoint-done-with-index
           input-seg (run-imp-trace st input-seg) 0
           (checkpoint-segment-sid st input-seg)
           (checkpoint-segment-initiator input-seg))))
     (and
      (true-listp input-seg)
      (equal (cut-result-idx result) (len input-seg))
      (equal (cut-result-meta result)
             (checkpoint-segment-meta st input-seg)))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance indexed-snapshot-scan-through-complete-segment
      (inputs input-seg)
      (idx 0)
      (trace (run-imp-trace st input-seg))
      (m (checkpoint-segment-initial-meta st input-seg))))
    :in-theory
    (e/d (scan-until-checkpoint-done-with-index
          checkpoint-start-end-segment-p
          checkpoint-segment-meta checkpoint-segment-initial-meta)
         (run-imp run-imp-trace
          scan-until-cut-done-aux scan-until-checkpoint-done
          checkpoint-completes-at-segment-end-p
          checkpoint-collection-complete-p checkpoint-segment-completep
          checkpoint-segment-sid checkpoint-segment-initiator
          make-cut-meta process-cut-step system-step
          good-state-p recovery-free-state-p
          legal-input-sequencep cl-checkpoint-body-inputs-p)))))















;; Snapshot correspondence results restated in terms of scan-until-checkpoint
;; -done-with-index
;; local-state correspondence

(defthm checkpoint-indexed-scan-channel-snapshot-correspondence
  (implies
   (checkpoint-start-end-segment-p st input-seg)
   (let* ((result
           (scan-until-checkpoint-done-with-index
            input-seg (run-imp-trace st input-seg) 0
            (checkpoint-segment-sid st input-seg)
            (checkpoint-segment-initiator input-seg)))
          (m (cut-result-meta result)))
     (all-processes-channel-snapshot-correspondence
      m (run-imp st input-seg)
      (run-imp st (cm-before-cut-input-sequence m)))))
  :hints
  (("Goal"
    :do-not-induct t
    :use (indexed-snapshot-checkpoint-segment-scan-facts
          checkpoint-start-end-segment-channel-snapshot-correspondence)
    :in-theory
    (e/d (checkpoint-segment-before-cut-inputs)
         (checkpoint-start-end-segment-p
          scan-until-checkpoint-done-with-index
          checkpoint-segment-meta checkpoint-segment-sid
          checkpoint-segment-initiator
          all-processes-channel-snapshot-correspondence
          run-imp run-imp-trace cm-before-cut-input-sequence
          checkpoint-start-end-segment-channel-snapshot-correspondence)))))


  


;; channel correspondece

(defthm checkpoint-indexed-scan-local-snapshot-correspondence
  (implies
   (checkpoint-start-end-segment-p st input-seg)
   (let* ((result
           (scan-until-checkpoint-done-with-index
            input-seg (run-imp-trace st input-seg) 0
            (checkpoint-segment-sid st input-seg)
            (checkpoint-segment-initiator input-seg)))
          (m (cut-result-meta result)))
     (all-processes-local-snapshot-correspondence
      m (run-imp st input-seg)
      (run-imp st (cm-before-cut-input-sequence m)))))
  :hints
  (("Goal"
    :do-not-induct t
    :use (indexed-snapshot-checkpoint-segment-scan-facts
          checkpoint-start-end-segment-local-snapshot-correspondence)
    :in-theory
    (e/d (checkpoint-segment-before-cut-inputs)
         (checkpoint-start-end-segment-p
          scan-until-checkpoint-done-with-index
          checkpoint-segment-meta checkpoint-segment-sid
          checkpoint-segment-initiator
          all-processes-local-snapshot-correspondence
          run-imp run-imp-trace cm-before-cut-input-sequence
          checkpoint-start-end-segment-local-snapshot-correspondence)))))


;; reorder input keeps legal and checkpoint-body-inputs

(local-defthm indexed-reorder-preserves-input-properties
  (implies
   (and
    (legal-input-sequencep st inputs)
    (cl-checkpoint-body-inputs-p inputs))
   (and
    (legal-input-sequencep
     st (reorder-inputs st m inputs))
    (cl-checkpoint-body-inputs-p
     (reorder-inputs st m inputs))))
  :hints
  (("Goal"
    :induct (reorder-inputs st m inputs)
    :in-theory
    (disable
     inversion-count
      swap-first-after-before
      legal-input-sequencep
      cl-checkpoint-body-inputs-p))))

;; A legal checkpoint-body sequence has a legal checkpoint-body prefix.
(local-defthm indexed-input-properties-of-append-prefix
  (implies
   (and
    (legal-input-sequencep st (append xs ys))
    (cl-checkpoint-body-inputs-p (append xs ys)))
   (and
    (legal-input-sequencep st xs)
    (cl-checkpoint-body-inputs-p xs)))
  :hints
  (("Goal"
    :induct (run-imp st xs)
    :in-theory
    (e/d
     (run-imp legal-input-sequencep
      cl-checkpoint-body-inputs-p binary-append)
     (system-step legal-inputp cl-checkpoint-body-input-p)))))

;; The leading :start-checkpoint is itself a checkpoint-body input.
(local-defthm indexed-checkpoint-segment-input-properties
  (implies
   (checkpoint-start-end-segment-p st input-seg)
   (and
    (legal-input-sequencep st input-seg)
    (cl-checkpoint-body-inputs-p input-seg)))
  :hints
  (("Goal"
    :in-theory
    (e/d
     (checkpoint-start-end-segment-p
      cl-checkpoint-body-inputs-p
      cl-checkpoint-body-input-p)
     (good-state-p recovery-free-state-p
      legal-input-sequencep
      checkpoint-segment-completep
      checkpoint-completes-at-segment-end-p)))))

;; The before-cut sequence is the prefix of the legal reordered sequence.
(local-defthm indexed-checkpoint-segment-before-cut-input-properties
  (implies
   (checkpoint-start-end-segment-p st input-seg)
   (and
    (legal-input-sequencep
     st (checkpoint-segment-before-cut-inputs st input-seg))
    (cl-checkpoint-body-inputs-p
     (checkpoint-segment-before-cut-inputs st input-seg))))
  :hints
  (("Goal"
    :do-not-induct t
    :use
    (indexed-checkpoint-segment-input-properties
     checkpoint-start-end-segment-reorder-connection
     (:instance indexed-reorder-preserves-input-properties
      (inputs input-seg)
      (m (checkpoint-segment-initial-meta st input-seg)))
     (:instance indexed-input-properties-of-append-prefix
      (xs (checkpoint-segment-before-cut-inputs st input-seg))
      (ys (checkpoint-segment-after-cut-inputs st input-seg))))
    :in-theory
    (disable
     checkpoint-start-end-segment-p
     checkpoint-segment-initial-meta
     checkpoint-segment-before-cut-inputs
     checkpoint-segment-after-cut-inputs
     reorder-inputs
     legal-input-sequencep
     cl-checkpoint-body-inputs-p
     binary-append))))







;; We get that the inputs remain legal and checkpoint-body-inputs
;; for a checkpoint-start-end-segment

(defthm checkpoint-indexed-scan-before-cut-input-properties
  (implies
   (checkpoint-start-end-segment-p st input-seg)
   (let* ((result
           (scan-until-checkpoint-done-with-index
            input-seg
            (run-imp-trace st input-seg)
            0
            (checkpoint-segment-sid st input-seg)
            (checkpoint-segment-initiator input-seg)))
          (m (cut-result-meta result))
          (inputs (cm-before-cut-input-sequence m)))
     (and
      (legal-input-sequencep st inputs)
      (cl-checkpoint-body-inputs-p inputs))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    (indexed-snapshot-checkpoint-segment-scan-facts
     indexed-checkpoint-segment-before-cut-input-properties)
    :in-theory
    (e/d
     (checkpoint-segment-before-cut-inputs)
     (checkpoint-start-end-segment-p
      scan-until-checkpoint-done-with-index
      checkpoint-segment-meta
      checkpoint-segment-sid
      checkpoint-segment-initiator
      cm-before-cut-input-sequence
      run-imp-trace
      legal-input-sequencep
      cl-checkpoint-body-inputs-p)))))



) ; end indexed snapshot correspondence




;; Now, we prove that if we have a spec-st which is equivalent to
;; imp-st, if we run imp-st with before-cut inputs, run the spec-st
;; with spec-compatible before-cut-inputs, they they will remain
;; equivalent

(defthm imp-spec-remains-equivalent-with-before-cut-inputs-collected-by-scan
  (implies
   (and
    (checkpoint-start-end-segment-p imp-st input-seg)
    (good-spec-state-p spec-st)
    (imp-spec-equivalent-p imp-st spec-st))
   (let* ((result
           (scan-until-checkpoint-done-with-index
            input-seg
            (run-imp-trace imp-st input-seg)
            0
            (checkpoint-segment-sid imp-st input-seg)
            (checkpoint-segment-initiator input-seg)))
          (m (cut-result-meta result))
          (before-cut-inputs
           (cm-before-cut-input-sequence m))
          (spec-before-cut-inputs
           (convert-to-spec-compatible-input-sequence
            imp-st before-cut-inputs)))
     (imp-spec-equivalent-p
      (run-imp imp-st before-cut-inputs)
      (run-spec spec-st spec-before-cut-inputs))))
  :hints (("Goal"
	   :do-not-induct t
	   :use
	   (:instance checkpoint-indexed-scan-before-cut-input-properties
		     (st imp-st))
	   :in-theory (disable good-state-p
			       good-spec-state-p
			       imp-spec-equivalent-p
			       recovery-free-state-p
			       convert-to-spec-compatible-input-sequence
			       cl-checkpoint-body-inputs-p
			       legal-input-sequencep
			       imp-spec-equivalent-p
			       run-imp
			       run-spec
			      ; checkpoint-start-end-segment-p
			       cm-before-cut-input-sequence
			       scan-until-checkpoint-done-with-index
			       make-cut-meta))))




;; We want to our snapshot correspondence theorems. Those theorems (and the invariants)
;; are stated for two implementation states, one being the normal implemetation state
;; and the other being the before-cut state. But we want to use with the specification
;; state. In particular,

;; We start with the channel invariants. We will define all the correspondence functions
;; in terms of spec-st and imp-st instead of before-st and imp-st



(defun one-spec-channel-imp-snapshot-correspondence
    (incoming-nbr i m imp-st spec-st)
  (equal
   (channel-state incoming-nbr i (channels spec-st))
   (recorded-channel-msgs incoming-nbr i m imp-st)))


(defun incoming-spec-channels-imp-snapshot-correspondence
    (incoming-nbrs i m imp-st spec-st)
  (declare
   (xargs :measure (acl2-count incoming-nbrs)))
  (if (endp incoming-nbrs)
      t
    (and
     (one-spec-channel-imp-snapshot-correspondence
      (first incoming-nbrs)
      i
      m
      imp-st
      spec-st)

     (incoming-spec-channels-imp-snapshot-correspondence
      (rest incoming-nbrs)
      i
      m
      imp-st
      spec-st))))



;; Check exactly the incoming channels listed by process I in IMP-ST.
(defun one-process-spec-channel-imp-snapshot-correspondence
    (i m imp-st spec-st)
  (incoming-spec-channels-imp-snapshot-correspondence
   (nbrs-from
    (g i (procs imp-st)))
   i
   m
   imp-st
   spec-st))


;; Lift channel correspondence to every process in the supplied ID list.
(defun processes-spec-channel-imp-snapshot-correspondence
    (ids m imp-st spec-st)
  (if (endp ids)
      t
    (and
     (one-process-spec-channel-imp-snapshot-correspondence
      (first ids) m imp-st spec-st)
     (processes-spec-channel-imp-snapshot-correspondence
      (rest ids) m imp-st spec-st))))


;; Require channel correspondence for every implementation process.
(defun all-processes-spec-channel-imp-snapshot-correspondence
    (m imp-st spec-st)
  (processes-spec-channel-imp-snapshot-correspondence
   (proc-ids imp-st) m imp-st spec-st))


;; We have defined the required invariants in terms of imp and spec
;; Now our target is to prove that,
;; IF, channel correspondence (imp-st, before-st)
;;     and imp-spec-equivalence (spec-st, before-st) 
;; then, channel correspondence (spec-st, imp-st)

;; We will start at lowest level predicate then gradually
;; lift them towards state-level predicates

(defthm imp-spec-channel-msgs-equivalent-implies-projection-equal
  (implies
   (and
    (imp-spec-channel-msgs-equivalent-p imp-msgs spec-msgs)
    (true-listp spec-msgs))
   (equal
    (project-channel-msgs-to-spec imp-msgs)
    spec-msgs)))





(defthm one-spec-channel-imp-snapshot-correspondence-from-equivalence
  (implies
   (and
    (one-channel-snapshot-correspondence
     incoming-nbr i m imp-st before-cut-st)
    (imp-spec-channel-msgs-equivalent-p
     (channel-state incoming-nbr i (channels before-cut-st))
     (channel-state incoming-nbr i (channels spec-st)))
    (true-listp
     (channel-state incoming-nbr i (channels spec-st))))
   (one-spec-channel-imp-snapshot-correspondence
    incoming-nbr i m imp-st spec-st))
  :hints
  (("Goal"
    :use
    ((:instance
      imp-spec-channel-msgs-equivalent-implies-projection-equal
      (imp-msgs
       (channel-state incoming-nbr i (channels before-cut-st)))
      (spec-msgs
       (channel-state incoming-nbr i (channels spec-st)))))
    :in-theory
    (disable
     imp-spec-channel-msgs-equivalent-p
      project-channel-msgs-to-spec))))




(defthm incoming-spec-channels-imp-snapshot-correspondence-from-equivalence
  (implies
   (and
    (good-spec-state-p spec-st)
    (memberp i (proc-ids spec-st))
    (subset incoming-nbrs (proc-ids spec-st))

    (incoming-channels-snapshot-correspondence
     incoming-nbrs i m imp-st before-cut-st)

    (incoming-channels-equivalent-for-proc-p
     incoming-nbrs
     i
     (channels before-cut-st)
     (channels spec-st)))

   (incoming-spec-channels-imp-snapshot-correspondence
    incoming-nbrs i m imp-st spec-st))

  :hints
  (("Goal"
    :induct
    (incoming-spec-channels-imp-snapshot-correspondence
     incoming-nbrs i m imp-st spec-st)
    :in-theory
    (e/d
     (subset
      incoming-channels-snapshot-correspondence
      incoming-channels-equivalent-for-proc-p
      incoming-spec-channels-imp-snapshot-correspondence
      one-spec-channel-imp-snapshot-correspondence-from-equivalence
      true-listp-of-channel-state-when-good-spec-state-p)

     (good-spec-state-p
      one-channel-snapshot-correspondence
      one-spec-channel-imp-snapshot-correspondence
      imp-spec-channel-msgs-equivalent-p
      project-channel-msgs-to-spec
      normal-channel-msgs
      recorded-channel-msgs)))))






(defthm one-process-spec-channel-imp-snapshot-correspondence-from-equivalence
  (implies
   (and
    (good-spec-state-p spec-st)
    (good-state-p before-cut-st)

    (imp-spec-equivalent-p before-cut-st spec-st)

    (memberp i (proc-ids before-cut-st))

    (equal
     (nbrs-from (g i (procs imp-st)))
     (nbrs-from (g i (procs before-cut-st))))

    (one-process-channel-snapshot-correspondence
     i m imp-st before-cut-st))

   (one-process-spec-channel-imp-snapshot-correspondence
    i m imp-st spec-st))

  :hints
  (("Goal"
    :use
    ((:instance
      incoming-spec-channels-imp-snapshot-correspondence-from-equivalence
      (incoming-nbrs
       (nbrs-from (g i (procs imp-st)))))

     (:instance
      incoming-channels-equivalent-for-proc-p-when-imp-spec-equivalent-p
      (imp-st before-cut-st))

     (:instance
      nbrs-from-subset-proc-ids-when-good-state-p
      (st before-cut-st))

     (:instance
      proc-ids-equal-when-imp-spec-equivalent-p
      (imp-st before-cut-st)))

    :in-theory
    (e/d
     (one-process-channel-snapshot-correspondence
      one-process-spec-channel-imp-snapshot-correspondence)
     (good-state-p
      good-spec-state-p
      imp-spec-equivalent-p
      incoming-channels-snapshot-correspondence
      incoming-spec-channels-imp-snapshot-correspondence
      incoming-channels-equivalent-for-proc-p
      incoming-spec-channels-imp-snapshot-correspondence-from-equivalence
      incoming-channels-equivalent-for-proc-p-when-imp-spec-equivalent-p
      nbrs-from-subset-proc-ids-when-good-state-p
      proc-ids-equal-when-imp-spec-equivalent-p))

    :do-not-induct t)))




(defun same-nbrs-from-p (ids procs1 procs2)
  (if (endp ids)
      t
    (and
     (equal (nbrs-from (g (first ids) procs1))
            (nbrs-from (g (first ids) procs2)))
     (same-nbrs-from-p
      (rest ids) procs1 procs2))))



(defthm processes-spec-channel-imp-snapshot-correspondence-from-equivalence
  (implies
   (and
    (good-spec-state-p spec-st)
    (good-state-p before-st)
    (imp-spec-equivalent-p before-st spec-st)

    (subset ids (proc-ids before-st))

    (same-nbrs-from-p
     ids (procs imp-st) (procs before-st))

    (processes-channel-snapshot-correspondence
     ids m imp-st before-st))

   (processes-spec-channel-imp-snapshot-correspondence
    ids m imp-st spec-st))

  :hints
  (("Goal"
    :induct
    (processes-channel-snapshot-correspondence
     ids m imp-st before-st)
    :in-theory
    (disable
     good-spec-state-p
     good-state-p
     imp-spec-equivalent-p
     one-process-channel-snapshot-correspondence
     one-process-spec-channel-imp-snapshot-correspondence))))







(defthm all-processes-spec-channel-imp-snapshot-correspondence-from-equivalence
  (implies
   (and
    (good-spec-state-p spec-st)
    (good-state-p before-st)
    (imp-spec-equivalent-p before-st spec-st)

    (equal (proc-ids imp-st)
           (proc-ids before-st))

    (same-nbrs-from-p
     (proc-ids imp-st)
     (procs imp-st)
     (procs before-st))

    (all-processes-channel-snapshot-correspondence
     m imp-st before-st))

   (all-processes-spec-channel-imp-snapshot-correspondence
    m imp-st spec-st))

  :hints
  (("Goal"
    :use
    ((:instance
      processes-spec-channel-imp-snapshot-correspondence-from-equivalence
      (ids (proc-ids imp-st))))

    :in-theory
    (disable
     good-spec-state-p
     good-state-p
     imp-spec-equivalent-p
     same-nbrs-from-p
     processes-channel-snapshot-correspondence
     processes-spec-channel-imp-snapshot-correspondence
     processes-spec-channel-imp-snapshot-correspondence-from-equivalence)

    :do-not-induct t)))


;; Okay, the channel correspondence relation is proved between the two
;; state level predicates we defined. We have previously proved that
;; spec-st will remain equivalent with before cut inputs.
;; so for we can prove that channel correspondence lemmas.
;;
;; Essentially, our prove is following.
;;
;; we have imp-st,
;;         input-seg is complete checkpoint segment
;;         
;;                  run( imp-st, input-seg)
;;                       |
;;                       | channel-snapshot-correspondence
;;                       |
;;                  run (imp-st , before-cut)     
;;
;; we have,
;;     If, channel-snpshot-correspondence (before-st, imp-st)
;;         imp-spec-equivalence (spec-st, before-st)
;;     then,
;;        spec-channel-snapshot-correspondence (imp-st, spec-st)
;;
;; We also have,
;;    if, imp-spec-equivalence (imp-st,spec-st)
;;        input-seg is complete checkpoint segment
;;    then,
;;        imp-spec-equivalence ( run-imp (imp-st, before-cut-inputs))
;;                             ( run-spec (spec-st, convert-to-spec (before-cut-inputs)))

;; Combining, we will prove,
;; 

(defthm nbrs-from-of-g-of-run-imp
  (equal
   (nbrs-from
    (g k (procs (run-imp st inputs))))
   (nbrs-from
    (g k (procs st))))
  :hints
  (("Goal"
    :induct (run-imp st inputs)
    :in-theory
    (disable system-step))))


(defthm same-nbrs-from-p-of-two-run-imp
  (same-nbrs-from-p
   ids
   (procs (run-imp st inputs1))
   (procs (run-imp st inputs2)))
  :hints
  (("Goal"
    :induct
    (same-nbrs-from-p
     ids
     (procs (run-imp st inputs1))
     (procs (run-imp st inputs2)))
    :in-theory
    (disable run-imp))))


;; We will extract good-state from imp-st and before-st
;;

(defthm good-state-p-when-checkpoint-start-end-segment-p
  (implies
   (checkpoint-start-end-segment-p st input-seg)
   (good-state-p st))
  :rule-classes nil
  :hints
  (("Goal"
    :in-theory
    (e/d
     (checkpoint-start-end-segment-p)
     (good-state-p
      legal-input-sequencep
      recovery-free-state-p
      checkpoint-segment-completep
      checkpoint-completes-at-segment-end-p)))))


(defthm good-state-p-of-run-imp-with-before-cut-inputs-collected-by-scan
  (implies
   (checkpoint-start-end-segment-p st input-seg)
   (let* ((result
           (scan-until-checkpoint-done-with-index
            input-seg
            (run-imp-trace st input-seg)
            0
            (checkpoint-segment-sid st input-seg)
            (checkpoint-segment-initiator input-seg)))
          (m (cut-result-meta result))
          (before-cut-inputs
           (cm-before-cut-input-sequence m)))
     (good-state-p
      (run-imp st before-cut-inputs))))
  :hints
  (("Goal"
    :use
    (checkpoint-indexed-scan-before-cut-input-properties
     good-state-p-when-checkpoint-start-end-segment-p)
    :in-theory
    (disable
     checkpoint-start-end-segment-p
     good-state-p
     legal-input-sequencep
     cl-checkpoint-body-inputs-p
     scan-until-checkpoint-done-with-index
     checkpoint-segment-sid
     checkpoint-segment-initiator
     run-imp-trace
     run-imp)
    :do-not-induct t)))





;; we have our main correspondence theorem defined for a
;; checkpoint start- end segment

(defthm checkpoint-indexed-scan-spec-channel-snapshot-correspondence
  (implies
   (and
    (checkpoint-start-end-segment-p imp-st input-seg)
    (good-spec-state-p spec-st)
    (imp-spec-equivalent-p imp-st spec-st))

   (let* ((result
           (scan-until-checkpoint-done-with-index
            input-seg
            (run-imp-trace imp-st input-seg)
            0
            (checkpoint-segment-sid imp-st input-seg)
            (checkpoint-segment-initiator input-seg)))

          (m
           (cut-result-meta result))

          (before-cut-inputs
           (cm-before-cut-input-sequence m))

          (spec-before-cut-inputs
           (convert-to-spec-compatible-input-sequence
            imp-st before-cut-inputs))

          (spec-cut-st
           (run-spec spec-st spec-before-cut-inputs)))

     (all-processes-spec-channel-imp-snapshot-correspondence
      m
      (run-imp imp-st input-seg)
      spec-cut-st)))

  :hints
  (("Goal"
    :do-not-induct t

    :use
    ((:instance
      checkpoint-indexed-scan-channel-snapshot-correspondence
      (st imp-st))

     (:instance
      imp-spec-remains-equivalent-with-before-cut-inputs-collected-by-scan)

     (:instance
      good-state-p-of-run-imp-with-before-cut-inputs-collected-by-scan
      (st imp-st))

     (:instance
      all-processes-spec-channel-imp-snapshot-correspondence-from-equivalence

      (imp-st
       (run-imp imp-st input-seg))

      (m
       (cut-result-meta
        (scan-until-checkpoint-done-with-index
         input-seg
         (run-imp-trace imp-st input-seg)
         0
         (checkpoint-segment-sid imp-st input-seg)
         (checkpoint-segment-initiator input-seg))))

      (before-st
       (run-imp
        imp-st
        (cm-before-cut-input-sequence
         (cut-result-meta
          (scan-until-checkpoint-done-with-index
           input-seg
           (run-imp-trace imp-st input-seg)
           0
           (checkpoint-segment-sid imp-st input-seg)
           (checkpoint-segment-initiator input-seg))))))

      (spec-st
       (run-spec
        spec-st
        (convert-to-spec-compatible-input-sequence
         imp-st
         (cm-before-cut-input-sequence
          (cut-result-meta
           (scan-until-checkpoint-done-with-index
            input-seg
            (run-imp-trace imp-st input-seg)
            0
            (checkpoint-segment-sid imp-st input-seg)
            (checkpoint-segment-initiator input-seg)))))))))

    :in-theory
    (disable
     checkpoint-start-end-segment-p
     good-state-p
     good-spec-state-p
     imp-spec-equivalent-p

     same-nbrs-from-p

     all-processes-channel-snapshot-correspondence
     all-processes-spec-channel-imp-snapshot-correspondence

     scan-until-checkpoint-done-with-index
     checkpoint-segment-sid
     checkpoint-segment-initiator
     convert-to-spec-compatible-input-sequence

     run-imp-trace
     run-imp
     run-spec

     checkpoint-indexed-scan-channel-snapshot-correspondence
     imp-spec-remains-equivalent-with-before-cut-inputs-collected-by-scan
     good-state-p-of-run-imp-with-before-cut-inputs-collected-by-scan
     all-processes-spec-channel-imp-snapshot-correspondence-from-equivalence))))





;; channel correspondence is done, we now need the local-state
;; correspondence. our exising local-state-snapshot-invariant-p
;; can be used directly. We dont need to define new predicates.






(defthm local-state-equal-when-imp-spec-equivalent-p
  (implies
   (and
    (imp-spec-equivalent-p before-st spec-st)
    (memberp i (proc-ids before-st)))
   (equal
    (local-state (g i (procs spec-st)))
    (local-state (g i (procs before-st)))))
  :hints
  (("Goal"
    :use
    ((:instance
      local-state-of-spec-proc-when-procs-equivalent-p
      (ids (proc-ids before-st))
      (imp-procs (procs before-st))
      (spec-procs (procs spec-st))))
    :in-theory
    (disable
     procs-equivalent-p
     imp-spec-channels-equivalent-p
     local-state-of-spec-proc-when-procs-equivalent-p)
    :do-not-induct t)))

(defthm one-process-local-snapshot-correspondence-from-equivalence
  (implies
   (and
    (one-process-local-snapshot-correspondence
     i m imp-st before-st)
    (imp-spec-equivalent-p before-st spec-st)
    (memberp i (proc-ids before-st)))
   (one-process-local-snapshot-correspondence
    i m imp-st spec-st))
  :hints
  (("Goal"
    :use
    ((:instance
      local-state-equal-when-imp-spec-equivalent-p))
    :in-theory
    (disable
     imp-spec-equivalent-p
     local-state-equal-when-imp-spec-equivalent-p)
    :do-not-induct t)))




(defthm processes-local-snapshot-correspondence-from-equivalence
  (implies
   (and
    (processes-local-snapshot-correspondence
     ids m imp-st before-st)
    (imp-spec-equivalent-p before-st spec-st)
    (subset ids (proc-ids before-st)))
   (processes-local-snapshot-correspondence
    ids m imp-st spec-st))
  :hints
  (("Goal"
    :induct
    (processes-local-snapshot-correspondence
     ids m imp-st before-st)
    :in-theory
    (disable
     one-process-local-snapshot-correspondence
     imp-spec-equivalent-p))))


(defthm all-processes-local-snapshot-correspondence-from-equivalence
  (implies
   (and
    (all-processes-local-snapshot-correspondence
     m imp-st before-st)
    (imp-spec-equivalent-p before-st spec-st)
    (equal (proc-ids imp-st)
           (proc-ids before-st)))
   (all-processes-local-snapshot-correspondence
    m imp-st spec-st))
  :hints
  (("Goal"
    :use
    ((:instance
      processes-local-snapshot-correspondence-from-equivalence
      (ids (proc-ids imp-st))))
    :in-theory
    (disable
     processes-local-snapshot-correspondence-from-equivalence
     processes-local-snapshot-correspondence
     one-process-local-snapshot-correspondence
     imp-spec-equivalent-p)
    :do-not-induct t)))









(defthm checkpoint-indexed-scan-spec-local-snapshot-correspondence
  (implies
   (and
    (checkpoint-start-end-segment-p imp-st input-seg)
    (good-spec-state-p spec-st)
    (imp-spec-equivalent-p imp-st spec-st))

   (let* ((result
           (scan-until-checkpoint-done-with-index
            input-seg
            (run-imp-trace imp-st input-seg)
            0
            (checkpoint-segment-sid imp-st input-seg)
            (checkpoint-segment-initiator input-seg)))

          (m (cut-result-meta result))

          (before-cut-inputs
           (cm-before-cut-input-sequence m))

          (spec-before-cut-inputs
           (convert-to-spec-compatible-input-sequence
            imp-st before-cut-inputs)))

     (all-processes-local-snapshot-correspondence
      m
      (run-imp imp-st input-seg)
      (run-spec spec-st spec-before-cut-inputs))))

  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance
      checkpoint-indexed-scan-local-snapshot-correspondence
      (st imp-st))

     (:instance
      imp-spec-remains-equivalent-with-before-cut-inputs-collected-by-scan)

     (:instance
      all-processes-local-snapshot-correspondence-from-equivalence

      (m
       (cut-result-meta
	(scan-until-checkpoint-done-with-index
	 input-seg
	 (run-imp-trace imp-st input-seg)
	 0
	 (checkpoint-segment-sid imp-st input-seg)
	 (checkpoint-segment-initiator input-seg))))

      (imp-st
       (run-imp imp-st input-seg))

      (before-st
       (run-imp
	imp-st
	(cm-before-cut-input-sequence
	 (cut-result-meta
	  (scan-until-checkpoint-done-with-index
	   input-seg
	   (run-imp-trace imp-st input-seg)
	   0
	   (checkpoint-segment-sid imp-st input-seg)
	   (checkpoint-segment-initiator input-seg))))))

      (spec-st
       (run-spec
	spec-st
	(convert-to-spec-compatible-input-sequence
	 imp-st
	 (cm-before-cut-input-sequence
	  (cut-result-meta
	   (scan-until-checkpoint-done-with-index
            input-seg
            (run-imp-trace imp-st input-seg)
            0
            (checkpoint-segment-sid imp-st input-seg)
            (checkpoint-segment-initiator input-seg)))))))))

    :in-theory
    (disable
     checkpoint-start-end-segment-p
     good-state-p
     good-spec-state-p
     imp-spec-equivalent-p

     all-processes-local-snapshot-correspondence
     processes-local-snapshot-correspondence
     one-process-local-snapshot-correspondence

     scan-until-checkpoint-done-with-index
     checkpoint-segment-sid
     checkpoint-segment-initiator
     cm-before-cut-input-sequence
     convert-to-spec-compatible-input-sequence

     run-imp
     run-spec
     run-imp-trace

     checkpoint-indexed-scan-local-snapshot-correspondence
     imp-spec-remains-equivalent-with-before-cut-inputs-collected-by-scan))))





























;; (defthm checkpoint-indexed-scan-spec-channel-snapshot-correspondence
;;   (implies
;;    (and
;;     (checkpoint-start-end-segment-p imp-st input-seg)
;;     (good-spec-state-p spec-st)
;;     (imp-spec-equivalent-p imp-st spec-st))
;;    (let* ((result
;;            (scan-until-checkpoint-done-with-index
;;             input-seg
;;             (run-imp-trace imp-st input-seg)
;;             0
;;             (checkpoint-segment-sid imp-st input-seg)
;;             (checkpoint-segment-initiator input-seg)))
;;           (m
;;            (cut-result-meta result))
;;           (before-cut-inputs
;;            (cm-before-cut-input-sequence m))
;;           (spec-before-cut-inputs
;;            (convert-to-spec-compatible-input-sequence
;;             imp-st before-cut-inputs))
;;           (spec-cut-st
;;            (run-spec spec-st spec-before-cut-inputs)))
;;      (all-processes-spec-channel-imp-snapshot-correspondence
;;       m
;;       (run-imp imp-st input-seg)
;;       spec-cut-st)))
;;     :hints
;;   (("Goal"
;;     :do-not-induct t
;;     :use
;;     ((:instance
;;       checkpoint-indexed-scan-channel-snapshot-correspondence
;;       (st imp-st))

;;      (:instance
;;       imp-spec-remains-equivalent-with-before-cut-inputs-collected-by-scan)

;;      (:instance
;;       good-spec-state-p-of-run-spec-when-input-sequencep
;;       (st spec-st)
;;       (inputs
;;        (convert-to-spec-compatible-input-sequence
;;         imp-st
;;         (cm-before-cut-input-sequence
;;          (cut-result-meta
;;           (scan-until-checkpoint-done-with-index
;;            input-seg
;;            (run-imp-trace imp-st input-seg)
;;            0
;;            (checkpoint-segment-sid imp-st input-seg)
;;            (checkpoint-segment-initiator input-seg)))))))

;;      (:instance
;;       all-processes-spec-channel-imp-snapshot-correspondence-from-equivalence
;;       (start-st imp-st)
;;       (inputs input-seg)
;;       (m
;;        (cut-result-meta
;;         (scan-until-checkpoint-done-with-index
;;          input-seg
;;          (run-imp-trace imp-st input-seg)
;;          0
;;          (checkpoint-segment-sid imp-st input-seg)
;;          (checkpoint-segment-initiator input-seg))))
;;       (before-inputs
;;        (cm-before-cut-input-sequence
;;         (cut-result-meta
;;          (scan-until-checkpoint-done-with-index
;;           input-seg
;;           (run-imp-trace imp-st input-seg)
;;           0
;;           (checkpoint-segment-sid imp-st input-seg)
;;           (checkpoint-segment-initiator input-seg)))))
;;       (spec-st
;;        (run-spec
;;         spec-st
;;         (convert-to-spec-compatible-input-sequence
;;          imp-st
;;          (cm-before-cut-input-sequence
;;           (cut-result-meta
;;            (scan-until-checkpoint-done-with-index
;;             input-seg
;;             (run-imp-trace imp-st input-seg)
;;             0
;;             (checkpoint-segment-sid imp-st input-seg)
;;             (checkpoint-segment-initiator input-seg)))))))))

;;     :in-theory
;;     (disable
;;      checkpoint-start-end-segment-p
;;      good-spec-state-p
;;      imp-spec-equivalent-p
;;      all-processes-channel-snapshot-correspondence
;;      all-processes-spec-channel-imp-snapshot-correspondence
;;      scan-until-checkpoint-done-with-index
;;      checkpoint-segment-sid
;;      checkpoint-segment-initiator
;;      cut-result-meta
;;      cm-before-cut-input-sequence
;;      convert-to-spec-compatible-input-sequence
;;      run-imp-trace
;;      run-imp
;;      run-spec

;;      checkpoint-indexed-scan-channel-snapshot-correspondence
;;      imp-spec-remains-equivalent-with-before-cut-inputs-collected-by-scan
;;      good-spec-state-p-of-run-spec-when-input-sequencep
;;      all-processes-spec-channel-imp-snapshot-correspondence-from-equivalence))))
