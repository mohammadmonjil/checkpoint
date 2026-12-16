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



;;---------------------------------------------------------------------------;;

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

(defthm indexed-snapshot-checkpoint-segment-scan-facts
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







;; We get that the before cut inputs remain legal and checkpoint-body-inputs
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




;; We want to use our snapshot correspondence theorems. Those theorems (and the invariants)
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
;; We have imp-st, spec-st who are imp-spec-equivalenct
;;             input-seg is complete checkpoint segment
;;         
;;                  run( imp-st, input-seg)
;;                       |
;;                       | spec-channel-snapshot-correspondence
;;                       |
;;                  run-spec (spec-st , convert-to-spec(before-cut))
;;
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


;;--------------------Top Level Thm-----------------------------------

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
            imp-st before-cut-inputs)))

     (all-processes-spec-channel-imp-snapshot-correspondence
      m
      (run-imp imp-st input-seg)
      (run-spec spec-st spec-before-cut-inputs))))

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

;;-----------------------------------------------------------------------------;;





;; channel correspondence is done, we now need the local-state
;; correspondence. our exising local-state-snapshot-invariant-p
;; can be used directly. We dont need to define new predicates.
;;
;; The proof is similar,
;; First we prove that,
;;       If local-state-correspondence (imp-st, before-st)
;;          imp-spec-equivalence (before-st, spec-st)
;;       then, local-state-correspondence (imp-st, spec-st)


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






;; ----------------------- Top level Thm --------------------------------------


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


;; ---------------------------------------------------------------------------





;; Okay. We have proved the first part. That is to use the results from
;; snapshot correspondence theorem, we have extracted the useful results
;; and stated the results in terms of spec-st.

;; So at this point, we have,
;; the recorded local state and channel messages in implementation
;; state's snapshot entry at the end of checkpoint completion, matches
;; the local state and channel content , if the spec-st is run only with the
;; before-cut inputs (converted to spec inputs ofcourse).
;;

;; After checkpoint completes, the snapshots will remain unchanged
;; in the implementation. 
;; so correspondence with spec-st will continue.

;; First, we have proved that, completed snapshot remains unchanged
;; in implementation. We proved that ina separate book, We load that book.

(include-book "completed_snap_inv")

;; The predicate all-procs-have-completed-snapshot-p (sid ids procs)
;; recognizes if a snapshot of id SID has been completed by all
;; processes in the state.
;; In the loaded book, we proved that once this predicate is true
;; it remain true throughout any legal execution (as snapshot entries
;; are not touched once completed).
;; Now, with this we can prove that, if snapshot correspondence if
;; true of imp-st and spec-st, while snapshot is completed for that
;; sid, then snapshot correspondence will preserved with the spec-st
;; frozen and imp-st updated by an arbitray legal input sequence.

;; First,  we will prove that at checkpoint completion this predicate
;; is true.

(local
 (defthm snapshot-waiting-row-agrees-when-cut-taken
   (implies
    (and (cut-meta-imp-procs-consistent-p ids sid m ps)
         (memberp i ids)
         (not (cm-cut-not-taken-p m i)))
    (equal (snapshot-waiting-marker-from
            (snapshot-entry sid (g i ps)))
           (cm-waiting-marker-for m i)))
   :rule-classes nil
   :hints
   (("Goal"
     :induct (cut-meta-imp-procs-consistent-p ids sid m ps)))))

(defthm snapshot-status-done-when-good-entry-and-no-waiting-markers
  (implies
   (and (good-snapshot-entry-p entry nbrs)
        (not (consp (snapshot-waiting-marker-from entry))))
   (equal (snapshot-status entry) :done))
  :hints
  (("Goal"
    :cases ((equal (snapshot-status entry) :checkpointing))
    :in-theory (disable good-channel-snapshot-record-p)))
  :rule-classes nil)

(defthm true-listp-when-not-consp-for-waiting-row
  (implies (not (consp x))
           (equal (true-listp x)
                  (equal x nil))))


(defthm snapshot-waiting-marker-from-is-nil-when-endp
  (let* ((p       (g i (procs st)))
         (entry   (snapshot-entry sid p))
         (waiting (snapshot-waiting-marker-from entry)))
    (implies
     (and (good-state-p st)
          (memberp i (proc-ids st))
          (memberp sid (snapshot-ids p))
          (not (consp waiting)))
     (equal waiting nil)))
  :rule-classes nil
  :hints
  (("Goal"
    :use
    ((:instance
      good-state-p-implies-true-listp-snapshot-waiting-marker-from))
    :in-theory
    (disable
     good-state-p
     good-state-p-implies-true-listp-snapshot-waiting-marker-from))))


(defthm completed-snapshot-p-when-cut-collection-complete
  (implies
   (and (good-state-p imp-st)
        (good-cut-meta-p m)
        (cut-meta-imp-consistent-p m imp-st)
        (checkpoint-collection-complete-p m)
        (memberp i (proc-ids imp-st)))
   (completed-snapshot-p (cm-sid m)
                         (g i (procs imp-st))))
:hints
(("Goal"
  :do-not-induct t
  :use
  ((:instance checkpoint-collection-complete-p-implies-process-cut-complete)

   (:instance cut-meta-imp-consistent-p-implies-target-sid-present-when-cut-taken)

   (:instance snapshot-waiting-row-agrees-when-cut-taken
              (ids (cm-proc-ids m))
              (sid (cm-sid m))
              (ps  (procs imp-st)))

   (:instance snapshot-waiting-marker-from-is-nil-when-endp
              (st  imp-st)
              (sid (cm-sid m)))

   (:instance good-proc-p-of-g-when-good-procs-p
              (ids     (proc-ids imp-st))
              (procs   (procs imp-st))
              (all-ids (proc-ids imp-st)))

   (:instance good-proc-p-implies-good-snapshot-entry-p-for-member
              (p   (g i (procs imp-st)))
              (ids (proc-ids imp-st))
              (sid (cm-sid m)))

   (:instance snapshot-status-done-when-good-entry-and-no-waiting-markers
              (entry (snapshot-entry (cm-sid m)
                                     (g i (procs imp-st))))
              (nbrs  (nbrs-from (g i (procs imp-st))))))

  :in-theory
  (disable good-cut-meta-p
           checkpoint-collection-complete-p
           cut-meta-imp-procs-consistent-p
           cut-meta-imp-initiator-consistent-p
           good-procs-p
           good-proc-p
           good-snapshot-entry-p
           good-channels-p
           nbrs-from-to-consistent-p
           nbrs-to-from-consistent-p
           all-initiators-stored-sids-have-smaller-counters-p))))



;;--------------------- Top Thm --------------------------------

(defthm completed-snapshot-p-at-checkpoint-end
  (implies
   (and (checkpoint-start-end-segment-p imp-st input-seg)
        (memberp i (proc-ids imp-st)))
   (let ((m       (checkpoint-segment-meta imp-st input-seg))
         (imp-end (run-imp imp-st input-seg)))
     (completed-snapshot-p (cm-sid m)
                           (g i (procs imp-end)))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance checkpoint-segment-final-state-and-meta-facts
                (st imp-st))
     (:instance completed-snapshot-p-when-cut-collection-complete
                (m      (checkpoint-segment-meta imp-st input-seg))
                (imp-st (run-imp imp-st input-seg))))
    :in-theory
    (disable checkpoint-start-end-segment-p
             checkpoint-segment-meta
             completed-snapshot-p
             good-state-p
             good-cut-meta-p
             cut-meta-imp-consistent-p
             checkpoint-collection-complete-p
             run-imp))))

;; We have proved the completed snapshot is true after checkpoint
;; completes.

;; Now, if that is true, then local correspondence remains true
;; if the imp is run with any legal inputs

(defthm one-process-local-snapshot-correspondence-preserved-by-run-imp
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)
    (memberp i (proc-ids imp-st))

    (completed-snapshot-p
     (cm-sid m)
     (g i (procs imp-st)))

    (one-process-local-snapshot-correspondence
     i m imp-st spec-st))

   (one-process-local-snapshot-correspondence
    i m
    (run-imp imp-st inputs)
    spec-st))
  :hints
  (("Goal"
    :use
    ((:instance
      completed-snapshot-entry-of-run-imp
      (st imp-st)
      (sid (cm-sid m))))
    :in-theory
    (disable
     good-state-p
     completed-snapshot-p
     legal-input-sequencep
     completed-snapshot-entry-of-run-imp
     run-imp)
    :do-not-induct t)))





(defthm processes-local-snapshot-correspondence-preserved-by-run-imp
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)
    (subset ids (proc-ids imp-st))

    (all-procs-have-completed-snapshot-p
     (cm-sid m) ids (procs imp-st))

    (processes-local-snapshot-correspondence
     ids m imp-st spec-st))

   (processes-local-snapshot-correspondence
    ids m
    (run-imp imp-st inputs)
    spec-st))
  :hints
  (("Goal"
    :induct
    (processes-local-snapshot-correspondence
     ids m imp-st spec-st)
    :in-theory
    (disable
     good-state-p
     completed-snapshot-p
     legal-input-sequencep
     one-process-local-snapshot-correspondence
     run-imp))))


;; Same theorem, lifted for state level predicate

;;-----------------------Top Level Thm-----------------------------------
(defthm all-processes-local-snapshot-correspondence-preserved-by-run-imp
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)

    (all-procs-have-completed-snapshot-p
     (cm-sid m)
     (proc-ids imp-st)
     (procs imp-st))

    (all-processes-local-snapshot-correspondence
     m imp-st spec-st))

   (all-processes-local-snapshot-correspondence
    m
    (run-imp imp-st inputs)
    spec-st))
  :hints
  (("Goal"
    :use
    ((:instance
      processes-local-snapshot-correspondence-preserved-by-run-imp
      (ids (proc-ids imp-st))))
    :in-theory
    (disable
     good-state-p
     legal-input-sequencep
     all-procs-have-completed-snapshot-p
     processes-local-snapshot-correspondence
     processes-local-snapshot-correspondence-preserved-by-run-imp
     run-imp)
    :do-not-induct t)))
;;--------------------------------------------------------------------


;; local-state correspondence is done, now channel correspondence



(defthm recorded-channel-msgs-of-run-imp-when-snapshot-completed
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)
    (memberp i (proc-ids imp-st))

    (completed-snapshot-p
     (cm-sid m)
     (g i (procs imp-st))))

   (equal
    (recorded-channel-msgs
     j i m (run-imp imp-st inputs))
    (recorded-channel-msgs
     j i m imp-st)))
  :hints
  (("Goal"
    :use
    ((:instance
      completed-snapshot-entry-of-run-imp
      (st imp-st)
      (sid (cm-sid m))))
    :in-theory
    (disable
     good-state-p
     completed-snapshot-p
     legal-input-sequencep
     cm-cut-not-taken-p
     completed-snapshot-entry-of-run-imp
     run-imp)
    :do-not-induct t)))


(defthm one-spec-channel-imp-snapshot-correspondence-preserved-by-run-imp
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)
    (memberp i (proc-ids imp-st))

    (completed-snapshot-p
     (cm-sid m)
     (g i (procs imp-st)))

    (one-spec-channel-imp-snapshot-correspondence
     j i m imp-st spec-st))

   (one-spec-channel-imp-snapshot-correspondence
    j i m
    (run-imp imp-st inputs)
    spec-st))
  :hints
  (("Goal"
    :in-theory
    (disable
     recorded-channel-msgs
     good-state-p
     completed-snapshot-p
     legal-input-sequencep
     run-imp)
    :do-not-induct t)))


(defthm incoming-spec-channels-imp-snapshot-correspondence-preserved-by-run-imp
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)
    (memberp i (proc-ids imp-st))

    (completed-snapshot-p
     (cm-sid m)
     (g i (procs imp-st)))

    (incoming-spec-channels-imp-snapshot-correspondence
     nbrs i m imp-st spec-st))

   (incoming-spec-channels-imp-snapshot-correspondence
    nbrs i m
    (run-imp imp-st inputs)
    spec-st))
  :hints
  (("Goal"
    :induct
    (incoming-spec-channels-imp-snapshot-correspondence
     nbrs i m imp-st spec-st)
    :in-theory
    (disable
     one-spec-channel-imp-snapshot-correspondence
     good-state-p
     completed-snapshot-p
     legal-input-sequencep
     run-imp))))


(defthm one-process-spec-channel-imp-snapshot-correspondence-preserved-by-run-imp
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)
    (memberp i (proc-ids imp-st))

    (completed-snapshot-p
     (cm-sid m)
     (g i (procs imp-st)))

    (one-process-spec-channel-imp-snapshot-correspondence
     i m imp-st spec-st))

   (one-process-spec-channel-imp-snapshot-correspondence
    i m
    (run-imp imp-st inputs)
    spec-st))
  :hints
  (("Goal"
    :in-theory
    (disable
     incoming-spec-channels-imp-snapshot-correspondence
     good-state-p
     completed-snapshot-p
     legal-input-sequencep
     run-imp)
    :do-not-induct t)))



(defthm processes-spec-channel-imp-snapshot-correspondence-preserved-by-run-imp
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)
    (subset ids (proc-ids imp-st))

    (all-procs-have-completed-snapshot-p
     (cm-sid m) ids (procs imp-st))

    (processes-spec-channel-imp-snapshot-correspondence
     ids m imp-st spec-st))

   (processes-spec-channel-imp-snapshot-correspondence
    ids m
    (run-imp imp-st inputs)
    spec-st))
  :hints
  (("Goal"
    :induct
    (processes-spec-channel-imp-snapshot-correspondence
     ids m imp-st spec-st)
    :in-theory
    (disable
     one-process-spec-channel-imp-snapshot-correspondence
     good-state-p
     completed-snapshot-p
     legal-input-sequencep
     run-imp))))



(defthm all-processes-spec-channel-imp-snapshot-correspondence-preserved-by-run-imp
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)

    (all-procs-have-completed-snapshot-p
     (cm-sid m)
     (proc-ids imp-st)
     (procs imp-st))

    (all-processes-spec-channel-imp-snapshot-correspondence
     m imp-st spec-st))

   (all-processes-spec-channel-imp-snapshot-correspondence
    m
    (run-imp imp-st inputs)
    spec-st))
  :hints
  (("Goal"
    :use
    ((:instance
      processes-spec-channel-imp-snapshot-correspondence-preserved-by-run-imp
      (ids (proc-ids imp-st))))
    :in-theory
    (disable
     good-state-p
     legal-input-sequencep
     all-procs-have-completed-snapshot-p
     processes-spec-channel-imp-snapshot-correspondence
     processes-spec-channel-imp-snapshot-correspondence-preserved-by-run-imp
     run-imp)
    :do-not-induct t)))


;; both theorems combined together for the state level predicates

;; ---------------------------------Top Level THm--------------------------
(defthm completed-checkpoint-spec-snapshot-correspondence-preserved-by-run-imp
  (implies
   (and
    (good-state-p imp-st)
    (legal-input-sequencep imp-st inputs)

    (all-procs-have-completed-snapshot-p
     (cm-sid m)
     (proc-ids imp-st)
     (procs imp-st))

    (all-processes-local-snapshot-correspondence
     m imp-st spec-st)

    (all-processes-spec-channel-imp-snapshot-correspondence
     m imp-st spec-st))

   (and
    (all-processes-local-snapshot-correspondence
     m
     (run-imp imp-st inputs)
     spec-st)

    (all-processes-spec-channel-imp-snapshot-correspondence
     m
     (run-imp imp-st inputs)
     spec-st)))

  :hints
  (("Goal"
    :use
    (all-processes-local-snapshot-correspondence-preserved-by-run-imp

     all-processes-spec-channel-imp-snapshot-correspondence-preserved-by-run-imp)

    :in-theory
    (disable
     all-processes-local-snapshot-correspondence-preserved-by-run-imp
     all-processes-spec-channel-imp-snapshot-correspondence-preserved-by-run-imp
     all-processes-local-snapshot-correspondence
     all-processes-spec-channel-imp-snapshot-correspondence
     all-procs-have-completed-snapshot-p
     good-state-p
     legal-input-sequencep
     run-imp)
    :do-not-induct t)))
;; ----------------------------------------------------------------


;; Okay, we have proved correspondence is preserved with spec-st
;; and imp if run with inputs.

;; We start with main recorvery portion,
;; On a recovery input, a process takes the latest snapshot entry
;; and uses replay-channel-snapshots, where, local state is updated
;; for each incoming channel, then in neighbour order.

;; In this implementation side,
;;   a process upon receiving recorver input runs,
;;        replay-channel-snapshots(local-state channel-snaps nbrs-from)
;;        for each nbr, replay-msgs-on-channel (local-state msgs j)
;;
;; In spec side, we collected the receive inputs and stored them in
;; neighbour order. When we create generate-segment-inputs, we store
;; receive inputs for all process in process id order. For each process
;; the inputs are appended in neighbour order.
;;
;; We will start simple,
;; We will prove that,
;;    (g local (g i (run-spec(spec-st, replay-inputs-for-one-proc(i nbr cm-meta)))
;;    (replay-channel-snapshots local-state channel-snaps nbrs-from)
;;
;;
;; To prove that, we will first need a predicate for process i,
;; such that the local-state of the spec process i is same as this local state,
;; nbrs-from are equal, and channel-snaps are equal to the msgs in the incoming
;; channel. 
;; This is needed because the replay-channel-snapshots function used in the
;; implementation state upon recovering takes in local state and channel msgs
;; saved in that snapshot entry



(defun one-process-channel-snapshot-spec-equivalent-p
    (i nbrs-from channel-snaps spec-st)
  (if (endp nbrs-from)
      t
    (and
     (equal
      (g (first nbrs-from) channel-snaps)
      (channel-state
       (first nbrs-from) i (channels spec-st)))

     (one-process-channel-snapshot-spec-equivalent-p
      i (rest nbrs-from) channel-snaps spec-st))))

;; Combined predicate

(defun one-process-snapshot-spec-equivalent-p
    (i snap-local-state channel-snaps nbrs-from spec-st)
  (let ((p (g i (procs spec-st))))
    (and
     (equal snap-local-state (local-state p))

     (equal nbrs-from (nbrs-from p))

     (one-process-channel-snapshot-spec-equivalent-p
      i nbrs-from channel-snaps spec-st))))


;; But before, We need another thing, that is the number of recorded messages
;; in the snapshots for each incoming channel, is the same as number of
;; receive inputs stored for each channel in the cut meta data. This will
;; prove that the receive inputs all will remain legal. And after executing
;; all the receive inputs, all channels will be empty. This is probably the
;; easier route.
;;I proved them, and put them in an earlier book. Those theorems are not
;; needed right now, I will need them I compose all pieces together.

;; I will now go back to proving replay-channel-snapshots.


(defun one-process-receive-inputs-for-channels-p
    (i nbrs-from cm-meta)
  (if (endp nbrs-from)
      t
    (let ((j (first nbrs-from)))
      (and
       (receive-inputs-for-channel-p
        (cm-after-cut-receives-get cm-meta i j)
        i j)
       (one-process-receive-inputs-for-channels-p
        i (rest nbrs-from) cm-meta)))))


(defthm local-state-after-replay-inputs-for-one-channel
  (let ((msgs (channel-state j i (channels spec-st))))
    (implies
     (and (receive-inputs-for-channel-p inputs i j)
          (good-normal-msg-list-p msgs)
          (equal (len inputs) (len msgs)))
     (equal
      (local-state (g i (procs (run-spec spec-st inputs))))
      (replay-msgs-on-channel
       (local-state (g i (procs spec-st))) msgs j))))
  :hints
  (("Goal" :induct (run-spec spec-st inputs))))

(defthm other-incoming-channel-after-replay-inputs-for-one-channel
  (implies
   (and (receive-inputs-for-channel-p inputs i j)
        (not (equal k j)))
   (equal
    (channel-state k i (channels (run-spec spec-st inputs)))
    (channel-state k i (channels spec-st))))
  :hints
  (("Goal" :induct (run-spec spec-st inputs))))


(defthm run-spec-of-append-for-process-replay
  (equal (run-spec st (append xs ys))
         (run-spec (run-spec st xs) ys))
  :hints
  (("Goal" :induct (run-spec st xs))))


(defun one-process-replay-induct (i remaining cm-meta spec-st)
  (declare (xargs :measure (len remaining)))
  (if (endp remaining)
      spec-st
    (one-process-replay-induct
     i (rest remaining) cm-meta
     (run-spec
      spec-st
      (cm-after-cut-receives-get cm-meta i (first remaining))))))

(defthm remaining-channel-snapshots-after-one-channel-replay
  (implies
   (and (one-process-channel-snapshot-spec-equivalent-p
         i remaining channel-snaps spec-st)
        (receive-inputs-for-channel-p inputs i j)
        (not (memberp j remaining)))
   (one-process-channel-snapshot-spec-equivalent-p
    i remaining channel-snaps (run-spec spec-st inputs)))
  :hints
  (("Goal"
    :induct (one-process-channel-snapshot-spec-equivalent-p
             i remaining channel-snaps spec-st)
    :in-theory (disable run-spec receive-inputs-for-channel-p))))




(defthm local-state-after-replay-inputs-for-remaining-neighbors
  (implies
   (and
    (one-process-channel-snapshot-spec-equivalent-p
     i remaining channel-snaps spec-st)
    (uniquep remaining)
    (good-channel-snapshot-record-p remaining channel-snaps)
    (one-process-replay-input-count-consistent-p
     i remaining channel-snaps cm-meta)
    (one-process-receive-inputs-for-channels-p
     i remaining cm-meta))
   (equal
    (local-state
     (g i (procs
           (run-spec
            spec-st
            (replay-inputs-for-one-proc i remaining cm-meta)))))
    (replay-channel-snapshots
     (local-state (g i (procs spec-st)))
     channel-snaps remaining)))
:hints
(("Goal"
  :induct (one-process-replay-induct i remaining cm-meta spec-st)
  :in-theory (disable run-spec
                      replay-msgs-on-channel
                      cm-after-cut-receives-get
                      receive-inputs-for-channel-p))
 ("Subgoal *1/2.2"
 :use ((:instance remaining-channel-snapshots-after-one-channel-replay
                  (remaining (cdr remaining))
                  (j (car remaining))
                  (inputs (cm-after-cut-receives-get
                           cm-meta i (car remaining))))))

 ("Subgoal *1/2.1"
  :expand
  ((replay-channel-snapshots
    (g :local-state (g i (g :procs spec-st)))
    channel-snaps
    remaining))
  :use
  ((:instance local-state-after-replay-inputs-for-one-channel
              (j (car remaining))
              (inputs (cm-after-cut-receives-get
                       cm-meta i (car remaining))))))

 ("Subgoal *1/1"
  :expand ((run-spec spec-st nil)))))





(defthm local-state-after-replay-inputs-for-one-proc
  (implies
   (and
    (one-process-snapshot-spec-equivalent-p
     i snap-local-state channel-snaps nbrs-from spec-st)
    (uniquep nbrs-from)
    (good-channel-snapshot-record-p nbrs-from channel-snaps)
    (one-process-replay-input-count-consistent-p
     i nbrs-from channel-snaps cm-meta)
    (one-process-receive-inputs-for-channels-p
     i nbrs-from cm-meta))
   (equal
    (local-state
     (g i (procs
           (run-spec
            spec-st
            (replay-inputs-for-one-proc i nbrs-from cm-meta)))))
    (replay-channel-snapshots
     snap-local-state channel-snaps nbrs-from)))
 ; :rule-classes nil
  :hints
(("Goal"
  :use ((:instance local-state-after-replay-inputs-for-remaining-neighbors
                   (remaining nbrs-from)))
  :in-theory (disable run-spec
                      replay-inputs-for-one-proc
                      replay-channel-snapshots))))

;; We have proved for one process, We will lift for one process but
;; within a state and using replay-inputs for all process.

;; predicate saying the inputs stored in the meta are all receive inputs

(defun all-process-receive-inputs-for-channels-p
    (proc-ids procs cm-meta)
  (if (endp proc-ids)
      t
    (let* ((k (first proc-ids))
           (nbrs (nbrs-from (g k procs))))
      (and
       (one-process-receive-inputs-for-channels-p k nbrs cm-meta)
       (all-process-receive-inputs-for-channels-p
        (rest proc-ids) procs cm-meta)))))


(defthm other-process-lookups-after-one-channel-replay
  (implies
   (and (not (equal i k))
        (receive-inputs-for-channel-p inputs k j))
   (let ((next-st (run-spec spec-st inputs)))
     (and
      (equal (g i (procs next-st))
             (g i (procs spec-st)))
      (equal (g i (channels next-st))
             (g i (channels spec-st))))))
  :hints
  (("Goal" :induct (run-spec spec-st inputs))))

(defthm other-process-lookups-after-one-process-replay
  (implies
   (and (not (equal i k))
        (one-process-receive-inputs-for-channels-p
         k nbrs cm-meta))
   (let ((next-st
          (run-spec
           spec-st
           (replay-inputs-for-one-proc k nbrs cm-meta))))
     (and
      (equal (g i (procs next-st))
             (g i (procs spec-st)))
      (equal (g i (channels next-st))
             (g i (channels spec-st))))))
  :hints
  (("Goal"
    :induct (one-process-replay-induct k nbrs cm-meta spec-st)
    :expand ((run-spec spec-st nil))
    :in-theory (disable run-spec
                        cm-after-cut-receives-get
                        receive-inputs-for-channel-p))))

(defthm one-process-channel-snapshot-spec-equivalent-p-of-equal-row
  (implies
   (equal (g i (channels new-st))
          (g i (channels old-st)))
   (equal
    (one-process-channel-snapshot-spec-equivalent-p
     i nbrs channel-snaps new-st)
    (one-process-channel-snapshot-spec-equivalent-p
     i nbrs channel-snaps old-st)))
  :hints
  (("Goal"
    :induct (one-process-channel-snapshot-spec-equivalent-p
             i nbrs channel-snaps new-st))))


(defun replay-inputs-from-cut-meta-aux-induct
    (proc-ids procs cm-meta spec-st)
  (declare (xargs :measure (len proc-ids)))
  (if (endp proc-ids)
      spec-st
    (let* ((k (first proc-ids))
           (nbrs (nbrs-from (g k procs)))
           (next-st
            (run-spec
             spec-st
             (replay-inputs-for-one-proc k nbrs cm-meta))))
      (replay-inputs-from-cut-meta-aux-induct
       (rest proc-ids) procs cm-meta next-st))))

(defthm channel-snapshot-equivalence-after-other-process-replay
  (implies
   (and (not (equal i k))
        (one-process-receive-inputs-for-channels-p
         k k-nbrs cm-meta))
   (equal
    (one-process-channel-snapshot-spec-equivalent-p
     i i-nbrs channel-snaps
     (run-spec spec-st
               (replay-inputs-for-one-proc k k-nbrs cm-meta)))
    (one-process-channel-snapshot-spec-equivalent-p
     i i-nbrs channel-snaps spec-st)))
  :hints
  (("Goal"
    :use
    ((:instance one-process-channel-snapshot-spec-equivalent-p-of-equal-row
                (nbrs i-nbrs)
                (old-st spec-st)
                (new-st
                 (run-spec
                  spec-st
                  (replay-inputs-for-one-proc k k-nbrs cm-meta))))
     (:instance other-process-lookups-after-one-process-replay
                (nbrs k-nbrs)))
    :in-theory
    (disable one-process-channel-snapshot-spec-equivalent-p
             one-process-receive-inputs-for-channels-p
             other-process-lookups-after-one-process-replay
             replay-inputs-for-one-proc
             run-spec))))


(defthm local-state-after-replay-inputs-from-cut-meta-aux
  (let ((nbrs (nbrs-from (g i procs))))
    (implies
     (and
      (uniquep proc-ids)
      (all-process-receive-inputs-for-channels-p
       proc-ids procs cm-meta)
      (implies
       (memberp i proc-ids)
       (and
        (one-process-snapshot-spec-equivalent-p
         i snap-local-state channel-snaps nbrs spec-st)
        (uniquep nbrs)
        (good-channel-snapshot-record-p nbrs channel-snaps)
        (one-process-replay-input-count-consistent-p
         i nbrs channel-snaps cm-meta))))
     (equal
      (local-state
       (g i (procs
             (run-spec
              spec-st
              (replay-inputs-from-cut-meta-aux
               proc-ids procs cm-meta)))))
      (if (memberp i proc-ids)
          (replay-channel-snapshots
           snap-local-state channel-snaps nbrs)
        (local-state (g i (procs spec-st)))))))
  :hints
  (("Subgoal *1/2" :cases ((equal i (car proc-ids))))
   ("Goal"
    :induct
    (replay-inputs-from-cut-meta-aux-induct
     proc-ids procs cm-meta spec-st)
    :expand ((run-spec spec-st nil))
    :in-theory (disable run-spec
                        replay-inputs-for-one-proc
                        replay-channel-snapshots))))




;;
(defthm local-state-after-replay-inputs-from-cut-meta
  (let* ((ids  (cm-proc-ids cm-meta))
         (ps   (procs st))
         (nbrs (nbrs-from (g i ps))))
    (implies
     (and
      (memberp i ids)
      (uniquep ids)
      (all-process-receive-inputs-for-channels-p ids ps cm-meta)
      (one-process-snapshot-spec-equivalent-p
       i snap-local-state channel-snaps nbrs spec-st)
      (uniquep nbrs)
      (good-channel-snapshot-record-p nbrs channel-snaps)
      (one-process-replay-input-count-consistent-p
       i nbrs channel-snaps cm-meta))
     (equal
      (local-state
       (g i (procs
             (run-spec spec-st
                       (replay-inputs-from-cut-meta st cm-meta)))))
      (replay-channel-snapshots
       snap-local-state channel-snaps nbrs))))
  :hints
  (("Goal"
    :use ((:instance local-state-after-replay-inputs-from-cut-meta-aux
                     (proc-ids (cm-proc-ids cm-meta))
                     (procs (procs st))))
    :in-theory
    (disable replay-inputs-from-cut-meta-aux
             run-spec
             replay-channel-snapshots
             all-process-receive-inputs-for-channels-p
             one-process-snapshot-spec-equivalent-p
             one-process-replay-input-count-consistent-p
             good-channel-snapshot-record-p))))





;; We now want to relate the local-state of spec to the local state
;; of a process in implementation after a recovery. We define a
;; a predicate under which a new input causes a process to take
;; a recovery branch for a particular snapshot ID.

;; (defun starts-recovery-replay-for-sid-p (imp-st input sid)
;;   (let* ((i (pid input))
;;          (p (g i (procs imp-st))))
;;     (case (ttype input)
;;       (:recover
;;        (equal (car (snapshot-ids p)) sid))
;;       (:receive
;;        (let ((msg (get-msg-from-channel
;;                    (sender input) i (channels imp-st))))
;;          (and (equal (proc-status p) :normal)
;;               (equal (msg-type msg) :recovery)
;;               (equal (g :sid msg) sid))))
;;       (otherwise nil))))


(defun starts-recovery-replay-for-sid-p (imp-st input sid)
  (let* ((i (pid input))
         (p (g i (procs imp-st))))
    (case (ttype input)
      (:recover
       (equal (car (snapshot-ids p)) sid))
      (:receive
       (let ((msg (get-msg-from-channel
                   (sender input) i (channels imp-st))))
         (and (or (equal (proc-status p) :normal)
                  (equal (proc-status p) :crashed))
              (equal (msg-type msg) :recovery)
              (equal (g :sid msg) sid))))
      (otherwise nil))))


;; We state under this predicate, the local state after
;; input is equal to the replay-channel-snapshots function

(defthm local-state-after-starting-recovery-replay
  (let* ((i     (pid input))
         (p     (g i (procs imp-st)))
         (entry (snapshot-entry sid p)))
    (implies
     (and (good-state-p imp-st)
          (legal-inputp imp-st input)
          (starts-recovery-replay-for-sid-p imp-st input sid))
     (equal
      (local-state (g i (procs (system-step imp-st input))))
      (replay-channel-snapshots
       (snapshot-local-snap-shot entry)
       (snapshot-channel-snapshots entry)
       (nbrs-from p)))))
  :hints (("Goal" :cases ((equal (ttype input) :recover))))
  :rule-classes nil)




(defthm recovery-step-local-state-agrees-with-spec-replay
  (let* ((i             (pid input))
         (ps            (procs imp-st))
         (p             (g i ps))
         (nbrs          (nbrs-from p))
         (ids           (cm-proc-ids cm-meta))
         (sid           (cm-sid cm-meta))
         (entry         (snapshot-entry sid p))
         (snap-local    (snapshot-local-snap-shot entry))
         (channel-snaps (snapshot-channel-snapshots entry)))
    (implies
     (and
      (good-state-p imp-st)
      (legal-inputp imp-st input)
      (starts-recovery-replay-for-sid-p imp-st input sid)

      (memberp i ids)
      (uniquep ids)
      (all-process-receive-inputs-for-channels-p ids ps cm-meta)
      (one-process-snapshot-spec-equivalent-p
       i snap-local channel-snaps nbrs spec-st)
      (uniquep nbrs)
      (good-channel-snapshot-record-p nbrs channel-snaps)
      (one-process-replay-input-count-consistent-p
       i nbrs channel-snaps cm-meta))

     (equal
      (local-state (g i (procs (system-step imp-st input))))
      (local-state
       (g i (procs
             (run-spec
              spec-st
              (replay-inputs-from-cut-meta imp-st cm-meta))))))))
  :hints
  (("Goal"
    :use
    ((:instance local-state-after-starting-recovery-replay
                (sid (cm-sid cm-meta)))
     (:instance local-state-after-replay-inputs-from-cut-meta
                (st imp-st)
                (i (pid input))
                (snap-local-state
                 (snapshot-local-snap-shot
                  (snapshot-entry (cm-sid cm-meta)
                                  (g (pid input) (procs imp-st)))))
                (channel-snaps
                 (snapshot-channel-snapshots
                  (snapshot-entry (cm-sid cm-meta)
                                  (g (pid input) (procs imp-st)))))))
    :in-theory
    (disable system-step
	     good-state-p
             run-spec
             replay-inputs-from-cut-meta
             replay-channel-snapshots
             starts-recovery-replay-for-sid-p
             one-process-snapshot-spec-equivalent-p
             all-process-receive-inputs-for-channels-p
             one-process-replay-input-count-consistent-p
             good-channel-snapshot-record-p)))
  :rule-classes nil)


(defthm pid-memberp-when-legal-input-starts-recovery-replay
  (implies
   (and (legal-inputp imp-st input)
        (starts-recovery-replay-for-sid-p imp-st input sid))
   (memberp (pid input) (proc-ids imp-st)))
  :hints
  (("Goal"
    :cases ((equal (ttype input) :recover))
    :expand ((legal-inputp imp-st input)
             (starts-recovery-replay-for-sid-p imp-st input sid))
    :in-theory
    (disable memberp
             any-proc-recovering-p
             any-proc-checkpointing-p
             all-procs-have-snapshot-id-p)))
  :rule-classes nil)

(defthm good-channel-snapshot-record-p-of-member-snapshot
  (implies
   (and (good-snapshots-p sids p nbrs ids)
        (memberp sid sids))
   (good-channel-snapshot-record-p
    nbrs
    (snapshot-channel-snapshots (snapshot-entry sid p))))
  :hints
  (("Goal"
    :induct (good-snapshots-p sids p nbrs ids)
    :in-theory (disable good-channel-snapshot-record-p)))
  :rule-classes nil)

(defthm selected-recovery-sid-is-stored-at-receiver
  (let* ((i (pid input))
         (p (g i (procs imp-st))))
    (implies
     (and (good-state-p imp-st)
          (legal-inputp imp-st input)
          (starts-recovery-replay-for-sid-p imp-st input sid))
     (memberp sid (snapshot-ids p))))
  :hints
  (("Goal"
    :cases ((equal (ttype input) :recover))
    :expand ((legal-inputp imp-st input)
             (starts-recovery-replay-for-sid-p imp-st input sid))
    :use
    ((:instance good-state-p-implies-recovery-head-sid-known-by-all-procs
                (st imp-st)
                (i (pid input))
                (j (sender input)))
     (:instance all-procs-have-snapshot-id-p-when-memberp
                (ids (proc-ids imp-st))
                (procs (procs imp-st))
                (i (pid input))))
    :in-theory
    (disable good-state-p
             memberp
             get-msg-from-channel
             all-procs-have-snapshot-id-p
             any-proc-recovering-p
             any-proc-checkpointing-p)))
  :rule-classes nil)


(defthm recovery-step-local-state-agrees-with-spec-replay-when-good-state
  (let* ((i             (pid input))
         (ps            (procs imp-st))
         (p             (g i ps))
         (nbrs          (nbrs-from p))
         (sid           (cm-sid cm-meta))
         (entry         (snapshot-entry sid p))
         (snap-local    (snapshot-local-snap-shot entry))
         (channel-snaps (snapshot-channel-snapshots entry)))
    (implies
     (and
      (good-state-p imp-st)
      (legal-inputp imp-st input)
      (starts-recovery-replay-for-sid-p imp-st input sid)

      (equal (cm-proc-ids cm-meta) (proc-ids imp-st))
      (all-process-receive-inputs-for-channels-p
       (proc-ids imp-st) ps cm-meta)
      (one-process-snapshot-spec-equivalent-p
       i snap-local channel-snaps nbrs spec-st)
      (one-process-replay-input-count-consistent-p
       i nbrs channel-snaps cm-meta))

     (equal
      (local-state (g i (procs (system-step imp-st input))))
      (local-state
       (g i (procs
             (run-spec spec-st
                       (replay-inputs-from-cut-meta imp-st cm-meta))))))))

  :hints
(("Goal"
  :use
  ((:instance recovery-step-local-state-agrees-with-spec-replay)
   (:instance pid-memberp-when-legal-input-starts-recovery-replay
              (sid (cm-sid cm-meta)))
   (:instance selected-recovery-sid-is-stored-at-receiver
           (sid (cm-sid cm-meta)))

   (:instance good-channel-snapshot-record-p-of-member-snapshot
              (sid  (cm-sid cm-meta))
              (sids (snapshot-ids (g (pid input) (procs imp-st))))
              (p    (g (pid input) (procs imp-st)))
              (nbrs (nbrs-from (g (pid input) (procs imp-st))))
              (ids  (cm-proc-ids cm-meta)))
   (:instance good-proc-p-of-g-when-good-procs-p
              (ids     (proc-ids imp-st))
              (procs   (procs imp-st))
              (all-ids (proc-ids imp-st))
              (i       (pid input))))
  :in-theory
  (disable
   all-initiators-stored-sids-have-smaller-counters-p
   good-procs-p
   nbrs-from-to-consistent-p
   nbrs-to-from-consistent-p
   good-channels-p
   uniquep
   system-step
   run-spec
   legal-inputp
   starts-recovery-replay-for-sid-p
   replay-inputs-from-cut-meta
   all-process-receive-inputs-for-channels-p
   one-process-snapshot-spec-equivalent-p
   one-process-replay-input-count-consistent-p))))


;; Okay, we have the proved the main theorem linking local-state of
;; a spec process after running the inputs created by
;; replay-inputs-from-cut-meta and local-state of implementation
;; process after recovery. The main link between their starting
;; state is the one-process-snapshot-spec-equivalent-p predicate
;; which states the local-state and channel snaps agree with
;; the local states and channel msgs in spec.

;; Now, we want to compose the theorems. We need couple of things
;;   After a checkpoint completes,
;;      (all-process-receive-inputs-for-channels-p ids ps cm-meta)
;;      (one-process-replay-input-count-consistent-p
;;                                    i nbrs channel-snaps cm-meta))
;;      (one-process-snapshot-spec-equivalent-p
;;                          i snap-local channel-snaps nbrs spec-st)
;;
;; These facts are true after checkpoint completes (pending proof).
;; Also We need to prove
;; that they remain true coming out checkpoint, and the implementation
;; runs from arbitrary legal input but no recovery activity (new checkpoint
;; can start though)
;;
;;

;; one-process-snapshot-spec-equivalent has channel-snapshot-spec-equivalent
;; within it.

;; We prove a simple fact that the channel part becomes true when
;; a process first takes cut in the implementation state (even if others
;; have not yet).
;; Our hypothesis have incoming-spec-channels-imp-snapshot-correspondence
;; which is true from the start of the checkpoint and remains true
;; throughout the checkpoint

(defthm channel-snapshot-spec-equivalent-p-when-cut-taken
  (implies
   (and
    (not (cm-cut-not-taken-p m i))
    (incoming-spec-channels-imp-snapshot-correspondence
     nbrs i m imp-st spec-st))
   (one-process-channel-snapshot-spec-equivalent-p
    i
    nbrs
    (snapshot-channel-snapshots
     (snapshot-entry (cm-sid m) (g i (procs imp-st))))
    spec-st))
  :hints
  (("Goal"
    :induct
    (incoming-spec-channels-imp-snapshot-correspondence
     nbrs i m imp-st spec-st)
    :in-theory (disable cm-cut-not-taken-p)))
  :rule-classes nil)

;; snapshot-correspondences-for-member-process
;;
;; Extract the process level predicates from the state level
;; predicates 

(defthm snapshot-correspondences-for-member-process
  (implies
   (and
    (memberp i ids)
    (processes-local-snapshot-correspondence
     ids m imp-st spec-st)
    (processes-spec-channel-imp-snapshot-correspondence
     ids m imp-st spec-st))
   (and
    (one-process-local-snapshot-correspondence
     i m imp-st spec-st)
    (one-process-spec-channel-imp-snapshot-correspondence
     i m imp-st spec-st)))
  :hints
  (("Goal"
    :induct
    (processes-spec-channel-imp-snapshot-correspondence
     ids m imp-st spec-st)
    :in-theory
    (disable one-process-local-snapshot-correspondence
             one-process-spec-channel-imp-snapshot-correspondence)))
  :rule-classes nil)


;; We now connect the correspondence predicates with the
;; one-process-snapshot-spec-equivalent-p, which is used in the
;; replay theorems after the process has taken its cut.
;;
;; So, that when the checkpoint completes, we can say
;; that the predicate will remain true.

(defthm one-process-snapshot-spec-equivalent-p-from-cut-correspondence
  (let* ((p     (g i (procs imp-st)))
         (nbrs  (nbrs-from p))
         (entry (snapshot-entry (cm-sid m) p)))
    (implies
     (and
      (memberp i (proc-ids imp-st))
      (not (cm-cut-not-taken-p m i))
      (equal nbrs (nbrs-from (g i (procs spec-st))))
      (all-processes-local-snapshot-correspondence
       m imp-st spec-st)
      (all-processes-spec-channel-imp-snapshot-correspondence
       m imp-st spec-st))
     (one-process-snapshot-spec-equivalent-p
      i
      (snapshot-local-snap-shot entry)
      (snapshot-channel-snapshots entry)
      nbrs
      spec-st)))
  :hints
  (("Goal"
    :use
    ((:instance snapshot-correspondences-for-member-process
                (ids (proc-ids imp-st)))
     (:instance channel-snapshot-spec-equivalent-p-when-cut-taken
                (nbrs (nbrs-from (g i (procs imp-st))))))
    :in-theory
    (disable cm-cut-not-taken-p
             processes-local-snapshot-correspondence
             processes-spec-channel-imp-snapshot-correspondence
             incoming-spec-channels-imp-snapshot-correspondence
             one-process-channel-snapshot-spec-equivalent-p)))
  :rule-classes nil)



;; Extract the incoming-neighbor equality for one process in IDS.
;; We need these facts because we need equal neighbours for
;; spec and imp process

(defthm nbrs-from-of-spec-proc-when-procs-equivalent-p
  (implies
   (and (procs-equivalent-p ids imp-procs spec-procs)
        (memberp i ids))
   (equal (nbrs-from (g i spec-procs))
          (nbrs-from (g i imp-procs))))
  :hints
  (("Goal"
    :induct (procs-equivalent-p ids imp-procs spec-procs))))

(defthm nbrs-from-of-spec-proc-when-imp-spec-equivalent-p
  (implies
   (and (imp-spec-equivalent-p imp-st spec-st)
        (memberp i (proc-ids spec-st)))
   (equal (nbrs-from (g i (procs spec-st)))
          (nbrs-from (g i (procs imp-st)))))
  :hints
  (("Goal"
    :use
    ((:instance nbrs-from-of-spec-proc-when-procs-equivalent-p
                (ids (proc-ids imp-st))
                (imp-procs (procs imp-st))
                (spec-procs (procs spec-st))))
    :in-theory
    (disable procs-equivalent-p
             imp-spec-channels-equivalent-p
             nbrs-from-of-spec-proc-when-procs-equivalent-p))))



;; We need lemma saying after checkpoint completes,
;; no process i is in cut-not-taken list in the meta


;; Processing an input may update the cut information, but every
;; update still refers to the same checkpoint.
(defthm cm-sid-of-process-cut-step-for-checkpoint-end
  (equal (cm-sid (process-cut-step input st m))
         (cm-sid m)))

;; Lift SID preservation through the scan, including its early exit.
(defthm cm-sid-of-scan-until-checkpoint-done-for-checkpoint-end
  (equal (cm-sid (scan-until-checkpoint-done inputs st m))
         (cm-sid m))
  :hints
  (("Goal"
    :induct (scan-until-checkpoint-done inputs st m)
    :in-theory
    (disable process-cut-step
             system-step
             checkpoint-collection-complete-p))))

;; A segment beginning with :start-checkpoint targets the SID built
;; from the initiator and counter. This rules out the :init branch
;; of checkpoint-collection-complete-p.
(defthm checkpoint-segment-meta-sid-is-not-init
  (not (equal (cm-sid (checkpoint-segment-meta st input-seg))
              :init))
  :hints
  (("Goal"
    :in-theory
    (disable scan-until-checkpoint-done
             process-cut-step
             system-step))))

(defthm no-member-of-cut-not-taken-at-checkpoint-end
  (implies
   (checkpoint-start-end-segment-p st input-seg)
   (not (memberp i
                 (g :cut-not-taken
                    (checkpoint-segment-meta st input-seg)))))
  :hints
  (("Goal"
    :use ((:instance checkpoint-segment-meta-sid-is-not-init))
    :in-theory
    (disable checkpoint-segment-meta
             checkpoint-segment-meta-sid-is-not-init
             checkpoint-completes-at-segment-end-p
             checkpoint-segment-initial-meta
             all-waiting-marker-empty-p
             good-state-p
             legal-input-sequencep
             recovery-free-state-p
             cl-checkpoint-body-inputs-p))))

;; process ids remain unchanged by run-imp or run-spec
(defthm proc-ids-preserved-by-spec-step
  (equal (proc-ids (spec-step spec-st input))
         (proc-ids spec-st)))

(defthm proc-ids-preserved-by-run-spec
  (equal (proc-ids (run-spec spec-st inputs))
         (proc-ids spec-st))
  :hints
  (("Goal"
    :induct (run-spec spec-st inputs)
    :in-theory (disable spec-step))))


;;  checkpoint scan establishes one-process-snapshot-spec-equivalent-p

(defthm one-process-snapshot-spec-equivalent-p-at-checkpoint-end
  (implies
   (and
    (checkpoint-start-end-segment-p imp-st input-seg)
    (good-spec-state-p spec-st)
    (imp-spec-equivalent-p imp-st spec-st)
    (memberp i (proc-ids imp-st)))
   (let* ((m       (checkpoint-segment-meta imp-st input-seg))
          (imp-end (run-imp imp-st input-seg))
          (spec-at-cut
           (run-spec
            spec-st
            (convert-to-spec-compatible-input-sequence
             imp-st (cm-before-cut-input-sequence m))))
          (p       (g i (procs imp-end)))
          (entry   (snapshot-entry (cm-sid m) p)))
     (one-process-snapshot-spec-equivalent-p
      i
      (snapshot-local-snap-shot entry)
      (snapshot-channel-snapshots entry)
      (nbrs-from p)
      spec-at-cut)))
:hints
(("Goal"
  :do-not-induct t
  :use
  ((:instance indexed-snapshot-checkpoint-segment-scan-facts
              (st imp-st))
   (:instance no-member-of-cut-not-taken-at-checkpoint-end
           (st imp-st))
   (:instance nbrs-from-of-spec-proc-when-imp-spec-equivalent-p
           (imp-st
            (run-imp
             imp-st
             (cm-before-cut-input-sequence
              (checkpoint-segment-meta imp-st input-seg))))
           (spec-st
            (run-spec
             spec-st
             (convert-to-spec-compatible-input-sequence
              imp-st
              (cm-before-cut-input-sequence
               (checkpoint-segment-meta imp-st input-seg))))))

   (:instance checkpoint-indexed-scan-spec-local-snapshot-correspondence)

   (:instance checkpoint-indexed-scan-spec-channel-snapshot-correspondence)

   (:instance imp-spec-remains-equivalent-with-before-cut-inputs-collected-by-scan)

   (:instance one-process-snapshot-spec-equivalent-p-from-cut-correspondence
              (m (checkpoint-segment-meta imp-st input-seg))
              (imp-st (run-imp imp-st input-seg))
              (spec-st
               (run-spec
                spec-st
                (convert-to-spec-compatible-input-sequence
                 imp-st
                 (cm-before-cut-input-sequence
                  (checkpoint-segment-meta imp-st input-seg)))))))

  :in-theory
  (disable checkpoint-start-end-segment-p
           checkpoint-segment-meta
           checkpoint-segment-sid
           checkpoint-segment-initiator
           scan-until-checkpoint-done-with-index
           cm-before-cut-input-sequence
           convert-to-spec-compatible-input-sequence
           run-imp-trace
           run-imp
           run-imp-when-consp
           run-spec
           system-step
           good-state-p
           good-spec-state-p
           imp-spec-equivalent-p
           all-processes-local-snapshot-correspondence
           all-processes-spec-channel-imp-snapshot-correspondence
           one-process-snapshot-spec-equivalent-p))))



;; Okay, we have proved after the checkpoint completes, the imp-st
;; the spec-st run with before-cut inputs , the one-process-snapshot-spec
;; predicate is true.
;; Now, we need to prove that this will remain true if the implementation
;; is run with some arbitrary non recovery inputs.


;; IMP-ST is the implementation state at checkpoint completion.
;; SPEC-AT-CUT is the spec state obtained from the before-cut inputs.
;; Execute LATER-INPUTS only on the implementation side.

(defthm one-process-snapshot-spec-equivalent-p-preserved-by-run-imp
  (let* ((p     (g i (procs imp-st)))
         (entry (snapshot-entry sid p)))
    (implies
     (and
      (good-state-p imp-st)
      (legal-input-sequencep imp-st later-inputs)
      (memberp i (proc-ids imp-st))
      (completed-snapshot-p sid p)
      (one-process-snapshot-spec-equivalent-p
       i
       (snapshot-local-snap-shot entry)
       (snapshot-channel-snapshots entry)
       (nbrs-from p)
       spec-at-cut))

     (let* ((imp-next   (run-imp imp-st later-inputs))
            (p-next     (g i (procs imp-next)))
            (entry-next (snapshot-entry sid p-next)))
       (one-process-snapshot-spec-equivalent-p
        i
        (snapshot-local-snap-shot entry-next)
        (snapshot-channel-snapshots entry-next)
        (nbrs-from p-next)
        spec-at-cut))))
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance completed-snapshot-entry-of-run-imp
                (st imp-st)
                (inputs later-inputs))
     (:instance nbrs-from-of-g-of-run-imp
                (k i)
                (st imp-st)
                (inputs later-inputs)))
    :in-theory
    (disable good-state-p
             legal-input-sequencep
             completed-snapshot-p
             one-process-snapshot-spec-equivalent-p
             completed-snapshot-entry-of-run-imp
             nbrs-from-of-g-of-run-imp
             run-imp
             run-imp-when-consp)))
  :rule-classes nil)




;; A top level theorem.
;; Start with imp, spec st who are equivalent.
;; There is a checkpoint segment.
;; spec-st is run with before-cut inputs. (spec-at-cut)
;; imp after checkpoint completes is run with additional legal inputs (imp-next).
;; The predicate one-process-snapshot-spec-equivalent-p with spec-cut
;; and snapshot entry from imp-next

(defthm one-process-snapshot-spec-equivalent-p-after-checkpoint-and-run-imp
  (let* ((m       (checkpoint-segment-meta imp-st input-seg))
         (sid     (cm-sid m))
         (imp-end (run-imp imp-st input-seg))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m)))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (memberp i (proc-ids imp-st))
          (legal-input-sequencep imp-end later-inputs))
     (let* ((imp-next (run-imp imp-end later-inputs))
            (p        (g i (procs imp-next)))
            (entry    (snapshot-entry sid p)))
       (one-process-snapshot-spec-equivalent-p
        i
        (snapshot-local-snap-shot entry)
        (snapshot-channel-snapshots entry)
        (nbrs-from p)
        spec-at-cut))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance one-process-snapshot-spec-equivalent-p-at-checkpoint-end)
     (:instance completed-snapshot-p-at-checkpoint-end)
     (:instance checkpoint-segment-final-state-and-meta-facts
                (st imp-st))
     (:instance one-process-snapshot-spec-equivalent-p-preserved-by-run-imp
                (imp-st (run-imp imp-st input-seg))
                (sid (cm-sid (checkpoint-segment-meta imp-st input-seg)))
                (spec-at-cut
                 (run-spec
                  spec-st
                  (convert-to-spec-compatible-input-sequence
                   imp-st
                   (cm-before-cut-input-sequence
                    (checkpoint-segment-meta imp-st input-seg)))))))
    :in-theory
    (disable checkpoint-start-end-segment-p
             checkpoint-segment-meta
             cm-before-cut-input-sequence
             convert-to-spec-compatible-input-sequence
             completed-snapshot-p
             one-process-snapshot-spec-equivalent-p
             good-state-p
             good-spec-state-p
             good-cut-meta-p
             cut-meta-imp-consistent-p
             checkpoint-collection-complete-p
             imp-spec-equivalent-p
             legal-input-sequencep
             run-imp
             run-spec))))





;; Okay, we have proved one predicate of the three original target.
;; We have left all-process-receive-inputs-for-channels-p &
;; all-PROCESS-REPLAY-INPUT-COUNT-CONSISTENT-P


;; We will first prove all-process-receive-inputs-for-channels-p is
;; true for the meta data obtained after checkpoint completion

;; We will start with process level predicate and then later lift

(defthm receive-inputs-for-channel-p-preserved-by-checkpoint-scan
  (implies
   (receive-inputs-for-channel-p
    (cm-after-cut-receives-get m i j) i j)
   (receive-inputs-for-channel-p
    (cm-after-cut-receives-get
     (scan-until-checkpoint-done inputs st m) i j)
    i j))
  :hints
  (("Goal"
    :induct (scan-until-checkpoint-done inputs st m)
    :in-theory
    (disable checkpoint-collection-complete-p
             process-cut-step
             system-step
             cm-after-cut-receives-get
             receive-inputs-for-channel-p))))



(local
 (defthm make-after-cut-receives-for-proc-is-nil
   (equal (make-after-cut-receives-for-proc nbrs)
          nil)
   :hints
   (("Goal"
     :induct (make-after-cut-receives-for-proc nbrs)))))

(local
 (defthm make-after-cut-receives-is-nil
   (equal (make-after-cut-receives ids ps)
          nil)
   :hints
   (("Goal"
     :induct (make-after-cut-receives ids ps)
     :in-theory (disable make-after-cut-receives-for-proc)))))

(defthm receive-inputs-for-channel-p-of-make-cut-meta
  (receive-inputs-for-channel-p
   (cm-after-cut-receives-get
    (make-cut-meta sid initiator st) i j)
   i j)
  :hints
  (("Goal"
    :in-theory
    (disable make-after-cut-receives
             make-empty-waiting-marker-from))))


(defthm receive-inputs-for-channel-p-of-checkpoint-segment-meta
  (receive-inputs-for-channel-p
   (cm-after-cut-receives-get
    (checkpoint-segment-meta st input-seg) i j)
   i j)
  :hints
  (("Goal"
    :use
    ((:instance receive-inputs-for-channel-p-preserved-by-checkpoint-scan
                (inputs input-seg)
                (m (checkpoint-segment-initial-meta st input-seg)))
     (:instance receive-inputs-for-channel-p-of-make-cut-meta
                (sid (checkpoint-segment-sid st input-seg))
                (initiator (checkpoint-segment-initiator input-seg))))
    :in-theory
    (disable scan-until-checkpoint-done
             make-cut-meta
             checkpoint-segment-sid
             checkpoint-segment-initiator
             cm-after-cut-receives-get
             receive-inputs-for-channel-p))))


(defthm one-process-receive-inputs-for-channels-p-of-checkpoint-segment-meta
  (one-process-receive-inputs-for-channels-p
   i nbrs (checkpoint-segment-meta st input-seg))
  :hints
  (("Goal"
    :induct
    (one-process-receive-inputs-for-channels-p
     i nbrs (checkpoint-segment-meta st input-seg))
    :in-theory
    (disable checkpoint-segment-meta
             cm-after-cut-receives-get
             receive-inputs-for-channel-p))))



;; We have all process predicate is true for the meta returned after
;; checkpoint completion. Not really for completion but for arbitrary
;; id and processe. So we can instantiate it when we need

(defthm all-process-receive-inputs-for-channels-p-of-checkpoint-segment-meta
  (all-process-receive-inputs-for-channels-p
   ids ps (checkpoint-segment-meta st input-seg))
  :hints
  (("Goal"
    :induct
    (all-process-receive-inputs-for-channels-p
     ids ps (checkpoint-segment-meta st input-seg))
    :in-theory
    (disable checkpoint-segment-meta
             one-process-receive-inputs-for-channels-p))))


;; Now we start count consistency theorems

;; Before a process takes its cut, REPLAY-COUNT-CHANNEL-SNAPS
;; represents its recorded channels by NIL. Fresh metadata also
;; contains an empty receive list for every sender. Thus both
;; lengths are zero for each neighbor in NBRS.
(local
 (defthm replay-input-count-for-empty-initial-channels
   (one-process-replay-input-count-consistent-p
    i nbrs nil (make-cut-meta sid initiator st))
   :hints
   (("Goal"
     :induct
     (one-process-replay-input-count-consistent-p
      i nbrs nil (make-cut-meta sid initiator st))
     :in-theory
     (disable make-after-cut-receives
              make-empty-waiting-marker-from)))))

;; MAKE-CUT-META puts every implementation process in :cut-not-taken.
;; For a member I, the process-level count predicate therefore uses
;; the empty channel record covered by the preceding lemma.
(defthm replay-input-count-consistent-for-proc-p-of-make-cut-meta
  (implies
   (memberp i (proc-ids st))
   (replay-input-count-consistent-for-proc-p
    i (make-cut-meta sid initiator st) st))
  :hints
  (("Goal"
    :use
    ((:instance replay-input-count-for-empty-initial-channels
                (nbrs (nbrs-from (g i (procs st))))))
    :in-theory
    (disable one-process-replay-input-count-consistent-p
             make-after-cut-receives
             make-empty-waiting-marker-from))))





;; Start with the count invariant for fresh metadata and apply the
;; existing run theorem to the entire checkpoint segment. At the
;; segment boundary, the scanner's returned metadata equals the
;; metadata produced by PROCESS-CUT-SEGMENT over those same inputs.
(defthm replay-input-count-consistent-for-proc-p-at-checkpoint-end
  (implies
   (and (checkpoint-start-end-segment-p st input-seg)
        (memberp i (proc-ids st)))
   (replay-input-count-consistent-for-proc-p
    i
    (checkpoint-segment-meta st input-seg)
    (run-imp st input-seg)))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    (checkpoint-segment-initial-meta-good-and-consistent
checkpoint-start-end-segment-implies-body-inputs-p
checkpoint-start-end-segment-meta-equals-process-cut-segment
     (:instance replay-input-count-consistent-for-proc-p-of-make-cut-meta
                (sid (checkpoint-segment-sid st input-seg))
                (initiator (checkpoint-segment-initiator input-seg)))
     (:instance one-process-replay-input-count-consistent-p-preserved-by-run-imp
                (imp-st st)
                (inputs input-seg)
                (m (checkpoint-segment-initial-meta st input-seg))))
    :in-theory
    (disable checkpoint-segment-meta
             checkpoint-segment-sid
             checkpoint-segment-initiator
             checkpoint-segment-completep
             checkpoint-completes-at-segment-end-p
             make-cut-meta
             replay-input-count-consistent-for-proc-p
             good-state-p
             good-cut-meta-p
             cut-meta-imp-consistent-p
             recovery-free-state-p
             legal-input-sequencep
             cl-checkpoint-body-inputs-p
             process-cut-segment
             run-imp))))


;; At checkpoint end I has taken its cut. The count invariant now
;; relates the actual message list saved for each incoming channel
;; to the receive inputs stored for that channel in the final metadata.
(defthm one-process-replay-input-count-consistent-p-at-checkpoint-end
  (implies
   (and (checkpoint-start-end-segment-p st input-seg)
        (memberp i (proc-ids st)))
   (let* ((m     (checkpoint-segment-meta st input-seg))
          (p     (g i (procs (run-imp st input-seg))))
          (entry (snapshot-entry (cm-sid m) p)))
     (one-process-replay-input-count-consistent-p
      i (nbrs-from p) (snapshot-channel-snapshots entry) m)))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    (replay-input-count-consistent-for-proc-p-at-checkpoint-end
     no-member-of-cut-not-taken-at-checkpoint-end)
    :in-theory
    (disable checkpoint-start-end-segment-p
             checkpoint-segment-meta
             one-process-replay-input-count-consistent-p
             run-imp))))



;; Once the entry for (cm-sid m) is complete, a later legal run
;; preserves that entry and I's incoming-neighbor list. Since M is
;; fixed, the same per-channel count equalities hold after the run.

(defthm one-process-replay-input-count-consistent-p-preserved-after-completion
  (let* ((sid   (cm-sid m))
         (p     (g i (procs imp-st)))
         (entry (snapshot-entry sid p)))
    (implies
     (and
      (good-state-p imp-st)
      (legal-input-sequencep imp-st later-inputs)
      (memberp i (proc-ids imp-st))
      (completed-snapshot-p sid p)
      (one-process-replay-input-count-consistent-p
       i (nbrs-from p) (snapshot-channel-snapshots entry) m))
     (let* ((next-st (run-imp imp-st later-inputs))
            (next-p  (g i (procs next-st)))
            (saved   (snapshot-entry sid next-p)))
       (one-process-replay-input-count-consistent-p
        i (nbrs-from next-p) (snapshot-channel-snapshots saved) m))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance completed-snapshot-entry-of-run-imp
                (st imp-st)
                (inputs later-inputs)
                (sid (cm-sid m)))
     (:instance nbrs-from-of-g-of-run-imp
                (st imp-st)
                (inputs later-inputs)
                (k i)))
    :in-theory
    (disable good-state-p
             legal-input-sequencep
             completed-snapshot-p
             one-process-replay-input-count-consistent-p
             completed-snapshot-entry-of-run-imp
             nbrs-from-of-g-of-run-imp
             run-imp))))



;; The count is preseved after completion. It will remain preserved
;; even if implementation is run with additional legal inputs but
;; meta data will remain same.



;; At checkpoint end, the number of messages recorded on each incoming
;; channel of I equals the number of receive inputs stored for it in M.
;; After LATER-INPUTS, read the snapshot for the same SID from IMP-NEXT
;; and compare its channel counts with the original checkpoint metadata.

(defthm one-process-replay-input-count-consistent-p-after-checkpoint-and-run-imp
  (let* ((m       (checkpoint-segment-meta imp-st input-seg))
         (sid     (cm-sid m))
         (imp-end (run-imp imp-st input-seg)))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (memberp i (proc-ids imp-st))
          (legal-input-sequencep imp-end later-inputs))
     (let* ((imp-next (run-imp imp-end later-inputs))
            (p        (g i (procs imp-next)))
            (entry    (snapshot-entry sid p)))
       (one-process-replay-input-count-consistent-p
        i (nbrs-from p) (snapshot-channel-snapshots entry) m))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance one-process-replay-input-count-consistent-p-at-checkpoint-end
           (st imp-st))
     (:instance completed-snapshot-p-at-checkpoint-end
                (imp-st imp-st)
                (input-seg input-seg)
                (i i))
     (:instance checkpoint-segment-final-state-and-meta-facts
                (st imp-st)
                (input-seg input-seg))
     (:instance completed-snapshot-entry-of-run-imp
                (st (run-imp imp-st input-seg))
                (inputs later-inputs)
                (sid (cm-sid (checkpoint-segment-meta imp-st input-seg)))
                (i i)))
    :in-theory
    (disable checkpoint-start-end-segment-p
             checkpoint-segment-meta
             completed-snapshot-p
             good-state-p
             good-cut-meta-p
             cut-meta-imp-consistent-p
             checkpoint-collection-complete-p
             legal-input-sequencep
             one-process-replay-input-count-consistent-p
             completed-snapshot-entry-of-run-imp
             run-imp))))




;; Okay, we have the three main predicates proved after checkpoint
;; completes and implemetaion is run with additional inputs
;; spec is only run with before cut inputs,
;;     1. one-process-snapshot-spec-equivalent-p
;;     2. replay-count consistency
;;     3. All-process-receive-inputs
;;
;; We have previously proved,
;;
;; If, in implementation we have
;;      starts-recovery-replay-for-sid-p ;; indicatin a first recovery step.
;;      one-process-snapshot-spec-equivalent-p
;;      one-process-replay-input-count-consistent-p
;;      all-process-receive-inputs-for-channels-p
;; then
;;  (equal
;;      (local-state (g i (procs (system-step imp-st input))))
;;      (local-state
;;       (g i (procs
;;             (run-spec spec-st
;;                       (replay-inputs-from-cut-meta imp-st cm-meta)))))))
;;
;; Now we will compose them together


;; Run the implementation through the checkpoint and any later legal inputs.
;; Run the spec through the converted before-cut inputs of that checkpoint.
;; If INPUT now starts recovery for this SID, its process reaches the same
;; local state as it does when the spec replays the checkpoint's receives.

(defthm recovery-step-local-state-agrees-with-spec-replay-after-checkpoint-and-run-imp
  (let* ((m       (checkpoint-segment-meta imp-st input-seg))
         (sid     (cm-sid m))
         (i       (pid input))
         (imp-end (run-imp imp-st input-seg))
         (imp-next
          (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m)))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (memberp i (proc-ids imp-st))
          (legal-input-sequencep imp-end later-inputs)
          (legal-inputp imp-next input)
          (starts-recovery-replay-for-sid-p imp-next input sid))
     (equal
      (local-state
       (g i (procs (system-step imp-next input))))
      (local-state
       (g i (procs
             (run-spec spec-at-cut
                       (replay-inputs-from-cut-meta imp-next m))))))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    (;; Instantiate both one-process results for the process taking INPUT.
     (:instance
      one-process-snapshot-spec-equivalent-p-after-checkpoint-and-run-imp
      (i (pid input)))
     (:instance
      one-process-replay-input-count-consistent-p-after-checkpoint-and-run-imp
      (i (pid input)))

     ;; Check the fixed metadata using the processes at recovery time.
     (:instance
      all-process-receive-inputs-for-channels-p-of-checkpoint-segment-meta
      (st imp-st)
      (ids (cm-proc-ids (checkpoint-segment-meta imp-st input-seg)))
      (ps (procs (run-imp (run-imp imp-st input-seg) later-inputs))))

     ;; Establish goodness at IMP-END, then carry it through LATER-INPUTS.
     ;; Metadata consistency at IMP-END also supplies the process-ID equality.
     (:instance checkpoint-segment-final-state-and-meta-facts
                (st imp-st))
     (:instance good-state-p-of-run-imp-when-legal-input-sequencep
                (st (run-imp imp-st input-seg))
                (inputs later-inputs))

     ;; Apply the recovery theorem at IMP-NEXT with the spec at the cut.
     (:instance recovery-step-local-state-agrees-with-spec-replay-when-good-state
                (imp-st (run-imp (run-imp imp-st input-seg) later-inputs))
                (cm-meta (checkpoint-segment-meta imp-st input-seg))
                (spec-st
                 (run-spec
                  spec-st
                  (convert-to-spec-compatible-input-sequence
                   imp-st
                   (cm-before-cut-input-sequence
                    (checkpoint-segment-meta imp-st input-seg)))))))
    :in-theory
    (disable checkpoint-start-end-segment-p
             checkpoint-segment-meta
             good-state-p
             good-spec-state-p
             good-cut-meta-p
             imp-spec-equivalent-p
             cut-meta-imp-initiator-consistent-p
             cut-meta-imp-procs-consistent-p
             checkpoint-collection-complete-p
             legal-input-sequencep
             legal-inputp
             starts-recovery-replay-for-sid-p
             one-process-snapshot-spec-equivalent-p
             one-process-replay-input-count-consistent-p
             all-process-receive-inputs-for-channels-p
             convert-to-spec-compatible-input-sequence
             replay-inputs-from-cut-meta
             system-step
             run-imp
             run-spec))))



;; We have proved the local state part. Now we target the channel part.
;; We have already proved, 


;; Track one incoming channel while replaying the blocks for REMAINING.
;; If J occurs, its block consumes exactly the messages on J -> I.
;; If J is absent, every block preserves the original contents of J -> I.
(local
 (defthm spec-channel-after-replay-inputs-for-remaining-neighbors
   (let ((msgs (channel-state j i (channels spec-st))))
     (implies
      (and
       (uniquep remaining)
       (one-process-receive-inputs-for-channels-p i remaining cm-meta)
       (implies
        (memberp j remaining)
        (and (good-normal-msg-list-p msgs)
             (true-listp msgs)
             (equal (len (cm-after-cut-receives-get cm-meta i j))
                    (len msgs)))))
      (equal
       (channel-state
        j i
        (channels
         (run-spec spec-st
                   (replay-inputs-for-one-proc i remaining cm-meta))))
       (if (memberp j remaining) nil msgs))))
   :rule-classes nil
   :hints
   (("Goal"
     :induct (one-process-replay-induct i remaining cm-meta spec-st)
     :expand ((run-spec spec-st nil))
     :in-theory
     (disable run-spec
              cm-after-cut-receives-get
              receive-inputs-for-channel-p
              good-normal-msg-list-p
              spec-channel-empty-after-exact-replay
              other-incoming-channel-after-replay-inputs-for-one-channel))
    ("Subgoal *1/2"
     :cases ((equal j (car remaining)))
     :use
     ((:instance spec-channel-empty-after-exact-replay
                 (j (car remaining))
                 (inputs (cm-after-cut-receives-get
                          cm-meta i (car remaining))))
      (:instance other-incoming-channel-after-replay-inputs-for-one-channel
                 (k j)
                 (j (car remaining))
                 (inputs (cm-after-cut-receives-get
                          cm-meta i (car remaining)))))))))

;; For an incoming neighbor J, replaying all receives for process I leaves
;; J -> I empty when the stored receive count matches its initial length.
(defthm spec-channel-empty-after-replay-inputs-for-one-proc
  (let ((msgs (channel-state j i (channels spec-st))))
    (implies
     (and
      (memberp j nbrs-from)
      (uniquep nbrs-from)
      (one-process-receive-inputs-for-channels-p i nbrs-from cm-meta)
      (good-normal-msg-list-p msgs)
      (true-listp msgs)
      (equal (len (cm-after-cut-receives-get cm-meta i j))
             (len msgs)))
     (equal
      (channel-state
       j i
       (channels
        (run-spec spec-st
                  (replay-inputs-for-one-proc i nbrs-from cm-meta))))
      nil)))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance spec-channel-after-replay-inputs-for-remaining-neighbors
                (remaining nbrs-from)))
    :in-theory
    (disable run-spec
             replay-inputs-for-one-proc
             cm-after-cut-receives-get
             one-process-receive-inputs-for-channels-p
             good-normal-msg-list-p))))




;; If I occurs in IDS, its replay block drains J -> I. Every other
;; process's block preserves I's entire incoming-channel row.
;; The absent case lets the induction continue after I has been processed.
(local
 (defthm spec-channel-after-replay-inputs-from-cut-meta-aux
   (let ((nbrs (nbrs-from (g i ps)))
         (msgs (channel-state j i (channels spec-st))))
     (implies
      (and
       (uniquep ids)
       (all-process-receive-inputs-for-channels-p ids ps m)
       (implies
        (memberp i ids)
        (and (memberp j nbrs)
             (uniquep nbrs)
             (good-normal-msg-list-p msgs)
             (true-listp msgs)
             (equal (len (cm-after-cut-receives-get m i j))
                    (len msgs)))))
      (equal
       (channel-state
        j i
        (channels
         (run-spec spec-st
                   (replay-inputs-from-cut-meta-aux ids ps m))))
       (if (memberp i ids) nil msgs))))
   :rule-classes nil
   :hints
   (("Goal"
     :induct (replay-inputs-from-cut-meta-aux-induct ids ps m spec-st)
     :expand ((run-spec spec-st nil))
     :in-theory
     (disable run-spec
              replay-inputs-for-one-proc
              cm-after-cut-receives-get
              one-process-receive-inputs-for-channels-p
              good-normal-msg-list-p))
    ("Subgoal *1/2"
     :cases ((equal i (car ids)))
     :use
     ((:instance spec-channel-empty-after-replay-inputs-for-one-proc
                 (i (car ids))
                 (nbrs-from (nbrs-from (g (car ids) ps)))
                 (cm-meta m))
      (:instance other-process-lookups-after-one-process-replay
                 (k (car ids))
                 (nbrs (nbrs-from (g (car ids) ps)))
                 (cm-meta m)))))))

;; For a member J, the channel correspondence identifies the spec queue
;; with the recorded queue. Snapshot well-formedness gives the two list
;; properties, and count consistency gives the number of receive inputs.
(local
 (defthm exact-replay-facts-for-member-incoming-channel
   (let ((msgs (channel-state j i (channels spec-st))))
     (implies
      (and (memberp j nbrs)
           (one-process-channel-snapshot-spec-equivalent-p
            i nbrs channel-snaps spec-st)
           (good-channel-snapshot-record-p nbrs channel-snaps)
           (one-process-replay-input-count-consistent-p
            i nbrs channel-snaps m))
      (and (good-normal-msg-list-p msgs)
           (true-listp msgs)
           (equal (len (cm-after-cut-receives-get m i j))
                  (len msgs)))))
   :rule-classes nil
   :hints
   (("Goal"
     :induct (one-process-replay-input-count-consistent-p
              i nbrs channel-snaps m)
     :in-theory (disable cm-after-cut-receives-get
                         good-normal-msg-list-p)))))


(local
 (defthm good-channel-snapshot-record-for-stored-sid
   (let* ((p     (g i (procs st)))
          (entry (snapshot-entry sid p)))
     (implies
      (and (good-state-p st)
           (memberp i (proc-ids st))
           (memberp sid (snapshot-ids p)))
      (good-channel-snapshot-record-p
       (nbrs-from p)
       (snapshot-channel-snapshots entry))))
   :rule-classes nil
   :hints
   (("Goal"
     :do-not-induct t
     :use
     ((:instance good-proc-p-of-g-when-good-procs-p
                 (ids (proc-ids st))
                 (procs (procs st))
                 (all-ids (proc-ids st)))
      (:instance good-proc-p-implies-good-snapshot-entry-p-for-member
                 (p (g i (procs st)))
                 (ids (proc-ids st))))
     :in-theory
     (disable good-procs-p
              good-proc-p
              good-channel-snapshot-record-p
              good-snapshot-status-p
              good-channels-p
              all-initiators-stored-sids-have-smaller-counters-p
              nbrs-from-to-consistent-p
              nbrs-to-from-consistent-p
              memberp
              uniquep
              subset)))))


(local
 (defthm replay-proc-id-facts-when-cut-meta-consistent
   (implies
    (and (good-state-p st)
         (cut-meta-imp-consistent-p m st))
    (and (equal (cm-proc-ids m) (proc-ids st))
         (uniquep (cm-proc-ids m))))
   :rule-classes nil
   :hints
   (("Goal"
     :do-not-induct t
     :in-theory
     (disable cut-meta-imp-initiator-consistent-p
              cut-meta-imp-procs-consistent-p
              good-procs-p
              good-channels-p
              all-initiators-stored-sids-have-smaller-counters-p
              nbrs-from-to-consistent-p
              nbrs-to-from-consistent-p
              memberp
              uniquep)))))


;; For every incoming channel J -> I, replaying the completed checkpoint's
;; metadata from SPEC-AT-CUT consumes all messages on that spec channel.
;; Later implementation inputs preserve the neighbor lists used to build
;; the replay sequence.


(defthm incoming-spec-channel-empty-after-checkpoint-and-run-imp
  (let* ((m       (checkpoint-segment-meta imp-st input-seg))
         (imp-end (run-imp imp-st input-seg))
         (imp-next
          (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m)))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (memberp i (proc-ids imp-st))
          (memberp j (nbrs-from (g i (procs imp-st)))))
     (equal
      (channel-state
       j i
       (channels
        (run-spec spec-at-cut
                  (replay-inputs-from-cut-meta imp-next m))))
      nil)))
  :rule-classes nil
:hints
(("Goal"
  :do-not-induct t
  :use
  (;; Get the state and metadata invariants at checkpoint end.
   (:instance checkpoint-segment-final-state-and-meta-facts
              (st imp-st))

   ;; Identify the metadata process IDs and establish their uniqueness.
   (:instance replay-proc-id-facts-when-cut-meta-consistent
              (st (run-imp imp-st input-seg))
              (m (checkpoint-segment-meta imp-st input-seg)))

   ;; Process I took its cut, so its checkpoint entry exists.
   (:instance checkpoint-collection-complete-p-implies-process-cut-complete
              (m (checkpoint-segment-meta imp-st input-seg)))
   (:instance cut-meta-imp-consistent-p-implies-target-sid-present-when-cut-taken
              (imp-st (run-imp imp-st input-seg))
              (m (checkpoint-segment-meta imp-st input-seg)))

   ;; Obtain the well-formed channel record and unique incoming neighbors.
   (:instance good-channel-snapshot-record-for-stored-sid
              (st (run-imp imp-st input-seg))
              (sid (cm-sid (checkpoint-segment-meta imp-st input-seg))))
   (:instance good-state-p-implies-uniquep-nbrs-from
              (st (run-imp imp-st input-seg)))

   ;; Relate the spec queue and the stored receive count to the same snapshot.
   one-process-snapshot-spec-equivalent-p-at-checkpoint-end
   (:instance one-process-replay-input-count-consistent-p-at-checkpoint-end
              (st imp-st))

   ;; Extract the exact replay facts for sender J and receiver I.
   (:instance exact-replay-facts-for-member-incoming-channel
              (nbrs
               (nbrs-from (g i (procs (run-imp imp-st input-seg)))))
              (channel-snaps
               (snapshot-channel-snapshots
                (snapshot-entry
                 (cm-sid (checkpoint-segment-meta imp-st input-seg))
                 (g i (procs (run-imp imp-st input-seg))))))
              (m (checkpoint-segment-meta imp-st input-seg))
              (spec-st
               (run-spec
                spec-st
                (convert-to-spec-compatible-input-sequence
                 imp-st
                 (cm-before-cut-input-sequence
                  (checkpoint-segment-meta imp-st input-seg))))))

   ;; The replay wrapper uses the IDs from M and the processes from IMP-NEXT.
   (:instance all-process-receive-inputs-for-channels-p-of-checkpoint-segment-meta
              (st imp-st)
              (ids
               (cm-proc-ids (checkpoint-segment-meta imp-st input-seg)))
              (ps
               (procs (run-imp (run-imp imp-st input-seg) later-inputs))))

   (:instance spec-channel-after-replay-inputs-from-cut-meta-aux
              (ids
               (cm-proc-ids (checkpoint-segment-meta imp-st input-seg)))
              (ps
               (procs (run-imp (run-imp imp-st input-seg) later-inputs)))
              (m (checkpoint-segment-meta imp-st input-seg))
              (spec-st
               (run-spec
                spec-st
                (convert-to-spec-compatible-input-sequence
                 imp-st
                 (cm-before-cut-input-sequence
                  (checkpoint-segment-meta imp-st input-seg)))))))
  :in-theory
  (disable checkpoint-start-end-segment-p
           checkpoint-segment-meta
           checkpoint-collection-complete-p
           good-state-p
           good-spec-state-p
           good-cut-meta-p
           imp-spec-equivalent-p
           cut-meta-imp-consistent-p
           good-proc-p
           good-procs-p
           good-snapshot-entry-p
           good-channel-snapshot-record-p
           good-normal-msg-list-p
           one-process-channel-snapshot-spec-equivalent-p
           one-process-replay-input-count-consistent-p
           all-process-receive-inputs-for-channels-p
           cm-after-cut-receives-get
           cm-before-cut-input-sequence
           convert-to-spec-compatible-input-sequence
           replay-inputs-from-cut-meta-aux
           run-spec
           run-imp
           memberp
           uniquep
           subset))))






;; We now have necessary
