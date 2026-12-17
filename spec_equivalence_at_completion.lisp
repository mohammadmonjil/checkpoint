(in-package "ACL2")

(include-book "spec_equivalence_at_recovery")

(defun first-recovery-receive-p (imp-st input sid)
  (and (equal (ttype input) :receive)
       (starts-recovery-replay-for-sid-p imp-st input sid)))

;; Find the zero-based index at which process i receives
;; its first recovery message for sid.
;; Return nil if no such receive occurs.
(defun first-recovery-receive-index (imp-st input sid i)
  (declare (xargs :measure (acl2-count input)))
  (cond
   ((endp input) nil)
   ((and (equal (pid (first input)) i)
         (first-recovery-receive-p imp-st (first input) sid))
    0)
   (t
    (let ((idx
           (first-recovery-receive-index
            (system-step imp-st (first input))
            (rest input) sid i)))
      (if idx (1+ idx) nil)))))

;; ------------------------------------------------------------
;; Recovery segment identity and metadata
;; ------------------------------------------------------------

(defun recovery-segment-initiator (input-seg)
  (pid (first input-seg)))

(defun recovery-segment-sid (st input-seg)
  (latest-snapshot-id-for-proc
   st (recovery-segment-initiator input-seg)))

(defun recovery-segment-initial-meta (st input-seg)
  (make-recovery-meta
   (recovery-segment-sid st input-seg)
   (recovery-segment-initiator input-seg)
   st))

;; Recovery starts at index zero. The scanner initializes
;; the recovery metadata and processes the remaining inputs.

(defun recovery-segment-scan (st input-seg)
  (scan-until-recovery
   input-seg
   (run-imp-trace st input-seg)
   0
   (recovery-segment-sid st input-seg)
   (recovery-segment-initiator input-seg)))

(defun recovery-segment-meta (st input-seg)
  (recovery-result-meta
   (recovery-segment-scan st input-seg)))

(defun recovery-segment-end-state (st input-seg)
  (run-imp st input-seg))


;; ------------------------------------------------------------
;; Complete recovery segment
;;
;; The first input initiates recovery and recovery completes
;; exactly when the last input has been processed.
;; ------------------------------------------------------------

(defun recovery-start-end-segment-p (st input-seg)
  (and
   (consp input-seg)
   (recover-input-p (first input-seg))
   (true-listp input-seg)
   (good-state-p st)
   (legal-input-sequencep st input-seg)

   (let ((result (recovery-segment-scan st input-seg)))
     (and
      (recovery-done-p (recovery-result-meta result))

      (equal (recovery-result-idx result)
             (len input-seg))))))

(defthm rm-proc-ids-of-make-recovery-meta
  (equal (rm-proc-ids
          (make-recovery-meta sid initiator st))
         (proc-ids st)))

(defthm rm-recovery-started-procs-of-make-recovery-meta
  (equal (rm-recovery-started-procs
          (make-recovery-meta sid initiator st))
         (list initiator)))

(defthm not-subsetp-equal-of-singleton-when-different-member
  (implies
   (and (memberp i ids)
        (not (equal i initiator)))
   (not (subsetp-equal ids (list initiator))))
  :hints
  (("Goal" :induct (memberp i ids))))
;  :rule-classes ((:rewrite :match-free :all)))


(defthm rm-proc-ids-of-scan-until-recovery-done-aux
  (equal
   (rm-proc-ids
    (recovery-result-meta
     (scan-until-recovery-done-aux inputs trace idx m)))
   (rm-proc-ids m))
  :hints
  (("Goal"
    :induct (scan-until-recovery-done-aux inputs trace idx m)
    :in-theory
    (disable process-recovery-step
             recovery-done-p
             recover-input-p))))

 

(defthm recovery-not-started-after-step-when-no-first-receive
  (implies
   (and
    (good-state-p imp-st)
    (good-recovery-meta rm-meta)
    (recovery-meta-imp-consistent-p rm-meta imp-st)
    (memberp i (proc-ids imp-st))
    (legal-inputp imp-st input)
    (not (rm-recovery-started-p rm-meta i))
    (not (and (equal (pid input) i)
              (first-recovery-receive-p
               imp-st input (rm-sid rm-meta)))))
   (let ((new-rm
          (process-recovery-step input imp-st rm-meta)))
     (not (rm-recovery-started-p new-rm i))))
  :hints (("Goal"
	   :do-not-induct t
	   :in-theory (disable good-state-p
			       good-recovery-meta
			       recovery-meta-imp-consistent-p
			       recovery-channel-consistent-p))))


;; Adding an initial state to the trace and incrementing
;; the starting index preserves the resulting metadata.
(local-defthm recovery-scan-meta-of-cons-trace
  (implies
   (natp idx)
   (equal
    (recovery-result-meta
     (scan-until-recovery-done-aux
      inputs (cons st trace) (1+ idx) m))
    (recovery-result-meta
     (scan-until-recovery-done-aux
      inputs trace idx m))))
;  :rule-classes nil
  :hints
  (("Goal"
    :induct
    (scan-until-recovery-done-aux inputs trace idx m)
    :expand
    ((scan-until-recovery-done-aux
      inputs (cons st trace) (1+ idx) m)
     (scan-until-recovery-done-aux
      inputs trace idx m)
     (nth (1+ idx) (cons st trace)))
    :in-theory
    (disable recovery-done-p
             recover-input-p
             process-recovery-step))))

;; Consume the first input and restart the scan at index zero
;; with the remaining trace and updated recovery metadata.
(defthm recovery-scan-meta-when-consp
  (implies
   (and (consp inputs)
        (not (recover-input-p (first inputs)))
        (not (recovery-done-p m)))
   (equal
    (recovery-result-meta
     (scan-until-recovery-done-aux
      inputs (cons st trace) 0 m))
    (recovery-result-meta
     (scan-until-recovery-done-aux
      (rest inputs)
      trace
      0
      (process-recovery-step (first inputs) st m)))))
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance recovery-scan-meta-of-cons-trace
                (idx 0)
                (inputs (rest inputs))
                (m (process-recovery-step (first inputs) st m))))
    :expand
    ((scan-until-recovery-done-aux
      inputs (cons st trace) 0 m))
    :in-theory
    (disable scan-until-recovery-done-aux
             recovery-done-p
             recover-input-p
             process-recovery-step))))

(defthm rm-proc-ids-when-recovery-meta-imp-consistent-p
  (implies
   (recovery-meta-imp-consistent-p rm-meta imp-st)
   (equal (rm-proc-ids rm-meta)
          (proc-ids imp-st)))
  :rule-classes ((:rewrite :match-free :all))
  :hints
  (("Goal"
    :in-theory
    (disable recovery-meta-imp-procs-consistent-p))))

;; ;; Processing a recovery input preserves the target recovery SID.
;; (defthm rm-sid-of-process-recovery-step
;;   (equal
;;    (rm-sid (process-recovery-step input st m))
;;    (rm-sid m))
;;   :hints
;;   (("Goal"
;;     :in-theory
;;     (disable current-msg-for-receive))))

(defthm recovery-not-started-after-scan-when-no-first-receive
  (implies
   (and
    (good-state-p imp-st)
    (good-recovery-meta rm-meta)
    (recovery-meta-imp-consistent-p rm-meta imp-st)
    (recovery-channel-consistent-p rm-meta imp-st)
    (memberp i (proc-ids imp-st))
    (legal-input-sequencep imp-st inputs)
    (not (rm-recovery-started-p rm-meta i))
    (not (first-recovery-receive-index
          imp-st inputs (rm-sid rm-meta) i)))
   (let* ((trace (run-imp-trace imp-st inputs))
          (new-rm
           (recovery-result-meta
            (scan-until-recovery-done-aux
             inputs trace 0 rm-meta))))
     (not (rm-recovery-started-p new-rm i))))
  :rule-classes ((:rewrite :match-free :all))
  :hints (("Goal"
	   :in-theory (disable good-state-p
			       good-recovery-meta
			       recovery-meta-imp-consistent-p
			       recovery-channel-consistent-p
			       
			       first-recovery-receive-p
			       rm-recovery-started-p
			       legal-inputp
			       system-step
			       process-recovery-step))))


(defthm not-subsetp-equal-when-recovery-not-started
  (implies
   (and (memberp i ids)
        (not (rm-recovery-started-p rm-meta i)))
   (not (subsetp-equal ids
                       (rm-recovery-started-procs rm-meta))))
  :rule-classes ((:rewrite :match-free :all))
  :hints
  (("Goal"
    :induct (memberp i ids))))


(defthm car-of-run-imp-trace
  (equal (car (run-imp-trace st inputs))
         st)
  :hints
  (("Goal"
    :expand ((run-imp-trace st inputs))
    :in-theory (disable system-step))))

;; Initially, only the recovery initiator has started recovery.
(defthm not-rm-recovery-started-p-of-make-recovery-meta
  (implies
   (not (equal i initiator))
   (not (rm-recovery-started-p
         (make-recovery-meta sid initiator st) i))))



(defthm no-first-receive-implies-started-set-incomplete
  (implies
   (and (consp input-seg)
        (good-state-p imp-st)
        (legal-input-sequencep imp-st input-seg)
        (recover-input-p (car input-seg))
        (memberp i (proc-ids imp-st))
        (not (equal i (recovery-segment-initiator input-seg)))
        (not (first-recovery-receive-index
              imp-st input-seg
              (recovery-segment-sid imp-st input-seg) i)))
   (not (subsetp-equal
         (proc-ids imp-st)
         (rm-recovery-started-procs
          (recovery-segment-meta imp-st input-seg)))))
  :rule-classes ((:rewrite :match-free :all))
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance recovery-initial-meta-facts
                (st imp-st)
                (input (car input-seg)))
     (:instance not-rm-recovery-started-p-of-make-recovery-meta
                (sid (recovery-segment-sid imp-st input-seg))
                (initiator (recovery-segment-initiator input-seg))
                (st imp-st))
     (:instance recovery-not-started-after-scan-when-no-first-receive
                (imp-st (system-step imp-st (car input-seg)))
                (inputs (cdr input-seg))
                (rm-meta (recovery-segment-initial-meta
                          imp-st input-seg))))
    :in-theory
    (disable good-state-p
             good-recovery-meta
             legal-inputp
             recover-input-p
             system-step
             process-recovery-step
             recovery-meta-imp-consistent-p
             recovery-channel-consistent-p
             rm-recovery-started-p
             first-recovery-receive-p
             scan-until-recovery-done-aux
             subsetp-equal
             make-empty-waiting-recovery-from))))


(defthm first-recovery-receive-index-for-recovery-segment
  (implies
   (and (recovery-start-end-segment-p imp-st input-seg)
        (memberp i (proc-ids imp-st))
        (not (equal i (recovery-segment-initiator input-seg))))
   (first-recovery-receive-index
    imp-st input-seg
    (recovery-segment-sid imp-st input-seg)
    i))
  :hints
  (("Goal"
    :use
    ((:instance no-first-receive-implies-started-set-incomplete
                (imp-st imp-st)
                (input-seg input-seg)
                (i i)))
    :in-theory
    (disable good-state-p
             legal-input-sequencep
             recover-input-p
             first-recovery-receive-index
             recovery-segment-sid
             system-step
             process-recovery-step
             scan-until-recovery-done-aux
             subsetp-equal
             all-waiting-recovery-empty-p))))




;; Whenever the search returns an index, it identifies a valid
;; position in the input sequence at which process i receives
;; its first recovery message for sid.
;;
;; The implementation state at that position is the state
;; immediately before executing the corresponding receive input.
;;
;; This theorem also applies to arbitrary input sequences and
;; does not require recovery to have completed.

(defthm first-recovery-receive-index-witness
  (let ((idx (first-recovery-receive-index
              imp-st inputs sid i)))
    (implies
     idx
     (and
      (natp idx)
      (< idx (len inputs))
      (equal (pid (nth idx inputs)) i)
      (first-recovery-receive-p
       (nth idx (run-imp-trace imp-st inputs))
       (nth idx inputs)
       sid))))
  :rule-classes nil
  :hints
  (("Goal"
    :induct
    (first-recovery-receive-index imp-st inputs sid i)
    :in-theory
    (disable system-step
             first-recovery-receive-p))))




;; Every non-initiator must receive its first recovery message
;; at a strictly positive index within a complete recovery segment.
;;
;; Index zero belongs to the recovery initiator. The existence
;; theorem guarantees that the search succeeds, and the witness
;; theorem guarantees that the returned index is within bounds.

(defthm first-recovery-receive-index-bounds-for-recovery-segment
  (let* ((sid (recovery-segment-sid imp-st input-seg))
         (idx (first-recovery-receive-index
               imp-st input-seg sid i)))
    (implies
     (and
      (recovery-start-end-segment-p imp-st input-seg)
      (memberp i (proc-ids imp-st))
      (not (equal i (recovery-segment-initiator input-seg))))
     (and (posp idx)
          (< idx (len input-seg)))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    (first-recovery-receive-index-for-recovery-segment
     (:instance first-recovery-receive-index-witness
                (inputs input-seg)
                (sid (recovery-segment-sid imp-st input-seg))))
    :cases
    ((equal (first-recovery-receive-index
             imp-st input-seg
             (recovery-segment-sid imp-st input-seg)
             i)
            0))
    :in-theory
    (disable recovery-start-end-segment-p
             first-recovery-receive-index-for-recovery-segment
             first-recovery-receive-index
             first-recovery-receive-p
             recovery-segment-sid
             run-imp-trace))))


;; okay, we have previously proved that, if local and channel invs are
;; true within a recovery segment, then those invs will remain true
;; for subsequent input.

;; Now, we want to use this theorem from the beginning to the end of the
;; recovery segment. So, at end we can use the imp-spec equivalence theorem.


;; (defthm recovery-step-local-state-agrees-with-spec-replay-after-checkpoint-and-run-imp
;;   (let* ((m       (checkpoint-segment-meta imp-st input-seg))
;;          (sid     (cm-sid m))
;;          (i       (pid input))
;;          (imp-end (run-imp imp-st input-seg))
;;          (imp-next
;;           (run-imp imp-end later-inputs))
;;          (spec-at-cut
;;           (run-spec
;;            spec-st
;;            (convert-to-spec-compatible-input-sequence
;;             imp-st (cm-before-cut-input-sequence m)))))
;;     (implies
;;      (and (checkpoint-start-end-segment-p imp-st input-seg)
;;           (good-spec-state-p spec-st)
;;           (imp-spec-equivalent-p imp-st spec-st)
;;           (memberp i (proc-ids imp-st))
;;           (legal-input-sequencep imp-end later-inputs)
;;           (legal-inputp imp-next input)
;;           (starts-recovery-replay-for-sid-p imp-next input sid))
;;      (equal
;;       (local-state
;;        (g i (procs (system-step imp-next input))))
;;       (local-state
;;        (g i (procs
;;              (run-spec spec-at-cut
;;                        (replay-inputs-from-cut-meta imp-next m)))))))))

;; (defthm incoming-spec-channel-empty-after-checkpoint-and-run-imp
;;   (let* ((m       (checkpoint-segment-meta imp-st input-seg))
;;          (imp-end (run-imp imp-st input-seg))
;;          (imp-next
;;           (run-imp imp-end later-inputs))
;;          (spec-at-cut
;;           (run-spec
;;            spec-st
;;            (convert-to-spec-compatible-input-sequence
;;             imp-st (cm-before-cut-input-sequence m)))))
;;     (implies
;;      (and (checkpoint-start-end-segment-p imp-st input-seg)
;;           (good-spec-state-p spec-st)
;;           (imp-spec-equivalent-p imp-st spec-st)
;;           (memberp i (proc-ids imp-st))
;;           (memberp j (nbrs-from (g i (procs imp-st)))))
;;      (equal
;;       (channel-state
;;        j i
;;        (channels
;;         (run-spec spec-at-cut
;;                   (replay-inputs-from-cut-meta imp-next m))))
;;       nil)))

;; We will using these two theorems to connect at the recovery segments.
;; Connection between the checkpoint portion to the recovery portion 
;; will be done using the above two theorems.
;;
;; First of all, we need to prove that (starts-recovery-replay-for-sid-p imp-next input sid)
;; is true for all process at different points. For the recovery initiator this is
;; true at the beginning of the recovery segment. For non-initiator
;; it is true by the index returned by first-recovery-receive-index (imp-st input sid i)
;;
;; So, at that point, spec-imp-recovery-replay-inv is true,
;;                    spec-imp-recovery-local-state-inv
;;                    spec-imp-recovery-incoming-channels-inv
;;
;; So, we can use the segment theorems for the local and channel inv, extend
;; towards the recovery segment end and prove the final equivalence.

;; These two theorems will also be used to prove the following things.

;; (defun spec-imp-recovery-local-state-inv
;;     (imp-cur spec-cur spec-after-replay i rm-meta)
;;   (if (rm-recovery-started-p rm-meta i)
;;       (equal (local-state (g i (procs spec-cur)))
;;              (local-state (g i (procs imp-cur))))
;;     (equal (local-state (g i (procs spec-cur)))
;;            (local-state (g i (procs spec-after-replay))))))


;; (defun spec-imp-recovery-replay-inv
;;     (imp-cur spec-after-replay i rm-meta)
;;   (let* ((sid   (rm-sid rm-meta))
;;          (p     (g i (procs imp-cur)))
;;          (entry (snapshot-entry sid p)))

;;     (implies
;;      (not (rm-recovery-started-p rm-meta i))

;;      (and
;;       (completed-snapshot-p sid p)

;;       (equal
;;        (replay-channel-snapshots
;;         (snapshot-local-snap-shot entry)
;;         (snapshot-channel-snapshots entry)
;;         (nbrs-from p))

;;        (local-state
;;         (g i (procs spec-after-replay))))))))


;; (defun spec-imp-recovery-one-channel-inv
;;     (spec-cur imp-cur rm-meta i j)
;;   (let* ((sid       (rm-sid rm-meta))
;;          (imp-msgs
;;           (channel-state j i (channels imp-cur)))
;;          (spec-msgs
;;           (channel-state j i (channels spec-cur))))

;;     (cond

;;      ;; Sender has not started recovery.
;;      ((not (rm-recovery-started-p rm-meta j))
;;       (equal spec-msgs nil))

;;      ;; Sender has started recovery, but its recovery
;;      ;; marker has yet to be consumed by the receiver.
;;      ((recovery-marker-expected-p j i rm-meta)
;;       (equal
;;        spec-msgs
;;        (project-channel-msgs-to-spec
;;         (msgs-after-target-recovery-marker
;;          sid imp-msgs))))

;;      ;; The channel is closed.
;;      (t
;;       (equal
;;        spec-msgs
;;        (project-channel-msgs-to-spec imp-msgs))))))




;; Okay, first we will prove that, after a recovery starts, every
;; process eventually gets an input when
;; starts-recovery-replay-for-sid-p (imp-st input sid) becomes true
;; within the input segment.
;;


;; The returned index identifies the correct process and
;; recovery receive in the implementation pre-state.

(defthm first-recovery-receive-index-witness-with-run-imp
  (let ((k (first-recovery-receive-index imp-st inputs sid i)))
    (implies
     k
     (and
      (natp k)
      (< k (len inputs))
      (equal (pid (nth k inputs)) i)
      (first-recovery-receive-p
       (run-imp imp-st (take k inputs))
       (nth k inputs)
       sid))))
  :rule-classes nil
  :hints
  (("Goal"
    :induct (first-recovery-receive-index imp-st inputs sid i)
    :in-theory
    (e/d (run-imp take nth)
         (system-step
          first-recovery-receive-p
          starts-recovery-replay-for-sid-p)))))




(defthm every-process-starts-recovery-replay-in-recovery-segment
  (implies
   (and (recovery-start-end-segment-p imp-st input-seg)
        (memberp i (proc-ids imp-st)))
   (let* ((sid (recovery-segment-sid imp-st input-seg))
          (k
           (if (equal i (recovery-segment-initiator input-seg))
               0
             (first-recovery-receive-index
              imp-st input-seg sid i)))
          (input   (nth k input-seg))
          (imp-cur (run-imp imp-st (take k input-seg))))
     (and
      (natp k)
      (< k (len input-seg))
      (equal (pid input) i)
      (starts-recovery-replay-for-sid-p
       imp-cur input sid))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t

    :cases
    ((equal i (recovery-segment-initiator input-seg)))

    :use
    (first-recovery-receive-index-for-recovery-segment

     (:instance first-recovery-receive-index-witness-with-run-imp
                (inputs input-seg)
                (sid (recovery-segment-sid imp-st input-seg))))

    :expand
    ((nth 0 input-seg)
     (take 0 input-seg)
     (run-imp imp-st nil)
     (len input-seg)
     (:free (sid)
            (starts-recovery-replay-for-sid-p
             imp-st (car input-seg) sid)))

    :in-theory
    (e/d
     (recovery-start-end-segment-p
      recovery-segment-initiator
      recovery-segment-sid
      latest-snapshot-id-for-proc
      recover-input-p
      first-recovery-receive-p)

     (good-state-p
      legal-input-sequencep
      legal-inputp
      recovery-segment-scan
      recovery-done-p
      scan-until-recovery
      scan-until-recovery-done-aux
      process-recovery-step
      first-recovery-receive-index
      first-recovery-receive-index-for-recovery-segment
      starts-recovery-replay-for-sid-p
      system-step
      run-imp
      run-imp-trace
      get-msg-from-channel
      memberp
      take
      nth)))))



;; We have proved the start-recovery-replay-for-sid-p happens for
;; every process. We will now prove spec-imp-recovery-replay-inv is true
;; at the start of the recovery segment. This is will connect checkpoint
;; portion with the recovery portion.


;; After a checkpoint completes, the implementation executes
;; an arbitrary legal input sequence followed by a recovery
;; segment targeting the same snapshot SID.
;;
;; Immediately after the initiating recovery step, the replay
;; invariant holds for every process I.


(defthm spec-imp-recovery-replay-inv-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (sid      (cm-sid m))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))

         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))

         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))

         (imp-cur
          (system-step imp-next (first recovery-seg)))

         (rm-meta
          (recovery-segment-initial-meta imp-next recovery-seg)))

    (implies
     (and
      (checkpoint-start-end-segment-p imp-st input-seg)
      (good-spec-state-p spec-st)
      (imp-spec-equivalent-p imp-st spec-st)

      (legal-input-sequencep imp-end later-inputs)

      (recovery-start-end-segment-p imp-next recovery-seg)
      (equal (recovery-segment-sid imp-next recovery-seg)
             sid)

      (memberp i (proc-ids imp-st)))

     (spec-imp-recovery-replay-inv
      imp-cur spec-after-replay i rm-meta)))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    (;; Obtain the implementation and metadata invariants
     ;; at checkpoint completion.
     (:instance checkpoint-segment-final-state-and-meta-facts
                (st imp-st))

     completed-snapshot-p-at-checkpoint-end

     ;; Establish snapshot equivalence and replay count
     ;; consistency after executing LATER-INPUTS.
     one-process-snapshot-spec-equivalent-p-after-checkpoint-and-run-imp

     one-process-replay-input-count-consistent-p-after-checkpoint-and-run-imp

     ;; Extract the required good-state facts specifically
     ;; at checkpoint completion.
     (:instance (:definition good-state-p)
                (st (run-imp imp-st input-seg)))

     (:instance (:definition completed-snapshot-p)
                (sid (cm-sid
                      (checkpoint-segment-meta imp-st input-seg)))
                (p (g i (procs (run-imp imp-st input-seg)))))

     ;; Establish that the stored snapshot entry is good.
     (:instance good-proc-p-implies-good-snapshot-entry-p-for-member
                (p (g i (procs (run-imp imp-st input-seg))))
                (ids (proc-ids imp-st))
                (sid (cm-sid
                      (checkpoint-segment-meta imp-st input-seg))))

     ;; Establish uniqueness of incoming neighbors.
     (:instance good-state-p-implies-uniquep-nbrs-from
                (st (run-imp imp-st input-seg)))

     ;; Relate the specification local state after replay
     ;; to replaying the stored channel snapshots.
     (:instance local-state-after-replay-inputs-from-cut-meta
                (st
                 (run-imp
                  (run-imp imp-st input-seg)
                  later-inputs))

                (cm-meta
                 (checkpoint-segment-meta imp-st input-seg))

                (spec-st
                 (run-spec
                  spec-st
                  (convert-to-spec-compatible-input-sequence
                   imp-st
                   (cm-before-cut-input-sequence
                    (checkpoint-segment-meta imp-st input-seg)))))

                (snap-local-state
                 (snapshot-local-snap-shot
                  (snapshot-entry
                   (cm-sid
                    (checkpoint-segment-meta imp-st input-seg))
                   (g i (procs (run-imp imp-st input-seg))))))

                (channel-snaps
                 (snapshot-channel-snapshots
                  (snapshot-entry
                   (cm-sid
                    (checkpoint-segment-meta imp-st input-seg))
                   (g i (procs (run-imp imp-st input-seg))))))))

    :in-theory
    (e/d
     (;; Open the replay invariant and initial metadata.
      spec-imp-recovery-replay-inv
      recovery-segment-initial-meta
      make-recovery-meta

      ;; Obtain process-ID agreement and snapshot goodness.
      cut-meta-imp-consistent-p
      cut-meta-imp-proc-ids-consistent-p
      good-snapshot-entry-p
      good-proc-p-of-g-when-good-procs-p

      ;; Process IDs and good-state preservation.
      proc-ids-of-run-imp
      proc-ids-equal-when-imp-spec-equivalent-p
      good-state-p-of-run-imp-when-legal-input-sequencep

      ;; Completed snapshots remain completed and unchanged.
      completed-snapshot-p-of-run-imp
      completed-snapshot-p-of-system-step
      completed-snapshot-entry-of-run-imp
      completed-snapshot-entry-of-system-step

      ;; Incoming neighbor lists remain unchanged.
      nbrs-from-of-g-of-run-imp
      nbrs-from-of-g-of-system-step

      ;; Every recorded replay input is a receive input
      ;; for its corresponding channel.
      all-process-receive-inputs-for-channels-p-of-checkpoint-segment-meta)

     (;; Disable explicitly instantiated rewrite rules.
      local-state-after-replay-inputs-from-cut-meta
      good-proc-p-implies-good-snapshot-entry-p-for-member
      good-state-p-implies-uniquep-nbrs-from

      ;; Checkpoint predicates.
      checkpoint-start-end-segment-p
      checkpoint-segment-meta
      checkpoint-collection-complete-p
      good-cut-meta-p
      cut-meta-imp-initiator-consistent-p
      cut-meta-imp-procs-consistent-p

      ;; State predicates.
      good-state-p
      good-spec-state-p
      imp-spec-equivalent-p
      legal-input-sequencep
      good-procs-p
      good-proc-p
      good-channels-p
      all-initiators-stored-sids-have-smaller-counters-p
      nbrs-from-to-consistent-p
      nbrs-to-from-consistent-p

      ;; Recovery predicates.
      recovery-start-end-segment-p
      recovery-segment-sid

      ;; Snapshot predicates.
      completed-snapshot-p
      good-channel-snapshot-record-p
      good-snapshot-status-p
      one-process-snapshot-spec-equivalent-p
      one-process-replay-input-count-consistent-p
      all-process-receive-inputs-for-channels-p

      ;; Execution and replay functions.
      convert-to-spec-compatible-input-sequence
      replay-inputs-from-cut-meta
      replay-channel-snapshots
      system-step
      run-imp
      run-spec

      memberp
      uniquep
      subset)))))

;; This is proved for single process, now we will lift it for all
;; process ids.

;; Establish the replay invariant for every process in IDS.
;; Induct over IDS while keeping both segments fixed.

(defthm spec-imp-recovery-replays-inv-aux-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (sid      (cm-sid m))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))

         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))

         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))

         (imp-cur
          (system-step imp-next (first recovery-seg)))

         (rm-meta
          (recovery-segment-initial-meta imp-next recovery-seg)))

    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (legal-input-sequencep imp-end later-inputs)
          (recovery-start-end-segment-p imp-next recovery-seg)
          (equal (recovery-segment-sid imp-next recovery-seg)
                 sid)
          (subset ids (proc-ids imp-st)))

     (spec-imp-recovery-replays-inv-aux
      imp-cur spec-after-replay rm-meta ids)))

  :rule-classes nil
  :hints
  (("Goal"
    :induct (len ids)
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(len
       endp
       subset
       spec-imp-recovery-replays-inv-aux)))

   ("Subgoal *1/1"
    :use
    ((:instance
      spec-imp-recovery-replay-inv-at-recovery-segment-start
      (i (car ids)))))))


;; RUN-IMP and SYSTEM-STEP preserve the process IDs.
;; Therefore, the replay invariant holds for all processes
;; immediately after recovery initiation.

(defthm spec-imp-recovery-replays-inv-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (sid      (cm-sid m))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))

         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))

         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))

         (imp-cur
          (system-step imp-next (first recovery-seg)))

         (rm-meta
          (recovery-segment-initial-meta imp-next recovery-seg)))

    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (legal-input-sequencep imp-end later-inputs)
          (recovery-start-end-segment-p imp-next recovery-seg)
          (equal (recovery-segment-sid imp-next recovery-seg)
                 sid))

     (spec-imp-recovery-replays-inv
      imp-cur spec-after-replay rm-meta)))

  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance
      spec-imp-recovery-replays-inv-aux-at-recovery-segment-start
      (ids (proc-ids imp-st))))

    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(spec-imp-recovery-replays-inv
       proc-ids-of-system-step
       proc-ids-of-run-imp
       subset-reflexive)))))



;; At the beginning of recovery, only the initiator has
;; started recovery. Its restored local state agrees with
;; the specification after replay.
;;
;; For every other process, the specification retains its
;; local state from immediately after replay.

(defthm spec-imp-recovery-local-state-inv-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (sid      (cm-sid m))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))
         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))
         (imp-cur (system-step imp-next (first recovery-seg)))
         (rm-meta (recovery-segment-initial-meta
                   imp-next recovery-seg))
         (spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (legal-input-sequencep imp-end later-inputs)
          (recovery-start-end-segment-p imp-next recovery-seg)
          (equal (recovery-segment-sid imp-next recovery-seg)
                 sid))
     (spec-imp-recovery-local-state-inv
      imp-cur spec-cur spec-after-replay i rm-meta)))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance
      recovery-step-local-state-agrees-with-spec-replay-after-checkpoint-and-run-imp
      (input (first recovery-seg))))
    :expand ((:free (st) (legal-input-sequencep st recovery-seg))
             (:free (st) (run-spec st nil)))
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(spec-imp-recovery-local-state-inv
       rm-recovery-started-p
       memberp
       make-recovery-meta
       g-same-s
       g-of-s-different-src
       s-diff-s
       car-cons
       cdr-cons
       recovery-start-end-segment-p
       recovery-segment-initial-meta
       recovery-segment-sid
       recovery-segment-initiator
       latest-snapshot-id-for-proc
       starts-recovery-replay-for-sid-p
       recover-input-p
       legal-inputp
       endp
       proc-ids-of-run-imp)))))



;; Establish the local-state invariant for every process in IDS
;; by applying the single-process theorem to each process.

(defthm spec-imp-recovery-local-states-inv-aux-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (sid      (cm-sid m))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))
         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))
         (imp-cur (system-step imp-next (first recovery-seg)))
         (rm-meta (recovery-segment-initial-meta
                   imp-next recovery-seg))
         (spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (legal-input-sequencep imp-end later-inputs)
          (recovery-start-end-segment-p imp-next recovery-seg)
          (equal (recovery-segment-sid imp-next recovery-seg)
                 sid))
     (spec-imp-recovery-local-states-inv-aux
      imp-cur spec-cur spec-after-replay rm-meta ids)))
  :rule-classes nil
  :hints
  (("Goal"
    :induct (len ids)
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(len endp spec-imp-recovery-local-states-inv-aux)))
   ("Subgoal *1/1"
    :use
    ((:instance
      spec-imp-recovery-local-state-inv-at-recovery-segment-start
      (i (first ids)))))))



;; Immediately after the initiating recovery step, the local-state
;; invariant holds for every process in the implementation state.

(defthm spec-imp-recovery-local-states-inv-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (sid      (cm-sid m))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))
         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))
         (imp-cur (system-step imp-next (first recovery-seg)))
         (rm-meta (recovery-segment-initial-meta
                   imp-next recovery-seg))
         (spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (legal-input-sequencep imp-end later-inputs)
          (recovery-start-end-segment-p imp-next recovery-seg)
          (equal (recovery-segment-sid imp-next recovery-seg)
                 sid))
     (spec-imp-recovery-local-states-inv
      imp-cur spec-cur spec-after-replay rm-meta)))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance
      spec-imp-recovery-local-states-inv-aux-at-recovery-segment-start
      (ids (proc-ids
            (system-step
             (run-imp (run-imp imp-st input-seg) later-inputs)
             (first recovery-seg))))))
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(spec-imp-recovery-local-states-inv)))))









;; ----------------------------------------------------------------------
;; Establishing the channel invariant at the start of recovery
;; ----------------------------------------------------------------------
;;
;; We want SPEC-IMP-RECOVERY-CHANNELS-INV immediately after the first
;; input of RECOVERY-SEG. Fix a receiver I and an incoming sender J.
;; The question is why an empty specification channel can agree with an
;; implementation FIFO that still contains messages from before recovery.
;;
;; Where the two executions stand
;;
;;   IMP-END is the state after the checkpoint. Running LATER-INPUTS
;;   gives IMP-NEXT. We build RM-META from IMP-NEXT and execute the
;;   initiating :recover to obtain IMP-CUR. No later receive has run.
;;
;;   SPEC-AT-CUT is the result of running the converted before-cut
;;   inputs. Replaying the recorded receives gives SPEC-AFTER-REPLAY.
;;   The initial recovery log is empty, so
;;
;;     SPEC-CUR = (run-spec spec-after-replay nil) = SPEC-AFTER-REPLAY.
;;
;; Proof outline
;;
;;   1. Assume the specification FIFO J -> I is empty. Prove that a
;;      legal :recover establishes the invariant for this channel.
;;   2. Discharge the emptiness assumption using the checkpoint replay
;;      theorem. This is where the checkpoint enters the proof.
;;   3. Induct over the incoming senders of I, then over all receivers.
;;      Finally instantiate the receiver list with the process IDs.
;;
;; The local lemmas below handle the only branch that inspects the
;; implementation FIFO at initiation, when J is the initiator.

(encapsulate ()

  ;; Limit the FIFO inductions to the list and record operations they use.
  (local
   (in-theory
    (union-theories
     (theory 'minimal-theory)
     '(endp car-cons cdr-cons snoc project-channel-msgs-to-spec
       msgs-after-target-recovery-marker no-recovery-msgs-in-channel-p
       send-msg-all-outgoing-channels channel-state-of-setting-channel))))

  ;; PROJECT-CHANNEL-MSGS-TO-SPEC keeps only normal messages. Appending
  ;; a recovery marker therefore leaves the projection unchanged.
  (local
   (defthm rcs-project-snoc-recovery
     (implies (equal (msg-type msg) :recovery)
              (equal (project-channel-msgs-to-spec (snoc msgs msg))
                     (project-channel-msgs-to-spec msgs)))
     :hints (("Goal" :induct (snoc msgs msg)))))

  ;; Apply the same reasoning to the suffix after the first target marker.
  ;; If the marker already occurred, the appended message is filtered out
  ;; of that suffix. Otherwise the suffix is NIL both before and after
  ;; the append, whether the new message carries the target SID or not.
  (local
   (defthm rcs-project-suffix-of-snoc-recovery
     (implies
      (equal (msg-type msg) :recovery)
      (equal
       (project-channel-msgs-to-spec
        (msgs-after-target-recovery-marker sid (snoc msgs msg)))
       (project-channel-msgs-to-spec
        (msgs-after-target-recovery-marker sid msgs))))
     :hints (("Goal" :induct (snoc msgs msg)))))

  ;; Induct over the broadcast destinations. At each step either the
  ;; selected FIFO is unchanged or the preceding SNOC lemma applies.
  ;; The result lets ACL2 rewrite the projected suffix after a broadcast
  ;; to the projected suffix of the original FIFO.
  (local
   (defthm rcs-project-suffix-of-broadcast
     (implies
      (equal (msg-type msg) :recovery)
      (equal
       (project-channel-msgs-to-spec
        (msgs-after-target-recovery-marker
         sid (channel-state
              src dst (send-msg-all-outgoing-channels msg src nbrs channels))))
       (project-channel-msgs-to-spec
        (msgs-after-target-recovery-marker
         sid (channel-state src dst channels)))))
     :hints
     (("Goal"
       :induct (send-msg-all-outgoing-channels msg src nbrs channels)
       :in-theory (disable project-channel-msgs-to-spec
                           msgs-after-target-recovery-marker snoc)))))

  ;; The suffix search returns NIL if it reaches the end without finding
  ;; a target marker, even when the FIFO contains normal messages.
  (local
   (defthm rcs-suffix-when-no-recovery-msgs
     (implies (no-recovery-msgs-in-channel-p msgs)
              (equal (msgs-after-target-recovery-marker sid msgs) nil))
     :hints (("Goal" :induct (no-recovery-msgs-in-channel-p msgs)))))

  ;; Why legality matters
  ;;
  ;; Suppose R-OLD and R both carry the target SID. In (A R-OLD B R),
  ;; the search stops at R-OLD and the projected suffix still contains B.
  ;; Appending R alone would therefore fail to establish emptiness.
  ;;
  ;; LEGAL-INPUTP excludes queued recovery messages before :recover.
  ;; The two instances specialize that global fact first to the
  ;; initiator's outgoing channels and then to destination I.
  (local
   (defthm rcs-no-recovery-msgs-before-initiation
     (implies (and (recover-input-p input)
                   (legal-inputp st input)
                   (memberp i (proc-ids st)))
              (no-recovery-msgs-in-channel-p
               (channel-state (pid input) i (channels st))))
     :rule-classes nil
     :hints
     (("Goal"
       :do-not-induct t
       :use ((:instance no-recovery-msgs-in-channels-p-implies-for-member-src
                        (srcs (proc-ids st)) (dsts (proc-ids st))
                        (src (pid input)) (channels (channels st)))
             (:instance no-recovery-msgs-for-dsts-p-implies-for-member-dst
                        (dsts (proc-ids st)) (dst i)
                        (src (pid input)) (channels (channels st))))
       :in-theory (union-theories (theory 'minimal-theory)
                                  '(recover-input-p legal-inputp))))))

  ;; Step 1. Prove the invariant for one legal recovery step.
  ;;
  ;; MAKE-RECOVERY-META puts only (PID INPUT) in the started set.
  ;; Consider the three branches of SPEC-IMP-RECOVERY-ONE-CHANNEL-INV.
  ;;
  ;;   Case 1. J has not started recovery.
  ;;     The invariant asks only that the specification FIFO be NIL.
  ;;     This follows from the empty-channel hypothesis and the empty
  ;;     recovery input log. The contents of the implementation FIFO
  ;;     are irrelevant in this branch.
  ;;
  ;;   Case 2. J has started and I still expects J's marker.
  ;;     J must be the initiator. For example, if A and B are normal
  ;;     messages, the broadcast changes (A B) to (A B R), where R
  ;;     is the recovery marker. The suffix after R is NIL.
  ;;
  ;;     ACL2 proves this for an arbitrary FIFO by rewriting the
  ;;     projected suffix back to its value before the broadcast.
  ;;     Legality rules out any earlier recovery marker, so the old
  ;;     suffix is NIL. Its projection equals the empty spec FIFO.
  ;;
  ;;   Case 3. J has started and the channel is closed.
  ;;     This branch is unreachable. If I differs from J, then I has
  ;;     not started and RECOVERY-MARKER-EXPECTED-P holds. If I = J,
  ;;     the incoming-neighbor hypothesis puts J in I's initial waiting
  ;;     row, so the marker is expected even on a self-channel.
  (defthmd spec-imp-recovery-one-channel-inv-after-legal-recover
    (let* ((rm-meta (make-recovery-meta sid (pid input) st))
           (imp-cur (system-step st input))
           (spec-cur (run-spec spec-after-replay
                               (rm-inputs-during-recovery rm-meta))))
      (implies
       (and (recover-input-p input)
            (legal-inputp st input)
            (memberp i (proc-ids st))
            (memberp j (nbrs-from (g i (procs st))))
            (equal (channel-state j i (channels spec-after-replay)) nil))
       (spec-imp-recovery-one-channel-inv spec-cur imp-cur rm-meta i j)))
    :hints
    (("Goal"
      :do-not-induct t
      :use rcs-no-recovery-msgs-before-initiation
      :expand ((run-spec spec-after-replay nil))
      :in-theory
      (union-theories
       (theory 'minimal-theory)
       '(spec-imp-recovery-one-channel-inv
         make-recovery-meta rm-recovery-started-p rm-waiting-recovery-for
         recovery-marker-expected-p memberp endp
         recover-input-p system-step step-recover
         g-same-s g-of-s-different-src s-diff-s car-cons cdr-cons
         msg-type-of-create-recovery-message
         rcs-project-suffix-of-broadcast
         rcs-suffix-when-no-recovery-msgs
         (:executable-counterpart project-channel-msgs-to-spec)))))))

;; Step 2. Connect checkpoint replay to the initiating recovery step.
;;
;; The :USE hint supplies the missing hypothesis from Step 1,
;;
;;   (equal (channel-state j i (channels spec-after-replay)) nil).
;;
;; RECOVERY-START-END-SEGMENT-P ensures the first input is :recover.
;; Expanding LEGAL-INPUT-SEQUENCEP once gives its legality in IMP-NEXT.
;; RUN-IMP preserves process IDs and incoming neighbors, so J -> I is
;; still a valid channel there.
;;
;; This argument uses only the emptiness of the replayed channel. It
;; needs neither SID agreement nor a separate legality hypothesis for
;; LATER-INPUTS. Proving that the restored local state matches the
;; replayed local state is a separate obligation.

(defthmd spec-imp-recovery-one-channel-inv-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))
         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))
         (imp-cur (system-step imp-next (first recovery-seg)))
         (rm-meta (recovery-segment-initial-meta imp-next recovery-seg))
         (spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (recovery-start-end-segment-p imp-next recovery-seg)
          (memberp i (proc-ids imp-st))
          (memberp j (nbrs-from (g i (procs imp-st)))))
     (spec-imp-recovery-one-channel-inv spec-cur imp-cur rm-meta i j)))
  :hints
  (("Goal"
    :do-not-induct t
    :use incoming-spec-channel-empty-after-checkpoint-and-run-imp
    :expand ((:free (st) (legal-input-sequencep st recovery-seg)))
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(spec-imp-recovery-one-channel-inv-after-legal-recover
       recovery-start-end-segment-p recovery-segment-initial-meta
       recovery-segment-initiator endp
       proc-ids-of-run-imp nbrs-from-of-g-of-run-imp)))))

;; Step 3a. Fix I and induct over its incoming senders.
;; The empty list satisfies the invariant. For a nonempty list, SUBSET
;; makes (FIRST NBRS) a valid sender for Step 2 and preserves the subset
;; hypothesis needed to apply the induction hypothesis to (REST NBRS).

(defthmd spec-imp-recovery-incoming-channels-inv-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))
         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))
         (imp-cur (system-step imp-next (first recovery-seg)))
         (rm-meta (recovery-segment-initial-meta imp-next recovery-seg))
         (spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (recovery-start-end-segment-p imp-next recovery-seg)
          (memberp i (proc-ids imp-st))
          (subset nbrs (nbrs-from (g i (procs imp-st)))))
     (spec-imp-recovery-incoming-channels-inv spec-cur imp-cur rm-meta i nbrs)))
  :hints
  (("Goal"
    :induct (len nbrs)
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(len endp subset spec-imp-recovery-incoming-channels-inv
       spec-imp-recovery-one-channel-inv-at-recovery-segment-start)))))

;; Step 3b. Induct over the receivers in IDS.
;; For (FIRST IDS), the invariant reads NBRS-FROM in IMP-CUR. The
;; SYSTEM-STEP and RUN-IMP rules rewrite this list to the one in IMP-ST,
;; so SUBSET-REFLEXIVE lets Step 3a cover the whole list. The induction
;; hypothesis covers the remaining receivers.

(defthm spec-imp-recovery-channels-inv-aux-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))
         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))
         (imp-cur (system-step imp-next (first recovery-seg)))
         (rm-meta (recovery-segment-initial-meta imp-next recovery-seg))
         (spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (recovery-start-end-segment-p imp-next recovery-seg)
          (subset ids (proc-ids imp-st)))
     (spec-imp-recovery-channels-inv-aux spec-cur imp-cur rm-meta ids)))
  :rule-classes nil
  :hints
  (("Goal"
    :induct (len ids)
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(len endp subset subset-reflexive
       nbrs-from-of-g-of-system-step nbrs-from-of-g-of-run-imp
       spec-imp-recovery-channels-inv-aux
       spec-imp-recovery-incoming-channels-inv-at-recovery-segment-start)))))

;; Step 3c. Unfold the state-level invariant once.
;; Its receiver list is (PROC-IDS IMP-CUR). Since SYSTEM-STEP and
;; RUN-IMP preserve process IDs, the instance of Step 3b with
;; (PROC-IDS IMP-ST) covers exactly this list.

(defthm spec-imp-recovery-channels-inv-at-recovery-segment-start
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))
         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))
         (imp-cur (system-step imp-next (first recovery-seg)))
         (rm-meta (recovery-segment-initial-meta imp-next recovery-seg))
         (spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (recovery-start-end-segment-p imp-next recovery-seg))
     (spec-imp-recovery-channels-inv spec-cur imp-cur rm-meta)))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use ((:instance spec-imp-recovery-channels-inv-aux-at-recovery-segment-start
                     (ids (proc-ids imp-st))))
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(spec-imp-recovery-channels-inv subset-reflexive
       proc-ids-of-system-step proc-ids-of-run-imp)))))





;; ----------------------------------------------------------------------
;; Relate the scanner to the execution of the complete recovery segment.
;; ----------------------------------------------------------------------
;;
;; The first input initiates recovery. The preservation theorem starts
;; immediately AFTER it, so both segment functions receive only the tail.
;; The scanner uses the full trace and starts that tail at index 1.
;; Its final index is essential. A scan that stops early would establish
;; the invariants only for a prefix of the implementation run.

(encapsulate ()

  ;; The scanner starts at a natural index and advances by one per step.
  (local
   (defthm rse-index-natp
     (implies (natp idx)
              (natp (recovery-result-idx
                     (scan-until-recovery-done-aux inputs trace idx m))))
     :rule-classes :type-prescription
     :hints
     (("Goal"
       :induct (scan-until-recovery-done-aux inputs trace idx m)
       :in-theory (disable recovery-done-p recover-input-p
                           process-recovery-step)))))

  ;; Prepending one state and advancing the index by one preserves the
  ;; metadata and shifts the returned index by exactly one.
  (local
   (defthm rse-shift-scan
     (let ((full (scan-until-recovery-done-aux
                  inputs (cons st trace) (1+ idx) m))
           (tail (scan-until-recovery-done-aux inputs trace idx m)))
       (implies (natp idx)
                (and (equal (recovery-result-meta full)
                            (recovery-result-meta tail))
                     (equal (recovery-result-idx full)
                            (1+ (recovery-result-idx tail))))))
     :hints
     (("Goal"
       :induct (scan-until-recovery-done-aux inputs trace idx m)
       :expand ((scan-until-recovery-done-aux
                 inputs (cons st trace) (1+ idx) m)
                (scan-until-recovery-done-aux inputs trace idx m)
                (nth (1+ idx) (cons st trace)))
       :in-theory (disable recovery-done-p recover-input-p
                           process-recovery-step)))))

  ;; If the scan consumes all remaining inputs, the two stopping tests
  ;; cannot truncate a nonempty run. The ordinary and recovery runs then
  ;; end at the same state, with the metadata computed by the scanner.
  (local
   (defthm rse-full-scan
     (let ((result (scan-until-recovery-done-aux
                    inputs (run-imp-trace st inputs) 0 m)))
       (implies
        (equal (recovery-result-idx result) (len inputs))
        (and (equal (run-recovery-segment inputs st m)
                    (run-imp st inputs))
             (equal (recovery-result-meta result)
                    (process-recovery-segment inputs st m)))))
     :rule-classes nil
     :hints
     (("Goal"
       :induct (run-recovery-segment inputs st m)
       :expand ((scan-until-recovery-done-aux
                 inputs (run-imp-trace st inputs) 0 m))
       :in-theory
       (disable system-step process-recovery-step
                recovery-done-p recover-input-p)))))

  ;; The segment predicate provides both completion and the exact index.
  ;; These equalities allow later proofs to use the public end state and
  ;; metadata without unfolding the scanner.
  (defthm recovery-segment-execution-at-end
    (let* ((imp-cur (system-step st (first input-seg)))
           (rm-meta (recovery-segment-initial-meta st input-seg))
           (inputs  (rest input-seg))
           (rm-end  (recovery-segment-meta st input-seg)))
      (implies
       (recovery-start-end-segment-p st input-seg)
       (and (equal (run-recovery-segment inputs imp-cur rm-meta)
                   (run-imp st input-seg))
            (equal (process-recovery-segment inputs imp-cur rm-meta)
                   rm-end)
            (recovery-done-p rm-end))))
    :rule-classes nil
    :hints
    (("Goal"
      :do-not-induct t
      :use ((:instance rse-full-scan
                       (inputs (rest input-seg))
                       (st (system-step st (first input-seg)))
                       (m (recovery-segment-initial-meta st input-seg))))
      :expand ((run-imp st input-seg) (run-imp-trace st input-seg)
               (len input-seg) (nthcdr 1 input-seg))
      :in-theory
      (disable good-state-p legal-input-sequencep recover-input-p
               system-step recovery-done-p process-recovery-step
               recovery-segment-sid make-recovery-meta
               run-recovery-segment process-recovery-segment
               scan-until-recovery-done-aux)))))

;; ----------------------------------------------------------------------
;; Apply the existing preservation theorem to the inputs after :recover.
;; ----------------------------------------------------------------------
;;
;; IMP-NEXT precedes the initiating input. IMP-CUR follows it. The
;; recovery metadata is built from IMP-NEXT, but its started set and
;; waiting rows already describe IMP-CUR. Use the three invariants at
;; IMP-CUR as the induction base and keep SPEC-AFTER-REPLAY fixed.

(defthmd spec-imp-recovery-local-and-channel-invs-over-recovery-segment
  (let* ((imp-cur (system-step imp-next (first recovery-seg)))
         (rm-meta (recovery-segment-initial-meta imp-next recovery-seg))
         (spec-cur (run-spec spec-after-replay
                             (rm-inputs-during-recovery rm-meta)))
         (imp-final (run-imp imp-next recovery-seg))
         (rm-final (recovery-segment-meta imp-next recovery-seg))
         (spec-final (run-spec spec-after-replay
                               (rm-inputs-during-recovery rm-final))))
    (implies
     (and (recovery-start-end-segment-p imp-next recovery-seg)
          (good-spec-state-p spec-after-replay)
          (spec-imp-recovery-nbrs-to-agree-p
           imp-next spec-after-replay (proc-ids imp-next))
          (spec-imp-recovery-replays-inv
           imp-cur spec-after-replay rm-meta)
          (spec-imp-recovery-local-states-inv
           imp-cur spec-cur spec-after-replay rm-meta)
          (spec-imp-recovery-channels-inv spec-cur imp-cur rm-meta))
     (and (spec-imp-recovery-local-states-inv
           imp-final spec-final spec-after-replay rm-final)
          (spec-imp-recovery-channels-inv spec-final imp-final rm-final))))
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance recovery-segment-execution-at-end
                (st imp-next) (input-seg recovery-seg))
     (:instance recovery-initial-meta-facts
                (st imp-next) (input (first recovery-seg)))
     (:instance spec-imp-recovery-local-and-channel-invs-at-recovery-completion
                (imp-cur (system-step imp-next (first recovery-seg)))
                (rm-meta (recovery-segment-initial-meta imp-next recovery-seg))
                (inputs (rest recovery-seg))))
    ;; One expansion supplies legality of both the initiator and the tail.
    :expand ((legal-input-sequencep imp-next recovery-seg))
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(recovery-start-end-segment-p recovery-segment-initial-meta
       recovery-segment-sid recovery-segment-initiator
       latest-snapshot-id-for-proc recover-input-p endp
       good-state-p-of-system-step-when-legal-inputp
       no-queued-checkpoint-markers-p-after-legal-recover
       proc-ids-of-system-step
       spec-imp-recovery-nbrs-to-agree-p-of-system-step
       spec-imp-recovery-nbrs-to-agree-p-of-run-spec)))))

;; The two systems start with identical outgoing neighbors. The
;; implementation and specification runs preserve those neighbor lists
;; even though they execute different sequences of inputs.

(local
 (defthm rse-nbrs-to-from-equivalent-procs
   (implies (procs-equivalent-p ids (procs imp-st) (procs spec-st))
            (spec-imp-recovery-nbrs-to-agree-p imp-st spec-st ids))
   :hints
   (("Goal"
     :induct (len ids)
     :in-theory
     (union-theories
      (theory 'minimal-theory)
      '(len endp procs-equivalent-p proc-equivalent-p
        spec-imp-recovery-nbrs-to-agree-p))))))

(local
 (defthm rse-nbrs-to-of-run-imp
   (equal (spec-imp-recovery-nbrs-to-agree-p
           (run-imp st inputs) spec-st ids)
          (spec-imp-recovery-nbrs-to-agree-p st spec-st ids))
   :hints
   (("Goal"
     :induct (run-imp st inputs)
     :in-theory
     (union-theories
      (theory 'minimal-theory)
      '(run-imp endp spec-imp-recovery-nbrs-to-agree-p-of-system-step))))))

;; ----------------------------------------------------------------------
;; State-level correspondence at the end of a complete recovery segment.
;; ----------------------------------------------------------------------
;;
;; Use the checkpoint metadata M to construct SPEC-AFTER-REPLAY once.
;; Then execute only the inputs retained in the final recovery metadata.
;; The implementation executes every input in RECOVERY-SEG, including
;; the initiating :recover. Both invariants refer to these same endpoints.
;;
;; The start theorems supply the three initial invariants. The previous
;; segment theorem supplies preservation and completion, so this last
;; step needs no induction or extra assumptions about the final state.

(defthm spec-imp-recovery-local-and-channel-invs-at-recovery-segment-end
  (let* ((m        (checkpoint-segment-meta imp-st input-seg))
         (sid      (cm-sid m))
         (imp-end  (run-imp imp-st input-seg))
         (imp-next (run-imp imp-end later-inputs))
         (spec-at-cut
          (run-spec
           spec-st
           (convert-to-spec-compatible-input-sequence
            imp-st (cm-before-cut-input-sequence m))))
         (spec-after-replay
          (run-spec spec-at-cut
                    (replay-inputs-from-cut-meta imp-next m)))
         (imp-final (run-imp imp-next recovery-seg))
         (rm-final  (recovery-segment-meta imp-next recovery-seg))
         (spec-final
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-final))))
    (implies
     (and (checkpoint-start-end-segment-p imp-st input-seg)
          (good-spec-state-p spec-st)
          (imp-spec-equivalent-p imp-st spec-st)
          (legal-input-sequencep imp-end later-inputs)
          (recovery-start-end-segment-p imp-next recovery-seg)
          (equal (recovery-segment-sid imp-next recovery-seg) sid))
     (and (spec-imp-recovery-local-states-inv
           imp-final spec-final spec-after-replay rm-final)
          (spec-imp-recovery-channels-inv
           spec-final imp-final rm-final))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use (spec-imp-recovery-replays-inv-at-recovery-segment-start
          spec-imp-recovery-local-states-inv-at-recovery-segment-start
          spec-imp-recovery-channels-inv-at-recovery-segment-start)
    :in-theory
    (union-theories
     (theory 'minimal-theory)
     '(spec-imp-recovery-local-and-channel-invs-over-recovery-segment
       good-spec-state-p-of-run-spec-when-input-sequencep
       spec-imp-recovery-nbrs-to-agree-p-of-run-spec
       rse-nbrs-to-of-run-imp rse-nbrs-to-from-equivalent-procs
       imp-spec-equivalent-p proc-ids-of-run-imp)))))




(encapsulate ()

  ;; Every specification step preserves the process IDs and each
  ;; process's incoming neighbors. Prove both facts together so this
  ;; proof also works in books without a separate ID preservation rule.
  (local
   (defthm rseq-ids-and-nbrs-from-of-spec-step
     (and (equal (proc-ids (spec-step st input))
                 (proc-ids st))
          (equal (nbrs-from (g i (procs (spec-step st input))))
                 (nbrs-from (g i (procs st)))))
     :hints
     (("Goal"
       :cases ((equal i (pid input)))
       :in-theory
       (union-theories
        (theory 'minimal-theory)
        '(spec-step spec-step-rcv spec-step-normal
          g-of-s-different-src g-same-s s-diff-s
          nbrs-from-of-g-of-normal-update))))))

  (local
   (defthm rseq-ids-and-nbrs-from-of-run-spec
     (and (equal (proc-ids (run-spec st inputs))
                 (proc-ids st))
          (equal (nbrs-from (g i (procs (run-spec st inputs))))
                 (nbrs-from (g i (procs st)))))
     :hints
     (("Goal"
       :induct (run-spec st inputs)
       :in-theory
       (union-theories
        (theory 'minimal-theory)
        '(run-spec endp rseq-ids-and-nbrs-from-of-spec-step))))))

  ;; The two runs may have different inputs and lengths. Strip one
  ;; RUN-IMP and one RUN-SPEC from each neighbor comparison at a time.
  (local
   (defthm rseq-neighbors-of-runs
     (let ((ps (procs (run-imp imp-st imp-inputs)))
           (qs (procs (run-spec spec-st spec-inputs))))
       (and (equal (same-nbrs-from-p ids ps qs)
                   (same-nbrs-from-p ids (procs imp-st) (procs spec-st)))
            (equal (same-nbrs-to-p ids ps qs)
                   (same-nbrs-to-p ids (procs imp-st) (procs spec-st)))))
     :hints
     (("Goal"
       :induct (len ids)
       :in-theory
       (union-theories
        (theory 'minimal-theory)
        '(len endp same-nbrs-from-p same-nbrs-to-p
          nbrs-from-of-g-of-run-imp rseq-ids-and-nbrs-from-of-run-spec
          nbrs-to-of-run-imp nbrs-to-of-run-spec))))))

  ;; Initial equivalence gives both neighbor agreements on the
  ;; original process list. Local states may diverge during execution.
  (local
   (defthm rseq-neighbors-when-procs-equivalent
     (implies (procs-equivalent-p ids ps qs)
              (and (same-nbrs-from-p ids ps qs)
                   (same-nbrs-to-p ids ps qs)))
     :hints
     (("Goal"
       :induct (len ids)
       :in-theory
       (union-theories
        (theory 'minimal-theory)
        '(len endp procs-equivalent-p proc-equivalent-p
          same-nbrs-from-p same-nbrs-to-p))))))

  ;; The recovery scan starts just after the initiating :recover.
  ;; Its end index equals the segment length, so the metadata is
  ;; consistent with the state reached by the full implementation run.
  (local
   (defthm rseq-final-state-and-meta
     (let ((imp-final (run-imp st input-seg))
           (rm-final  (recovery-segment-meta st input-seg)))
       (implies
        (recovery-start-end-segment-p st input-seg)
        (and (good-state-p imp-final)
             (recovery-meta-imp-consistent-p rm-final imp-final)
             (recovery-done-p rm-final))))
     :rule-classes nil
     :hints
     (("Goal"
       :do-not-induct t
       :use (recovery-segment-execution-at-end
             (:instance recovery-invariants-after-legal-start
                        (start (first input-seg))
                        (inputs (rest input-seg)))
             (:instance good-state-p-of-run-imp-when-legal-input-sequencep
                        (inputs input-seg)))
       :in-theory
       (union-theories
        (theory 'minimal-theory)
        '(recovery-start-end-segment-p recovery-segment-initial-meta
          recovery-segment-sid recovery-segment-initiator
          latest-snapshot-id-for-proc cons-car-cdr))))))

  ;; Apply the existing completion theorem to the actual endpoints.
  ;; Keeping this rule local lets ACL2 bind SPEC-AFTER-REPLAY directly
  ;; from the final RUN-SPEC call in the main theorem.
  (local
   (defthm rseq-equivalence-from-final-invariants
     (let* ((imp-final (run-imp imp-next recovery-seg))
            (rm-final  (recovery-segment-meta imp-next recovery-seg))
            (spec-final
             (run-spec spec-after-replay
                       (rm-inputs-during-recovery rm-final)))
            (ids (proc-ids imp-next)))
       (implies
        (and (recovery-start-end-segment-p imp-next recovery-seg)
             (equal ids (proc-ids spec-after-replay))
             (same-nbrs-from-p ids (procs imp-next) (procs spec-after-replay))
             (same-nbrs-to-p ids (procs imp-next) (procs spec-after-replay))
             (spec-imp-recovery-local-states-inv
              imp-final spec-final spec-after-replay rm-final)
             (spec-imp-recovery-channels-inv
              spec-final imp-final rm-final))
        (imp-spec-equivalent-p imp-final spec-final)))
     :hints
     (("Goal"
       :do-not-induct t
       :use
       ((:instance rseq-final-state-and-meta
                   (st imp-next) (input-seg recovery-seg))
        (:instance imp-spec-equivalent-p-at-recovery-completion
                   (imp-cur (run-imp imp-next recovery-seg))
                   (rm-meta (recovery-segment-meta imp-next recovery-seg))
                   (spec-cur
                    (run-spec spec-after-replay
                              (rm-inputs-during-recovery
                               (recovery-segment-meta imp-next recovery-seg))))))
       :in-theory
       (union-theories
        (theory 'minimal-theory)
        '(proc-ids-of-run-imp rseq-ids-and-nbrs-from-of-run-spec
          rseq-neighbors-of-runs))))))

  ;; Run the implementation through checkpoint, later inputs and recovery.
  ;; The specification executes the converted before-cut inputs, replays
  ;; the recorded receives, then executes the retained recovery inputs.
  ;; The matching SID connects the recovery to this checkpoint.
  
  (defthm imp-spec-equivalent-p-at-recovery-segment-end
    (let* ((m        (checkpoint-segment-meta imp-st input-seg))
           (sid      (cm-sid m))
           (imp-end  (run-imp imp-st input-seg))
           (imp-next (run-imp imp-end later-inputs))
           (spec-at-cut
            (run-spec
             spec-st
             (convert-to-spec-compatible-input-sequence
              imp-st (cm-before-cut-input-sequence m))))
           (spec-after-replay
            (run-spec spec-at-cut
                      (replay-inputs-from-cut-meta imp-next m)))
           (imp-final (run-imp imp-next recovery-seg))
           (rm-final  (recovery-segment-meta imp-next recovery-seg))
           (spec-final
            (run-spec spec-after-replay
                      (rm-inputs-during-recovery rm-final))))
      (implies
       (and (checkpoint-start-end-segment-p imp-st input-seg)
            (good-spec-state-p spec-st)
            (imp-spec-equivalent-p imp-st spec-st)
            (legal-input-sequencep imp-end later-inputs)
            (recovery-start-end-segment-p imp-next recovery-seg)
            (equal (recovery-segment-sid imp-next recovery-seg) sid))
       (imp-spec-equivalent-p imp-final spec-final)))
    :rule-classes nil
    :hints
    (("Goal"
      :do-not-induct t
      :use spec-imp-recovery-local-and-channel-invs-at-recovery-segment-end
      :in-theory
      (union-theories
       (theory 'minimal-theory)
       '(rseq-equivalence-from-final-invariants
         rseq-neighbors-of-runs rseq-neighbors-when-procs-equivalent
         proc-ids-of-run-imp rseq-ids-and-nbrs-from-of-run-spec
         imp-spec-equivalent-p))))))







