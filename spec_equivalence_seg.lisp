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

;; Processing a recovery input preserves the target recovery SID.
(defthm rm-sid-of-process-recovery-step
  (equal
   (rm-sid (process-recovery-step input st m))
   (rm-sid m))
  :hints
  (("Goal"
    :in-theory
    (disable current-msg-for-receive))))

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
