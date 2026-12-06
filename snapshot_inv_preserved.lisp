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

(include-book "snapshot_channel_preds")


(local
  (defthm legal-inputp-of-before-state-when-process-uncut
    (implies
     (and
      (before-imp-state-agree-p m imp-st before-st)
      (recovery-free-state-p before-st)
      (cl-checkpoint-body-input-p input)
      (legal-inputp imp-st input)
      (cm-cut-not-taken-p m (pid input)))
     (legal-inputp before-st input))
    :rule-classes ((:rewrite :match-free :all))
    :hints
    (("Goal"
      :do-not-induct t
      :cases ((equal (ttype input) :receive)
              (equal (ttype input) :start-checkpoint))
      :use
      ((:instance
        before-imp-state-agree-aux-p-implies-one-uncut-process-agrees-p
        (ids (proc-ids imp-st))
        (i (pid input)))
       (:instance
        before-imp-state-agree-aux-p-implies-one-incoming-channel
        (ids (proc-ids imp-st))
        (i (pid input))
        (incoming-nbr (sender input))))
      :in-theory
      (disable
       before-imp-state-agree-aux-p
        uncut-incoming-channels-agree-p
        channel-through-target-marker
        any-proc-recovering-p
        no-recovery-msgs-in-channels-p)))))

; The before-cut execution advances exactly when the acting process was
; uncut before the implementation step.

(local
 (defthm before-cut-state-from-meta-after-process-cut-step
    (equal
     (before-cut-state-from-meta
      imp-st-start (process-cut-step input st m))
     (if (cm-cut-not-taken-p m (pid input))
         (system-step
          (before-cut-state-from-meta imp-st-start m) input)
       (before-cut-state-from-meta imp-st-start m)))
    :hints
    (("Goal"
      :do-not-induct t
      :cases ((cm-cut-not-taken-p m (pid input)))
      :in-theory
      (disable
       system-step run-imp)))))

; Supply both reconstructed-state hypotheses needed by the next
; application of the one-step agreement theorem.
(local
  (defthm before-cut-state-well-formed-preserved-by-one-step
    (let ((before-st
           (before-cut-state-from-meta imp-st-start m)))
      (implies
       (and
        (good-state-p before-st)
        (recovery-free-state-p before-st)
        (cl-checkpoint-body-input-p input)
        (legal-inputp st input)
        (before-imp-state-agree-p m st before-st))
       (let ((before-st-next
              (before-cut-state-from-meta
               imp-st-start (process-cut-step input st m))))
         (and
          (good-state-p before-st-next)
          (recovery-free-state-p before-st-next)))))
    :hints
    (("Goal"
      :do-not-induct t
      :cases ((cm-cut-not-taken-p m (pid input)))
      :use
      ((:instance legal-inputp-of-before-state-when-process-uncut
        (imp-st st)
        (before-st (before-cut-state-from-meta imp-st-start m)))
       (:instance good-state-p-of-system-step-when-legal-inputp
        (st (before-cut-state-from-meta imp-st-start m)))
       (:instance recovery-free-state-p-preserved-by-checkpoint-body-step
        (st (before-cut-state-from-meta imp-st-start m))))
      :in-theory
       (disable
        before-cut-state-from-meta
        process-cut-step
        system-step
        run-imp
        legal-inputp
        cl-checkpoint-body-input-p
        good-state-p
        recovery-free-state-p
        before-imp-state-agree-p
        cm-cut-not-taken-p
        legal-inputp-of-before-state-when-process-uncut
        good-state-p-of-system-step-when-legal-inputp
        recovery-free-state-p-preserved-by-checkpoint-body-step)))))

; Cut-phase consistency over a legal checkpoint-body input sequence.
(defthm
  all-processes-channel-cut-phase-consistent-p-preserved-by-inputs
  (implies
   (and
    (good-state-p st)
    (recovery-free-state-p st)
    (good-cut-meta-p m)
    (cut-meta-imp-consistent-p m st)
    (cl-checkpoint-body-inputs-p inputs)
    (legal-input-sequencep st inputs)
    (all-processes-channel-cut-phase-consistent-p m st))
   (all-processes-channel-cut-phase-consistent-p
    (process-cut-segment inputs st m)
    (run-imp st inputs)))
  :hints
  (("Goal"
    :induct (process-cut-segment inputs st m)
    :in-theory
    (disable
     all-processes-channel-cut-phase-consistent-p
      good-state-p
      recovery-free-state-p
      good-cut-meta-p
      cut-meta-imp-consistent-p
      legal-inputp
      cl-checkpoint-body-input-p
      process-cut-step
      system-step))))

; Before/implementation agreement over a legal checkpoint-body sequence.
; IMP-ST-START remains fixed during induction: it is the starting state
; used to reconstruct the before-cut history, not the current state.



(defthm before-imp-state-agree-p-preserved-by-inputs-history
  (let ((before-st-cur
         (before-cut-state-from-meta imp-st-start m-cur)))
    (implies
     (and
      (good-state-p imp-st-cur)
      (good-state-p before-st-cur)
      (recovery-free-state-p imp-st-cur)
      (recovery-free-state-p before-st-cur)
      (good-cut-meta-p m-cur)
      (cut-meta-imp-consistent-p m-cur imp-st-cur)
      (cl-checkpoint-body-inputs-p inputs)
      (legal-input-sequencep imp-st-cur inputs)
      (before-imp-state-agree-p
       m-cur imp-st-cur before-st-cur)
      (all-processes-channel-cut-phase-consistent-p
       m-cur imp-st-cur))
     (let* ((m-final
             (process-cut-segment inputs imp-st-cur m-cur))
            (imp-st-final
             (run-imp imp-st-cur inputs))
            (before-st-final
             (before-cut-state-from-meta imp-st-start m-final)))
       (before-imp-state-agree-p
        m-final imp-st-final before-st-final))))
  :hints
  (("Goal"
    :induct (process-cut-segment inputs imp-st-cur m-cur)
    :in-theory
    (disable
     before-imp-state-agree-p
     before-cut-state-from-meta-after-process-cut-step
      all-processes-channel-cut-phase-consistent-p
      before-cut-state-from-meta
      good-state-p
      recovery-free-state-p
      good-cut-meta-p
      cut-meta-imp-consistent-p
      legal-inputp
      cl-checkpoint-body-input-p
      process-cut-step
      system-step))))




(defthm
  all-processes-channel-snapshot-invariant-p-preserved-by-inputs-history
  (let ((before-st-cur
         (before-cut-state-from-meta imp-st-start m-cur)))
    (implies
     (and
      (good-state-p imp-st-cur)
      (good-state-p before-st-cur)
      (recovery-free-state-p imp-st-cur)
      (recovery-free-state-p before-st-cur)
      (good-cut-meta-p m-cur)
      (cut-meta-imp-consistent-p m-cur imp-st-cur)
      (cl-checkpoint-body-inputs-p inputs)
      (legal-input-sequencep imp-st-cur inputs)
      (before-imp-state-agree-p
       m-cur imp-st-cur before-st-cur)
      (all-processes-channel-cut-phase-consistent-p
       m-cur imp-st-cur)
      (all-processes-channel-snapshot-invariant-p
       m-cur imp-st-cur before-st-cur))
     (let* ((m-final
             (process-cut-segment inputs imp-st-cur m-cur))
            (imp-st-final
             (run-imp imp-st-cur inputs))
            (before-st-final
             (before-cut-state-from-meta imp-st-start m-final)))
       (all-processes-channel-snapshot-invariant-p
        m-final imp-st-final before-st-final))))
  :hints
  (("Goal"
    :induct (process-cut-segment inputs imp-st-cur m-cur)
    :in-theory
    (disable
     all-processes-channel-snapshot-invariant-p
      before-imp-state-agree-p
      all-processes-channel-cut-phase-consistent-p
      before-cut-state-from-meta
      before-cut-state-from-meta-after-process-cut-step
      good-state-p
      recovery-free-state-p
      good-cut-meta-p
      cut-meta-imp-consistent-p
      legal-inputp
      cl-checkpoint-body-input-p
      process-cut-step
      system-step))))



;; (in-package "ACL2")
;; (include-book "snapshot_channel_inv_preserved")

; Before the cut, compare current local states. After the cut, compare
; the before-cut local state with the local state recorded for CM-SID.
(defun one-process-local-snapshot-invariant-p
    (i m imp-st before-st)
  (let ((imp-proc (g i (procs imp-st)))
        (before-proc (g i (procs before-st))))
    (if (cm-cut-not-taken-p m i)
        (equal (local-state before-proc)
               (local-state imp-proc))
      (equal (local-state before-proc)
             (g :local-snap-shot
                (snapshot-entry (cm-sid m) imp-proc))))))

; Recording normal messages changes channel snapshots only.
(defthm local-snap-shot-of-record-msg-in-snapshots-for-target-sid
  (equal
   (g :local-snap-shot
      (g target-sid
         (record-msg-in-snapshots snapshots snapshot-ids j msg)))
   (g :local-snap-shot
      (g target-sid snapshots)))
  :hints
  (("Goal"
    :induct
    (record-msg-in-snapshots snapshots snapshot-ids j msg)
    :in-theory (enable record-msg-in-snapshots))))

; Load this event after the uncut-process preservation theorem and
; before-cut-state-from-meta-after-process-cut-step.
					; ACL2 admission of these new events has not been checked here.

(local
 (defthm nbrs-from-equal-when-before-imp-state-agree-and-process-uncut
   (implies
    (and (before-imp-state-agree-aux-p ids m imp-st before-st)
         (memberp i ids)
         (memberp i (cm-cut-not-taken m)))
    (equal (nbrs-from (g i (procs imp-st)))
           (nbrs-from (g i (procs before-st)))))
   :rule-classes nil
   :hints
   (("Goal"
     :do-not-induct t
     :use (before-imp-state-agree-aux-p-implies-one-uncut-process-agrees-p)
     :in-theory
     (disable before-imp-state-agree-aux-p
              before-imp-state-agree-aux-p-implies-one-uncut-process-agrees-p
              cl-checkpoint-control-view
              cm-cut-not-taken)))))

(local
 (defthm memberp-of-remove1-equal-when-unique-and-known-member
   (implies
    (and (memberp x xs)
         (uniquep xs))
    (iff (memberp x (remove1-equal y xs))
         (not (equal x y))))
   :hints
   (("Goal"
     :cases ((equal x y))
     :in-theory (disable memberp remove1-equal uniquep)))))


(defthm
  one-process-local-snapshot-invariant-p-preserved-by-one-step-history
  (let ((before-st-cur
         (before-cut-state-from-meta imp-st-start m-cur)))
    (implies
     (and
      (good-state-p imp-st-cur)
      (good-state-p before-st-cur)
      (recovery-free-state-p imp-st-cur)
      (recovery-free-state-p before-st-cur)
      (cl-checkpoint-body-input-p input)
      (legal-inputp imp-st-cur input)
      (good-cut-meta-p m-cur)
      (cut-meta-imp-consistent-p m-cur imp-st-cur)
      (memberp i (proc-ids imp-st-cur))
      (before-imp-state-agree-p
       m-cur imp-st-cur before-st-cur)
      (one-process-local-snapshot-invariant-p
       i m-cur imp-st-cur before-st-cur))
     (let* ((m-next
             (process-cut-step input imp-st-cur m-cur))
            (imp-st-next
             (system-step imp-st-cur input))
            (before-st-next
             (before-cut-state-from-meta imp-st-start m-next)))
       (one-process-local-snapshot-invariant-p
        i m-next imp-st-next before-st-next))))
  :hints
  (("Goal"
    :do-not-induct t
    :cases
    ((equal i (pid input))
     (cm-cut-not-taken-p m-cur i))
    :use
    ((:instance
      before-imp-state-agree-aux-p-implies-one-uncut-process-agrees-p
      (ids (proc-ids imp-st-cur))
      (m m-cur)
      (imp-st imp-st-cur)
      (before-st
       (before-cut-state-from-meta imp-st-start m-cur)))
     (:instance nbrs-from-equal-when-before-imp-state-agree-and-process-uncut
           (ids (proc-ids imp-st-cur))
           (m m-cur)
           (imp-st imp-st-cur)
           (before-st (before-cut-state-from-meta imp-st-start m-cur))
           (i (pid input)))
     
     (:instance
      before-imp-state-agree-aux-p-implies-one-incoming-channel
      (ids (proc-ids imp-st-cur))
      (m m-cur)
      (imp-st imp-st-cur)
      (before-st
       (before-cut-state-from-meta imp-st-start m-cur))
      (i (pid input))
      (incoming-nbr (sender input)))
     (:instance
      one-uncut-process-agrees-p-preserved-by-one-step-history)
     (:instance
      before-cut-state-from-meta-after-process-cut-step
      (st imp-st-cur)
      (m m-cur)))
    :in-theory
    (disable
     good-state-p
      good-cut-meta-p
      cut-meta-imp-consistent-p
      recovery-free-state-p
      before-imp-state-agree-aux-p
      uncut-incoming-channels-agree-p
      channel-through-target-marker
      before-cut-state-from-meta
      before-cut-state-from-meta-after-process-cut-step
      one-uncut-process-agrees-p-preserved-by-one-step-history
      run-imp
      cm-cut-not-taken
      record-msg-in-snapshots
      send-compute-message
      send-msg-all-outgoing-channels
      remove-message-from-channel))))





(defun processes-local-snapshot-invariant-p
    (ids m imp-st before-st)
  (if (endp ids)
      t
    (and
     (one-process-local-snapshot-invariant-p
      (first ids) m imp-st before-st)
     (processes-local-snapshot-invariant-p
      (rest ids) m imp-st before-st))))

(defun all-processes-local-snapshot-invariant-p
    (m imp-st before-st)
  (processes-local-snapshot-invariant-p
   (proc-ids imp-st) m imp-st before-st))


(defthm processes-local-snapshot-invariant-p-preserved-aux
  (let ((before-st-cur
         (before-cut-state-from-meta imp-st-start m-cur)))
    (implies
     (and
      (good-state-p imp-st-cur)
      (good-state-p before-st-cur)
      (recovery-free-state-p imp-st-cur)
      (recovery-free-state-p before-st-cur)
      (cl-checkpoint-body-input-p input)
      (legal-inputp imp-st-cur input)
      (good-cut-meta-p m-cur)
      (cut-meta-imp-consistent-p m-cur imp-st-cur)
      (before-imp-state-agree-p
       m-cur imp-st-cur before-st-cur)
      (subset ids (proc-ids imp-st-cur))
      (processes-local-snapshot-invariant-p
       ids m-cur imp-st-cur before-st-cur))
     (let* ((m-next
             (process-cut-step input imp-st-cur m-cur))
            (imp-st-next
             (system-step imp-st-cur input))
            (before-st-next
             (before-cut-state-from-meta imp-st-start m-next)))
       (processes-local-snapshot-invariant-p
        ids m-next imp-st-next before-st-next))))
  :hints
  (("Goal"
    :induct
    (processes-local-snapshot-invariant-p
     ids m-cur imp-st-cur
     (before-cut-state-from-meta imp-st-start m-cur))
    :in-theory
    (disable
     one-process-local-snapshot-invariant-p
      good-state-p good-cut-meta-p cut-meta-imp-consistent-p
      recovery-free-state-p
      legal-inputp cl-checkpoint-body-input-p
      before-imp-state-agree-p
      before-cut-state-from-meta
      before-cut-state-from-meta-after-process-cut-step
      system-step process-cut-step run-imp))))


(defthm
  all-processes-local-snapshot-invariant-p-preserved-by-one-step-history
  (let ((before-st-cur
         (before-cut-state-from-meta imp-st-start m-cur)))
    (implies
     (and
      (good-state-p imp-st-cur)
      (good-state-p before-st-cur)
      (recovery-free-state-p imp-st-cur)
      (recovery-free-state-p before-st-cur)
      (cl-checkpoint-body-input-p input)
      (legal-inputp imp-st-cur input)
      (good-cut-meta-p m-cur)
      (cut-meta-imp-consistent-p m-cur imp-st-cur)
      (before-imp-state-agree-p
       m-cur imp-st-cur before-st-cur)
      (all-processes-local-snapshot-invariant-p
       m-cur imp-st-cur before-st-cur))
     (let* ((m-next
             (process-cut-step input imp-st-cur m-cur))
            (imp-st-next
             (system-step imp-st-cur input))
            (before-st-next
             (before-cut-state-from-meta imp-st-start m-next)))
       (all-processes-local-snapshot-invariant-p
        m-next imp-st-next before-st-next))))
  :hints
  (("Goal"
    :use
    ((:instance
      processes-local-snapshot-invariant-p-preserved-aux
      (ids (proc-ids imp-st-cur))))
    :in-theory
    (disable
     processes-local-snapshot-invariant-p-preserved-aux
      processes-local-snapshot-invariant-p
      one-process-local-snapshot-invariant-p
      good-state-p good-cut-meta-p cut-meta-imp-consistent-p
      recovery-free-state-p
      legal-inputp cl-checkpoint-body-input-p
      before-imp-state-agree-p
      before-cut-state-from-meta
      before-cut-state-from-meta-after-process-cut-step
      system-step process-cut-step run-imp))))




(defthm
  all-processes-local-snapshot-invariant-p-preserved-by-inputs-history
  (let ((before-st-cur
         (before-cut-state-from-meta imp-st-start m-cur)))
    (implies
     (and
      (good-state-p imp-st-cur)
      (good-state-p before-st-cur)
      (recovery-free-state-p imp-st-cur)
      (recovery-free-state-p before-st-cur)
      (good-cut-meta-p m-cur)
      (cut-meta-imp-consistent-p m-cur imp-st-cur)
      (cl-checkpoint-body-inputs-p inputs)
      (legal-input-sequencep imp-st-cur inputs)
      (before-imp-state-agree-p
       m-cur imp-st-cur before-st-cur)
      (all-processes-channel-cut-phase-consistent-p
       m-cur imp-st-cur)
      (all-processes-local-snapshot-invariant-p
       m-cur imp-st-cur before-st-cur))

     (let* ((m-final
             (process-cut-segment inputs imp-st-cur m-cur))
            (imp-st-final
             (run-imp imp-st-cur inputs))
            (before-st-final
             (before-cut-state-from-meta imp-st-start m-final)))
       (all-processes-local-snapshot-invariant-p
        m-final imp-st-final before-st-final))))
  :hints
  (("Goal"
    :induct (process-cut-segment inputs imp-st-cur m-cur)
    :in-theory
    (disable
     all-processes-local-snapshot-invariant-p
      processes-local-snapshot-invariant-p
      one-process-local-snapshot-invariant-p
      before-imp-state-agree-p
      all-processes-channel-cut-phase-consistent-p
      before-cut-state-from-meta
      before-cut-state-from-meta-after-process-cut-step
      good-state-p
      recovery-free-state-p
      good-cut-meta-p
      cut-meta-imp-consistent-p
      legal-inputp
      cl-checkpoint-body-input-p
      process-cut-step
      system-step))))
