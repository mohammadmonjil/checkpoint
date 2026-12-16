(in-package "ACL2")

(include-book "recovery_inv")

;; LEGAL-INPUTP checks the entire channel table at recovery entry.
;; A checkpoint marker for any SID could start a snapshot at its receiver.
(defthm legal-recover-input-has-no-queued-checkpoint-markers
  (implies (and (equal (ttype input) :recover)
                (legal-inputp st input))
           (no-queued-checkpoint-markers-p st))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable no-queued-checkpoint-markers-p
                                      any-process-recovering-p
                                      any-snapshot-checkpointing-p
                                      no-recovery-msgs-in-channels-p
                                      all-procs-have-snapshot-id-p))))

;; Extract the FIFO for one pair of processes from the two nested scans.
(local-defthm checkpoint-marker-free-source
  (implies (and (no-checkpoint-markers-in-channels-p srcs dsts channels)
                (memberp src srcs))
           (no-checkpoint-markers-for-dsts-p src dsts channels))
  :rule-classes ((:rewrite :match-free :all))
  :hints (("Goal" :induct (memberp src srcs)
                  :in-theory (disable no-checkpoint-markers-for-dsts-p))))

(local-defthm checkpoint-marker-free-destination
  (implies (and (no-checkpoint-markers-for-dsts-p src dsts channels)
                (memberp dst dsts))
           (no-checkpoint-markers-in-channel-p
            (channel-state src dst channels)))
  :rule-classes ((:rewrite :match-free :all))
  :hints (("Goal" :induct (memberp dst dsts)
                  :in-theory (disable no-checkpoint-markers-in-channel-p))))

;; The head rule matches the CAR term exposed by STEP-RCV.
(defthm no-queued-checkpoint-markers-p-implies-head-not-marker
  (implies (and (no-queued-checkpoint-markers-p st)
                (memberp i (proc-ids st))
                (memberp j (proc-ids st))
                (consp (channel-state j i (channels st))))
           (not (equal (msg-type (car (channel-state j i (channels st))))
                       :marker)))
  :hints (("Goal"
           :use ((:instance checkpoint-marker-free-source
                            (src j) (srcs (proc-ids st))
                            (dsts (proc-ids st)) (channels (channels st)))
                 (:instance checkpoint-marker-free-destination
                            (src j) (dst i)
                            (dsts (proc-ids st)) (channels (channels st))))
           :expand ((no-checkpoint-markers-in-channel-p
                     (channel-state j i (channels st))))
           :in-theory (disable checkpoint-marker-free-source
                               checkpoint-marker-free-destination
                               no-checkpoint-markers-in-channels-p
                               no-checkpoint-markers-for-dsts-p))))

;; In the channel invariant the sender may occur only as an incoming
;; neighbor. GOOD-STATE-P supplies its process membership.
(defthm incoming-channel-head-not-marker-when-no-queued-checkpoint-markers
  (implies (and (no-queued-checkpoint-markers-p st)
                (good-state-p st)
                (memberp i (proc-ids st))
                (memberp j (nbrs-from (g i (procs st))))
                (consp (channel-state j i (channels st))))
           (not (equal (msg-type (car (channel-state j i (channels st))))
                       :marker)))
  :hints (("Goal" :in-theory (disable good-state-p
                                      no-queued-checkpoint-markers-p))))

;; A proof that keeps the receive accessor closed can use this form.
(defthm no-queued-checkpoint-markers-p-implies-receive-not-marker
  (implies (and (no-queued-checkpoint-markers-p st)
                (legal-inputp st input)
                (equal (ttype input) :receive))
           (not (equal (msg-type (get-msg-from-channel
                                  (sender input) (pid input) (channels st)))
                       :marker)))
  :hints (("Goal" :in-theory (disable no-queued-checkpoint-markers-p))))

;; Channel updates either drop the head or append one non-marker.
;; The induction over destinations handles updates to other rows too.
(encapsulate ()
  (local-defthm checkpoint-marker-free-lookup-after-set
    (equal (g k (s key val record))
           (if (equal k key) val (g k record)))
    :hints (("Goal" :cases ((equal k key)))))

  (local-defthm checkpoint-marker-free-of-snoc
    (implies (not (equal (msg-type msg) :marker))
             (equal (no-checkpoint-markers-in-channel-p (snoc msgs msg))
                    (no-checkpoint-markers-in-channel-p msgs)))
    :hints (("Goal" :induct (snoc msgs msg))))

  (local-defthm checkpoint-marker-free-of-cdr
    (implies (no-checkpoint-markers-in-channel-p msgs)
             (no-checkpoint-markers-in-channel-p (cdr msgs)))
    :hints (("Goal" :expand ((no-checkpoint-markers-in-channel-p msgs)))))

  (local-defthm checkpoint-marker-free-row-of-append
    (implies
     (not (equal (msg-type msg) :marker))
     (equal (no-checkpoint-markers-for-dsts-p
             k dsts (>channel src dst
                              (snoc (channel-state src dst channels) msg)
                              channels))
            (no-checkpoint-markers-for-dsts-p k dsts channels)))
    :hints (("Goal" :induct (len dsts)
                    :in-theory (disable snoc no-checkpoint-markers-in-channel-p))))

  (local-defthm checkpoint-marker-free-row-of-remove
    (implies (no-checkpoint-markers-for-dsts-p k dsts channels)
             (no-checkpoint-markers-for-dsts-p
              k dsts (remove-message-from-channel src dst channels)))
    :hints (("Goal" :induct (len dsts)
                    :in-theory (disable no-checkpoint-markers-in-channel-p))))

  (local-defthm checkpoint-marker-free-table-of-append
    (implies
     (not (equal (msg-type msg) :marker))
     (equal (no-checkpoint-markers-in-channels-p
             srcs dsts (>channel src dst
                                 (snoc (channel-state src dst channels) msg)
                                 channels))
            (no-checkpoint-markers-in-channels-p srcs dsts channels)))
    :hints (("Goal" :induct (len srcs)
                    :in-theory (disable snoc no-checkpoint-markers-for-dsts-p))))

  (local-defthm checkpoint-marker-free-table-of-remove
    (implies (no-checkpoint-markers-in-channels-p srcs dsts channels)
             (no-checkpoint-markers-in-channels-p
              srcs dsts (remove-message-from-channel src dst channels)))
    :hints (("Goal" :induct (len srcs)
                    :in-theory (disable remove-message-from-channel
                                        no-checkpoint-markers-for-dsts-p))))

  ;; A normal computation can send only :normal messages.
  (local-defthm checkpoint-marker-free-table-of-compute
    (equal (no-checkpoint-markers-in-channels-p
            srcs dsts (send-compute-message local-state src nbrs channels))
           (no-checkpoint-markers-in-channels-p srcs dsts channels))
    :hints (("Goal" :induct (send-compute-message local-state src nbrs channels)
                    :in-theory (disable no-checkpoint-markers-in-channels-p
                                        snoc))))

  ;; Both a recovery initiator and a first recovery receiver broadcast
  ;; :recovery messages. Neither broadcast introduces a :marker.
  (local-defthm checkpoint-marker-free-table-of-broadcast
    (implies (not (equal (msg-type msg) :marker))
             (equal (no-checkpoint-markers-in-channels-p
                     srcs dsts (send-msg-all-outgoing-channels msg src nbrs channels))
                    (no-checkpoint-markers-in-channels-p srcs dsts channels)))
    :hints (("Goal" :induct (send-msg-all-outgoing-channels msg src nbrs channels)
                    :in-theory (disable no-checkpoint-markers-in-channels-p
                                        snoc))))

  ;; We need only legality of the receive and absence of checkpoint markers
  ;; in the pre-state. No assumptions about the recovery metadata are needed.
  (local-defthm checkpoint-marker-free-step-rcv
    (implies (and (no-queued-checkpoint-markers-p st)
                  (memberp i (proc-ids st))
                  (memberp j (proc-ids st))
                  (consp (channel-state j i (channels st))))
             (no-queued-checkpoint-markers-p (step-rcv st i j)))
    :hints (("Goal"
             :use no-queued-checkpoint-markers-p-implies-head-not-marker
             :in-theory (disable no-checkpoint-markers-in-channels-p
                                 no-queued-checkpoint-markers-p-implies-head-not-marker
                                 send-msg-all-outgoing-channels
                                 remove-message-from-channel
                                 update-proc-for-normal-msg-core
                                 update-proc-for-first-recovery-msg
                                 update-proc-for-non-first-recovery-msg
                                 handle-marker-msg))))

  ;; This covers every legal step except a new checkpoint initiation.
  ;; In particular it includes the :recover step itself.
  (defthm no-queued-checkpoint-markers-p-preserved-by-one-step
    (implies (and (no-queued-checkpoint-markers-p st)
                  (legal-inputp st input)
                  (not (equal (ttype input) :start-checkpoint)))
             (no-queued-checkpoint-markers-p (system-step st input)))
    :hints (("Goal"
             :use ((:instance checkpoint-marker-free-step-rcv
                              (i (pid input)) (j (sender input))))
             :in-theory (disable checkpoint-marker-free-step-rcv
                                 no-checkpoint-markers-in-channels-p
                                 any-process-recovering-p any-snapshot-checkpointing-p
                                 all-procs-have-snapshot-id-p no-recovery-msgs-in-channels-p
                                 step-rcv send-msg-all-outgoing-channels
                                 send-compute-message create-recovery-message
                                 start-recovery-helper recovery-local-state-after-replay)))))

;; Initialize the invariant in the state immediately after the legal :recover.
(defthm no-queued-checkpoint-markers-p-after-legal-recover
  (implies (and (equal (ttype input) :recover)
                (legal-inputp st input))
           (no-queued-checkpoint-markers-p (system-step st input)))
  :hints (("Goal"
           :use legal-recover-input-has-no-queued-checkpoint-markers
           :in-theory (disable legal-inputp system-step no-queued-checkpoint-markers-p))))

;; The legality test for :start-checkpoint excludes both a recovering
;; process and a recovery message still in transit.
(defthm legal-input-during-active-recovery-is-not-start-checkpoint
  (implies (and (not (recovery-free-state-p st))
                (legal-inputp st input))
           (not (equal (ttype input) :start-checkpoint)))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable any-proc-recovering-p
                                      no-recovery-msgs-in-channels-p
                                      any-snapshot-checkpointing-p
                                      all-procs-have-snapshot-id-p
                                      no-queued-checkpoint-markers-p))))

(defthm no-queued-checkpoint-markers-p-preserved-during-active-recovery
  (implies (and (no-queued-checkpoint-markers-p st)
                (not (recovery-free-state-p st))
                (legal-inputp st input))
           (no-queued-checkpoint-markers-p (system-step st input)))
  :hints (("Goal"
           :use legal-input-during-active-recovery-is-not-start-checkpoint
           :in-theory (disable no-queued-checkpoint-markers-p recovery-free-state-p
                               legal-inputp system-step))))
