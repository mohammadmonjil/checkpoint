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

(include-book "spec_equivalence")
(include-book "checkpoint_marker_inv")

;; We have proved necessary mechanism to prove equivalence with spec before
;; and until a process receives a recovery input or a first recovery message
;; for the target snapshot ID and rolls back to checkpoint local-state.
;; Now we will work on the part after the process is going through recovery
;; phase and waiting for recovery marker from all its incoming channels.

;; The target is define two invariants, prove that they are preserved
;; through recovery segmen




;; Local-state invariant during recovery for process I.
;;
;; If I has started recovery, its current implementation local
;; state agrees with its current specification local state.
;;
;; Otherwise, its specification local state remains equal to
;; the local state obtained immediately after replay.
;;
;; SPEC-AFTER-REPLAY remains fixed throughout the recovery segment.

(defun spec-imp-recovery-local-state-inv
    (imp-cur spec-cur spec-after-replay i rm-meta)
  (if (rm-recovery-started-p rm-meta i)
      (equal (local-state (g i (procs spec-cur)))
             (local-state (g i (procs imp-cur))))
    (equal (local-state (g i (procs spec-cur)))
           (local-state (g i (procs spec-after-replay))))))



;; ------------------------------------------------------------
;; Replay invariant for a single process during recovery.
;;
;; Until process I starts recovery, its completed snapshot
;; for the target SID remains available.
;;
;; Replaying the recorded channel messages on top of the
;; saved local state produces the local state of process I
;; in SPEC-AFTER-REPLAY.
;;
;; Once I starts recovery, this obligation becomes vacuous.
;; The local-state invariant then establishes correspondence
;; between the current implementation and specification.
;; ------------------------------------------------------------

(defun spec-imp-recovery-replay-inv
    (imp-cur spec-after-replay i rm-meta)
  (let* ((sid   (rm-sid rm-meta))
         (p     (g i (procs imp-cur)))
         (entry (snapshot-entry sid p)))

    (implies
     (not (rm-recovery-started-p rm-meta i))

     (and
      (completed-snapshot-p sid p)

      (equal
       (replay-channel-snapshots
        (snapshot-local-snap-shot entry)
        (snapshot-channel-snapshots entry)
        (nbrs-from p))

       (local-state
        (g i (procs spec-after-replay))))))))




;; Return the suffix of the implementation channel following
;; the recovery marker for TARGET-SID.
;;
;; Messages preceding the target recovery marker belong to
;; the computation that is discarded during recovery.
;;
;; The recovery marker itself is also excluded.

(defun msgs-after-target-recovery-marker
    (target-sid msgs)
  (if (endp msgs)
      nil
    (let ((msg (first msgs)))
      (if (and (equal (msg-type msg) :recovery)
               (equal (sid msg) target-sid))
          (rest msgs)
        (msgs-after-target-recovery-marker
         target-sid (rest msgs))))))



;; ------------------------------------------------------------
;; Channel correspondence during recovery for channel J -> I.
;;
;; Case 1.
;; J has not started recovery.
;; No surviving computation of J has been executed in the
;; specification. Hence the specification channel is empty.
;;
;; Case 2.
;; J has started recovery, but I has not yet received its
;; recovery marker.
;; The specification channel contains exactly the normal
;; messages following the target recovery marker.
;;
;; Case 3.
;; J has started recovery and I has already received its
;; recovery marker.
;; The specification channel agrees with the normal-message
;; projection of the entire implementation channel.
;; ------------------------------------------------------------

(defun spec-imp-recovery-one-channel-inv
    (spec-cur imp-cur rm-meta i j)
  (let* ((sid       (rm-sid rm-meta))
         (imp-msgs
          (channel-state j i (channels imp-cur)))
         (spec-msgs
          (channel-state j i (channels spec-cur))))

    (cond

     ;; Sender has not started recovery.
     ((not (rm-recovery-started-p rm-meta j))
      (equal spec-msgs nil))

     ;; Sender has started recovery, but its recovery
     ;; marker has yet to be consumed by the receiver.
     ((recovery-marker-expected-p j i rm-meta)
      (equal
       spec-msgs
       (project-channel-msgs-to-spec
        (msgs-after-target-recovery-marker
         sid imp-msgs))))

     ;; The channel is closed.
     (t
      (equal
       spec-msgs
       (project-channel-msgs-to-spec imp-msgs))))))



;; ------------------------------------------------------------
;; Recovery channel correspondence for all incoming channels
;; of process I.
;;
;; For every incoming neighbor J of I, the specification
;; channel J -> I agrees with the surviving portion of the
;; corresponding implementation channel.
;;
;; The surviving portion depends on the recovery status of
;; the sender and whether its recovery marker has already
;; been received by I.
;; ------------------------------------------------------------

(defun spec-imp-recovery-incoming-channels-inv
    (spec-cur imp-cur rm-meta i nbrs-from)
  (if (endp nbrs-from)
      t
    (and
     (spec-imp-recovery-one-channel-inv
      spec-cur imp-cur rm-meta i (first nbrs-from))

     (spec-imp-recovery-incoming-channels-inv
      spec-cur imp-cur rm-meta i (rest nbrs-from)))))


;; If the recovery channel invariant holds for all incoming
;; channels of process I, then it holds for any particular
;; incoming neighbor J.

(defthm spec-imp-recovery-one-channel-inv-for-member
  (implies
   (and
    (memberp j nbrs-from)
    (spec-imp-recovery-incoming-channels-inv
     spec-cur imp-cur rm-meta i nbrs-from))

   (spec-imp-recovery-one-channel-inv
    spec-cur imp-cur rm-meta i j))

  :hints
  (("Goal"
    :induct
    (spec-imp-recovery-incoming-channels-inv
     spec-cur imp-cur rm-meta i nbrs-from)

    :in-theory
    (disable spec-imp-recovery-one-channel-inv))))



;; Executing an input sequence extended by one input is
;; equivalent to executing that input on the final state
;; obtained from the original sequence.

(defthm run-spec-of-snoc
  (equal (run-spec st (snoc inputs input))
         (spec-step (run-spec st inputs) input))
  :hints
  (("Goal"
    :induct (run-spec st inputs)
    :in-theory (disable spec-step))))



;; Updating a process record without changing its local
;; state preserves the local state of every process.

(defthm local-state-of-g-of-s-when-local-state-unchanged
  (implies
   (equal (local-state new-p)
          (local-state (g k ps)))
   (equal
    (local-state (g i (s k new-p ps)))
    (local-state (g i ps))))
  :hints
  (("Goal"
    :cases ((equal i k)))))



;; If process I has started recovery and is no longer
;; waiting for a recovery marker from J, then channel
;; J -> I is closed.
;;
;; The specification channel therefore agrees with the
;; normal-message projection of the implementation channel.
;;
;; Consequently, if the implementation channel has a
;; normal message at its head, the specification channel
;; is nonempty and has the same message at its head.

(defthm spec-channel-head-agrees-when-recovery-channel-closed
  (let* ((imp-msgs
          (channel-state j i (channels imp-cur)))
         (spec-msgs
          (channel-state j i (channels spec-cur))))

    (implies
     (and
      (spec-imp-recovery-incoming-channels-inv
       spec-cur imp-cur rm-meta i
       (nbrs-from (g i (procs imp-cur))))

      (recovery-channel-consistent-p rm-meta imp-cur)

      (memberp i (proc-ids imp-cur))
      (memberp j (nbrs-from (g i (procs imp-cur))))

      (rm-recovery-started-p rm-meta i)
      (not (memberp j (rm-waiting-recovery-for rm-meta i)))

      (consp imp-msgs)
      (equal (msg-type (first imp-msgs)) :normal))

     (and
      (consp spec-msgs)
      (equal (first spec-msgs)
             (first imp-msgs)))))

  :hints
  (("Goal"
    :do-not-induct t

    :use
    ((:instance spec-imp-recovery-one-channel-inv-for-member
                (nbrs-from (nbrs-from (g i (procs imp-cur)))))

     (:instance recovery-channel-consistent-p-necc
                (m rm-meta)
                (st imp-cur)
                (src j)
                (dst i)))

    :expand
    ((project-channel-msgs-to-spec
      (channel-state j i (channels imp-cur))))

    :in-theory
    (disable
     recovery-channel-consistent-p
     recovery-channel-consistent-p-necc
     recovery-channel-sids
     spec-imp-recovery-incoming-channels-inv
     msgs-after-target-recovery-marker
     project-channel-msgs-to-spec)))

  :rule-classes ((:rewrite :match-free :all)))


;; A nonempty recovery waiting row implies that the
;; corresponding implementation process is recovering.

(local-defthm waiting-for-recovery-implies-recovering-aux
  (implies
   (and
    (recovery-meta-imp-procs-consistent-p ids m ps)
    (memberp i ids)
    (memberp j (g i (rm-waiting-recovery-from m))))
   (equal (proc-status (g i ps))
          :recovering))

  :hints
  (("Goal"
    :induct
    (recovery-meta-imp-procs-consistent-p ids m ps)))

  :rule-classes ((:rewrite :match-free :all)))

;; Lift the process-level recovery status property
;; to the complete implementation state.

(defthm waiting-for-recovery-implies-recovering
  (implies
   (and
    (recovery-meta-imp-consistent-p m st)
    (memberp i (proc-ids st))
    (memberp j (g i (rm-waiting-recovery-from m))))
   (equal (proc-status (g i (procs st)))
          :recovering))

  :hints
  (("Goal"
    :in-theory
    (disable recovery-meta-imp-procs-consistent-p)))

  :rule-classes ((:rewrite :match-free :all)))


;; The recovery waiting list of each implementation process
;; agrees with its corresponding recovery metadata row.

(local-defthm waiting-recovery-from-agrees-with-meta-aux
  (implies
   (and
    (recovery-meta-imp-procs-consistent-p ids m ps)
    (memberp i ids))
   (equal
    (waiting-recovery-from (g i ps))
    (g i (rm-waiting-recovery-from m))))

  :hints
  (("Goal"
    :induct
    (recovery-meta-imp-procs-consistent-p ids m ps)))

  :rule-classes ((:rewrite :match-free :all)))


;; Lift waiting-list correspondence to the complete
;; implementation state.

(defthm waiting-recovery-from-agrees-with-meta
  (implies
   (and
    (recovery-meta-imp-consistent-p m st)
    (memberp i (proc-ids st)))
   (equal
    (waiting-recovery-from (g i (procs st)))
    (g i (rm-waiting-recovery-from m))))

  :hints
  (("Goal"
    :in-theory
    (disable recovery-meta-imp-procs-consistent-p)))

  :rule-classes ((:rewrite :match-free :all)))


;; A process that has not started recovery must have
;; an empty recovery waiting list in the metadata.

(local-defthm unstarted-process-has-empty-waiting-row-aux
  (implies
   (and
    (good-recovery-meta-rows-p ids m)
    (memberp i ids)
    (not (memberp i (rm-recovery-started-procs m))))
   (equal
    (g i (rm-waiting-recovery-from m))
    nil))

  :hints
  (("Goal"
    :induct (good-recovery-meta-rows-p ids m)))

  :rule-classes ((:rewrite :match-free :all)))


;; Lift the empty waiting-list property to the complete
;; recovery metadata using implementation process membership.

(defthm unstarted-process-has-empty-waiting-row
  (implies
   (and
    (recovery-meta-imp-consistent-p m st)
    (good-recovery-meta m)
    (memberp i (proc-ids st))
    (not (memberp i (rm-recovery-started-procs m))))
   (equal
    (g i (rm-waiting-recovery-from m))
    nil))

  :hints
  (("Goal"
    :in-theory
    (disable good-recovery-meta-rows-p
             recovery-meta-imp-procs-consistent-p)))

  :rule-classes ((:rewrite :match-free :all)))



;; An unstarted process cannot be recovering.
;; Therefore, its status is either :normal or :crashed.

(local-defthm unstarted-process-status-aux
  (implies
   (and
    (recovery-meta-imp-procs-consistent-p ids m ps)
    (good-recovery-meta-rows-p ids m)
    (good-procs-p ids ps all-ids)
    (memberp i ids)
    (not (memberp i (rm-recovery-started-procs m))))

   (equal
    (equal (proc-status (g i ps)) :crashed)
    (not (equal (proc-status (g i ps)) :normal))))

  :hints
  (("Goal"
    :induct
    (recovery-meta-imp-procs-consistent-p ids m ps)

    :in-theory
    (disable good-recovery-meta-row-p
             good-snapshots-p
             good-snapshot-ids-list-p
             subset)))

  :rule-classes ((:rewrite :match-free :all)))

;; Lift the status characterization of an unstarted
;; process to the complete implementation state.

(defthm unstarted-process-status
  (implies
   (and
    (recovery-meta-imp-consistent-p m st)
    (good-recovery-meta m)
    (good-state-p st)
    (memberp i (proc-ids st))
    (not (memberp i (rm-recovery-started-procs m))))

   (equal
    (equal (proc-status (g i (procs st))) :crashed)
    (not (equal (proc-status (g i (procs st))) :normal))))

  :hints
  (("Goal"
    :do-not-induct t
    :in-theory
    (disable
     recovery-meta-imp-procs-consistent-p
     good-recovery-meta-rows-p
     good-recovery-meta-row-p
     good-procs-p
     good-channels-p
     good-snapshot-id-p
     nbrs-from-to-consistent-p
     nbrs-to-from-consistent-p
     all-initiators-stored-sids-have-smaller-counters-p)))

  :rule-classes ((:rewrite :match-free :all)))

;; ------------------------------------------------------------
;; One-step preservation of the recovery local-state invariant.
;;
;; SPEC-AFTER-REPLAY remains fixed throughout the recovery
;; segment.
;;
;; SPEC-CUR is obtained by executing the inputs collected
;; in the current recovery metadata.
;;
;; Assuming the replay invariant, local-state invariant,
;; and incoming channel invariant hold for process I, we
;; show that the local-state invariant continues to hold
;; after executing one legal implementation input and
;; updating the recovery metadata.
;; ------------------------------------------------------------

(defthm spec-imp-recovery-local-state-inv-preserved-by-one-step
  (let* ((p     (g i (procs imp-cur)))
         (nbrs  (nbrs-from p))

         (spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))

    (implies
     (and
      ;; State and recovery metadata invariants.
      (good-spec-state-p spec-after-replay)
      (good-state-p imp-cur)
      (good-recovery-meta rm-meta)
      (recovery-meta-imp-consistent-p rm-meta imp-cur)
      (recovery-channel-consistent-p rm-meta imp-cur)

      ;; Process membership and input legality.
      (memberp i (proc-ids imp-cur))
      (legal-inputp imp-cur input)
      (not (recover-input-p input))
      (not (recovery-done-p rm-meta))

      ;; Replay correspondence.
      (spec-imp-recovery-replay-inv
       imp-cur spec-after-replay i rm-meta)

      ;; Local-state correspondence.
      (spec-imp-recovery-local-state-inv
       imp-cur spec-cur spec-after-replay i rm-meta)

      ;; Incoming channel correspondence.
      (spec-imp-recovery-incoming-channels-inv
       spec-cur imp-cur rm-meta i nbrs))

     (let* ((imp-next
             (system-step imp-cur input))

            (rm-next
             (process-recovery-step input imp-cur rm-meta))

            (spec-next
             (run-spec spec-after-replay
                       (rm-inputs-during-recovery rm-next))))

       (spec-imp-recovery-local-state-inv
        imp-next spec-next spec-after-replay i rm-next))))

  :hints
  (("Goal"
    :do-not-induct t
    :cases ((equal i (pid input)))
    :use
    ((:instance recovery-receive-aligned-when-channel-consistent
		(m rm-meta)
		(st imp-cur)))
    :in-theory
    (disable
     ;; State invariants.
     good-state-p
     good-spec-state-p
     good-proc-p
     good-procs-p
     good-channels-p

     ;; Recovery metadata invariants.
     good-recovery-meta
     recovery-meta-imp-consistent-p
     recovery-channel-consistent-p
     recovery-done-p

     ;; Incoming channel invariants.
     spec-imp-recovery-incoming-channels-inv
     spec-imp-recovery-one-channel-inv
     msgs-after-target-recovery-marker
     project-channel-msgs-to-spec

     ;; Snapshot operations.
     completed-snapshot-p
     replay-channel-snapshots
     record-msg-in-snapshots
     make-snapshot-entry

     ;; Channel operations.
     send-compute-message
     send-msg-all-outgoing-channels
     remove-message-from-channel

     ;; Global recovery and checkpoint checks.
     any-process-recovering-p
     any-snapshot-checkpointing-p
     no-recovery-msgs-in-channels-p

     recovery-receive-aligned-when-channel-consistent))))




(local-defthm recovery-channel-sids-of-snoc-normal
  (implies
   (equal (msg-type msg) :normal)
   (equal
    (recovery-channel-sids (snoc msgs msg))
    (recovery-channel-sids msgs)))

  :hints
  (("Goal"
    :induct (snoc msgs msg))))

;; If the target recovery marker is already present,
;; any newly appended message belongs to the suffix
;; following that marker.

(local-defthm msgs-after-target-recovery-marker-of-snoc
  (implies
   (memberp target-sid (recovery-channel-sids msgs))

   (equal
    (msgs-after-target-recovery-marker
     target-sid (snoc msgs msg))

    (snoc
     (msgs-after-target-recovery-marker target-sid msgs)
     msg)))

  :hints
  (("Goal"
    :induct (snoc msgs msg))))

(local-defthm recovery-project-channel-msgs-to-spec-of-snoc-normal
  (implies
   (equal (msg-type msg) :normal)

   (equal
    (project-channel-msgs-to-spec (snoc msgs msg))
    (snoc (project-channel-msgs-to-spec msgs) msg)))

  :hints
  (("Goal"
    :induct (snoc msgs msg))))


;; An expected recovery marker must be present in
;; the corresponding implementation channel.

(defthm recovery-marker-present-when-expected
  (implies
   (and
    (recovery-channel-consistent-p m st)
    (memberp dst (proc-ids st))
    (memberp src (nbrs-from (g dst (procs st))))
    (recovery-marker-expected-p src dst m))

   (memberp
    (rm-sid m)
    (recovery-channel-sids
     (channel-state src dst (channels st)))))

  :hints
  (("Goal"
    :use recovery-channel-consistent-p-necc
    :in-theory
    (disable recovery-channel-consistent-p
             recovery-channel-consistent-p-necc
             recovery-channel-sids
             recovery-marker-expected-p))))


;; If the specification channel agrees with the normal
;; message projection of the suffix following the recovery
;; marker, matching normal sends preserve this agreement.

(defthm open-recovery-channel-agrees-after-matching-send
  (implies
   (and
    (memberp
     target-sid
     (recovery-channel-sids
      (channel-state j i imp-channels)))

    (equal
     (channel-state j i spec-channels)
     (project-channel-msgs-to-spec
      (msgs-after-target-recovery-marker
       target-sid
       (channel-state j i imp-channels)))))

   (iff
    (equal
     (channel-state
      j i
      (send-compute-message
       local j nbrs spec-channels))

     (project-channel-msgs-to-spec
      (msgs-after-target-recovery-marker
       target-sid
       (channel-state
        j i
        (send-compute-message
         local j nbrs imp-channels)))))
    t))

  :hints
  (("Goal"
    :induct
    (send-compute-message-pair-induct
     local j nbrs imp-channels spec-channels)

    :in-theory
    (disable
     recovery-channel-sids
     msgs-after-target-recovery-marker
     project-channel-msgs-to-spec))))


;; Removing the head of a channel preserves the suffix
;; following the target recovery marker, provided that
;; the head itself is not the target recovery marker.

(defthm msgs-after-target-recovery-marker-of-cdr-when-not-target
  (implies
   (and
    (consp msgs)
    (not (and
          (equal (msg-type (first msgs)) :recovery)
          (equal (sid (first msgs)) target-sid))))

   (equal
    (msgs-after-target-recovery-marker
     target-sid (cdr msgs))
    (msgs-after-target-recovery-marker
     target-sid msgs)))

  :hints
  (("Goal"
    :do-not-induct t
    :expand
    ((msgs-after-target-recovery-marker target-sid msgs)))))

;; When the target recovery marker is at the head of
;; the channel, the surviving suffix is exactly the
;; remaining channel after consuming that marker.

(defthm msgs-after-target-recovery-marker-when-head-is-target
  (implies
   (and
    (consp msgs)
    (equal (msg-type (first msgs)) :recovery)
    (equal (sid (first msgs)) target-sid))

   (equal
    (msgs-after-target-recovery-marker
     target-sid msgs)
    (cdr msgs)))

  :hints
  (("Goal"
    :do-not-induct t
    :expand
    ((msgs-after-target-recovery-marker target-sid msgs)))))


;; If the head of the implementation channel is a normal
;; message, removing that message commutes with projection
;; onto the specification channel.

(defthm cdr-of-project-channel-msgs-to-spec-when-head-normal
  (implies
   (and
    (consp msgs)
    (equal (msg-type (first msgs)) :normal))

   (equal
    (cdr (project-channel-msgs-to-spec msgs))
    (project-channel-msgs-to-spec (cdr msgs))))

  :hints
  (("Goal"
    :do-not-induct t
    :expand ((project-channel-msgs-to-spec msgs)))))

;; Removing a protocol message from the head of an
;; implementation channel leaves its specification
;; projection unchanged.

(defthm project-channel-msgs-to-spec-of-cdr-when-head-non-normal
  (implies
   (and
    (consp msgs)
    (not (equal (msg-type (first msgs)) :normal)))

   (equal
    (project-channel-msgs-to-spec (cdr msgs))
    (project-channel-msgs-to-spec msgs)))

  :hints
  (("Goal"
    :do-not-induct t
    :expand ((project-channel-msgs-to-spec msgs)))))


;; If the implementation channel has a normal message
;; at its head, its specification projection is nonempty.

(defthm consp-of-project-channel-msgs-to-spec-when-head-normal
  (implies
   (and
    (consp msgs)
    (equal (msg-type (first msgs)) :normal))

   (consp (project-channel-msgs-to-spec msgs)))

  :hints
  (("Goal"
    :do-not-induct t
    :expand ((project-channel-msgs-to-spec msgs)))))


;; Projection preserves the head of an implementation
;; channel whenever that head is a normal message.

(defthm car-of-project-channel-msgs-to-spec-when-head-normal
  (implies
   (and
    (consp msgs)
    (equal (msg-type (first msgs)) :normal))

   (equal
    (car (project-channel-msgs-to-spec msgs))
    (car msgs)))

  :hints
  (("Goal"
    :do-not-induct t
    :expand ((project-channel-msgs-to-spec msgs)))))


;; Removing a sender from any waiting row cannot
;; introduce a previously absent member into any row.

(defthm nonmemberp-preserved-by-waiting-row-removal
  (implies
   (not (memberp j (g i rows)))

   (not
    (memberp
     j
     (g i
        (s k
           (remove1-equal sender (g k rows))
           rows)))))

  :hints
  (("Goal"
    :cases ((equal i k))
    :in-theory
    (disable memberp
             remove1-equal))))

;; Removing an element from a list preserves membership
;; of every other element.

(local-defthm recovery-memberp-of-remove1-equal-when-different
  (implies
   (not (equal j sender))
   (equal
    (memberp j (remove1-equal sender xs))
    (memberp j xs)))

  :hints
  (("Goal"
    :induct (remove1-equal sender xs))))

;; Removing a sender from any waiting row preserves
;; the membership of every other sender in every row.

(defthm memberp-preserved-by-different-waiting-row-removal
  (implies
   (not (equal j sender))

   (equal
    (memberp
     j
     (g i
        (s k
           (remove1-equal sender (g k rows))
           rows)))

    (memberp j (g i rows))))

  :hints
  (("Goal"
    :cases ((equal i k))
    :in-theory
    (disable memberp
             remove1-equal))))


;; Every waiting row in a well-formed recovery metadata
;; record contains distinct process identifiers.

(local-defthm uniquep-of-recovery-waiting-row-aux
  (implies
   (and
    (good-recovery-meta-rows-p ids m)
    (memberp i ids))
   (uniquep (g i (rm-waiting-recovery-from m))))

  :hints
  (("Goal"
    :induct (good-recovery-meta-rows-p ids m)))

  :rule-classes ((:rewrite :match-free :all)))

;; For every implementation process, its corresponding
;; recovery metadata waiting row is duplicate-free.

(defthm uniquep-of-recovery-waiting-row
  (implies
   (and
    (recovery-meta-imp-consistent-p m st)
    (good-recovery-meta m)
    (memberp i (proc-ids st)))

   (uniquep (g i (rm-waiting-recovery-from m))))

  :hints
  (("Goal"
    :in-theory
    (disable good-recovery-meta-rows-p
             recovery-meta-imp-procs-consistent-p)))

  :rule-classes ((:rewrite :match-free :all)))


;; If the specification channel agrees with the normal
;; message projection of the implementation channel,
;; matching normal computations preserve this agreement.
;;
;; Both executions use the same sender local state and
;; outgoing neighbor list. Consequently, they append
;; identical normal messages to the observed channel.

(defthm closed-recovery-channel-agrees-after-matching-send
  (implies
   (equal
    (channel-state j i spec-channels)
    (project-channel-msgs-to-spec
     (channel-state j i imp-channels)))

   (iff
    (equal
     (channel-state
      j i
      (send-compute-message
       local j nbrs spec-channels))

     (project-channel-msgs-to-spec
      (channel-state
       j i
       (send-compute-message
        local j nbrs imp-channels))))
    t))

  :hints
  (("Goal"
    :induct
    (send-compute-message-pair-induct
     local j nbrs imp-channels spec-channels)

    :in-theory
    (disable project-channel-msgs-to-spec))))



(local-defthm recovery-sids-empty-when-no-recovery-msgs
  (implies
   (no-recovery-msgs-in-channel-p msgs)
   (equal (recovery-channel-sids msgs)
          nil))

  :hints
  (("Goal"
    :induct (no-recovery-msgs-in-channel-p msgs))))


;; If there are no recovery messages in the system,
;; every channel between member processes has an
;; empty recovery SID projection.

(local-defthm recovery-sids-empty-for-member-channel
  (implies
   (and
    (no-recovery-msgs-in-channels-p srcs dsts channels)
    (memberp src srcs)
    (memberp dst dsts))

   (equal
    (recovery-channel-sids
     (channel-state src dst channels))
    nil))

  :hints
  (("Goal"
    :use
    (no-recovery-msgs-in-channels-p-implies-for-member-src
     no-recovery-msgs-for-dsts-p-implies-for-member-dst)

    :in-theory
    (disable
     no-recovery-msgs-in-channels-p
     no-recovery-msgs-for-dsts-p
     no-recovery-msgs-in-channel-p
     recovery-channel-sids
     no-recovery-msgs-in-channels-p-implies-for-member-src
     no-recovery-msgs-for-dsts-p-implies-for-member-dst)))

  :rule-classes ((:rewrite :match-free :all)))

;; If no recovery messages remain in transit and SRC has
;; started recovery, every outgoing neighbor DST must
;; have already started recovery.
;;
;; Otherwise, recovery channel consistency would require
;; a recovery marker to be present in SRC -> DST.

(defthm recovery-started-at-dst-when-no-recovery-msgs
  (implies
   (and
    (recovery-channel-consistent-p m st)
    (good-state-p st)

    (memberp src (rm-recovery-started-procs m))

    (memberp dst (proc-ids st))
    (memberp src (nbrs-from (g dst (procs st))))

    (no-recovery-msgs-in-channels-p
     (proc-ids st)
     (proc-ids st)
     (channels st)))

   (memberp dst (rm-recovery-started-procs m)))

  :hints
  (("Goal"
    :do-not-induct t

    :use
    (recovery-channel-consistent-p-necc
     (:instance incoming-nbr-memberp-proc-ids-when-good-state-p
                (i dst)
                (incoming-nbr src)))

    :in-theory
    (disable
     good-state-p
     recovery-channel-consistent-p
     recovery-channel-consistent-p-necc
     no-recovery-msgs-in-channels-p
     recovery-channel-sids
     incoming-nbr-memberp-proc-ids-when-good-state-p)))

  :rule-classes ((:rewrite :match-free :all)))


;; If no process in IDS is recovering, then any
;; individual member process is not recovering.

(local-defthm member-process-not-recovering-when-none-recovering
  (implies
   (and
    (memberp i ids)
    (not (any-proc-recovering-p ids ps)))
   (not
    (equal (proc-status (g i ps))
           :recovering)))

  :hints
  (("Goal"
    :induct (any-proc-recovering-p ids ps)))

  :rule-classes ((:rewrite :match-free :all)))


;; If no implementation process is recovering, then
;; no process can be waiting for a recovery marker
;; from any sender.

(defthm no-waiting-when-no-process-recovering
  (implies
   (and
    (recovery-meta-imp-consistent-p m st)
    (memberp i (proc-ids st))
    (not (any-process-recovering-p st)))

   (not
    (memberp j
             (g i (rm-waiting-recovery-from m)))))

  :hints
  (("Goal"
    :do-not-induct t
    :use waiting-for-recovery-implies-recovering
    :in-theory
    (disable recovery-meta-imp-consistent-p
             any-proc-recovering-p
             waiting-for-recovery-implies-recovering)))

  :rule-classes ((:rewrite :match-free :all)))


;; Appending a protocol message does not change the
;; normal-message projection of a channel.

(local-defthm recovery-project-channel-msgs-to-spec-of-snoc-non-normal
  (implies
   (not (equal (msg-type msg) :normal))

   (equal
    (project-channel-msgs-to-spec (snoc msgs msg))
    (project-channel-msgs-to-spec msgs)))

  :hints
  (("Goal"
    :induct (snoc msgs msg))))


;; Broadcasting a checkpoint or recovery marker preserves
;; the normal-message projection of every channel.

(defthm recovery-project-channel-of-send-msg-all-when-non-normal
  (implies
   (not (equal (msg-type msg) :normal))

   (equal
    (project-channel-msgs-to-spec
     (channel-state
      j i
      (send-msg-all-outgoing-channels
       msg send-src nbrs channels)))

    (project-channel-msgs-to-spec
     (channel-state j i channels))))

  :hints
  (("Goal"
    :induct
    (send-msg-all-outgoing-channels
     msg send-src nbrs channels)

    :in-theory
    (disable project-channel-msgs-to-spec))))


;; Every recovery message at the head of a valid incoming
;; channel must have the target recovery SID.
;;
;; Recovery channel consistency excludes recovery messages
;; belonging to any other recovery segment.

(defthm recovery-channel-head-sid-when-consistent
  (let ((msgs
         (channel-state src dst (channels st))))

    (implies
     (and
      (recovery-channel-consistent-p m st)

      (memberp dst (proc-ids st))
      (memberp src (nbrs-from (g dst (procs st))))

      (consp msgs)
      (equal (msg-type (first msgs)) :recovery))

     (equal
      (sid (first msgs))
      (rm-sid m))))

  :hints
  (("Goal"
    :do-not-induct t

    :use recovery-channel-consistent-p-necc

    :expand
    ((recovery-channel-sids
      (channel-state src dst (channels st))))

    :in-theory
    (disable
     recovery-channel-consistent-p
     recovery-channel-consistent-p-necc
     recovery-marker-expected-p
     recovery-channel-sids)))

  :rule-classes ((:rewrite :match-free :all)))


;; If a process has already started recovery and receives
;; a recovery marker, the marker must belong to an incoming
;; channel for which the process is still waiting.
;;
;; Consequently, its implementation status must be
;; :recovering.

(defthm started-receiver-is-recovering-when-recovery-head
  (let ((msgs
         (channel-state src dst (channels st))))

    (implies
     (and
      (recovery-channel-consistent-p m st)
      (recovery-meta-imp-consistent-p m st)

      (memberp dst (proc-ids st))
      (memberp src (nbrs-from (g dst (procs st))))

      (memberp dst (rm-recovery-started-procs m))

      (consp msgs)
      (equal (msg-type (first msgs)) :recovery))

     (equal
      (proc-status (g dst (procs st)))
      :recovering)))

  :hints
  (("Goal"
    :do-not-induct t

    :cases
    ((memberp src
              (g dst (rm-waiting-recovery-from m))))

    :use recovery-channel-consistent-p-necc

    :expand
    ((recovery-channel-sids
      (channel-state src dst (channels st))))

    :in-theory
    (disable
     recovery-channel-consistent-p
     recovery-channel-consistent-p-necc
     recovery-meta-imp-consistent-p
     recovery-channel-sids)))

  :rule-classes ((:rewrite :match-free :all)))


(local-defthm first-recovery-project-snoc
    (implies (not (equal (msg-type msg) :normal))
             (equal (project-channel-msgs-to-spec (snoc msgs msg))
                    (project-channel-msgs-to-spec msgs)))
    :hints (("Goal" :induct (snoc msgs msg))))

  ;; If the target marker was present, the new recovery message is
  ;; filtered out. Otherwise the first target marker has an empty suffix,
  ;; and a marker for another SID still leaves the target absent.
  (local-defthm first-recovery-project-suffix-snoc
    (implies
     (equal (msg-type msg) :recovery)
     (equal (project-channel-msgs-to-spec
             (msgs-after-target-recovery-marker sid (snoc msgs msg)))
            (project-channel-msgs-to-spec
             (msgs-after-target-recovery-marker sid msgs))))
    :hints (("Goal" :induct (snoc msgs msg))))

  ;; Apply the FIFO fact once per destination. No distinct-endpoint
  ;; assumption is needed, so this also covers a self-channel.
  (local-defthm projected-suffix-of-recovery-broadcast
    (implies
     (equal (msg-type msg) :recovery)
     (equal
      (project-channel-msgs-to-spec
       (msgs-after-target-recovery-marker
        sid (channel-state src dst
                           (send-msg-all-outgoing-channels
                            msg src nbrs channels))))
      (project-channel-msgs-to-spec
       (msgs-after-target-recovery-marker
        sid (channel-state src dst channels)))))
    :hints (("Goal"
             :induct (send-msg-all-outgoing-channels msg src nbrs channels)
             :in-theory (disable project-channel-msgs-to-spec
                                 msgs-after-target-recovery-marker snoc))))

  ;; A sender that has not joined this recovery cannot have a recovery
  ;; message on any of its outgoing channels.
  (local-defthm recovery-sids-empty-for-unstarted-source
    (implies (and (recovery-channel-consistent-p m st)
                  (not (memberp src (rm-recovery-started-procs m)))
                  (memberp dst (proc-ids st))
                  (memberp src (nbrs-from (g dst (procs st)))))
             (equal (recovery-channel-sids
                     (channel-state src dst (channels st)))
                    nil))
    :rule-classes ((:rewrite :match-free :all))
    :hints (("Goal"
             :use recovery-channel-consistent-p-necc
             :in-theory (disable recovery-channel-consistent-p
                                 recovery-channel-consistent-p-necc
                                 recovery-channel-sids))))

  ;; Removing a FIFO head cannot introduce a recovery message.
  (local-defthm recovery-sids-empty-of-cdr-when-empty
    (implies (not (recovery-channel-sids msgs))
             (equal (recovery-channel-sids (cdr msgs)) nil))
    :hints (("Goal" :expand ((recovery-channel-sids msgs)))))

  ;; If no recovery marker is present, the suffix is empty even if the FIFO
  ;; still contains normal messages from before recovery.
  (local-defthm recovery-suffix-empty-when-no-recovery-sids
    (implies (not (recovery-channel-sids msgs))
             (equal (msgs-after-target-recovery-marker sid msgs) nil))
    :hints (("Goal" :induct (recovery-channel-sids msgs))))

  ;; SRC receives its first recovery message, removes it and broadcasts
  ;; it to its outgoing neighbors. The projected suffix on SRC -> DST
  ;; is empty, including when SRC = DST. Bind M from the consistency fact.
  (defthm projected-suffix-empty-after-first-recovery-broadcast
    (implies
     (and (recovery-channel-consistent-p m st)
          (not (memberp src (rm-recovery-started-procs m)))
          (equal (msg-type msg) :recovery)
          (memberp dst (proc-ids st))
          (memberp src (nbrs-from (g dst (procs st)))))
     (equal
      (project-channel-msgs-to-spec
       (msgs-after-target-recovery-marker
        sid (channel-state
             src dst
             (send-msg-all-outgoing-channels
              msg src nbrs
              (remove-message-from-channel sender src (channels st))))))
      nil))
    :rule-classes ((:rewrite :match-free :all))
    :hints (("Goal"
             :do-not-induct t
             :in-theory (disable recovery-channel-consistent-p
                                 recovery-channel-consistent-p-necc
                                 recovery-channel-sids
                                 project-channel-msgs-to-spec
                                 msgs-after-target-recovery-marker
                                 send-msg-all-outgoing-channels
                                 remove-message-from-channel))))


;; A process that has not started recovery cannot have sent
;; a recovery message on any of its outgoing channels.

(defthm recovery-channel-sids-empty-when-source-unstarted
  (implies
   (and (recovery-channel-consistent-p m st)
        (not (memberp src (rm-recovery-started-procs m)))
        (memberp dst (proc-ids st))
        (memberp src (nbrs-from (g dst (procs st)))))
   (equal (recovery-channel-sids
           (channel-state src dst (channels st)))
          nil))
  :rule-classes ((:rewrite :match-free :all))
  :hints
  (("Goal"
    :use recovery-channel-consistent-p-necc
    :in-theory
    (disable recovery-channel-consistent-p
             recovery-channel-consistent-p-necc
             recovery-channel-sids))))


;; Consequently, the head message of such a channel cannot
;; be a recovery message. This also covers self-channels.

(defthm recovery-head-impossible-when-source-unstarted
  (implies
   (and (recovery-channel-consistent-p m st)
        (not (memberp src (rm-recovery-started-procs m)))
        (memberp dst (proc-ids st))
        (memberp src (nbrs-from (g dst (procs st))))
        (consp (channel-state src dst (channels st))))
   (not
    (equal (msg-type
            (car (channel-state src dst (channels st))))
           :recovery)))
  :rule-classes ((:rewrite :match-free :all))
:hints
(("Goal"
  :do-not-induct t
  :use recovery-channel-sids-empty-when-source-unstarted
  :expand
  ((recovery-channel-sids
    (channel-state src dst (channels st))))
  :in-theory
  (disable recovery-channel-consistent-p
           recovery-channel-consistent-p-necc
           recovery-channel-sids
           recovery-channel-sids-empty-when-source-unstarted
           recovery-sids-empty-for-unstarted-source
           memberp-when-memberp-and-subset))))


;; A process that has started recovery must still be waiting
;; for every incoming neighbor that has not started recovery.

(defthm started-destination-waits-for-unstarted-source
  (implies
   (and (recovery-channel-consistent-p m st)
        (memberp dst (proc-ids st))
        (memberp src (nbrs-from (g dst (procs st))))
        (memberp dst (rm-recovery-started-procs m))
        (not (memberp src (rm-recovery-started-procs m))))
   (memberp src
            (g dst (rm-waiting-recovery-from m))))
  :rule-classes ((:rewrite :match-free :all))
  :hints
  (("Goal"
    :do-not-induct t
    :use recovery-channel-consistent-p-necc
    :in-theory
    (disable recovery-channel-consistent-p
             recovery-channel-consistent-p-necc
             recovery-marker-expected-p
             recovery-channel-sids
             memberp-when-memberp-and-subset))))

;; ------------------------------------------------------------
;; One-step preservation of the recovery channel invariant
;; for a single channel J -> I.
;;
;; SPEC-AFTER-REPLAY remains fixed throughout recovery.
;;
;; SPEC-CUR is obtained by executing the inputs collected
;; in the current recovery metadata.
;;
;; The local-state invariant for sender J ensures that,
;; after J starts recovery, a normal computation at J
;; generates identical messages in both executions.
;;
;; Recovery channel consistency ensures that the recovery
;; marker is present exactly when expected.
;;
;; We show that channel correspondence is preserved after
;; executing one legal implementation input and updating
;; the recovery metadata.
;; ------------------------------------------------------------

(defthm spec-imp-recovery-one-channel-inv-preserved-by-one-step
  (let* ((spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))

    (implies
     (and
      ;; State and recovery metadata invariants.
      (good-spec-state-p spec-after-replay)
      (good-state-p imp-cur)
      (good-recovery-meta rm-meta)
      (recovery-meta-imp-consistent-p rm-meta imp-cur)
      (recovery-channel-consistent-p rm-meta imp-cur)

      ;; J -> I is an incoming channel of process I.
      (memberp i (proc-ids imp-cur))
      (memberp j (nbrs-from (g i (procs imp-cur))))

      ;; Input legality.
      (legal-inputp imp-cur input)
      (not (recover-input-p input))
      (not (recovery-done-p rm-meta))
      (no-queued-checkpoint-markers-p imp-cur)
      ;; Outgoing neighbors of the sender agree.
      (equal
       (nbrs-to (g j (procs imp-cur)))
       (nbrs-to (g j (procs spec-cur))))

      ;; Local-state correspondence for the sender.
      (spec-imp-recovery-local-state-inv
       imp-cur spec-cur spec-after-replay j rm-meta)

      ;; Current channel correspondence.
      (spec-imp-recovery-one-channel-inv
       spec-cur imp-cur rm-meta i j))

     (let* ((imp-next
             (system-step imp-cur input))

            (rm-next
             (process-recovery-step input imp-cur rm-meta))

            (spec-next
             (run-spec spec-after-replay
                       (rm-inputs-during-recovery rm-next))))

       (spec-imp-recovery-one-channel-inv
        spec-next imp-next rm-next i j))))

  :rule-classes nil

  :hints
  (("Goal"
    :do-not-induct t
    :cases ((equal j (pid input)))
    :in-theory
    (disable
     good-spec-state-p
     good-state-p
     good-proc-p
     good-procs-p
     good-channels-p

     good-recovery-meta
     recovery-meta-imp-consistent-p
     recovery-channel-consistent-p
     recovery-done-p

     send-compute-message
     send-msg-all-outgoing-channels
     remove-message-from-channel

     project-channel-msgs-to-spec
     msgs-after-target-recovery-marker

     replay-channel-snapshots
     record-msg-in-snapshots
     make-snapshot-entry

     any-process-recovering-p
     any-snapshot-checkpointing-p
     no-recovery-msgs-in-channels-p

     no-queued-checkpoint-markers-p
     no-checkpoint-markers-in-channels-p
     no-checkpoint-markers-for-dsts-p
     no-checkpoint-markers-in-channel-p))))






;; Collect the assumptions required about each sender of
;; an incoming channel to process i.

(defun spec-imp-recovery-senders-inv
    (imp-cur spec-cur spec-after-replay rm-meta nbrs)
  (if (endp nbrs)
      t
    (let ((j (first nbrs)))
      (and
       (equal (nbrs-to (g j (procs imp-cur)))
              (nbrs-to (g j (procs spec-cur))))

       (spec-imp-recovery-local-state-inv
        imp-cur spec-cur spec-after-replay j rm-meta)

       (spec-imp-recovery-senders-inv
        imp-cur spec-cur spec-after-replay rm-meta
        (rest nbrs))))))



;; Lift one-channel preservation to an arbitrary subset
;; of the incoming neighbors of process i.

(defthm spec-imp-recovery-incoming-channels-inv-preserved-by-one-step-aux
  (let* ((spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and
      (good-spec-state-p spec-after-replay)
      (good-state-p imp-cur)
      (good-recovery-meta rm-meta)
      (recovery-meta-imp-consistent-p rm-meta imp-cur)
      (recovery-channel-consistent-p rm-meta imp-cur)

      (memberp i (proc-ids imp-cur))
      (subset nbrs (nbrs-from (g i (procs imp-cur))))

      (legal-inputp imp-cur input)
      (not (recover-input-p input))
      (not (recovery-done-p rm-meta))
      (no-queued-checkpoint-markers-p imp-cur)

      (spec-imp-recovery-senders-inv
       imp-cur spec-cur spec-after-replay rm-meta nbrs)

      (spec-imp-recovery-incoming-channels-inv
       spec-cur imp-cur rm-meta i nbrs))

     (let* ((imp-next
             (system-step imp-cur input))
            (rm-next
             (process-recovery-step input imp-cur rm-meta))
            (spec-next
             (run-spec spec-after-replay
                       (rm-inputs-during-recovery rm-next))))

       (spec-imp-recovery-incoming-channels-inv
        spec-next imp-next rm-next i nbrs))))

  :rule-classes nil
  :hints
  (("Goal"
    :induct (len nbrs)
    :in-theory
    (disable good-spec-state-p
             good-state-p
             good-recovery-meta
             recovery-meta-imp-consistent-p
             recovery-channel-consistent-p
             legal-inputp
             recover-input-p
             recovery-done-p
             no-queued-checkpoint-markers-p
             spec-imp-recovery-local-state-inv
             spec-imp-recovery-one-channel-inv
             system-step
             process-recovery-step
             run-spec))

   (and stable-under-simplificationp
        '(:use
          ((:instance
            spec-imp-recovery-one-channel-inv-preserved-by-one-step
            (j (car nbrs))))))))




;; The incoming neighbor list remains unchanged by system-step.
;; Therefore, instantiate the auxiliary theorem with the complete
;; incoming neighbor list of process i.

(defthm spec-imp-recovery-incoming-channels-inv-preserved-by-one-step
  (let* ((spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta)))
         (nbrs
          (nbrs-from (g i (procs imp-cur)))))
    (implies
     (and
      (good-spec-state-p spec-after-replay)
      (good-state-p imp-cur)
      (good-recovery-meta rm-meta)
      (recovery-meta-imp-consistent-p rm-meta imp-cur)
      (recovery-channel-consistent-p rm-meta imp-cur)

      (memberp i (proc-ids imp-cur))

      (legal-inputp imp-cur input)
      (not (recover-input-p input))
      (not (recovery-done-p rm-meta))
      (no-queued-checkpoint-markers-p imp-cur)

      (spec-imp-recovery-senders-inv
       imp-cur spec-cur spec-after-replay rm-meta nbrs)

      (spec-imp-recovery-incoming-channels-inv
       spec-cur imp-cur rm-meta i nbrs))

     (let* ((imp-next
             (system-step imp-cur input))
            (rm-next
             (process-recovery-step input imp-cur rm-meta))
            (spec-next
             (run-spec spec-after-replay
                       (rm-inputs-during-recovery rm-next)))
            (nbrs-next
             (nbrs-from (g i (procs imp-next)))))

       (spec-imp-recovery-incoming-channels-inv
        spec-next imp-next rm-next i nbrs-next))))

  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance
      spec-imp-recovery-incoming-channels-inv-preserved-by-one-step-aux
      (nbrs (nbrs-from (g i (procs imp-cur))))))

    :in-theory
    (disable good-spec-state-p
             good-state-p
             good-recovery-meta
             recovery-meta-imp-consistent-p
             recovery-channel-consistent-p
             legal-inputp
             recover-input-p
             recovery-done-p
             no-queued-checkpoint-markers-p
             spec-imp-recovery-senders-inv
             spec-imp-recovery-incoming-channels-inv
             system-step
             process-recovery-step
             run-spec))))




;; Local-state correspondence holds for every process in IDS.

(defun spec-imp-recovery-local-states-inv-aux
    (imp-cur spec-cur spec-after-replay rm-meta ids)
  (if (endp ids)
      t
    (and
     (spec-imp-recovery-local-state-inv
      imp-cur spec-cur spec-after-replay
      (first ids) rm-meta)

     (spec-imp-recovery-local-states-inv-aux
      imp-cur spec-cur spec-after-replay rm-meta
      (rest ids)))))


(defun spec-imp-recovery-local-states-inv
    (imp-cur spec-cur spec-after-replay rm-meta)
  (spec-imp-recovery-local-states-inv-aux
   imp-cur spec-cur spec-after-replay rm-meta
   (proc-ids imp-cur)))


;; For every process in IDS, all its incoming channels
;; satisfy the recovery channel correspondence invariant.

(defun spec-imp-recovery-channels-inv-aux
    (spec-cur imp-cur rm-meta ids)
  (if (endp ids)
      t
    (let* ((i    (first ids))
           (nbrs (nbrs-from (g i (procs imp-cur)))))
      (and
       (spec-imp-recovery-incoming-channels-inv
        spec-cur imp-cur rm-meta i nbrs)

       (spec-imp-recovery-channels-inv-aux
        spec-cur imp-cur rm-meta (rest ids))))))


(defun spec-imp-recovery-channels-inv
    (spec-cur imp-cur rm-meta)
  (spec-imp-recovery-channels-inv-aux
   spec-cur imp-cur rm-meta (proc-ids imp-cur)))



;; Every process that has not started recovery retains
;; a completed snapshot whose replay produces its local
;; state in SPEC-AFTER-REPLAY.

(defun spec-imp-recovery-replays-inv-aux
    (imp-cur spec-after-replay rm-meta ids)
  (if (endp ids)
      t
    (and
     (spec-imp-recovery-replay-inv
      imp-cur spec-after-replay (first ids) rm-meta)

     (spec-imp-recovery-replays-inv-aux
      imp-cur spec-after-replay rm-meta
      (rest ids)))))


(defun spec-imp-recovery-replays-inv
    (imp-cur spec-after-replay rm-meta)
  (spec-imp-recovery-replays-inv-aux
   imp-cur spec-after-replay rm-meta
   (proc-ids imp-cur)))


;; Both systems must send normal computation messages
;; to the same outgoing neighbors.

(defun spec-imp-recovery-nbrs-to-agree-p
    (imp-cur spec-cur ids)
  (if (endp ids)
      t
    (let ((i (first ids)))
      (and
       (equal (nbrs-to (g i (procs imp-cur)))
              (nbrs-to (g i (procs spec-cur))))

       (spec-imp-recovery-nbrs-to-agree-p
        imp-cur spec-cur (rest ids))))))



;; Extract the local-state invariant and outgoing-neighbor
;; agreement for an arbitrary member of IDS.

(defthm recovery-sender-facts-for-member
  (implies
   (and
    (memberp j ids)

    (spec-imp-recovery-local-states-inv-aux
     imp-cur spec-cur spec-after-replay rm-meta ids)

    (spec-imp-recovery-nbrs-to-agree-p
     imp-cur spec-cur ids))

   (and
    (equal (nbrs-to (g j (procs imp-cur)))
           (nbrs-to (g j (procs spec-cur))))

    (spec-imp-recovery-local-state-inv
     imp-cur spec-cur spec-after-replay j rm-meta)))

  :rule-classes nil
  :hints
  (("Goal"
    :induct (memberp j ids)
    :in-theory
    (disable spec-imp-recovery-local-state-inv))))



;; Any subset of the processes satisfying the state-level
;; local invariant and neighbor agreement also satisfies
;; the sender invariant.

(defthm recovery-senders-inv-when-subset
  (implies
   (and
    (subset nbrs ids)

    (spec-imp-recovery-local-states-inv-aux
     imp-cur spec-cur spec-after-replay rm-meta ids)

    (spec-imp-recovery-nbrs-to-agree-p
     imp-cur spec-cur ids))

   (spec-imp-recovery-senders-inv
    imp-cur spec-cur spec-after-replay rm-meta nbrs))

  :rule-classes nil
  :hints
  (("Goal"
    :induct (len nbrs)
    :in-theory
    (disable spec-imp-recovery-local-state-inv
             spec-imp-recovery-local-states-inv-aux
             spec-imp-recovery-nbrs-to-agree-p))

   (and stable-under-simplificationp
        '(:use
          ((:instance recovery-sender-facts-for-member
            (j (car nbrs))))))))



;; Every incoming neighbor of a valid process belongs
;; to the process-ID list of a good implementation state.

(defthm recovery-senders-inv-for-incoming-neighbors
  (implies
   (and
    (good-state-p imp-cur)
    (memberp i (proc-ids imp-cur))

    (spec-imp-recovery-local-states-inv
     imp-cur spec-cur spec-after-replay rm-meta)

    (spec-imp-recovery-nbrs-to-agree-p
     imp-cur spec-cur (proc-ids imp-cur)))

   (spec-imp-recovery-senders-inv
    imp-cur spec-cur spec-after-replay rm-meta
    (nbrs-from (g i (procs imp-cur)))))

  :rule-classes ((:rewrite :match-free :all))
  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance recovery-senders-inv-when-subset
                (ids (proc-ids imp-cur))
                (nbrs (nbrs-from (g i (procs imp-cur))))))

    :in-theory
    (disable good-state-p
             spec-imp-recovery-local-states-inv-aux
             spec-imp-recovery-nbrs-to-agree-p
             spec-imp-recovery-senders-inv))))


;; Lift local-state preservation from one process to
;; every process in IDS.
;;
;; Local-state preservation requires the incoming-channel
;; invariant in the current state.

(defthm spec-imp-recovery-local-states-inv-aux-preserved-by-one-step
  (let* ((spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and
      (good-spec-state-p spec-after-replay)
      (good-state-p imp-cur)
      (good-recovery-meta rm-meta)
      (recovery-meta-imp-consistent-p rm-meta imp-cur)
      (recovery-channel-consistent-p rm-meta imp-cur)
      (no-queued-checkpoint-markers-p imp-cur)

      (subset ids (proc-ids imp-cur))

      (legal-inputp imp-cur input)
      (not (recover-input-p input))
      (not (recovery-done-p rm-meta))

      (spec-imp-recovery-replays-inv-aux
       imp-cur spec-after-replay rm-meta ids)

      (spec-imp-recovery-local-states-inv-aux
       imp-cur spec-cur spec-after-replay rm-meta ids)

      (spec-imp-recovery-channels-inv-aux
       spec-cur imp-cur rm-meta ids))

     (let* ((imp-next
             (system-step imp-cur input))
            (rm-next
             (process-recovery-step input imp-cur rm-meta))
            (spec-next
             (run-spec spec-after-replay
                       (rm-inputs-during-recovery rm-next))))

       (spec-imp-recovery-local-states-inv-aux
        imp-next spec-next spec-after-replay rm-next ids))))

  :hints
  (("Goal"
    :induct (len ids)
    :in-theory
    (disable good-spec-state-p
             good-state-p
             good-recovery-meta
             recovery-meta-imp-consistent-p
             recovery-channel-consistent-p
             no-queued-checkpoint-markers-p
             legal-inputp
             recover-input-p
             recovery-done-p
             spec-imp-recovery-replay-inv
             spec-imp-recovery-local-state-inv
             spec-imp-recovery-incoming-channels-inv
             system-step
             process-recovery-step
             run-spec))

   (and stable-under-simplificationp
        '(:use
          ((:instance
            spec-imp-recovery-local-state-inv-preserved-by-one-step
            (i (car ids))))))))


;; Lift incoming-channel preservation to every receiver
;; in IDS.
;;
;; Keep the local-state invariant over the complete process
;; list because any process may be an incoming neighbor of
;; a receiver in the remaining list.

(defthm spec-imp-recovery-channels-inv-aux-preserved-by-one-step
  (let* ((spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and
      (good-spec-state-p spec-after-replay)
      (good-state-p imp-cur)
      (good-recovery-meta rm-meta)
      (recovery-meta-imp-consistent-p rm-meta imp-cur)
      (recovery-channel-consistent-p rm-meta imp-cur)
      (no-queued-checkpoint-markers-p imp-cur)

      (subset ids (proc-ids imp-cur))

      (legal-inputp imp-cur input)
      (not (recover-input-p input))
      (not (recovery-done-p rm-meta))

      (spec-imp-recovery-nbrs-to-agree-p
       imp-cur spec-cur (proc-ids imp-cur))

      (spec-imp-recovery-local-states-inv
       imp-cur spec-cur spec-after-replay rm-meta)

      (spec-imp-recovery-channels-inv-aux
       spec-cur imp-cur rm-meta ids))

     (let* ((imp-next
             (system-step imp-cur input))
            (rm-next
             (process-recovery-step input imp-cur rm-meta))
            (spec-next
             (run-spec spec-after-replay
                       (rm-inputs-during-recovery rm-next))))

       (spec-imp-recovery-channels-inv-aux
        spec-next imp-next rm-next ids))))

  :hints
  (("Goal"
    :induct (len ids)
    :in-theory
    (disable good-spec-state-p
             good-state-p
             good-recovery-meta
             recovery-meta-imp-consistent-p
             recovery-channel-consistent-p
             no-queued-checkpoint-markers-p
             legal-inputp
             recover-input-p
             recovery-done-p
             spec-imp-recovery-nbrs-to-agree-p
             spec-imp-recovery-local-states-inv
             spec-imp-recovery-senders-inv
             spec-imp-recovery-incoming-channels-inv
             system-step
             process-recovery-step
             run-spec))

   (and stable-under-simplificationp
        '(:use
          ((:instance
            spec-imp-recovery-incoming-channels-inv-preserved-by-one-step
            (i (car ids))))))))


;; One legal step during recovery preserves both local-state
;; correspondence and channel correspondence for all processes.
;;
;; Both preservation arguments use the invariants of the
;; same pre-state.

(defthm spec-imp-recovery-local-and-channel-invs-preserved-by-one-step
  (let* ((spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))
    (implies
     (and
      (good-spec-state-p spec-after-replay)
      (good-state-p imp-cur)
      (good-recovery-meta rm-meta)
      (recovery-meta-imp-consistent-p rm-meta imp-cur)
      (recovery-channel-consistent-p rm-meta imp-cur)
      (no-queued-checkpoint-markers-p imp-cur)

      (legal-inputp imp-cur input)
      (not (recover-input-p input))
      (not (recovery-done-p rm-meta))

      (spec-imp-recovery-nbrs-to-agree-p
       imp-cur spec-cur (proc-ids imp-cur))

      (spec-imp-recovery-replays-inv
       imp-cur spec-after-replay rm-meta)

      (spec-imp-recovery-local-states-inv
       imp-cur spec-cur spec-after-replay rm-meta)

      (spec-imp-recovery-channels-inv
       spec-cur imp-cur rm-meta))

     (let* ((imp-next
             (system-step imp-cur input))
            (rm-next
             (process-recovery-step input imp-cur rm-meta))
            (spec-next
             (run-spec spec-after-replay
                       (rm-inputs-during-recovery rm-next))))

       (and
        (spec-imp-recovery-local-states-inv
         imp-next spec-next spec-after-replay rm-next)

        (spec-imp-recovery-channels-inv
         spec-next imp-next rm-next)))))

  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance
      spec-imp-recovery-local-states-inv-aux-preserved-by-one-step
      (ids (proc-ids imp-cur)))

     (:instance
      spec-imp-recovery-channels-inv-aux-preserved-by-one-step
      (ids (proc-ids imp-cur))))

    :in-theory
    (disable good-spec-state-p
             good-state-p
             good-recovery-meta
             recovery-meta-imp-consistent-p
             recovery-channel-consistent-p
             no-queued-checkpoint-markers-p
             legal-inputp
             recover-input-p
             recovery-done-p
             spec-imp-recovery-nbrs-to-agree-p
             spec-imp-recovery-replays-inv-aux
             spec-imp-recovery-local-states-inv-aux
             spec-imp-recovery-channels-inv-aux
             spec-imp-recovery-local-states-inv-aux-preserved-by-one-step
             spec-imp-recovery-channels-inv-aux-preserved-by-one-step
             system-step
             process-recovery-step
             run-spec))))



;; Processing a recovery step does not change the target
;; snapshot ID of the recovery segment.

(local-defthm rm-sid-of-process-recovery-step
  (equal
   (rm-sid (process-recovery-step input imp-cur rm-meta))
   (rm-sid rm-meta))
  :hints
  (("Goal"
    :in-theory
    (disable current-msg-for-receive))))



;; Recovery membership is monotonic within a recovery segment.
;; Once a process has started recovery, subsequent steps
;; cannot remove it from the recovery-started set.

(local-defthm rm-recovery-started-p-preserved-by-process-recovery-step
  (implies
   (rm-recovery-started-p rm-meta i)
   (rm-recovery-started-p
    (process-recovery-step input imp-cur rm-meta)
    i))
  :hints
  (("Goal"
    :in-theory
    (disable current-msg-for-receive))))


;; If process i has already started recovery, the replay
;; invariant holds vacuously and continues to do so.
;;
;; Otherwise, its completed snapshot remains unchanged.
;; Its incoming neighbors also remain unchanged. Therefore,
;; replaying the snapshot continues to produce the same
;; local state in SPEC-AFTER-REPLAY.

(defthm spec-imp-recovery-replay-inv-preserved-by-one-step
  (implies
   (and
    (good-state-p imp-cur)
    (memberp i (proc-ids imp-cur))

    (spec-imp-recovery-replay-inv
     imp-cur spec-after-replay i rm-meta))

   (let* ((imp-next
           (system-step imp-cur input))
          (rm-next
           (process-recovery-step input imp-cur rm-meta)))

     (spec-imp-recovery-replay-inv
      imp-next spec-after-replay i rm-next)))

  :hints
  (("Goal"
    :do-not-induct t
    :cases
    ((rm-recovery-started-p rm-meta i))

    :in-theory
    (disable good-state-p
             completed-snapshot-p
             rm-recovery-started-p
             replay-channel-snapshots
             system-step
             process-recovery-step))))


;; Lift replay invariant preservation from one process
;; to an arbitrary subset of implementation processes.

(defthm spec-imp-recovery-replays-inv-aux-preserved-by-one-step
  (implies
   (and
    (good-state-p imp-cur)
    (subset ids (proc-ids imp-cur))

    (spec-imp-recovery-replays-inv-aux
     imp-cur spec-after-replay rm-meta ids))

   (let* ((imp-next
           (system-step imp-cur input))
          (rm-next
           (process-recovery-step input imp-cur rm-meta)))

     (spec-imp-recovery-replays-inv-aux
      imp-next spec-after-replay rm-next ids)))

  :hints
  (("Goal"
    :induct (len ids)
    :in-theory
    (disable good-state-p
             spec-imp-recovery-replay-inv
             system-step
             process-recovery-step))))


;; The process-ID list remains unchanged by system-step.
;; Hence the replay invariant is preserved for all processes.

(defthm spec-imp-recovery-replays-inv-preserved-by-one-step
  (implies
   (and
    (good-state-p imp-cur)

    (spec-imp-recovery-replays-inv
     imp-cur spec-after-replay rm-meta))

   (let* ((imp-next
           (system-step imp-cur input))
          (rm-next
           (process-recovery-step input imp-cur rm-meta)))

     (spec-imp-recovery-replays-inv
      imp-next spec-after-replay rm-next)))

  :hints
  (("Goal"
    :do-not-induct t
    :use
    ((:instance
      spec-imp-recovery-replays-inv-aux-preserved-by-one-step
      (ids (proc-ids imp-cur))))

    :in-theory
    (disable good-state-p
             spec-imp-recovery-replays-inv-aux
             spec-imp-recovery-replays-inv-aux-preserved-by-one-step
             system-step
             process-recovery-step))))



;; A specification transition preserves the outgoing
;; neighbors of every process.

(defthm nbrs-to-of-spec-step
  (equal
   (nbrs-to
    (g i (procs (spec-step spec-st input))))
   (nbrs-to
    (g i (procs spec-st))))

  :hints
  (("Goal"
    :cases ((equal i (pid input)))
    :in-theory
    (disable send-compute-message
             remove-message-from-channel
             get-msg-from-channel))))


;; Consequently, executing an arbitrary sequence of
;; specification inputs preserves outgoing neighbors.

(defthm nbrs-to-of-run-spec
  (equal
   (nbrs-to
    (g i (procs (run-spec spec-st inputs))))
   (nbrs-to
    (g i (procs spec-st))))

  :hints
  (("Goal"
    :induct (run-spec spec-st inputs)
    :in-theory
    (disable spec-step))))


;; An implementation step preserves outgoing-neighbor
;; agreement with any fixed specification state.

(defthm spec-imp-recovery-nbrs-to-agree-p-of-system-step
  (equal
   (spec-imp-recovery-nbrs-to-agree-p
    (system-step imp-cur input)
    spec-cur
    ids)

   (spec-imp-recovery-nbrs-to-agree-p
    imp-cur spec-cur ids))

  :hints
  (("Goal"
    :induct (len ids)
    :in-theory
    (disable system-step))))


;; Running any sequence of specification inputs preserves
;; outgoing-neighbor agreement with a fixed implementation.

(defthm spec-imp-recovery-nbrs-to-agree-p-of-run-spec
  (equal
   (spec-imp-recovery-nbrs-to-agree-p
    imp-cur
    (run-spec spec-st inputs)
    ids)

   (spec-imp-recovery-nbrs-to-agree-p
    imp-cur spec-st ids))

  :hints
  (("Goal"
    :induct (len ids)
    :in-theory
    (disable run-spec))))


;; Processing a recovery step may extend the sequence of
;; inputs retained for specification execution.
;;
;; Both systems preserve their outgoing-neighbor topology,
;; regardless of which inputs are retained.

(defthm spec-imp-recovery-nbrs-to-agree-p-preserved-by-one-step
  (let* ((spec-cur
          (run-spec spec-after-replay
                    (rm-inputs-during-recovery rm-meta))))

    (implies
     (spec-imp-recovery-nbrs-to-agree-p
      imp-cur spec-cur (proc-ids imp-cur))

     (let* ((imp-next
             (system-step imp-cur input))
            (rm-next
             (process-recovery-step input imp-cur rm-meta))
            (spec-next
             (run-spec spec-after-replay
                       (rm-inputs-during-recovery rm-next))))

       (spec-imp-recovery-nbrs-to-agree-p
        imp-next spec-next (proc-ids imp-next)))))

  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :in-theory
    (disable spec-imp-recovery-nbrs-to-agree-p
             system-step
             process-recovery-step
             run-spec))))








;; Insert after the state-level one-step theorems in
;; spec_equivalence_at_recovery.lisp. The two segment functions must be
;; available from cut_meta_inv, and the marker lemmas from checkpoint_marker_inv.
;;
;; The induction uses three state-level one-step results from this book.
;;   spec-imp-recovery-nbrs-to-agree-p-preserved-by-one-step
;;   spec-imp-recovery-replays-inv-preserved-by-one-step
;;   spec-imp-recovery-local-and-channel-invs-preserved-by-one-step
;;
;; INPUTS begins immediately after the initiating :recover. Both segment
;; functions stop before another :recover or as soon as recovery is done.

;; Only steps consumed by the recovery scan must avoid :start-checkpoint.
;; There is no such restriction on the unused suffix of INPUTS.
(defun no-checkpoint-start-in-recovery-segment-p (inputs imp-cur rm-meta)
  (if (or (endp inputs)
          (recover-input-p (first inputs))
          (recovery-done-p rm-meta))
      t
    (and (not (equal (ttype (first inputs)) :start-checkpoint))
         (no-checkpoint-start-in-recovery-segment-p
          (rest inputs)
          (system-step imp-cur (first inputs))
          (process-recovery-step (first inputs) imp-cur rm-meta)))))

;; For a segment that completes, the restriction above follows from
;; legality. Once recovery traffic and recovering processes are both
;; absent, no step before the next :recover can advance recovery.
(encapsulate ()
  ;; The checkpoint-body theorem already covers every legal input other
  ;; than :crash and :recover. A crash cannot start a recovery either.
  (local-defthm segment-recovery-free-after-crash
    (implies (recovery-free-state-p st)
             (recovery-free-state-p (step-crash st i)))
    :hints (("Goal" :in-theory (disable any-proc-recovering-p
                                        no-recovery-msgs-in-channels-p))))

  (local-defthm segment-recovery-free-after-nonrecover
    (implies (and (good-state-p st)
                  (recovery-free-state-p st)
                  (legal-inputp st input)
                  (not (recover-input-p input)))
             (recovery-free-state-p (system-step st input)))
    :hints (("Goal"
             :cases ((equal (ttype input) :crash))
             :use recovery-free-state-p-preserved-by-checkpoint-body-step
             :in-theory
             (disable good-state-p recovery-free-state-p
                      recovery-free-state-p-preserved-by-checkpoint-body-step
                      step-crash step-rcv step-normal step-recover step-checkpoint
                      any-process-recovering-p any-snapshot-checkpointing-p
                      no-recovery-msgs-in-channels-p no-queued-checkpoint-markers-p
                      all-procs-have-snapshot-id-p))))

  ;; Appending to the retained input sequence does not change any wait.
  (local-defthm segment-waits-after-retaining-input
    (equal (all-waiting-recovery-empty-p
            ids (rm-add-input-during-recovery m input))
           (all-waiting-recovery-empty-p ids m))
    :hints (("Goal" :induct (len ids))))

  (local-defthm segment-done-after-retaining-input
    (equal (recovery-done-p (rm-add-input-during-recovery m input))
           (recovery-done-p m))
    :hints (("Goal"
             :use ((:instance segment-waits-after-retaining-input
                              (ids (rm-proc-ids m))))
             :in-theory (disable all-waiting-recovery-empty-p
                                 segment-waits-after-retaining-input))))

  ;; A legal receive in a recovery-free state cannot consume a recovery
  ;; message. The scanner can at most retain an input.
(local-defthm segment-done-after-recovery-free-step
  (implies
   (and (recovery-free-state-p st)
        (legal-inputp st input))
   (equal (recovery-done-p (process-recovery-step input st m))
          (recovery-done-p m)))
  :hints
  (("Goal"
    :do-not-induct t
    :in-theory
    (disable recovery-done-p
             rm-add-input-during-recovery
             process-recovery-recovery-receive
             get-msg-from-channel
             get-msg-from-channel-when-channel-consp
             no-recovery-msgs-in-channels-p
             any-proc-recovering-p
             any-process-recovering-p
             any-snapshot-checkpointing-p
             no-queued-checkpoint-markers-p
             all-procs-have-snapshot-id-p))))


  ;; The scan stops before a new :recover, so its completion flag is
  ;; constant along a legal segment starting in a recovery-free state.
  (local-defthm segment-done-unchanged-when-recovery-free
    (implies (and (good-state-p st)
                  (recovery-free-state-p st)
                  (legal-input-sequencep st inputs))
             (equal (recovery-done-p (process-recovery-segment inputs st m))
                    (recovery-done-p m)))
    :hints (("Goal"
             :induct (process-recovery-segment inputs st m)
             :in-theory (disable good-state-p recovery-free-state-p
                                 recovery-done-p recover-input-p legal-inputp
                                 system-step process-recovery-step))))

  ;; If the scan can still reach completion, the implementation must
  ;; have a recovering process or an outstanding recovery message.
  (local-defthm segment-active-before-completion
    (implies (and (good-state-p st)
                  (legal-input-sequencep st inputs)
                  (not (recovery-done-p m))
                  (recovery-done-p (process-recovery-segment inputs st m)))
             (not (recovery-free-state-p st)))
    :rule-classes nil
    :hints (("Goal"
             :use segment-done-unchanged-when-recovery-free
             :in-theory (disable segment-done-unchanged-when-recovery-free
                                 good-state-p recovery-free-state-p recovery-done-p
                                 legal-input-sequencep process-recovery-segment))))

  (local-defthm segment-first-input-cannot-start-checkpoint
    (implies (and (consp inputs)
                  (good-state-p st)
                  (legal-input-sequencep st inputs)
                  (not (recovery-done-p m))
                  (recovery-done-p (process-recovery-segment inputs st m)))
             (not (equal (ttype (first inputs)) :start-checkpoint)))
    :rule-classes nil
    :hints (("Goal"
             :use (segment-active-before-completion
                   (:instance legal-input-during-active-recovery-is-not-start-checkpoint
                              (input (first inputs))))
             :in-theory (disable good-state-p recovery-free-state-p recovery-done-p
                                 legal-inputp process-recovery-segment system-step))))

  ;; Reapply the first-input fact at each recursive call. The unused
  ;; suffix after completion may contain another checkpoint.
  (defthm completed-recovery-segment-has-no-checkpoint-start
    (implies (and (good-state-p st)
                  (legal-input-sequencep st inputs)
                  (recovery-done-p (process-recovery-segment inputs st m)))
             (no-checkpoint-start-in-recovery-segment-p inputs st m))
    :hints (("Goal"
             :induct (process-recovery-segment inputs st m)
             :in-theory (disable good-state-p recovery-done-p recover-input-p
                                 legal-inputp system-step process-recovery-step))
            ("Subgoal *1/2"
             :use segment-first-input-cannot-start-checkpoint))))

;; Lift the two state invariants from one step to the consumed prefix.
;; Keep the process-ID fact local because only good-recovery-meta needs it.
(local
 (defthm segment-ids-agree-when-consistent
   (implies (recovery-meta-imp-consistent-p rm-meta imp-cur)
            (equal (rm-proc-ids rm-meta) (proc-ids imp-cur)))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (disable recovery-meta-imp-procs-consistent-p)))))

;; The induction advances IMP-CUR and RM-META together. The replay base
;; stays fixed. At each step we reconstruct SPEC-CUR from the accumulated
;; inputs, so no separate induction on the specification run is needed.
(defthm spec-imp-recovery-local-and-channel-invs-preserved-by-segment
  (let* ((spec-cur (run-spec spec-after-replay
                             (rm-inputs-during-recovery rm-meta)))
         (imp-end  (run-recovery-segment inputs imp-cur rm-meta))
         (rm-end   (process-recovery-segment inputs imp-cur rm-meta))
         (spec-end (run-spec spec-after-replay
                             (rm-inputs-during-recovery rm-end))))
    (implies
     (and (good-spec-state-p spec-after-replay)
          (good-state-p imp-cur)
          (good-recovery-meta rm-meta)
          (recovery-meta-imp-consistent-p rm-meta imp-cur)
          (recovery-channel-consistent-p rm-meta imp-cur)
          (no-queued-checkpoint-markers-p imp-cur)
          (legal-input-sequencep imp-cur inputs)
          (no-checkpoint-start-in-recovery-segment-p inputs imp-cur rm-meta)
          (spec-imp-recovery-nbrs-to-agree-p
           imp-cur spec-cur (proc-ids imp-cur))
          (spec-imp-recovery-replays-inv
           imp-cur spec-after-replay rm-meta)
          (spec-imp-recovery-local-states-inv
           imp-cur spec-cur spec-after-replay rm-meta)
          (spec-imp-recovery-channels-inv spec-cur imp-cur rm-meta))
     (and (spec-imp-recovery-local-states-inv
           imp-end spec-end spec-after-replay rm-end)
          (spec-imp-recovery-channels-inv spec-end imp-end rm-end))))
  :rule-classes nil
  :hints
  (("Goal"
    :induct (run-recovery-segment inputs imp-cur rm-meta)
    :in-theory
    (disable good-spec-state-p good-state-p good-recovery-meta
             recovery-meta-imp-consistent-p recovery-channel-consistent-p
             no-queued-checkpoint-markers-p recovery-done-p
             spec-imp-recovery-nbrs-to-agree-p
             spec-imp-recovery-replays-inv
             spec-imp-recovery-local-states-inv
             spec-imp-recovery-channels-inv
             recovery-receive-aligned-p legal-inputp recover-input-p
             process-recovery-step system-step run-spec))
   ;; This is the recursive case of RUN-RECOVERY-SEGMENT. Supply all
   ;; one-step facts before ACL2 splits the induction hypothesis.
   ("Subgoal *1/2"
    :use
    (segment-ids-agree-when-consistent
     (:instance good-recovery-meta-preserved-by-step
                (st imp-cur) (m rm-meta) (input (first inputs)))
     (:instance spec-imp-recovery-nbrs-to-agree-p-preserved-by-one-step
                (input (first inputs)))
     (:instance spec-imp-recovery-replays-inv-preserved-by-one-step
                (input (first inputs)))
     (:instance spec-imp-recovery-local-and-channel-invs-preserved-by-one-step
                (input (first inputs)))))))

;; When the scan reaches completion, legality rules out a checkpoint
;; start in every consumed step. Drop the explicit prefix condition.
(defthm spec-imp-recovery-local-and-channel-invs-at-recovery-completion
  (let* ((spec-cur (run-spec spec-after-replay
                             (rm-inputs-during-recovery rm-meta)))
         (imp-end  (run-recovery-segment inputs imp-cur rm-meta))
         (rm-end   (process-recovery-segment inputs imp-cur rm-meta))
         (spec-end (run-spec spec-after-replay
                             (rm-inputs-during-recovery rm-end))))
    (implies
     (and (good-spec-state-p spec-after-replay)
          (good-state-p imp-cur)
          (good-recovery-meta rm-meta)
          (recovery-meta-imp-consistent-p rm-meta imp-cur)
          (recovery-channel-consistent-p rm-meta imp-cur)
          (no-queued-checkpoint-markers-p imp-cur)
          (legal-input-sequencep imp-cur inputs)
          (recovery-done-p rm-end)
          (spec-imp-recovery-nbrs-to-agree-p
           imp-cur spec-cur (proc-ids imp-cur))
          (spec-imp-recovery-replays-inv
           imp-cur spec-after-replay rm-meta)
          (spec-imp-recovery-local-states-inv
           imp-cur spec-cur spec-after-replay rm-meta)
          (spec-imp-recovery-channels-inv spec-cur imp-cur rm-meta))
     (and (spec-imp-recovery-local-states-inv
           imp-end spec-end spec-after-replay rm-end)
          (spec-imp-recovery-channels-inv spec-end imp-end rm-end))))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :use
    (spec-imp-recovery-local-and-channel-invs-preserved-by-segment
     (:instance completed-recovery-segment-has-no-checkpoint-start
                (st imp-cur) (m rm-meta)))
    :in-theory
    (disable good-spec-state-p good-state-p good-recovery-meta
             recovery-meta-imp-consistent-p recovery-channel-consistent-p
             no-queued-checkpoint-markers-p recovery-done-p
             spec-imp-recovery-nbrs-to-agree-p
             spec-imp-recovery-replays-inv
             spec-imp-recovery-local-states-inv
             spec-imp-recovery-channels-inv
             legal-input-sequencep run-recovery-segment
             process-recovery-segment run-spec
             no-checkpoint-start-in-recovery-segment-p
             completed-recovery-segment-has-no-checkpoint-start))))







;; Append after the two state-level recovery invariants. Only the last
;; theorem is exported. All conditions refer to the states at completion.
;;
;; The state-level predicates are assumed to iterate over (proc-ids imp-cur).
;; Recovery consistency identifies the implementation processes covered
;; by the metadata. Agreement with the spec on process IDs and neighbor
;; lists can be established separately for the two runs.

(encapsulate ()

  ;; RECOVERY-DONE-P uses ACL2's SUBSETP-EQUAL. The model uses SUBSET.
  (local
   (defthm rc-memberp-when-member-equal
     (implies (member-equal i xs) (memberp i xs))
     :rule-classes nil
     :hints (("Goal" :induct (len xs)))))

  (local
   (defthm rc-subset-when-subsetp-equal
     (implies (subsetp-equal xs ys) (subset xs ys))
     :hints (("Goal" :induct (len xs))
             ("Subgoal *1/1" :use ((:instance rc-memberp-when-member-equal
                                             (i (car xs)) (xs ys)))))))

  ;; A completed receiver has an empty waiting row. Every incoming
  ;; sender has also started, so the whole FIFO is projected to the spec.
  (local
   (defthm rc-incoming-channels-at-completion
     (implies
      (and (rm-recovery-started-p rm-meta i)
           (endp (rm-waiting-recovery-for rm-meta i))
           (subset nbrs (proc-ids imp-cur))
           (subset (proc-ids imp-cur) (rm-recovery-started-procs rm-meta))
           (spec-imp-recovery-incoming-channels-inv
            spec-cur imp-cur rm-meta i nbrs))
      (incoming-channels-equivalent-for-proc-p
       nbrs i (channels imp-cur) (channels spec-cur)))
     :rule-classes nil
     :hints
     (("Goal"
       :induct (len nbrs)
       :in-theory (disable imp-spec-channel-msgs-equivalent-p
                           project-channel-msgs-to-spec
                           msgs-after-target-recovery-marker
                           rc-subset-when-subsetp-equal
                           memberp-when-subset memberp-when-memberp-and-subset))
      ("Subgoal *1/1"
       :use ((:instance memberp-when-memberp-and-subset
                        (x (car nbrs)) (xs (proc-ids imp-cur))
                        (ys (rm-recovery-started-procs rm-meta))))))))

  ;; Generalize the two state predicates to the same list of process IDs.
  ;; Read their defining calls so the names and argument order of their
  ;; recursive helpers can differ between books.
  (local
   (defun rc-on-ids (fn args wrld)
     (declare (xargs :mode :program))
     (subst-expr 'ids '(g ':proc-ids imp-cur)
                 (sublis-var (pairlis$ (formals fn wrld) args)
                             (getpropc fn 'unnormalized-body nil wrld)))))

  ;; Traverse both tables together. With matching neighbor lists, the
  ;; local invariant gives process equivalence and the channel invariant
  ;; gives agreement on the normal messages in each incoming FIFO.
  (local
   (make-event
    (let ((locals (rc-on-ids 'spec-imp-recovery-local-states-inv
                            '(imp-cur spec-cur spec-after-replay rm-meta)
                            (w state)))
          (chans (rc-on-ids 'spec-imp-recovery-channels-inv
                           '(spec-cur imp-cur rm-meta) (w state))))
      `(defthm rc-completed-processes
         (let ((ps (procs imp-cur))
               (qs (procs spec-cur)))
           (implies
            (and (subset (proc-ids imp-cur) (rm-recovery-started-procs rm-meta))
                 (subset ids (rm-recovery-started-procs rm-meta))
                 (all-waiting-recovery-empty-p ids rm-meta)
                 (all-nbrs-from-subset-p ids ps (proc-ids imp-cur))
                 (same-nbrs-from-p ids ps qs)
                 (same-nbrs-to-p ids ps qs)
                 ,locals
                 ,chans)
            (and (procs-equivalent-p ids ps qs)
                 (imp-spec-channels-equivalent-p-aux
                  ids ps (channels imp-cur) (channels spec-cur)))))
         :rule-classes nil
         :hints
         (("Goal"
           :induct (len ids)
           :backchain-limit-rw 0
           :in-theory
           (disable spec-imp-recovery-incoming-channels-inv
                    incoming-channels-equivalent-for-proc-p
                    all-nbrs-from-subset-p-when-good-procs-p
                    good-procs-p good-state-p
                    rc-subset-when-subsetp-equal
                    memberp-when-subset memberp-when-memberp-and-subset))
          ("Subgoal *1/1"
           :use ((:instance rc-incoming-channels-at-completion
                            (i (car ids))
                            (nbrs (nbrs-from (g (car ids) (procs imp-cur))))))))))))

  ;; All incoming neighbors of a well-formed implementation are members
  ;; of its process list.
  (local
   (defthm rc-neighbors-in-process-list
     (implies (good-state-p imp-cur)
              (all-nbrs-from-subset-p
               (proc-ids imp-cur) (procs imp-cur) (proc-ids imp-cur)))
     :rule-classes nil
     :hints (("Goal"
              :in-theory (disable good-procs-p all-nbrs-from-subset-p
                                  good-channels-p nbrs-from-to-consistent-p
                                  nbrs-to-from-consistent-p
                                  all-initiators-stored-sids-have-smaller-counters-p)))))

  ;; At recovery completion, every process has started recovery and
  ;; every waiting row is empty. The two recovery invariants then
  ;; establish equivalence under the process and neighbor agreements.
  (defthm imp-spec-equivalent-p-at-recovery-completion
    (let ((ids (proc-ids imp-cur))
          (ps  (procs imp-cur))
          (qs  (procs spec-cur)))
      (implies
       (and (good-state-p imp-cur)
            (recovery-meta-imp-consistent-p rm-meta imp-cur)
            (equal ids (proc-ids spec-cur))
            (same-nbrs-from-p ids ps qs)
            (same-nbrs-to-p ids ps qs)
            (recovery-done-p rm-meta)
            (spec-imp-recovery-local-states-inv
             imp-cur spec-cur spec-after-replay rm-meta)
            (spec-imp-recovery-channels-inv spec-cur imp-cur rm-meta))
       (imp-spec-equivalent-p imp-cur spec-cur)))
    :rule-classes nil
    :hints
    (("Goal"
      :do-not-induct t
      :use (rc-neighbors-in-process-list
            (:instance rc-completed-processes (ids (proc-ids imp-cur))))
      :in-theory
      (disable good-state-p recovery-meta-imp-procs-consistent-p
               procs-equivalent-p
               same-nbrs-from-p same-nbrs-to-p
               imp-spec-channels-equivalent-p-aux
               all-waiting-recovery-empty-p all-nbrs-from-subset-p
               subset subsetp-equal)))))
