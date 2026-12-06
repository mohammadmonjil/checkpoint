(in-package "ACL2")
(include-book "snapshots_correspondence")
(include-book "global_reorder")



(defun completed-snapshot-p (sid p)
  (and
   (memberp sid (snapshot-ids p))
   (equal
    (snapshot-status (snapshot-entry sid p))
    :done)
   (equal
    (snapshot-waiting-marker-from
     (snapshot-entry sid p))
    nil)))


(defun all-procs-have-completed-snapshot-p
    (sid ids procs)
  (if (endp ids)
      t
    (and
     (completed-snapshot-p
      sid (g (first ids) procs))
     (all-procs-have-completed-snapshot-p
      sid (rest ids) procs))))



(defthm completed-snapshot-entry-of-record-msg-in-snapshots
  (implies
   (equal
    (snapshot-status (g sid snapshots))
    :done)
   (equal
    (g sid
       (record-msg-in-snapshots
        snapshots snapshot-ids j msg))
    (g sid snapshots)))
  :hints
  (("Goal"
    :induct
    (record-msg-in-snapshots
     snapshots snapshot-ids j msg))

   ("Subgoal *1/2"
    :cases ((equal sid (car snapshot-ids))))))


(defthm snapshot-entry-of-update-proc-for-first-marker-msg-existing-sid
  (implies
   (not (equal sid marker-sid))
   (equal
    (snapshot-entry
     sid
     (update-proc-for-first-marker-msg
      p marker-sid j))
    (snapshot-entry sid p)))
  :hints
  (("Goal"
    :in-theory
    (disable make-snapshot-entry
             add-snapshot-id))))


(defthm s-of-existing-value
  (implies
   (equal (g key rec) val)
   (equal (s key val rec)
          rec))
  :hints
  (("Goal"
    :use ((:instance s-same-g
                     (a key)
                     (r rec)))
    :do-not-induct t)))


(defthm update-completed-snapshot-entry-is-no-op
  (implies
   (and
    (equal (g :status entry) :done)
    (equal (g :waiting-marker-from entry) nil))
   (equal
    (s :status :done
       (s :waiting-marker-from nil entry))
    entry))
  :hints
  (("Goal"
    :do-not-induct t)))


(defthm completed-snapshot-entry-of-update-proc-for-non-first-marker-msg
  (implies
   (completed-snapshot-p sid p)
   (equal
    (snapshot-entry
     sid
     (update-proc-for-non-first-marker-msg
      p marker-sid j))
    (snapshot-entry sid p)))
  :hints
  (("Goal"
    :cases ((equal sid marker-sid))
    :in-theory
    (enable completed-snapshot-p))))



(defthm completed-snapshot-entry-of-step-rcv
  (implies
   (completed-snapshot-p
    sid (g i (procs st)))
   (equal
    (snapshot-entry
     sid
     (g i (procs (step-rcv st k j))))
    (snapshot-entry
     sid
     (g i (procs st)))))
  :hints
  (("Goal"
    :cases ((equal i k))
    :in-theory
    (disable
     record-msg-in-snapshots
     update-proc-for-first-marker-msg
     update-proc-for-non-first-marker-msg
     replay-channel-snapshots
     send-msg-all-outgoing-channels
     remove-message-from-channel))))


(defthm snapshot-entry-of-step-checkpoint-existing-sid
  (implies
   (not
    (equal
     sid
     (list i (counter (g i (procs st))))))
   (equal
    (snapshot-entry
     sid
     (g i (procs (step-checkpoint st k))))
    (snapshot-entry
     sid
     (g i (procs st)))))
  :hints
  (("Goal"
    :cases ((equal i k))
    :in-theory
    (disable
     make-snapshot-entry
     create-marker-message
     send-msg-all-outgoing-channels
     add-snapshot-id))))


(defthm snapshots-of-g-of-step-crash
  (equal
   (g :snapshots
      (g i (procs (step-crash st k))))
   (g :snapshots
      (g i (procs st))))
  :hints
  (("Goal"
    :cases ((equal i k)))))


(defthm snapshots-of-g-of-step-recover
  (equal
   (g :snapshots
      (g i (procs (step-recover st k))))
   (g :snapshots
      (g i (procs st))))
  :hints
  (("Goal"
    :cases ((equal i k))
    :in-theory
    (disable
     recovery-local-state-after-replay
     send-msg-all-outgoing-channels
     create-recovery-message))))


(defthm snapshots-of-g-of-step-normal
  (equal
   (g :snapshots
      (g i (procs (step-normal st k))))
   (g :snapshots
      (g i (procs st))))
  :hints
  (("Goal"
    :cases ((equal i k))
    :in-theory
    (disable
     send-compute-message))))




(defthm completed-snapshot-entry-of-system-step
  (implies
   (and
    (good-state-p st)
    (memberp i (proc-ids st))
    (completed-snapshot-p
     sid (g i (procs st))))
   (equal
    (snapshot-entry
     sid
     (g i (procs (system-step st input))))
    (snapshot-entry
     sid
     (g i (procs st)))))
  :hints
  (("Goal"
    :cases
    ((equal (ttype input) :receive)
     (equal (ttype input) :normal)
     (equal (ttype input) :start-checkpoint)
     (equal (ttype input) :crash)
     (equal (ttype input) :recover))

    :in-theory
    (disable
     good-state-p
     step-rcv
     step-normal
     step-checkpoint
     step-crash
     step-recover))))



(defthm memberp-snapshot-id-of-system-step
  (implies
   (memberp sid
            (snapshot-ids (g i (procs st))))
   (memberp
    sid
    (snapshot-ids
     (g i (procs (system-step st input))))))
  :hints
  (("Goal"
    :cases ((equal i (pid input)))
    :in-theory
    (disable
     replay-channel-snapshots
     record-msg-in-snapshots
     send-compute-message
     send-msg-all-outgoing-channels
     remove-message-from-channel
     make-snapshot-entry)
    :do-not-induct t)))



(defthm completed-snapshot-p-of-system-step
  (implies
   (and
    (good-state-p st)
    (memberp i (proc-ids st))
    (completed-snapshot-p
     sid (g i (procs st))))
   (completed-snapshot-p
    sid
    (g i (procs (system-step st input)))))
  :hints
  (("Goal"
    :use
    (completed-snapshot-entry-of-system-step
     memberp-snapshot-id-of-system-step)
    :in-theory
    (disable
     good-state-p
     system-step
     completed-snapshot-entry-of-system-step
     memberp-snapshot-id-of-system-step)
    :do-not-induct t)))



(defthm completed-snapshot-p-of-run-imp
  (implies
   (and
    (good-state-p st)
    (legal-input-sequencep st inputs)
    (memberp i (proc-ids st))
    (completed-snapshot-p
     sid (g i (procs st))))
   (completed-snapshot-p
    sid
    (g i (procs (run-imp st inputs)))))
  :hints
  (("Goal"
    :induct (run-imp st inputs)
    :in-theory
    (disable
     good-state-p
     completed-snapshot-p
     system-step))))



(defthm completed-snapshot-entry-of-run-imp
  (implies
   (and
    (good-state-p st)
    (legal-input-sequencep st inputs)
    (memberp i (proc-ids st))
    (completed-snapshot-p
     sid (g i (procs st))))
   (equal
    (snapshot-entry
     sid
     (g i (procs (run-imp st inputs))))
    (snapshot-entry
     sid
     (g i (procs st)))))
  :hints
  (("Goal"
    :induct (run-imp st inputs)
    :in-theory
    (disable
     good-state-p
     completed-snapshot-p
     system-step))))
