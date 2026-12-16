(in-package "ACL2")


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
      (run-spec spec-st spec-before-cut-inputs)))))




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


(defun same-nbrs-from-p (ids procs1 procs2)
  (if (endp ids)
      t
    (and
     (equal (nbrs-from (g (first ids) procs1))
            (nbrs-from (g (first ids) procs2)))
     (same-nbrs-from-p
      (rest ids) procs1 procs2))))



;; We have defined the required invariants in terms of imp and spec
;; Now our target is to prove that,
;; IF, channel correspondence (imp-st, before-st)
;;     and imp-spec-equivalence (spec-st, before-st) 
;; then, channel correspondence (spec-st, imp-st)

;; We will start at lowest level predicate then gradually
;; lift them towards state-level predicates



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
    m imp-st spec-st)))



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
      (run-spec spec-st spec-before-cut-inputs)))))


;; channel correspondence is done, we now need the local-state
;; correspondence. our exising local-state-snapshot-invariant-p
;; can be used directly. We dont need to define new predicates.
;;
;; The proof is similar,
;; First we prove that,
;;       If local-state-correspondence (imp-st, before-st)
;;          imp-spec-equivalence (before-st, spec-st)
;;       then, local-state-correspondence (imp-st, spec-st)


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
      (run-spec spec-st spec-before-cut-inputs)))))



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

(defthm completed-snapshot-p-at-checkpoint-end
  (implies
   (and (checkpoint-start-end-segment-p imp-st input-seg)
        (memberp i (proc-ids imp-st)))
   (let ((m       (checkpoint-segment-meta imp-st input-seg))
         (imp-end (run-imp imp-st input-seg)))
     (completed-snapshot-p (cm-sid m)
                           (g i (procs imp-end))))))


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
    spec-st)))

;; local-state correspondence is done, now channel correspondence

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
    (run-imp imp-st inputs)))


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
     spec-st))))




;; Okay, we have proved correspondence is preserved with spec-st
;; and imp if run with inputs.

;; So, the local-state and channel messages in the spec
;; run with inputs collected during the checkpoint segment
;; matches with snapshot entry in the implementation.

;; Now, the target will be to match spec's local state with the
;; local state a implementation process recovers to and spec
;; channel msg with channel contents of implementation state
;; eventually. 

;; First, what happens in a recovery.
;; On a recovery input (or a first recovery msg), a process takes the
;; latest snapshot entry and uses replay-channel-snapshots,
;; where, local state is updated for each incoming channel, then in neighbour order.

;; In this implementation side,
;;   a process upon receiving recorver input runs,
;;        replay-channel-snapshots(local-state channel-snaps nbrs-from)
;;        for each nbr, replay-msgs-on-channel (local-state msgs j)


(defun replay-msgs-on-channel (local-state msgs j)
  (cond ((endp msgs)
         local-state)

        ;; Match spec-step-rcv behavior:
        ;; if the receive finds no message, local state is unchanged.
        ((not (first msgs))
         (replay-msgs-on-channel
          local-state
          (rest msgs)
          j))

        (t
         (replay-msgs-on-channel
          (update-local-state-rcv local-state (first msgs) j)
          (rest msgs)
          j))))


(defun replay-channel-snapshots (local-state channel-snaps nbrs-from)
  (cond ((endp nbrs-from)
         local-state)
        (t
         (let* ((ch          (first nbrs-from))
                (msgs        (g ch channel-snaps))
                (local-state (replay-msgs-on-channel local-state msgs ch)))
           (replay-channel-snapshots local-state
                                     channel-snaps
                                     (rest nbrs-from))))))


;;
;; I put the definitions here again for clarity.


;; put the receive inputs in neighbour order for each process
;; (which basically laids out the receive inputs in same
;; order as the update state function is run by the
;; replay-channel-snapshots funtion)

(defun replay-inputs-for-one-proc (i nbrs-from-i cm-meta)
  ;; Collect buffered receive inputs for process i, in nbrs-from order.
  (if (endp nbrs-from-i)
      nil
    (append (cm-after-cut-receives-get cm-meta i (first nbrs-from-i))
            (replay-inputs-for-one-proc i
                                        (rest nbrs-from-i)
                                        cm-meta))))

;; put aall receive inputs in process id order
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

;; Following predicates recognizes, that the inputs stored in meta data
;; for each neighbour for each process are indeed receive inputs for
;; each neighbour of each process.

(defun receive-inputs-for-channel-p (inputs i j)
  (if (endp inputs)
      t
    (let ((input (first inputs)))
      (and (equal (ttype input) :receive)
           (equal (pid input) i)
           (equal (sender input) j)
           (receive-inputs-for-channel-p (rest inputs) i j)))))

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











;; We prove that, local-state of proc i of spec with inputs
;; gathered by  (replay-inputs-from-cut-meta st cm-meta)
;; matches the local state returned by replay-channel-snapshots
;; with suitable hypotheses'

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
       snap-local-state channel-snaps nbrs)))))


;; The following function recognizes the step when an input
;; causes a process to take first recovery which causes the
;; process to invoke the replay-channel-snapshots to get
;; a local state to which it recovers to.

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



;; We prove that local state of the implementation state
;; after such an input will match the spec state if run
;; with replay-inputs-from-cut-meta under suitable
;; hypotheses.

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
                       (replay-inputs-from-cut-meta imp-st cm-meta)))))))))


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
;;

(defun one-process-replay-input-count-consistent-p
    (i nbrs-from channel-snaps cm-meta)
  (if (endp nbrs-from)
      t
    (and
     (equal
      (len (g (first nbrs-from) channel-snaps))
      (len (cm-after-cut-receives-get
            cm-meta i (first nbrs-from))))

     (one-process-replay-input-count-consistent-p
      i (rest nbrs-from) channel-snaps cm-meta))))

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
      spec-st))))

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
      spec-at-cut))))


;; Okay, we have proved after the checkpoint completes, the imp-st
;; the spec-st run with before-cut inputs , the one-process-snapshot-spec
;; predicate is true.
;; Now, we need to prove that this will remain true if the implementation
;; is run with some arbitrary non recovery inputs.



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
        spec-at-cut)))))




;; Okay, we have proved one predicate of the three original target.
;; We have left all-process-receive-inputs-for-channels-p &
;; all-PROCESS-REPLAY-INPUT-COUNT-CONSISTENT-P


;; We will first prove all-process-receive-inputs-for-channels-p is
;; true for the meta data obtained after checkpoint completion

;; We will start with process level predicate and then later lift


;; We have all process predicate is true for the meta returned after
;; checkpoint completion. Not really for completion but for arbitrary
;; id and processe. So we can instantiate it when we need

(defthm all-process-receive-inputs-for-channels-p-of-checkpoint-segment-meta
  (all-process-receive-inputs-for-channels-p
   ids ps (checkpoint-segment-meta st input-seg)))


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
        i (nbrs-from p) (snapshot-channel-snapshots entry) m)))))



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
;; local state as it does when the spec replays the checkpoint's receives gathered
;; with replay-inputs-from-cut-meta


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
                       (replay-inputs-from-cut-meta imp-next m)))))))))



;; We have proved the local state part. Now we target the channel part.
;; We have already proved, 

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
      nil))))
