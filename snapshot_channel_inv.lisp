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

(include-book "local_swap")

;; Our goal is to prove that the messages stored in each snapshot
;; match the normal messages in the corresponding before-cut channel.
;; We therefore prove an invariant of the following form:
;;
;;   normal messages in the before-cut channel
;;     = append(recorded messages, messages still to be recorded).
;;
;; When checkpoint collection is complete, no messages remain to be
;; recorded, so the invariant gives the desired correspondence.
;; 

;; INCOMING-NBR is the source of the channel, and I is its
;; destination.  Thus, the channel direction is:
;;
;;                    INCOMING-NBR -> I


;; Recognize a marker for TARGET-SID.
(defun target-marker-msg-p
    (target-sid msg)
  (and
   (equal (msg-type msg) :marker)
   (equal (sid msg) target-sid)))


;; Return the raw channel prefix strictly preceding the target
;; marker.  If the target marker is absent, return the entire
;; channel.
(defun channel-before-target-marker
    (target-sid channel)
  (declare
   (xargs :measure (acl2-count channel)))
  (if (endp channel)
      nil
    (let ((msg (first channel)))
      (if (target-marker-msg-p target-sid msg)
          nil
        (cons
         msg
         (channel-before-target-marker
          target-sid
          (rest channel)))))))


;; Return the normal messages preceding the target marker.
;; Protocol messages in the prefix are removed.
(defun normal-msgs-before-target-marker
    (target-sid channel)
  (project-channel-msgs-to-spec
   (channel-before-target-marker
    target-sid
    channel)))


;; Return the normal-message projection of the incoming channel
;; from INCOMING-NBR to process I.
(defun normal-channel-msgs
    (incoming-nbr i st)
  (project-channel-msgs-to-spec
   (channel-state
    incoming-nbr
    i
    (channels st))))


;; Return the messages already recorded by process I for its
;; incoming channel from INCOMING-NBR.  Before I takes its cut,
;; the recorded list is empty.
(defun recorded-channel-msgs
    (incoming-nbr i m imp-st)
  (if (cm-cut-not-taken-p m i)
      nil
    (g incoming-nbr
       (snapshot-channel-snapshots
        (snapshot-entry
         (cm-sid m)
         (g i (procs imp-st)))))))


;; Return the normal messages that belong to the channel snapshot
;; but have not yet been recorded by process I.
;;
;; While the channel is open, these are the normal messages before
;; the target marker.  After I receives the marker from INCOMING-NBR,
;; no messages remain to be recorded for this channel.
;; Also, before i has taken its cut, this should return nil

(defun remaining-before-cut-channel-msgs
    (incoming-nbr i m imp-st)
  (if (or
       (cm-cut-not-taken-p m i)
       (memberp
        incoming-nbr
        (cm-waiting-marker-for m i)))
      (normal-msgs-before-target-marker
       (cm-sid m)
       (channel-state
        incoming-nbr
        i
        (channels imp-st)))
    nil))


;; The normal messages in the before-cut channel consist of the
;; messages already recorded by I followed by the messages that
;; remain to be recorded.
(defun one-channel-snapshot-invariant-p
    (incoming-nbr i m imp-st before-cut-st)
  (equal
   (normal-channel-msgs
    incoming-nbr
    i
    before-cut-st)

   (append
    (recorded-channel-msgs
     incoming-nbr
     i
     m
     imp-st)

    (remaining-before-cut-channel-msgs
     incoming-nbr
     i
     m
     imp-st))))


;; Check the channel invariant for every incoming neighbor in
;; INCOMING-NBRS.
(defun incoming-channels-snapshot-invariant-p
    (incoming-nbrs i m imp-st before-cut-st)
  (declare
   (xargs :measure (acl2-count incoming-nbrs)))
  (if (endp incoming-nbrs)
      t
    (and
     (one-channel-snapshot-invariant-p
      (first incoming-nbrs)
      i
      m
      imp-st
      before-cut-st)

     (incoming-channels-snapshot-invariant-p
      (rest incoming-nbrs)
      i
      m
      imp-st
      before-cut-st))))


;; Check the channel invariant for every incoming channel of
;; process I.  The local-state invariant is handled separately.
(defun one-process-channel-snapshot-invariant-p
    (i m imp-st before-cut-st)
  (incoming-channels-snapshot-invariant-p
   (nbrs-from
    (g i (procs imp-st)))
   i
   m
   imp-st
   before-cut-st))





;; Return the raw channel prefix through and including the
;; first target marker.
(defun channel-through-target-marker
    (target-sid channel)
  (declare
   (xargs :measure (acl2-count channel)))
  (if (endp channel)
      nil
    (let ((msg (first channel)))
      (if (target-marker-msg-p target-sid msg)
          (list msg)
        (cons
         msg
         (channel-through-target-marker
          target-sid
          (rest channel)))))))


;; While I is pre-cut, relate one incoming channel in the
;; implementation and before-cut states.

;; For a process i, if i has taken cut then there is no comparison
;; If i is pre-cut, then if the incoming-nbr
;; is also pre-cut, then imp-channel and the before-channel is equal
;; if the nbr is post-cut, then before-channel is equal to the
;; imp-channel until and including the target-marker. Any msg
;; sent after the target marker will not be in the before-channel

(defun one-uncut-incoming-channel-agrees-p
    (incoming-nbr i m imp-st before-st)
  (if (cm-cut-not-taken-p m i)
      (let ((imp-channel
             (channel-state
              incoming-nbr
              i
              (channels imp-st)))

            (before-channel
             (channel-state
              incoming-nbr
              i
              (channels before-st))))

        (if (cm-cut-not-taken-p m incoming-nbr)

            ;; Neither endpoint has taken its cut, so both
            ;; executions have the same raw channel.
            (equal
             before-channel
             imp-channel)

          ;; INCOMING-NBR has cut, but I has not.  The before
          ;; execution contains the channel only through the
          ;; target marker.  Post-cut messages may follow the
          ;; marker only in the implementation channel.
          (equal
           before-channel
           (channel-through-target-marker
            (cm-sid m)
            imp-channel))))
    t))


;; Lift the raw-channel relation over every incoming channel
;; of process I.
(defun uncut-incoming-channels-agree-p
    (incoming-nbrs i m imp-st before-st)
  (declare
   (xargs :measure (acl2-count incoming-nbrs)))
  (if (endp incoming-nbrs)
      t
    (and
     (one-uncut-incoming-channel-agrees-p
      (first incoming-nbrs)
      i
      m
      imp-st
      before-st)

     (uncut-incoming-channels-agree-p
      (rest incoming-nbrs)
      i
      m
      imp-st
      before-st))))



;; if i is pre-cut in implementation (and in meta-data m which tracks the implementation),
;; then they should be procs-equivalent-p and checkpoint-control

(defun one-uncut-process-agrees-p
    (i m imp-st before-st)
  (if (cm-cut-not-taken-p m i)
      (and
       ;; Local state and topology.
       (proc-equivalent-p
        (g i (procs imp-st))
        (g i (procs before-st)))

       ;; Counter and snapshot-id list, but not snapshot contents.
       (equal
        (cl-checkpoint-control-view
         (list i)
         (procs imp-st))
        (cl-checkpoint-control-view
         (list i)
         (procs before-st))))
    t))


(defun before-imp-state-agree-aux-p
    (ids m imp-st before-st)
  (declare
   (xargs :measure (acl2-count ids)))
  (if (endp ids)
      t
    (let* ((i
            (first ids))

           (imp-p
            (g i (procs imp-st))))

      (and
       (one-uncut-process-agrees-p
        i m imp-st before-st)

       (uncut-incoming-channels-agree-p
        (nbrs-from imp-p)
        i m imp-st before-st)

       (before-imp-state-agree-aux-p
        (rest ids)
        m imp-st before-st)))))


;; We have to later derive preservation
;; of this invariant
(defun before-imp-state-agree-p
    (m imp-st before-st)
  (and
   (equal
    (proc-ids imp-st)
    (proc-ids before-st))

   (before-imp-state-agree-aux-p
    (proc-ids imp-st)
    m imp-st before-st)))




;; (defun process-open-channels-recording-enabled-p
;;     (i m imp-st)
;;   (let ((waiting
;;          (cm-waiting-marker-for m i)))
;;     (if (consp waiting)
;;         (equal
;;          (snapshot-status
;;           (snapshot-entry
;;            (cm-sid m)
;;            (g i (procs imp-st))))
;;          :checkpointing)
;; 	t)))


;; Following are cut-phase consistency predicate
;; To prove our one step preservation of the
;; main invariant, we need well-formedness of
;; the state w.r.t. to the marker algorithm
;; We have three conditions for now
;; 1. If j is pre-cut, then channel j->i must
;; remain open
;; 2. If marker is in the channel
;;    then j is post-cut and the channel is open
;; 3. There could be atmost one target marker in
;;    the channel

(defun target-channel-not-closed-p
    (j i m)
  (if (cm-cut-not-taken-p m i)
      t
    (memberp
     j
     (cm-waiting-marker-for m i))))


(defun at-most-one-target-marker-p (target-sid channel)
  (if (endp channel)
      t
    (if (target-marker-msg-p target-sid (first channel))
        (not
         (marker-for-sid-in-channel-p
          target-sid (rest channel)))
      (at-most-one-target-marker-p
       target-sid (rest channel)))))


(defun one-channel-cut-phase-consistent-p (j i m imp-st)
  (let* ((target-sid
          (cm-sid m))
         (channel
          (channel-state j i (channels imp-st)))
         (j-pre-cut-p
          (cm-cut-not-taken-p m j))
         (channel-open-p
          (target-channel-not-closed-p j i m))
         (marker-present-p
          (marker-for-sid-in-channel-p target-sid channel)))
    (and
     (at-most-one-target-marker-p target-sid channel)

     (implies
      j-pre-cut-p
      channel-open-p)

     (equal
      marker-present-p
      (and (not j-pre-cut-p)
           channel-open-p)))))


;; (defun one-channel-cut-phase-consistent-p
;;     (j i m imp-st)
;;   (let* ((j-pre-cut-p
;;           (cm-cut-not-taken-p m j))

;;          (channel-open-p
;;           (target-channel-not-closed-p
;;            j
;;            i
;;            m))

;;          (marker-present-p
;;           (marker-for-sid-in-channel-p
;;            (cm-sid m)
;;            (channel-state
;;             j
;;             i
;;             (channels imp-st)))))

;;     (and
;;      ;; I cannot close j -> i before J sends its marker.
;;      (implies
;;       j-pre-cut-p
;;       channel-open-p)

;;      ;; The marker is in transit exactly after J cuts and
;;      ;; before I closes this channel.
;;      (equal
;;       marker-present-p
;;       (and
;;        (not j-pre-cut-p)
;;        channel-open-p)))))


;; Reconstruct the execution containing exactly the inputs that
;; have been classified as before-cut in M.
(defun before-cut-state-from-meta
    (imp-st-start m)
  (run-imp
   imp-st-start
   (cm-before-cut-input-sequence m)))





;; No implementation transition changes the outgoing-neighbor
;; topology of any process.
(defthm nbrs-to-of-system-step
  (equal
   (nbrs-to
    (g i
       (procs
        (system-step st input))))

   (nbrs-to
    (g i
       (procs st))))

  :hints
  (("Goal"
    :cases
    ((equal i (pid input))))))


(defthm nbrs-to-of-run-imp
  (equal
   (nbrs-to
    (g i
       (procs
        (run-imp st inputs))))

   (nbrs-to
    (g i
       (procs st))))

  :hints
  (("Goal"
    :induct
    (run-imp st inputs))))

;; History-based one-step preservation of the channel-snapshot
;; invariant for the incoming channel INCOMING-NBR -> I.

;;This lemma is needed to derive, if one process belongs to cut-not-taken-list
;; and the other does not, then they are not equal

(defthm memberp-and-not-memberp-implies-not-equal
  (implies
   (and
    (memberp k xs)
    (not
     (memberp j xs)))
   (not
    (equal k j)))

  :rule-classes
  ((:rewrite
    :match-free :all)))


;; channel between j-> i is unchanged by send-compute-message
;; on process k if k is different than j. As msg is appended to
;; all channels from k-> outgoing nbrs, so channels in j->i is
;; unchanged even if i belongs to outgoing nbrs
(defthm channel-state-of-send-compute-message-different-source
  (implies
   (not
    (equal k j))

   (equal
    (channel-state
     j
     i
     (send-compute-message
      local-state
      k
      nbrs
      channels))

    (channel-state
     j
     i
     channels)))

  :hints
  (("Goal"
    :induct
    (send-compute-message
     local-state
     k
     nbrs
     channels))))


;; A normal computation by K does not change the normal-message
;; prefix of channel J -> I preceding TARGET-SID's marker.
;;
;; If K differs from J, the channel is unchanged.  If K equals J,
;; any new messages are appended after the marker already present
;; on J -> I.


;; Appending a message cannot remove a target marker that is
;; already present in the channel.
(defthm marker-for-sid-in-channel-p-of-snoc-when-present
  (implies
   (marker-for-sid-in-channel-p
    target-sid
    channel)

   (marker-for-sid-in-channel-p
    target-sid
    (snoc channel msg))))


  ;; If the target marker is already present, appending a message
;; cannot change the channel prefix preceding that marker.
(local
  (defthm channel-before-target-marker-of-snoc-when-marker-present
    (implies
     (marker-for-sid-in-channel-p
      target-sid
      channel)
  
     (equal
      (channel-before-target-marker
       target-sid
       (snoc channel msg))
  
      (channel-before-target-marker
       target-sid
       channel)))))


(local
  (defthm normal-msgs-before-target-marker-of-snoc-when-marker-present
    (implies
     (marker-for-sid-in-channel-p
      target-sid
      channel)
  
     (equal
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (snoc channel msg)))
  
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        channel))))))


(local
  (defthm
    normal-msgs-before-target-marker-of-send-compute-message
  
    (implies
     (and
      (not
       (equal i k))
  
      (marker-for-sid-in-channel-p
       target-sid
       (channel-state
        j
        i
        channels)))
  
     (equal
  
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (channel-state
         j
         i
         (send-compute-message
          local-state
          k
          nbrs
          channels))))
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (channel-state
         j
         i
         channels)))))
  
    :hints
    (("Goal"
      :cases
      ((equal j k))))))




;; A normal computation cannot introduce a target marker.
;; Therefore, if the target marker is absent before the send,
;; CHANNEL-BEFORE-TARGET-MARKER returns the entire channel after
;; the send.

;; Appending a compute message preserves whether the target
;; marker is present in the channel.
(defthm
  marker-for-sid-in-channel-p-of-snoc-create-compute-message

  (equal
   (marker-for-sid-in-channel-p
    target-sid
    (snoc
     channel
     (create-compute-message
      local-state
      nbr)))

   (marker-for-sid-in-channel-p
    target-sid
    channel)))

(local
  (defthm
    normal-projection-of-channel-before-target-marker-after-send-when-absent
  
    (implies
     (and
      (equal
       (ttype input)
       :normal)
  
      (not
       (marker-for-sid-in-channel-p
        target-sid
        (channel-state
         j
         i
         channels))))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (channel-state
         j
         i
         (send-compute-message
          local-state
          (pid input)
          nbrs
          channels))))
  
      (project-channel-msgs-to-spec
       (channel-state
        j
        i
        (send-compute-message
         local-state
         (pid input)
         nbrs
         channels)))))
  
    :hints
    (("Goal"
      :cases
      ((equal j (pid input)))))))



(local
  (defthm
    project-channel-before-target-marker-when-marker-not-present
  
    (implies
     (not
      (marker-for-sid-in-channel-p
       target-sid
       channel))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        channel))
  
      (project-channel-msgs-to-spec
       channel)))))


;; If two executions agree on K's local state and outgoing
;; topology, and the projected contents of J -> I are equal,
;; then K's normal computation preserves that equality.


(defun matching-send-compute-message-induct
    (local-state k nbrs channels-1 channels-2)
  (declare (irrelevant k channels-1 channels-2))
  (if (endp nbrs)
      t
    (let ((dst
           (first nbrs)))
      (if (message-to-send?
           local-state
           dst)

          ;; Send branch: update both channel tables.
          (let* ((msg
                  (create-compute-message
                   local-state
                   dst))

                 (channels-1-next
                  (>channel
                   k dst
                   (snoc
                    (channel-state k dst channels-1)
                    msg)
                   channels-1))

                 (channels-2-next
                  (>channel
                   k dst
                   (snoc
                    (channel-state k dst channels-2)
                    msg)
                   channels-2)))

            (matching-send-compute-message-induct
             local-state
             k
             (rest nbrs)
             channels-1-next
             channels-2-next))

        ;; No-send branch: leave both channel tables unchanged.
        (matching-send-compute-message-induct
         local-state
         k
         (rest nbrs)
         channels-1
         channels-2)))))



;; Appending a normal message appends that message to the
;; normal-message projection.
(local
  (defthm project-channel-msgs-to-spec-of-snoc-normal
    (implies
     (equal (msg-type msg) :normal)
     (equal
      (project-channel-msgs-to-spec
       (snoc channel msg))
      (snoc
       (project-channel-msgs-to-spec channel)
       msg)))
    :hints
    (("Goal"
      :induct (snoc channel msg)))))


;; Appending a protocol message does not change the
;; normal-message projection.
(local
  (defthm project-channel-msgs-to-spec-of-snoc-non-normal
    (implies
     (not (equal (msg-type msg) :normal))
     (equal
      (project-channel-msgs-to-spec
       (snoc channel msg))
      (project-channel-msgs-to-spec channel)))
    :hints
    (("Goal"
      :induct (snoc channel msg)))))


(local
  (defthm
    project-channel-msgs-to-spec-of-matching-send-compute-message-same-data
  
    (implies
     (equal
      (project-channel-msgs-to-spec
       (channel-state j i channels-1))
  
      (project-channel-msgs-to-spec
       (channel-state j i channels-2)))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-state
        j i
        (send-compute-message
         local-state
         k
         nbrs
         channels-1)))
  
      (project-channel-msgs-to-spec
       (channel-state
        j i
        (send-compute-message
         local-state
         k
         nbrs
         channels-2)))))
  
    ;; Rewrite the complete equality proposition to T instead of
    ;; rewriting one projected channel expression into the other.
    :rule-classes
    ((:rewrite
      :corollary
      (implies
       (equal
        (project-channel-msgs-to-spec
         (channel-state j i channels-1))
  
        (project-channel-msgs-to-spec
         (channel-state j i channels-2)))
  
       (iff
        (equal
         (project-channel-msgs-to-spec
          (channel-state
           j i
           (send-compute-message
            local-state
            k
            nbrs
            channels-1)))
  
         (project-channel-msgs-to-spec
          (channel-state
           j i
           (send-compute-message
            local-state
            k
            nbrs
            channels-2))))
        t))))
  
    :hints
    (("Goal"
      :induct
      (matching-send-compute-message-induct
       local-state
       k
       nbrs
       channels-1
       channels-2)))))


;; Extract local-state agreement for any process K that occurs in
;; IDS and has not yet taken its cut.
;; needed to apply send-compute-msg preservation of channel equality

(defthm local-state-equal-of-uncut-process
  (implies
   (and
    (before-imp-state-agree-aux-p
     ids
     m
     imp-st
     before-st)

    (memberp k ids)

    (cm-cut-not-taken-p m k))

   (equal
    (local-state
     (g k (procs imp-st)))

    (local-state
     (g k (procs before-st))))))

;;We also need incoming-nbr is a member of process-ds




;; Lastly, we need equal nbrs-to for both states
;; which can be dervied from
;; A process that has not taken its cut has the same outgoing
;; neighbor list in the implementation and before-cut states.
(defthm nbrs-to-equal-of-uncut-process
  (implies
   (and
    (before-imp-state-agree-aux-p
     ids
     m
     imp-st
     before-st)

    (memberp k ids)

    (cm-cut-not-taken-p m k))

   (equal
    (nbrs-to
     (g k (procs imp-st)))

    (nbrs-to
     (g k (procs before-st))))))


;; Now we get a subgoal which says, if B = R++C, there B is normal projection
;; of channel j->i in before-st, R is recorded msg in snapshot and
;; C is normal projection of  channel j->i in imp-st, then if R is
;; unchanged then B' = R ++ C' where ' denotes one application of
;; send-compute-msg.

;; Appending a message after an existing prefix is equivalent to
;; appending the message to the suffix.
(local
  (defthm snoc-of-append
    (equal
     (snoc (append prefix channel) msg)
     (append prefix
             (snoc channel msg)))
    :hints
    (("Goal"
      :induct (append prefix channel)))))


;; One matching normal-message channel update preserves the fixed
;; PREFIX relation between the selected channel projections.
(local
  (defthm projected-channel-prefix-relation-of-matching-send-update
    (implies
     (and
      (equal (msg-type msg) :normal)
  
      (equal
       (project-channel-msgs-to-spec
        (channel-state j i channels-1))
  
       (append
        prefix
        (project-channel-msgs-to-spec
         (channel-state j i channels-2)))))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-state
        j
        i
        (>channel
         k
         dst
         (snoc
          (channel-state k dst channels-1)
          msg)
         channels-1)))
  
      (append
       prefix
       (project-channel-msgs-to-spec
        (channel-state
         j
         i
         (>channel
          k
          dst
          (snoc
           (channel-state k dst channels-2)
           msg)
          channels-2))))))
  
    :hints
    (("Goal"
      :cases
      ((equal j k)
       (equal i dst))))))


;; Applying the same SEND-COMPUTE-MESSAGE traversal preserves the
;; fixed PREFIX relation between the selected channel projections.
(local
  (defthm
    project-channel-msgs-to-spec-of-matching-send-compute-message-with-prefix
  
    (implies
     (equal
      (project-channel-msgs-to-spec
       (channel-state j i channels-1))
  
      (append
       prefix
       (project-channel-msgs-to-spec
        (channel-state j i channels-2))))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-state
        j
        i
        (send-compute-message
         local-state
         k
         nbrs
         channels-1)))
  
      (append
       prefix
       (project-channel-msgs-to-spec
        (channel-state
         j
         i
         (send-compute-message
          local-state
          k
          nbrs
          channels-2))))))
  
    ;; Use the equality as a complete proposition instead of using
    ;; it as a substitution rule between its two sides.
    :rule-classes
    ((:rewrite
      :corollary
      (implies
       (equal
        (project-channel-msgs-to-spec
         (channel-state j i channels-1))
  
        (append
         prefix
         (project-channel-msgs-to-spec
          (channel-state j i channels-2))))
  
       (iff
        (equal
         (project-channel-msgs-to-spec
          (channel-state
           j
           i
           (send-compute-message
            local-state
            k
            nbrs
            channels-1)))
  
         (append
          prefix
          (project-channel-msgs-to-spec
           (channel-state
            j
            i
            (send-compute-message
             local-state
             k
             nbrs
             channels-2)))))
        t))))
  
    :hints
    (("Goal"
      :induct
      (matching-send-compute-message-induct
       local-state
       k
       nbrs
       channels-1
       channels-2)))))


;; We get another subgoal at receive input if the channel-head
;; is a recovery msg which is impossible at recovery-free-state

(defthm recovery-free-state-p-implies-get-msg-not-recovery
  (implies
   (and
    (recovery-free-state-p st)

    (memberp incoming-nbr
             (proc-ids st))

    (memberp i
             (proc-ids st))

    (consp
     (channel-state
      incoming-nbr
      i
      (channels st))))

   (not
    (equal
     (msg-type
      (get-msg-from-channel
       incoming-nbr
       i
       (channels st)))
     :recovery)))

  :hints
  (("Goal"
    :use
    ((:instance
      no-recovery-msgs-in-channels-p-implies-get-msg-not-recovery

      (srcs
       (proc-ids st))

      (dsts
       (proc-ids st))

      (channels
       (channels st))

      (src
       incoming-nbr)

      (dst
       i))))))

;; We get another contradictory subgoal.
;; If GET-MSG-FROM-CHANNEL returns a recovery message, then the
;; underlying channel must be nonempty.
(defthm msg-type-of-get-msg-recovery-implies-channel-consp
  (implies
   (equal
    (msg-type
     (get-msg-from-channel
      src
      dst
      channels))
    :recovery)

   (consp
    (channel-state
     src
     dst
     channels))))


;; If CURRENT-ST and START-ST have the same process IDs, then
;; membership in CURRENT-ST's process IDs is preserved in every
;; execution starting from START-ST.
(defthm memberp-proc-ids-of-run-imp-from-equal-proc-ids
  (implies
   (and
    (equal
     (proc-ids current-st)
     (proc-ids start-st))

    (memberp k
             (proc-ids current-st)))

   (memberp
    k
    (proc-ids
     (run-imp start-st inputs)))))


(defthm get-msg-of-before-run-not-recovery
  (implies
   (and
    ;; Current-state topology is well formed.
    (good-state-p imp-st-cur)

    ;; The reconstructed execution is recovery-free.
    (recovery-free-state-p
     (run-imp imp-st-start inputs))

    ;; RUN-IMP starts with the same process-ID set.
    (equal
     (proc-ids imp-st-cur)
     (proc-ids imp-st-start))

    ;; RECEIVER and SENDER form a valid incoming channel in
    ;; the current state.
    (memberp receiver
             (proc-ids imp-st-cur))

    (memberp sender
             (nbrs-from
              (g receiver
                 (procs imp-st-cur)))))

   (not
    (equal
     (msg-type
      (get-msg-from-channel
       sender
       receiver
       (channels
        (run-imp imp-st-start inputs))))
     :recovery)))

  :hints
  (("Goal"
    :cases
    ((consp
      (channel-state
       sender
       receiver
       (channels
        (run-imp imp-st-start inputs)))))
    :use
    ((:instance
      incoming-nbr-memberp-proc-ids-when-good-state-p
      (st imp-st-cur)
      (i receiver)
      (incoming-nbr sender))

     (:instance
      recovery-free-state-p-implies-get-msg-not-recovery
      (st
       (run-imp imp-st-start inputs))
      (incoming-nbr sender)
      (i receiver))))))




;; We get a subgoal requiring lemma saying, if the channel head is
;; not normal, then removing it and then sending to outgoing channels
;; preseves normal projection

;; Sending a non-normal message on every outgoing channel does
;; not change any normal-message channel projection.
(local
  (defthm project-channel-of-send-msg-all-when-msg-non-normal
    (implies
     (not
      (equal (msg-type msg)
             :normal))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-state
        j
        i
        (send-msg-all-outgoing-channels
         msg
         send-src
         nbrs
         channels)))
  
      (project-channel-msgs-to-spec
       (channel-state
        j
        i
        channels))))))


;; Removing a non-normal channel head does not change the
;; normal-message projection of any channel.
(local
  (defthm project-channel-of-remove-message-when-head-non-normal
    (implies
     (not
      (equal
       (msg-type
        (get-msg-from-channel
         src
         dst
         channels))
       :normal))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-state
        j
        i
        (remove-message-from-channel
         src
         dst
         channels)))
  
      (project-channel-msgs-to-spec
       (channel-state
        j
        i
        channels))))))


;; Consequently, receiving and removing a marker and then
;; forwarding it on every outgoing channel preserves every
;; normal-message channel projection.
(local
  (defthm project-channel-of-remove-then-send-marker
    (implies
     (equal
      (msg-type
       (get-msg-from-channel
        src
        receiver
        channels))
      :marker)
  
     (equal
      (project-channel-msgs-to-spec
       (channel-state
        j
        i
        (send-msg-all-outgoing-channels
         (get-msg-from-channel
          src
          receiver
          channels)
         receiver
         nbrs
         (remove-message-from-channel
          src
          receiver
          channels))))
  
      (project-channel-msgs-to-spec
       (channel-state
        j
        i
        channels))))))




;; Removing a message from SRC -> RECEIVER does not affect any
;; channel with a different destination.
(defthm channel-state-of-remove-message-when-destination-different
  (implies
   (not (equal target-dst receiver))

   (equal
    (channel-state
     target-src
     target-dst
     (remove-message-from-channel
      src
      receiver
      channels))

    (channel-state
     target-src
     target-dst
     channels))))

  
;;;; Sending from SEND-SRC cannot affect a channel whose source is
;; TARGET-SRC when the two sources differ.
(defthm channel-state-of-send-msg-all-when-source-different
  (implies
   (not (equal target-src send-src))

   (equal
    (channel-state
     target-src
     target-dst
     (send-msg-all-outgoing-channels
      msg
      send-src
      nbrs
      channels))

    (channel-state
     target-src
     target-dst
     channels))))



;; Appending a non-normal message does not change the normal
;; messages preceding the target marker.
(local
  (defthm normal-msgs-before-target-marker-of-snoc-non-normal
    (implies
     (not
      (equal (msg-type msg)
             :normal))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (snoc channel msg)))
  
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        channel))))
  
    :hints
    (("Goal"
      :induct
      (channel-before-target-marker
       target-sid
       channel)))))


;; Consequently, broadcasting a non-normal message does not
;; change the normal messages preceding a target marker on any
;; channel.
(local
  (defthm normal-msgs-before-target-marker-of-send-msg-all-non-normal
    (implies
     (not
      (equal (msg-type msg)
             :normal))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (channel-state
         j
         i
         (send-msg-all-outgoing-channels
          msg
          send-src
          nbrs
          channels))))
  
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (channel-state
         j
         i
         channels)))))
  
    :hints
    (("Goal"
      :induct
      (send-msg-all-outgoing-channels
       msg
       send-src
       nbrs
       channels)))))



;; now our subgoals turn into the cases, where the input is
;; applied to the process id i.


;; SEND-COMPUTE-MESSAGE preserves the normal-message prefix before
;; an already-present target marker.  No source inequality is needed.
(local
  (defthm
    normal-msgs-before-target-marker-of-send-compute-message-when-marker-present
  
    (implies
     (marker-for-sid-in-channel-p
      target-sid
      (channel-state
       j i channels))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (channel-state
         j
         i
         (send-compute-message
          local-state
          k
          nbrs
          channels))))
  
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (channel-state
         j
         i
         channels)))))
  
    :hints
    (("Goal"
      :induct
      (send-compute-message
       local-state
       k
       nbrs
       channels)))))


;; On a nonempty channel, GET-MSG-FROM-CHANNEL returns exactly
;; the first message of that channel.
(defthm get-msg-from-channel-when-channel-consp
  (implies
   (consp
    (channel-state
     src
     dst
     channels))

   (equal
    (get-msg-from-channel
     src
     dst
     channels)

    (first
     (channel-state
      src
      dst
      channels)))))


;; We now get a contradictory subgoal where process i pre-cut
;; incoming nbr is post-cut, and channel head of imp-st is the target marker
;; but the channel-head of the before-cut is empty which is impossible
;; because the target marker should also be presernt in the before-st
;; therefore it can not be empty.

;; We will extract the required facts from our invariant before-im-st-agree-aux-p

;; First, we extract the facts from uncut-incoming-channels

;; If both I and INCOMING-NBR are in the pre-cut region,
;; the two executions contain the same raw incoming channel.
(defthm
  one-uncut-incoming-channel-agrees-p-implies-channel-equal

  (implies
   (and
    (one-uncut-incoming-channel-agrees-p
     incoming-nbr
     i
     m
     imp-st
     before-st)

    (memberp i
             (cm-cut-not-taken m))

    (memberp incoming-nbr
             (cm-cut-not-taken m)))

   (equal
    (channel-state
     incoming-nbr
     i
     (channels before-st))

    (channel-state
     incoming-nbr
     i
     (channels imp-st)))))

;; If I is pre-cut but INCOMING-NBR is post-cut, the before-cut
;; execution contains the implementation channel only through
;; the target marker.
(defthm
  one-uncut-incoming-channel-agrees-p-implies-channel-through-marker

  (implies
   (and
    (one-uncut-incoming-channel-agrees-p
     incoming-nbr
     i
     m
     imp-st
     before-st)

    (memberp i
             (cm-cut-not-taken m))

    (not
     (memberp incoming-nbr
              (cm-cut-not-taken m))))

   (equal
    (channel-state
     incoming-nbr
     i
     (channels before-st))

    (channel-through-target-marker
     (cm-sid m)
     (channel-state
      incoming-nbr
      i
      (channels imp-st))))))

;; Taking the prefix through the target marker does not change
;; the head of a nonempty channel.
(defthm first-of-channel-through-target-marker
  (implies
   (consp channel)
   (equal
    (first
     (channel-through-target-marker
      target-sid
      channel))
    (first channel))))


;; Extract the incoming-channel agreement for one neighbor.
(defthm uncut-incoming-channels-agree-p-implies-member
  (implies
   (and
    (uncut-incoming-channels-agree-p
     incoming-nbrs
     i
     m
     imp-st
     before-st)

    (memberp incoming-nbr incoming-nbrs))

   (one-uncut-incoming-channel-agrees-p
    incoming-nbr
    i
    m
    imp-st
    before-st)))

;; Extract the incoming-channel relation for process I from the
;; complete before/implementation state-agreement relation.
(defthm before-imp-state-agree-aux-p-implies-one-incoming-channel
  (implies
   (and
    (before-imp-state-agree-aux-p
     ids
     m
     imp-st
     before-st)

    (memberp i ids)

    (memberp
     incoming-nbr
     (nbrs-from
      (g i (procs imp-st)))))

   (one-uncut-incoming-channel-agrees-p
    incoming-nbr
    i
    m
    imp-st
    before-st))

  :hints
  (("Goal"
    :in-theory (disable one-uncut-incoming-channel-agrees-p))))







;; Lift the through-marker channel relation from the extracted
;; one-channel agreement.
(defthm
  before-imp-state-agree-aux-p-implies-channel-through-marker

  (implies
   (and
    (before-imp-state-agree-aux-p
     ids
     m
     imp-st
     before-st)

    (memberp i ids)

    (memberp
     incoming-nbr
     (nbrs-from
      (g i (procs imp-st))))

    (memberp i
             (cm-cut-not-taken m))

    (not
     (memberp incoming-nbr
              (cm-cut-not-taken m))))

   (equal
    (channel-state
     incoming-nbr
     i
     (channels before-st))

    (channel-through-target-marker
     (cm-sid m)
     (channel-state
      incoming-nbr
      i
      (channels imp-st)))))

  :hints
  (("Goal"
    :use
    ((:instance
      before-imp-state-agree-aux-p-implies-one-incoming-channel
      (ids ids)
      (m m)
      (imp-st imp-st)
      (before-st before-st)
      (i i)
      (incoming-nbr incoming-nbr))

     (:instance
      one-uncut-incoming-channel-agrees-p-implies-channel-through-marker
      (incoming-nbr incoming-nbr)
      (i i)
      (m m)
      (imp-st imp-st)
      (before-st before-st))))))


;; A nonempty channel remains nonempty after taking its prefix
;; through the target marker.
(defthm consp-of-channel-through-target-marker
  (implies
   (consp channel)
   (consp
    (channel-through-target-marker
     target-sid
     channel))))



;; When I is pre-cut, the message at the head of an incoming
;; channel agrees between the before-cut and implementation
;; states.  This holds whether INCOMING-NBR is pre-cut or
;; post-cut.
(defthm
  get-msg-from-before-state-equal-implementation-channel-head-when-i-uncut

  (implies
   (and
    (before-imp-state-agree-aux-p
     ids
     m
     imp-st
     before-st)

    (memberp i ids)

    (memberp
     incoming-nbr
     (nbrs-from
      (g i (procs imp-st))))

    (memberp i
             (cm-cut-not-taken m))

    (consp
     (channel-state
      incoming-nbr
      i
      (channels imp-st))))

   (equal
    (get-msg-from-channel
     incoming-nbr
     i
     (channels before-st))

    (first
     (channel-state
      incoming-nbr
      i
      (channels imp-st)))))

  :hints
  (("Goal"
    :cases
    ((memberp incoming-nbr
              (cm-cut-not-taken m)))

    :use
    ((:instance
      before-imp-state-agree-aux-p-implies-one-incoming-channel
      (ids ids)
      (m m)
      (imp-st imp-st)
      (before-st before-st)
      (i i)
      (incoming-nbr incoming-nbr))

     (:instance
      one-uncut-incoming-channel-agrees-p-implies-channel-equal
      (incoming-nbr incoming-nbr)
      (i i)
      (m m)
      (imp-st imp-st)
      (before-st before-st))

     (:instance
      one-uncut-incoming-channel-agrees-p-implies-channel-through-marker
      (incoming-nbr incoming-nbr)
      (i i)
      (m m)
      (imp-st imp-st)
      (before-st before-st))

     (:instance
      consp-of-channel-through-target-marker
      (target-sid (cm-sid m))
      (channel
       (channel-state
        incoming-nbr
        i
        (channels imp-st))))

     (:instance
      first-of-channel-through-target-marker
      (target-sid (cm-sid m))
      (channel
       (channel-state
        incoming-nbr
        i
        (channels imp-st))))))))



;; A marker at the implementation-channel head means that the
;; corresponding GET-MSG in the before-cut state is non-NIL.
(defthm
  marker-at-implementation-channel-head-implies-before-get-msg-when-i-uncut

  (implies
   (and
    (before-imp-state-agree-aux-p
     ids
     m
     imp-st
     before-st)

    (memberp i ids)

    (memberp
     incoming-nbr
     (nbrs-from
      (g i (procs imp-st))))

    (memberp i
             (cm-cut-not-taken m))

    (consp
     (channel-state
      incoming-nbr
      i
      (channels imp-st)))

    (equal
     (msg-type
      (first
       (channel-state
        incoming-nbr
        i
        (channels imp-st))))
     :marker))

   (get-msg-from-channel
    incoming-nbr
    i
    (channels before-st)))
   :rule-classes
  ((:rewrite
    :match-free :all))
  :hints
  (("Goal"
    :use
    ((:instance
      get-msg-from-before-state-equal-implementation-channel-head-when-i-uncut
      (ids ids)
      (m m)
      (imp-st imp-st)
      (before-st before-st)
      (i i)
      (incoming-nbr incoming-nbr))))))




;; More contraditory case

;; GOOD-CUT-META-P guarantees that CUT-NOT-TAKEN is duplicate-free.
(defthm
  good-cut-meta-p-implies-uniquep-cut-not-taken

  (implies
   (good-cut-meta-p m)
   (uniquep
    (cm-cut-not-taken m))))


;; The value used as the record argument of S is irrelevant:
;; the outer :CUT-NOT-TAKEN update determines the resulting
;; CUT-NOT-TAKEN list.
(defthm
  good-cut-meta-p-implies-not-memberp-after-cut-removal

  (implies
   (good-cut-meta-p m)

   (not
    (memberp
     i
     (cm-cut-not-taken
      (s :cut-not-taken
         (remove1-equal
          i
          (cm-cut-not-taken m))
         updated-m)))))

  :rule-classes
  ((:rewrite
    :match-free :all)))


;; The channel that delivers the first marker has an empty
;; recorded channel snapshot.
(local
  (defthm
    channel-snapshot-of-update-proc-for-first-marker-msg-sender
  
    (equal
     (g j
        (g :channel-snapshots
           (g sid
              (g :snapshots
                 (update-proc-for-first-marker-msg
                  p
                  sid
                  j)))))
     nil)))


;; Extract duplicate-freedom of a process's incoming-neighbor
;; list from GOOD-STATE-P.
(defthm good-state-p-implies-uniquep-nbrs-from
  (implies
   (and
    (good-state-p st)
    (memberp i
             (proc-ids st)))

   (uniquep
    (nbrs-from
     (g i (procs st))))))



;; We get contradictory subgoals, so we get more facts from our invariant
;; Extract the process-level agreement for one process.
(defthm
  before-imp-state-agree-aux-p-implies-one-uncut-process-agrees-p

  (implies
   (and
    (before-imp-state-agree-aux-p
     ids
     m
     imp-st
     before-st)

    (memberp i ids))

   (one-uncut-process-agrees-p
    i
    m
    imp-st
    before-st)))

;; A pre-cut process has the same snapshot-ID list in the
;; implementation and before-cut states.
(defthm
  snapshot-ids-equal-when-before-imp-state-agree-and-process-uncut

  (implies
   (and
    (before-imp-state-agree-aux-p
     ids
     m
     imp-st
     before-st)

    (memberp i ids)

    (memberp i
             (cm-cut-not-taken m)))

   (equal
    (snapshot-ids
     (g i (procs imp-st)))

    (snapshot-ids
     (g i (procs before-st)))))
    :rule-classes
  ((:rewrite
    :match-free :all)))



;; Membership of any SID is consequently identical in the two
;; snapshot-ID lists.
;; (defthm
;;   memberp-snapshot-id-equal-when-before-imp-state-agree-and-process-uncut

;;   (implies
;;    (and
;;     (before-imp-state-agree-aux-p
;;      ids
;;      m
;;      imp-st
;;      before-st)

;;     (memberp i ids)

;;     (memberp i
;;              (cm-cut-not-taken m)))

;;    (equal
;;     (memberp
;;      sid
;;      (snapshot-ids
;;       (g i (procs imp-st))))

;;     (memberp
;;      sid
;;      (snapshot-ids
;;       (g i (procs before-st))))))

;;   :rule-classes
;;   ((:rewrite
;;     :match-free :all))

;;   :hints
;;   (("Goal"
;;     :use
;;     ((:instance
;;       snapshot-ids-equal-when-before-imp-state-agree-and-process-uncut
;;       (ids ids)
;;       (m m)
;;       (imp-st imp-st)
;;       (before-st before-st)
;;       (i i))))))



;; Every channel-snapshot lookup in a newly created snapshot
;; entry is NIL.  The first-marker sender is explicitly mapped
;; to NIL, while every other channel has the default NIL value.
(local
  (defthm
    channel-snapshot-of-update-proc-for-first-marker-msg
  
    (equal
     (g incoming-nbr
        (g :channel-snapshots
           (g sid
              (g :snapshots
                 (update-proc-for-first-marker-msg
                  p
                  sid
                  sender)))))
     nil)))


;; If both endpoints are pre-cut, BEFORE-IMP-STATE-AGREE-AUX-P
;; guarantees equality of the complete raw incoming channel.
(defthm
  before-imp-state-agree-aux-p-implies-channel-equal-when-both-uncut

  (implies
   (and
    (before-imp-state-agree-aux-p
     ids
     m
     imp-st
     before-st)

    (memberp i ids)

    (memberp
     incoming-nbr
     (nbrs-from
      (g i (procs imp-st))))

    (memberp i
             (cm-cut-not-taken m))

    (memberp incoming-nbr
             (cm-cut-not-taken m)))

   (equal
    (channel-state
     incoming-nbr
     i
     (channels before-st))

    (channel-state
     incoming-nbr
     i
     (channels imp-st))))

  :rule-classes
  ((:rewrite
    :match-free :all))

  :hints
  (("Goal"
    :use
    ((:instance
      before-imp-state-agree-aux-p-implies-one-incoming-channel
      (ids ids)
      (m m)
      (imp-st imp-st)
      (before-st before-st)
      (i i)
      (incoming-nbr incoming-nbr))

     (:instance
      one-uncut-incoming-channel-agrees-p-implies-channel-equal
      (incoming-nbr incoming-nbr)
      (i i)
      (m m)
      (imp-st imp-st)
      (before-st before-st))))))



;; Now, we get another contradictory goal where it says, process i is pre-cut
;; but the before-st's sid list contains the target-sid. As sid list is equal
;; in before-st and imp-st, this goal is impossible.

;; We first derive from cut-meta-imp consistency the fact that
;; if i is pre-cut, then sid is absent in the sid list

(defthm
  cut-meta-imp-procs-consistent-p-implies-target-sid-absent-when-uncut

  (implies
   (and
    (cut-meta-imp-procs-consistent-p
     ids
     target-sid
     m
     procs)

    (memberp i ids)

    (memberp i
             (cm-cut-not-taken m)))

   (not
    (memberp
     target-sid
     (snapshot-ids
      (g i procs))))))


;; Lift the preceding result to the complete implementation
;; consistency predicate.
(defthm
  cut-meta-imp-consistent-p-implies-target-sid-absent-when-uncut

  (implies
   (and
    (cut-meta-imp-consistent-p
     m
     imp-st)

    (memberp i
             (proc-ids imp-st))

    (memberp i
             (cm-cut-not-taken m)))

   (not
    (memberp
     (cm-sid m)
     (snapshot-ids
      (g i (procs imp-st))))))
  :hints (("Goal"
	   :in-theory (disable cm-cut-not-taken))))

;; Since an uncut process has equal snapshot-ID lists in the two
;; executions, absence of the target SID in the implementation
;; state implies its absence in the before-cut state.
(defthm
  target-sid-absent-from-before-state-when-process-uncut

  (implies
   (and
    (cut-meta-imp-consistent-p
     m
     imp-st)

    (before-imp-state-agree-aux-p
     (proc-ids imp-st)
     m
     imp-st
     before-st)

    (memberp i
             (proc-ids imp-st))

    (memberp i
             (cm-cut-not-taken m)))

   (not
    (memberp
     (cm-sid m)
     (snapshot-ids
      (g i (procs before-st))))))

  :rule-classes
  ((:rewrite
    :match-free :all))

  :hints
  (("Goal"
    :use
    ((:instance
      cut-meta-imp-consistent-p-implies-target-sid-absent-when-uncut
      (m m)
      (imp-st imp-st)
      (i i))

     (:instance
      snapshot-ids-equal-when-before-imp-state-agree-and-process-uncut
      (ids (proc-ids imp-st))
      (m m)
      (imp-st imp-st)
      (before-st before-st)
      (i i))))))



;; Updating WAITING-MARKER-FROM and AFTER-CUT-INPUT-SEQUENCE
;; does not change CUT-NOT-TAKEN.
(defthm
  cm-cut-not-taken-of-waiting-marker-from-and-after-cut-input-sequence-update

  (equal
   (cm-cut-not-taken
    (s :waiting-marker-from
       waiting-marker-from
       (s :after-cut-input-sequence
          after-cut-input-sequence
          m)))

   (cm-cut-not-taken m)))



;; In the recursive consistency relation, a process that has
;; taken the target cut must contain the target SID.
(defthm
  cut-meta-imp-procs-consistent-p-implies-target-sid-present-when-cut-taken

  (implies
   (and
    (cut-meta-imp-procs-consistent-p
     ids
     target-sid
     m
     procs)

    (memberp i ids)

    (not
     (memberp i
              (cm-cut-not-taken m))))

   (memberp
    target-sid
    (snapshot-ids
     (g i procs)))))


;; Top-level version that directly matches the hypotheses produced
;; from CUT-META-IMP-CONSISTENT-P.
(defthm
  cut-meta-imp-consistent-p-implies-target-sid-present-when-cut-taken

  (implies
   (and
    (cut-meta-imp-consistent-p
     m
     imp-st)

    (memberp i
             (proc-ids imp-st))

    (not
     (memberp i
              (cm-cut-not-taken m))))

   (memberp
    (cm-sid m)
    (snapshot-ids
     (g i (procs imp-st)))))

  :rule-classes
  ((:rewrite
    :match-free :all))

  :hints
  (("Goal"
    :use
    ((:instance
      cut-meta-imp-procs-consistent-p-implies-target-sid-present-when-cut-taken
      (ids (cm-proc-ids m))
      (target-sid (cm-sid m))
      (m m)
      (procs (procs imp-st))
      (i i))))))



;; We get a subgoal when the channel head is marker msg but not the target sid.

;; Updating the snapshot entry for MARKER-SID does not change
;; the snapshot entry for a different TARGET-SID.
(local
  (defthm
    snapshot-entry-of-update-proc-for-non-first-marker-msg-different-sid
  
    (implies
     (not
      (equal marker-sid
             target-sid))
  
     (equal
      (g target-sid
         (g :snapshots
            (update-proc-for-non-first-marker-msg
             p
             marker-sid
             sender)))
  
      (g target-sid
         (g :snapshots p))))))


;; Removing a non-target marker from the head of a channel does
;; not change the projected normal messages before TARGET-SID.
(local
  (defthm
    project-channel-before-target-marker-of-cdr-when-head-is-non-target-marker
  
    (implies
     (and
      (consp channel)
  
      (equal
       (msg-type
        (first channel))
       :marker)
  
      (not
       (equal
        (sid
         (first channel))
        target-sid)))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        channel))
  
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (rest channel)))))))


;; If X is in XS but is absent after removing Y, then X must
;; be the element that was removed.
(defthm memberp-and-not-memberp-remove1-equal-implies-equal
  (implies
   (and
    (memberp x xs)

    (not
     (memberp x
              (remove1-equal y xs))))

   (equal x y))

  :rule-classes nil)


;; Processing a non-first marker only changes the waiting list
;; and status of the snapshot entry.  Its recorded channel
;; snapshots remain unchanged.
(local
  (defthm
    channel-snapshot-of-update-proc-for-non-first-marker-msg
  
    (equal
        (g :channel-snapshots
           (g target-sid
              (g :snapshots
                 (update-proc-for-non-first-marker-msg
                  p
                  target-sid
                  sender))))
        (g :channel-snapshots
           (g target-sid
              (g :snapshots p))))))

;; If the head of an incoming channel is the target marker, the
;; projected normal-message prefix before that marker is NIL.
(local
  (defthm
    projected-channel-before-target-marker-is-nil-when-head-is-target-marker
  
    (implies
     (and
      (consp
       (channel-state
        incoming-nbr
        i
        channels))
  
      (equal
       (msg-type
        (first
         (channel-state
          incoming-nbr
          i
          channels)))
       :marker)
  
      (equal
       (sid
        (first
         (channel-state
          incoming-nbr
          i
          channels)))
       target-sid))
  
     (equal
      (project-channel-msgs-to-spec
       (channel-before-target-marker
        target-sid
        (channel-state
         incoming-nbr
         i
         channels)))
      nil))))


;; Extract duplicate-freedom of one waiting-marker row.
(defthm
  good-cut-meta-waiting-for-procs-p-implies-uniquep-row

  (implies
   (and
    (good-cut-meta-waiting-for-procs-p
     ids
     m)

    (memberp i ids))

   (uniquep
    (g i
       (g :waiting-marker-from m)))))


;; A sender cannot remain in its receiver's waiting-marker row
;; after REMOVE1-EQUAL removes that sender.
(defthm
  good-cut-meta-p-implies-sender-not-memberp-after-waiting-marker-removal

  (implies
   (and
    (good-cut-meta-p m)

    (cut-meta-imp-consistent-p
     m
     imp-st)

    (memberp i
             (proc-ids imp-st)))

   (not
    (memberp
     sender
     (remove1-equal
      sender
      (g i
         (g :waiting-marker-from m))))))

  :rule-classes
  ((:rewrite
    :match-free :all)))


;; Installing the first-marker snapshot entry for MARKER-SID
;; does not change the snapshot entry for a different TARGET-SID.
(local
  (defthm
    snapshot-entry-of-update-proc-for-first-marker-msg-different-sid
  
    (implies
     (not
      (equal marker-sid
             target-sid))
  
     (equal
      (g target-sid
         (g :snapshots
            (update-proc-for-first-marker-msg
             p
             marker-sid
             sender)))
  
      (g target-sid
         (g :snapshots p))))))



;; ;; If process I is recording the incoming channel from J for the
;; ;; target snapshot, receiving MSG appends MSG to that recorded
;; ;; channel.
;; (defthm
;;   channel-snapshot-of-update-proc-for-normal-msg-core-when-recording

;;   (implies
;;    (and
;;     (good-state-p st)

;;     (cut-meta-imp-consistent-p
;;      m
;;      st)

;;     (memberp i
;;              (g :proc-ids st))

;;     ;; I has taken the target cut.
;;     (not
;;      (memberp i
;;               (cm-cut-not-taken m)))

;;     ;; The incoming channel J -> I is still being recorded.
;;     (memberp
;;      j
;;      (g i
;;         (g :waiting-marker-from m))))

;;    (equal
;;     (g j
;;        (g :channel-snapshots
;;           (g (g :sid m)
;;              (g :snapshots
;;                 (update-proc-for-normal-msg-core
;;                  (g i (g :procs st))
;;                  j
;;                  msg)))))

;;     (snoc
;;      (g j
;;         (g :channel-snapshots
;;            (g (g :sid m)
;;               (g :snapshots
;;                  (g i (g :procs st))))))
;;      msg)))
;;   :hints
;;   (("Goal"
;;     :in-theory (disable good-state-p
;; 			cut-meta-imp-consistent-p))))


;; APPEND-TO-RECORD-LIST uses APPEND with a singleton list.
(defthm append-singleton-equal-snoc
  (equal
   (append xs (list x))
   (snoc xs x)))


;; If TARGET-SID occurs exactly once in SNAPSHOT-IDS and its
;; entry is recording channel J, RECORD-MSG-IN-SNAPSHOTS appends
;; MSG exactly once to that channel record.
(local
  (defthm
    channel-snapshot-of-record-msg-in-snapshots-when-recording
  
    (implies
     (and
      (uniquep snapshot-ids)
  
      (memberp target-sid
               snapshot-ids)
  
      (equal
       (g :status
          (g target-sid snapshots))
       :checkpointing)
  
      (memberp
       j
       (g :waiting-marker-from
          (g target-sid snapshots))))
  
     (equal
      (g j
         (g :channel-snapshots
            (g target-sid
               (record-msg-in-snapshots
                snapshots
                snapshot-ids
                j
                msg))))
  
      (snoc
       (g j
          (g :channel-snapshots
             (g target-sid snapshots)))
       msg)))))


;; GOOD-SNAPSHOTS-P contains a good entry for every SID in
;; SNAPSHOT-IDS.
(local
  (defthm
    good-snapshots-p-implies-good-snapshot-entry-p-for-member
  
    (implies
     (and
      (good-snapshots-p
       snapshot-ids
       p
       nbrs-from
       ids)
  
      (memberp sid snapshot-ids))
  
     (good-snapshot-entry-p
      (g sid
         (g :snapshots p))
      nbrs-from))))


;; Extract a good snapshot entry from GOOD-PROC-P.
(local
  (defthm
    good-proc-p-implies-good-snapshot-entry-p-for-member
  
    (implies
     (and
      (good-proc-p p ids)
  
      (memberp sid
               (g :snapshot-ids p)))
  
     (good-snapshot-entry-p
      (g sid
         (g :snapshots p))
      (g :nbrs-from p)))))


;; GOOD-PROC-P includes a well-formed snapshot-ID list, which
;; is duplicate-free.
(local
  (defthm good-proc-p-implies-uniquep-snapshot-ids
    (implies
     (good-proc-p p all-ids)
  
     (uniquep
      (g :snapshot-ids p)))))

;; Extract uniqueness of the snapshot-ID list for one process.
(local
  (defthm
    good-procs-p-implies-uniquep-snapshot-ids-for-member
  
    (implies
     (and
      (good-procs-p
       ids
       procs
       all-ids)
  
      (memberp i ids))
  
     (uniquep
      (g :snapshot-ids
         (g i procs))))
  
    :hints
    (("Goal"
      :use
      ((:instance
        good-proc-p-of-g-when-good-procs-p
        (ids ids)
        (procs procs)
        (all-ids all-ids)
        (i i)))))))



;; For a process that has taken the target cut, metadata and the
;; implementation snapshot contain the same waiting-marker row.
(local
  (defthm
    cut-meta-imp-procs-consistent-p-implies-waiting-marker-row-equal
  
    (implies
     (and
      (cut-meta-imp-procs-consistent-p
       ids
       target-sid
       m
       procs)
  
      (memberp i ids)
  
      (not
       (memberp i
                (cm-cut-not-taken m))))
  
     (equal
      (g i
         (g :waiting-marker-from m))
  
      (g :waiting-marker-from
         (g target-sid
            (g :snapshots
               (g i procs))))))))


;; Membership transfers from the metadata waiting row to the
;; target snapshot's waiting row.
(local
  (defthm
    metadata-waiting-member-implies-target-snapshot-waiting-member
  
    (implies
     (and
      (cut-meta-imp-procs-consistent-p
       ids
       target-sid
       m
       procs)
  
      (memberp i ids)
  
      (not
       (memberp i
                (cm-cut-not-taken m)))
  
      (memberp
       j
       (g i
          (g :waiting-marker-from m))))
  
     (memberp
      j
      (g :waiting-marker-from
         (g target-sid
            (g :snapshots
               (g i procs))))))
  
    :rule-classes nil
  
    :hints
    (("Goal"
      :use
      ((:instance
        cut-meta-imp-procs-consistent-p-implies-waiting-marker-row-equal
        (ids ids)
        (target-sid target-sid)
        (m m)
        (procs procs)
        (i i)))))))


;; Under the strengthened GOOD-SNAPSHOT-ENTRY-P, a nonempty
;; waiting row implies that the snapshot is checkpointing.
(local
  (defthm
    good-snapshot-entry-p-and-waiting-member-implies-checkpointing
  
    (implies
     (and
      (good-snapshot-entry-p
       entry
       nbrs-from)
  
      (memberp
       j
       (g :waiting-marker-from entry)))
  
     (equal
      (g :status entry)
      :checkpointing))))


;; Combine the structural and metadata facts to obtain the status
;; condition required by RECORD-MSG-IN-SNAPSHOTS.
(local
  (defthm
    target-snapshot-checkpointing-when-metadata-waits-for-channel
  
    (implies
     (and
      (good-procs-p
       ids
       procs
       ids)
  
      (cut-meta-imp-procs-consistent-p
       ids
       target-sid
       m
       procs)
  
      (memberp i ids)
  
      (not
       (memberp i
                (cm-cut-not-taken m)))
  
      (memberp
       j
       (g i
          (g :waiting-marker-from m))))
  
     (equal
      (g :status
         (g target-sid
            (g :snapshots
               (g i procs))))
      :checkpointing))
  
    :rule-classes nil
  
    :hints
    (("Goal"
      :use
      ((:instance
        good-proc-p-of-g-when-good-procs-p
        (ids ids)
        (procs procs)
        (all-ids ids)
        (i i))
  
       (:instance
        cut-meta-imp-procs-consistent-p-implies-target-sid-present-when-cut-taken
        (ids ids)
        (target-sid target-sid)
        (m m)
        (procs procs)
        (i i))
  
       (:instance
        good-proc-p-implies-good-snapshot-entry-p-for-member
        (p (g i procs))
        (ids ids)
        (sid target-sid))
  
       (:instance
        metadata-waiting-member-implies-target-snapshot-waiting-member
        (ids ids)
        (target-sid target-sid)
        (m m)
        (procs procs)
        (i i)
        (j j))
  
       (:instance
        good-snapshot-entry-p-and-waiting-member-implies-checkpointing
        (entry
         (g target-sid
            (g :snapshots
               (g i procs))))
        (nbrs-from
         (g :nbrs-from
            (g i procs)))
        (j j)))))))


;; If process I is recording the incoming channel from J for the
;; target snapshot, receiving MSG appends MSG to that recorded
;; channel.
(local
  (defthm
    channel-snapshot-of-update-proc-for-normal-msg-core-when-recording
  
    (implies
     (and
      (good-state-p st)
  
      (cut-meta-imp-consistent-p
       m
       st)
  
      (memberp i
               (g :proc-ids st))
  
      ;; I has taken the target cut.
      (not
       (memberp i
                (cm-cut-not-taken m)))
  
      ;; The incoming channel J -> I is still being recorded.
      (memberp
       j
       (g i
          (g :waiting-marker-from m))))
  
     (equal
      (g j
         (g :channel-snapshots
            (g (g :sid m)
               (g :snapshots
                  (update-proc-for-normal-msg-core
                   (g i (g :procs st))
                   j
                   msg)))))
  
      (snoc
       (g j
          (g :channel-snapshots
             (g (g :sid m)
                (g :snapshots
                   (g i (g :procs st))))))
       msg)))
  
    :hints
  (("Goal"
    :use
    ((:instance
      good-procs-p-implies-uniquep-snapshot-ids-for-member
      (ids (g :proc-ids m))
      (procs (g :procs st))
      (i i))
  
     (:instance
      cut-meta-imp-procs-consistent-p-implies-target-sid-present-when-cut-taken
      (ids (g :proc-ids m))
      (target-sid (g :sid m))
      (m m)
      (procs (g :procs st))
      (i i))
  
     (:instance
      metadata-waiting-member-implies-target-snapshot-waiting-member
      (ids (g :proc-ids m))
      (target-sid (g :sid m))
      (m m)
      (procs (g :procs st))
      (i i)
      (j j))
  
     (:instance
      target-snapshot-checkpointing-when-metadata-waits-for-channel
      (ids (g :proc-ids m))
      (target-sid (g :sid m))
      (m m)
      (procs (g :procs st))
      (i i)
      (j j))
  
     (:instance
      channel-snapshot-of-record-msg-in-snapshots-when-recording
      (snapshots
       (g :snapshots
          (g i (g :procs st))))
      (snapshot-ids
       (g :snapshot-ids
          (g i (g :procs st))))
      (target-sid (g :sid m))
      (j j)
      (msg msg)))))))



(local
  (defthm append-of-snoc
    (equal
     (append
      (snoc x y)
      z)
  
     (append
      x
      (cons y z)))))



;; RECORD-MSG-IN-SNAPSHOTS may append MSG to the channel record
;; for J, but it does not change the record for another incoming
;; neighbor.
(local
  (defthm
    other-channel-snapshot-of-record-msg-in-snapshots
  
    (implies
     (not
      (equal incoming-nbr j))
  
     (equal
      (g incoming-nbr
         (g :channel-snapshots
            (g target-sid
               (record-msg-in-snapshots
                snapshots
                snapshot-ids
                j
                msg))))
  
      (g incoming-nbr
         (g :channel-snapshots
            (g target-sid
               snapshots)))))))


;; Process-level corollary: receiving a normal message from J
;; does not change the recorded channel for INCOMING-NBR when
;; the two neighbors are different.
(local
  (defthm
    other-channel-snapshot-of-update-proc-for-normal-msg-core
  
    (implies
     (not
      (equal incoming-nbr j))
  
     (equal
      (g incoming-nbr
         (g :channel-snapshots
            (g target-sid
               (g :snapshots
                  (update-proc-for-normal-msg-core
                   p
                   j
                   msg)))))
  
      (g incoming-nbr
         (g :channel-snapshots
            (g target-sid
               (g :snapshots p))))))))



(defthm
  recovery-free-state-p-implies-member-process-not-recovering

  (implies
   (and
    (recovery-free-state-p st)

    (memberp i
             (g :proc-ids st)))

   (not
    (equal
     (g :proc-status
        (g i (g :procs st)))
     :recovering))))




;; Recording normal messages changes only CHANNEL-SNAPSHOTS.
;; It preserves WAITING-MARKER-FROM for every snapshot entry.
(local
  (defthm
    waiting-marker-from-preserved-by-record-msg-in-snapshots
  
    (equal
     (g :waiting-marker-from
        (g target-sid
           (record-msg-in-snapshots
            snapshots
            snapshot-ids
            sender
            msg)))
  
     (g :waiting-marker-from
        (g target-sid snapshots)))))




;; If INCOMING-NBR is not being recorded for TARGET-SID,
;; RECORD-MSG-IN-SNAPSHOTS preserves that channel record.
(local
  (defthm
    channel-snapshot-of-record-msg-in-snapshots-when-not-waiting
  
    (implies
     (not
      (memberp
       incoming-nbr
       (g :waiting-marker-from
          (g target-sid snapshots))))
  
     (equal
      (g incoming-nbr
         (g :channel-snapshots
            (g target-sid
               (record-msg-in-snapshots
                snapshots
                snapshot-ids
                sender
                msg))))
  
      (g incoming-nbr
         (g :channel-snapshots
            (g target-sid snapshots)))))))

;; Process-level version.
(local
  (defthm
    channel-snapshot-of-update-proc-for-normal-msg-core-when-not-waiting
  
    (implies
     (not
      (memberp
       incoming-nbr
       (g :waiting-marker-from
          (g target-sid
             (g :snapshots p)))))
  
     (equal
      (g incoming-nbr
         (g :channel-snapshots
            (g target-sid
               (g :snapshots
                  (update-proc-for-normal-msg-core
                   p
                   sender
                   msg)))))
  
      (g incoming-nbr
         (g :channel-snapshots
            (g target-sid
               (g :snapshots p))))))))


;; Transfer the closed-channel fact from the metadata waiting row
;; to the implementation snapshot and preserve its channel record.
(local
  (defthm
    closed-channel-snapshot-of-update-proc-for-normal-msg-core
  
    (implies
     (and
      (cut-meta-imp-consistent-p
       m
       st)
  
      (memberp i
               (g :proc-ids st))
  
      (not
       (memberp i
                (cm-cut-not-taken m)))
  
      (not
       (memberp
        incoming-nbr
        (g i
           (g :waiting-marker-from m)))))
  
     (equal
      (g incoming-nbr
         (g :channel-snapshots
            (g (g :sid m)
               (g :snapshots
                  (update-proc-for-normal-msg-core
                   (g i (g :procs st))
                   sender
                   msg)))))
  
      (g incoming-nbr
         (g :channel-snapshots
            (g (g :sid m)
               (g :snapshots
                  (g i (g :procs st))))))))
  
    :rule-classes
    ((:rewrite
      :match-free :all))))


;; A locally initiated checkpoint passes NIL as the first-marker
;; sender, so every recorded channel snapshot is initially empty.
(local
  (defthm
    channel-snapshot-of-make-snapshot-entry-with-nil-sender
  
    (equal
     (g incoming-nbr
        (g :channel-snapshots
           (make-snapshot-entry
            local-state
            waiting-marker-from
            nil)))
  
     nil)))



;; Once I has taken the target cut, its current checkpoint SID
;; cannot still equal the target SID.  Its counter has already
;; advanced beyond the counter stored in the target SID.
(defthm
  cut-meta-imp-consistent-p-cut-taken-implies-current-sid-not-target

  (implies
   (and
    (cut-meta-imp-consistent-p m st)

    (not
     (memberp i
              (cm-cut-not-taken m))))

   (not
    (equal
     (list
      i
      (counter
       (g i (procs st))))

     (cm-sid m)))))



;; Updating the other metadata fields does not affect
;; CUT-NOT-TAKEN.
(defthm
  cm-cut-not-taken-of-cut-and-waiting-update

  (equal
   (cm-cut-not-taken
    (s :cut-not-taken
       cut-not-taken
       (s :waiting-marker-from
          waiting-marker-from
          (s :before-cut-input-sequence
             before-cut-input-sequence
             m))))

   cut-not-taken))


;; Removing Y preserves membership of every different element X.
(defthm
  memberp-of-remove1-equal-when-different

  (implies
   (and
    (memberp x xs)
    (not (equal x y)))

   (memberp
    x
    (remove1-equal y xs)))

  :rule-classes
  ((:rewrite :match-free :all)))


(defthm cm-cut-not-taken-of-s-after-cut-receives
  (equal
   (cm-cut-not-taken
    (s :after-cut-receives receives m))
   (cm-cut-not-taken m)))


(defthm
  one-channel-snapshot-invariant-p-preserved-by-one-step-history

  (let ((before-st-cur
         (before-cut-state-from-meta
          imp-st-start
          m-cur)))

    (implies
     (and
      ;; Current implementation and reconstructed before-cut
      ;; states are structurally well formed.
      (good-state-p
       imp-st-cur)

      (good-state-p
       before-st-cur)

      ;; Recovery behavior is excluded.
      (recovery-free-state-p
       imp-st-cur)

      (recovery-free-state-p
       before-st-cur)

      (cl-checkpoint-body-input-p
       input)

      ;; INPUT is legal in the current original execution.
      (legal-inputp
       imp-st-cur
       input)

      ;; M-CUR is well formed and describes the target
      ;; checkpoint in IMP-ST-CUR.
      (good-cut-meta-p
       m-cur)

      (cut-meta-imp-consistent-p
       m-cur
       imp-st-cur)

      ;; INCOMING-NBR -> I is an incoming channel of I.
      (memberp
       i
       (proc-ids imp-st-cur))

      (memberp
       incoming-nbr
       (nbrs-from
        (g i (procs imp-st-cur))))

      ;; The current implementation and reconstructed before-cut
      ;; state agree for every process that has not taken its cut.
      (before-imp-state-agree-p
       m-cur
       imp-st-cur
       before-st-cur)

      ;; The target-marker location agrees with the current phase
      ;; of channel INCOMING-NBR -> I.
      (one-channel-cut-phase-consistent-p
       incoming-nbr
       i
       m-cur
       imp-st-cur)

      ;; The conservation equation holds in the current states.
      (one-channel-snapshot-invariant-p
       incoming-nbr
       i
       m-cur
       imp-st-cur
       before-st-cur))

     (let* (;; Process INPUT through the cut scanner first.
            ;; If INPUT is before-cut, it is appended to the
            ;; before-cut sequence before the cut status changes.
            (m-next
             (process-cut-step
              input
              imp-st-cur
              m-cur))

            ;; The original implementation always executes INPUT.
            (imp-st-next
             (system-step
              imp-st-cur
              input))

            ;; Reconstruct the new before-cut execution from the
            ;; complete before-cut sequence stored in M-NEXT.
            (before-st-next
             (before-cut-state-from-meta
              imp-st-start
              m-next)))

       (one-channel-snapshot-invariant-p
        incoming-nbr
        i
        m-next
        imp-st-next
        before-st-next))))
  :hints (
	  ("Subgoal 2.36"
	   :use
	   ((:instance
	     memberp-and-not-memberp-remove1-equal-implies-equal
	     (x incoming-nbr)
	     (y (g :sender input))
	     (xs
	      (g (g :pid input)
		 (g :waiting-marker-from m-cur))))))

	   ("Subgoal 2.31"
	   :use
	   ((:instance
	     memberp-and-not-memberp-remove1-equal-implies-equal
	     (x incoming-nbr)
	     (y (g :sender input))
	     (xs
	      (g (g :pid input)
		 (g :waiting-marker-from m-cur))))))
	   ("Subgoal 2.27"
	   :use
	   ((:instance
	     memberp-and-not-memberp-remove1-equal-implies-equal
	     (x incoming-nbr)
	     (y (g :sender input))
	     (xs
	      (g (g :pid input)
		 (g :waiting-marker-from m-cur))))))

	  ("Goal"
	   :do-not-induct t
	   :cases ((not (equal i (pid input))))
	   :in-theory
	   (disable good-state-p
		    good-cut-meta-p
		    get-msg-from-channel
		    remove-message-from-channel
		    cut-meta-imp-consistent-p
		    recovery-free-state-p
					; run-imp
		    cm-cut-not-taken
		    make-snapshot-entry
		    UPDATE-PROC-FOR-FIRST-MARKER-MSG
		    UPDATE-PROC-FOR-NON-FIRST-MARKER-MSG
		    APPEND-SINGLETON-EQUAL-SNOC
		    UPDATE-PROC-FOR-NORMAL-MSG-CORE))))


;;We proved our main invariant for one channel. We will now lift it all
;;all incoming channel of a process. So we need the incoming channel
;;version of the cut-phase consistency predicate

(defun incoming-channels-cut-phase-consistent-p
    (incoming-nbrs i m imp-st)
  (if (endp incoming-nbrs)
      t
    (and
     (one-channel-cut-phase-consistent-p
      (first incoming-nbrs) i m imp-st)
     (incoming-channels-cut-phase-consistent-p
      (rest incoming-nbrs) i m imp-st))))




;; we prove an aux version
(local
  (defthm incoming-channels-snapshot-invariant-p-preserved-aux
    (let ((before-st-cur
           (before-cut-state-from-meta
            imp-st-start m-cur)))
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
  
        ;; Every element of the induction list is an incoming
        ;; neighbor of I.
        (subset
         incoming-nbrs
         (nbrs-from (g i (procs imp-st-cur))))
  
        (incoming-channels-cut-phase-consistent-p
         incoming-nbrs i m-cur imp-st-cur)
        (incoming-channels-snapshot-invariant-p
         incoming-nbrs i m-cur imp-st-cur before-st-cur))
  
       (let* ((m-next
               (process-cut-step input imp-st-cur m-cur))
              (imp-st-next
               (system-step imp-st-cur input))
              (before-st-next
               (before-cut-state-from-meta
                imp-st-start m-next)))
         (incoming-channels-snapshot-invariant-p
          incoming-nbrs
          i
          m-next
          imp-st-next
          before-st-next))))
  
    :hints
    (("Subgoal *1/2''"
      :use
      ((:instance
        one-channel-snapshot-invariant-p-preserved-by-one-step-history
        (incoming-nbr (car incoming-nbrs)))))
     ("Goal"
      :induct
      (incoming-channels-snapshot-invariant-p
       incoming-nbrs
       i
       m-cur
       imp-st-cur
       (before-cut-state-from-meta
        imp-st-start m-cur))
      :in-theory
      (disable good-state-p
               good-cut-meta-p
               get-msg-from-channel
               remove-message-from-channel
               cut-meta-imp-consistent-p
               recovery-free-state-p
               system-step
               process-cut-step
               legal-inputp
               cl-checkpoint-body-input-p
               cm-cut-not-taken
               before-imp-state-agree-p
               before-cut-state-from-meta
               one-channel-cut-phase-consistent-p
               one-channel-snapshot-invariant-p)))))


(defthm incoming-channels-snapshot-invariant-p-preserved-by-one-step-history
  (let* ((incoming-nbrs
          (nbrs-from (g i (procs imp-st-cur))))
         (before-st-cur
          (before-cut-state-from-meta
           imp-st-start m-cur)))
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
      (incoming-channels-cut-phase-consistent-p
       incoming-nbrs i m-cur imp-st-cur)
      (incoming-channels-snapshot-invariant-p
       incoming-nbrs i m-cur imp-st-cur before-st-cur))

     (let* ((m-next
             (process-cut-step input imp-st-cur m-cur))
            (imp-st-next
             (system-step imp-st-cur input))
            (before-st-next
             (before-cut-state-from-meta
              imp-st-start m-next)))
       (incoming-channels-snapshot-invariant-p
        incoming-nbrs
        i
        m-next
        imp-st-next
        before-st-next))))

  :hints
  (("Goal"
    :use
    ((:instance
      incoming-channels-snapshot-invariant-p-preserved-aux
      (incoming-nbrs
       (nbrs-from (g i (procs imp-st-cur))))))
    :in-theory
    (disable
     incoming-channels-snapshot-invariant-p-preserved-aux
     good-state-p
     good-cut-meta-p
     cut-meta-imp-consistent-p
     recovery-free-state-p
     system-step
     process-cut-step
     before-imp-state-agree-p
     before-cut-state-from-meta))))



;; The main invariant is preserved by one system-step for one process

(defthm one-process-channel-snapshot-invariant-p-preserved-by-one-step-history
  (let ((before-st-cur
         (before-cut-state-from-meta
          imp-st-start m-cur)))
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
      (incoming-channels-cut-phase-consistent-p
       (nbrs-from (g i (procs imp-st-cur)))
       i m-cur imp-st-cur)
      (one-process-channel-snapshot-invariant-p
       i m-cur imp-st-cur before-st-cur))

     (let* ((m-next
             (process-cut-step input imp-st-cur m-cur))
            (imp-st-next
             (system-step imp-st-cur input))
            (before-st-next
             (before-cut-state-from-meta
              imp-st-start m-next)))
       (one-process-channel-snapshot-invariant-p
        i m-next imp-st-next before-st-next))))

  :hints
  (("Goal"
    :use
    ((:instance
      incoming-channels-snapshot-invariant-p-preserved-by-one-step-history))
    :in-theory
    (disable
     incoming-channels-snapshot-invariant-p-preserved-by-one-step-history
     good-state-p
     good-cut-meta-p
     cut-meta-imp-consistent-p
     recovery-free-state-p
     system-step
     process-cut-step
     before-imp-state-agree-p
     before-cut-state-from-meta))))



;; We will lift the result from one process to all processes
;; To do that we need to define more functions


(defun processes-channel-snapshot-invariant-p
    (ids m imp-st before-st)
  (if (endp ids)
      t
    (and
     (one-process-channel-snapshot-invariant-p
      (first ids) m imp-st before-st)
     (processes-channel-snapshot-invariant-p
      (rest ids) m imp-st before-st))))


;; process level invariant 
(defun all-processes-channel-snapshot-invariant-p
    (m imp-st before-st)
  (processes-channel-snapshot-invariant-p
   (proc-ids imp-st) m imp-st before-st))


(defun processes-channel-cut-phase-consistent-p
    (ids m imp-st)
  (if (endp ids)
      t
    (and
     (incoming-channels-cut-phase-consistent-p
      (nbrs-from (g (first ids) (procs imp-st)))
      (first ids) m imp-st)
     (processes-channel-cut-phase-consistent-p
      (rest ids) m imp-st))))


;;process level channel cut phase consistency predicate
(defun all-processes-channel-cut-phase-consistent-p
    (m imp-st)
  (processes-channel-cut-phase-consistent-p
   (proc-ids imp-st) m imp-st))




(local
  (defthm processes-channel-snapshot-invariant-p-preserved-aux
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
        (processes-channel-cut-phase-consistent-p
         ids m-cur imp-st-cur)
        (processes-channel-snapshot-invariant-p
         ids m-cur imp-st-cur before-st-cur))
  
       (let* ((m-next
               (process-cut-step input imp-st-cur m-cur))
              (imp-st-next
               (system-step imp-st-cur input))
              (before-st-next
               (before-cut-state-from-meta
                imp-st-start m-next)))
         (processes-channel-snapshot-invariant-p
          ids m-next imp-st-next before-st-next))))
  
    :hints
    (("Goal"
      :induct
      (processes-channel-snapshot-invariant-p
       ids m-cur imp-st-cur
       (before-cut-state-from-meta imp-st-start m-cur))
      :in-theory
      (disable good-state-p
               good-cut-meta-p
               cut-meta-imp-consistent-p
               recovery-free-state-p
               system-step
               process-cut-step
               legal-inputp
               cl-checkpoint-body-input-p
               before-imp-state-agree-p
               before-cut-state-from-meta
               one-process-channel-snapshot-invariant-p))
  
     ("Subgoal *1/2''"
      :use
      ((:instance
        one-process-channel-snapshot-invariant-p-preserved-by-one-step-history
        (i (first ids))))))))



;;Final thm. All process level channel snapshot invariant preserved by one step

(defthm all-processes-channel-snapshot-invariant-p-preserved-by-one-step-history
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
      (all-processes-channel-cut-phase-consistent-p
       m-cur imp-st-cur)
      (all-processes-channel-snapshot-invariant-p
       m-cur imp-st-cur before-st-cur))

     (let* ((m-next
             (process-cut-step input imp-st-cur m-cur))
            (imp-st-next
             (system-step imp-st-cur input))
            (before-st-next
             (before-cut-state-from-meta
              imp-st-start m-next)))
       (all-processes-channel-snapshot-invariant-p
        m-next imp-st-next before-st-next))))

  :hints
  (("Goal"
    :use
    ((:instance
      processes-channel-snapshot-invariant-p-preserved-aux
      (ids (proc-ids imp-st-cur))))
    :in-theory
    (disable
     processes-channel-snapshot-invariant-p-preserved-aux
     good-state-p
     legal-inputp
     good-cut-meta-p
     cut-meta-imp-consistent-p
     recovery-free-state-p
     system-step
     process-cut-step
     before-imp-state-agree-p
     before-cut-state-from-meta))))

;; Our next target to prove that the required conditions
;; for the snapshot invariant are preserved with one system step



;; We need another thing, that is the number of recorded messages
;; in the snapshots for each incoming channel, is the same as number of
;; receive inputs stored for each channel in the cut meta data. This will
;; prove that the receive inputs all will remain legal. And after executing
;; all the receive inputs, all channels will be empty. This is probably the
;; easier route.



(local
 (defthm replay-count-len-of-snoc
   (equal (len (snoc xs x))
          (1+ (len xs)))
   :hints (("Goal"
            :induct (snoc xs x)
            :in-theory (enable snoc)))))


(local
 (defthm replay-count-len-of-append-singleton
   (equal (len (append xs (list x)))
          (+ 1 (len xs)))
   :hints
   (("Goal"
     :induct (len xs)
     :in-theory
     (e/d (len binary-append)
          (append-singleton-equal-snoc))))))


(local
 (defthm channel-snapshot-of-normal-receive-for-observed-sender
   (let* ((p   (g i (procs st)))
          (sid (cm-sid m))
          (old (g j (snapshot-channel-snapshots
                     (snapshot-entry sid p))))
          (new (g j (snapshot-channel-snapshots
                     (snapshot-entry
                      sid
                      (update-proc-for-normal-msg-core p sender msg))))))
     (implies
      (and (good-state-p st)
           (cut-meta-imp-consistent-p m st)
           (memberp i (proc-ids st))
           (not (cm-cut-not-taken-p m i)))
      (equal new
             (if (and (equal j sender)
                      (memberp sender (cm-waiting-marker-for m i)))
                 (snoc old msg)
               old))))
   :hints
   (("Goal"
     :do-not-induct t
     :cases ((equal j sender))
     :use
     ((:instance channel-snapshot-of-update-proc-for-normal-msg-core-when-recording
                 (j sender))
      (:instance closed-channel-snapshot-of-update-proc-for-normal-msg-core
                 (incoming-nbr sender))
      (:instance other-channel-snapshot-of-update-proc-for-normal-msg-core
                 (target-sid (cm-sid m))
                 (p (g i (procs st)))
                 (incoming-nbr j)
                 (j sender)))
     :in-theory
     (e/d (cm-cut-not-taken-p cm-waiting-marker-for)
          (update-proc-for-normal-msg-core
           good-state-p
           cut-meta-imp-consistent-p
           cm-cut-not-taken))))))


(local
 (defthm replay-proc-lookup-after-normal-receive
   (equal
    (g i
       (s receiver
          (update-proc-for-normal-msg-core
           (g receiver procs) sender msg)
          procs))
    (if (equal i receiver)
        (update-proc-for-normal-msg-core
         (g receiver procs) sender msg)
      (g i procs)))
   :hints
   (("Goal"
     :cases ((equal i receiver))
     :in-theory (disable update-proc-for-normal-msg-core)))))


(local
 (defthm replay-memberp-of-remove1-equal-when-different
   (implies (not (equal x y))
            (equal (memberp x (remove1-equal y xs))
                   (memberp x xs)))
   :hints (("Goal"
            :induct (remove1-equal y xs)))))



(local
 (defthm replay-legal-receive-head-not-recovery
   (implies
    (and (recovery-free-state-p st)
         (equal (ttype input) :receive)
         (legal-inputp st input))
    (not (equal (msg-type
                 (get-msg-from-channel
                  (sender input) (pid input) (channels st)))
                :recovery)))
   :hints
   (("Goal"
     :use
     ((:instance recovery-free-state-p-implies-get-msg-not-recovery
                 (st st)
                 (incoming-nbr (sender input))
                 (i (pid input))))
     :in-theory
     (disable recovery-free-state-p
              get-msg-from-channel
              recovery-free-state-p-implies-get-msg-not-recovery)))))


(local
 (defthm replay-snapshots-of-recovery-process-update
   (equal
    (g :snapshots
       (g i
          (s receiver
             (s :local-state new-local
                (s :proc-status new-status
                   (s :waiting-recovery-from new-waiting
                      (g receiver procs))))
             procs)))
    (g :snapshots (g i procs)))
   :hints
   (("Goal"
     :cases ((equal i receiver))))))

(local
 (defthm snapshots-of-process-table-write-when-preserved
   (implies
    (equal (g :snapshots new-proc)
           (g :snapshots (g receiver procs)))
    (equal (g :snapshots
              (g i (s receiver new-proc procs)))
           (g :snapshots (g i procs))))
   :hints
   (("Goal"
     :cases ((equal i receiver))))))


(local
 (defthm snapshot-entry-of-process-table-write-when-preserved
   (implies
    (equal (g target-sid (g :snapshots new-proc))
           (g target-sid (g :snapshots (g receiver procs))))
    (equal (g target-sid
              (g :snapshots (g i (s receiver new-proc procs))))
           (g target-sid
              (g :snapshots (g i procs)))))
   :hints
   (("Goal"
     :cases ((equal i receiver))))))

(local
 (defthm channel-snapshots-of-process-table-write-when-preserved
   (implies
    (equal (g :channel-snapshots
              (g sid (g :snapshots new-proc)))
           (g :channel-snapshots
              (g sid (g :snapshots (g receiver procs)))))
    (equal (g :channel-snapshots
              (g sid
                 (g :snapshots
                    (g i (s receiver new-proc procs)))))
           (g :channel-snapshots
              (g sid (g :snapshots (g i procs))))))
   :hints
   (("Goal"
     :cases ((equal i receiver))))))


(defthm one-channel-replay-input-count-consistent-p-preserved-by-step
  (implies
   (and
    (good-state-p imp-st)
    (good-cut-meta-p m)
    (cut-meta-imp-consistent-p m imp-st)
    (recovery-free-state-p imp-st)
    (cl-checkpoint-body-input-p input)
    (legal-inputp imp-st input)

    (memberp i (proc-ids imp-st))
    (memberp j (nbrs-from (g i (procs imp-st))))

    (equal
     (len (recorded-channel-msgs j i m imp-st))
     (len (cm-after-cut-receives-get m i j))))

   (let* ((m-next
           (process-cut-step input imp-st m))
          (imp-st-next
           (system-step imp-st input)))

     (equal
      (len (recorded-channel-msgs
            j i m-next imp-st-next))
      (len (cm-after-cut-receives-get m-next i j)))))
  :hints
(("Goal"
  :do-not-induct t

  :cases
  ((equal i (pid input))
   (equal j (sender input)))

  :use ((:instance memberp-and-not-memberp-remove1-equal-implies-equal
                 (x i)
                 (y (pid input))
                 (xs (cm-cut-not-taken m))))


  :in-theory
  (disable
   good-state-p
    good-cut-meta-p
    cut-meta-imp-consistent-p
    recovery-free-state-p
    cm-cut-not-taken
        get-msg-from-channel
    get-msg-from-channel
    remove-message-from-channel
    make-snapshot-entry
    update-proc-for-first-marker-msg
    update-proc-for-non-first-marker-msg
    update-proc-for-normal-msg-core
    append-singleton-equal-snoc
    ))))


;; We have proven, that len is equal for one incoming channel
;; Now, lets lift it to process level, then to state level
;; predicates.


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



(defun replay-count-channel-snaps (i m imp-st)
  (if (cm-cut-not-taken-p m i)
      nil
    (snapshot-channel-snapshots
     (snapshot-entry (cm-sid m)
                     (g i (procs imp-st))))))



(defthm lookup-replay-count-channel-snaps
  (equal (g j (replay-count-channel-snaps i m imp-st))
         (recorded-channel-msgs j i m imp-st)))

;; Instantiate your existing predicate with this process's actual
;; incoming neighbors and the target snapshot's channel records.
(defun replay-input-count-consistent-for-proc-p (i m imp-st)
  (one-process-replay-input-count-consistent-p
   i
   (nbrs-from (g i (procs imp-st)))
   (replay-count-channel-snaps i m imp-st)
   m))

(defun processes-replay-input-count-consistent-p (ids m imp-st)
  (if (endp ids)
      t
    (and (replay-input-count-consistent-for-proc-p
          (first ids) m imp-st)
         (processes-replay-input-count-consistent-p
          (rest ids) m imp-st))))

(defun all-processes-replay-input-count-consistent-p (m imp-st)
  (processes-replay-input-count-consistent-p
   (proc-ids imp-st) m imp-st))



(local
 (defthm replay-input-count-preserved-for-neighbor-subset
   (implies
    (and (good-state-p imp-st)
         (good-cut-meta-p m)
         (cut-meta-imp-consistent-p m imp-st)
         (recovery-free-state-p imp-st)
         (cl-checkpoint-body-input-p input)
         (legal-inputp imp-st input)
         (memberp i (proc-ids imp-st))
         (subset nbrs (nbrs-from (g i (procs imp-st))))
         (one-process-replay-input-count-consistent-p
          i nbrs (replay-count-channel-snaps i m imp-st) m))
    (let ((m-next (process-cut-step input imp-st m))
          (st-next (system-step imp-st input)))
      (one-process-replay-input-count-consistent-p
       i nbrs (replay-count-channel-snaps i m-next st-next) m-next)))
   :rule-classes nil
   :hints
   (("Goal"
     :induct (len nbrs)
     :in-theory
     (disable good-state-p good-cut-meta-p cut-meta-imp-consistent-p
              recovery-free-state-p cl-checkpoint-body-input-p legal-inputp
              process-cut-step system-step
              replay-count-channel-snaps recorded-channel-msgs
              cm-after-cut-receives-get))
    ("Subgoal *1/2"
     :use
     ((:instance
       one-channel-replay-input-count-consistent-p-preserved-by-step
       (j (first nbrs))))))))

(defthm one-process-replay-input-count-consistent-p-preserved-by-step
  (implies
   (and (good-state-p imp-st)
        (good-cut-meta-p m)
        (cut-meta-imp-consistent-p m imp-st)
        (recovery-free-state-p imp-st)
        (cl-checkpoint-body-input-p input)
        (legal-inputp imp-st input)
        (memberp i (proc-ids imp-st))
        (replay-input-count-consistent-for-proc-p i m imp-st))
   (replay-input-count-consistent-for-proc-p
    i
    (process-cut-step input imp-st m)
    (system-step imp-st input)))
  :hints
  (("Goal"
    :use
    ((:instance replay-input-count-preserved-for-neighbor-subset
                (nbrs (nbrs-from (g i (procs imp-st))))))
    :in-theory
    (disable good-state-p good-cut-meta-p cut-meta-imp-consistent-p
             recovery-free-state-p cl-checkpoint-body-input-p legal-inputp
             process-cut-step system-step
             one-process-replay-input-count-consistent-p
             replay-count-channel-snaps))))


(local
 (defthm replay-input-count-preserved-for-process-subset
   (implies
    (and (good-state-p imp-st)
         (good-cut-meta-p m)
         (cut-meta-imp-consistent-p m imp-st)
         (recovery-free-state-p imp-st)
         (cl-checkpoint-body-input-p input)
         (legal-inputp imp-st input)
         (subset ids (proc-ids imp-st))
         (processes-replay-input-count-consistent-p ids m imp-st))
    (processes-replay-input-count-consistent-p
     ids
     (process-cut-step input imp-st m)
     (system-step imp-st input)))
   :rule-classes nil
   :hints
   (("Goal"
     :induct (len ids)
     :in-theory
     (disable good-state-p good-cut-meta-p cut-meta-imp-consistent-p
              recovery-free-state-p cl-checkpoint-body-input-p legal-inputp
              process-cut-step system-step
              replay-input-count-consistent-for-proc-p))
    ("Subgoal *1/2"
     :use
     ((:instance
       one-process-replay-input-count-consistent-p-preserved-by-step
       (i (first ids))))))))

(defthm all-processes-replay-input-count-consistent-p-preserved-by-step
  (implies
   (and (good-state-p imp-st)
        (good-cut-meta-p m)
        (cut-meta-imp-consistent-p m imp-st)
        (recovery-free-state-p imp-st)
        (cl-checkpoint-body-input-p input)
        (legal-inputp imp-st input)
        (all-processes-replay-input-count-consistent-p m imp-st))
   (all-processes-replay-input-count-consistent-p
    (process-cut-step input imp-st m)
    (system-step imp-st input)))
  :hints
  (("Goal"
    :use
    ((:instance replay-input-count-preserved-for-process-subset
                (ids (proc-ids imp-st))))
    :in-theory
    (disable good-state-p good-cut-meta-p cut-meta-imp-consistent-p
             recovery-free-state-p cl-checkpoint-body-input-p legal-inputp
             process-cut-step system-step
             processes-replay-input-count-consistent-p))))




(defthm one-process-replay-input-count-consistent-p-preserved-by-run-imp
  (implies
   (and (good-state-p imp-st)
        (good-cut-meta-p m)
        (cut-meta-imp-consistent-p m imp-st)
        (recovery-free-state-p imp-st)
        (cl-checkpoint-body-inputs-p inputs)
        (legal-input-sequencep imp-st inputs)
        (memberp i (proc-ids imp-st))
        (replay-input-count-consistent-for-proc-p i m imp-st))
   (let ((m-final  (process-cut-segment inputs imp-st m))
         (st-final (run-imp imp-st inputs)))
     (replay-input-count-consistent-for-proc-p i m-final st-final)))
  :hints
  (("Goal"
    :induct (process-cut-segment inputs imp-st m)
    :in-theory
    (disable replay-input-count-consistent-for-proc-p
             good-state-p
             good-cut-meta-p
             cut-meta-imp-consistent-p
             recovery-free-state-p
             cl-checkpoint-body-input-p
             legal-inputp
             process-cut-step
             system-step))))

;; state-level predicate is proved to be preserved over inputs




;; Okay, we want now to prove that, if I have inputs who are all
;; for pid i, sender j, and len (msg in channel j to i) is equal
;; to length of input. Then, that entire inputs sequence is legal
;; for that process.


;; Every input is a receive at I from J.
(defun receive-inputs-for-channel-p (inputs i j)
  (if (endp inputs)
      t
    (let ((input (first inputs)))
      (and (equal (ttype input) :receive)
           (equal (pid input) i)
           (equal (sender input) j)
           (receive-inputs-for-channel-p (rest inputs) i j)))))

;; Check each replay input in the spec state where it executes.
(defun legal-spec-replay-input-sequencep (spec-st inputs)
  (declare (xargs :measure (acl2-count inputs)))
  (if (endp inputs)
      t
    (and (legal-inputp spec-st (first inputs))
         (legal-spec-replay-input-sequencep
          (spec-step spec-st (first inputs))
          (rest inputs)))))

(defthm receive-inputs-for-channel-legal-when-enough-messages
  (implies
   (and (receive-inputs-for-channel-p inputs i j)
        (memberp i (proc-ids spec-st))
        (memberp j (proc-ids spec-st))
        (memberp j (nbrs-from (g i (procs spec-st))))
        (<= (len inputs)
            (len (channel-state j i (channels spec-st)))))
   (legal-spec-replay-input-sequencep spec-st inputs))
  :hints
  (("Goal"
    :induct (legal-spec-replay-input-sequencep spec-st inputs))))


(defthm receive-inputs-for-channel-legal-when-counts-equal
  (implies
   (and (receive-inputs-for-channel-p inputs i j)
        (memberp i (proc-ids spec-st))
        (memberp j (proc-ids spec-st))
        (memberp j (nbrs-from (g i (procs spec-st))))
        (equal (len (channel-state j i (channels spec-st)))
               (len inputs)))
   (legal-spec-replay-input-sequencep spec-st inputs))
  :hints
  (("Goal"
    :use ((:instance
           receive-inputs-for-channel-legal-when-enough-messages))
    :in-theory
    (disable receive-inputs-for-channel-legal-when-enough-messages
             receive-inputs-for-channel-p
             legal-spec-replay-input-sequencep))))


;; WE will now prove that, if len of inputs and msgs in channel is equal
;; then after running spec on them, the channel will become empty.
;; We will use two hypothesis from the good-spec-state for the spec
;; channel. good-normal-msg-list-p and true-listp



(defthm spec-channel-of-matching-receive
  (let* ((i    (pid input))
         (j    (sender input))
         (msgs (g j (g i (channels spec-st)))))
    (implies
     (and (equal (ttype input) :receive)
          (consp msgs)
          (good-normal-msg-list-p msgs))
     (equal
      (g j (g i (channels (spec-step spec-st input))))
      (cdr msgs)))))


(defthm spec-channel-after-receive-is-cdr
  (let* ((i    (g :pid input))
         (j    (g :sender input))
         (msgs (g j (g i (g :channels spec-st)))))
    (implies
     (and (equal (g :ttype input) :receive)
          (good-normal-msg-list-p msgs)
          (true-listp msgs))
     (equal
      (g j (g i (g :channels (spec-step spec-st input))))
      (cdr msgs))))
  :hints
  (("Goal"
    :cases ((consp (g (g :sender input)
                      (g (g :pid input)
                         (g :channels spec-st))))))))



(defthm spec-channel-empty-after-exact-replay
  (let ((msgs (g j (g i (channels spec-st)))))
    (implies
     (and (receive-inputs-for-channel-p inputs i j)
          (good-normal-msg-list-p msgs)
          (true-listp msgs)
          (equal (len inputs) (len msgs)))
     (equal
      (g j (g i (channels (run-spec spec-st inputs))))
      nil)))
  :hints
  (("Goal"
    :induct (run-spec spec-st inputs)
    :in-theory (disable spec-step))))


;; I guess we also need to prove that, the after-cut-receive (i,j)
;; collected by the meta data satsifies our predicate
;; receive-inputs-for-channel-p
;; Ah, I guess we have to prove that invariant for one step
;; then, for multi step.

(defthm receive-inputs-for-channel-p-of-append-one
  (implies
   (and (receive-inputs-for-channel-p old i j)
        (equal (ttype input) :receive)
        (equal (pid input) i)
        (equal (sender input) j))
   (receive-inputs-for-channel-p
    (append old (list input)) i j))
  :hints
  (("Goal" :induct (receive-inputs-for-channel-p old i j))))


(defthm receive-inputs-for-channel-p-of-snoc
  (implies
   (and (receive-inputs-for-channel-p xs i j)
        (equal (g :ttype input) :receive)
        (equal (g :pid input) i)
        (equal (g :sender input) j))
   (receive-inputs-for-channel-p (snoc xs input) i j))
  :hints
  (("Goal"
    :induct (receive-inputs-for-channel-p xs i j))))

(defthm receive-inputs-for-channel-p-of-sender-row-update
  (implies
   (and (receive-inputs-for-channel-p (g j row) i j)
        (equal (g :ttype input) :receive)
        (equal (g :pid input) i))
   (receive-inputs-for-channel-p
    (g j (s (g :sender input)
            (snoc (g (g :sender input) row) input)
            row))
    i j))
  :hints
  (("Goal"
    :cases ((equal j (g :sender input)))
    :in-theory (disable receive-inputs-for-channel-p snoc))))

(defthm receive-inputs-for-channel-p-of-process-cut-step
  (implies
   (receive-inputs-for-channel-p
    (cm-after-cut-receives-get m i j) i j)
   (receive-inputs-for-channel-p
    (cm-after-cut-receives-get
     (process-cut-step input st m) i j)
    i j))
  :hints
  (("Goal"
    :cases ((equal i (pid input))
            (equal j (sender input)))
    :in-theory (disable receive-inputs-for-channel-p))))


(defthm receive-inputs-for-channel-p-of-process-cut-segment
  (implies
   (receive-inputs-for-channel-p
    (cm-after-cut-receives-get m i j) i j)
   (receive-inputs-for-channel-p
    (cm-after-cut-receives-get
     (process-cut-segment inputs st m) i j)
    i j))
  :hints
  (("Goal"
    :induct (process-cut-segment inputs st m)
    :in-theory (disable process-cut-step
                        system-step
                        cm-after-cut-receives-get
                        receive-inputs-for-channel-p))))
