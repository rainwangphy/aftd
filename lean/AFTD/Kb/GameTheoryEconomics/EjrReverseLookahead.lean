import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrReverseWindow
import AFTD.Kb.GameTheoryEconomics.EjrReverseContinuation
import AFTD.Kb.GameTheoryEconomics.EjrReverseWindowInvariant
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_reverse_lookahead

Topic: social_choice   Node: 086cf354d881

Provenance: original. Related work: OP-22, IN-3737. Full-information pair case of arXiv:2007.01795, Section 7.1 Question 2. Compare the unfiltered reverse rule in Proposition 2 of https://www.cse.unsw.edu.au/~haziz/invseqpav.pdf and arXiv:2609.35331. Experiments 97796, 97809 and 97816. See state/campaigns/ejr_committee_monotone_chain_exists/backward.md.

Let q be a positive integer and r=40q. In each of r rows a group H of 10q voters approves 2q candidates together with one leaf voter, and one further link together with a common center of two voters. The center has another 4q candidates each shared with its own six voters. These are all approvals. The electorate N is r(10q+1)+24q+2 and there are m=r(2q+1)+4q candidates. Use counts p per row from 0 to 2q for the leaf candidates, b per row from 0 to 1 for the links and d from 0 to 4q for the other center candidates. The center has h=d+sum b hits. Size s sums all counts and inclusion compares them coordinatewise. Removing a present candidate loses 10q/(p+b)+1/p in its row for a leaf candidate, 10q/(p+b)+2/h for a link and 6+2/h for an extra center candidate, exactly its harmonic score loss. JR and EJR use the original electorate and approvals. A group of weight w gets level ℓ at size s if sw≥ℓN and at least ℓ candidates are approved by all its voters. One type in it must have at least ℓ hits. Check all singleton types and all approving pairs for EJR, only level one for JR. A preview from a committee x is a nested sequence from x down to size r satisfying EJR at every size in that range and starting with a minimum loss deletion. Only the first deletion has a loss condition. Suppose F has valid counts of size k at all k from zero to m and starts full at m. At each size above rq pass to the next smaller committee by deletion. Whenever a preview exists, require this deletion to have minimum loss. Impose no nesting below rq. Then a preview exists at every size strictly above rq up to m. Every committee from rq through m satisfies EJR, yet no subcommittee of size r−1 of the committee of size rq satisfies JR.
-/

open Finset EJRBackward
namespace EJRBackward
variable {q : ℕ}

def canLook (x : State q) :=
  ∃ G : ℕ → State q, G (count x) = x ∧
    (∀ j, rows q ≤ j → j ≤ count x → capacity (G j) ∧ count (G j) = j ∧ fair (G j)) ∧
    (∀ j, rows q ≤ j → j < count x → below (G j) (G (j+1))) ∧
    move x (G (count x - 1))

def guarded (F : ℕ → State q) :=
  full (F (seats q)) ∧
  (∀ k ≤ seats q, capacity (F k) ∧ count (F k) = k) ∧
  ∀ k, rows q * q ≤ k → k < seats q →
    below (F k) (F (k+1)) ∧ (canLook (F (k+1)) → move (F (k+1)) (F k))

theorem preview (hq : 0 < q) (x : State q) (cx : capacity x) (hx : safe x)
    (hlo : rows q < count x) (hhi : count x ≤ seats q) : canLook x := by
  obtain ⟨G,hg,cv,hm⟩ := ejr_reverse_continuation x cx
  refine ⟨G,hg,?_,fun j _ hj => (hm j hj).1,?_⟩
  · intro j hj hu
    obtain ⟨c,e⟩ := cv j hu
    refine ⟨c,e,ofSafe hq c ?_ (e.le.trans (hu.trans hhi))⟩
    clear c e
    induction hu using Nat.decreasingInduction with
    | self => rw [hg]; exact hx
    | of_succ k hk ih =>
      obtain ⟨hb,hl⟩ := hm k hk
      obtain ⟨c,e⟩ := cv (k+1) hk
      have ec := (cv k hk.le).2
      exact safeStep hq c (ih (by omega)) hb (by omega) (by omega) hl
  · have hh := (hm (count x - 1) (by omega)).2
    rwa [show count x - 1 + 1 = count x by omega, hg] at hh

theorem previewForced (hq : 0 < q) (F : ℕ → State q) (hf : guarded F)
    (j : ℕ) (hl : rows q * q ≤ j) (hu : j ≤ seats q) : safe (F j) := by
  have hlo : rows q ≤ rows q * q := Nat.le_mul_of_pos_right _ hq
  induction hu using Nat.decreasingInduction with
  | self => exact safeStart hq hf.1 (hf.2.1 _ le_rfl).2
  | of_succ k h ih =>
    obtain ⟨hb,hm⟩ := hf.2.2 k hl h
    obtain ⟨cx,ex⟩ := hf.2.1 (k+1) h
    have ey := (hf.2.1 k h.le).2
    have sx := ih (by omega)
    have look := preview hq _ cx sx (by omega) (by omega)
    exact safeStep hq cx sx hb (by omega) (by omega) (hm look)

end EJRBackward

theorem ejr_reverse_lookahead {q : ℕ} (hq : 0 < q)
    (F : ℕ → EJRBackward.State q) (hf : EJRBackward.guarded F) :
    (∀ k, rows q * q < k → k ≤ seats q → canLook (F k)) ∧
    (∀ k, rows q * q ≤ k → k ≤ seats q → fair (F k)) ∧
    ∀ y : EJRBackward.State q, below y (F (rows q * q)) →
      count y = rows q - 1 → ¬ jr y := by
  have hlo : rows q ≤ rows q * q := Nat.le_mul_of_pos_right _ hq
  have hhi : rows q * q ≤ seats q := by unfold seats rows; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hm
    obtain ⟨cx,hc⟩ := hf.2.1 k hm
    exact preview hq _ cx (previewForced hq F hf k hk.le hm) (by omega) (by omega)
  · intro k hk hm
    obtain ⟨cx,hc⟩ := hf.2.1 k hm
    exact ofSafe hq cx (previewForced hq F hf k hk hm) (hc.le.trans hm)
  · exact noCore hq (abandoned hq (previewForced hq F hf _ le_rfl hhi) (hf.2.1 _ hhi).2)
