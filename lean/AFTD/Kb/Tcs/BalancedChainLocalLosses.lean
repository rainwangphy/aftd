import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainLocalLaw

/-!
# balanced_chain_local_losses

Topic: combinatorics   Node: 484a533a01eb

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

In a family G consider a vertex y whose ball of symmetric difference radius Q+2 contains at most P vertices. Count equal-time equal-height neighbors at distance at most Q. Also count the different times at which a label enters a vertex of this height within distance Q, from any predecessor obtained by deleting two elements. The indicator that the first count lies in a prescribed band, and the number of incoming labels at y with the second count in a prescribed band when the first count is small, depend on at most PQ prescribed signs. These statistics, set to zero outside the size cap, are bounded by one and 2P respectively.
-/

namespace BCWindow
open Finset
variable {n : ℕ}

def ball (G : Family n) (A : Face n) (r : ℕ) := G.filter fun B => dist A B ≤ r
def marks (G : Family n) (A : Face n) (r : ℕ) :=
  (ball G A r).biUnion fun B => (A \ B) ∪ (B \ A)
def prev (G : Family n) (A : Face n) :=
  G.filter fun B => B ⊆ A ∧ (A \ B).card = 2
def edge (G : Family n) (A : Face n) := (prev G A).biUnion fun B => A \ B
def capped (G : Family n) (Q P : ℕ) (A : Face n) := (ball G A (Q+2)).card ≤ P
def peers (G : Family n) (Q : ℕ) (A Z : Face n) :=
  (pop G Z (ht Z A)).filter fun B => dist A B ≤ Q ∧ time B = time A
def seen (G : Family n) (Q : ℕ) (A Z : Face n) (x : Fin n) :=
  ((pop G Z (ht Z A)).filter fun B => dist A B ≤ Q ∧ x ∈ edge G B).image time

lemma dist_comm (A B : Face n) : dist A B = dist B A := Nat.add_comm _ _

lemma dist_tri (A B C : Face n) : dist A C ≤ dist A B + dist B C := by
  have sub (X Y : Face n) : (X \ Y).card ≤ (X \ B).card + (B \ Y).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro z h
    obtain ⟨x,y⟩ := mem_sdiff.mp h
    by_cases b : z ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨b,y⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨x,b⟩)
  unfold dist
  have := sub A C
  have := sub C A
  omega

lemma dist_sub (A B : Face n) (sub : A ⊆ B) :
    dist A B + A.card = B.card := by
  rw [dist,sdiff_eq_empty_iff_subset.mpr sub,card_empty,zero_add,card_sdiff_add_card_eq_card sub]

lemma close (Z A B : Face n) (r : ℕ) (ab : dist A B ≤ r) :
    |time A - time B| ≤ r ∧ |ht Z A - ht Z B| ≤ r := by
  have side (X Y : Face n) : (X ∩ Z).card ≤ (X \ Y).card + (Y ∩ Z).card := by
    have b : (X ∩ Z) \ (Y ∩ Z) ⊆ X \ Y := by
      intro i hi
      obtain ⟨h,k⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun a => k (mem_inter.mpr ⟨a,(mem_inter.mp h).2⟩)⟩
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card b) _)
  have h := side A B
  have u := side B A
  have v := card_le_card_sdiff_add_card (s := A) (t := B)
  have w := card_le_card_sdiff_add_card (s := B) (t := A)
  unfold dist at ab
  simp only [ht,time,abs_le]
  omega

lemma marks_size (G : Family n) (A : Face n) (r : ℕ) :
    (marks G A r).card ≤ (ball G A r).card * r := by
  refine card_biUnion_le.trans ?_
  simpa using (sum_le_sum (s := ball G A r) (f := fun B => ((A \ B) ∪ (B \ A)).card)
    (g := fun _ => r) fun B hb => (card_union_le _ _).trans (mem_filter.mp hb).2)

lemma edge_size (G : Family n) (A : Face n) (Q P : ℕ) (h : capped G Q P A) :
    (edge G A).card ≤ P * 2 := by
  have sub : prev G A ⊆ ball G A (Q+2) := by
    intro B hb
    obtain ⟨g,b,e⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨g,?_⟩
    rw [dist,e,sdiff_eq_empty_iff_subset.mpr b,card_empty]
    omega
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 2) fun B hb =>
    (mem_filter.mp hb).2.2.le).trans ?_)
  simpa using Nat.mul_le_mul_right 2 ((card_le_card sub).trans h)

lemma level_diff (A B Z : Face n) :
    ((A ∩ Z).card : ℤ) - (B ∩ Z).card =
    (((A \ B) ∩ Z).card : ℤ) - ((B \ A) ∩ Z).card := by
  have h := card_sdiff_add_card_inter (A ∩ Z) B
  have k := card_sdiff_add_card_inter (B ∩ Z) A
  rw [← sdiff_inter_right_comm,inter_right_comm] at h k
  rw [inter_comm B A] at k
  omega

lemma local_pop (G : Family n) (A Z Z' : Face n) (Q : ℕ)
    (agree : Z ∩ marks G A Q = Z' ∩ marks G A Q)
    (B : Face n) (hb : B ∈ G) (d : dist A B ≤ Q) :
    ht Z B = ht Z A ↔ ht Z' B = ht Z' A := by
  have e (S : Face n) (sub : S ⊆ marks G A Q) : S ∩ Z = S ∩ Z' := by
    calc
      _ = S ∩ (Z ∩ marks G A Q) := by
        rw [← inter_assoc,inter_right_comm,inter_eq_left.mpr sub]
      _ = S ∩ Z' := by
        rw [agree,← inter_assoc,inter_right_comm,inter_eq_left.mpr sub]
  have m : (A \ B) ∪ (B \ A) ⊆ marks G A Q := fun x hx => mem_biUnion.mpr
    ⟨B,mem_filter.mpr ⟨hb,d⟩,hx⟩
  have u := level_diff A B Z
  have v := level_diff A B Z'
  rw [e _ (subset_union_left.trans m),e _ (subset_union_right.trans m)] at u
  unfold ht
  omega

lemma same_counts (G : Family n) (A Z Z' : Face n) (Q : ℕ)
    (agree : Z ∩ marks G A Q = Z' ∩ marks G A Q) :
    peers G Q A Z = peers G Q A Z' ∧ seen G Q A Z = seen G Q A Z' := by
  have eq (p : Face n → Prop) [DecidablePred p] :
      ((pop G Z (ht Z A)).filter fun B => dist A B ≤ Q ∧ p B) =
      ((pop G Z' (ht Z' A)).filter fun B => dist A B ≤ Q ∧ p B) := by
    ext B
    simp only [pop,mem_filter]
    by_cases h : B ∈ G
    · by_cases u : dist A B ≤ Q
      · rw [local_pop G A Z Z' Q agree B h u]
      simp [u]
    simp [h]
  exact ⟨eq (fun B => time B = time A),funext fun x => congrArg (Finset.image time)
    (eq (fun B => x ∈ edge G B))⟩

def qLoss (G : Family n) (Q P A A' : ℕ) (y Z : Face n) : ℕ :=
  if (ball G y (Q+2)).card ≤ P ∧ A < (peers G Q y Z).card ∧
      (peers G Q y Z).card ≤ A' then 1 else 0
def mLoss (G : Family n) (Q P A B B' : ℕ) (y Z : Face n) : ℕ :=
  if (ball G y (Q+2)).card ≤ P ∧ (peers G Q y Z).card ≤ A then
    ((edge G y).filter fun x => B < (seen G Q y Z x).card ∧ (seen G Q y Z x).card ≤ B').card
  else 0
end BCWindow

open BCWindow Finset in
set_option maxHeartbeats 1000000 in
theorem balanced_chain_local_losses {n : ℕ} (G : Family n) (Q P A A' B B' : ℕ)
    (y : Face n) :
    (∀ Z, qLoss G Q P A A' y Z ≤ 1 ∧ mLoss G Q P A B B' y Z ≤ P*2) ∧
    ∃ W : Face n, W.card ≤ P*Q ∧ ∀ X Y, X ∩ W = Y ∩ W →
      qLoss G Q P A A' y X = qLoss G Q P A A' y Y ∧
      mLoss G Q P A B B' y X = mLoss G Q P A B B' y Y := by
  constructor
  · intro Z
    constructor
    · unfold qLoss
      split <;> decide
    unfold mLoss
    split
    next h => exact (card_filter_le _ _).trans (edge_size G y Q P h.1)
    next => exact Nat.zero_le _
  by_cases h : (ball G y (Q+2)).card ≤ P
  · have sub : ball G y Q ⊆ ball G y (Q+2) := by
      intro z hz
      obtain ⟨g,le⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨g,by omega⟩
    refine ⟨marks G y Q,(marks_size _ _ _).trans (Nat.mul_le_mul_right _
      ((card_le_card sub).trans h)),?_⟩
    intro X Y e
    obtain ⟨q,m⟩ := same_counts G y X Y Q e
    simp only [qLoss,mLoss,q,m,and_self]
  exact ⟨∅,by simp,fun _ _ _ => by simp [qLoss,mLoss,h]⟩
