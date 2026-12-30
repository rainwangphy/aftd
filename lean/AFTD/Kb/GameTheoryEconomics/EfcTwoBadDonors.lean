import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.TwoSlotWelfareFourPoint
import AFTD.Kb.GameTheoryEconomics.TwoFlexibleSlotsEf2

/-!
# efc_two_bad_donors

Topic: fair_division   Node: 4a7aaa37d398

Provenance: helper lemma. OP-4563, IN-3550, related to arXiv:2610.14994. Joint obstruction for residual replacements using the same frozen slots.

Fix two distinct slots a and b and arbitrary real weights on the other slots. Take monotone nonnegative valuations on the goods. For each X in a finite family of subsets of U suppose there is a permutation assigning agents to slots such that its score on the other slots plus the value to the agent at b of X after any deletion of at most c goods strictly exceeds the following score for every permutation agreeing at a. Sum the latter permutation’s weights on the other slots and add the value to its agent at b of U minus X. If distinct members of the family meet in at most c goods then the family has size at most two.
-/

set_option maxHeartbeats 1000000
open Finset CrossChoice

open Finset in
/-- Fix two distinct slots a and b and arbitrary real weights on the other slots. Take monotone nonnegative valuations on the goods. For each X in a finite family of subsets of U suppose there is a permutation assigning agents to slots such that its score on the other slots plus the value to the agent at b of X after any deletion of at most c goods strictly exceeds the following score for every permutation agreeing at a. Sum the latter permutation’s weights on the other slots and add the value to its agent at b of U minus X. If distinct members of the family meet in at most c goods then the family has size at most two. -/
theorem efc_two_bad_donors {n m c : ℕ} (a b : Fin n) (hab : a ≠ b)
    (w : Fin n → Fin n → ℝ) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i))
    (U : Finset (Fin m)) (K : Finset (Finset (Fin m)))
    (sub : ∀ X ∈ K, X ⊆ U)
    (thin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ c)
    (bad : ∀ X ∈ K, ∃ π : Equiv.Perm (Fin n),
      ∀ R ⊆ X, R.card ≤ c → ∀ σ : Equiv.Perm (Fin n), σ a = π a →
        (∑ k ∈ (univ.erase a).erase b, w (σ k) k) + v (σ b) (U \ X) <
        (∑ k ∈ (univ.erase a).erase b, w (π k) k) + v (π b) (X \ R)) :
    K.card ≤ 2 := by
  classical
  obtain ⟨d,sym,h,pl⟩ := two_slot_welfare_four_point w hab
  have witness (X : Finset (Fin m)) (hx : X ∈ K) : ∃ q : Tip n,
      (∀ R ⊆ X, R.card ≤ c → q.value ≤ v q.row (X \ R)) ∧
      ∀ k, q.key ≠ k → d q.key k + v k (U \ X) < d q.key q.row + q.value := by
    obtain ⟨π,loss⟩ := bad X hx
    let M := X.powerset.filter fun R => R.card ≤ c
    have init : ∅ ∈ M := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
    obtain ⟨R,mem,lo⟩ := exists_min_image M (fun D => v (π b) (X \ D)) ⟨_,init⟩
    obtain ⟨sr,lim⟩ := mem_filter.mp mem
    have ne := π.injective.ne hab
    refine ⟨⟨π b,π a,v (π b) (X \ R),ne⟩,fun D inc small =>
      lo _ (mem_filter.mpr ⟨mem_powerset.mpr inc,small⟩),?_⟩
    change ∀ k, π a ≠ k → d (π a) k + v k (U \ X) < d (π a) (π b) + v (π b) (X \ R)
    intro k nk
    obtain ⟨σ,p,q,val⟩ := (h _ _ nk).1
    have e := loss R (mem_powerset.mp sr) lim σ p
    rw [q,← val] at e
    exact e.trans_le (add_le_add_left ((h _ _ ne).2 π rfl rfl) _)
  choose q spec using witness
  have beats (X Y) (x : X ∈ K) (y : Y ∈ K) (xy : X ≠ Y) :
      Beats d (q X x) (q Y y) := by
    intro ne
    have weak := (spec Y y).1 (X ∩ Y) inter_subset_right (thin X x Y y xy)
    have inc : Y \ (X ∩ Y) ⊆ U \ X := by
      intro i hi
      obtain ⟨hy,ni⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨sub Y y hy, fun hx => ni (mem_inter.mpr ⟨hx,hy⟩)⟩
    exact lt_of_le_of_lt (add_le_add_right (weak.trans ((hv _).2 _ _ inc)) _)
      ((spec X x).2 _ ne)
  by_contra! more
  obtain ⟨X,Y,Z,x,y,z,xy,xz,yz⟩ := two_lt_card_iff.mp more
  have p := beats X Y x y xy
  have p' := beats Y X y x xy.symm
  have r := beats X Z x z xz
  have r' := beats Z X z x xz.symm
  have s := beats Y Z y z yz
  have s' := beats Z Y z y yz.symm
  have g := p.ne p'
  have j := r.ne r'
  have k := s.ne s'
  have e₁ := Beats.bound sym pl p r g j k
  have e₂ := Beats.bound sym pl p' s g.symm k j
  have e₃ := Beats.bound sym pl r' s' j.symm k.symm g
  rw [D_swap sym (q Y y) (q X x)] at e₂
  rw [D_swap sym (q Z z) (q X x), D_swap sym (q Z z) (q Y y)] at e₃
  rcases lt_max_iff.mp e₁ with r₁|r₁ <;>
    rcases lt_max_iff.mp e₂ with r₂|r₂ <;>
      rcases lt_max_iff.mp e₃ with r₃|r₃ <;> linarith only [r₁,r₂,r₃]
