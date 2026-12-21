import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsObstructingTriple
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit

/-!
# epmms_no_barrier_three_units

Topic: fair_division   Node: 9e08275d5499

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

If a voter's good values are nonnegative integer multiples of a positive unit, at most three units per good, a strict pairwise maximin failure from A toward B and from B toward C forces failure from A toward C for disjoint bundles.
-/

set_option maxHeartbeats 2000000
open E3130 Finset

theorem epmms_no_barrier_three_units {m : ℕ} (v : Fin m → ℝ) (r : ℝ) (hr : 0 < r)
    (h : ∀ g, ∃ a : ℕ, a ≤ 3 ∧ v g = a * r) (A B C : Goods m) :
    ¬ barrier v A B C := by
  classical
  choose a b w using h
  have units (Y : Goods m) : worth v Y = (↑(∑ g ∈ Y, a g) : ℝ) * r := by
    unfold worth additive_valuation
    rw [Nat.cast_sum,sum_mul]
    exact sum_congr rfl (fun g _ => w g)
  have diff (Y Z) (lt : worth v Y < worth v Z) : worth v Y + r ≤ worth v Z := by
    rw [units,units] at lt ⊢
    have e : (∑ g ∈ Y, a g) < (∑ g ∈ Z, a g) := by
      exact_mod_cast (lt_of_mul_lt_mul_right lt hr.le)
    have l : (↑(∑ g ∈ Y, a g) : ℝ) + 1 ≤ ↑(∑ g ∈ Z, a g) := by
      exact_mod_cast (show (∑ g ∈ Y, a g) + 1 ≤ ∑ g ∈ Z, a g by omega)
    linarith [mul_le_mul_of_nonneg_right l hr.le]
  have step (Y Z) (d : Disjoint Y Z) (e : ¬ ok v Y Z) :
      worth v Y + 2*r ≤ worth v Z := by
    obtain ⟨V,hv,W,hw,l,k⟩ := (epmms_failure_iff_double_split v Y Z d).mp e
    linarith [diff _ _ l,diff _ _ k,worth_diff v hv,worth_diff v hw]
  rintro ⟨ab,ac,bc,_,_,lt,f,g,sat⟩
  have le : worth v A + 4*r ≤ worth v C := by
    linarith [step _ _ ab f,step _ _ bc g]
  let S := C.powerset.filter fun V => worth v A < worth v V
  obtain ⟨V,hv,mn⟩ := exists_min_image S Finset.card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by linarith⟩⟩
  obtain ⟨vc,l⟩ := mem_filter.mp hv
  have sub := mem_powerset.mp vc
  have pos : 0 ≤ worth v A := by
    rw [units]
    positivity
  have ne : V.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no] at l
    have e : worth v ∅ = 0 := sum_empty
    linarith
  obtain ⟨x,hx⟩ := ne
  have lo : worth v (V.erase x) ≤ worth v A := by
    by_contra! high
    have H := mn _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset x V).trans sub),high⟩)
    exact (card_erase_lt_of_mem hx).not_ge H
  have vx : v x ≤ 3*r := by
    rw [w]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b x) hr.le
  have eq : worth v (V.erase x) + v x = worth v V := sum_erase_add _ v hx
  refine (epmms_failure_iff_double_split v A C ac).mpr ?_ sat
  refine ⟨A,Subset.refl _,V,sub,l,?_⟩
  rw [sdiff_self]
  change worth v ∅ < _
  rw [show worth v ∅ = 0 from sum_empty]
  linarith [worth_diff v sub]
