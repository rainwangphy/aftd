import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.UnconditionalFullOrbitWeightBound

/-!
# unconditional_orbit_weight_sum

Topic: combinatorics   Node: 91f1c54e4f7d

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Top cycles in the ambient lattice.

For a full-support element x strictly above bottom, sum over y≥x the number of coordinate subsets I for which no s_i(x) with i in I is below y. This sum is strictly less than the number of lattice elements.
-/

open Finset
open scoped Classical

theorem unconditional_orbit_weight_sum {d : ℕ} {L : Type*} [Fintype L]
    [Lattice L] [BoundedOrder L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s) (x : L) (bx : ⊥ < x)
    (full : lattice_involution_support s x = univ) :
    (∑ y : L, if x ≤ y then
        (univ.filter fun I : Finset (Fin d) => ∀ i ∈ I, ¬ s i x ≤ y).card else 0) <
      Fintype.card L := by
  obtain ⟨A,sz,_,moves,bound⟩ := unconditional_full_orbit_weight_bound h x full
  let score (a y : L) := if a ≤ y then
      (univ.filter fun I : Finset (Fin d) => ∀ i ∈ I, ¬ s i a ≤ y).card else 0
  have value (a : L) (ha : a ∈ A) :
      ∑ y : L, score x y = ∑ y : L, score a y := by
    obtain ⟨e,rfl,comm⟩ := moves a ha
    apply Fintype.sum_equiv e.toEquiv
    intro y
    change score x y = score (e x) (e y)
    unfold score
    simp only [← comm,e.le_iff_le]
  have low : (∑ a ∈ A, score a ⊥) < 2^d := by
    have zero (a) (ha : a ∈ A) : score a ⊥ = 0 := by
      obtain ⟨e,rfl,_⟩ := moves a ha
      have pos := e.strictMono bx
      rw [map_bot] at pos
      exact if_neg pos.not_ge
    rw [sum_eq_zero zero]
    positivity
  have est : 2^d * (∑ y : L, score x y) < 2^d * Fintype.card L := by
    calc
      _ = ∑ _ ∈ A, ∑ y : L, score x y := by simp [sz]
      _ = ∑ a ∈ A, ∑ y : L, score a y := sum_congr rfl value
      _ = ∑ y : L, ∑ a ∈ A, score a y := sum_comm
      _ < ∑ _ : L, 2^d :=
        sum_lt_sum (fun y _ => bound y) ⟨⊥,mem_univ _,low⟩
      _ = _ := by simp [Nat.mul_comm]
  exact Nat.lt_of_mul_lt_mul_left est
