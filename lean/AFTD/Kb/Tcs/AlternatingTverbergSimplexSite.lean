import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSimplexTests
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_simplex_site

Topic: combinatorics   Node: 99efc1a40279

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For all dimensions and r ≥ 2, every length n ≤ (d+1)(r−1) admits an insertion witness.
-/

set_option maxHeartbeats 1600000

/-- For all dimensions and r ≥ 2, every length n ≤ (d+1)(r−1) admits an insertion witness. -/
theorem alternating_tverberg_simplex_site {d r n : ℕ} (hr : 2 ≤ r)
    (hn : n ≤ (d+1)*(r-1)) : alternating_tverberg_insertion_witness d r n := by
  classical
  let N := (d+1)*(r-1)
  have hp : 0 < r-1 := by omega
  have hN : 0 < N := Nat.mul_pos (by omega) hp
  let π : Fin N → Fin (d+1) := fun k =>
    ⟨k.val/(r-1),(Nat.div_lt_iff_lt_mul hp).mpr k.isLt⟩
  have hmono : Monotone π := fun _ _ h => Nat.div_le_div_right h
  have hsur : Function.Surjective π := by
    intro j
    refine ⟨⟨j.val*(r-1), Nat.mul_lt_mul_of_pos_right j.isLt hp⟩,Fin.ext ?_⟩
    exact Nat.mul_div_cancel _ hp
  let c : Fin (d+1) → Fin r := fun j => ⟨(j.val*(r-1)+(r-1))%r,Nat.mod_lt _ (by omega)⟩
  have hcol (k : Fin N) (i : Fin r) (h : k.val%r=i.val) : i ≠ c (π k) := by
    intro he
    have hc : Nat.ModEq r k.val (k.val/(r-1)*(r-1)+(r-1)) :=
      h.trans (congrArg Fin.val he)
    have hl := Nat.mod_add_div k.val (r-1)
    rw [Nat.mul_comm] at hl
    have ht := Nat.mod_lt k.val hp
    have := hc.eq_of_abs_lt (by rw [abs_lt]; omega)
    omega
  obtain ⟨p,L,b,hom,he,hgood⟩ := alternating_tverberg_simplex_tests hr c
  let U (k : Fin N) := ⋂ i : Fin r, if i = c (π k) then Set.univ else {x | b i < L i x}
  have ho (k) : IsOpen (U k) := by
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_univ
    · exact isOpen_lt continuous_const (L i).continuous
  have hu (k) : p (π k) ∈ U k := by
    apply Set.mem_iInter.mpr
    intro i
    split
    · trivial
    · exact hgood _ _ ‹_›
  obtain ⟨q,hq,hmem⟩ := order_type_homogeneous_smoothing le_rfl p hom π hmono hsur U ho hu
  have hq' (k : Fin N) (i) (h : i ≠ c (π k)) : b i < L i (q k) := by
    have hv := Set.mem_iInter.mp (hmem k) i
    rwa [if_neg h] at hv
  let site : Fin N := ⟨0,hN⟩
  have hdn : d+1 ≤ N := Nat.le_mul_of_pos_right _ hp
  refine ⟨N,q,Fin.castLEOrderEmb hn,L,b,site,c (π site),hdn,hq,he,?_,hq' site⟩
  intro k i hk
  exact hq' _ _ (hcol _ _ hk)
