import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSpliceDenseCorePotentialBound
import AFTD.Kb.Tcs.HittingSpliceDenseBranchBound
import AFTD.Kb.Tcs.HittingSpliceDenseRootPotential
import AFTD.Kb.Tcs.FinitePositiveSumWithAnchor

/-!
# hitting_splice_dense_total_gain_positive

Topic: graphs   Node: ce750e10cbba

Provenance: helper lemma. Strict dense-core pendant-arm splice arithmetic toward OP-2435, arXiv:2611.34295.

For positive a≤b, at least two core vertices, m₀≥a+b+1, and core potentials with z(root)=0, the displayed sum of core and branch splice gains is strictly positive.
-/

theorem hitting_splice_dense_total_gain_positive (a b p m0 : ℕ) (r : Fin p) (z : Fin p → ℚ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hp : 2 ≤ p) (hm : a+b+1 ≤ m0) (hz : z r = 0) :
    let t := a+b
    let M : ℚ := (m0+t : ℕ)
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
    let C := fun v : Fin p => M*(a : ℚ)*(b : ℚ) +
      (∑ i ∈ Finset.range t, |z v-Q t i|) -
      (∑ i ∈ Finset.range a, |z v-Q a i|) -
      (∑ i ∈ Finset.range b, |z v-Q b i|)
    let D := fun s : ℕ => ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, |Q s j-Q s i|
    let X := (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, |Q a i-Q b j|)
    0 < (∑ v : Fin p, C v)+(-M*(a : ℚ)*(b : ℚ)+D t-D a-D b-X) := by
  dsimp only
  let t := a+b
  let M : ℚ := (m0+t : ℕ)
  let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
  let C := fun v : Fin p => M*(a : ℚ)*(b : ℚ) +
    (∑ i ∈ Finset.range t, |z v-Q t i|) -
    (∑ i ∈ Finset.range a, |z v-Q a i|) -
    (∑ i ∈ Finset.range b, |z v-Q b i|)
  let D := fun s : ℕ => ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, |Q s j-Q s i|
  let X := (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, |Q a i-Q b j|)
  let B : ℚ := -M*(a : ℚ)*(b : ℚ)+D t-D a-D b-X
  let L : ℚ := (a : ℚ)*(b : ℚ)*(2*(t : ℚ)+1)
  change 0 < (∑ v : Fin p, C v)+B
  have hL : 0 < L := by
    have hapos : (0 : ℚ) < a := by exact_mod_cast (show 0<a by omega)
    have hbpos : (0 : ℚ) < b := by exact_mod_cast (show 0<b by omega)
    dsimp [L]
    positivity
  have hC (v : Fin p) : L ≤ C v := by
    exact hitting_splice_dense_core_potential_bound a b m0 (z v) ha hab hm
  have hroot : C r = (a : ℚ)*(b : ℚ)*(2*(m0 : ℚ)-1) := by
    dsimp [C]
    rw [hz]
    exact hitting_splice_dense_root_potential a b m0 hm
  have hB : -C r ≤ B := by
    rw [hroot]
    exact hitting_splice_dense_branch_bound a b m0 hm
  haveI : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  obtain ⟨w,hwr⟩ := exists_ne r
  exact finite_positive_sum_with_anchor r w hwr C B L hL hC hB
