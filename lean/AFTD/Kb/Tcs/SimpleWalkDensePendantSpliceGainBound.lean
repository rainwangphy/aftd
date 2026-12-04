import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantSpliceIndexDecomposition
import AFTD.Kb.Tcs.HittingSpliceDenseBranchBound
import AFTD.Kb.Tcs.HittingSpliceDenseRootPotential
import AFTD.Kb.Tcs.HittingSpliceDenseCorePotentialBound
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.M

/-!
# simple_walk_dense_pendant_splice_gain_bound

Topic: graphs   Node: 9c59b07e1c31

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

For two positive common-root arms of lengths a≤b on a connected core of order p≥2 with at least a+b+1 edges, the increase in the hitting-time index on joining the arms is at least (p−1)ab(2a+2b+1).
-/

private theorem pendant_splice_quantitative_arithmetic (a b p m0 : ℕ) (r : Fin p) (z : Fin p → ℚ)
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
    ((p : ℚ)-1)*((a : ℚ)*(b : ℚ)*(2*(t : ℚ)+1)) ≤ (∑ v : Fin p, C v)+(-M*(a : ℚ)*(b : ℚ)+D t-D a-D b-X) := by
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
  classical
  change ((p : ℚ)-1)*L ≤ (∑ v : Fin p, C v)+B
  have hC (v : Fin p) : L ≤ C v := by
    exact hitting_splice_dense_core_potential_bound a b m0 (z v) ha hab hm
  have hroot : C r = (a : ℚ)*(b : ℚ)*(2*(m0 : ℚ)-1) := by
    dsimp [C]
    rw [hz]
    exact hitting_splice_dense_root_potential a b m0 hm
  have hB : -C r ≤ B := by
    rw [hroot]
    exact hitting_splice_dense_branch_bound a b m0 hm
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p)).erase r) (fun v _ => hC v)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at bound
  have total := Finset.sum_erase_add (Finset.univ : Finset (Fin p)) C (Finset.mem_univ r)
  linarith only [bound,total,hB]

theorem simple_walk_dense_pendant_splice_gain_bound
    (a b p : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (r : Fin p)
    (ha : 1 ≤ a) (hab : a ≤ b) (hp : 2 ≤ p) (hc : G.Connected)
    (hm : a+b+1 ≤ G.edgeFinset.card) :
    ((p : ℚ)-1)*((a : ℚ)*(b : ℚ)*(2*((a+b : ℕ) : ℚ)+1)) ≤
    simple_walk_hitting_time_index (tree_attach_pendant_path (a+b) G r) -
    simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)) := by
  let H := simple_walk_mean_hit (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r))
  let R := (Sum.inr (Sum.inr r) : Fin a ⊕ (Fin b ⊕ Fin p))
  let z := fun v : Fin p => (H R (.inr (.inr v))-H (.inr (.inr v)) R)/2
  have hz : z r = 0 := by simp [z,R]
  rw [simple_walk_pendant_splice_index_decomposition a b p G r ha (le_trans ha hab) hc]
  exact pendant_splice_quantitative_arithmetic a b p G.edgeFinset.card r z ha hab hp hm hz
