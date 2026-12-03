import AFTD.Prelude
import AFTD.Kb.Tcs.HammingSkewGeneralBound
import AFTD.Kb.Tcs.CubeOddCechEdgeTubeParityBall
import AFTD.Kb.Tcs.CubeOddCechEdgeTubeMissesEachParity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cube_odd_cech_incidence_chain_bound

Topic: combinatorics   Node: 21e78f9758ae

Provenance: helper lemma. Helper for cube_odd_cech_collapsible_two_pow_sub_two, related to arXiv:2212.05871 Question 7.4.

For n at least k+2, consider t binary vertices and t+1 pairs of equal or adjacent cube centers. The ith vertex is outside the radius-k balls of the ith pair and belongs to at least one radius-k ball for every later pair. Then t is at most 2^(k+2)-2.
-/

open scoped BigOperators

namespace OddIncidence

variable (n k t : ℕ) (hn : k + 2 ≤ n)
variable (x : Fin t → Fin n → Fin 2) (u v : Fin (t+1) → Fin n → Fin 2)
variable (hfar : ∀ i, k < hammingDist (u i.castSucc) (x i) ∧ k < hammingDist (v i.castSucc) (x i))
variable (hcross : ∀ i j, i.val < j.val → hammingDist (u j) (x i) ≤ k ∨ hammingDist (v j) (x i) ≤ k)
variable (hpar : ∀ (ε : Fin 2) (j : Fin (t+1)), ∃ a : Fin n → Fin 2,
  (a = u j ∨ a = v j) ∧ ∀ y : Fin n → Fin 2, (∑ i, y i) = ε →
    (hammingDist (u j) y ≤ k ∨ hammingDist (v j) y ≤ k ↔ hammingDist a y ≤ k))
variable (hmiss : ∀ ε : Fin 2, ∃ y : Fin n → Fin 2, (∑ i, y i) = ε ∧
    k < hammingDist (u (Fin.last t)) y ∧ k < hammingDist (v (Fin.last t)) y)

lemma dist_bool (p q : Fin n → Fin 2) :
    hammingDist (fun i => finTwoEquiv (p i)) (fun i => finTwoEquiv (q i)) = hammingDist p q := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact finTwoEquiv.injective.ne_iff

include n hn u v hfar hcross hpar hmiss in
theorem class_bound (ε : Fin 2) :
    ((Finset.univ : Finset (Fin t)).filter (fun i => (∑ j, x i j) = ε)).card + 1 ≤ 2 ^ (k+1) := by
  classical
  let S := (Finset.univ : Finset (Fin t)).filter (fun i => (∑ j, x i j) = ε)
  let e : Fin S.card ↪o Fin t := S.orderEmbOfFin rfl
  have he (i : Fin S.card) : (∑ j, x (e i) j) = ε := by
    have hi : e i ∈ S := S.orderEmbOfFin_mem rfl i
    exact (Finset.mem_filter.mp hi).2
  choose a ha using hpar ε
  obtain ⟨z,hz,hzu,hzv⟩ := hmiss ε
  let X : Fin (S.card+1) → Fin n → Fin 2 := Fin.snoc (fun i => x (e i)) z
  let Y : Fin (S.card+1) → Fin n → Fin 2 := Fin.snoc (fun i => a (e i).castSucc) (a (Fin.last t))
  have hdiag : ∀ i, k + 1 ≤ hammingDist (X i) (Y i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [X, Y, Fin.snoc_last]
      have hnmem : ¬ (hammingDist (u (Fin.last t)) z ≤ k ∨ hammingDist (v (Fin.last t)) z ≤ k) := by omega
      have h := (ha (Fin.last t)).2 z hz
      have : ¬ hammingDist (a (Fin.last t)) z ≤ k := fun hh => hnmem (h.mpr hh)
      rw [hammingDist_comm]
      omega
    | cast i =>
      simp only [X, Y, Fin.snoc_castSucc]
      have hnmem : ¬ (hammingDist (u (e i).castSucc) (x (e i)) ≤ k ∨ hammingDist (v (e i).castSucc) (x (e i)) ≤ k) := by
        have h := hfar (e i)
        omega
      have h := (ha (e i).castSucc).2 (x (e i)) (he i)
      have : ¬ hammingDist (a (e i).castSucc) (x (e i)) ≤ k := fun hh => hnmem (h.mpr hh)
      rw [hammingDist_comm]
      omega
  have hskew : ∀ i j : Fin (S.card+1), i < j → hammingDist (X i) (Y j) ≤ k := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      have hj := j.isLt
      change S.card < j.val at hij
      omega
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [X, Y, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hammingDist_comm]
        apply ((ha (Fin.last t)).2 (x (e i)) (he i)).mp
        apply hcross (e i) (Fin.last t)
        exact (e i).isLt
      | cast j =>
        simp only [X, Y, Fin.snoc_castSucc]
        rw [hammingDist_comm]
        apply ((ha (e j).castSucc).2 (x (e i)) (he i)).mp
        apply hcross (e i) (e j).castSucc
        have hij' : i < j := Fin.castSucc_lt_castSucc_iff.mp hij
        exact e.strictMono hij'
  have hb := hamming_skew_general_bound (n := n) (r := k) (by omega)
    (fun i j => finTwoEquiv (X i j)) (fun i j => finTwoEquiv (Y i j))
    (fun i => by simpa only [dist_bool] using hdiag i)
    (fun i j hij => by simpa only [dist_bool] using hskew i j hij)
  exact hb

end OddIncidence

namespace OddIncidence

variable (n k t : ℕ) (hn : k + 2 ≤ n)
variable (x : Fin t → Fin n → Fin 2) (u v : Fin (t+1) → Fin n → Fin 2)
variable (hfar : ∀ i, k < hammingDist (u i.castSucc) (x i) ∧ k < hammingDist (v i.castSucc) (x i))
variable (hcross : ∀ i j, i.val < j.val → hammingDist (u j) (x i) ≤ k ∨ hammingDist (v j) (x i) ≤ k)
variable (hpar : ∀ (ε : Fin 2) (j : Fin (t+1)), ∃ a : Fin n → Fin 2,
  (a = u j ∨ a = v j) ∧ ∀ y : Fin n → Fin 2, (∑ i, y i) = ε →
    (hammingDist (u j) y ≤ k ∨ hammingDist (v j) y ≤ k ↔ hammingDist a y ≤ k))
variable (hmiss : ∀ ε : Fin 2, ∃ y : Fin n → Fin 2, (∑ i, y i) = ε ∧
    k < hammingDist (u (Fin.last t)) y ∧ k < hammingDist (v (Fin.last t)) y)

include n hn x u v hfar hcross hpar hmiss in
theorem incidence_bound : t ≤ 2^(k+2)-2 := by
  classical
  have h0 := class_bound n k t hn x u v hfar hcross hpar hmiss 0
  have h1 := class_bound n k t hn x u v hfar hcross hpar hmiss 1
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
    (fun i => (∑ j, x i j) = (0 : Fin 2))
  have hne : ∀ a : Fin 2, (¬ a = 0) ↔ a = 1 := by decide
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  simp_rw [hne] at hsplit
  have hp : 2^(k+2) = 2 * 2^(k+1) := by
    rw [show k+2 = (k+1)+1 by omega, pow_succ]
    omega
  omega

end OddIncidence

open scoped Classical in
theorem cube_odd_cech_incidence_chain_bound (n k t : ℕ) (hn : k + 2 ≤ n) (x : Fin t → Fin n → Fin 2) (u v : Fin (t+1) → Fin n → Fin 2) (hedge : ∀ j, hammingDist (u j) (v j) ≤ 1) (hfar : ∀ i, k < hammingDist (u i.castSucc) (x i) ∧ k < hammingDist (v i.castSucc) (x i)) (hcross : ∀ i j, i.val < j.val → hammingDist (u j) (x i) ≤ k ∨ hammingDist (v j) (x i) ≤ k) : t ≤ 2 ^ (k + 2) - 2 := by
  apply OddIncidence.incidence_bound n k t hn x u v hfar hcross
  · intro ε j
    exact cube_odd_cech_edge_tube_parity_ball n k (u j) (v j) (hedge j) ε
  · intro ε
    exact cube_odd_cech_edge_tube_misses_each_parity n k hn
      (u (Fin.last t)) (v (Fin.last t)) (hedge (Fin.last t)) ε
