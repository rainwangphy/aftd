import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapNestedDensity
import AFTD.Kb.Tcs.KneserOverlapCutInverse

/-!
# kneser_overlap_cut_quantile

Topic: combinatorics   Node: 15e7e0031ce9

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

On a finite set U, let D(z) be tail rejection families ordered so that every subset of a rejection at w which deletes at least R(z,w) points is rejected at z. Assume R vanishes on the diagonal. Each rejection count on each layer is the mean of full or empty layers cut by thresholds t(z) with t(w) ≤ t(z)+R(z,w), using one finite probability space for all the layers.
-/

open Finset in
theorem kneser_overlap_cut_quantile {ι : Type*}
    (U : Finset ℕ) (R : ι → ι → ℕ) (diag : ∀ z, R z z = 0)
    (D : ι → Finset (Finset ℕ))
    (down : ∀ z w, ∀ Y ∈ D w, Y ⊆ U → ∀ X ⊆ Y, X.card + R z w ≤ Y.card → X ∈ D z) :
    ∃ M : ℕ, 0 < M ∧ ∃ t : ℕ → ι → ℕ,
      (∀ i z, t i z ≤ U.card+1) ∧
      (∀ i z w, t i w ≤ t i z + R z w) ∧
      ∀ z j, j ≤ U.card →
        U.card.choose j * ((range M).filter fun i => j < t i z).card =
          M * ((U.powersetCard j) ∩ D z).card := by
  classical
  let q := U.card
  let L (j : ℕ) := q.choose j
  let M := ∏ j ∈ range (q+1), L j
  have pos (j) (h : j ≤ q) : 0 < L j := Nat.choose_pos h
  have hp : 0 < M := prod_pos (fun i hi => pos i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have dv (j) (h : j ≤ q) : L j * (M / L j) = M :=
    Nat.mul_div_cancel' (dvd_prod_of_mem L (mem_range.mpr (Nat.lt_succ_of_le h)))
  let Y (z : ι) j := U.powersetCard j ∩ D z
  let p (z : ι) (j : ℕ) := (M / L j) * (Y z j).card
  have wt (z j) (hj : j ≤ q) : L j * p z j = M * (Y z j).card := by
    unfold p
    rw [← mul_assoc,dv j hj]
  have bound (z j) (hj : j ≤ q) : p z j ≤ M := by
    apply (Nat.mul_le_mul_left_iff (pos j hj)).mp
    rw [wt z j hj,mul_comm (L j)]
    apply Nat.mul_le_mul_left
    have g : Y z j ⊆ U.powersetCard j := inter_subset_left
    exact (card_le_card g).trans_eq (card_powersetCard j U)
  have mono (z w : ι) (j h : ℕ) (a : j + R z w ≤ h) (b : h ≤ q) : p w h ≤ p z j := by
    have le : j ≤ h := by omega
    have aux : (Y w h).card * L j ≤ (Y z j).card * L h := by
      refine kneser_overlap_nested_density U le b (Y w h) (Y z j) inter_subset_left ?_
      intro B hb A ha sub
      obtain ⟨g,d⟩ := mem_inter.mp hb
      obtain ⟨g₁,g₂⟩ := mem_powersetCard.mp g
      have e := (mem_powersetCard.mp ha).2
      exact mem_inter.mpr ⟨ha,down z w B d g₁ A sub (by omega)⟩
    apply (Nat.mul_le_mul_left_iff (Nat.mul_pos (pos h b) (pos j (le.trans b)))).mp
    calc
      L h * L j * p w h = L h * p w h * L j := by ring
      _ = M * ((Y w h).card * L j) := by rw [wt _ _ b,mul_assoc]
      _ ≤ M * ((Y z j).card * L h) := Nat.mul_le_mul_left _ aux
      _ = L h * L j * p z j := by rw [← mul_assoc,← wt _ _ (le.trans b)]; ring
  obtain ⟨t,a,b,e⟩ := kneser_overlap_cut_inverse R diag p bound mono
  refine ⟨M,hp,t,a,b,?_⟩
  intro z j hj
  rw [e z j hj]
  exact wt z j hj
