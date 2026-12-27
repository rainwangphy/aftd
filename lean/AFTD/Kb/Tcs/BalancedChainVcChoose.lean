import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainVcPairTrace
import AFTD.Kb.Tcs.BalancedChainVcFiber
import AFTD.Kb.Tcs.BalancedChainSparseSample
import AFTD.Kb.Tcs.BalancedChainSparseSelect

/-!
# balanced_chain_vc_choose

Topic: combinatorics   Node: 7479cf2c9f61

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

Sample b distinct rows and one index per row of a label array. For every set of a family of VC dimension at most r, at most r of the sampled labels disagree with more than a 1/h fraction of their row. This holds with at least 4(b+1)^2 rows of positive length, crossing density at most 1/(2l) for every set, and l satisfying the displayed binomial bound. When h is zero there are no bad labels.
-/

open Finset in
theorem balanced_chain_vc_choose {n m t r l : ℕ} (h b : ℕ) (ht : 0 < t)
    (hm : 4*(b+1)^2 ≤ m)
    (hl : (2*(b+1)^(r+1) * h^(r+1) * 2) * (2*(r+1+l)+1)^r ≤ (r+1+l).choose (r+1))
    (F : Finset (Finset (Fin n))) (hr : F.vcDim ≤ r)
    (B : Fin m → Fin t → Fin n)
    (small : ∀ S ∈ F, 2*l*(univ.filter (fun q : (Fin m × Fin t) × Fin t =>
      ¬ (B q.1.1 q.1.2 ∈ S ↔ B q.1.1 q.2 ∈ S))).card ≤ m*t*t) :
    ∃ x : Fin b → Fin m × Fin t, Function.Injective (fun i => (x i).1) ∧
      ∀ S ∈ F, (univ.filter (fun i => t < h*(univ.filter (fun j =>
        ¬ (B (x i).1 (x i).2 ∈ S ↔ B (x i).1 j ∈ S))).card)).card ≤ r := by
  classical
  let k := r+1
  let f := fun q : (Fin m × Fin t) × Fin t => B q.1.1 q.1.2
  let g := fun q : (Fin m × Fin t) × Fin t => B q.1.1 q.2
  let event := fun S : Finset (Fin n) => univ.filter (fun q => ¬ (f q ∈ S ↔ g q ∈ S))
  let G := F.image event
  let bad := univ.filter (fun x : Fin k → Fin m × Fin t => ∃ A ∈ G,
    ∀ i, t < h*(univ.filter (fun j => (x i,j) ∈ A)).card)
  let M := (2*(k+l)+1)^r
  have hmp : 0 < m := lt_of_lt_of_le (by positivity) hm
  haveI : NeZero m := ⟨ne_of_gt hmp⟩
  haveI : NeZero t := ⟨ne_of_gt ht⟩
  have mass : ∀ A ∈ G, 2*l*A.card ≤ Fintype.card ((Fin m × Fin t) × Fin t) := by
    intro A ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact small S hs
  let Y := univ.filter (fun y : Fin k → (Fin m × Fin t) × Fin t => ∃ A ∈ G, ∀ i, y i ∈ A)
  have up := balanced_chain_sparse_sample G k l M mass (balanced_chain_vc_pair_trace F hr f g)
  simp only [Fintype.card_prod,Fintype.card_fin] at up
  have dn : bad.card * t^k ≤ h^k * Y.card := balanced_chain_vc_fiber t h k G
  let c := 2*(b+1)^k
  have estim : c * bad.card ≤ (m*t)^k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show k ≤ k+l by omega))
    apply Nat.le_of_mul_le_mul_right _ (pow_pos ht k)
    calc
      _ = (k+l).choose k * c * (bad.card * t^k) := by ring
      _ ≤ (k+l).choose k * c * (h^k * Y.card) := Nat.mul_le_mul_left _ dn
      _ = c * h^k * ((k+l).choose k * Y.card) := by ring
      _ ≤ c * h^k * (2*M*(m*t*t)^k) := Nat.mul_le_mul_left _ up
      _ = c * h^k * 2 * M * ((m*t)^k * t^k) := by rw [mul_pow (m*t) t]; ring
      _ ≤ (k+l).choose k * ((m*t)^k * t^k) := Nat.mul_le_mul_right _ hl
      _ = _ := by ring
  obtain ⟨x,hi,hx⟩ := balanced_chain_sparse_select ht hm bad estim
  refine ⟨x,hi,?_⟩
  intro S hs
  let U := univ.filter (fun i => t < h*(univ.filter (fun j =>
      ¬ (B (x i).1 (x i).2 ∈ S ↔ B (x i).1 j ∈ S))).card)
  change U.card ≤ r
  by_contra! ne
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card ↥U from by
      rw [Fintype.card_fin,Fintype.card_coe]; exact ne)
  let a : Fin k ↪ Fin b := ⟨fun i => (u i).1, fun _ _ eq => u.injective (Subtype.ext eq)⟩
  apply hx a
  refine mem_filter.mpr ⟨mem_univ _,event S,mem_image_of_mem _ hs,?_⟩
  intro i
  have z := (mem_filter.mp (show a i ∈ U from (u i).2)).2
  simpa only [event,mem_filter,mem_univ,true_and,f,g] using z
