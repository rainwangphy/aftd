import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_overlap_cut_pivot

Topic: combinatorics   Node: f48724c3c93f

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For nested cut sections on a finite poset assume the upper section at any element implies the lower section at every strictly larger element. Given an involutive permutation and arbitrary rejection counts, an intermediate increasing cut minimizes the sum of the direct and dual misses by taking the cheaper decision separately on every pivot.
-/

open Finset in
theorem kneser_overlap_cut_pivot {ι : Type*} [Fintype ι] [PartialOrder ι]
    (c : ι ≃ ι) (cc : ∀ z, c (c z) = z)
    (t₀ t₁ : ι → Prop) [DecidablePred t₀] [DecidablePred t₁]
    (nest : ∀ z, t₀ z → t₁ z)
    (shift : ∀ x y, x < y → t₁ x → t₀ y)
    (D : ι → ℕ) :
    let feasible (u : ι → Prop) := Monotone u ∧ (∀ z, t₀ z → u z) ∧ (∀ z, u z → t₁ z)
    let score (u : ι → Prop) [DecidablePred u] :=
      ∑ z, ((if u z then 0 else D z) + if u (c z) then D z else 0)
    let opt := ∑ z, if t₀ z then D (c z) else if t₁ z then min (D z) (D (c z)) else D z
    ∃ u : ι → Prop, ∃ dec : DecidablePred u, feasible u ∧ @score u dec = opt ∧
      ∀ v : ι → Prop, ∀ [DecidablePred v], feasible v → @score u dec ≤ score v := by
  classical
  intro feasible score opt
  let u (z : ι) := t₀ z ∨ (t₁ z ∧ D (c z) ≤ D z)
  have fit : feasible u := by
    have incl : ∀ z, u z → t₁ z := fun z h => h.elim (nest z) And.left
    refine ⟨?_,fun z => Or.inl,incl⟩
    intro x y l
    change u x → u y
    rcases l.eq_or_lt with e|e
    · rw [e]
      exact id
    exact fun h => Or.inl (shift _ _ e (incl x h))
  have reindex (v : ι → Prop) [DecidablePred v] :
      score v = ∑ z, if v z then D (c z) else D z := by
    have exch : (∑ z, if v (c z) then D z else 0) =
        ∑ z, if v z then D (c z) else 0 := by
      apply Fintype.sum_equiv c
      intro z
      rw [cc]
    unfold score
    rw [sum_add_distrib,exch,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases h : v z <;> simp [h]
  have eq : score u = opt := by
    rw [reindex]
    apply sum_congr rfl
    intro z _
    by_cases h : t₀ z
    · simp [u,h]
    by_cases g : t₁ z
    · by_cases l : D (c z) ≤ D z
      · simp [u,h,g,l]
      · simp [u,h,g,l,min_eq_left (le_of_not_ge l)]
    simp [u,h,g]
  refine ⟨u, inferInstance, fit, eq, ?_⟩
  intro v inst hv
  rw [eq,reindex]
  apply sum_le_sum
  intro z _
  by_cases h : t₀ z
  · simp [h,hv.2.1 z h]
  by_cases g : t₁ z
  · by_cases l : v z
    · simp [h,g,l]
    · simp [h,g,l]
  have l : ¬v z := fun vz => g (hv.2.2 z vz)
  simp [h,g,l]
