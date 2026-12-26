import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimumDeficitStructure
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# ef1_po_mixed_manna_of_repairable_floors

Topic: fair_division   Node: 6fd77905c4f6

Provenance: original. Related work: OP-13, arXiv:1807.10684. The nonnegative allocation case is Theorem 4 of The Surprising Frontier of Fairness and Efficiency for Mixed Manna. The deficit minimization and pairwise cost arguments address instances with no such allocation.

Let a nonpositive utility floor be given for each agent in a finite signed additive instance. Suppose the floors are simultaneously feasible and that at every Pareto-optimal assignment respecting the floors, each negative agent can attain nonnegative utility by deleting a single item of her own. A Pareto-optimal EF1 allocation respecting the floors exists.
-/

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N]

theorem threshold (v : N → M → ℝ) (L : N → ℝ)
    (hlo : ∀ i, L i ≤ 0) (feas : ∃ a, ∀ i, L i ≤ value v a i i)
    (repair : ∀ b, efficient v b → (∀ i, L i ≤ value v b i i) →
      ∀ i, value v b i i < 0 → ∃ x ∈ allocation_bundle b i,
      0 ≤ ∑ g ∈ (allocation_bundle b i).erase x, v i g) :
    ∃ a, fair v a ∧ efficient v a ∧ (∀ i, L i ≤ value v a i i) := by
  classical
  let S := univ.filter (fun b : M → N => ∀ i, L i ≤ value v b i i)
  obtain ⟨z,hz⟩ := feas
  let F := fun (b : M → N) (i : N) => min (value v b i i) 0
  obtain ⟨a,hS,hm⟩ := exists_max_image S (fun b => ∑ i, F b i)
    ⟨z, mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have ha := (mem_filter.mp hS).2
  have forbid (b : M → N) (hb : ∀ k, F a k ≤ value v b k k)
      (i : N) (hi : value v a i i < 0) (hgain : value v a i i < value v b i i) : False := by
    have bs : b ∈ S := mem_filter.mpr ⟨mem_univ _,
      fun k => (le_min (ha k) (hlo k)).trans (hb k)⟩
    apply (hm b bs).not_gt
    refine sum_lt_sum (fun k _ => le_min (hb k) (min_le_right _ _)) ⟨i,mem_univ _,?_⟩
    exact (min_le_left _ _).trans_lt (lt_min hgain hi)
  let P := fun i => value v a i i < 0
  have nonneg (i) (hi : ¬ P i) : 0 ≤ value v a i i := le_of_not_gt hi
  have stay (b : M → N) (hb : ∀ i, P i → value v a i i ≤ value v b i i)
      (hc : ∀ i, ¬ P i → 0 ≤ value v b i i) (k : N) : F a k ≤ value v b k k := by
    by_cases hk : P k
    · exact (min_le_left _ _).trans (hb _ hk)
    exact (min_le_right _ _).trans (hc _ hk)
  have neg (b : M → N) (hb : ∀ i, P i → value v a i i ≤ value v b i i)
      (hc : ∀ i, ¬ P i → 0 ≤ value v b i i) (i : N) (hi : P i) :
      value v b i i < 0 := by
    by_contra! hn
    exact forbid b (stay b hb hc) i hi (lt_of_lt_of_le hi hn)
  obtain ⟨b,he,hb,hc,hf⟩ := protect v P a nonneg neg
  have base := stay b hb hc
  have bl (i) : L i ≤ value v b i i := (le_min (ha i) (hlo i)).trans (base i)
  refine ⟨b,?_,he,bl⟩
  intro i j
  by_cases hi : P i
  case neg => exact hf i hi j
  by_cases hij : i = j
  · subst j
    exact Or.inl le_rfl
  have no : value v b i j ≤ 0 := by
    by_contra! hpos
    obtain ⟨c,ci,cj,ck⟩ := transfer v b i j hij (allocation_bundle b j) (Subset.refl _)
    have gain : value v a i i < value v c i i := by
      rw [ci]
      exact (hb i hi).trans_lt (lt_add_of_pos_right _ hpos)
    refine forbid c ?_ i hi gain
    intro k
    by_cases hki : k = i
    · subst k
      exact (min_le_left _ _).trans gain.le
    by_cases hkj : k = j
    · subst k
      rw [cj]
      change F a j ≤ value v b j j - value v b j j
      rw [sub_self]
      exact min_le_right _ _
    exact (base k).trans_eq (ck k hki hkj).symm
  obtain ⟨x,hx,hr⟩ := repair b he bl i (neg b hb hc i hi)
  have hx' : x ∉ allocation_bundle b j :=
    fun hxj => hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hxj).2)
  exact Or.inr ⟨x,mem_union_left _ hx,by rw [erase_eq_of_notMem hx']; exact no.trans hr⟩

end MixedManna

theorem ef1_po_mixed_manna_of_repairable_floors (n m : ℕ)
    (v : Fin n → Fin m → ℝ) (L : Fin n → ℝ) (hlo : ∀ i, L i ≤ 0)
    (feas : ∃ a : Fin m → Fin n, ∀ i, L i ≤ additive_valuation (v i) (bundle_of a i))
    (repair : ∀ b : Fin m → Fin n, ef1_po_mixed_manna_is_po v b →
      (∀ i, L i ≤ additive_valuation (v i) (bundle_of b i)) →
      ∀ i, additive_valuation (v i) (bundle_of b i) < 0 →
        ∃ x ∈ bundle_of b i, 0 ≤ additive_valuation (v i) ((bundle_of b i).erase x)) :
    ∃ a : Fin m → Fin n, ef1_po_mixed_manna_is_ef1 v a ∧ ef1_po_mixed_manna_is_po v a ∧
      ∀ i, L i ≤ additive_valuation (v i) (bundle_of a i) := by
  exact MixedManna.threshold v L hlo feas repair
