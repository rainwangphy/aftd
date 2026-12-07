import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# parallel_greedy_last_jobs

Topic: approximation   Node: 5a839dc343c1

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

If a greedy prefix loads every machine, its last job is an injectively selected representative of that machine. Every last job starts no later than the least final load.
-/

open Finset
open scoped BigOperators Pointwise

theorem parallel_greedy_last_jobs {m n : ℕ} (S : Finset (Fin n))
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (M : Fin n → Fin m)
    (hmin : ∀ j ∈ S, ∀ i : Fin m,
      (∑ k ∈ S with k < j ∧ M k = M j, p k) ≤
      ∑ k ∈ S with k < j ∧ M k = i, p k)
    (hpos : ∀ i, 0 < ∑ j ∈ S with M j = i, p j) :
    ∃ e : Fin m → Fin n, Function.Injective e ∧ (∀ i, e i ∈ S ∧ M (e i) = i) ∧
      ∀ i t : Fin m, (∑ j ∈ S with M j = i,p j) ≤
        (∑ j ∈ S with M j = t,p j)+p (e i) := by
  classical
  let A := fun i => S.filter (fun j => M j = i)
  have hn (i : Fin m) : (A i).Nonempty := by
    by_contra h
    have eq := not_nonempty_iff_eq_empty.mp h
    have h' : 0 < ∑ j ∈ A i,p j := hpos i
    simp [eq] at h'
  let e := fun i => (A i).max' (hn i)
  have he (i) : e i ∈ S ∧ M (e i) = i := mem_filter.mp (max'_mem (A i) (hn i))
  refine ⟨e, fun i j h => (he i).2.symm.trans ((congrArg M h).trans (he j).2), he, ?_⟩
  intro i t
  have hset : insert (e i) (S.filter (fun j => j < e i ∧ M j=i)) = A i := by
    ext j
    constructor
    · intro hj
      rcases mem_insert.mp hj with hj|hj
      · subst j; exact max'_mem _ _
      · obtain ⟨hs,_,hm⟩ := mem_filter.mp hj; exact mem_filter.mpr ⟨hs,hm⟩
    · intro hj
      rcases eq_or_lt_of_le (le_max' (A i) _ hj) with h|h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hj).1,h,(mem_filter.mp hj).2⟩)
  have hstart := hmin (e i) (he i).1 t
  rw [(he i).2] at hstart
  have ht := sum_le_sum_of_subset_of_nonneg (f := p)
    (show S.filter (fun j => j < e i ∧ M j=t) ⊆ S.filter (fun j => M j=t) by
      intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.2⟩)
    (fun j _ _ => hp j)
  change (∑ j ∈ A i, p j) ≤ _
  rw [← hset, sum_insert (by simp)]
  linarith
