import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsCommonPrices
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_price_envelope_selection

Topic: fair_division   Node: b2ccf7c98d98

Provenance: helper lemma. OP-4106, session 5 of subadditive_half_mms. Price test on remaining sets of agents. Experiment 76289, job J-2985 and tool mms_price_envelope. See state/campaigns/subadditive_half_mms/session5.md. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on half-MMS and arXiv:2612.35816 on separate price bounds.

Let n be positive. Each of n agents has n possibly overlapping classes of m goods with monotone self-dual winning rules. Assign nonnegative real prices to goods. For each set R of agents choose real numbers a(R) and u(R), with a on the whole set nonnegative. For nonempty R suppose every set hitting all wins of agents in R contained in their respective classes and costing at most u(R) has price strictly above a(R). Also for i in R, any inclusion-minimal winning subset T of one of i’s classes costing at most u(R) satisfies a(R) plus its price at most a(R minus i). Then some complete allocation gives each agent a win on at least one class.
-/

theorem mms_price_envelope_selection (n m : ℕ) (hn : 0 < n)
    (C : Fin n → Fin n → Finset (Fin m)) (W : Fin n → Fin n → Finset (Fin m) → Prop)
    (hW : ∀ i j, mms_self_dual (C i j) (W i j))
    (p : Fin m → ℝ) (pos : ∀ x, 0 ≤ p x)
    (a u : Finset (Fin n) → ℝ) (start : 0 ≤ a Finset.univ)
    (cover : ∀ R, R.Nonempty → ∀ S : Finset (Fin m),
      (∀ i ∈ R, ∀ j, ∀ T ⊆ C i j, W i j T → Disjoint T S → u R < ∑ x ∈ T, p x) →
        a R < ∑ x ∈ S, p x)
    (next : ∀ R, ∀ i ∈ R, ∀ j, ∀ T ⊆ C i j, W i j T → (∀ Z ⊂ T, ¬ W i j Z) →
      (∑ x ∈ T, p x) ≤ u R → a R + (∑ x ∈ T, p x) ≤ a (R.erase i)) :
    ∃ σ : Fin m → Fin n, ∀ i, ∃ j, W i j (bundle_of σ i) := by
  classical
  open MmsPrices Finset in
  let V (i : Fin n) (T : Pool m) := ∃ j, T ⊆ C i j ∧ MinWin (W i j) T
  let B (R : Finset (Fin n)) (S : Pool m) := cost p S ≤ a R
  have get (R : Finset (Fin n)) (S : Pool m) (b : B R S) (h : R.Nonempty) :
      ∃ i ∈ R, ∃ T, V i T ∧ Disjoint T S ∧ cost p T ≤ u R := by
    by_contra! no
    apply (cover R h S ?_).not_ge b
    intro i hi j T st w d
    obtain ⟨U,s,v⟩ := shrink _ w
    exact lt_of_lt_of_le (no i hi U ⟨j,Subset.trans s st,v⟩ (d.mono_left s))
      (sum_le_sum_of_subset_of_nonneg s fun x _ _ => pos x)
  have pick : ∀ R S, B R S → R.Nonempty → ∃ i ∈ R, ∃ T, V i T ∧ Disjoint T S := by
    intro R S b h
    obtain ⟨i,hi,T,t,d,_⟩ := get R S b h
    exact ⟨i,hi,T,t,d⟩
  have z : B univ ∅ := by simpa [B,cost] using start
  obtain ⟨σ,hσ⟩ := build hn p V B pick (by
    intro R S b r hr T w d cheap
    obtain ⟨i,hi,U,v,du,c⟩ := get R S b ⟨r,hr⟩
    obtain ⟨j,t,win,small⟩ := w
    have eq : cost p (T ∪ S) = cost p T + cost p S := sum_union d
    dsimp only [B]
    rw [eq,add_comm]
    exact (add_le_add_left (show cost p S ≤ a R from b) _).trans
      (next R r hr j T t win small ((cheap _ hi _ v du).trans c))) n _ _ (by simp) z
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨T,⟨j,_,w,_⟩,_,s⟩ := hσ i (mem_univ _)
  exact ⟨j,(hW i j).1 _ _ s w⟩
