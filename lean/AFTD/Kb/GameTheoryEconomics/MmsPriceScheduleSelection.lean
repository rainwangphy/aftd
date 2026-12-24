import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsCommonPrices
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_price_schedule_selection

Topic: fair_division   Node: 6b608b0cd575

Provenance: helper lemma. OP-4106, session 5 of subadditive_half_mms. Price schedule criterion for the common-price greedy strategy. Experiments 76285 and 76286, tool mms_price_schedule. See state/campaigns/subadditive_half_mms/session5.md. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on half-MMS and arXiv:2612.35816 on separate price bounds.

Suppose n is positive and each of n agents has n classes of goods on the same m goods with a monotone self-dual winning predicate per class. Classes may overlap. Let p give real prices to goods and b give each agent a real budget at each natural step, starting at zero. For every agent i and step t less than n, suppose any set S of goods hitting every winning subset of that agent’s respective classes with total price at most b i t has total price strictly above the sum of that agent’s budgets at steps less than t. Then there is a complete allocation in which every agent wins for at least one of their labels.
-/

theorem mms_price_schedule_selection (n m : ℕ) (hn : 0 < n)
    (C : Fin n → Fin n → Finset (Fin m))
    (W : Fin n → Fin n → Finset (Fin m) → Prop)
    (hW : ∀ i j, mms_self_dual (C i j) (W i j))
    (p : Fin m → ℝ) (b : Fin n → ℕ → ℝ)
    (cover : ∀ i t, t < n → ∀ S : Finset (Fin m),
      (∀ j, ∀ T ⊆ C i j, W i j T → Disjoint T S → b i t < ∑ x ∈ T, p x) →
        (∑ u ∈ Finset.range t, b i u) < ∑ x ∈ S, p x) :
    ∃ σ : Fin m → Fin n, ∀ i, ∃ j, W i j (bundle_of σ i) := by
  classical
  open MmsPrices Finset in
  let V (i : Fin n) (T : Pool m) := ∃ j, T ⊆ C i j ∧ W i j T
  let B (R : Finset (Fin n)) (S : Pool m) :=
    ∀ i ∈ R, cost p S ≤ ∑ u ∈ range (n-R.card), b i u
  have get (R : Finset (Fin n)) (S : Pool m) (a : B R S) (i) (hi : i ∈ R) :
      ∃ T, V i T ∧ Disjoint T S ∧ cost p T ≤ b i (n-R.card) := by
    have h := card_pos.mpr (show R.Nonempty from ⟨i,hi⟩)
    by_contra! no
    apply (cover i (n-R.card) (by omega) S ?_).not_ge (a _ hi)
    intro j T st w d
    exact no T ⟨j,st,w⟩ d
  have pick : ∀ R S, B R S → R.Nonempty → ∃ i ∈ R, ∃ T, V i T ∧ Disjoint T S := by
    intro R S a h
    obtain ⟨i,hi⟩ := h
    obtain ⟨T,t,d,_⟩ := get R S a i hi
    exact ⟨i,hi,T,t,d⟩
  have start : B univ ∅ := by simp [B,cost]
  obtain ⟨σ,hσ⟩ := build hn p V B pick (by
    intro R S a r hr T _ d cheap i hi
    have h := card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have k := card_le_univ R
    rw [Fintype.card_fin] at k
    have z := (mem_erase.mp hi).2
    obtain ⟨U,u,du,c⟩ := get R S a i z
    have e : n - (R.erase r).card = n - R.card + 1 := by
      rw [card_erase_of_mem hr]
      omega
    rw [e,sum_range_succ]
    have eq : cost p (T ∪ S) = cost p T + cost p S := sum_union d
    rw [eq,add_comm]
    exact add_le_add (a _ z) ((cheap _ z _ u du).trans c)) n _ _ (by simp) start
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨T,⟨j,_,w⟩,_,s⟩ := hσ i (mem_univ _)
  exact ⟨j,(hW i j).1 _ _ s w⟩
