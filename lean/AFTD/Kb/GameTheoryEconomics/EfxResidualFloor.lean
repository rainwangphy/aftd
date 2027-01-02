import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_residual_floor

Topic: fair_division   Node: ee4d11a569bd

Provenance: helper lemma. OP-7, IN-4034. Use step 10, efx_orderly_stock_improvement and the two-spare analysis after efx_priority_two_mixed_offers and efx_five_two_spares_safe_transfer_barrier. Compare arXiv:2102.10654 Sections 3 to 5 on discarded parts and cycles, and the charity result at https://rainwangphy.github.io/aftd-platform/blog/2026-12-31-op-7-3/. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiment 103347.

Take n agents with real additive values on m goods. Take disjoint stocks L indexed by the agents, nonnegative numbers c, a subset W of the agents each valuing their own stock strictly above their number, and a pool U disjoint from the stocks. Suppose each individual spare beats the number for every agent, and the pool size plus the ceiling of half the size of W reaches n. There is partial EFX strictly beating the numbers, using for each agent a subset of some one stock or a singleton from U.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin
theorem EfxFloors.active {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (L : Fin n → Bag m) (c : Fin n → ℝ)
    (W : Finset (Fin n)) (nn : ∀ i, 0 ≤ c i) (own : ∀ i ∈ W, c i < EfxTwin.V (u i) (L i))
    (dis : is_partial_allocation L) :
    ∃ (A : Finset (Fin n)) (X : Fin n → Bag m), W.card ≤ 2*A.card ∧
      (∀ i ∈ A, ∃ j, X i ⊆ L j) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ i ∈ A, c i < EfxTwin.V (u i) (X i)) ∧
      (∀ i, ∀ j ∈ A, ∀ x ∈ X j, EfxTwin.V (u i) ((X j).erase x) ≤
        if i ∈ A then EfxTwin.V (u i) (X i) else c i) := by
  classical
  let score (X : Fin n → Bag m) (i : Fin n) := max (c i) (EfxTwin.V (u i) (X i))
  let D := univ.filter fun X : Fin n → Bag m => is_partial_allocation X ∧
      (∀ i, ∃ j, X i ⊆ L j) ∧ (∀ i, X i = ∅ ∨ c i < EfxTwin.V (u i) (X i)) ∧
      ∀ i j, ∀ x ∈ X j, EfxTwin.V (u i) ((X j).erase x) ≤ score X i
  have init : (fun _ => ∅) ∈ D := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun i j _ => ?_,fun i => ⟨i,empty_subset _⟩,fun i => Or.inl rfl,?_⟩
    · simp
    simp
  obtain ⟨X,ok,top⟩ := D.exists_max_image (fun X => ∑ i, score X i) ⟨_,init⟩
  obtain ⟨dx,sub,rich,valid⟩ := (mem_filter.mp ok).2
  choose f hf using sub
  let A := univ.filter fun i => X i ≠ ∅
  have gain (i) (hi : i ∈ A) := (rich i).resolve_left (mem_filter.mp hi).2
  have idle (i) (hi : i ∉ A) : X i = ∅ := by
    by_contra ne
    exact hi (mem_filter.mpr ⟨mem_univ _,ne⟩)
  have empty (i) (hi : i ∉ A) : score X i = c i := by
    simp [score,idle i hi,EfxTwin.V,additive_valuation,nn i]
  refine ⟨A,X,?_,fun i _ => ⟨f i,hf i⟩,fun i _ j _ ne => dx _ _ ne,gain,?_⟩
  · by_contra! small
    have lt : (A ∪ A.image f).card < W.card := by
      have := card_union_le A (A.image f)
      have h : (A.image f).card ≤ A.card := card_image_le
      omega
    obtain ⟨k,kw,nk⟩ := exists_mem_notMem_of_card_lt_card lt
    have ka : k ∉ A := fun h => nk (mem_union_left _ h)
    have apart (i) : Disjoint (L k) (X i) := by
      by_cases hi : i ∈ A
      · have ne : k ≠ f i := fun h => nk (mem_union_right _ (mem_image.mpr ⟨i,hi,h.symm⟩))
        exact (dis _ _ ne).mono_right (hf i)
      rw [idle _ hi]
      simp
    let B := (L k).powerset.filter fun S => ∃ i, score X i < EfxTwin.V (u i) S
    have lk : L k ∈ B := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.refl _),k,by rw [empty _ ka]; exact own k kw⟩
    obtain ⟨T,tb,minimal⟩ := B.exists_min_image Finset.card ⟨_,lk⟩
    obtain ⟨subT,w,win⟩ := mem_filter.mp tb
    have tl : T ⊆ L k := mem_powerset.mp subT
    have pass (i) (x) (hx : x ∈ T) : EfxTwin.V (u i) (T.erase x) ≤ score X i := by
      by_contra! gt
      exact (card_erase_lt_of_mem hx).not_ge
        (minimal _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans tl), i, gt⟩))
    let Y := Function.update X w T
    have yw : Y w = T := Function.update_self _ _ _
    have rest (i) (ne : i ≠ w) : Y i = X i := Function.update_of_ne ne _ _
    have up : score X w < score Y w := by
      unfold score
      rw [yw]
      exact win.trans_le (le_max_right _ _)
    have weak (i) : score X i ≤ score Y i := by
      by_cases eq : i = w
      · subst i; exact up.le
      unfold score
      rw [rest _ eq]
    have yb : Y ∈ D := by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_,?_⟩
      · intro i j ne
        by_cases a : i = w
        · subst i
          rw [yw,rest j ne.symm]
          exact (apart j).mono_left tl
        rw [rest i a]
        by_cases b : j = w
        · rw [b,yw]
          exact ((apart i).mono_left tl).symm
        rw [rest j b]
        exact dx _ _ ne
      · intro i
        by_cases a : i = w
        · exact ⟨k,by rwa [a,yw]⟩
        exact ⟨f i,by rw [rest _ a];exact hf i⟩
      · intro i
        by_cases a : i = w
        · rw [a,yw]
          exact Or.inr (lt_of_le_of_lt (le_max_left _ _) win)
        rw [rest _ a]
        exact rich i
      intro i j x hx
      refine le_trans ?_ (weak i)
      by_cases a : j = w
      · rw [a,yw] at hx ⊢
        exact pass _ _ hx
      rw [rest j a] at hx ⊢
      exact valid _ _ _ hx
    exact (top Y yb).not_gt (sum_lt_sum (fun i _ => weak i) ⟨w,mem_univ _,up⟩)
  intro i j _ x hx
  refine (valid i j x hx).trans ?_
  split
  · next hi => exact (max_eq_right (gain _ hi).le).le
  · next hi => exact (empty i hi).le

open Finset EfxTwin

theorem efx_residual_floor {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (L : Fin n → Bag m) (c : Fin n → ℝ) (U : Bag m)
    (W : Finset (Fin n)) (nn : ∀ i, 0 ≤ c i) (own : ∀ i ∈ W, c i < EfxTwin.V (u i) (L i))
    (dis : is_partial_allocation L) (free : ∀ i, Disjoint U (L i))
    (size : n ≤ (W.card+1)/2 + U.card) (high : ∀ i, ∀ x ∈ U, c i < u i x) :
    ∃ X : Fin n → Bag m, is_partial_allocation X ∧
      (∀ i, c i < EfxTwin.V (u i) (X i)) ∧
      (∀ i j, i ≠ j → Pass (u i) (X i) (X j)) ∧
      ∀ i, (∃ j, X i ⊆ L j) ∨ ∃ x ∈ U, X i = {x} := by
  classical
  obtain ⟨A,X,many,sub,sep,win,test⟩ := EfxFloors.active u L c W nn own dis
  let D := univ \ A
  have bound : D.card ≤ U.card := by
    unfold D
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card U by simpa using bound)
  have other (i) (hi : i ∉ A) : i ∈ D := mem_sdiff.mpr ⟨mem_univ _,hi⟩
  let gift (i) (hi : i ∉ A) := (f ⟨i,other i hi⟩).val
  have gu (i) (hi : i ∉ A) : gift i hi ∈ U := (f ⟨i,other i hi⟩).property
  let Y (i) : Bag m := if hi : i ∈ A then X i else {gift i hi}
  have ya (i) (hi : i ∈ A) : Y i = X i := dif_pos hi
  have yd (i) (hi : i ∉ A) : Y i = {gift i hi} := dif_neg hi
  have paid (i) : c i < EfxTwin.V (u i) (Y i) := by
    by_cases hi : i ∈ A
    · rw [ya i hi]
      exact win i hi
    rw [yd i hi,EfxTwin.V,additive_valuation,sum_singleton]
    exact high i _ (gu i hi)
  have mix (i j) (hi : i ∈ A) (hj : j ∉ A) : Disjoint (Y i) (Y j) := by
    obtain ⟨k,sk⟩ := sub i hi
    rw [ya i hi,yd j hj]
    exact disjoint_singleton_right.mpr (fun e => disjoint_left.mp (free k) (gu j hj) (sk e))
  refine ⟨Y,?_,paid,?_,?_⟩
  · intro i j ne
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · rw [ya i hi,ya j hj]
        exact sep i hi j hj ne
      exact mix i j hi hj
    by_cases hj : j ∈ A
    · exact (mix j i hj hi).symm
    rw [yd i hi,yd j hj]
    apply disjoint_singleton_left.mpr
    intro t
    have eq : f ⟨i,other i hi⟩ = f ⟨j,other j hj⟩ := Subtype.ext (mem_singleton.mp t)
    exact ne (congrArg Subtype.val (f.injective eq))
  · intro i j _ x hx
    by_cases hj : j ∈ A
    · rw [ya j hj] at hx ⊢
      apply (test i j hj x hx).trans
      by_cases hi : i ∈ A
      · rw [if_pos hi,ya i hi]
      rw [if_neg hi]
      exact (paid i).le
    rw [yd j hj] at hx ⊢
    rw [mem_singleton.mp hx,erase_singleton]
    have e : EfxTwin.V (u i) ∅ = 0 := by rw [EfxTwin.V,additive_valuation,sum_empty]
    rw [e]
    exact (nn i).trans (paid i).le
  · intro i
    by_cases hi : i ∈ A
    · rw [ya i hi]
      exact .inl (sub i hi)
    exact .inr ⟨gift i hi,gu i hi,yd i hi⟩
