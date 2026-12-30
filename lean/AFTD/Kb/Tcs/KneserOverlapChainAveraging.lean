import AFTD.Prelude

/-!
# kneser_overlap_chain_averaging

Topic: combinatorics   Node: 38a864594edb

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

Let f label all subsets of a d-point set with values in any type. Along every one-point extension its two labels satisfy a relation R in that order. Require the labels on the exact middle layer to agree when d is even. When d is odd require R from each lower middle set to its complement. For any natural cost w depending on rank and the two labels of a subset and its complement, there is a sequence g on ranks with R at each adjacent step, realizing each pair g(j),g(d−j) on a complementary pair at rank j. Its total cost weighted by the corresponding binomial coefficients is at most the original total over subsets.
-/

open Finset in
theorem kneser_overlap_chain_averaging {α : Type*} {d : ℕ}
    (f : Finset (Fin d) → α) (R : α → α → Prop) (w : ℕ → α → α → ℕ)
    (step : ∀ U V : Finset (Fin d), U ⊆ V → V.card = U.card + 1 → R (f U) (f V))
    (even : ∀ U V : Finset (Fin d), 2*U.card = d → 2*V.card = d → f U = f V)
    (odd : ∀ U : Finset (Fin d), 2*U.card+1 = d → R (f U) (f Uᶜ)) :
    ∃ g : ℕ → α, (∀ j, j < d → R (g j) (g (j+1))) ∧
      (∀ j, j ≤ d → ∃ U : Finset (Fin d), U.card = j ∧ g j = f U ∧ g (d-j) = f Uᶜ) ∧
      (∑ j ∈ range (d+1), d.choose j * w j (g j) (g (d-j))) ≤
        ∑ U : Finset (Fin d), w U.card (f U) (f Uᶜ) := by
  classical
  let A (j : ℕ) := (univ : Finset (Fin d)).filter (fun i => i.val < j)
  have ca (j : ℕ) (h : j ≤ d) : (A j).card = j := by
    have e : (A j).map Fin.valEmbedding = range j := by
      ext n
      simp only [mem_map, A, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      · intro hn
        exact ⟨⟨n,hn.trans_le h⟩,hn,rfl⟩
    simpa using congrArg Finset.card e
  have inc (j : ℕ) : A j ⊆ A (j+1) :=
    fun _ h => mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt (mem_filter.mp h).2⟩
  let B (σ : Equiv.Perm (Fin d)) (j : ℕ) := (A j).map σ.toEmbedding
  let U (σ : Equiv.Perm (Fin d)) (j : ℕ) := if 2*j ≤ d then B σ j else (B σ (d-j))ᶜ
  have cb (σ : Equiv.Perm (Fin d)) (j : ℕ) (h : j ≤ d) :
      (B σ j).card = j := by unfold B; rw [card_map, ca j h]
  have cc (X : Finset (Fin d)) : Xᶜ.card = d-X.card := by rw [card_compl,Fintype.card_fin]
  have cu (σ : Equiv.Perm (Fin d)) (j : ℕ) (h : j ≤ d) :
      (U σ j).card = j := by
    unfold U
    split
    · exact cb _ _ h
    rw [cc,cb _ _ (Nat.sub_le _ _)]
    omega
  have pair (σ : Equiv.Perm (Fin d)) (j : ℕ) (h : j ≤ d) :
      f (U σ (d-j)) = f (U σ j)ᶜ := by
    by_cases e : 2*j = d
    · apply even
      · rw [cu _ _ (Nat.sub_le _ _)]
        omega
      rw [cc,cu _ _ h]
      omega
    unfold U
    split_ifs <;> first | omega | simp [Nat.sub_sub_self h]
  have along (σ : Equiv.Perm (Fin d)) (j : ℕ) (h : j < d) :
      R (f (U σ j)) (f (U σ (j+1))) := by
    have sub (i : ℕ) : B σ i ⊆ B σ (i+1) := map_subset_map.mpr (inc i)
    by_cases lo : 2*(j+1) ≤ d
    · apply step
      · simpa only [U,if_pos lo,if_pos (show 2*j ≤ d by omega)] using sub j
      rw [cu _ _ h,cu _ _ h.le]
    by_cases mid : 2*j+1 = d
    · rw [show j+1 = d-j by omega,pair _ _ h.le]
      exact odd _ (by rw [cu _ _ h.le]; omega)
    have high : f (U σ j) = f (B σ (d-j))ᶜ := by
      unfold U
      split
      · apply even
        · rw [cb _ _ h.le]; omega
        rw [cc,cb _ _ (Nat.sub_le _ _)]
        omega
      rfl
    rw [high, show U σ (j+1) = (B σ (d-(j+1)))ᶜ from if_neg lo]
    apply step
    · exact compl_le_compl (by simpa only [show d-(j+1)+1 = d-j by omega] using sub (d-(j+1)))
    rw [cc,cc,cb _ _ (Nat.sub_le _ _),cb _ _ (Nat.sub_le _ _)]
    omega
  have move (X Y : Finset (Fin d)) (e : X.card = Y.card) :
      ∃ π : Equiv.Perm (Fin d), X.map π.toEmbedding = Y := by
    let E : {x // x ∈ X} ≃ {x // x ∈ Y} := equivOfCardEq e
    let F : {x // x ∉ X} ≃ {x // x ∉ Y} := Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      simp [e])
    let π := Equiv.subtypeCongr E F
    refine ⟨π,eq_of_subset_of_card_le ?_ (by rw [card_map,e])⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change π x ∈ Y
    have ep : π x = (E ⟨x,hx⟩).val := by
      simp [π,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hx]
    rw [ep]
    exact (E ⟨x,hx⟩).property
  let W (X : Finset (Fin d)) := w X.card (f X) (f Xᶜ)
  let C (σ : Equiv.Perm (Fin d)) := ∑ X : Finset (Fin d), W (U σ X.card)
  have spread (X : Finset (Fin d)) : (∑ σ : Equiv.Perm (Fin d), W (U σ X.card)) =
      ∑ σ : Equiv.Perm (Fin d), W (X.map σ.toEmbedding) := by
    have h : X.card ≤ d := by simpa using card_le_univ X
    let I := U (Equiv.refl _) X.card
    obtain ⟨π,e⟩ := move X I (cu (Equiv.refl _) X.card h).symm
    refine Fintype.sum_equiv (Equiv.mulRight π) _ _ (fun σ => ?_)
    change W (U σ X.card) = W (X.map (π.trans σ).toEmbedding)
    rw [show X.map (π.trans σ).toEmbedding = (X.map π.toEmbedding).map σ.toEmbedding
      from (map_map π.toEmbedding σ.toEmbedding X).symm,e]
    have comp (V : Finset (Fin d)) : Vᶜ.map σ.toEmbedding = (V.map σ.toEmbedding)ᶜ := by
      ext i
      obtain ⟨z,rfl⟩ := σ.surjective i
      simp
    unfold I U B
    split <;> simp [comp]
  have tot : (∑ σ : Equiv.Perm (Fin d), C σ) =
      ∑ _σ : Equiv.Perm (Fin d), ∑ X : Finset (Fin d), W X := by
    unfold C
    rw [sum_comm]
    simp_rw [spread]
    rw [sum_comm]
    exact sum_congr rfl (fun σ _ => Equiv.sum_comp σ.finsetCongr W)
  obtain ⟨σ,hs⟩ : ∃ σ : Equiv.Perm (Fin d), C σ ≤ ∑ X : Finset (Fin d), W X := by
    by_contra! none
    exact tot.not_gt (sum_lt_sum_of_nonempty univ_nonempty (fun σ _ => none σ))
  refine ⟨fun j => f (U σ j),along σ,fun j hj => ⟨U σ j,cu σ j hj,rfl,pair σ j hj⟩,
    le_trans ?_ hs⟩
  unfold C
  rw [← powerset_univ,sum_powerset,card_univ,Fintype.card_fin]
  refine sum_le_sum (fun j hj => ?_)
  rw [sum_powersetCard j _ (fun i => W (U σ i)), smul_eq_mul,card_univ,Fintype.card_fin]
  have h : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [W,cu σ j h,pair σ j h,le_refl]
