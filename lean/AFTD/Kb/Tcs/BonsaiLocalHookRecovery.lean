import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.BonsaiHookRowCongruence
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# bonsai_local_hook_recovery

Topic: combinatorics   Node: 9cf7500b7efd

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Experiments 66130 and 66131. Transfer lemma for bonsai_local_substitution_rigidity.

Let U be a nonempty d-vertex forest of branches grafted at a single site. Two rooted orders agree on all rows outside U. In both, descendants of vertices in U stay in U and each outside vertex is an ancestor of either all or none of U. Suppose n>2d and n≥d+M times the central binomial coefficient of order d, where M>0 is divisible by 1 through d−1. If the d largest hook moments agree, then every unweighted sample polynomial in U agrees.
-/

namespace BonsaiLocalRecovery
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V T : Finset (Fin n)}

private def extFactor (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) : Polynomial ℤ :=
  C (((Uᶜ.filter fun x => ∀ y ∈ V ∪ U, A x y).card : ℤ)) *
    X^(Uᶜ.filter fun x => ∀ y ∈ V ∪ U, ¬ A x y).card

private theorem split (down : ∀ x ∈ U, ∀ y, A x y → y ∈ U)
    (same : ∀ x, x ∉ U → ∀ u ∈ U, ∀ v ∈ U, A x u ↔ A x v)
    (vsub : V ⊆ Uᶜ) (vn : V.Nonempty) (tsub : T ⊆ U) (tn : T.Nonempty) :
    C (((univ.filter fun x => ∀ y ∈ V ∪ T, A x y).card : ℤ)) *
        (X : Polynomial ℤ)^(univ.filter fun x => ∀ y ∈ V ∪ T, ¬ A x y).card =
      extFactor A U V * X^(U.filter fun x => ∀ y ∈ T, ¬ A x y).card := by
  obtain ⟨t,ht⟩ := tn
  obtain ⟨v,hv⟩ := vn
  have pos : (univ.filter fun x => ∀ y ∈ V ∪ T, A x y) =
      (Uᶜ.filter fun x => ∀ y ∈ V ∪ U, A x y) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_compl]
    constructor
    · intro h
      have hx : x ∉ U := fun h' => mem_compl.mp (vsub hv)
        (down x h' v (h v (mem_union_left _ hv)))
      refine ⟨hx,fun y hy => ?_⟩
      rcases mem_union.mp hy with h'|h'
      · exact h _ (mem_union_left _ h')
      · exact (same x hx t (tsub ht) y h').mp (h _ (mem_union_right _ ht))
    · exact fun h y hy => h.2 y (union_subset_union (Subset.refl _) tsub hy)
  have neg : (univ.filter fun x => ∀ y ∈ V ∪ T, ¬ A x y) =
      (Uᶜ.filter fun x => ∀ y ∈ V ∪ U, ¬ A x y) ∪
      (U.filter fun x => ∀ y ∈ T, ¬ A x y) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_union,mem_compl]
    constructor
    · intro h
      by_cases hx : x ∈ U
      · exact Or.inr ⟨hx,fun y hy => h y (.inr hy)⟩
      refine Or.inl ⟨hx,fun y hy => ?_⟩
      rcases hy with h'|h'
      · exact h y (.inl h')
      · exact fun p => h t (.inr ht) ((same x hx y h' t (tsub ht)).mp p)
    · rintro (⟨_,h⟩|⟨hx,h⟩) y (hy|hy)
      · exact h y (.inl hy)
      · exact h y (.inr (tsub hy))
      · exact fun a => mem_compl.mp (vsub hy) (down x hx y a)
      · exact h y hy
  unfold extFactor
  rw [pos,neg,card_union_of_disjoint, pow_add,mul_assoc]
  exact disjoint_left.mpr fun x h₁ h₂ =>
    mem_compl.mp (mem_filter.mp h₁).1 (mem_filter.mp h₂).1

private theorem decomp (down : ∀ x ∈ U, ∀ y, A x y → y ∈ U)
    (same : ∀ x, x ∉ U → ∀ u ∈ U, ∀ v ∈ U, A x u ↔ A x v)
    {m : ℕ} (hm : U.card < m) (hm' : Uᶜ.card < m) :
    bonsai_hook_row A m =
    ∑ V ∈ Uᶜ.powerset, extFactor A U V * bonsai_forest_row A U (m-V.card) := by
  unfold bonsai_hook_row
  rw [← sum_fiberwise_of_maps_to (g:=fun S => S \ U) (t:=Uᶜ.powerset) _ _]
  · refine sum_congr rfl ?_
    intro V hv
    have vs := mem_powerset.mp hv
    have lt := (card_le_card vs).trans_lt hm'
    unfold bonsai_forest_row
    rw [mul_sum]
    symm
    refine sum_bij (fun T _ => V ∪ T) ?_ ?_ ?_ ?_
    · intro T ht
      obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
      have dj : Disjoint V T := disjoint_left.mpr fun x h h' => mem_compl.mp (vs h) (ts h')
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
      · rw [card_union_of_disjoint dj,tc]; omega
      · ext x
        simp only [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_right (fun a => h.2 (ts a)),
          fun h => ⟨.inl h,mem_compl.mp (vs h)⟩⟩
    · intro T ht R hr h
      have ts := (mem_powersetCard.mp ht).1
      have rs := (mem_powersetCard.mp hr).1
      ext x
      by_cases p : x ∈ V
      · exact iff_of_false (fun i => mem_compl.mp (vs p) (ts i))
          (fun i => mem_compl.mp (vs p) (rs i))
      · simpa [p] using (show x ∈ V ∪ T ↔ x ∈ V ∪ R by rw [h])
    · intro S hs
      obtain ⟨sm,ev⟩ := mem_filter.mp hs
      have eq : V ∪ (S ∩ U) = S := by rw [← ev]; ext; simp; tauto
      have dj : Disjoint V (S ∩ U) := disjoint_left.mpr fun x h h' =>
        mem_compl.mp (vs h) (mem_inter.mp h').2
      have co := (mem_powersetCard.mp sm).2
      have cc := card_union_of_disjoint dj
      rw [eq,co] at cc
      exact ⟨_,mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩,eq⟩
    · intro T ht
      obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
      have ub := card_le_card ts
      rw [← split down same vs (card_pos.mp (by omega)) ts (card_pos.mp (by omega))]
      congr 7 <;> first | exact Subsingleton.elim _ _ | (ext; simp)
  · exact fun S _ => mem_powerset.mpr fun x h => mem_compl.mpr (mem_sdiff.mp h).2

private theorem full (hA : is_bonsai_ancestor_order A)
    (down : ∀ x ∈ U, ∀ y, A x y → y ∈ U) (hn : U.card < n) :
    extFactor A U Uᶜ = 1 := by
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have ro : r ∉ U := by
    intro h
    have e : U = univ := eq_univ_of_forall fun y => down r h y (hr y)
    rw [e,card_univ,Fintype.card_fin] at hn
    omega
  have a : (Uᶜ.filter fun x => ∀ y ∈ Uᶜ ∪ U, A x y) = {r} := by
    ext x
    simp only [mem_filter,mem_compl,mem_singleton]
    exact ⟨fun h => hA.2.1 _ _ (h.2 r (mem_union_left _ (mem_compl.mpr ro))) (hr x),by rintro rfl; exact ⟨ro,fun y _ => hr y⟩⟩
  have b : (Uᶜ.filter fun x => ∀ y ∈ Uᶜ ∪ U, ¬ A x y) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x h => (mem_filter.mp h).2 x (mem_union_left _ (mem_filter.mp h).1) (hA.1 x)
  rw [extFactor,a,b]; simp

private theorem bounds (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (r j : ℕ) :
    0 ≤ (bonsai_forest_row A U r).coeff j ∧
    (bonsai_forest_row A U r).coeff j ≤ (U.card.choose (U.card/2):ℤ) := by
  unfold bonsai_forest_row
  rw [finsetSum_coeff]
  constructor
  · apply sum_nonneg
    intro S _
    rw [coeff_X_pow]; split <;> norm_num
  calc
    _ ≤ ∑ _S ∈ U.powersetCard r, (1:ℤ) := by
      refine sum_le_sum fun S _ => ?_
      rw [coeff_X_pow]; split <;> norm_num
    _ = (U.card.choose r:ℤ) := by simp [card_powersetCard]
    _ ≤ _ := by exact_mod_cast Nat.choose_le_middle _ _

private theorem zero (hA : is_bonsai_ancestor_order A)
    {r j : ℕ} (hj : U.card-r < j) :
    (bonsai_forest_row A U r).coeff j = 0 := by
  unfold bonsai_forest_row
  rw [finsetSum_coeff]
  refine sum_eq_zero fun S hs => ?_
  obtain ⟨ss,sc⟩ := mem_powersetCard.mp hs
  have b : (U.filter fun x => ∀ y ∈ S, ¬ A x y) ⊆ U \ S := by
    exact fun x h => mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun h' =>
      (mem_filter.mp h).2 x h' (hA.1 x)⟩
  have e := card_le_card b
  rw [card_sdiff_of_subset ss,sc] at e
  rw [coeff_X_pow,if_neg (by omega)]

private theorem rigid {a b : ℤ} {D M w : ℕ} (p : 0 < M) (h : M*w < D)
    (ha : 0 ≤ a ∧ a ≤ w) (hb : 0 ≤ b ∧ b ≤ w)
    (dvd : (D:ℤ) ∣ (M:ℤ)*(a-b)) : a = b := by
  have x : |a-b| ≤ (w:ℤ) := abs_le.mpr (by omega)
  have y : |(M:ℤ)*(a-b)| < (D:ℤ) := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg M)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left x (by positivity))
      (by exact_mod_cast h)
  have r : (M:ℤ)*(a-b) = 0 := by
    by_contra hn
    exact (not_le_of_gt y) (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr dvd))
  exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (by positivity))

private theorem result {n M : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U : Finset (Fin n)} (hd : U.Nonempty) (hn : 2 * U.card < n)
    (hm : 0 < M) (hl : ∀ i : ℕ, 0 < i → i < U.card → i ∣ M)
    (hb : U.card + M * U.card.choose (U.card / 2) ≤ n)
    (out : ∀ x, x ∉ U → ∀ y, A x y ↔ B x y)
    (down : ∀ x ∈ U, ∀ y, A x y ∨ B x y → y ∈ U)
    (same : ∀ x, x ∉ U → ∀ u ∈ U, ∀ v ∈ U, A x u ↔ A x v)
    (he : ∀ i : ℕ, i < U.card → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∀ m : ℕ, m ≤ U.card → bonsai_forest_row A U m = bonsai_forest_row B U m := by
  have c : Uᶜ.card = n - U.card := by rw [card_compl,Fintype.card_fin]
  have da : ∀ x ∈ U, ∀ y, A x y → y ∈ U := fun x hx y h => down x hx y (.inl h)
  have db : ∀ x ∈ U, ∀ y, B x y → y ∈ U := fun x hx y h => down x hx y (.inr h)
  have sb : ∀ x, x ∉ U → ∀ u ∈ U, ∀ v ∈ U, B x u ↔ B x v :=
    fun x hx u hu v hv => (out x hx u).symm.trans ((same x hx u hu v hv).trans (out x hx v))
  have eq (V : Finset (Fin n)) : extFactor B U V = extFactor A U V := by
    unfold extFactor
    have a : (Uᶜ.filter fun x => ∀ y ∈ V ∪ U, B x y) =
        (Uᶜ.filter fun x => ∀ y ∈ V ∪ U, A x y) := by
      refine filter_congr fun x hx => ?_
      simp only [out x (mem_compl.mp hx)]
    have b : (Uᶜ.filter fun x => ∀ y ∈ V ∪ U, ¬ B x y) =
        (Uᶜ.filter fun x => ∀ y ∈ V ∪ U, ¬ A x y) := by
      refine filter_congr fun x hx => ?_
      simp only [out x (mem_compl.mp hx)]
    rw [a,b]
  have main (k : ℕ) (hk : k < U.card) :
      bonsai_forest_row A U (U.card-k) = bonsai_forest_row B U (U.card-k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have ed : bonsai_hook_row A (n-k) - bonsai_hook_row B (n-k) =
          bonsai_forest_row A U (U.card-k) - bonsai_forest_row B U (U.card-k) := by
        rw [decomp da same (by omega) (by omega),decomp db sb (by omega) (by omega)]
        simp_rw [eq]
        rw [← sum_sub_distrib, sum_eq_single_of_mem Uᶜ (mem_powerset.mpr (Subset.refl _))]
        · rw [full hA da (by omega),one_mul,one_mul,show n-k-Uᶜ.card=U.card-k by omega]
        intro V hv ne
        have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hv,ne⟩)
        let r := n-k-V.card
        by_cases big : U.card < r
        · have z : U.powersetCard (n-k-V.card) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro S hs
            obtain ⟨ts,sc⟩ := mem_powersetCard.mp hs
            exact big.not_ge (by have := card_le_card ts; omega)
          simp [bonsai_forest_row,z]
        · have p := ih (U.card-r) (by omega) (by omega)
          rw [show U.card-(U.card-r) = n-k-V.card by omega] at p
          rw [p,sub_self]
      have diff (j : ℕ) : (bonsai_hook_row A (n-k)).coeff j - (bonsai_hook_row B (n-k)).coeff j =
          (bonsai_forest_row A U (U.card-k)).coeff j - (bonsai_forest_row B U (U.card-k)).coeff j := by
        rw [← coeff_sub,ed,coeff_sub]
      apply Polynomial.ext
      intro j
      induction j using Nat.strong_induction_on with
      | h j ind =>
        by_cases hj : j ≤ k
        · have dv := bonsai_hook_row_congruence (m:=n-k) (j:=j) (L:=M) hA hB
            (by omega) (by omega) (by omega) (fun i hi hi' => hl i hi (by omega))
            (he k hk) (fun i hi => sub_eq_zero.mp (by rw [diff,ind i hi,sub_self]))
          rw [diff] at dv
          exact rigid hm (by omega) (bounds _ _ _ _) (bounds _ _ _ _) dv
        · rw [zero hA (by omega),zero hB (by omega)]
  intro m h
  by_cases e : m = 0
  · subst m; simp [bonsai_forest_row]
  · simpa only [show U.card-(U.card-m) = m by omega] using main (U.card-m) (by omega)
end
end BonsaiLocalRecovery

theorem bonsai_local_hook_recovery {n M : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U : Finset (Fin n)} (hd : U.Nonempty) (hn : 2 * U.card < n)
    (hm : 0 < M) (hl : ∀ i : ℕ, 0 < i → i < U.card → i ∣ M)
    (hb : U.card + M * U.card.choose (U.card / 2) ≤ n)
    (out : ∀ x, x ∉ U → ∀ y, A x y ↔ B x y)
    (down : ∀ x ∈ U, ∀ y, A x y ∨ B x y → y ∈ U)
    (same : ∀ x, x ∉ U → ∀ u ∈ U, ∀ v ∈ U, A x u ↔ A x v)
    (he : ∀ i : ℕ, i < U.card → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∀ m : ℕ, m ≤ U.card → bonsai_forest_row A U m = bonsai_forest_row B U m := by
  exact BonsaiLocalRecovery.result hA hB hd hn hm hl hb out down same he
