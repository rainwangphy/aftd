import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiLeafPrefixRecovery
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiForestRowsInjective
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# bonsai_leaf_substitution_rigidity

Topic: combinatorics   Node: 5c2dd37b17ac

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 in the formulation of Corollary 7.7. IN-2257. Experiment 67051. Extends bonsai_local_substitution_rigidity by a bound in the leaf count independent of forest order.

Suppose A,B are inclusive rooted ancestor orders on Fin n. A nonempty set U of d vertices with 2d<n has at most L leaves in each induced order. Assume each vertex outside U has exactly the same descendants in A and B, each sees all of U or none, and all descendants of any vertex in U remain in U in both orders. For positive M divisible by every positive integer at most L, assume d + M·2^(4L+1) ≤ n. If the d highest hook moments agree, there is a permutation fixing every exterior vertex and preserving and reflecting ancestry between A and B.
-/

namespace BonsaiLeafLocal
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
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
      congr 7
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

private theorem result {n M L : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U : Finset (Fin n)} (hd : U.Nonempty) (hn : 2 * U.card < n)
    (p : {x | x ∈ U ∧ ∀ y ∈ U, A x y → x=y}.ncard ≤ L)
    (q : {x | x ∈ U ∧ ∀ y ∈ U, B x y → x=y}.ncard ≤ L)
    (hm : 0 < M) (hl : ∀ i : ℕ, 0 < i → i ≤ L → i ∣ M)
    (hb : U.card + M * 2^(4*L+1) ≤ n)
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
      refine BonsaiLeaf.liftRow hA hB p q rfl hk.le hm hl (by omega) (he k hk) ?_ ed
      intro i hi li
      have t := ih (U.card-i) (by omega) (by omega)
      rwa [Nat.sub_sub_self li] at t
  intro m h
  by_cases e : m = 0
  · subst m; simp [bonsai_forest_row]
  · simpa only [show U.card-(U.card-m) = m by omega] using main (U.card-m) (by omega)
end
end BonsaiLeafLocal

theorem bonsai_leaf_substitution_rigidity {n M L : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U : Finset (Fin n)} (hd : U.Nonempty) (hn : 2 * U.card < n)
    (p : {x | x ∈ U ∧ ∀ y ∈ U, A x y → x=y}.ncard ≤ L)
    (q : {x | x ∈ U ∧ ∀ y ∈ U, B x y → x=y}.ncard ≤ L)
    (hm : 0 < M) (hl : ∀ i : ℕ, 0 < i → i ≤ L → i ∣ M)
    (hb : U.card + M * 2^(4*L+1) ≤ n)
    (out : ∀ x, x ∉ U → ∀ y, A x y ↔ B x y)
    (down : ∀ x ∈ U, ∀ y, A x y ∨ B x y → y ∈ U)
    (same : ∀ x, x ∉ U → ∀ u ∈ U, ∀ v ∈ U, A x u ↔ A x v)
    (he : ∀ i : ℕ, i < U.card → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∃ e : Equiv.Perm (Fin n), (∀ x, x ∉ U → e x = x) ∧
      ∀ x y, A x y ↔ B (e x) (e y) := by
  classical
  have rows := BonsaiLeafLocal.result hA hB hd hn p q hm hl hb out down same he
  obtain ⟨f,hf,af⟩ := bonsai_forest_rows_injective hA hB rfl rows
  let g := fun x => if x ∈ U then f x else x
  have a (x : Fin n) (hx : x ∈ U) : g x = f x := if_pos hx
  have b (x : Fin n) (hx : x ∉ U) : g x = x := if_neg hx
  have e (x y : Fin n) : A x y ↔ B (g x) (g y) := by
    by_cases u : x ∈ U
    · rw [a x u]
      by_cases v : y ∈ U
      · rw [a _ v]; exact af x u y v
      · rw [b _ v]
        exact iff_of_false (fun p => v (down _ u y (.inl p)))
          (fun p => v (down _ (hf.mapsTo u) y (.inr p)))
    · rw [b x u,← out x u]
      by_cases v : y ∈ U
      · rw [a y v]
        exact same _ u _ v _ (hf.mapsTo v)
      · rw [b _ v]
  have gi : Function.Injective g := by
    intro x y eq
    exact hA.2.1 _ _ ((e x y).mpr (by rw [eq]; exact hB.1 _))
      ((e y x).mpr (by rw [eq]; exact hB.1 _))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi),b,e⟩
