import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestFamilySignature
import AFTD.Kb.Tcs.BonsaiForestFamilyEval
import AFTD.Kb.Tcs.BonsaiBackgroundCopies
import AFTD.Kb.Tcs.BonsaiRootCopyEstimate
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_background_high_polynomial

Topic: combinatorics   Node: 896277aed16a

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for reconstruction under repeated forest grafting with a fixed background.

For two pairs of forests induced in rooted ancestor orders, suppose that for infinitely many copy counts k the rooted constructions with those backgrounds and counts have equal hook moments at every order above a fixed cutoff M up to their common tree size. For every real parameter z the difference of the corresponding weighted power integrals equals a polynomial in k for all natural k. Weights come from the respective backgrounds and bases from the repeated blocks.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiCounts
open Polynomial Finset
noncomputable section
local notation "R" => Polynomial ℝ
local notation "S" => Polynomial (Polynomial ℝ)

def it : S →ₗ[R] R :=
  Polynomial.lsum (fun n => (C (1 / ((n:ℝ)+1))) • (LinearMap.id : R →ₗ[R] R))

lemma iteVal (P : S) (z : ℝ) :
    (it P).eval z = ∫ x in (0:ℝ)..1, (P.map (evalRingHom z)).eval x := by
  induction P using Polynomial.induction_on' with
  | add p q a b =>
    rw [map_add,eval_add,a,b,Polynomial.map_add]
    simp only [eval_add]
    rw [intervalIntegral.integral_add
      ((p.map (evalRingHom z)).continuous.intervalIntegrable _ _)
      ((q.map (evalRingHom z)).continuous.intervalIntegrable _ _)]
  | monomial n a =>
    have e : it (monomial n a) = C (1 / ((n:ℝ)+1)) * a := by
      change (monomial n a : S).sum (fun m c => C (1 / ((m:ℝ)+1)) * c) = _
      rw [sum_monomial_index _ _ (by simp)]
    rw [e,eval_mul,eval_C,map_monomial]
    simp only [eval_monomial,coe_evalRingHom]
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp [mul_comm]

lemma counts (P B : S) (pz : P.map (evalRingHom (0:ℝ)) = 1) (m : ℕ) :
    ∃ p : R, ∀ k : ℕ, p.eval (k:ℝ) = (it (B*P^k)).coeff m := by
  have div : C (X:R) ∣ P-1 := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    change evalRingHom (0:ℝ) _ = _
    rw [←coeff_map,Polynomial.map_sub,pz,Polynomial.map_one,sub_self,coeff_zero]
  let f := fun j : ℕ => (it (B*(P-1)^j)).coeff m
  have bound (j : ℕ) (hj : m < j) : f j = 0 := by
    have dv : X^j ∣ it (B*(P-1)^j) := by
      obtain ⟨T,t⟩ := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd div j) B
      rw [t,←map_pow,←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
      exact dvd_mul_right _ _
    exact X_pow_dvd_iff.mp dv _ hj
  refine ⟨∑ j ∈ range (m+1), C (f j) * (descPochhammer ℝ j * C (1 / (j.factorial:ℝ))),?_⟩
  intro k
  have same : (∑ j ∈ range (m+1), f j * (k.choose j:ℝ)) =
      ∑ j ∈ range (k+1), f j * (k.choose j:ℝ) := by
    rcases le_total m k with u|u
    · apply sum_subset (range_mono (Nat.succ_le_succ u))
      intro j _ ne
      rw [bound j (by rw [mem_range] at ne; omega),zero_mul]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ u))
    intro j _ ne
    rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at ne; omega),Nat.cast_zero,mul_zero]
  apply Eq.trans _ (same.trans _)
  · rw [eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul,eval_mul,eval_C,eval_C,Nat.cast_choose_eq_descPochhammer_div]
    ring
  have eq : P^k = ∑ j ∈ range (k+1), (P-1)^j * (k.choose j : S) := by
    simpa only [sub_add_cancel,one_pow,mul_one] using add_pow (P-1) (1:S) k
  rw [eq,mul_sum,map_sum,finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [←mul_assoc,mul_comm _ (k.choose j:S),←nsmul_eq_mul,map_nsmul]
  simp [f,nsmul_eq_mul,mul_comm]

lemma polynomial (T : Set ℕ) (hi : T.Infinite) (f : ℕ → R) (M : ℕ)
    (p : ∀ m : ℕ, ∃ h : R, ∀ k : ℕ, h.eval (k:ℝ) = (f k).coeff m)
    (bound : ∀ k ∈ T, ∀ m : ℕ, M < m → ((1+X)*f k).coeff m = 0)
    (z : ℝ) : ∃ h : R, ∀ k : ℕ, (f k).eval z = h.eval (k:ℝ) := by
  choose q h using p
  have inf : ((fun n : ℕ => (n:ℝ)) '' T).Infinite := hi.image Nat.cast_injective.injOn
  have nz : (1+X:R) ≠ 0 := by intro e; have := congrArg (eval 0) e; simp at this
  have ub (k : ℕ) (hk : k ∈ T) : (f k).natDegree ≤ M := by
    by_cases u : f k = 0
    · simp [u]
    exact le_trans (natDegree_le_of_dvd (dvd_mul_left _ _) (mul_ne_zero nz u))
      (natDegree_le_iff_coeff_eq_zero.mpr (bound k hk))
  have all (k : ℕ) : (f k).natDegree ≤ M := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    have v : q m = 0 := by
      apply eq_of_infinite_eval_eq
      apply inf.mono
      rintro _ ⟨i,hi,rfl⟩
      rw [Set.mem_setOf_eq,h,eval_zero]
      exact coeff_eq_zero_of_natDegree_lt ((ub i hi).trans_lt hm)
    rw [←h,v,eval_zero]
  refine ⟨∑ j ∈ range (M+1), q j * C (z^j),fun k => ?_⟩
  rw [(f k).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (all k)),eval_finsetSum,eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X,h]

end
end BonsaiCounts
namespace BonsaiBackground
open Polynomial Finset MeasureTheory
open scoped Classical
noncomputable section
variable {n N k : ℕ} {A : Fin n → Fin n → Prop} {R : Fin N → Fin N → Prop}
  {U W T : Finset (Fin n)} {V : Finset (Fin N)}

private def hull (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) :=
  U.filter fun x => ∃ y ∈ S, A x y
private def allup (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  univ.filter fun x => ∀ y ∈ S, A x y
private def apart (A : Fin n → Fin n → Prop) (U W : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ W, ¬ A x y ∧ ¬ A y x
private def form (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (z : ℝ) : Polynomial ℝ :=
  ∑ S ∈ U.powerset, C (z^S.card) * X^(hull A U S).card

private theorem match_form {e : Fin n → Fin N} (h : Set.BijOn e (↑U) (↑V))
    (a : ∀ x ∈ U, ∀ y ∈ U, A x y ↔ R (e x) (e y)) (z : ℝ) :
    form R V z = form A U z := by
  have p : U.image e = V := by
    apply Finset.coe_injective
    rw [coe_image,h.image_eq]
  subst V
  rw [form,form,powerset_image,sum_image (image_injOn_powerset_of_injOn h.injOn)]
  refine sum_congr rfl fun S hs => ?_
  have s := mem_powerset.mp hs
  have he : hull R (U.image e) (S.image e) = (hull A U S).image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨hu,y,hy,t⟩ := mem_filter.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,w,hw,(a _ hv _ (s hw)).mpr t⟩,rfl⟩
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨u,y,hy,t⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_image_of_mem _ u,e y,mem_image_of_mem _ hy,(a _ u _ (s hy)).mp t⟩
  rw [he,card_image_of_injOn (h.injOn.mono (show (↑S : Set (Fin n)) ⊆ ↑U from s)),
    card_image_of_injOn (h.injOn.mono (show (↑(hull A U S) : Set (Fin n)) ⊆ ↑U from filter_subset _ _))]

private theorem mul_form (a : apart A U W) (d : Disjoint U W) (z : ℝ) :
    form A (U ∪ W) z = form A U z * form A W z := by
  have un {S T : Finset (Fin n)} (s : S ⊆ U) (t : T ⊆ W) :
      (S ∪ T) ∩ U = S ∧ (S ∪ T) ∩ W = T := by
    constructor
    · ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun h => h.1.resolve_right (fun p => disjoint_left.mp d h.2 (t p)),
        fun h => ⟨.inl h,s h⟩⟩
    · ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun h => h.1.resolve_left (fun p => disjoint_left.mp d (s p) h.2),
        fun h => ⟨.inr h,t h⟩⟩
  unfold form
  rw [sum_mul_sum,← sum_product']
  symm
  refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨s,t⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp s) (mem_powerset.mp t))
  · intro p hp q hq he
    obtain ⟨s,t⟩ := mem_product.mp hp
    obtain ⟨u,v⟩ := mem_product.mp hq
    obtain ⟨e,f⟩ := un (mem_powerset.mp s) (mem_powerset.mp t)
    obtain ⟨g,h⟩ := un (mem_powerset.mp u) (mem_powerset.mp v)
    rw [he] at e f
    exact Prod.ext (e.symm.trans g) (f.symm.trans h)
  · intro S hs
    refine ⟨(S ∩ U,S ∩ W),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr (mem_powerset.mp hs))
  · rintro ⟨S,T⟩ hp
    have s : S ⊆ U := mem_powerset.mp (mem_product.mp hp).1
    have t : T ⊆ W := mem_powerset.mp (mem_product.mp hp).2
    have ds : Disjoint S T := d.mono s t
    have dm : Disjoint (hull A U S) (hull A W T) :=
      d.mono (filter_subset _ _) (filter_subset _ _)
    have eq : hull A (U ∪ W) (S ∪ T) = hull A U S ∪ hull A W T := by
      ext x
      simp only [hull,mem_filter,mem_union]
      constructor
      · rintro ⟨hx|hx,y,hy|hy,h⟩
        · exact .inl ⟨hx,y,hy,h⟩
        · exact ((a x hx y (t hy)).1 h).elim
        · exact ((a y (s hy) x hx).2 h).elim
        · exact .inr ⟨hx,y,hy,h⟩
      · rintro (⟨hx,y,hy,h⟩|⟨hx,y,hy,h⟩)
        · exact ⟨.inl hx,y,.inl hy,h⟩
        · exact ⟨.inr hx,y,.inr hy,h⟩
    simp only [eq,card_union_of_disjoint dm,card_union_of_disjoint ds,pow_add,map_mul]
    ring

private theorem blocks (D : Fin k → Finset (Fin N)) (dis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (cl : ∀ i, ∀ x ∈ D i, ∀ y, R x y → y ∈ D i)
    (J : Finset (Fin k)) (z : ℝ) :
    form R (J.biUnion D) z = ∏ i ∈ J, form R (D i) z := by
  induction J using Finset.induction_on with
  | empty => simp [form,hull]
  | @insert i J hi ih =>
    have dj : Disjoint (D i) (J.biUnion D) := by
      refine disjoint_left.mpr fun x hx h => ?_
      obtain ⟨j,hj,p⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (dis i j (by rintro rfl; contradiction)) hx p
    have ap : apart R (D i) (J.biUnion D) := by
      intro x hx y hy
      obtain ⟨j,hj,p⟩ := mem_biUnion.mp hy
      have a := disjoint_left.mp (dis i j (by rintro rfl; contradiction))
      exact ⟨fun r => a (cl i _ hx _ r) p,fun r => a hx (cl j _ p _ r)⟩
    rw [biUnion_insert,mul_form ap dj,ih,prod_insert hi]

private def top (R : Fin N → Fin N → Prop) (S : Finset (Fin N)) (z : ℝ) :=
  z^S.card / ((hull R univ S).card : ℝ)

private theorem integrate {r : Fin N} (hr : ∀ x, R r x) (hR : is_bonsai_ancestor_order R)
    (z : ℝ) : 1 + ∑ S ∈ (univ : Finset (Fin N)).powerset, top R S z =
      (1+z) * ∫ x in (0:ℝ)..1, (form R (univ.erase r) z).eval x := by
  let D := (univ : Finset (Fin N)).erase r
  let f := fun S : Finset (Fin N) => z^S.card / ((hull R D S).card + 1 : ℝ)
  have it : (∫ x in (0:ℝ)..1, (form R D z).eval x) = ∑ S ∈ D.powerset, f S := by
    simp only [form,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun S _ => ?_
      rw [intervalIntegral.integral_const_mul,integral_pow]
      simp [f,div_eq_mul_inv]
    · intro S _
      exact (by fun_prop : Continuous (fun x : ℝ => z^S.card * x^(hull R D S).card)).intervalIntegrable _ _
  have up (x : Fin N) (h : R x r) : x = r := hR.2.1 _ _ h (hr x)
  have rn : r ∉ D := notMem_erase _ _
  have size (S : Finset (Fin N)) (ne : S.Nonempty) :
      (hull R univ S).card = (hull R D S).card + 1 := by
    have eq : hull R univ S = insert r (hull R D S) := by
      ext x
      by_cases c : x = r
      · subst x
        obtain ⟨y,hy⟩ := ne
        exact iff_of_true (mem_filter.mpr ⟨mem_univ _,y,hy,hr _⟩) (mem_insert_self _ _)
      · simp [hull,D,c]
    have nn : r ∉ hull R D S := fun h => rn (mem_filter.mp h).1
    rw [eq,card_insert_of_notMem nn]
  have eq (S : Finset (Fin N)) (ne : S.Nonempty) : top R S z = f S := by
    simp [top,f,size S ne]
  have ins : (∑ S ∈ D.powerset, top R (insert r S) z) = z * ∑ S ∈ D.powerset, f S := by
    rw [mul_sum]
    refine sum_congr rfl fun S hs => ?_
    have a : hull R D (insert r S) = hull R D S := by
      ext x
      simp only [hull,mem_filter,mem_insert]
      constructor
      · rintro ⟨hx,y,rfl|hy,h⟩
        · exact ((mem_erase.mp hx).1 (up _ h)).elim
        · exact ⟨hx,y,hy,h⟩
      · exact fun ⟨hx,y,hy,h⟩ => ⟨hx,y,.inr hy,h⟩
    rw [eq _ (insert_nonempty _ _)]
    unfold f
    rw [a,card_insert_of_notMem (fun h => rn (mem_powerset.mp hs h)),pow_succ',mul_div_assoc]
  have corr : (∑ S ∈ D.powerset, f S) - (∑ S ∈ D.powerset, top R S z) = 1 := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp [top,f,hull]
    · intro S _ ne; rw [eq _ (nonempty_iff_ne_empty.mpr ne),sub_self]
  have all : (univ : Finset (Fin N)).powerset = (insert r D).powerset := by
    rw [show insert r D = univ from insert_erase (mem_univ _)]
  rw [all,sum_powerset_insert rn,ins,it,add_mul,one_mul]
  linarith


private theorem high {n N k : ℕ} {A : Fin n → Fin n → Prop}
    {U V : Finset (Fin n)} {R : Fin N → Fin N → Prop}
    (t : bonsai_background_copies A U V k R) (m : ℕ) (a : U.card < m) (b : V.card < m) :
    ((1+X)*BonsaiCounts.it (bonsai_forest_family A V * (bonsai_forest_family A U)^k)).coeff m =
      (bonsai_hook_moment R m : ℝ) := by
  obtain ⟨hR,_,r,hr,W,cover,dj,cl,iso⟩ := t
  have eq : (1+X)*BonsaiCounts.it (bonsai_forest_family A V * (bonsai_forest_family A U)^k) =
      1 + ∑ S ∈ (univ : Finset (Fin N)).powerset,
        C (1 / ((hull R univ S).card:ℝ)) * X^S.card := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_univ (α:=ℝ)).mono
    intro z _
    have pr := blocks W dj cl univ z
    have tr (i : Fin (k+1)) : form R (W i) z = form A (if i=0 then V else U) z := by
      obtain ⟨e,h,u⟩ := iso i
      exact match_form h u z
    rw [cover] at pr
    simp_rw [tr] at pr
    rw [Fin.prod_univ_succ] at pr
    simp at pr
    have p := integrate hr hR z
    rw [pr] at p
    change _ = (1+z) * ∫ x in (0:ℝ)..1,
      (bonsai_forest_transform A V z * (bonsai_forest_transform A U z)^k).eval x at p
    rw [Set.mem_setOf_eq,eval_mul,eval_add,eval_one,eval_X,BonsaiCounts.iteVal,Polynomial.map_mul,
      Polynomial.map_pow,bonsai_forest_family_eval,bonsai_forest_family_eval,←p,eval_add,eval_one,
      eval_finsetSum]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [top,eval_mul,eval_C,eval_pow,eval_X,one_div,div_eq_mul_inv,mul_comm]
  rw [eq,coeff_add,coeff_one,if_neg (by omega),zero_add,finsetSum_coeff,bonsai_hook_moment,
    Rat.cast_sum,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun S hs => ?_
  rw [coeff_C_mul_X_pow]
  by_cases he : S.card = m
  · rw [if_pos he.symm,if_pos he]
    have ca : {u : Fin N | ∀ v ∈ S, R u v} = {r} := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]
      refine ⟨fun e => ?_,fun e v _ => e.symm ▸ hr v⟩
      by_contra ne
      have d : x ∈ univ.biUnion W := by rw [cover]; exact mem_erase.mpr ⟨ne,mem_univ _⟩
      obtain ⟨i,_,hx⟩ := mem_biUnion.mp d
      have sub : S ⊆ W i := fun y hy => cl i x hx y (e _ hy)
      obtain ⟨g,h,_⟩ := iso i
      have eg : (if i = 0 then V else U).image g = W i := by
        apply Finset.coe_injective
        rw [coe_image,h.image_eq]
      have c := card_le_card sub
      rw [←eg,he] at c
      have l := c.trans card_image_le
      split at l <;> omega
    have hu : {u : Fin N | ∃ v ∈ S, R u v} = (↑(hull R univ S) : Set (Fin N)) := by
      ext; simp [hull]
    rw [ca,hu,Set.ncard_coe_finset,Set.ncard_singleton]
    push_cast
    <;> rfl
  rw [if_neg (Ne.symm he),if_neg he]

end
end BonsaiBackground

theorem bonsai_background_high_polynomial {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U V Y Z : Finset (Fin n)} (M : ℕ) (T : Set ℕ) (hi : T.Infinite)
    (he : ∀ k ∈ T, ∃ N : ℕ, ∃ R S : Fin N → Fin N → Prop,
      bonsai_background_copies A U V k R ∧ bonsai_background_copies B Y Z k S ∧
      ∀ m : ℕ, M < m → m ≤ N → bonsai_hook_moment R m = bonsai_hook_moment S m) :
    ∀ z : ℝ, ∃ p : Polynomial ℝ, ∀ k : ℕ,
      (∫ x in (0:ℝ)..1, (bonsai_forest_transform A V z).eval x *
        ((bonsai_forest_transform A U z).eval x)^k) -
      (∫ x in (0:ℝ)..1, (bonsai_forest_transform B Z z).eval x *
        ((bonsai_forest_transform B Y z).eval x)^k) = p.eval (k:ℝ) := by
  let f := fun k : ℕ => BonsaiCounts.it (bonsai_forest_family A V * (bonsai_forest_family A U)^k) -
    BonsaiCounts.it (bonsai_forest_family B Z * (bonsai_forest_family B Y)^k)
  have pol (m : ℕ) : ∃ h : Polynomial ℝ, ∀ k : ℕ, h.eval (k:ℝ) = (f k).coeff m := by
    obtain ⟨a,ha⟩ := BonsaiCounts.counts _ (bonsai_forest_family A V)
      (bonsai_forest_family_signature hA U).2.2.2.1 m
    obtain ⟨b,hb⟩ := BonsaiCounts.counts _ (bonsai_forest_family B Z)
      (bonsai_forest_family_signature hB Y).2.2.2.1 m
    exact ⟨a-b,by intro k; simp only [eval_sub,ha,hb,f,coeff_sub]⟩
  let L := M + U.card + V.card + Y.card + Z.card
  have bound : ∀ k ∈ T, ∀ m : ℕ, L < m → ((1+X)*f k).coeff m = 0 := by
    intro k hk m hm
    obtain ⟨N,R,S,r,s,e⟩ := he k hk
    have l : bonsai_hook_moment R m = bonsai_hook_moment S m := by
      by_cases h : m ≤ N
      · exact e m (by unfold L at hm; omega) h
      have q : (Finset.univ : Finset (Fin N)).powersetCard m = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro I hI
        have t := (Finset.mem_powersetCard.mp hI).2
        have a := Finset.card_le_univ I
        rw [Fintype.card_fin] at a
        omega
      simp [bonsai_hook_moment,q]
    unfold L at hm
    unfold f
    rw [mul_sub,coeff_sub,BonsaiBackground.high r m (by omega) (by omega),
      BonsaiBackground.high s m (by omega) (by omega),l,sub_self]
  intro z
  simpa only [f,eval_sub,BonsaiCounts.iteVal,Polynomial.map_mul,Polynomial.map_pow,
    bonsai_forest_family_eval,eval_mul,eval_pow] using BonsaiCounts.polynomial T hi f L pol bound z
