import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.BonsaiRootCopies
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_root_copy_estimate

Topic: combinatorics   Node: f6f18a296e59

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Root and nonroot contributions for bonsai_repeated_forest_rigidity, experiment 66167.

In a rooted order with N vertices formed by placing a root above k copies of a forest of order d, let z be any positive real number. Take one plus the sum of the hook moments at sizes 0 through N weighted by z to the sample size. Subtract (1+z) times the integral from zero to one of the kth power of the forest transform at z. The resulting error lies between zero and N times (1+z)^d.
-/

namespace BonsaiRootEstimate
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
    (iso : ∀ i, ∃ e : Fin n → Fin N, Set.BijOn e (↑U) (↑(D i)) ∧
        ∀ x ∈ U, ∀ y ∈ U, A x y ↔ R (e x) (e y)) (J : Finset (Fin k)) (z : ℝ) :
    form R (J.biUnion D) z = (form A U z)^J.card := by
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
    obtain ⟨e,h,a⟩ := iso i
    rw [biUnion_insert,mul_form ap dj,ih,match_form h a,card_insert_of_notMem hi,pow_succ']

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

private def weighted (R : Fin N → Fin N → Prop) (S : Finset (Fin N)) (z : ℝ) :=
  z^S.card * ((allup R S).card : ℝ) / ((hull R univ S).card : ℝ)

private theorem expanded (R : Fin N → Fin N → Prop) (z : ℝ) :
    (∑ m ∈ range (N+1), z^m * (bonsai_hook_moment R m : ℝ)) =
    ∑ S ∈ (univ : Finset (Fin N)).powerset, weighted R S z := by
  rw [sum_powerset,card_univ,Fintype.card_fin]
  refine sum_congr rfl fun m _ => ?_
  unfold bonsai_hook_moment
  rw [Rat.cast_sum,mul_sum]
  refine sum_congr rfl fun S hs => ?_
  have a : {u : Fin N | ∀ v ∈ S, R u v} = (↑(allup R S) : Set (Fin N)) := by
    ext; simp [allup]
  have b : {u : Fin N | ∃ v ∈ S, R u v} = (↑(hull R univ S) : Set (Fin N)) := by
    ext; simp [hull]
  rw [a,b,Set.ncard_coe_finset,Set.ncard_coe_finset,weighted,(mem_powersetCard.mp hs).2]
  simp [mul_div_assoc]

private theorem rest {r : Fin N} (hr : ∀ x, R r x) {z : ℝ} (hz : 0 < z)
    {d : ℕ} (bound : ∀ x : Fin N, x ≠ r → (univ.filter (R x)).card ≤ d) :
    let c := (∑ S ∈ (univ : Finset (Fin N)).powerset, weighted R S z) -
      ∑ S ∈ (univ : Finset (Fin N)).powerset, top R S z
    0 ≤ c ∧ c ≤ (N:ℝ)*(1+z)^d := by
  let D := fun x => univ.filter (R x)
  let H := fun (x : Fin N) (S : Finset (Fin N)) => if S ⊆ D x then z^S.card else 0
  let W := (univ : Finset (Fin N)).erase r
  have cell (S : Finset (Fin N)) :
      0 ≤ weighted R S z - top R S z ∧
      weighted R S z - top R S z ≤ ∑ x ∈ W, H x S := by
    let u := ((hull R univ S).card:ℝ)
    have a : r ∈ allup R S := mem_filter.mpr ⟨mem_univ _,fun y _ => hr y⟩
    have p : W.filter (fun x => S ⊆ D x) = (allup R S).erase r := by
      ext x
      simp [W,allup,D,Finset.subset_iff]
    have eq : (∑ x ∈ W, H x S) = (((allup R S).erase r).card:ℝ) * z^S.card := by
      unfold H
      rw [← sum_filter,p,sum_const,nsmul_eq_mul]
    have b := card_erase_add_one a
    have diff : weighted R S z - top R S z = ((((allup R S).erase r).card:ℝ) * z^S.card) / u := by
      unfold weighted top u
      rw [div_sub_div_same,← b]
      push_cast
      ring
    rw [diff,eq]
    have u0 : 0 ≤ u := by unfold u; positivity
    refine ⟨by positivity,?_⟩
    by_cases c : (hull R univ S).card = 0
    · simp only [u,c,Nat.cast_zero,div_zero]; positivity
    · have g : 1 ≤ u := by unfold u; exact_mod_cast Nat.one_le_iff_ne_zero.mpr c
      exact div_le_self (by positivity) g
  have row (x : Fin N) (hx : x ∈ W) :
      (∑ S ∈ (univ : Finset (Fin N)).powerset, H x S) ≤ (1+z)^d := by
    have e : (univ : Finset (Fin N)).powerset.filter (fun S => S ⊆ D x) = (D x).powerset := by
      ext; simp
    unfold H
    rw [← sum_filter,e]
    calc
      _ = (1+z)^(D x).card := by
        simpa using (prod_one_add (f:=fun _ : Fin N => z) (D x)).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (bound x (mem_erase.mp hx).1)
  dsimp only
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg fun S _ => (cell S).1,?_⟩
  apply le_trans (sum_le_sum fun S _ => (cell S).2)
  rw [sum_comm]
  apply le_trans (sum_le_sum row)
  rw [sum_const,nsmul_eq_mul]
  have cc : W.card ≤ N := by simpa using card_le_univ W
  gcongr

private theorem result {n N k : ℕ} {A : Fin n → Fin n → Prop}
    {U : Finset (Fin n)} {R : Fin N → Fin N → Prop}
    (h : bonsai_root_copies A U k R) {z : ℝ} (hz : 0 < z) :
    let e := 1 + (∑ m ∈ Finset.range (N+1), z^m * (bonsai_hook_moment R m : ℝ)) -
      (1+z) * (∫ x in (0:ℝ)..1, ((bonsai_forest_transform A U z).eval x)^k)
    0 ≤ e ∧ e ≤ (N:ℝ)*(1+z)^U.card := by
  obtain ⟨hR,_,r,hr,D,cover,dj,cl,iso⟩ := h
  have bound (x : Fin N) (hx : x ≠ r) : (univ.filter (R x)).card ≤ U.card := by
    have xd : x ∈ univ.biUnion D := by rw [cover]; exact mem_erase.mpr ⟨hx,mem_univ _⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp xd
    obtain ⟨e,g,_⟩ := iso i
    have eq : U.image e = D i := by apply Finset.coe_injective; rw [coe_image,g.image_eq]
    have sub : univ.filter (R x) ⊆ D i := fun y hy => cl i x hi y (mem_filter.mp hy).2
    exact (card_le_card sub).trans (eq ▸ card_image_le)
  have t := blocks D dj cl iso univ z
  rw [card_univ,Fintype.card_fin,cover] at t
  have p := integrate hr hR z
  rw [t] at p
  simp only [eval_pow] at p
  change 1 + (∑ m ∈ range (N+1), z^m * (bonsai_hook_moment R m : ℝ)) -
    (1+z) * (∫ x in (0:ℝ)..1, ((form A U z).eval x)^k) ≥ 0 ∧ _
  simp only [show bonsai_forest_transform A U z = form A U z from rfl,
    expanded,← p,add_sub_add_left_eq_sub]
  exact rest hr hz bound

end
end BonsaiRootEstimate

theorem bonsai_root_copy_estimate {n N k : ℕ} {A : Fin n → Fin n → Prop}
    {U : Finset (Fin n)} {R : Fin N → Fin N → Prop}
    (h : bonsai_root_copies A U k R) {z : ℝ} (hz : 0 < z) :
    let e := 1 + (∑ m ∈ Finset.range (N+1), z^m * (bonsai_hook_moment R m : ℝ)) -
      (1+z) * (∫ x in (0:ℝ)..1, ((bonsai_forest_transform A U z).eval x)^k)
    0 ≤ e ∧ e ≤ (N:ℝ)*(1+z)^U.card := by
  exact BonsaiRootEstimate.result h hz
