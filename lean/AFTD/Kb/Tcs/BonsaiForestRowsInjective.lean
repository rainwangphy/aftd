import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_forest_rows_injective

Topic: combinatorics   Node: f354e5bcbbcb

Provenance: helper lemma. OP-3598. Adapted the polynomial factorization method from arXiv:2302.08394 Theorem 9 to the ancestor-union counts needed in bonsai_local_substitution_rigidity. The variables here mark sample size and missed vertices.

For restrictions of two inclusive rooted orders to sets U and V of equal size, if every unweighted sample polynomial agrees then a bijection between U and V preserves and reflects ancestry.
-/

namespace BonsaiForestFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V W T : Finset (Fin n)}

private abbrev R := Polynomial ℤ
private abbrev P := Polynomial R
private def miss (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) :=
  U.filter fun x => ∀ y ∈ S, ¬ A x y
private def term (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) : P :=
  (X-1)^S.card * C ((X+1)^(miss A U S).card)
private def form (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : P :=
  ∑ S ∈ U.powerset, term A U S
private def rooted (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : Prop :=
  ∃ r ∈ U, ∀ x ∈ U, A r x
private def apart (A : Fin n → Fin n → Prop) (U W : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ W, ¬ A x y ∧ ¬ A y x
private def part (A : Fin n → Fin n → Prop) (U W : Finset (Fin n)) : Prop :=
  W ⊆ U ∧ rooted A W ∧ apart A W (U \ W)

private theorem read_form (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    form A U = ∑ j ∈ range (U.card+1), (X-1)^j *
      C ((eval₂RingHom (C : ℤ →+* R) (X+1)) (bonsai_forest_row A U j)) := by
  rw [form,sum_powerset]
  refine sum_congr rfl ?_
  intro j _
  rw [bonsai_forest_row,map_sum,map_sum,mul_sum]
  refine sum_congr rfl ?_
  intro S hs
  rw [term,(mem_powersetCard.mp hs).2,map_pow]
  simp [miss]

private theorem empty (A : Fin n → Fin n → Prop) : form A ∅ = 1 := by
  simp [form,term,miss]

private theorem peel (hA : is_bonsai_ancestor_order A) (hu : U.Nonempty) :
    ∃ W, part A U W := by
  let D := fun x => U.filter (A x)
  obtain ⟨r,hr,hmax⟩ := exists_max_image U (fun x => (D x).card) hu
  have least (x : Fin n) (hx : x ∈ U) (h : A x r) : A r x := by
    by_contra hn
    have lt : D r ⊂ D x := by
      constructor
      · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
          hA.2.2.1 _ _ _ h (mem_filter.mp hy).2⟩
      · exact fun b => hn (mem_filter.mp (show x ∈ D r from
          b (mem_filter.mpr ⟨hx,hA.1 x⟩))).2
    exact (hmax x hx).not_gt (card_lt_card lt)
  refine ⟨D r,filter_subset _ _,⟨r,mem_filter.mpr ⟨hr,hA.1 _⟩,
    fun _ hx => (mem_filter.mp hx).2⟩,?_⟩
  intro x hx y hy
  have a := (mem_filter.mp hx).2
  obtain ⟨b,c⟩ := mem_sdiff.mp hy
  have e : ¬ A r y := fun p => c (mem_filter.mpr ⟨b,p⟩)
  refine ⟨fun p => e (hA.2.2.1 _ _ _ a p),fun p => ?_⟩
  exact e ((hA.2.2.2.2 r y x a p).elim id (least y b))

private theorem mul_form (a : apart A U W) (d : Disjoint U W) :
    form A (U ∪ W) = form A U * form A W := by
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
    have dm : Disjoint (miss A U S) (miss A W T) :=
      d.mono (filter_subset _ _) (filter_subset _ _)
    have eq : miss A (U ∪ W) (S ∪ T) = miss A U S ∪ miss A W T := by
      ext x
      simp only [miss,mem_filter,mem_union]
      constructor
      · rintro ⟨hx|hx,h⟩
        · exact .inl ⟨hx,fun y hy => h y (.inl hy)⟩
        · exact .inr ⟨hx,fun y hy => h y (.inr hy)⟩
      · rintro (⟨hx,h⟩|⟨hx,h⟩)
        · exact ⟨.inl hx,fun y hy => hy.elim (h y) (fun z => (a x hx y (t z)).1)⟩
        · exact ⟨.inr hx,fun y hy => hy.elim (fun z => (a y (s z) x hx).2) (h y)⟩
    simp only [term,eq,card_union_of_disjoint dm,card_union_of_disjoint ds,pow_add,map_mul]
    ring

private theorem part_form (h : part A U W) :
    form A U = form A W * form A (U \ W) := by
  simpa only [union_sdiff_of_subset h.1] using
    mul_form h.2.2 (disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx)

private theorem tree_form (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (hh : ∀ x ∈ U, A r x) :
    form A U = X * form A (U.erase r) + C (X * (X+1)^(U.erase r).card) := by
  let S := U.erase r
  have rn : r ∉ S := notMem_erase _ _
  have eq : insert r S = U := insert_erase hr
  have sub : S ⊆ U := erase_subset _ _
  have up (x : Fin n) (hx : x ∈ S) : ¬ A x r :=
    fun p => (mem_erase.mp hx).1 (hA.2.1 _ _ p (hh x (sub hx)))
  have ins : ∑ T ∈ S.powerset, term A U (insert r T) = (X-1)*form A S := by
    rw [form,mul_sum]
    refine sum_congr rfl fun T ht => ?_
    have hT := mem_powerset.mp ht
    have m : miss A U (insert r T) = miss A S T := by
      ext x
      simp only [miss,mem_filter,mem_insert]
      constructor
      · rintro ⟨hx,h⟩
        exact ⟨mem_erase.mpr ⟨fun e => h r (.inl rfl) (e ▸ hA.1 x),hx⟩,
          fun y hy => h y (.inr hy)⟩
      · rintro ⟨hx,h⟩
        refine ⟨sub hx,?_⟩
        rintro y (rfl|hy)
        · exact up _ hx
        · exact h y hy
    rw [term,term,m,card_insert_of_notMem (fun h => rn (hT h)),pow_succ]
    ring
  have diff : (∑ T ∈ S.powerset, term A U T) - form A S =
      C (X * (X+1)^S.card) := by
    rw [form,← sum_sub_distrib,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · have c : U.card = S.card+1 := by rw [← eq,card_insert_of_notMem rn]
      simp [term,miss,c,pow_succ]
      ring
    intro T ht ne
    have hT := mem_powerset.mp ht
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr ne
    have m : miss A U T = miss A S T := by
      ext x
      simp only [miss,mem_filter]
      exact ⟨fun h => ⟨mem_erase.mpr ⟨fun e => h.2 v hv (e.symm ▸ hh v (sub (hT hv))),h.1⟩,h.2⟩,
        fun h => ⟨sub h.1,h.2⟩⟩
    rw [term,term,m,sub_self]
  have co : U.powerset = (insert r S).powerset := congrArg powerset eq.symm
  change form A U = X * form A S + C (X * (X+1)^S.card)
  rw [form,co,sum_powerset_insert rn,ins,sub_eq_iff_eq_add.mp diff]
  ring

private theorem info (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (form A U).Monic ∧ (form A U).degree = ↑U.card ∧
    (form A U).map (constantCoeff : R →+* ℤ) = X^U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · simp [empty]
    obtain ⟨W,hw⟩ := peel hA hu
    by_cases e : W = U
    · subst W
      obtain ⟨r,hr,hh⟩ := hw.2.1
      obtain ⟨p,q,s⟩ := ih (U.erase r) (erase_ssubset hr)
      have ec : U.card = (U.erase r).card+1 := (card_erase_add_one hr).symm
      have d : (X * form A (U.erase r)).degree = ↑U.card := by
        rw [degree_mul,degree_X,q,ec,Nat.cast_add,Nat.cast_one,add_comm]
      have cp : (0 : WithBot ℕ) < ↑U.card := by exact_mod_cast card_pos.mpr hu
      have lt : (C (X*(X+1)^(U.erase r).card) : P).degree <
          (X * form A (U.erase r)).degree := d.symm ▸ degree_C_le.trans_lt cp
      rw [tree_form hA hr hh]
      refine ⟨(monic_X.mul p).add_of_left lt,(degree_add_eq_left_of_degree_lt lt).trans d,?_⟩
      rw [Polynomial.map_add,Polynomial.map_mul,map_X,s,map_C,ec,pow_succ']
      simp
    · obtain ⟨p,q,s⟩ := ih W (Finset.ssubset_iff_subset_ne.mpr ⟨hw.1,e⟩)
      obtain ⟨r,hr,_⟩ := hw.2.1
      have lt : U \ W ⊂ U := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hw.1 hr))).2 hr⟩
      obtain ⟨a,b,c⟩ := ih _ lt
      have ec : U.card = W.card + (U \ W).card := by
        rw [card_sdiff_of_subset hw.1]
        have := card_le_card hw.1
        omega
      rw [part_form hw,degree_mul,q,b,Polynomial.map_mul,s,c]
      exact ⟨p.mul a,by rw [← Nat.cast_add,← ec],by rw [← pow_add,← ec]⟩

private theorem irred (hA : is_bonsai_ancestor_order A) (h : rooted A U) :
    Irreducible (form A U) := by
  obtain ⟨r,hr,hh⟩ := h
  obtain ⟨mon,deg,c⟩ := info hA U
  have pr : (Ideal.span ({X} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  refine irreducible_of_eisenstein_criterion pr ?_ ?_ ?_ ?_ mon.isPrimitive
  · rw [mon.leadingCoeff,Ideal.mem_span_singleton]
    exact prime_X.not_dvd_one
  · intro i hi
    rw [deg] at hi
    have lt : i < U.card := by exact_mod_cast hi
    rw [Ideal.mem_span_singleton,X_dvd_iff]
    change constantCoeff ((form A U).coeff i) = 0
    rw [← coeff_map,c,coeff_X_pow,if_neg (by omega)]
  · rw [deg]
    exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨r,hr⟩)
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,tree_form hA hr hh,
      coeff_add,coeff_X_mul_zero,coeff_C_zero,zero_add,pow_two]
    intro bad
    have h' := (mul_dvd_mul_iff_left (X_ne_zero : (X:R) ≠ 0)).mp bad
    rw [X_dvd_iff] at h'
    change constantCoeff ((X+1:R)^(U.erase r).card) = 0 at h'
    rw [map_pow,map_add,show constantCoeff (X:R) = 0 by change (X:R).coeff 0 = 0; simp,map_one,zero_add,one_pow] at h'
    exact one_ne_zero h'

private theorem match_part (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hr : rooted A W) (dvd : form A W ∣ form B V) :
    ∃ T, part B V T ∧ form A W = form B T := by
  have ip := irred hA hr
  have pp := irreducible_iff_prime.mp ip
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|hv
    · rw [empty] at dvd
      exact (ip.not_isUnit (isUnit_of_dvd_one dvd)).elim
    obtain ⟨Y,hy⟩ := peel hB hv
    rw [part_form hy] at dvd
    rcases pp.dvd_or_dvd dvd with h|h
    · exact ⟨Y,hy,eq_of_monic_of_associated (info hA W).1 (info hB Y).1
        (ip.associated_of_dvd (irred hB hy.2.1) h)⟩
    obtain ⟨r,hr',_⟩ := hy.2.1
    have lt : V \ Y ⊂ V := ⟨sdiff_subset,fun g => (mem_sdiff.mp (g (hy.1 hr'))).2 hr'⟩
    obtain ⟨T,ht,eq⟩ := ih _ lt h
    refine ⟨T,⟨ht.1.trans sdiff_subset,ht.2.1,?_⟩,eq⟩
    intro x hx y hyt
    obtain ⟨yv,yt⟩ := mem_sdiff.mp hyt
    by_cases yY : y ∈ Y
    · exact (hy.2.2 y yY x (ht.1 hx)).symm
    · exact ht.2.2 x hx y (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yv,yY⟩,yt⟩)

private def iso (A B : Fin n → Fin n → Prop) (U V : Finset (Fin n)) :=
  ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
    ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y)

private theorem glue (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (d : Disjoint U W) (a : iso A B U V) (b : iso A B W T)
    (mix : ∀ x ∈ U, ∀ y ∈ W, ∀ p ∈ V, ∀ q ∈ T, (A x y ↔ B p q) ∧ (A y x ↔ B q p)) :
    iso A B (U ∪ W) (V ∪ T) := by
  obtain ⟨f,hf,af⟩ := a
  obtain ⟨g,hg,ag⟩ := b
  let k := fun x => if x ∈ U then f x else g x
  have l (x : Fin n) (hx : x ∈ U) : k x = f x := if_pos hx
  have r (x : Fin n) (hx : x ∈ W) : k x = g x :=
    if_neg (fun p => disjoint_left.mp d p hx)
  have e : ∀ x ∈ U ∪ W, ∀ y ∈ U ∪ W, A x y ↔ B (k x) (k y) := by
    intro x hx y hy
    rcases mem_union.mp hx with p|p <;> rcases mem_union.mp hy with q|q
    · rw [l _ p,l _ q]; exact af _ p _ q
    · rw [l _ p,r _ q]; exact (mix _ p _ q _ (hf.mapsTo p) _ (hg.mapsTo q)).1
    · rw [r _ p,l _ q]; exact (mix _ q _ p _ (hf.mapsTo q) _ (hg.mapsTo p)).2
    · rw [r _ p,r _ q]; exact ag _ p _ q
  refine ⟨k,⟨?_,?_,?_⟩,e⟩
  · intro x hx
    rcases mem_union.mp hx with p|p
    · rw [l x p]; exact mem_union_left _ (hf.mapsTo p)
    · rw [r x p]; exact mem_union_right _ (hg.mapsTo p)
  · intro x hx y hy h
    apply hA.2.1 x y
    · exact (e x hx y hy).mpr (by rw [h]; exact hB.1 _)
    · exact (e y hy x hx).mpr (by rw [h]; exact hB.1 _)
  · intro z hz
    rcases mem_union.mp hz with p|p
    · obtain ⟨x,hx,ex⟩ := hf.surjOn p
      exact ⟨x,mem_union_left _ hx,(l x hx).trans ex⟩
    · obtain ⟨x,hx,ex⟩ := hg.surjOn p
      exact ⟨x,mem_union_right _ hx,(r x hx).trans ex⟩

private theorem size (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (e : form A U = form B V) : U.card = V.card := by
  have c := (info hA U).2.1
  rw [e,(info hB V).2.1] at c
  exact_mod_cast c.symm

private theorem recover (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (e : form A U = form B V) : iso A B U V := by
  induction U using Finset.strongInductionOn generalizing V with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · have z := size hA hB e
      have z' : V = ∅ := card_eq_zero.mp (z.symm.trans card_empty)
      subst V
      exact ⟨id,by simp [Set.BijOn,Set.MapsTo,Set.InjOn,Set.SurjOn],by simp⟩
    obtain ⟨W,hw⟩ := peel hA hu
    have p := part_form hw
    have dv : form A W ∣ form B V := by rw [← e,p]; exact dvd_mul_right _ _
    obtain ⟨T,ht,w⟩ := match_part hA hB hw.2.1 dv
    have z : form A (U \ W) = form B (V \ T) := by
      rw [p,part_form ht,← w] at e
      exact mul_left_cancel₀ (info hA W).1.ne_zero e
    obtain ⟨r,hr,ha⟩ := hw.2.1
    obtain ⟨s,hs,hb⟩ := ht.2.1
    have c := size hA hB w
    have co : (W.erase r).card = (T.erase s).card := by rw [card_erase_of_mem hr,card_erase_of_mem hs,c]
    rw [tree_form hA hr ha,tree_form hB hs hb,co] at w
    have core := mul_left_cancel₀ X_ne_zero (add_right_cancel w)
    have a := ih _ (Finset.ssubset_of_ssubset_of_subset (erase_ssubset hr) hw.1) core
    have single : iso A B {r} {s} := by
      refine ⟨fun _ => s,?_,?_⟩
      · simp [Set.BijOn,Set.MapsTo,Set.InjOn,Set.SurjOn]
      · simp [hA.1,hB.1]
    have g : iso A B W T := by
      have recs : iso A B ({r} ∪ W.erase r) ({s} ∪ T.erase s) := by
        refine glue hA hB (by simp) single a ?_
        intro x hx y hy p hp q hq
        rw [mem_singleton.mp hx,mem_singleton.mp hp]
        obtain ⟨yn,yw⟩ := mem_erase.mp hy
        obtain ⟨qn,qt⟩ := mem_erase.mp hq
        exact ⟨iff_of_true (ha y yw) (hb q qt),iff_of_false
          (fun i => yn (hA.2.1 _ _ i (ha y yw))) (fun i => qn (hB.2.1 _ _ i (hb q qt)))⟩
      simpa only [singleton_union,insert_erase hr,insert_erase hs] using recs
    have lt : U \ W ⊂ U := ⟨sdiff_subset,fun t => (mem_sdiff.mp (t (hw.1 hr))).2 hr⟩
    have k := ih _ lt z
    have glued : iso A B (W ∪ (U \ W)) (T ∪ (V \ T)) := by
      refine glue hA hB (disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx) g k ?_
      intro x hx y hy p hp q hq
      have i := hw.2.2 x hx y hy
      have j := ht.2.2 p hp q hq
      exact ⟨iff_of_false i.1 j.1,iff_of_false i.2 j.2⟩
    simpa only [union_sdiff_of_subset hw.1,union_sdiff_of_subset ht.1] using glued

private theorem result {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U V : Finset (Fin n)} (hc : U.card = V.card)
    (he : ∀ m : ℕ, m ≤ U.card → bonsai_forest_row A U m = bonsai_forest_row B V m) :
    ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
      ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  apply recover hA hB
  rw [read_form,read_form,← hc]
  refine sum_congr rfl fun j hj => ?_
  rw [he j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
end
end BonsaiForestFactor

theorem bonsai_forest_rows_injective {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U V : Finset (Fin n)} (hc : U.card = V.card)
    (he : ∀ m : ℕ, m ≤ U.card → bonsai_forest_row A U m = bonsai_forest_row B V m) :
    ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
      ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  exact BonsaiForestFactor.result hA hB hc he
