import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiCopyFamily
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.Supp
import AFTD.Kb.Tcs.C

/-!
# bonsai_copy_hook_polynomial

Topic: combinatorics   Node: 1ce721a5d6e7

Provenance: helper lemma. OP-3598. Polynomiality step toward a uniform finite low-moment test. Experiments 66159, 66164 and 66174.

In a rooted tree family satisfying the copy deletion condition, each fixed hook moment is a rational polynomial in all multiplicities.
-/

namespace BonsaiCopyPolynomial
open Finset MvPolynomial
open scoped Classical
noncomputable section

private def wt {n : ℕ} (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) : ℚ :=
  ({x : Fin n | ∀ y ∈ S, A x y}.ncard:ℚ) / ({x : Fin n | ∃ y ∈ S, A x y}.ncard:ℚ)

private theorem restrict {n N : ℕ} {A : Fin n → Fin n → Prop} {R : Fin N → Fin N → Prop}
    (e : Fin n ↪ Fin N) (rel : ∀ x y, A x y ↔ R (e x) (e y))
    (closed : ∀ x y, R x (e y) → ∃ w, e w = x) (S : Finset (Fin n)) :
    wt A S = wt R (S.map e) := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp [wt]
  have common : {x | ∀ y ∈ S.map e, R x y} = e '' {x | ∀ y ∈ S, A x y} := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv⟩ := h
      obtain ⟨w,rfl⟩ := closed x v (hx _ (mem_map_of_mem e hv))
      exact ⟨w,fun y hy => (rel _ _).mpr (hx _ (mem_map_of_mem e hy)),rfl⟩
    · rintro ⟨w,hw,rfl⟩ y hy
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hy
      exact (rel _ _).mp (hw t ht)
  have union : {x | ∃ y ∈ S.map e, R x y} = e '' {x | ∃ y ∈ S, A x y} := by
    ext x
    constructor
    · rintro ⟨y,hy,r⟩
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hy
      obtain ⟨w,rfl⟩ := closed x t r
      exact ⟨w,⟨t,ht,(rel _ _).mpr r⟩,rfl⟩
    · rintro ⟨w,⟨t,ht,r⟩,rfl⟩
      exact ⟨e t,mem_map_of_mem e ht,(rel _ _).mp r⟩
  rw [wt,wt,common,union,Set.ncard_image_of_injective _ e.injective,Set.ncard_image_of_injective _ e.injective]

private def supp {n : ℕ} (t : Fin n → ℕ) (r : ℕ) (S : Finset (Fin n)) :=
  (S.image t) ∩ range r

private theorem sum_keep {d : ℕ} {n : (Fin d → ℕ) → ℕ}
    {A : ∀ a, Fin (n a) → Fin (n a) → Prop} (ha : bonsai_copy_family n A)
    (m : ℕ) (a : Fin d → ℕ) (i : Fin d) :
    ∃ t : Fin (n a) → ℕ, ∀ I ⊆ range (a i),
      bonsai_hook_moment (A (Function.update a i I.card)) m =
      ∑ S ∈ (univ : Finset (Fin (n a))).powersetCard m,
        if supp t (a i) S ⊆ I then wt (A a) S else 0 := by
  obtain ⟨t,ht⟩ := ha.2 a i
  refine ⟨t,fun I hI => ?_⟩
  obtain ⟨e,he,rel,cl⟩ := ht I hI
  have eq : ((univ : Finset (Fin (n a))).powersetCard m).filter
      (fun S => supp t (a i) S ⊆ I) = (univ.map e).powersetCard m := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
    have ss : supp t (a i) S ⊆ I ↔ S ⊆ univ.map e := by
      constructor
      · intro h x hx
        obtain ⟨w,hw⟩ := (he x).mpr (fun p =>
          h (mem_inter.mpr ⟨mem_image_of_mem _ hx,mem_range.mpr p⟩))
        exact mem_map.mpr ⟨w,mem_univ _,hw⟩
      · intro h y hy
        obtain ⟨hty,lt⟩ := mem_inter.mp hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hty
        obtain ⟨w,_,hw⟩ := mem_map.mp (h hx)
        exact (he x).mp ⟨w,hw⟩ (mem_range.mp lt)
    rw [ss,and_comm]
  rw [← sum_filter,eq,powersetCard_map,sum_map]
  exact sum_congr rfl fun S _ => restrict e rel cl S

private theorem isolate (I D : Finset ℕ) (w : ℚ) :
    (∑ J ∈ I.powerset, (-1:ℚ)^J.card * (if D ⊆ I \ J then w else 0)) =
      if D = I then w else 0 := by
  by_cases h : D ⊆ I
  · have e (J : Finset ℕ) (hj : J ∈ I.powerset) :
        D ⊆ I \ J ↔ J ⊆ I \ D := by
      have c := mem_powerset.mp hj
      exact ⟨fun p x hx => mem_sdiff.mpr ⟨c hx,fun t => (mem_sdiff.mp (p t)).2 hx⟩,
        fun p x hx => mem_sdiff.mpr ⟨h hx,fun t => (mem_sdiff.mp (p t)).2 hx⟩⟩
    calc
      _ = ∑ J ∈ I.powerset, if J ⊆ I \ D then (-1:ℚ)^J.card * w else 0 := by
        refine sum_congr rfl fun J hj => ?_
        simp only [e J hj,mul_ite,mul_zero]
      _ = (∑ J ∈ (I \ D).powerset, (-1:ℚ)^J.card) * w := by
        have eq : I.powerset.filter (fun J => J ⊆ I \ D) = (I \ D).powerset := by
          ext J
          simp only [mem_filter,mem_powerset]
          exact and_iff_right_of_imp fun p => p.trans sdiff_subset
        rw [← sum_filter,eq,sum_mul]
      _ = _ := by
        by_cases p : D = I
        · subst D; simp
        have ne : (I \ D).Nonempty := nonempty_iff_ne_empty.mpr
          (fun q => p (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp q)))
        have u : (∑ J ∈ (I \ D).powerset, (-1:ℚ)^J.card) = 0 := by
          exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty ne
        rw [u,zero_mul,if_neg p]
  · have ne : D ≠ I := fun p => h (p ▸ Subset.refl _)
    rw [if_neg ne]
    exact sum_eq_zero fun J _ => by rw [if_neg (fun e => h (e.trans sdiff_subset)),mul_zero]

private def diff (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ i ∈ range (j+1), (j.choose i : ℚ) * ((-1:ℚ)^i * f (j-i))

private theorem interpolate {α : Type} (s : Finset α) (w : α → ℚ) (g : α → Finset ℕ)
    (f : ℕ → ℚ) (r m : ℕ) (sg : ∀ x ∈ s, g x ⊆ range r)
    (b : ∀ x ∈ s, (g x).card ≤ m)
    (eq : ∀ I ⊆ range r, f I.card = ∑ x ∈ s, if g x ⊆ I then w x else 0) :
    f r = ∑ j ∈ range (m+1), (r.choose j:ℚ) * diff f j := by
  have cell (I : Finset ℕ) (hI : I ⊆ range r) :
      (∑ x ∈ s, if g x = I then w x else 0) = diff f I.card := by
    have p : diff f I.card = ∑ J ∈ I.powerset, (-1:ℚ)^J.card * f (I \ J).card := by
      unfold diff
      have e := sum_powerset_apply_card (x:=I) (fun i => (-1:ℚ)^i * f (I.card-i))
      simp only [nsmul_eq_mul] at e
      rw [← e]
      exact sum_congr rfl fun J hj => by rw [card_sdiff_of_subset (mem_powerset.mp hj)]
    rw [p]
    calc
      _ = ∑ x ∈ s, ∑ J ∈ I.powerset, (-1:ℚ)^J.card *
          (if g x ⊆ I \ J then w x else 0) :=
        sum_congr rfl fun x _ => (isolate I (g x) (w x)).symm
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun J _ => by rw [eq _ (sdiff_subset.trans hI),mul_sum]
  have raw : f r = ∑ x ∈ s, w x := by
    have q := eq (range r) (Subset.refl _)
    rw [card_range] at q
    exact q.trans (sum_congr rfl fun x hx => if_pos (sg x hx))
  rw [raw]
  let fam := (range r).powerset.filter (fun I => I.card ≤ m)
  have h : (∑ x ∈ s, w x) = ∑ I ∈ fam, diff f I.card := by
    rw [← sum_fiberwise_of_maps_to (t:=fam) (g:=g) _ w]
    · refine sum_congr rfl fun I hI => ?_
      rw [sum_filter]
      exact cell I (mem_powerset.mp (mem_filter.mp hI).1)
    · exact fun x hx => mem_filter.mpr ⟨mem_powerset.mpr (sg _ hx),b x hx⟩
  rw [h,← sum_fiberwise_of_maps_to (t:=range (m+1)) (g:=Finset.card) _ (fun I => diff f I.card)]
  · refine sum_congr rfl fun j hj => ?_
    have p : fam.filter (fun I => I.card = j) = (range r).powersetCard j := by
      ext I
      have a := mem_range.mp hj
      simp only [fam,mem_filter,mem_powerset,mem_powersetCard]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,by omega⟩,t.2⟩⟩
    rw [p,sum_powersetCard,card_range,nsmul_eq_mul]
  · exact fun I hI => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hI).2)

private theorem factor {d : ℕ} (i : Fin d) (j : ℕ) :
    ∃ b : MvPolynomial (Fin d) ℚ, ∀ x : Fin d → ℕ,
      eval (fun l => (x l : ℚ)) b = ((x i).choose j:ℚ) := by
  let R := MvPolynomial (Fin d) ℚ
  refine ⟨(descPochhammer R j).eval (X i) * C ((Nat.factorial j:ℚ)⁻¹),fun x => ?_⟩
  have v : eval (fun l => (x l : ℚ)) ((descPochhammer R j).eval (X i)) =
      (descPochhammer ℚ j).eval (x i:ℚ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [descPochhammer_succ_eval,descPochhammer_succ_eval,map_mul,map_sub,eval_X,map_natCast,ih]
  rw [map_mul,eval_C,v,Nat.cast_choose_eq_descPochhammer_div,div_eq_mul_inv]

private theorem poly {d : ℕ} (m : ℕ) (f : (Fin d → ℕ) → ℚ)
    (h : ∀ a i, f a = ∑ j ∈ range (m+1), ((a i).choose j:ℚ) *
      diff (fun l => f (Function.update a i l)) j) (s : Finset (Fin d)) :
    ∀ b : Fin d → ℕ, ∃ p : MvPolynomial (Fin d) ℚ, ∀ x : Fin d → ℕ,
      eval (fun i => (x i : ℚ)) p = f (fun i => if i ∈ s then x i else b i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro b
    exact ⟨C (f b),fun x => by simp⟩
  | @insert i s hi ih =>
    intro b
    choose p hp using ih
    choose q hq using (factor i)
    refine ⟨∑ j ∈ range (m+1), q j *
      (∑ l ∈ range (j+1), C ((j.choose l:ℚ)*(-1:ℚ)^l) * p (Function.update b i (j-l))),?_⟩
    intro x
    let a := fun t => if t ∈ insert i s then x t else b t
    have ai : a i = x i := if_pos (mem_insert_self _ _)
    have e (r : ℕ) :
        (fun t => if t ∈ s then x t else Function.update b i r t) =
          Function.update a i r := by
      ext t
      by_cases v : t = i
      · subst t; simp [hi]
      · simp [a,v]
    rw [show f (fun t => if t ∈ insert i s then x t else b t) = f a from rfl,
      h a i,ai,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,hq,map_sum,diff]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul,eval_C,hp,e,mul_assoc]

private theorem result {d : ℕ} {n : (Fin d → ℕ) → ℕ}
    {A : ∀ a, Fin (n a) → Fin (n a) → Prop}
    (ha : bonsai_copy_family n A) (m : ℕ) :
    ∃ p : MvPolynomial (Fin d) ℚ, ∀ a : Fin d → ℕ,
      MvPolynomial.eval (fun i => (a i : ℚ)) p = bonsai_hook_moment (A a) m := by
  let f := fun a => bonsai_hook_moment (A a) m
  have interp (a : Fin d → ℕ) (i : Fin d) :
      f a = ∑ j ∈ range (m+1), ((a i).choose j:ℚ) *
      diff (fun l => f (Function.update a i l)) j := by
    obtain ⟨t,eq⟩ := sum_keep ha m a i
    have h := interpolate ((univ : Finset (Fin (n a))).powersetCard m) (wt (A a))
      (supp t (a i)) (fun l => f (Function.update a i l)) (a i) m
      (fun _ _ => inter_subset_right)
      (fun S hS => le_trans (card_le_card inter_subset_left)
        (card_image_le.trans (mem_powersetCard.mp hS).2.le)) eq
    rwa [Function.update_eq_self] at h
  obtain ⟨p,hp⟩ := poly m f interp univ 0
  exact ⟨p,fun a => by simpa [f] using hp a⟩

end
end BonsaiCopyPolynomial

theorem bonsai_copy_hook_polynomial {d : ℕ} {n : (Fin d → ℕ) → ℕ}
    {A : ∀ a, Fin (n a) → Fin (n a) → Prop}
    (ha : bonsai_copy_family n A) (m : ℕ) :
    ∃ p : MvPolynomial (Fin d) ℚ, ∀ a : Fin d → ℕ,
      MvPolynomial.eval (fun i => (a i : ℚ)) p = bonsai_hook_moment (A a) m := by
  exact BonsaiCopyPolynomial.result ha m
