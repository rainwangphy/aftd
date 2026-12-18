import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.Tcs.IsBonsaiTransformSignature
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiForestRowsInjective
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_forest_family_signature

Topic: combinatorics   Node: 42fc8dcdd424

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for reconstruction under repeated forest grafting with a fixed background.

Every induced forest family satisfies the transform signature for its cardinality, with the edge condition meaning two distinct comparable vertices in the induced order.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiFamily
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V W T : Finset (Fin n)}

private abbrev R := Polynomial ℝ
private abbrev P := Polynomial R
private def anc (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) :=
  U.filter fun x => ∃ y ∈ S, A x y
private def term (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) : P :=
  C (X^S.card) * X^(anc A U S).card
private def form (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : P :=
  ∑ S ∈ U.powerset, term A U S
private def rooted (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : Prop :=
  ∃ r ∈ U, ∀ x ∈ U, A r x
private def apart (A : Fin n → Fin n → Prop) (U W : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ W, ¬ A x y ∧ ¬ A y x
private def part (A : Fin n → Fin n → Prop) (U W : Finset (Fin n)) : Prop :=
  W ⊆ U ∧ rooted A W ∧ apart A W (U \ W)

private theorem empty (A : Fin n → Fin n → Prop) : form A ∅ = 1 := by
  simp [form,term,anc]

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
    have dm : Disjoint (anc A U S) (anc A W T) :=
      d.mono (filter_subset _ _) (filter_subset _ _)
    have eq : anc A (U ∪ W) (S ∪ T) = anc A U S ∪ anc A W T := by
      ext x
      simp only [anc,mem_filter,mem_union]
      constructor
      · rintro ⟨hx|hx,y,hy|hy,he⟩
        · exact .inl ⟨hx,y,hy,he⟩
        · exact ((a x hx y (t hy)).1 he).elim
        · exact ((a y (s hy) x hx).2 he).elim
        · exact .inr ⟨hx,y,hy,he⟩
      · rintro (⟨hx,y,hy,he⟩|⟨hx,y,hy,he⟩)
        · exact ⟨.inl hx,y,.inl hy,he⟩
        · exact ⟨.inr hx,y,.inr hy,he⟩
    simp only [term,eq,card_union_of_disjoint dm,card_union_of_disjoint ds,pow_add,map_mul]
    ring

private theorem part_form (h : part A U W) :
    form A U = form A W * form A (U \ W) := by
  simpa only [union_sdiff_of_subset h.1] using
    mul_form h.2.2 (disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx)

private theorem tree_form (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (hh : ∀ x ∈ U, A r x) :
    form A U = C (1+X) * X * form A (U.erase r) + (1-X) := by
  let S := U.erase r
  have rn : r ∉ S := notMem_erase _ _
  have eq : insert r S = U := insert_erase hr
  have sub : S ⊆ U := erase_subset _ _
  have up (x : Fin n) (hx : x ∈ S) : ¬ A x r :=
    fun p => (mem_erase.mp hx).1 (hA.2.1 _ _ p (hh x (sub hx)))
  have ins : ∑ T ∈ S.powerset, term A U (insert r T) = C X * X * form A S := by
    rw [form,mul_sum]
    refine sum_congr rfl fun T ht => ?_
    have hT := mem_powerset.mp ht
    have m : anc A U (insert r T) = insert r (anc A S T) := by
      ext x
      simp only [anc,mem_filter,mem_insert]
      constructor
      · rintro ⟨hx,y,rfl|hy,h⟩
        · exact .inl (hA.2.1 _ _ h (hh x hx))
        · by_cases he : x = r
          · exact .inl he
          exact .inr ⟨mem_erase.mpr ⟨he,hx⟩,y,hy,h⟩
      · rintro (rfl|⟨hx,y,hy,h⟩)
        · exact ⟨hr,x,.inl rfl,hA.1 _⟩
        exact ⟨sub hx,y,.inr hy,h⟩
    have e : r ∉ anc A S T := fun h => rn (mem_filter.mp h).1
    rw [term,term,m,card_insert_of_notMem (fun h => rn (hT h)),card_insert_of_notMem e,
      pow_succ,pow_succ,map_mul]
    ring
  have diff : (∑ T ∈ S.powerset, term A U T) - X * form A S = 1-X := by
    rw [form,mul_sum,← sum_sub_distrib,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp [term,anc]
    intro T ht ne
    have hT := mem_powerset.mp ht
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr ne
    have m : anc A U T = insert r (anc A S T) := by
      ext x
      simp only [anc,mem_filter,mem_insert]
      constructor
      · rintro ⟨hx,y,hy,h⟩
        by_cases he : x = r
        · exact .inl he
        exact .inr ⟨mem_erase.mpr ⟨he,hx⟩,y,hy,h⟩
      · rintro (rfl|⟨hx,y,hy,h⟩)
        · exact ⟨hr,v,hv,hh v (sub (hT hv))⟩
        exact ⟨sub hx,y,hy,h⟩
    have e : r ∉ anc A S T := fun h => rn (mem_filter.mp h).1
    rw [term,term,m,card_insert_of_notMem e,pow_succ]
    ring
  have co : U.powerset = (insert r S).powerset := congrArg powerset eq.symm
  change form A U = C (1+X) * X * form A S + (1-X)
  rw [form,co,sum_powerset_insert rn,ins,sub_eq_iff_eq_add.mp diff,map_add,map_one]
  ring
private theorem topZ (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (Bivariate.swap (form A U)).leadingCoeff = X^U.card := by
  have eq : Bivariate.swap (form A U) = ∑ T ∈ U.powerset, C (X^(anc A U T).card) * X^T.card := by
    rw [form,map_sum]
    refine sum_congr rfl ?_
    intro T _
    rw [term,map_mul,map_pow C,map_pow,Bivariate.swap_X,map_pow,Bivariate.swap_Y,map_pow,mul_comm]
  have l : (Bivariate.swap (form A U)).natDegree ≤ U.card := by
    rw [eq]
    apply natDegree_sum_le_of_forall_le
    intro T ht
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow T.card).le.trans
      (card_le_card (mem_powerset.mp ht)))
  have t : (Bivariate.swap (form A U)).coeff U.card = X^U.card := by
    rw [eq,finsetSum_coeff,sum_eq_single_of_mem U (mem_powerset.mpr (Subset.refl _))]
    · have m : anc A U U = U := filter_true_of_mem fun x hx => ⟨x,hx,hA.1 x⟩
      rw [m,coeff_C_mul_X_pow,if_pos rfl]
    intro T ht ne
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,ne⟩)
    rw [coeff_C_mul_X_pow,if_neg lt.ne']
  rw [leadingCoeff,natDegree_eq_of_le_of_coeff_ne_zero l (by rw [t]; exact pow_ne_zero _ X_ne_zero),t]

private def edge (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ A x y

private theorem sum_order (h : part A U W) :
    edge A U → edge A W ∨ edge A (U \ W) := by
  rintro ⟨x,hx,y,hy,ne,a⟩
  by_cases v : x ∈ W
  · left
    exact ⟨x,v,y,by by_contra z; exact (h.2.2 x v y (mem_sdiff.mpr ⟨hy,z⟩)).1 a,ne,a⟩
  right
  have u := mem_sdiff.mpr ⟨hx,v⟩
  exact ⟨x,u,y,mem_sdiff.mpr ⟨hy,fun z => (h.2.2 y z x u).2 a⟩,ne,a⟩

private theorem merge {p q : P} {a b : ℕ} {e f g : Prop}
    (pa : is_bonsai_transform_signature p a e) (pb : is_bonsai_transform_signature q b f)
    (h : g → e ∨ f) (t : (Bivariate.swap (p*q)).leadingCoeff = X^(a+b)) :
    is_bonsai_transform_signature (p*q) (a+b) g := by
  obtain ⟨da,p0,p1,pz,⟨r,pr⟩,_,i,j,ia,il,eq⟩ := pa
  obtain ⟨db,q0,q1,qz,⟨s,qr⟩,_,k,l,kb,kl,er⟩ := pb
  have np : p ≠ 0 := by intro z; simp [z] at p0
  have nq : q ≠ 0 := by intro z; simp [z] at q0
  refine ⟨by rw [natDegree_mul np nq,da,db],by rw [eval_mul,p0,q0,one_mul],
    by rw [eval_mul,p1,q1,pow_add],by rw [Polynomial.map_mul,pz,qz,one_mul],
    ⟨r+s,by rw [Polynomial.map_mul,pr,qr,pow_add]⟩,t,i+k,j+l,Nat.add_le_add ia kb,?_,?_⟩
  · intro u
    exact (h u).elim (fun z => Nat.add_lt_add_of_lt_of_le (il z) kb)
      (fun z => Nat.add_lt_add_of_le_of_lt ia (kl z))
  rw [←coeff_one_reverse,reverse_mul_of_domain,mul_coeff_one,coeff_zero_reverse,
    coeff_zero_reverse,coeff_one_reverse,coeff_one_reverse,leadingCoeff_mul,Nat.cast_add,Nat.cast_add]
  linear_combination q.leadingCoeff * eq + p.leadingCoeff * er

private theorem small (hA : is_bonsai_ancestor_order A) (c : U.card = 1) :
    form A U = C X * X + 1 := by
  obtain ⟨r,rfl⟩ := card_eq_one.mp c
  rw [tree_form hA (mem_singleton_self r) (by simp [hA.1]),erase_singleton,empty,map_add,map_one]
  ring

private theorem node (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (hh : ∀ x ∈ U, A r x) (h : is_bonsai_transform_signature
      (form A (U.erase r)) (U.erase r).card (edge A (U.erase r))) :
    is_bonsai_transform_signature (form A U) U.card (edge A U) := by
  let V := U.erase r
  let p := form A V
  have c : U.card = V.card+1 := (card_erase_add_one hr).symm
  have recu : form A U = C (1+X) * (X*p) + (1-X) := by rw [tree_form hA hr hh,mul_assoc]
  obtain ⟨(dp : p.natDegree = V.card),p0,p1,pz,_,_,i,j,le,_,eq⟩ := h
  change p.eval 0 = 1 at p0
  change i ≤ V.card at le
  have np : p ≠ 0 := by intro z; simp [z] at p0
  have w : (1+X : R) ≠ 0 := by
    intro z
    have := congrArg (eval 0) z
    simp at this
  have lt : natDegree (1-X:P) = 1 := by
    rw [show (1-X:P) = -(X-C 1) by simp,natDegree_neg,natDegree_X_sub_C]
  have cases' : 0 < V.card →
      (form A U).natDegree = U.card ∧ (form A U).leadingCoeff = (1+X)*p.leadingCoeff := by
    intro t
    have diff : (1-X:P).natDegree < (C (1+X) * (X*p)).natDegree := by
      rw [lt,natDegree_C_mul w,natDegree_X_mul np,dp]; omega
    rw [recu,natDegree_add_eq_left_of_natDegree_lt diff,leadingCoeff_add_of_degree_lt'
      (degree_lt_degree diff),natDegree_C_mul w,natDegree_X_mul np,dp,c,leadingCoeff_mul,
      leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,one_mul]
    exact ⟨rfl,rfl⟩
  have deg : (form A U).natDegree = U.card := by
    rcases Nat.eq_zero_or_pos V.card with z|z
    · have one : U.card = 1 := by omega
      rw [small hA one,one]
      exact natDegree_eq_one.mpr ⟨X,X_ne_zero,1,by simp⟩
    exact (cases' z).1
  refine ⟨deg,by simp [recu],?_,?_,⟨1,?_⟩,topZ hA U,?_⟩
  · change p.eval 1 = (1+X)^V.card at p1
    simp [recu,p1,c,pow_succ']
  · change p.map (evalRingHom (0:ℝ)) = 1 at pz
    simp [recu,pz]
  · simp [recu]
  rcases Nat.eq_zero_or_pos V.card with z|z
  · have one : U.card = 1 := by omega
    refine ⟨1,0,one.ge,?_,?_⟩
    · rintro ⟨x,hx,y,hy,ne,_⟩
      obtain ⟨u,eu⟩ := card_eq_one.mp one
      simp [eu] at hx hy
      exact (ne (hx.trans hy.symm)).elim
    rw [small hA one]
    have n1 : (C X * X + 1 : P).nextCoeff = 1 := by
      simpa using nextCoeff_C_mul_X_add_C (X_ne_zero : (X:R) ≠ 0) (1:R)
    have l1 : (C X * X + 1 : P).leadingCoeff = X := by
      simpa using leadingCoeff_linear (b := 1) (X_ne_zero : (X:R) ≠ 0)
    rw [n1,l1,Nat.cast_one,Nat.cast_zero]; ring
  have lc := (cases' z).2
  have nx : (form A U).nextCoeff = (form A U).coeff V.card := by
    rw [nextCoeff_of_natDegree_pos (by omega),deg,c,Nat.add_sub_cancel]
  by_cases m : V.card = 1
  · refine ⟨0,1,by omega,by intros; omega,?_⟩
    have a : p = C X * X + 1 := small hA m
    have l1 : p.leadingCoeff = X := by
      rw [a]
      simpa using leadingCoeff_linear (b := 1) (X_ne_zero : (X:R) ≠ 0)
    have f : p.eval 0 = 1 := p0
    have cc : (X*p).coeff 1 = p.coeff 0 := coeff_X_mul p 0
    rw [lc,l1,nx,recu,m,coeff_add,coeff_C_mul,cc,
      coeff_zero_eq_eval_zero,f,coeff_sub,coeff_one,coeff_X]
    simp
    <;> ring
  refine ⟨i,j,by omega,by intros; omega,?_⟩
  have ni : (form A U).coeff V.card = (1+X) * p.nextCoeff := by
    rw [recu,coeff_add,coeff_eq_zero_of_natDegree_lt (show (1-X:P).natDegree < V.card by omega),
      add_zero,coeff_C_mul,nextCoeff_of_natDegree_pos (by omega),dp]
    have t := coeff_X_mul p (V.card-1)
    rw [Nat.sub_add_cancel z] at t
    rw [t]
  rw [lc,nx,ni]
  change (X*(1+X))*p.nextCoeff = _ * p.leadingCoeff at eq
  linear_combination (1+X) * eq
private theorem info (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    is_bonsai_transform_signature (form A U) U.card (edge A U) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · rw [empty,card_empty]
      refine ⟨natDegree_one,eval_one,by simp,by simp,⟨0,by simp⟩,by simp,0,0,le_rfl,?_,?_⟩
      · simp [edge]
      simp [nextCoeff]
    obtain ⟨W,hw⟩ := peel hA hu
    by_cases e : W = U
    · subst W
      obtain ⟨r,hr,hh⟩ := hw.2.1
      exact node hA hr hh (ih _ (erase_ssubset hr))
    obtain ⟨r,hr,_⟩ := hw.2.1
    have a := ih W (Finset.ssubset_iff_subset_ne.mpr ⟨hw.1,e⟩)
    have lt : U \ W ⊂ U := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hw.1 hr))).2 hr⟩
    have cb : U.card = W.card + (U \ W).card := by
      rw [card_sdiff_of_subset hw.1]
      have := card_le_card hw.1
      omega
    have t := topZ hA U
    rw [part_form hw,cb] at t ⊢
    exact merge a (ih _ lt) (sum_order hw) t
end
end BonsaiFamily

theorem bonsai_forest_family_signature {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    is_bonsai_transform_signature (bonsai_forest_family A U) U.card
      (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ A x y) := by
  exact BonsaiFamily.info hA U
