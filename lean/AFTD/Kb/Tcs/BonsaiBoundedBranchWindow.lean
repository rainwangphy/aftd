import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestOmissionRay
import AFTD.Kb.Tcs.BonsaiOmissionIntegralRay
import AFTD.Kb.Tcs.BonsaiForestTransformInjective
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.Weight

/-!
# bonsai_bounded_branch_window

Topic: combinatorics   Node: c94d83dac5c0

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. Arbitrary multiplicities for every fixed bound on branch sizes, using the finite transport argument of experiments 66613 and 66649.

For every natural D there exists a natural K such that whenever n>K+D and two inclusive rooted ancestor orders A and B on Fin n with roots r and s each have at most D inclusive descendants at each nonroot vertex, agreement of bonsai_hook_moment at orders n−j for all natural j≤K implies there is a permutation of Fin n preserving and reflecting the two orders.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiWindow
open Polynomial Finset
open scoped Classical
noncomputable section
local notation "R" => Polynomial ℚ
local notation "P" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
variable {n r : ℕ} {A B : Fin n → Fin n → Prop} {U V W : Finset (Fin n)}

private def anc (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) :=
  U.filter fun x => ∃ y ∈ S, A x y
private def term (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) : P :=
  C (X^(U.card-S.card)) * X^(U.card-(anc A U S).card)
def form (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : P :=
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
    have l : U.card + W.card - (S.card + T.card) = (U.card-S.card)+(W.card-T.card) := by
      have := card_le_card s; have := card_le_card t; omega
    have m : U.card + W.card - ((anc A U S).card + (anc A W T).card) =
        (U.card-(anc A U S).card)+(W.card-(anc A W T).card) := by
      have : (anc A U S).card ≤ U.card := card_filter_le _ _
      have : (anc A W T).card ≤ W.card := card_filter_le _ _
      omega
    simp only [term,eq,card_union_of_disjoint dm,card_union_of_disjoint ds,card_union_of_disjoint d,l,m,
      pow_add,map_mul]
    ring

lemma data (h : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (form A U).map (evalRingHom (0:ℚ)) = 1 ∧
    ∀ j : ℕ, ((σ (form A U)).coeff j).natDegree ≤ j := by
  have inc (S) (s : S ⊆ U) : S ⊆ anc A U S :=
    fun x hx => mem_filter.mpr ⟨s hx,x,hx,h.1 _⟩
  constructor
  · rw [form,Polynomial.map_sum,sum_eq_single_of_mem U (mem_powerset.mpr (Subset.refl _))]
    · have e : anc A U U = U := Subset.antisymm (filter_subset _ _) (inc U (Subset.refl _))
      simp [term,e]
    intro S s ne
    have l : S.card < U.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp s,ne⟩)
    simp [term,zero_pow (Nat.sub_pos_of_lt l).ne']
  intro j
  rw [form,map_sum,finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro S hs
  simp only [term,map_mul,map_pow,Bivariate.swap_Y,Bivariate.swap_X]
  rw [←C_pow]
  rw [coeff_mul_C,coeff_X_pow]
  split
  · rw [one_mul,natDegree_X_pow]
    have := card_le_card (inc S (mem_powerset.mp hs))
    omega
  simp

def menu (D : ℕ) := {w : ℕ × P | ∃ m : ℕ, ∃ T : Fin m → Fin m → Prop,
    is_bonsai_ancestor_order T ∧ ∃ V : Finset (Fin m), 0 < V.card ∧ V.card ≤ D ∧ w = (V.card,form T V)}

lemma menu_fin (D : ℕ) : (menu D).Finite := by
  let enc (k : ℕ) (f : Fin k → Fin (D+1) × Fin (D+1)) : P :=
    ∑ i, C (X^(f i).1.val)*X^(f i).2.val
  have finite := (Set.finite_Iic D).prod
    ((Set.finite_Iic (2^D : ℕ)).biUnion (fun k _ => Set.finite_range (enc k)))
  apply finite.subset
  rintro _ ⟨m,T,h,V,l,u,rfl⟩
  refine ⟨u,?_⟩
  let p := V.powerset
  let e := (Fintype.equivFin ↥p).symm
  have b : Fintype.card ↥p ≤ 2^D := by
    rw [Fintype.card_coe,show p = V.powerset from rfl,card_powerset]
    exact Nat.pow_le_pow_right (by decide) u
  let f (i : Fin (Fintype.card ↥p)) : Fin (D+1) × Fin (D+1) :=
    (⟨V.card-(e i).val.card,by omega⟩,⟨V.card-(anc T V (e i).val).card,by omega⟩)
  have eq : enc _ f = form T V := by
    change (∑ i, term T V (e i).val) = ∑ S ∈ p, term T V S
    rw [e.sum_comp (fun s => term T V s.val),univ_eq_attach,sum_attach p (term T V)]
  exact Set.mem_iUnion₂.mpr ⟨_,b,f,eq⟩

open BonsaiJet in
def pack (A : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (F : Fin r → P) (d a : Fin r → ℕ) :=
  U.card = BonsaiJet.weight d a ∧ form A U = BonsaiJet.block F a

lemma arrays (D : ℕ) :
    ∃ r : ℕ, ∃ F : Fin r → P, ∃ d : Fin r → ℕ,
    (∀ i, 0 < d i) ∧ (∀ i, (F i).map (evalRingHom (0:ℚ)) = 1) ∧
    (∀ i, (F i).natDegree ≤ d i) ∧ (∀ i j, ((σ (F i)).coeff j).natDegree ≤ j) ∧
    (∀ {m : ℕ} {T : Fin m → Fin m → Prop}, is_bonsai_ancestor_order T →
      ∀ V : Finset (Fin m), 0 < V.card → V.card ≤ D → ∃ i, d i = V.card ∧ F i = form T V) := by
  letI : Fintype ↥(menu D) := (menu_fin D).fintype
  let e := (Fintype.equivFin ↥(menu D)).symm
  refine ⟨_,fun i => (e i).val.2,fun i => (e i).val.1,?_⟩
  have all (i) : 0 < (e i).val.1 ∧ ((e i).val.2).map (evalRingHom (0:ℚ)) = 1 ∧
      (e i).val.2.natDegree ≤ (e i).val.1 ∧ ∀ j, ((σ (e i).val.2).coeff j).natDegree ≤ j := by
    obtain ⟨m,T,h,V,l,_,eq⟩ := (e i).property
    rw [eq]
    exact ⟨l,(data h V).1,(BonsaiOmit.bounds T V).1,(data h V).2⟩
  refine ⟨fun i => (all i).1,fun i => (all i).2.1,fun i => (all i).2.2.1,
    fun i => (all i).2.2.2,?_⟩
  intro m T h V l u
  obtain ⟨i,hi⟩ := e.surjective ⟨_,m,T,h,V,l,u,rfl⟩
  exact ⟨i,by simp [hi],by simp [hi]⟩
open BonsaiJet
variable {D : ℕ} {F : Fin r → P} {d : Fin r → ℕ}
def up (a : Fin r → ℕ) (i : Fin r) := fun j => a j + if i=j then 1 else 0

lemma up_pack {a : Fin r → ℕ} {i : Fin r} (l : d i = W.card) (f : F i = form A W)
    (p : pack A U F d a) (t : apart A W U) (g : Disjoint W U) :
    pack A (W ∪ U) F d (up a i) := by
  obtain ⟨b,c⟩ := p
  constructor
  · rw [card_union_of_disjoint g,b,←l]
    simp [BonsaiJet.weight,up,add_mul,sum_add_distrib,add_comm]
  rw [mul_form t g,c,←f]
  simp only [BonsaiJet.block,up,pow_add,prod_mul_distrib]
  rw [mul_comm (F i)]
  simp

def admitPart (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (F : Fin r → P) (d : Fin r → ℕ) :=
  ∃ a, pack A U F d a ∧ ∀ b ≤ a, ∃ V ⊆ U, pack A V F d b

lemma realize (all : ∀ V : Finset (Fin n), 0 < V.card → V.card ≤ D →
      ∃ i, d i = V.card ∧ F i = form A V) (h : is_bonsai_ancestor_order A)
    (size : ∀ x ∈ U, (U.filter (A x)).card ≤ D) : admitPart A U F d := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | u
    · have z : pack A ∅ F d (0:Fin r → ℕ) := by simp [pack,BonsaiJet.block,BonsaiJet.weight,empty]
      refine ⟨0,z,?_⟩
      intro b hb
      have e : b = 0 := funext (fun i => Nat.eq_zero_of_le_zero (hb i))
      exact ⟨∅,Subset.refl _,e.symm ▸ z⟩
    obtain ⟨W,hW,xW,ap⟩ := peel h u
    obtain ⟨x,hx,root⟩ := xW
    have bd : W.card ≤ D := (card_le_card
      (show W ⊆ U.filter (A x) from fun z hz => mem_filter.mpr ⟨hW hz,root z hz⟩)).trans
      (size _ (hW hx))
    obtain ⟨i,l,f⟩ := all W (card_pos.mpr ⟨_,hx⟩) bd
    have sub : U \ W ⊂ U := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (hW hx))).2 hx⟩
    obtain ⟨a,p,q⟩ := ih (U \ W) sub (fun y hy =>
      (card_le_card (filter_subset_filter _ sub.1)).trans (size _ (sub.1 hy)))
    have dj : Disjoint W (U \ W) := disjoint_left.mpr fun y hy h => (mem_sdiff.mp h).2 hy
    refine ⟨up a i,by simpa only [union_sdiff_of_subset hW] using up_pack l f p ap dj,?_⟩
    intro b hb
    by_cases bi : b i = 0
    · have le : b ≤ a := by
        intro j
        by_cases e : i = j
        · subst j; simp [bi]
        simpa [up,e] using hb j
      obtain ⟨V,t,v⟩ := q b le
      exact ⟨V,t.trans sub.1,v⟩
    let c := fun j => b j - if i=j then 1 else 0
    have le : c ≤ a := by
      intro j
      have u := hb j
      change b j ≤ a j + _ at u
      exact Nat.sub_le_iff_le_add.mpr u
    have be : b = up c i := by
      funext j
      by_cases e : i=j
      · subst j; simp [up,c]; omega
      simp [up,c,e]
    obtain ⟨V,t,v⟩ := q c le
    rw [be]
    exact ⟨W ∪ V,union_subset hW (t.trans sub.1),up_pack l f v
      (fun x hx y hy => ap x hx y (t hy)) (dj.mono_right t)⟩
def tr (F : Fin r → P) (d a : Fin r → ℕ) (z : ℝ) :=
  reflect (BonsaiJet.weight d a) ((BonsaiJet.block F a).map (BonsaiOmit.realZ z))
lemma tr_eq {a : Fin r → ℕ} (p : pack A U F d a) (z : ℝ) (hz : 0 < z) :
    tr F d a z = C ((z⁻¹)^U.card)*bonsai_forest_transform A U z := by
  rw [tr,←p.1,←p.2]
  exact BonsaiOmit.one_block _ _ _ hz.ne'

def available (F : Fin r → P) (d c e : Fin r → ℕ) :=
  ∃ n : ℕ, ∃ A B : Fin n → Fin n → Prop, is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
    (∀ a ≤ c, ∃ U, pack A U F d a) ∧ ∀ b ≤ e, ∃ Y, pack B Y F d b

lemma wt_diff (d a c : Fin r → ℕ) (ac : a ≤ c) : BonsaiJet.weight d (c-a) = BonsaiJet.weight d c-BonsaiJet.weight d a := by
  simp only [BonsaiJet.weight,Pi.sub_apply,Nat.sub_mul]
  exact sum_tsub_distrib _ (fun i _ => Nat.mul_le_mul_right _ (ac i))

lemma block_step (F : Fin r → P) (a c : Fin r → ℕ) (m : ℕ) :
    BonsaiJet.block F (fun i => a i + m*(c i-a i)) = BonsaiJet.block F a * (BonsaiJet.block F (c-a))^m := by
  simp only [BonsaiJet.block,Pi.sub_apply,pow_add,prod_mul_distrib,←prod_pow,←pow_mul]
  simp_rw [mul_comm m]

lemma compare {a b c e : Fin r → ℕ} (v : available F d c e)
    (ac : a ≤ c) (be : b ≤ e) (u : BonsaiJet.weight d a = BonsaiJet.weight d b) (s : BonsaiJet.weight d c = BonsaiJet.weight d e)
    (l : BonsaiJet.weight d a < BonsaiJet.weight d c)
    (p : ∀ m : ℕ, let N := BonsaiJet.weight d a + 1 + m*(BonsaiJet.weight d c-BonsaiJet.weight d a)
      ∀ j < N, (bonsai_omission_integral N (BonsaiJet.block F (fun i => a i + m*(c i-a i)))).coeff j =
        (bonsai_omission_integral N (BonsaiJet.block F (fun i => b i + m*(e i-b i)))).coeff j) :
    ∀ z : ℝ, 0 < z → tr F d a z = tr F d b z := by
  obtain ⟨n,A,B,hA,hB,r,t⟩ := v
  obtain ⟨U,hU⟩ := r (c-a) (fun i => Nat.sub_le _ _)
  obtain ⟨V,hV⟩ := r a ac
  obtain ⟨Y,hY⟩ := t (e-b) (fun i => Nat.sub_le _ _)
  obtain ⟨Z,hZ⟩ := t b be
  have du : U.card = BonsaiJet.weight d c-BonsaiJet.weight d a := hU.1.trans (wt_diff d _ _ ac)
  have dy : Y.card = BonsaiJet.weight d c-BonsaiJet.weight d a := by rw [hY.1,wt_diff _ _ _ be,u,s]
  have bz : V.card = Z.card := by rw [hV.1,hZ.1,u]
  intro z hz
  have g := bonsai_forest_omission_ray hA hB
    (Finset.card_pos.mp (by rw [du];omega) : U.Nonempty) (du.trans dy.symm) bz
  rw [tr_eq hV z hz,tr_eq hZ z hz,bz]
  suffices bonsai_forest_transform A V z = bonsai_forest_transform B Z z by rw [this]
  refine g ?_ z
  intro m j hj
  change (bonsai_omission_integral _ (form A V * (form A U)^m)).coeff _ =
    (bonsai_omission_integral _ (form B Z * (form B Y)^m)).coeff _
  rw [du,hV.1,show BonsaiJet.weight d a + m*(BonsaiJet.weight d c-BonsaiJet.weight d a)+1 =
    BonsaiJet.weight d a + 1 + m*(BonsaiJet.weight d c-BonsaiJet.weight d a) by omega] at hj ⊢
  rw [hV.2,hU.2,hZ.2,hY.2,←block_step,←block_step]
  exact p m j hj

def bad (F : Fin r → P) (d a b : Fin r → ℕ) (k : ℕ) :=
  k ≤ BonsaiJet.weight d a ∧ BonsaiJet.weight d a = BonsaiJet.weight d b ∧ available F d a b ∧
  (∀ j ≤ k, (bonsai_omission_integral (BonsaiJet.weight d a+1) (BonsaiJet.block F a)).coeff j =
    (bonsai_omission_integral (BonsaiJet.weight d a+1) (BonsaiJet.block F b)).coeff j) ∧
  ¬ ∀ z : ℝ, 0 < z → tr F d a z = tr F d b z

lemma cut (F : Fin r → P) (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (de : ∀ i, (F i).natDegree ≤ d i)
    (tri : ∀ i j, ((σ (F i)).coeff j).natDegree ≤ j) :
    ∃ k, ∀ a b, ¬ bad F d a b k := by
  by_contra! fails
  choose a b h using fails
  let w := fun k => BonsaiJet.weight d (a k)
  obtain ⟨g,hg,hw⟩ := Filter.strictMono_subseq_of_id_le (u:=w) (fun i => (h i).1)
  let s := fun i => BonsaiJet.weight d (a (g i))+1
  have hs : StrictMono s := fun i j l => Nat.succ_lt_succ (hw l)
  obtain ⟨u,v,uv,ac,be,ray⟩ := bonsai_omission_integral_ray F d hd hF de tri s hs
    (fun i => a (g i)) (fun i => b (g i))
    (fun i => ⟨Nat.lt_succ_of_le ((hg.id_le i).trans (h (g i)).1),rfl,
      congrArg Nat.succ (h (g i)).2.1.symm⟩)
    (fun i j hj => (h (g i)).2.2.2.1 j (hj.trans (hg.id_le i)))
  apply (h (g u)).2.2.2.2
  apply compare (h (g v)).2.2.1 ac be (h (g u)).2.1 (h (g v)).2.1 (hw uv)
  intro m
  simpa only [s,Nat.add_sub_add_right,BonsaiJet.block] using ray m
end
end BonsaiWindow
theorem bonsai_bounded_forest_window (D : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} {A B : Fin n → Fin n → Prop},
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      ∀ U V : Finset (Fin n), U.card = V.card → K ≤ U.card →
      (∀ x ∈ U, {y | y ∈ U ∧ A x y}.ncard ≤ D) →
      (∀ x ∈ V, {y | y ∈ V ∧ B x y}.ncard ≤ D) →
      (∀ j ≤ K, (bonsai_omission_integral (U.card+1) (bonsai_forest_omissions A U)).coeff j =
        (bonsai_omission_integral (U.card+1) (bonsai_forest_omissions B V)).coeff j) →
      ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
        ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  classical
  obtain ⟨r,F,d,hd,hF,de,tri,all⟩ := BonsaiWindow.arrays D
  obtain ⟨k,pass⟩ := BonsaiWindow.cut F d hd hF de tri
  refine ⟨k,?_⟩
  intro n A B hA hB U V eq h s t hold
  obtain ⟨a,p,q⟩ := BonsaiWindow.realize (U:=U) (all hA) hA (fun x hx => by
    simpa only [←Set.ncard_coe_finset,Finset.coe_filter] using s x hx)
  obtain ⟨b,v,w⟩ := BonsaiWindow.realize (U:=V) (all hB) hB (fun x hx => by
    simpa only [←Set.ncard_coe_finset,Finset.coe_filter] using t x hx)
  have test : ∀ z : ℝ, 0 < z → BonsaiWindow.tr F d a z = BonsaiWindow.tr F d b z := by
    by_contra ne
    apply pass a b
    refine ⟨p.1 ▸ h,p.1.symm.trans (eq.trans v.1),⟨n,A,B,hA,hB,?_,?_⟩,?_,ne⟩
    · intro c l; obtain ⟨W,_,f⟩ := q c l; exact ⟨_,f⟩
    · intro c l; obtain ⟨W,_,f⟩ := w c l; exact ⟨_,f⟩
    rw [←p.1,←p.2,←v.2]
    exact hold
  apply bonsai_forest_transform_injective hA hB eq
  intro z hz
  have g := test z hz
  rw [BonsaiWindow.tr_eq p z hz,BonsaiWindow.tr_eq v z hz,eq] at g
  exact mul_left_cancel₀ (by simp [hz.ne']) g
open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiBoundedRoot
open Polynomial Finset
open scoped Classical
noncomputable section
variable {n D k : ℕ} {A B : Fin n → Fin n → Prop} {r s : Fin n}

def hull (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) := U.filter fun x => ∃ y ∈ S, A x y
def raw (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (S : Finset (Fin n)) : Polynomial ℚ :=
  C (1 / ((hull A U S).card + 1:ℚ)) * X^(U.card-S.card)
def it (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  bonsai_omission_integral (U.card+1) (bonsai_forest_omissions A U)
def top (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Polynomial ℚ :=
  C (1 / ((hull A univ S).card:ℚ)) * X^(n-S.card)

lemma expand (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    it A U = ∑ S ∈ U.powerset, raw A U S := by
  rw [it,bonsai_omission_integral,bonsai_forest_omissions]
  simp only [finsetSum_coeff,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  let j := U.card - (hull A U S).card
  have l : j ≤ U.card := Nat.sub_le _ _
  rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le l))]
  · have e : ((U.card+1:ℕ):ℚ)-j = (hull A U S).card + (1:ℚ) := by
      have b : (hull A U S).card ≤ U.card := card_filter_le _ _
      rw [Nat.cast_succ,show j = U.card - (hull A U S).card from rfl,Nat.cast_sub b]; ring
    rw [coeff_C_mul_X_pow,if_pos (show j = U.card-(U.filter fun x => ∃ y ∈ S, A x y).card from rfl),raw,e,one_div,mul_comm]
  intro i _ ne
  rw [coeff_C_mul_X_pow,if_neg (show i ≠ U.card-(U.filter fun x => ∃ y ∈ S, A x y).card from ne),zero_mul]

lemma count (hA : is_bonsai_ancestor_order A) (hr : ∀ x, A r x) :
    (1+X)*it A (univ.erase r) = (∑ S ∈ (univ:Finset (Fin n)).powerset, top A S) + X^n := by
  let T := (univ : Finset (Fin n)).erase r
  have c : T.card + 1 = n := by rw [show T = univ.erase r from rfl,card_erase_add_one (mem_univ _),card_univ,Fintype.card_fin]
  have up (x : Fin n) (h : A x r) : x = r := hA.2.1 _ _ h (hr x)
  have rn : r ∉ T := notMem_erase _ _
  have size (S : Finset (Fin n)) (ne : S.Nonempty) :
      (hull A univ S).card = (hull A T S).card + 1 := by
    have eq : hull A univ S = insert r (hull A T S) := by
      ext x
      by_cases h : x = r
      · subst x
        obtain ⟨y,hy⟩ := ne
        exact iff_of_true (mem_filter.mpr ⟨mem_univ _,y,hy,hr _⟩) (mem_insert_self _ _)
      · simp [hull,T,h]
    have nn : r ∉ hull A T S := fun h => rn (mem_filter.mp h).1
    rw [eq,card_insert_of_notMem nn]
  have ins : (∑ S ∈ T.powerset, top A (insert r S)) = ∑ S ∈ T.powerset, raw A T S := by
    refine sum_congr rfl fun S hs => ?_
    have a : hull A T (insert r S) = hull A T S := by
      ext x
      simp only [hull,mem_filter,mem_insert]
      constructor
      · rintro ⟨hx,y,rfl|hy,h⟩
        · exact ((mem_erase.mp hx).1 (up _ h)).elim
        · exact ⟨hx,y,hy,h⟩
      · exact fun ⟨hx,y,hy,h⟩ => ⟨hx,y,.inr hy,h⟩
    rw [top,raw,size _ (insert_nonempty _ _),a,Nat.cast_succ,
      card_insert_of_notMem (fun h => rn (mem_powerset.mp hs h)),
      show n - (S.card + 1) = T.card - S.card by omega]
  have corr : X * (∑ S ∈ T.powerset, raw A T S) - (∑ S ∈ T.powerset, top A S) = X^n := by
    rw [mul_sum,←sum_sub_distrib,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp [top,raw,hull,←pow_succ',c]
    intro S hs ne
    have b := card_le_card (mem_powerset.mp hs)
    rw [raw,top,size S (nonempty_iff_ne_empty.mpr ne),Nat.cast_succ,
      show n - S.card = T.card - S.card + 1 by omega,pow_succ']
    ring
  have all : (univ : Finset (Fin n)).powerset = (insert r T).powerset := by
    rw [show insert r T = univ from insert_erase (mem_univ _)]
  change (1+X)*it A T = _
  rw [all,sum_powerset_insert rn,ins,expand,add_mul,one_mul,←corr]
  abel

lemma read (hA : is_bonsai_ancestor_order A) (hr : ∀ x, A r x)
    (b : ∀ x, x ≠ r → {y | A x y}.ncard ≤ D) (j : ℕ) (hj : j+D < n) :
    ((1+X)*it A (univ.erase r)).coeff j = bonsai_hook_moment A (n-j) := by
  rw [count hA hr,coeff_add,coeff_X_pow,if_neg (by omega),add_zero,finsetSum_coeff,
    bonsai_hook_moment,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun S hs => ?_
  rw [top,coeff_C_mul_X_pow]
  have l : S.card ≤ n := by simpa using S.card_le_univ
  by_cases e : S.card = n-j
  · rw [if_pos (by omega),if_pos e]
    have ca : {u : Fin n | ∀ v ∈ S, A u v} = {r} := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]
      refine ⟨fun p => ?_,fun g v _ => g.symm ▸ hr v⟩
      by_contra ne
      have a : (↑S : Set (Fin n)) ⊆ {y | A x y} := fun v hv => p v hv
      have c := (Set.ncard_le_ncard a).trans (b _ ne)
      rw [Set.ncard_coe_finset] at c
      omega
    have hu : {u : Fin n | ∃ v ∈ S, A u v} = (↑(hull A univ S) : Set (Fin n)) := by
      ext; simp [hull]
    rw [ca,hu,Set.ncard_coe_finset,Set.ncard_singleton,Nat.cast_one]
  rw [if_neg (by omega),if_neg e]

lemma unpack (p q : Polynomial ℚ) (k : ℕ)
    (h : ∀ j ≤ k, ((1+X)*p).coeff j = ((1+X)*q).coeff j) (j : ℕ) (hj : j ≤ k) :
    p.coeff j = q.coeff j := by
  induction j with
  | zero => simpa [add_mul] using h 0 hj
  | succ j ih =>
    have e := h _ hj
    rwa [add_mul,add_mul,one_mul,one_mul,coeff_add,coeff_add,coeff_X_mul,coeff_X_mul,
        ih (by omega),add_left_inj] at e
lemma join (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B) (hr : ∀ x, A r x)
    (hs : ∀ x, B s x) (f : Fin n → Fin n)
    (pf : Set.BijOn f (↑(univ.erase r)) (↑(univ.erase s)))
    (iso : ∀ x ∈ univ.erase r, ∀ y ∈ univ.erase r, A x y ↔ B (f x) (f y)) :
    ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (e x) (e y) := by
  let g := fun x => if x = r then s else f x
  have g0 : g r = s := if_pos rfl
  have mem (x) (l : x ≠ r) : x ∈ univ.erase r := mem_erase.mpr ⟨l,mem_univ _⟩
  have ne (x) (l : x ≠ r) : f x ≠ s := (mem_erase.mp (pf.mapsTo (mem _ l))).1
  have inj : Function.Injective g := by
    intro x y t
    by_cases a : x = r <;> by_cases b : y = r
    · exact a.trans b.symm
    · rw [a,g0,show g y = _ from if_neg b] at t
      exact (ne _ b t.symm).elim
    · rw [b,g0,show g x = _ from if_neg a] at t
      exact (ne _ a t).elim
    exact pf.injOn (mem _ a) (mem _ b) (by simpa [g,a,b] using t)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),?_⟩
  intro x y
  change A x y ↔ B (g x) (g y)
  by_cases a : x = r
  · subst x; rw [g0]; exact iff_of_true (hr _) (hs _)
  rw [show g x = f x from if_neg a]
  by_cases b : y = r
  · subst y
    rw [g0]
    exact iff_of_false (fun h => a (hA.2.1 _ _ h (hr x))) (fun h => ne _ a (hB.2.1 _ _ h (hs _)))
  rw [show g y = f y from if_neg b]
  exact iso x (mem x a) y (mem y b)
end
end BonsaiBoundedRoot

theorem bonsai_bounded_branch_window (D : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ}, K+D < n → ∀ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      ∀ r s : Fin n, (∀ x, A r x) → (∀ x, B s x) →
      (∀ x, x ≠ r → {y | A x y}.ncard ≤ D) →
      (∀ x, x ≠ s → {y | B x y}.ncard ≤ D) →
      (∀ j ≤ K, bonsai_hook_moment A (n-j) = bonsai_hook_moment B (n-j)) →
      ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (e x) (e y) := by
  obtain ⟨k,h⟩ := bonsai_bounded_forest_window D
  refine ⟨k,?_⟩
  intro n u A B hA hB r s hr hs da db m
  have c (x : Fin n) : (Finset.univ.erase x).card + 1 = n := by
    rw [Finset.card_erase_add_one (Finset.mem_univ x),Finset.card_univ,Fintype.card_fin]
  have t := h hA hB (Finset.univ.erase r) (Finset.univ.erase s)
    (Nat.add_right_cancel ((c r).trans (c s).symm)) (by have := c r; omega)
    (fun x hx => (Set.ncard_le_ncard (fun y hy => hy.2)).trans (da x (Finset.mem_erase.mp hx).1))
    (fun x hx => (Set.ncard_le_ncard (fun y hy => hy.2)).trans (db x (Finset.mem_erase.mp hx).1))
  have p := BonsaiBoundedRoot.unpack (BonsaiBoundedRoot.it A (Finset.univ.erase r))
    (BonsaiBoundedRoot.it B (Finset.univ.erase s)) k (fun j hj => by
      rw [BonsaiBoundedRoot.read hA hr da j (by omega),BonsaiBoundedRoot.read hB hs db j (by omega),m j hj])
  unfold BonsaiBoundedRoot.it at p
  rw [c r,c s] at p
  rw [c r] at t
  obtain ⟨f,b,e⟩ := t p
  exact BonsaiBoundedRoot.join hA hB hr hs f b e
