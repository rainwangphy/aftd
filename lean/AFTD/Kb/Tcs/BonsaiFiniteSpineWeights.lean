import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.BonsaiSpinePowerRigidity
import AFTD.Kb.Tcs.BonsaiMarkedOmissionRay
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.BonsaiForestOmissionRay
import AFTD.Kb.Tcs.BonsaiForestFamilySignature
import AFTD.Kb.Tcs.BonsaiForestFamilyEval
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.IsBonsaiTransformSignature
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.F

/-!
# bonsai_finite_spine_weights

Topic: combinatorics   Node: e3a15a25d990

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Extending uniform reconstruction to a bounded chain of ancestors above the central vertex. Experiments 66948 and 66956.

For fixed D the pairs of exterior size and weighted bivariate sample polynomial form a finite set. Use an inclusive ancestor order and a vertex v with at most D vertices outside its descendant set. For each subset of the exterior, use its number of omissions and the number of exterior nonancestors of v with no sampled descendant as exponents, and count the common ancestors of the sample and v as weight.
-/

namespace BonsaiSlice
open Polynomial Finset BonsaiBoundedRoot
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
local notation "R" => Polynomial ℚ
local notation "P" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
variable {n : ℕ} {A : Fin n → Fin n → Prop}
local notation "Vt" => Finset (Fin n)
def term (A : Fin n → Fin n → Prop) (U V : Vt) (f : Vt → ℕ) (s : Vt) : P :=
  C (C (f s : ℚ) * X^(U.card-s.card)) * X^(V.card-(hull A V s).card)
def body (A : Fin n → Fin n → Prop) (U V : Vt) (f : Vt → ℕ) : P :=
  ∑ s ∈ U.powerset, term A U V f s
lemma pure (A : Fin n → Fin n → Prop) (U : Vt) :
    body A U U (fun _ => 1) = bonsai_forest_omissions A U := by
  simp [body,term,hull,bonsai_forest_omissions]
lemma vacant (A : Fin n → Fin n → Prop) (U : Vt) :
    body A U ∅ (fun _ => 1) = C ((1+X:R)^U.card) := by
  rw [←sum_pow_mul_eq_add_pow,_root_.map_sum]
  simp [body,term,hull]
lemma product (A : Fin n → Fin n → Prop) (U W V Y : Vt) (f g h : Vt → ℕ)
    (d : Disjoint U W) (v : V ⊆ U) (y : Y ⊆ W)
    (l : ∀ x ∈ V, ∀ z ∈ W, ¬ A x z)
    (r : ∀ x ∈ Y, ∀ z ∈ U, ¬ A x z)
    (w : ∀ S ⊆ U, ∀ T ⊆ W, f (S ∪ T) = g S * h T) :
    body A (U ∪ W) (V ∪ Y) f = body A U V g * body A W Y h := by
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
  unfold body
  rw [sum_mul_sum,←sum_product']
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
    have dv : Disjoint V Y := d.mono v y
    have dm : Disjoint (hull A V S) (hull A Y T) :=
      dv.mono (filter_subset _ _) (filter_subset _ _)
    have eq : hull A (V ∪ Y) (S ∪ T) = hull A V S ∪ hull A Y T := by
      ext x
      simp only [hull,mem_filter,mem_union]
      constructor
      · rintro ⟨hx|hx,z,hz|hz,he⟩
        · exact .inl ⟨hx,z,hz,he⟩
        · exact (l x hx z (t hz) he).elim
        · exact (r x hx z (s hz) he).elim
        · exact .inr ⟨hx,z,hz,he⟩
      rintro (⟨hx,z,hz,he⟩|⟨hx,z,hz,he⟩)
      · exact ⟨.inl hx,z,.inl hz,he⟩
      exact ⟨.inr hx,z,.inr hz,he⟩
    have us := card_le_card s
    have wt := card_le_card t
    have vs : (hull A V S).card ≤ V.card := card_filter_le _ _
    have yt : (hull A Y T).card ≤ Y.card := card_filter_le _ _
    dsimp only
    rw [term,term,term,w _ s _ t,eq,card_union_of_disjoint d,card_union_of_disjoint ds,
      card_union_of_disjoint dv,card_union_of_disjoint dm,
      show U.card + W.card - (S.card + T.card) = (U.card-S.card)+(W.card-T.card) by omega,
      show V.card + Y.card - ((hull A V S).card+(hull A Y T).card) =
        (V.card-(hull A V S).card) + (Y.card-(hull A Y T).card) by omega]
    simp only [Nat.cast_mul,pow_add,map_mul]
    ring


lemma fields (ha : is_bonsai_ancestor_order A) (U V : Vt) (v : V ⊆ U)
    (f : Vt → ℕ) (e : f U = 1) :
    (body A U V f).map (evalRingHom (0:ℚ)) = 1 ∧
    (body A U V f).natDegree ≤ U.card ∧
    (σ (body A U V f)).natDegree ≤ U.card ∧
    ∀ j, ((σ (body A U V f)).coeff j).natDegree ≤ j := by
  have inc (S : Vt) (s : S ⊆ U) :
      V.card-(hull A V S).card ≤ U.card-S.card := by
    rw [←card_sdiff_of_subset (show hull A V S ⊆ V from filter_subset _ _),
      ←card_sdiff_of_subset s]
    apply card_le_card
    intro x hx
    obtain ⟨h,g⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨v h,fun a => g (mem_filter.mpr ⟨h,x,a,ha.1 x⟩)⟩
  have sw (s : Vt) : σ (term A U V f s) =
      C (C (f s:ℚ)) * X^(U.card-s.card) * C (X^(V.card-(hull A V s).card)) := by
    simp only [term,map_mul,map_pow,Bivariate.swap_Y,Bivariate.swap_C,
      map_C,map_X]
  unfold body
  rw [map_sum]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Polynomial.map_sum,sum_eq_single_of_mem U (mem_powerset.mpr (Subset.refl _))]
    · have z := Nat.eq_zero_of_le_zero (by simpa using inc U (Subset.refl _) :
        V.card - (hull A V U).card ≤ 0)
      simp [term,e,z]
    intro S s ne
    have l : S.card < U.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp s,ne⟩)
    simp [term,zero_pow (Nat.sub_pos_of_lt l).ne']
  · apply natDegree_sum_le_of_forall_le
    intro s hs
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
      ((inc s (mem_powerset.mp hs)).trans (Nat.sub_le _ _)))
  · apply natDegree_sum_le_of_forall_le
    intro s hs
    rw [sw]
    exact (natDegree_mul_C_le _ _).trans ((natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le _).trans (Nat.sub_le _ _)))
  intro j
  rw [finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  rw [sw,coeff_mul_C,coeff_C_mul_X_pow]
  split
  next hj =>
      rw [hj]
      exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (inc _ (mem_powerset.mp hs)))
  simp

lemma evalSum (A : Fin n → Fin n → Prop) (U V : Vt) (f : Vt → ℕ) (l : V.card < n) :
    bonsai_omission_integral n (body A U V f) =
      ∑ s ∈ U.powerset, C ((f s:ℚ) / (n-(V.card-(hull A V s).card:ℕ):ℚ)) * X^(U.card-s.card) := by
  rw [bonsai_omission_integral,body]
  simp only [finsetSum_coeff,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  let j := V.card - (hull A V S).card
  have jl : j < n := lt_of_le_of_lt (Nat.sub_le _ _) l
  rw [sum_eq_single_of_mem j (mem_range.mpr jl)]
  · rw [term,coeff_C_mul_X_pow,if_pos rfl,div_eq_mul_inv,map_mul]
    unfold j
    ring
  intro i _ ne
  rw [term,coeff_C_mul_X_pow,if_neg ne,zero_mul]

end
end BonsaiSlice





namespace BonsaiCrown
open Polynomial Finset BonsaiSlice
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 4000
local notation "R" => Polynomial ℚ
local notation "P" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
variable {n : ℕ} {A : Fin n → Fin n → Prop} {p v : Fin n}
local notation "Vt" => Finset (Fin n)
def lower (A : Fin n → Fin n → Prop) (v : Fin n) : Vt := univ.filter (A v)
def outside (A : Fin n → Fin n → Prop) (v : Fin n) : Vt := (lower A v)ᶜ
def upper (A : Fin n → Fin n → Prop) (v : Fin n) : Vt := univ.filter fun x => A x v
def side (A : Fin n → Fin n → Prop) (v : Fin n) : Vt := (outside A v) \ (upper A v)
def count (A : Fin n → Fin n → Prop) (v : Fin n) (T : Vt) :=
  ((upper A v).filter fun x => ∀ y ∈ T, A x y).card
def G (A : Fin n → Fin n → Prop) (v : Fin n) := body A (outside A v) (side A v) (count A v)
def parent (A : Fin n → Fin n → Prop) (p v : Fin n) :=
  A p v ∧ p≠v ∧ ∀ x, A x v → x≠v → A x p
def limb (A : Fin n → Fin n → Prop) (p v : Fin n) : Vt := lower A p \ insert p (lower A v)

@[simp] lemma lo {x : Fin n} : x ∈ lower A v ↔ A v x := by simp [lower]
@[simp] lemma up {x : Fin n} : x ∈ upper A v ↔ A x v := by simp [upper]
@[simp] lemma out {x : Fin n} : x ∈ outside A v ↔ ¬ A v x := by simp [outside]
@[simp] lemma sd {x : Fin n} : x ∈ side A v ↔ ¬ A v x ∧ ¬ A x v := by simp [side]
@[simp] lemma li {x : Fin n} : x ∈ limb A p v ↔ A p x ∧ x ≠ p ∧ ¬ A v x := by simp [limb]
lemma an (ha : is_bonsai_ancestor_order A) (h : parent A p v) : ¬ A v p :=
  fun l => h.2.1 (ha.2.1 p v h.1 l)
lemma options (ha : is_bonsai_ancestor_order A) (v : Fin n) :
    (∀ x, A v x) ∨ ∃ p, parent A p v := by
  obtain ⟨r,hr⟩ := ha.2.2.2.1
  by_cases e : r=v
  · exact .inl (e ▸ hr)
  let u := (upper A v).erase v
  have ru : r ∈ u := mem_erase.mpr ⟨e,up.mpr (hr v)⟩
  obtain ⟨p,hp,t⟩ := Finset.exists_max_image u (fun x => (upper A x).card) ⟨_,ru⟩
  obtain ⟨np,q⟩ := mem_erase.mp hp
  refine .inr ⟨p,up.mp q,np,?_⟩
  intro x b c
  by_contra d
  have l := (ha.2.2.2.2 x p v b (up.mp q)).resolve_left d
  have sub : upper A p ⊂ upper A x := by
    refine ⟨fun y hy => up.mpr (ha.2.2.1 _ _ _ (up.mp hy) l),?_⟩
    exact fun back => d (up.mp (back (up.mpr (ha.1 x))))
  exact (t x (mem_erase.mpr ⟨c,up.mpr b⟩)).not_gt (card_lt_card sub)

lemma noncross (ha : is_bonsai_ancestor_order A) {x y : Fin n}
    (hx : x ∈ side A v) (hy : A v y) : ¬ A x y :=
  fun b => (ha.2.2.2.2 x v y b hy).elim (sd.mp hx).2 (sd.mp hx).1

lemma pieces (ha : is_bonsai_ancestor_order A) (h : parent A p v) :
    outside A v = outside A p ∪ insert p (limb A p v) ∧
    Disjoint (outside A p) (insert p (limb A p v)) ∧
    side A v = side A p ∪ limb A p v ∧
    Disjoint (side A p) (limb A p v) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    simp only [out,mem_union,mem_insert,li]
    constructor
    · intro b
      by_cases a : A p x
      · exact .inr (or_iff_not_imp_left.mpr (fun ne => ⟨a,ne,b⟩))
      exact .inl a
    rintro (b|e|⟨_,_,l⟩)
    · exact fun t => b (ha.2.2.1 _ _ _ h.1 t)
    · rw [e]; exact an ha h
    exact l
  · refine disjoint_left.mpr ?_
    intro x hx hy
    rcases mem_insert.mp hy with e|f
    · subst x; exact out.mp hx (ha.1 p)
    exact out.mp hx (li.mp f).1
  · ext x
    simp only [sd,mem_union,li]
    constructor
    · rintro ⟨a,b⟩
      by_cases c : A p x
      · exact .inr ⟨c,fun e => b (e.symm ▸ h.1),a⟩
      exact .inl ⟨c,fun d => b (ha.2.2.1 _ _ _ d h.1)⟩
    rintro (⟨b,c⟩|⟨b,c,d⟩)
    · exact ⟨fun t => b (ha.2.2.1 _ _ _ h.1 t),
        fun t => c (h.2.2 x t (fun e => b (e.symm ▸ h.1)))⟩
    exact ⟨d,fun t => c (ha.2.1 _ _ (h.2.2 x t (fun e => d (e.symm ▸ ha.1 v))) b)⟩
  exact disjoint_left.mpr fun _ hx hy => (sd.mp hx).1 (li.mp hy).1

lemma sizes (ha : is_bonsai_ancestor_order A) (h : parent A p v) :
    (outside A v).card = (outside A p).card + ((limb A p v).card+1) ∧
    (side A v).card = (side A p).card + (limb A p v).card := by
  obtain ⟨e,b,g,r⟩ := pieces ha h
  rw [e,g,card_union_of_disjoint b,card_union_of_disjoint r,card_insert_of_notMem (by simp)]
  exact ⟨rfl,rfl⟩

lemma full (ha : is_bonsai_ancestor_order A) (v : Fin n) :
    count A v (outside A v) = 1 := by
  obtain ⟨r,hr⟩ := ha.2.2.2.1
  unfold count
  have e : ((upper A v).filter fun x => ∀ y ∈ outside A v, A x y) = {r} := by
    ext x
    rw [mem_filter,up,mem_singleton]
    refine ⟨fun t => ha.2.1 x r ?_ (hr x),fun l => by subst x; exact ⟨hr _,fun y _ => hr _⟩⟩
    by_cases g : A v r
    · exact ha.2.2.1 _ _ _ t.1 g
    exact t.2 r (out.mpr g)
  rw [e,card_singleton]

lemma ignore (ha : is_bonsai_ancestor_order A) (S T : Vt) (t : T ⊆ lower A v) :
    count A v (S ∪ T) = count A v S := by
  unfold count
  congr 1
  ext x
  rw [mem_filter,mem_filter,up]
  refine ⟨fun h => ⟨h.1,fun y hy => h.2 y (mem_union_left _ hy)⟩,?_⟩
  intro h
  exact ⟨h.1,fun y hy => (mem_union.mp hy).elim (h.2 y)
    (fun b => ha.2.2.1 _ _ _ h.1 (lo.mp (t b)))⟩


lemma addCount (ha : is_bonsai_ancestor_order A) (h : parent A p v) (T : Vt)
    (t : T ⊆ outside A v) :
    count A v T = count A p T + if T = ∅ then 1 else 0 := by
  have en : upper A v = insert v (upper A p) := by
    ext x
    rw [up,mem_insert,up]
    exact ⟨fun a => or_iff_not_imp_left.mpr (h.2.2 x a),
      fun e => e.elim (fun b => b.symm ▸ ha.1 v) (fun a => ha.2.2.1 _ _ _ a h.1)⟩
  have vn : v ∉ upper A p := fun g => an ha h (up.mp g)
  by_cases z : T=∅
  · subst T
    simp [count,en,vn]
  have b : ¬ ∀ y ∈ T, A v y := by
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr z
    exact fun a => out.mp (t hy) (a y hy)
  simp only [count,en,filter_insert,if_neg b,if_neg z,add_zero]

lemma factor (ha : is_bonsai_ancestor_order A) (h : parent A p v) :
    body A (outside A v) (side A v) (count A p) =
      G A p * (C (1+X) * bonsai_forest_omissions A (limb A p v)) := by
  let F := limb A p v
  have below : insert p F ⊆ lower A p := by
    intro x hx
    exact lo.mpr ((mem_insert.mp hx).elim (fun e => e.symm ▸ ha.1 p) (fun t => (li.mp t).1))
  have f : body A (insert p F) F (fun _ => 1) = C (1+X) * bonsai_forest_omissions A F := by
    have dis : Disjoint ({p}:Vt) F := by simp [F]
    have y := product A {p} F ∅ F (fun _ => 1) (fun _ => 1) (fun _ => 1)
      dis (empty_subset _) (Subset.refl _) (by simp)
      (by
        intro x hx z hz
        rw [mem_singleton] at hz
        subst z
        exact fun a => (li.mp hx).2.1 (ha.2.1 x p a (li.mp hx).1))
      (by simp)
    simpa only [singleton_union,empty_union,vacant,pure,card_singleton,pow_one] using y
  obtain ⟨l,d,e,_⟩ := pieces ha h
  rw [l,e,←show body A (insert p (limb A p v)) (limb A p v) (fun _ => 1) = _ from f]
  exact product A (outside A p) (insert p F) (side A p) F _ (count A p) (fun _ => 1)
    d sdiff_subset (subset_insert _ _)
    (fun x hx y hy => noncross ha hx (lo.mp (below hy)))
    (fun x hx y hy a => out.mp hy (ha.2.2.1 _ _ _ (li.mp hx).1 a))
    (fun S _ T ht => (ignore ha S T (ht.trans below)).trans (mul_one _).symm)

lemma step (ha : is_bonsai_ancestor_order A) (h : parent A p v) :
    G A v = C (X^(outside A v).card) * X^(side A v).card +
      G A p * (C (1+X) * bonsai_forest_omissions A (limb A p v)) := by
  rw [←factor ha h,G,←sub_eq_iff_eq_add,body,body,←sum_sub_distrib,
      sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · have a : count A v ∅ = count A p ∅ + 1 := by
      simpa using addCount ha h ∅ (empty_subset _)
    simp [term,BonsaiBoundedRoot.hull,a,map_add,add_mul]
  intro T ht ne
  simp only [term,addCount ha h T (mem_powerset.mp ht),if_neg ne,add_zero,sub_self]

lemma root (ha : is_bonsai_ancestor_order A) (hv : ∀ x, A v x) :
    outside A v = ∅ ∧ side A v = ∅ ∧ G A v = 1 := by
  have e : outside A v = ∅ := by ext; simp [hv]
  have s : side A v = ∅ := by simp [side,e]
  have z := full ha v
  rw [e] at z
  exact ⟨e,s,by simp [G,e,s,body,term,z,BonsaiBoundedRoot.hull]⟩

open BonsaiOmit BonsaiSpine
local notation "S" => Polynomial (Polynomial ℝ)
def reflects (g : P) (d : ℕ) (L : List S) :=
  ∀ z : ℝ, z ≠ 0 → reflect d (g.map (realZ z)) =
    C ((z⁻¹)^d) * X^L.length * (shape L).map (evalRingHom z)
def specs (g : P) (d : ℕ) :=
  g.map (evalRingHom (0:ℚ)) = 1 ∧ g.natDegree ≤ d ∧ (σ g).natDegree ≤ d ∧
    ∀ j, ((σ g).coeff j).natDegree ≤ j
lemma spec (ha : is_bonsai_ancestor_order A) (v : Fin n) : specs (G A v) (outside A v).card :=
  fields ha _ _ sdiff_subset _ (full ha v)
lemma reflectAdd (m : ℕ) (a b : Polynomial ℝ) :
    reflect m (a+b) = reflect m a + reflect m b := by
  ext j
  simp only [coeff_add,coeff_reflect]
lemma reflectStep (ha : is_bonsai_ancestor_order A) (h : parent A p v)
    {L : List S} (c : (side A p).card + L.length = (outside A p).card)
    (g : reflects (G A p) (outside A p).card L) :
    reflects (G A v) (outside A v).card (bonsai_forest_family A (limb A p v) :: L) := by
  intro z hz
  let F := limb A p v
  have l := (sizes ha h).1
  have r := (sizes ha h).2
  have b : (side A v).card + (L.length+1) = (outside A v).card := by omega
  have d : ((G A p).map (realZ z)).natDegree ≤ (outside A p).card := natDegree_map_le.trans (spec ha p).2.1
  have t : ((bonsai_forest_omissions A F).map (realZ z)).natDegree ≤ F.card :=
    natDegree_map_le.trans (bounds A F).1
  rw [step ha h,Polynomial.map_add,reflectAdd,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      reflect_C_mul_X_pow,revAt_le (show (side A v).card ≤ (outside A v).card by omega),
      show (outside A v).card-(side A v).card=L.length+1 by omega,
      Polynomial.map_mul,Polynomial.map_mul,map_C]
  have a : (realZ z) (1+X) = 1+z⁻¹ := by simp [realZ]
  have x : (realZ z) (X^(outside A v).card) = (z⁻¹)^(outside A v).card := by simp [realZ]
  rw [a,x,l,show (limb A p v).card+1 = 1+(limb A p v).card by omega,reflect_mul _ _ d
      (natDegree_mul_le_of_le (show (C (1+z⁻¹)).natDegree ≤ 1 by simp) t),
      reflect_mul _ _ (show (C (1+z⁻¹)).natDegree ≤ 1 by simp) t,reflect_C,
      one_block _ _ _ hz,g z hz,shape,List.length_cons,Polynomial.map_add,Polynomial.map_one,
      Polynomial.map_mul,map_C,Polynomial.map_mul,bonsai_forest_family_eval]
  have co : (evalRingHom z) (1+X) = 1+z := by simp
  have f : 1+z⁻¹ = z⁻¹*(1+z) := by field_simp; ring
  rw [co,f]
  simp only [F,pow_add,pow_one,map_mul]
  ring


inductive Trace (A : Fin n → Fin n → Prop) : Fin n → List S → Prop
  | base (v : Fin n) (r : ∀ y, A v y) : Trace A v []
  | next {p v : Fin n} {L : List S} (h : parent A p v) (t : Trace A p L) :
      Trace A v (bonsai_forest_family A (limb A p v)::L)

lemma listed (ha : is_bonsai_ancestor_order A) (v : Fin n) : ∃ L, Trace A v L := by
  suffices ∀ k, ∀ v : Fin n, (outside A v).card ≤ k → ∃ L, Trace A v L from this _ v le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hk
    rcases options ha v with h|⟨p,h⟩
    · exact ⟨[],.base _ h⟩
    have eq := (sizes ha h).1
    obtain ⟨L,t⟩ := ih (outside A p).card (by omega) p le_rfl
    exact ⟨_,.next h t⟩

lemma Trace.info (ha : is_bonsai_ancestor_order A) {L : List S} (t : Trace A v L) :
    reg L ∧ (side A v).card + L.length = (outside A v).card ∧
      reflects (G A v) (outside A v).card L := by
  induction t with
  | base v h =>
    obtain ⟨e,s,g⟩ := root ha h
    rw [e,s,g]
    refine ⟨by simp [reg],by simp,fun z _ => ?_⟩
    simp [shape]
  | @next p v L h t ih =>
    refine ⟨?_,?_,reflectStep ha h ih.2.1 ih.2.2⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl|l
      · exact ⟨_,_,bonsai_forest_family_signature ha _⟩
      exact ih.1 Q l
    obtain ⟨a,b⟩ := sizes ha h
    rw [a,b,List.length_cons]
    have := ih.2.1
    omega

def palette (D : ℕ) := {w : ℕ × P | ∃ m : ℕ, ∃ T : Fin m → Fin m → Prop,
    is_bonsai_ancestor_order T ∧ ∃ v : Fin m, (outside T v).card ≤ D ∧
      w = ((outside T v).card,G T v)}

lemma count_le (A : Fin n → Fin n → Prop) (v : Fin n) (s : Vt)
    (ha : is_bonsai_ancestor_order A) :
    count A v s ≤ (outside A v).card + 1 := by
  have sub : upper A v ⊆ insert v (outside A v) := by
    intro x hx
    by_cases e : x=v
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (out.mpr (fun b => e (ha.2.1 _ _ (up.mp hx) b))))
  exact (card_filter_le _ _).trans ((card_le_card sub).trans (card_insert_le _ _))

lemma palette_fin (D : ℕ) : (palette D).Finite := by
  let enc (k : ℕ) (f : Fin k → Fin (D+2) × Fin (D+1) × Fin (D+1)) : P :=
    ∑ i, C (C ((f i).1.val:ℚ)*X^(f i).2.1.val)*X^(f i).2.2.val
  have finite := (Set.finite_Iic D).prod
    ((Set.finite_Iic (2^D : ℕ)).biUnion (fun k _ => Set.finite_range (enc k)))
  apply finite.subset
  rintro _ ⟨m,T,h,v,u,rfl⟩
  refine ⟨u,?_⟩
  let W := outside T v
  let V := side T v
  let p := W.powerset
  let e := (Fintype.equivFin ↥p).symm
  have b : Fintype.card ↥p ≤ 2^D := by
    rw [Fintype.card_coe,show p = W.powerset from rfl,card_powerset]
    exact Nat.pow_le_pow_right (by decide) u
  have q : V.card ≤ D := (card_le_card (show V ⊆ W from sdiff_subset)).trans u
  have wt : W.card ≤ D := u
  let f : Fin (Fintype.card ↥p) → Fin (D+2) × Fin (D+1) × Fin (D+1) := fun i =>
    (⟨count T v (e i).val,by have := count_le T v (e i).val h; omega⟩,
     ⟨W.card-(e i).val.card,by omega⟩,
     ⟨V.card-(BonsaiBoundedRoot.hull T V (e i).val).card,by omega⟩)
  have eq : enc _ f = G T v := by
    change (∑ i, term T W V (count T v) (e i).val) = ∑ s ∈ p, term T W V (count T v) s
    rw [e.sum_comp (fun s => term T W V (count T v) s.val),univ_eq_attach,sum_attach p (term T W V (count T v))]
  exact Set.mem_iUnion₂.mpr ⟨_,b,f,eq⟩

end
end BonsaiCrown

theorem bonsai_finite_spine_weights (D : ℕ) :
    {w : ℕ × Polynomial (Polynomial ℚ) | ∃ m : ℕ, ∃ A : Fin m → Fin m → Prop,
      is_bonsai_ancestor_order A ∧ ∃ v : Fin m,
      let E : Finset (Fin m) := by classical exact (Finset.univ.filter (A v))ᶜ
      let C : Finset (Fin m) := by classical exact Finset.univ.filter fun x => A x v
      let V := E \ C
      let wt := fun s : Finset (Fin m) => (show ℕ from by classical exact (C.filter fun x => ∀ y ∈ s, A x y).card)
      E.card ≤ D ∧ w = (E.card, ∑ s ∈ E.powerset,
        Polynomial.C (Polynomial.C ((wt s):ℚ) *
          Polynomial.X^(E.card-s.card)) *
        Polynomial.X^(V.card-(BonsaiBoundedRoot.hull A V s).card))}.Finite := by
  exact BonsaiCrown.palette_fin D
