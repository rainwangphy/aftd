import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiGridDiagonalInjective
import AFTD.Kb.Tcs.BonsaiGridPoleRecovery
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.BonsaiForestTransformInjective
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibCryptoProtocolsSecretSharingShamirPolynomialReconstruct
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_stretch_series_read

Topic: combinatorics   Node: 41e12281e0b5

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Separation of rooted trees expanded by uniform paths. Experiment 66982.

For any relation on Fin n, take the sum over nonempty samples of (y−1) to sample size times x to ancestor union size weighted by the number of common ancestors. Reading at index i by dividing positive x coefficients by their degrees gives the y coefficient of index i of the sum of hook moments of order m times (y−1)^m, for zero through n.
-/

namespace BonsaiStretch
open Finset BonsaiBoundedRoot BonsaiCrown BonsaiSeries BonsaiBoxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
local notation "W" => PowerSeries (Polynomial ℝ)
local notation "R" => Polynomial ℝ
variable {n : ℕ} {A B : Fin n → Fin n → Prop}
local notation "F" => Finset (Fin n)
variable {U V : Finset (Fin n)}

def term (A : Fin n → Fin n → Prop) (U T : F) := (y-1)^T.card * x^(hull A U T).card
def common (A : Fin n → Fin n → Prop) (U T : F) := U.filter fun a => ∀ b ∈ T, A a b
def summand (A : Fin n → Fin n → Prop) (U T : F) : W :=
  if T = ∅ then 0 else ((common A U T).card:ℝ) • term A U T
def form (A : Fin n → Fin n → Prop) (U : F) : W := ∑ T ∈ U.powerset, term A U T
def hooks (A : Fin n → Fin n → Prop) (U : F) : W := ∑ T ∈ U.powerset, summand A U T

lemma evalForm (A : Fin n → Fin n → Prop) (U : F) :
    ∃ p : Polynomial R, (p : W) = form A U ∧
      ∀ z : ℝ, p.eval (1+Polynomial.C z) = bonsai_forest_transform A U z := by
  let p := ∑ T ∈ U.powerset, (Polynomial.X-1:Polynomial R)^T.card *
    Polynomial.C (Polynomial.X^(hull A U T).card)
  refine ⟨p,?_,?_⟩
  · change Polynomial.coeToPowerSeries.ringHom p = _
    unfold p form
    rw [map_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [map_mul,map_pow,map_sub,map_one,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,Polynomial.coe_X,map_pow]
    rfl
  intro z
  unfold p bonsai_forest_transform
  rw [Polynomial.eval_finsetSum]
  refine sum_congr rfl fun T _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_one,add_sub_cancel_left,Polynomial.eval_C,map_pow]
  rfl
lemma reconstruct (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (e : form A univ = form B univ) :
    ∃ f : Equiv.Perm (Fin n), ∀ u v, A u v ↔ B (f u) (f v) := by
  obtain ⟨p,hp,t⟩ := evalForm A univ
  obtain ⟨q,hq,u⟩ := evalForm B univ
  have r : p=q := Polynomial.coe_injective _ (hp.trans (e.trans hq.symm))
  obtain ⟨f,b,i⟩ := bonsai_forest_transform_injective ha hb
    (show (univ:F).card = (univ:F).card from rfl) (fun z _ => by rw [←t,←u,r])
  have inj : Function.Injective f := fun {x y} l => b.injOn (mem_univ _) (mem_univ _) l
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun x y =>
    i x (mem_univ _) y (mem_univ _)⟩

def changeAt (i k : ℕ) :=
  PowerSeries.coeff i ((PowerSeries.X-1:PowerSeries ℝ)^k)
lemma atTerm (A : Fin n → Fin n → Prop) (U T : F) (i : ℕ) :
    read i (term A U T) = changeAt i T.card * (1/((hull A U T).card:ℝ)) := by
  have e : PowerSeries.coeff i ((y-1)^T.card) = Polynomial.C (changeAt i T.card) := by
    rw [changeAt,←PowerSeries.coeff_map,map_pow (PowerSeries.map _),map_sub (PowerSeries.map _),PowerSeries.map_X,map_one]; rfl
  change integrate (PowerSeries.coeff i _) = _
  rw [term,x,←map_pow,PowerSeries.coeff_mul_C,e,onC,onPower]

lemma readHooks (A : Fin n → Fin n → Prop) (i : ℕ) :
    read i (hooks A univ) =
      ∑ m ∈ range (n+1), changeAt i m * (bonsai_hook_moment A m:ℝ) := by
  rw [hooks,map_sum]
  simp only [bonsai_hook_moment,powersetCard_eq_filter,sum_filter,Rat.cast_sum,mul_sum]
  rw [sum_comm (s:=range (n+1))]
  refine sum_congr rfl fun T ht => ?_
  have lt : T.card ≤ n := by simpa using T.card_le_univ
  rw [sum_eq_single_of_mem T.card (mem_range.mpr (show T.card<n+1 by omega)),if_pos rfl]
  · have ft : {a : Fin n | ∀ b ∈ T, A a b} = (↑(common A univ T) : Set (Fin n)) := by
      ext; simp [common]
    have gt : {a : Fin n | ∃ b ∈ T, A a b} = (↑(hull A univ T) : Set (Fin n)) := by
      ext; simp [hull]
    rw [ft,gt,Set.ncard_coe_finset,Set.ncard_coe_finset,summand]
    by_cases e : T=∅
    · simp [e,hull]
    rw [if_neg e,map_smul,smul_eq_mul,atTerm]
    push_cast
    ring
  intro m _ ne
  simp [Ne.symm ne]

lemma hookEq (h : ∀ m : ℕ, 0 < m → m ≤ n → bonsai_hook_moment A m=bonsai_hook_moment B m) :
    ∀ i, read i (hooks A univ) = read i (hooks B univ) := by
  intro i
  rw [readHooks,readHooks]
  refine sum_congr rfl fun m hm => ?_
  by_cases e : m=0
  · simp [e,bonsai_hook_moment]
  rw [h m (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hm))]

def apart (A : Fin n → Fin n → Prop) (U V : F) :=
  ∀ a ∈ U, ∀ b ∈ V, ¬ A a b ∧ ¬ A b a
lemma factor {S T : F} (a : apart A U V) (d : Disjoint U V) (s : S ⊆ U) (t : T ⊆ V) :
    term A (U ∪ V) (S ∪ T) = term A U S * term A V T := by
  have e : hull A (U ∪ V) (S ∪ T) = hull A U S ∪ hull A V T := by
    ext x
    simp only [hull,mem_filter,mem_union]
    constructor
    · rintro ⟨hx|hx,z,hz|hz,he⟩
      · exact .inl ⟨hx,z,hz,he⟩
      · exact ((a _ hx _ (t hz)).1 he).elim
      · exact ((a _ (s hz) _ hx).2 he).elim
      · exact .inr ⟨hx,z,hz,he⟩
    rintro (⟨hx,z,hz,he⟩|⟨hx,z,hz,he⟩)
    · exact ⟨hx |> Or.inl,z,.inl hz,he⟩
    exact ⟨.inr hx,z,.inr hz,he⟩
  have h : Disjoint (hull A U S) (hull A V T) :=
    d.mono (filter_subset _ _) (filter_subset _ _)
  rw [term,term,term,e,card_union_of_disjoint (d.mono s t),card_union_of_disjoint h,pow_add,pow_add]
  ring

lemma weightedFactor {S T : F} (a : apart A U V) (d : Disjoint U V) (s : S ⊆ U) (t : T ⊆ V) :
    summand A (U ∪ V) (S ∪ T) =
      (if T=∅ then summand A U S else 0) + (if S=∅ then summand A V T else 0) := by
  have oneSide {U V S : F} (a : apart A U V) (s : S ⊆ U) (b : S.Nonempty) :
      common A (U ∪ V) S = common A U S := by
    obtain ⟨r,hr⟩ := b
    ext u
    simp only [common,mem_filter,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_right (fun p => (a r (s hr) u p).2 (h.2 r hr)),h.2⟩,
      fun h => ⟨.inl h.1,h.2⟩⟩
  have f := factor a d s t
  rcases S.eq_empty_or_nonempty with rfl|u <;> rcases T.eq_empty_or_nonempty with rfl|v
  · simp [summand]
  · have r : apart A V U := fun _ h _ k => (a _ k _ h).symm
    have b := oneSide r t v
    rw [union_comm] at b
    simp only [empty_union] at f ⊢
    simp [summand,v.ne_empty,b,f,show term A U ∅ = 1 by simp [term,hull]]
  · simp only [union_empty] at f ⊢
    simp [summand,u.ne_empty,oneSide a s u,f,show term A V ∅ = 1 by simp [term,hull]]
  have z : common A (U ∪ V) (S ∪ T) = ∅ := by
    obtain ⟨r,hr⟩ := u
    obtain ⟨l,hl⟩ := v
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    obtain ⟨h,g⟩ := mem_filter.mp hx
    rcases mem_union.mp h with b|b
    · exact (a _ b _ (t hl)).1 (g l (mem_union_right _ hl))
    exact (a _ (s hr) _ b).2 (g r (mem_union_left _ hr))
  have ne : S ∪ T ≠ ∅ := (u.mono subset_union_left).ne_empty
  simp [summand,u.ne_empty,v.ne_empty,z,ne]


lemma doubleSum (d : Disjoint U V) (f : F → W) :
    (∑ T ∈ (U ∪ V).powerset, f T) =
    ∑ S ∈ U.powerset, ∑ T ∈ V.powerset, f (S ∪ T) := by
  have un {S T : Finset (Fin n)} (s : S ⊆ U) (t : T ⊆ V) :
      (S ∪ T) ∩ U = S ∧ (S ∪ T) ∩ V = T := by
    constructor
    · ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun h => h.1.resolve_right (fun p => disjoint_left.mp d h.2 (t p)),
        fun h => ⟨.inl h,s h⟩⟩
    · ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun h => h.1.resolve_left (fun p => disjoint_left.mp d (s p) h.2),
        fun h => ⟨.inr h,t h⟩⟩
  rw [←sum_product']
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
    refine ⟨(S ∩ U,S ∩ V),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr (mem_powerset.mp hs))
  · intro p hp; rfl

lemma splitForm (a : apart A U V) (d : Disjoint U V) :
    form A (U ∪ V) = form A U * form A V ∧ hooks A (U ∪ V) = hooks A U + hooks A V := by
  constructor
  · rw [form,form,form,doubleSum d,sum_mul_sum]
    exact sum_congr rfl fun S hs => sum_congr rfl fun T ht =>
      factor a d (mem_powerset.mp hs) (mem_powerset.mp ht)
  rw [hooks,hooks,hooks,doubleSum d]
  have t : ∀ S ∈ U.powerset,
      (∑ T ∈ V.powerset, summand A (U ∪ V) (S ∪ T)) =
       summand A U S + if S=∅ then hooks A V else 0 := by
    intro S hs
    rw [sum_congr rfl (fun T ht => weightedFactor a d (mem_powerset.mp hs) (mem_powerset.mp ht))]
    rw [sum_add_distrib]
    by_cases b : S=∅ <;> simp [b,hooks]
  rw [sum_congr rfl t,sum_add_distrib]
  simp [hooks]

lemma attach (ha : is_bonsai_ancestor_order A) (r : Fin n) (rn : r ∉ U)
    (hw : ∀ y ∈ U, A r y) :
    form A (insert r U) = 1-x+x*y*form A U ∧
    hooks A (insert r U) = (1-x+x*y*form A U)-1+x*hooks A U := by
  have sub (y : Fin n) (hy : y ∈ U) (b : A y r) : False :=
    rn ((ha.2.1 y r b (hw _ hy)) ▸ hy)
  have first (T : F) (ht : T ∈ U.powerset) :
      term A (insert r U) (insert r T) = x*(y-1)*term A U T ∧
      summand A (insert r U) (insert r T) = x*(y-1)*term A U T := by
    have u : common A (insert r U) (insert r T) = {r} := by
      ext z
      rw [common,mem_filter,mem_singleton]
      refine ⟨fun e => (mem_insert.mp e.1).resolve_right (fun b =>
        sub z b (e.2 _ (mem_insert_self _ _))),?_⟩
      rintro rfl
      exact ⟨mem_insert_self _ _,fun l hl => (mem_insert.mp hl).elim
        (fun e => e.symm ▸ ha.1 _) (fun t => hw _ (mem_powerset.mp ht t))⟩
    have h : hull A (insert r U) (insert r T) = insert r (hull A U T) := by
      ext z
      by_cases e : z=r
      · subst z
        exact iff_of_true (mem_filter.mpr ⟨mem_insert_self _ _,r,mem_insert_self _ _,ha.1 _⟩)
          (mem_insert_self _ _)
      simp only [hull,mem_filter,mem_insert,e,false_or]
      constructor
      · rintro ⟨b,l,c|c,g⟩
        · subst l; exact (sub _ b g).elim
        exact ⟨b,l,c,g⟩
      exact fun ⟨b,l,c,g⟩ => ⟨b,l,.inr c,g⟩
    have nt : r ∉ T := fun t => rn (mem_powerset.mp ht t)
    have no : r ∉ hull A U T := fun t => rn (mem_filter.mp t).1
    rw [summand,if_neg (insert_nonempty _ _).ne_empty,u,card_singleton,Nat.cast_one,one_smul]
    have l : term A (insert r U) (insert r T) = x*(y-1)*term A U T := by
      rw [term,term,h,card_insert_of_notMem no,card_insert_of_notMem nt,pow_succ,pow_succ]
      ring
    exact ⟨l,l⟩
  have second (T : F) (ht : T ∈ U.powerset) :
      term A (insert r U) T = x*term A U T + (if T=∅ then 1-x else 0) ∧
      summand A (insert r U) T =
        x*term A U T + x*summand A U T - (if T=∅ then x else 0) := by
    by_cases t : T=∅
    · simp [t,summand,term,hull]
    have l : ∀ a ∈ T, A r a := fun a b => hw _ (mem_powerset.mp ht b)
    have u : common A (insert r U) T = insert r (common A U T) := by
      rw [common,common,filter_insert,if_pos l]
    have h : hull A (insert r U) T = insert r (hull A U T) := by
      obtain ⟨a,b⟩ := nonempty_iff_ne_empty.mpr t
      rw [hull,hull,filter_insert,if_pos (show ∃ a ∈ T, A r a from ⟨a,b,l a b⟩)]
    have nt : r ∉ common A U T := fun g => rn (mem_filter.mp g).1
    have no : r ∉ hull A U T := fun g => rn (mem_filter.mp g).1
    have e : term A (insert r U) T = x*term A U T := by
      rw [term,term,h,card_insert_of_notMem no,pow_succ]; ring
    simp only [summand,t,if_false,e,u,card_insert_of_notMem nt,Nat.cast_add,
      Nat.cast_one,add_smul,one_smul,mul_smul_comm,sub_zero,add_zero]
    exact ⟨trivial,add_comm _ _⟩
  constructor
  · rw [form,sum_powerset_insert rn,sum_congr rfl (fun T h => (second T h).1),
      sum_congr rfl (fun T h => (first T h).1),sum_add_distrib,←mul_sum,←mul_sum]
    simp [form]; ring
  rw [hooks,sum_powerset_insert rn,sum_congr rfl (fun T h => (second T h).2),
    sum_congr rfl (fun T h => (first T h).2),sum_sub_distrib,sum_add_distrib,
    ←mul_sum,←mul_sum,←mul_sum]
  simp [form,hooks]; ring

end
end BonsaiStretch

theorem bonsai_stretch_series_read {n : ℕ} (A : Fin n → Fin n → Prop) (i : ℕ) :
    let U := (Finset.univ : Finset (Fin n))
    let num := fun T : Finset (Fin n) => {u | ∀ v ∈ T, A u v}.ncard
    let term := fun T : Finset (Fin n) =>
      ((num T):ℝ) • ((BonsaiSeries.y-1)^T.card * BonsaiSeries.x^(BonsaiBoundedRoot.hull A U T).card)
    BonsaiSeries.read i (∑ T ∈ U.powerset, if T=∅ then 0 else term T) =
      ∑ m ∈ Finset.range (n+1), PowerSeries.coeff i ((PowerSeries.X-1:PowerSeries ℝ)^m) *
        (bonsai_hook_moment A m:ℝ) := by
  intro U num term
  have e : (∑ T ∈ U.powerset, if T=∅ then 0 else term T) = BonsaiStretch.hooks A U := by
    refine Finset.sum_congr rfl fun T _ => ?_
    have c : num T = (BonsaiStretch.common A U T).card := by
      rw [←Set.ncard_coe_finset]
      unfold num
      congr 1; ext; simp [BonsaiStretch.common,U]
    unfold term
    rw [c]
    rfl
  rw [e]
  exact BonsaiStretch.readHooks A i
