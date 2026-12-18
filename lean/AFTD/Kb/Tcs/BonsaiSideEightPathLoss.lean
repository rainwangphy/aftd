import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiTwoVertexSide
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.DeltaZero

/-!
# bonsai_side_eight_path_loss

Topic: combinatorics   Node: da12042da7e0

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Counterexample to extending the terminal four comparison using only a short moment prefix. Experiments 65999, 66024 and 66025. The forest recurrences and transfer to finite orders adapt bonsai_no_bounded_prefix_for_side_pair and bonsai_upper_hooks_lose_rows.

There are two rooted ancestor orders of size 84007, one with an edge and the other with two separate leaves beside the large branch. The raw hook rows agree for deficits zero through thirteen and differ at both fourteen and fifteen. The hook moments agree for every deficit from zero through fifteen. The first tree has exactly 198 more vertices with eight descendants including themselves and exactly one leaf among these descendants.
-/

namespace BonsaiEightPath
open Finset
open scoped Classical
noncomputable section

private structure Forest where
  V : Type
  ft : Fintype V
  A : V → V → Prop
  refl : ∀ x, A x x
  antis : ∀ x y, A x y → A y x → x=y
  tr : ∀ x y z, A x y → A y z → A x z
  chain : ∀ x y z, A x z → A y z → A x y ∨ A y x

attribute [local instance] Forest.ft

private abbrev sz (a : Forest) := Fintype.card a.V

private def addRel (a b : Forest) : a.V ⊕ b.V → a.V ⊕ b.V → Prop
  | .inl x, .inl y => a.A x y
  | .inr x, .inr y => b.A x y
  | _, _ => False

private abbrev plus (a b : Forest) : Forest where
  V := a.V ⊕ b.V
  ft := inferInstance
  A := addRel a b
  refl := by rintro (x|x); exact a.refl x; exact b.refl x
  antis := by
    rintro (x|x) (y|y) <;> simp only [addRel,Sum.inl.injEq,Sum.inr.injEq] <;>
      first | exact a.antis _ _ | exact b.antis _ _ | tauto
  tr := by
    rintro (x|x) (y|y) (z|z) <;> simp only [addRel] <;>
      first | exact a.tr _ _ _ | exact b.tr _ _ _ | tauto
  chain := by
    rintro (x|x) (y|y) (z|z) <;> simp only [addRel] <;>
      first | exact a.chain _ _ _ | exact b.chain _ _ _ | tauto

private def capRel (a : Forest) : Unit ⊕ a.V → Unit ⊕ a.V → Prop
  | .inl _, _ => True
  | .inr x, .inr y => a.A x y
  | .inr _, .inl _ => False

private abbrev cap (a : Forest) : Forest where
  V := Unit ⊕ a.V
  ft := inferInstance
  A := capRel a
  refl := by rintro (_|x); exact True.intro; exact a.refl x
  antis := by
    rintro (x|x) (y|y) <;> simp [capRel]
    exact a.antis _ _
  tr := by
    rintro (x|x) (y|y) (z|z) <;> simp [capRel]
    exact a.tr _ _ _
  chain := by
    rintro (x|x) (y|y) (z|z) <;> simp [capRel]
    exact a.chain _ _ _

private abbrev nilF : Forest where
  V := Empty
  ft := inferInstance
  A := fun _ _ => False
  refl := fun x => nomatch x
  antis := fun x => nomatch x
  tr := fun x => nomatch x
  chain := fun x => nomatch x

private theorem sz_nil : sz nilF = 0 := by change Fintype.card Empty = 0; simp

private theorem sz_plus (a b : Forest) : sz (plus a b) = sz a + sz b := Fintype.card_sum
private theorem sz_cap (a : Forest) : sz (cap a) = sz a + 1 := by
  change Fintype.card (Unit ⊕ a.V) = _
  rw [Fintype.card_sum,Fintype.card_unit,add_comm]

variable {V : Type} [Fintype V] {R : Type} [CommRing R]
private def hits (A : V → V → Prop) (s : Finset V) :=
  univ.filter fun x => ∀ y ∈ s, A x y
private def misses (A : V → V → Prop) (s : Finset V) :=
  hits (fun x y => ¬ A x y) s
private def missed (A : V → V → Prop) (s : Finset V) := (misses A s).card
private def common (A : V → V → Prop) (s : Finset V) := (hits A s).card
private def mass (A : V → V → Prop) (t z : R) (s : Finset V) :=
  t^(Fintype.card V - s.card) * z^(missed A s)
private def score (A : V → V → Prop) (t z : R) :=
  ∑ s : Finset V, mass A t z s * (common A s:R)
private def E (a : Forest) (t z : R) := ∑ s : Finset a.V, mass a.A t z s
private def W (a : Forest) (t z : R) := score a.A t z

private theorem sum_split {U : Type} [Fintype U] (f : Finset (V ⊕ U) → R) :
    ∑ s, f s = ∑ l : Finset V, ∑ r : Finset U, f (l.disjSum r) := by
  rw [← Fintype.sum_prod_type (fun p : Finset V × Finset U => f (p.1.disjSum p.2))]
  exact (Equiv.sum_comp (Finset.sumEquiv.symm.toEquiv) f).symm

private theorem mass_nil (A : V → V → Prop) (t z : R) :
    mass A t z ∅ = (t*z)^Fintype.card V := by simp [mass,missed,misses,hits,mul_pow]

private theorem E_nil (t z : R) : E nilF t z = 1 := by
  change (∑ s : Finset Empty, mass nilF.A t z s) = 1
  rw [Fintype.sum_unique]
  have h : (default : Finset Empty) = ∅ := Subsingleton.elim _ _
  simp [h,mass_nil]

private theorem mass_add (a b : Forest) (t z : R) (l : Finset a.V) (r : Finset b.V) :
    mass (addRel a b) t z (l.disjSum r) = mass a.A t z l * mass b.A t z r := by
  have he : misses (addRel a b) (l.disjSum r) =
      (misses a.A l).disjSum (misses b.A r) := by
    ext (x|x) <;> simp [misses,hits,Sum.forall,addRel]
  have hm : missed (addRel a b) (l.disjSum r) = missed a.A l + missed b.A r := by
    unfold missed; rw [he,card_disjSum]
  have h1 := card_le_univ l
  have h2 := card_le_univ r
  unfold mass
  rw [hm,Fintype.card_sum,card_disjSum,show Fintype.card a.V + Fintype.card b.V -
    (l.card+r.card) = Fintype.card a.V - l.card + (Fintype.card b.V - r.card) by omega,
    pow_add,pow_add]
  ring

private theorem common_add (a b : Forest) (l : Finset a.V) (r : Finset b.V) :
    common (addRel a b) (l.disjSum r) =
      (if r=∅ then common a.A l else 0) + if l=∅ then common b.A r else 0 := by
  have he : hits (addRel a b) (l.disjSum r) =
      (if r=∅ then hits a.A l else ∅).disjSum
      (if l=∅ then hits b.A r else ∅) := by
    ext (x|x) <;> by_cases hl : l=∅ <;> by_cases hr : r=∅ <;>
      simp [hits,Sum.forall,addRel,hl,hr] <;>
      first | exact (nonempty_iff_ne_empty.mpr hr)
            | exact (nonempty_iff_ne_empty.mpr hl)
            | intro h; exact (nonempty_iff_ne_empty.mpr hr)
            | intro h; obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hl; exact (h _ hz).elim
  unfold common
  rw [he,card_disjSum]
  split_ifs <;> simp

private theorem E_add (a b : Forest) (t z : R) : E (plus a b) t z = E a t z * E b t z := by
  change (∑ s, mass (addRel a b) t z s) = _
  rw [sum_split]
  simp only [mass_add,E,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]

private theorem W_add (a b : Forest) (t z : R) :
    W (plus a b) t z = (t*z)^sz b * W a t z + (t*z)^sz a * W b t z := by
  change (∑ s, mass (addRel a b) t z s * (common (addRel a b) s:R)) = _
  rw [sum_split]
  have he (l : Finset a.V) (r : Finset b.V) :
      mass (addRel a b) t z (l.disjSum r) * (common (addRel a b) (l.disjSum r):R) =
      (if r=∅ then (t*z)^sz b * (mass a.A t z l * (common a.A l:R)) else 0) +
      (if l=∅ then (t*z)^sz a * (mass b.A t z r * (common b.A r:R)) else 0) := by
    rw [mass_add,common_add]
    by_cases hr : r=∅ <;> by_cases hl : l=∅ <;> simp [hr,hl,mass_nil,sz] <;> ring
  simp_rw [he]
  simp_rw [sum_add_distrib]
  congr 1
  · simp [W,score,Finset.mul_sum]
  · rw [sum_comm]
    simp [W,score,Finset.mul_sum]

private theorem cap_parts (a : Forest) (s : Finset a.V) (t z : R) :
    mass (capRel a) t z (univ.disjSum s) = mass a.A t z s ∧
    common (capRel a) (univ.disjSum s) = 1 ∧
    mass (capRel a) t z ((∅:Finset Unit).disjSum s) =
      t * mass a.A t z s + (if s=∅ then t*(z-1)*(t*z)^sz a else 0) ∧
    common (capRel a) ((∅:Finset Unit).disjSum s) = 1 + common a.A s := by
  let miss := misses a.A s
  let cm := hits a.A s
  have h1 : misses (capRel a) (univ.disjSum s) =
      (∅ : Finset Unit).disjSum miss := by
    ext (x|x) <;> simp [capRel,miss,misses,hits,Sum.forall]
  have h2 : hits (capRel a) (univ.disjSum s) =
      (univ : Finset Unit).disjSum ∅ := by
    ext (x|x) <;> simp [capRel,hits,Sum.forall]
  have h3 : misses (capRel a) ((∅ : Finset Unit).disjSum s) =
      (if s=∅ then univ else ∅ : Finset Unit).disjSum miss := by
    ext (x|x) <;> by_cases h : s=∅ <;> simp [capRel,miss,misses,hits,Sum.forall,h]
    exact nonempty_iff_ne_empty.mpr h
  have h4 : hits (capRel a) ((∅ : Finset Unit).disjSum s) =
      (univ : Finset Unit).disjSum cm := by
    ext (x|x) <;> simp [capRel,cm,hits,Sum.forall]
  have hle := card_le_univ s
  refine ⟨?_,?_,?_,?_⟩
  · unfold mass missed
    rw [h1,Fintype.card_sum,card_disjSum,card_disjSum,card_univ,Fintype.card_unit,
      card_empty,zero_add,Nat.add_sub_add_left]
  · unfold common
    rw [h2,card_disjSum,card_univ,Fintype.card_unit,card_empty,add_zero]
  · by_cases e : s=∅
    · subst s
      rw [show ((∅:Finset Unit).disjSum (∅:Finset a.V)) = ∅ by simp,
        mass_nil,mass_nil,if_pos rfl,Fintype.card_sum,Fintype.card_unit,pow_add]
      unfold sz
      ring
    · rw [if_neg e,add_zero]
      unfold mass missed
      rw [h3,if_neg e,card_disjSum,card_disjSum,card_empty,zero_add,zero_add,
        Fintype.card_sum,Fintype.card_unit,
        show 1+Fintype.card a.V-s.card = 1+(Fintype.card a.V-s.card) by omega,pow_add,pow_one]
      exact mul_assoc _ _ _
  · unfold common
    rw [h4,card_disjSum,card_univ,Fintype.card_unit]

private theorem sum_cap (f : Finset (Unit ⊕ V) → R) :
    ∑ s, f s = (∑ s : Finset V, f (univ.disjSum s)) +
      ∑ s : Finset V, f ((∅:Finset Unit).disjSum s) := by
  have hu : (univ : Finset (Finset Unit)) = {univ,∅} := by
    ext s
    by_cases h : () ∈ s
    · have he : s=univ := by ext u; cases u; simp [h]
      simp [he]
    · have he : s=∅ := by ext u; cases u; simp [h]
      simp [he]
  rw [sum_split,hu,sum_insert (by simp),sum_singleton]

private theorem E_cap (a : Forest) (t z : R) :
    E (cap a) t z = (1+t)*E a t z + t*(z-1)*(t*z)^sz a := by
  change (∑ s, mass (capRel a) t z s) = _
  rw [sum_cap]
  simp_rw [fun s => (cap_parts a s t z).1,fun s => (cap_parts a s t z).2.2.1]
  simp only [E,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true]
  ring

private theorem W_cap (a : Forest) (t z : R) (ht : t^sz a=0) :
    W (cap a) t z = (1+t)*E a t z + t*W a t z := by
  change (∑ s, mass (capRel a) t z s * (common (capRel a) s:R)) = _
  rw [sum_cap]
  simp_rw [fun s => (cap_parts a s t z).1,fun s => (cap_parts a s t z).2.1,
    fun s => (cap_parts a s t z).2.2.1,fun s => (cap_parts a s t z).2.2.2]
  simp only [mul_pow,ht,zero_mul,mul_zero,ite_self,add_zero,Nat.cast_one,Nat.cast_add,
    mul_one,E,W,score,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

open Polynomial in
private def layer (A : V → V → Prop) (m : ℕ) : Polynomial ℤ :=
  ∑ s ∈ (univ : Finset V).powersetCard m, C (common A s : ℤ) * X^missed A s

open Polynomial in
private theorem read_layer {n : ℕ} (A : Fin n → Fin n → Prop) (m : ℕ) :
    (∑ j ∈ range (n+1), ((layer A m).coeff j:ℚ) / ((n-j:ℕ):ℚ)) = bonsai_hook_moment A m := by
  unfold layer bonsai_hook_moment
  simp_rw [finsetSum_coeff,Int.cast_sum,sum_div]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro s hs
  have cm : {u : Fin n | ∀ v ∈ s, A u v}.ncard = common A s := by
    rw [show {u : Fin n | ∀ v ∈ s, A u v} =
        ((hits A s) : Set (Fin n)) by ext; simp [hits],
      Set.ncard_coe_finset]; rfl
  have hu : {u : Fin n | ∃ v ∈ s, A u v}.ncard = n - missed A s := by
    let M := misses A s
    have e : {u : Fin n | ∃ v ∈ s, A u v} = ((Mᶜ : Finset (Fin n)) : Set (Fin n)) := by
      ext u
      simp [M,misses,hits]
    rw [e,Set.ncard_coe_finset,card_compl,Fintype.card_fin]
    rfl
  have hj : missed A s ≤ n := by
    unfold missed
    simpa using card_le_univ (misses A s)
  rw [cm,hu,sum_eq_single_of_mem (missed A s) (mem_range.mpr (by omega))]
  · simp [coeff_C_mul_X_pow]
  · intro j _ h
    simp [coeff_C_mul_X_pow,h]

private def liftA {n : ℕ} (a : Forest) (e : Fin n ≃ a.V) :=
  fun i j => a.A (e i) (e j)

private theorem lift_score {n : ℕ} (a : Forest) (e : Fin n ≃ a.V) (t z : R) :
    score (liftA a e) t z = W a t z := by
  let g := e.finsetCongr
  unfold W score
  refine Fintype.sum_equiv g _ _ ?_
  intro s
  have h (p : a.V → a.V → Prop) :
      (hits (fun x y => p (e x) (e y)) s).card = (hits p (g s)).card := by
    apply card_equiv e
    intro x
    simp [hits,g]
    constructor
    · intro q y hy
      simpa using q (e.symm y) hy
    · intro q y hy
      exact q (e y) (by simpa using hy)
  have h1 : missed (liftA a e) s = missed a.A (g s) := h (fun x y => ¬ a.A x y)
  have h2 : common (liftA a e) s = common a.A (g s) := h a.A
  have hs : (g s).card = s.card := card_map _
  unfold mass
  rw [h1,h2,hs,Fintype.card_congr e]

private theorem lift_order {n : ℕ} (a : Forest) (e : Fin n ≃ (cap a).V) :
    is_bonsai_ancestor_order (liftA (cap a) e) := by
  refine ⟨fun i => (cap a).refl _,fun i j h g => e.injective ((cap a).antis _ _ h g),
    fun i j k h g => (cap a).tr _ _ _ h g,?_,
    fun i j k h g => (cap a).chain _ _ _ h g⟩
  obtain ⟨r,hr⟩ := e.surjective (Sum.inl () : Unit ⊕ a.V)
  exact ⟨r,fun i => by unfold liftA; rw [hr]; exact True.intro⟩

private abbrev one := cap nilF
private def leaves : ℕ → Forest
  | 0 => nilF
  | k+1 => plus one (leaves k)

private theorem sz_leaves (n : ℕ) : sz (leaves n) = n := by
  induction n with
  | zero => exact sz_nil
  | succ n ih => rw [leaves,sz_plus,ih,one,sz_cap,sz_nil]; omega

private theorem E_one (t z : R) : E one t z = 1+t*z := by
  rw [one,E_cap,E_nil,sz_nil,pow_zero]
  ring

private theorem E_leaves (n : ℕ) (t z : R) : E (leaves n) t z = (1+t*z)^n := by
  induction n with
  | zero => rw [leaves,E_nil,pow_zero]
  | succ n ih => rw [leaves,E_add,E_one,ih,pow_succ']

private def pad (d : ℕ) (a : Forest) := plus (leaves d) (plus (leaves d) a)
private abbrev branch (b a : Forest) := plus b (cap a)
private abbrev make (b a : Forest) := cap (branch b a)
private abbrev edge := cap one
private abbrev pair := plus one one

private theorem sz_pad (d : ℕ) (a : Forest) : sz (pad d a) = d+d+sz a := by
  rw [pad,sz_plus,sz_plus,sz_leaves,add_assoc]

private theorem sz_make {b : Forest} (hb : sz b = 2) (a : Forest) :
    sz (make b a) = 4 + sz a := by
  rw [make,branch,sz_cap,sz_plus,hb,sz_cap]; omega
private theorem sz_edge : sz edge = 2 := by rw [edge,one,sz_cap,sz_cap,sz_nil]
private theorem sz_pair : sz pair = 2 := by rw [pair,one,sz_plus,sz_cap,sz_nil]

private theorem zero_of {t : R} {k m : ℕ} (ht : t^k = 0) (hle : k ≤ m) : t^m = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add,ht,zero_mul]

private theorem W_pad (a : Forest) {t z : R} {k d : ℕ} (ht : t^k = 0) (h : k ≤ d) :
    W (pad d a) t z = 0 := by
  have h0 : (t*z)^k = 0 := by rw [mul_pow,ht,zero_mul]
  rw [pad,W_add,sz_plus,sz_leaves,zero_of h0 (show k ≤ d + sz a by omega),
    zero_of h0 h,zero_mul,zero_mul,zero_add]

private theorem top (b a : Forest) {t z : R} {k : ℕ}
    (hb : sz b=2) (ht : t^k=0) (hn : k ≤ sz a) (hw : W a t z = 0) :
    W (make b a) t z = ((1+t)*E b t z + t^3*z^2)*((1+t)*E a t z) := by
  have ht1 := zero_of ht hn
  have ht2 : (t*z)^sz a = 0 := by rw [mul_pow,ht1,zero_mul]
  have big : (t*z)^sz (cap a) = 0 := by rw [sz_cap,pow_succ,ht2,zero_mul]
  have h : t^sz (branch b a) = 0 := by
    rw [branch,sz_plus,sz_cap]
    exact zero_of ht (by omega)
  rw [make,W_cap _ _ _ h,branch,E_add,W_add,W_cap _ _ _ ht1,E_cap,
    hw,big,hb,ht2]
  ring

private theorem two_side {b : Forest} (a : Forest) {linked : Prop} (p q : b.V)
    (hne : p ≠ q) (all : ∀ x, x=p ∨ x=q)
    (hp : ∀ x, b.A p x ↔ x=p ∨ (linked ∧ x=q)) (hq : ∀ x, b.A q x ↔ x=q)
    {n : ℕ} (e : Fin n ≃ (make b a).V) :
    bonsai_two_vertex_side (liftA (make b a) e) linked := by
  let r : (make b a).V := Sum.inl ()
  let v : (make b a).V := Sum.inr (Sum.inr (Sum.inl ()))
  let u : (make b a).V := Sum.inr (Sum.inl p)
  let w : (make b a).V := Sum.inr (Sum.inl q)
  refine ⟨e.symm r,e.symm v,e.symm u,e.symm w,?_,?_,?_,?_,?_,?_,?_⟩
  · exact e.symm.injective.ne (by simp [r,u])
  · exact e.symm.injective.ne (by simp [r,w])
  · exact e.symm.injective.ne (by simp [u,w,hne])
  · intro t; unfold liftA; rw [e.apply_symm_apply]; exact True.intro
  · intro t
    obtain ⟨x,rfl⟩ := e.symm.surjective t
    simp only [liftA,e.apply_symm_apply,ne_eq,e.symm.injective.eq_iff]
    change capRel (branch b a) v x ↔ _
    change Unit ⊕ (b.V ⊕ (cap a).V) at x
    rcases x with x|(x|x)
    · cases x; simp [capRel,r,u,w,v]
    · rcases all x with rfl|rfl <;> simp [v,r,u,w,capRel,branch,plus,addRel]
    · simp [v,r,u,w,capRel,branch,plus,addRel,cap]
  · intro t
    obtain ⟨x,rfl⟩ := e.symm.surjective t
    simp only [liftA,e.apply_symm_apply,e.symm.injective.eq_iff]
    change Unit ⊕ (b.V ⊕ (cap a).V) at x
    rcases x with x|(x|x) <;> simp [u,w,make,branch,cap,plus,capRel,addRel,hp]
  · intro t
    obtain ⟨x,rfl⟩ := e.symm.surjective t
    simp only [liftA,e.apply_symm_apply,e.symm.injective.eq_iff]
    change Unit ⊕ (b.V ⊕ (cap a).V) at x
    rcases x with x|(x|x) <;> simp [u,w,make,branch,cap,plus,capRel,addRel,hq]

private def only : one.V := Sum.inl ()
private theorem only_eq (x : one.V) : x = only := by
  change Unit ⊕ Empty at x
  rcases x with x|x
  · cases x; rfl
  · exact nomatch x

private theorem sideA {n : ℕ} (a : Forest) (e : Fin n ≃ (make edge a).V) :
    bonsai_two_vertex_side (liftA (make edge a) e) True := by
  let p : edge.V := Sum.inl ()
  let q : edge.V := Sum.inr only
  have he (x : edge.V) : x=p ∨ x=q := by
    change Unit ⊕ one.V at x
    rcases x with x|x
    · cases x; exact Or.inl rfl
    · rw [only_eq x]; exact Or.inr rfl
  refine two_side a p q (by simp [p,q]) he ?_ ?_ e
  · intro x; rcases he x with rfl|rfl <;> simp [edge,cap,p,q,capRel]
  · intro x; rcases he x with rfl|rfl
    · simp [edge,cap,p,q,capRel]
    · exact iff_of_true (edge.refl _) rfl

private theorem sideB {n : ℕ} (a : Forest) (e : Fin n ≃ (make pair a).V) :
    bonsai_two_vertex_side (liftA (make pair a) e) False := by
  let p : pair.V := Sum.inl only
  let q : pair.V := Sum.inr only
  have he (x : pair.V) : x=p ∨ x=q := by
    change one.V ⊕ one.V at x
    rcases x with x|x
    · rw [only_eq x]; exact Or.inl rfl
    · rw [only_eq x]; exact Or.inr rfl
  refine two_side a p q (by simp [p,q]) he ?_ ?_ e
  · intro x; rcases he x with rfl|rfl
    · exact iff_of_true (pair.refl _) (Or.inl rfl)
    · simp [p,q,pair,plus,addRel]
  · intro x; rcases he x with rfl|rfl
    · simp [p,q,pair,plus,addRel]
    · exact iff_of_true (pair.refl _) rfl
private theorem row_eq (A : V → V → Prop) (m : ℕ) :
    bonsai_hook_row A m = layer A m := by
  unfold bonsai_hook_row layer
  apply sum_congr rfl
  intro s _
  unfold missed misses hits common
  congr 1 <;> simp only [hits] <;> rfl

private def down (A : V → V → Prop) (x : V) := univ.filter (A x)
private def tips (A : V → V → Prop) (S : Finset V) :=
  S.filter fun y => (down A y).card = 1
private def countTips (F : Forest) := (tips F.A univ).card
private def pathAt (A : V → V → Prop) (x : V) :=
  (down A x).card = 8 ∧ (tips A (down A x)).card = 1
private def paths (A : V → V → Prop) := (univ.filter (pathAt A)).card

private theorem counts_plus (a b : Forest) :
    countTips (plus a b) = countTips a + countTips b ∧
    paths (plus a b).A = paths a.A + paths b.A := by
  have l (x : a.V) : down (addRel a b) (.inl x) =
      (down a.A x).disjSum (∅ : Finset b.V) := by
    ext (y|y) <;> simp [down,addRel]
  have r (x : b.V) : down (addRel a b) (.inr x) =
      (∅ : Finset a.V).disjSum (down b.A x) := by
    ext (y|y) <;> simp [down,addRel]
  have tips_add (S : Finset a.V) (T : Finset b.V) :
      tips (addRel a b) (S.disjSum T) = (tips a.A S).disjSum (tips b.A T) := by
    ext (y|y) <;> simp [tips,l,r]
  have tip_all : tips (addRel a b) univ = (tips a.A univ).disjSum (tips b.A univ) := by
    ext (y|y) <;> simp [tips,l,r]
  have path_all : univ.filter (pathAt (addRel a b)) =
      (univ.filter (pathAt a.A)).disjSum (univ.filter (pathAt b.A)) := by
    ext (y|y) <;> simp only [mem_filter,mem_univ,true_and,inl_mem_disjSum,inr_mem_disjSum,pathAt,l,r,tips_add,card_disjSum,card_empty,zero_add,add_zero,show tips a.A ∅ = ∅ by simp [tips],
      show tips b.A ∅ = ∅ by simp [tips]]
  change (tips (addRel a b) univ).card = _ ∧ (univ.filter (pathAt (addRel a b))).card = _
  rw [tip_all,path_all,card_disjSum,card_disjSum]
  exact ⟨rfl,rfl⟩

private theorem counts_cap (a : Forest) :
    countTips (cap a) = (if sz a = 0 then 1 else 0) + countTips a ∧
    paths (cap a).A = (if sz a = 7 ∧ countTips a = 1 then 1 else 0) + paths a.A := by
  have p (x : Unit) : down (capRel a) (.inl x) = univ := by
    ext (y|y) <;> simp [down,capRel]
  have r (x : a.V) : down (capRel a) (.inr x) =
      (∅ : Finset Unit).disjSum (down a.A x) := by
    ext (y|y) <;> simp [down,capRel]
  have t (S : Finset a.V) : tips (capRel a) ((∅ : Finset Unit).disjSum S) =
      (∅ : Finset Unit).disjSum (tips a.A S) := by
    ext (y|y) <;> simp [tips,r]
  have eq : tips (capRel a) univ =
      (if sz a = 0 then (univ : Finset Unit) else ∅).disjSum (tips a.A univ) := by
    ext (y|y) <;> split_ifs <;> simp [tips,r,p,Fintype.card_sum] <;> simp_all [sz]
  have c : countTips (cap a) = (if sz a = 0 then 1 else 0) + countTips a := by
    change (tips (capRel a) univ).card = _
    rw [eq,card_disjSum]
    split_ifs <;> simp [countTips]
  refine ⟨c,?_⟩
  have e : univ.filter (pathAt (capRel a)) =
      (if sz a = 7 ∧ countTips a = 1 then (univ : Finset Unit) else ∅).disjSum
        (univ.filter (pathAt a.A)) := by
    ext y
    rcases y with y|y
    · have g : (tips (capRel a) univ).card = (if sz a = 0 then 1 else 0) + countTips a := c
      have b : (univ : Finset (Unit ⊕ a.V)).card = sz a + 1 := by
        rw [card_univ,Fintype.card_sum,Fintype.card_unit,add_comm]
      simp only [mem_filter,mem_univ,true_and,pathAt,p,inl_mem_disjSum]
      rw [b,g]
      by_cases h : sz a = 7
      · cases y
        by_cases z : countTips a = 1 <;> simp [h,z]
      · have ne : sz a + 1 ≠ 8 := by omega
        simp [ne,h]
    · simp only [mem_filter,mem_univ,true_and,inr_mem_disjSum,pathAt,r,t,card_disjSum,card_empty,zero_add]
  change (univ.filter (pathAt (capRel a))).card = _
  rw [e,card_disjSum]
  split_ifs <;> simp [paths]

private theorem lift_paths {n : ℕ} (a : Forest) (e : Fin n ≃ a.V) :
    paths (liftA a e) = paths a.A := by
  have dc (x) : (down (liftA a e) x).card = (down a.A (e x)).card := by
    apply card_equiv e
    intro y
    simp [down,liftA]
  have tc (x) : (tips (liftA a e) (down (liftA a e) x)).card =
      (tips a.A (down a.A (e x))).card := by
    apply card_equiv e
    intro y
    simp only [tips,mem_filter,dc]
    simp [down,liftA]
  apply card_equiv e
  intro x
  simp only [mem_filter,mem_univ,true_and,pathAt,dc,tc]

private theorem paths_make {b : Forest} (hb : sz b = 2) (a : Forest) (ha : 8 ≤ sz a) :
    paths (make b (pad 16 a)).A = paths a.A := by
  have none (u : Forest) (hu : sz u < 8) : paths u.A = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x h
    have c := (mem_filter.mp h).2.1
    have g : (down u.A x).card ≤ sz u := card_le_univ _
    omega
  have ln (j) : paths (leaves j).A = 0 := by
    induction j with
    | zero => exact none _ (by rw [leaves,sz_nil]; decide)
    | succ j ih =>
      rw [leaves,(counts_plus _ _).2,ih,none one (by rw [one,sz_cap,sz_nil]; decide),zero_add]
  have h : sz (pad 16 a) ≠ 7 := by rw [sz_pad]; omega
  have g : sz (branch b (pad 16 a)) ≠ 7 := by rw [branch,sz_plus,hb,sz_cap,sz_pad]; omega
  calc
    _ = paths (branch b (pad 16 a)).A := by
      exact (counts_cap _).2.trans (by rw [if_neg (fun u => g u.1),zero_add])
    _ = paths (cap (pad 16 a)).A := by
      exact (counts_plus b _).2.trans (by rw [none b (by omega),zero_add])
    _ = paths (pad 16 a).A := by
      exact (counts_cap _).2.trans (by rw [if_neg (fun u => h u.1),zero_add])
    _ = paths a.A := by
      exact (counts_plus (leaves 16) (plus (leaves 16) a)).2.trans (by
        rw [(counts_plus (leaves 16) a).2,ln,zero_add,zero_add])

private def base : ℕ := 2^272
private def jump : ℕ := base^16
private def modulus : ℕ := jump^16
private abbrev Z := ZMod modulus
private abbrev τ : Z := (jump : Z)
private abbrev ζ : Z := (base : Z)

private structure Block where
  size : ℕ
  tip : ℕ
  path : ℕ
  val : ℕ
  sound : ∃ f : Forest, sz f = size ∧ countTips f = tip ∧ paths f.A = path ∧ E f τ ζ = (val:Z)

private def emptyB : Block := ⟨0,0,0,1,by
  refine ⟨nilF,sz_nil,?_,?_,?_⟩
  · change (tips nilF.A (univ : Finset Empty)).card = 0
    simp [tips]
  · change ((univ : Finset Empty).filter (pathAt nilF.A)).card = 0
    simp
  · rw [E_nil,Nat.cast_one]⟩

private def plusB (a b : Block) : Block :=
  ⟨a.size+b.size,a.tip+b.tip,a.path+b.path,(a.val*b.val)%modulus,by
    obtain ⟨u,hu,lu,pu,eu⟩ := a.sound
    obtain ⟨v,hv,lv,pv,ev⟩ := b.sound
    refine ⟨plus u v,?_,?_,?_,?_⟩
    · rw [sz_plus,hu,hv]
    · rw [(counts_plus _ _).1,lu,lv]
    · rw [(counts_plus _ _).2,pu,pv]
    · rw [E_add,eu,ev,ZMod.natCast_mod,Nat.cast_mul]⟩

private def capB (a : Block) : Block :=
  ⟨a.size+1,(if a.size=0 then 1 else 0)+a.tip,(if a.size=7 ∧ a.tip=1 then 1 else 0)+a.path,
    ((1+jump)*a.val+jump*(base-1)*(jump*base)^a.size)%modulus,by
    obtain ⟨u,hu,lu,pu,eu⟩ := a.sound
    refine ⟨cap u,?_,?_,?_,?_⟩
    · rw [sz_cap,hu]
    · rw [(counts_cap _).1,hu,lu]
    · rw [(counts_cap _).2,hu,lu,pu]
    · rw [E_cap,hu,eu,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show 1 ≤ base by decide),Nat.cast_one,
        Nat.cast_pow,Nat.cast_mul]⟩

private def twiceB (a : Block) := plusB a a

private def weight (b a : Block) : ℕ :=
  (((1+jump)*b.val+jump^3*base^2) * ((1+jump)*((1+jump*base)^16*((1+jump*base)^16*a.val)))) % modulus

private theorem weight_eq (b a : Block) (v u : Forest) (hb : sz v = 2)
    (eb : E v τ ζ = (b.val:Z)) (ea : E u τ ζ = (a.val:Z)) :
    W (make v (pad 16 u)) τ ζ = (weight b a:Z) := by
  have z : τ^16 = 0 := by
    rw [show τ = (jump:Z) by rfl,← Nat.cast_pow]
    exact ZMod.natCast_self modulus
  rw [top _ _ hb z (by rw [sz_pad]; omega) (W_pad _ z le_rfl),eb,pad,E_add,E_add,ea,E_leaves]
  unfold weight
  rw [ZMod.natCast_mod]
  push_cast
  rfl

private def node1 := capB emptyB
private def node2 := capB (plusB node1 node1)
private def node3 := capB (plusB (plusB node1 (plusB node1 node1)) (plusB (plusB node1 node1) (plusB node1 node1)))
private def node4 := capB (plusB node1 (plusB node1 node1))
private def node5 := capB (plusB node1 (plusB node1 node4))
private def node6 := capB (plusB node1 (plusB node1 node2))
private def node7 := capB (plusB node1 node6)
private def node8 := capB node1
private def node9 := capB node8
private def node10 := capB node9
private def node11 := capB (plusB node1 node10)
private def node12 := capB (plusB node1 node11)
private def node13 := capB (plusB node8 node3)
private def node14 := capB (plusB (plusB (plusB node1 node1) (plusB node1 node1)) (plusB (plusB node1 node1) (plusB node1 node1)))
private def node15 := capB (plusB node8 node14)
private def node16 := capB (plusB node8 node10)
private def node17 := capB node10
private def node18 := capB node17
private def node19 := capB node18
private def node20 := capB node19
private def node21 := capB (plusB node8 node20)
private def node22 := capB (plusB node2 node14)
private def node23 := capB node4
private def node24 := capB (plusB node4 node4)
private def node25 := capB (plusB (plusB node1 node1) (plusB node1 node1))
private def node26 := capB node25
private def node27 := capB (plusB (plusB node1 node1) (plusB node1 (plusB node1 node1)))
private def node28 := capB node27
private def node29 := capB (plusB (plusB node14 node1) (plusB node1 node1))
private def node30 := capB node5
private def node31 := capB (plusB node1 (plusB node1 node8))
private def node32 := capB (plusB node1 node31)
private def node33 := capB node32
private def node34 := capB node11
private def node35 := capB (plusB node8 node8)
private def node36 := capB node35
private def node37 := capB (plusB (plusB node23 node1) (plusB node1 node1))
private def node38 := capB node28
private def node39 := capB (plusB (plusB node1 (plusB node1 node1)) (plusB node1 (plusB node1 node1)))
private def node40 := capB node39
private def node41 := capB node40
private def node42 := capB node2
private def node43 := capB (plusB node1 node42)
private def node44 := capB node43
private def node45 := capB node44
private def node46 := capB (plusB (plusB node10 (plusB node1 node1)) (plusB (plusB node1 node1) (plusB node1 node1)))
private def node47 := capB (plusB node9 node9)
private def node48 := capB node47
private def node49 := capB node36
private def node50 := capB node42
private def node51 := capB node50
private def node52 := capB (plusB (plusB node50 (plusB node1 node1)) (plusB node1 (plusB node1 node1)))
private def node53 := capB node26
private def node54 := capB node53
private def node55 := capB (plusB (plusB node53 node1) (plusB node1 node1))
private def node56 := capB (plusB node1 node8)
private def node57 := capB node56
private def node58 := capB node57
private def node59 := capB node58
private def node60 := capB node54
private def node61 := capB node51
private def node62 := capB node61
private def node63 := capB node60
private def node64 := capB node38
private def node65 := capB node64
private def node66 := capB node65
private def node67 := capB node62
private def node68 := capB (plusB node20 node1)
private def node69 := capB node67
private def node70 := capB node69
private def node71 := capB (plusB node69 node1)
private def node72 := capB node23
private def node73 := capB node72
private def node74 := capB node73
private def node75 := capB node74
private def node76 := capB node75
private def node77 := capB node76
private def node78 := capB node77
private def node79 := capB node20
private def node80 := capB node79
private def node81 := capB node80
private def node82 := capB node81
private def node83 := capB (plusB node81 node1)
private def node84 := capB node82
private def node85 := capB node70
private def node86 := capB node85
private def node87 := capB node86
private def node88 := capB node87
private def node89 := capB node84
private def node90 := capB node89
private def node91 := capB node90
private def node92 := capB node91
private def lhsForest := (plusB (plusB (plusB (plusB (plusB (twiceB (twiceB (twiceB (twiceB (plusB node1 (twiceB (plusB node1 (twiceB (twiceB (plusB node1 (twiceB (twiceB (plusB node1 (twiceB (twiceB (plusB node1 (twiceB node1))))))))))))))))) (plusB (twiceB (twiceB (plusB node2 (twiceB (plusB node2 (twiceB (twiceB (plusB node2 (twiceB (twiceB (plusB node2 (twiceB (twiceB (twiceB node2)))))))))))))) (twiceB (twiceB (twiceB node3))))) (plusB (twiceB (plusB node5 (twiceB (plusB node5 (twiceB (plusB node5 (twiceB (plusB node5 (twiceB (plusB node5 (twiceB (plusB node5 (twiceB (twiceB node5)))))))))))))) (plusB (twiceB (plusB node7 (twiceB (plusB node7 (twiceB (twiceB (twiceB (plusB node7 (twiceB node7))))))))) (twiceB (plusB node12 (twiceB (twiceB (plusB node12 (twiceB (twiceB (twiceB node12))))))))))) (plusB (plusB (twiceB (twiceB (twiceB (plusB node13 (twiceB (twiceB (twiceB (plusB node13 (twiceB node13))))))))) (plusB (twiceB (twiceB (plusB node15 (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB node15))))))))) (plusB node16 (twiceB (twiceB (twiceB (twiceB (plusB node16 (twiceB (twiceB node16)))))))))) (plusB (plusB node21 (twiceB (plusB node21 (twiceB (plusB node21 (twiceB (twiceB (twiceB (plusB node21 (twiceB node21)))))))))) (plusB (plusB node22 (twiceB (twiceB (twiceB (twiceB (plusB node22 (twiceB node22))))))) (twiceB node23))))) (plusB (plusB (plusB (twiceB (twiceB (plusB node24 (twiceB node24)))) (plusB (plusB node26 (twiceB (twiceB node26))) (twiceB (twiceB (twiceB node28))))) (plusB (plusB node29 (twiceB (plusB node29 (twiceB (plusB node29 (twiceB (plusB node29 (twiceB (twiceB node29))))))))) (plusB (twiceB (plusB node30 (twiceB (plusB node30 (twiceB (twiceB (plusB node30 (twiceB (plusB node30 (twiceB (twiceB node30))))))))))) (twiceB (plusB node33 (twiceB (plusB node33 (twiceB (twiceB (plusB node33 (twiceB (plusB node33 (twiceB (twiceB node33)))))))))))))) (plusB (plusB (plusB node34 (twiceB (twiceB (twiceB (plusB node34 (twiceB (plusB node34 (twiceB (twiceB (twiceB (plusB node34 (twiceB node34)))))))))))) (plusB (plusB node36 (twiceB (twiceB (plusB node36 (twiceB (twiceB (plusB node36 (twiceB (twiceB (twiceB node36)))))))))) (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB node37))))))))))) (plusB (plusB (twiceB (twiceB (twiceB (twiceB node38)))) (plusB node41 (twiceB (twiceB (twiceB (plusB node41 (twiceB (plusB node41 (twiceB node41))))))))) (plusB (twiceB (twiceB (plusB node45 (twiceB (plusB node45 (twiceB (plusB node45 (twiceB (plusB node45 (twiceB (plusB node45 (twiceB node45)))))))))))) (twiceB node17)))))) (plusB (plusB (plusB (plusB (twiceB (plusB node46 (twiceB (twiceB (plusB node46 (twiceB (twiceB node46))))))) (plusB (plusB node48 (twiceB (twiceB (twiceB (plusB node48 (twiceB (twiceB (plusB node48 (twiceB (plusB node48 (twiceB node48))))))))))) (twiceB (twiceB (twiceB (twiceB (plusB node49 (twiceB (twiceB (plusB node49 (twiceB (twiceB (twiceB node49))))))))))))) (plusB (twiceB (twiceB node51)) (plusB (plusB node52 (twiceB (plusB node52 (twiceB (plusB node52 (twiceB (twiceB (plusB node52 (twiceB (plusB node52 (twiceB (twiceB node52)))))))))))) node54))) (plusB (plusB (twiceB (plusB node55 (twiceB (plusB node55 (twiceB (plusB node55 (twiceB (twiceB (twiceB (twiceB (plusB node55 (twiceB node55)))))))))))) (plusB (plusB node59 (twiceB (twiceB (plusB node59 (twiceB (plusB node59 (twiceB (plusB node59 (twiceB (plusB node59 (twiceB (plusB node59 (twiceB (plusB node59 (twiceB (twiceB node59)))))))))))))))) (plusB node60 (twiceB (twiceB (twiceB (plusB node60 (twiceB (plusB node60 (twiceB (plusB node60 (twiceB (twiceB node60))))))))))))) (plusB (plusB (twiceB (twiceB node19)) (twiceB (plusB node62 (twiceB (plusB node62 (twiceB node62)))))) (plusB (twiceB (plusB node63 (twiceB (twiceB (twiceB (twiceB (plusB node63 (twiceB (plusB node63 (twiceB node63)))))))))) (twiceB (plusB node66 (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB node66)))))))))))) (plusB (plusB (plusB (twiceB (plusB node67 (twiceB (twiceB (plusB node67 (twiceB (twiceB node67))))))) (plusB (twiceB (twiceB (twiceB (plusB node68 (twiceB (plusB node68 (twiceB (twiceB (plusB node68 (twiceB (twiceB node68))))))))))) (plusB node69 (twiceB (twiceB (plusB node69 (twiceB (twiceB (plusB node69 (twiceB (plusB node69 (twiceB (plusB node69 (twiceB node69)))))))))))))) (plusB (plusB node70 (twiceB (plusB node70 (twiceB (twiceB (twiceB (plusB node70 (twiceB (twiceB (twiceB node70)))))))))) (plusB (twiceB (plusB node71 (twiceB (twiceB (twiceB (twiceB (plusB node71 (twiceB (twiceB (twiceB node71)))))))))) (plusB node78 (twiceB (plusB node78 (twiceB (plusB node78 (twiceB (plusB node78 (twiceB (plusB node78 (twiceB (plusB node78 (twiceB (plusB node78 (twiceB (twiceB node78)))))))))))))))))) (plusB (plusB (plusB node82 (twiceB (plusB node82 (twiceB (plusB node82 (twiceB (twiceB (plusB node82 (twiceB (plusB node82 (twiceB node82))))))))))) (plusB (plusB node83 (twiceB (plusB node83 (twiceB (twiceB (plusB node83 (twiceB (plusB node83 (twiceB node83))))))))) (plusB node84 (twiceB (plusB node84 (twiceB (plusB node84 (twiceB (plusB node84 (twiceB (twiceB (twiceB node84)))))))))))) (plusB (plusB (twiceB (twiceB (twiceB (plusB node87 (twiceB node87))))) (plusB node88 (twiceB (plusB node88 (twiceB (plusB node88 (twiceB (plusB node88 (twiceB (twiceB (plusB node88 (twiceB (twiceB node88))))))))))))) (plusB (plusB node91 (twiceB node91)) (twiceB (plusB node92 (twiceB (plusB node92 (twiceB (plusB node92 (twiceB (plusB node92 (twiceB node92)))))))))))))))
private def node93 := capB (plusB (plusB node1 (plusB node1 node1)) (plusB node1 (plusB node1 node8)))
private def node94 := capB (plusB (plusB node1 node1) (plusB node1 node8))
private def node95 := capB (plusB (plusB node1 node1) (plusB node1 node2))
private def node96 := capB (plusB node1 node2)
private def node97 := capB node96
private def node98 := capB (plusB node1 node97)
private def node99 := capB (plusB node8 node9)
private def node100 := capB (plusB node8 node35)
private def node101 := capB node3
private def node102 := capB (plusB (plusB (plusB node1 node1) (plusB node1 (plusB node1 node1))) (plusB (plusB node1 node1) (plusB node1 (plusB node1 node1))))
private def node103 := capB node102
private def node104 := capB (plusB node9 node102)
private def node105 := capB (plusB node9 node80)
private def node106 := capB (plusB node8 (plusB node8 node8))
private def node107 := capB node106
private def node108 := capB node103
private def node109 := capB (plusB node10 node102)
private def node110 := capB (plusB node10 node19)
private def node111 := capB node41
private def node112 := capB (plusB node73 node1)
private def node113 := capB node108
private def node114 := capB node113
private def node115 := capB node63
private def node116 := capB node115
private def node117 := capB node116
private def node118 := capB node78
private def rhsForest := (plusB (plusB (plusB (plusB (plusB (twiceB (plusB node1 (twiceB (plusB node1 (twiceB (twiceB (plusB node1 (twiceB (plusB node1 (twiceB (twiceB (plusB node1 (twiceB (twiceB (plusB node1 (twiceB (twiceB (plusB node1 (twiceB node1))))))))))))))))))) (plusB (plusB node8 (twiceB node8)) (twiceB node25))) (plusB (twiceB node39) (plusB (plusB node93 (twiceB (twiceB (plusB node93 (twiceB (twiceB (twiceB (plusB node93 (twiceB (plusB node93 (twiceB (twiceB (twiceB node93))))))))))))) (plusB node94 (twiceB (twiceB (plusB node94 (twiceB (plusB node94 (twiceB (plusB node94 (twiceB (twiceB (twiceB (twiceB node94))))))))))))))) (plusB (plusB (twiceB (plusB node95 (twiceB (twiceB (twiceB (twiceB (plusB node95 (twiceB (plusB node95 (twiceB (twiceB (plusB node95 (twiceB node95))))))))))))) (plusB (twiceB (plusB node56 (twiceB (twiceB (twiceB (twiceB (twiceB (plusB node56 (twiceB (twiceB node56)))))))))) (twiceB (plusB node98 (twiceB (plusB node98 (twiceB (twiceB (twiceB node98))))))))) (plusB (twiceB (twiceB (twiceB (plusB node9 (twiceB (plusB node9 (twiceB (plusB node9 (twiceB node9))))))))) (plusB (plusB node99 (twiceB (plusB node99 (twiceB (twiceB (plusB node99 (twiceB (twiceB node99)))))))) (twiceB (twiceB (twiceB (twiceB (plusB node100 (twiceB (plusB node100 (twiceB (plusB node100 (twiceB (twiceB node100))))))))))))))) (plusB (plusB (plusB node42 (plusB (twiceB (plusB node40 (twiceB (twiceB (twiceB node40))))) (twiceB (twiceB (twiceB node101))))) (plusB (twiceB (plusB node103 (twiceB (twiceB (plusB node103 (twiceB (plusB node103 (twiceB (plusB node103 (twiceB (twiceB node103))))))))))) (plusB (twiceB (twiceB (plusB node10 (twiceB (plusB node10 (twiceB (twiceB (twiceB (twiceB (plusB node10 (twiceB node10))))))))))) (plusB node104 (twiceB (plusB node104 (twiceB (plusB node104 (twiceB (twiceB (plusB node104 (twiceB (twiceB (twiceB node104)))))))))))))) (plusB (plusB (plusB node105 (twiceB (plusB node105 (twiceB (plusB node105 (twiceB (twiceB (plusB node105 (twiceB (twiceB (twiceB node105))))))))))) (plusB (plusB node107 (twiceB (plusB node107 (twiceB (twiceB (plusB node107 (twiceB (twiceB (plusB node107 (twiceB (plusB node107 (twiceB node107)))))))))))) node50)) (plusB (plusB (plusB node72 (twiceB (plusB node72 (twiceB node72)))) (plusB node53 (twiceB (twiceB (plusB node53 (twiceB node53)))))) (plusB (plusB node108 (twiceB (plusB node108 (twiceB (plusB node108 (twiceB (plusB node108 (twiceB (twiceB (twiceB (twiceB node108))))))))))) (plusB node109 (twiceB (plusB node109 (twiceB (twiceB node109)))))))))) (plusB (plusB (plusB (plusB (twiceB (twiceB (twiceB (plusB node110 (twiceB (twiceB (twiceB (plusB node110 (twiceB node110))))))))) (plusB (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB (plusB node73 (twiceB node73))))))))) (twiceB (twiceB (twiceB (twiceB (plusB node64 (twiceB (twiceB (twiceB node64)))))))))) (plusB (plusB node111 (twiceB (twiceB (plusB node111 (twiceB (twiceB (twiceB node111))))))) (plusB (plusB node18 (twiceB node18)) (twiceB (plusB node61 (twiceB (twiceB (plusB node61 (twiceB (twiceB (twiceB (plusB node61 (twiceB (twiceB (plusB node61 (twiceB (twiceB node61))))))))))))))))) (plusB (plusB (plusB node74 (twiceB (twiceB (twiceB (twiceB node74))))) (plusB (plusB node112 (twiceB (twiceB (plusB node112 (twiceB (plusB node112 (twiceB (twiceB (twiceB (plusB node112 (twiceB (plusB node112 (twiceB node112))))))))))))) (twiceB (plusB node65 (twiceB (twiceB node65)))))) (plusB (plusB (twiceB (twiceB (twiceB (plusB node114 (twiceB node114))))) (plusB node75 (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB node75))))))))) (plusB (twiceB (twiceB node20)) (plusB node76 (twiceB (plusB node76 (twiceB (plusB node76 (twiceB (twiceB (twiceB (plusB node76 (twiceB (plusB node76 (twiceB (twiceB node76))))))))))))))))) (plusB (plusB (plusB (twiceB (plusB node115 (twiceB (plusB node115 (twiceB (plusB node115 (twiceB (twiceB (twiceB (twiceB (twiceB (twiceB node115)))))))))))) (plusB (plusB node79 (twiceB (twiceB (plusB node79 (twiceB (plusB node79 (twiceB (twiceB (twiceB node79))))))))) (plusB node77 (twiceB (twiceB (twiceB (twiceB (plusB node77 (twiceB (plusB node77 (twiceB node77))))))))))) (plusB (plusB node116 (twiceB (plusB node116 (twiceB (plusB node116 (twiceB (plusB node116 (twiceB (twiceB (plusB node116 (twiceB node116))))))))))) (plusB (plusB node80 (twiceB (plusB node80 (twiceB (twiceB (plusB node80 (twiceB (twiceB (twiceB (twiceB node80)))))))))) (twiceB (plusB node117 (twiceB (twiceB (twiceB (twiceB (plusB node117 (twiceB (twiceB node117)))))))))))) (plusB (plusB (twiceB (plusB node81 (twiceB (plusB node81 (twiceB (plusB node81 (twiceB (twiceB (plusB node81 (twiceB node81)))))))))) (plusB (plusB node85 (twiceB (twiceB (twiceB (twiceB (plusB node85 (twiceB (twiceB (twiceB (plusB node85 (twiceB node85))))))))))) (plusB node118 (twiceB (plusB node118 (twiceB (plusB node118 (twiceB node118)))))))) (plusB (plusB (plusB node86 (twiceB (plusB node86 (twiceB (plusB node86 (twiceB (plusB node86 (twiceB (plusB node86 (twiceB node86)))))))))) (plusB node89 (twiceB (twiceB (twiceB (plusB node89 (twiceB node89))))))) (plusB (twiceB (plusB node91 (twiceB (plusB node91 (twiceB node91))))) (plusB node92 (twiceB (plusB node92 (twiceB (twiceB (twiceB (plusB node92 (twiceB node92))))))))))))))

private def headA := capB (capB emptyB)
private def headB := plusB (capB emptyB) (capB emptyB)
private def posErr : ℕ := 27999*base^10 + 151191*base^12 + 23998*base^14
private def negErr : ℕ := 200*base^7 + 104995*base^11 + 97993*base^13
private def posNext : ℕ :=
  1269838647*base^10 + 2800006923*base^12 + 1397674159*base^13 + 927271680*base^15
private def negNext : ℕ :=
  9070600*base^7 + 7727908*base^8 + 3679969755*base^11 + 2698023146*base^14

private theorem size_data :
    lhsForest.size = 83971 ∧ rhsForest.size = 83971 ∧
    lhsForest.path = rhsForest.path + 198 := by decide +kernel

private theorem value_data :
    (weight headA lhsForest + jump^14 * negErr + jump^15 * negNext)%modulus =
    (weight headB rhsForest + jump^14 * posErr + jump^15 * posNext)%modulus := by decide +kernel


private def digits (x : ℤ) (d : ℕ → ℤ) (l : ℕ) :=
  ∑ i ∈ range l, x^i * d i

private theorem digits_step (x : ℤ) (d : ℕ → ℤ) (l : ℕ) :
    digits x d (l+1) = x * digits x (fun j => d (j+1)) l + d 0 := by
  unfold digits
  rw [sum_range_succ',mul_sum]
  simp only [pow_succ',mul_assoc,pow_zero,one_mul]

private theorem digits_lt {x : ℤ} (hx : 0 < x) {l : ℕ} {d : ℕ → ℤ}
    (h : ∀ i, i < l → |d i| < x) : |digits x d l| < x^l := by
  induction l generalizing d with
  | zero => simp [digits]
  | succ l ih =>
    rw [digits_step,pow_succ']
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_of_pos hx]
    have b := ih (d:=fun i => d (i+1)) (fun i hi => h _ (by omega))
    have a := h 0 (by omega)
    have g := mul_le_mul_of_nonneg_left (show |digits x (fun i => d (i+1)) l| ≤ x^l-1 by omega) hx.le
    linarith

private theorem digits_inj {x : ℤ} (hx : 0 < x) {l : ℕ} {d : ℕ → ℤ}
    (h : ∀ i, i < l → |d i| < x) (eq : x^l ∣ digits x d l) :
    ∀ i, i < l → d i = 0 := by
  induction l generalizing d with
  | zero => intro i hi; omega
  | succ l ih =>
    rw [digits_step,pow_succ'] at eq
    have b : x ∣ d 0 := (dvd_add_right (dvd_mul_right _ _)).mp ((dvd_mul_right _ _).trans eq)
    have a := abs_lt.mp (h 0 (by omega))
    have g : d 0 = 0 := by
      rcases lt_trichotomy (d 0) 0 with l|e|l
      · have := Int.le_of_dvd (by omega) (dvd_neg.mpr b)
        omega
      · exact e
      · have := Int.le_of_dvd l b
        omega
    rw [g,add_zero,mul_dvd_mul_iff_left hx.ne'] at eq
    rintro (_|i) hi
    · exact g
    · exact ih (d:=fun j => d (j+1)) (fun j hj => h _ (by omega)) eq i (by omega)

private def encoded (d : ℕ → ℕ → ℤ) : ℤ :=
  digits jump (fun k => digits base (d k) 16) 16

private theorem encoded_inj (d : ℕ → ℕ → ℤ)
    (h : ∀ k, k < 16 → ∀ j, j < 16 → |d k j| < (base:ℤ))
    (eq : (encoded d : Z) = 0) : ∀ k, k < 16 → ∀ j, j < 16 → d k j = 0 := by
  have b : (0:ℤ) < (base:ℤ) := by exact_mod_cast (show 0 < base by decide)
  have a : (0:ℤ) < (jump:ℤ) := by unfold jump; push_cast; positivity
  have sm : ∀ k, k < 16 → |digits base (d k) 16| < (jump:ℤ) := by
    intro k hk
    rw [jump,Nat.cast_pow]
    exact digits_lt b (h k hk)
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ modulus).mp eq
  rw [modulus,Nat.cast_pow] at dv
  intro k hk
  exact digits_inj b (h k hk) (by rw [digits_inj a sm dv k hk]; exact dvd_zero _)

private def raw {n : ℕ} (A : Fin n → Fin n → Prop) (k j : ℕ) : ℤ :=
  (layer A (n-k)).coeff j

private theorem missed_le {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (S : Finset (Fin n)) :
    missed A S ≤ n - S.card := by
  have sub : misses A S ⊆ Sᶜ :=
    by
      intro x h
      simp only [misses,hits,mem_filter] at h
      exact mem_compl.mpr (fun g => h.2 x g (hA.1 _))
  have z := card_le_card sub
  rw [card_compl,Fintype.card_fin] at z
  exact z

open Polynomial in
private theorem raw_bound {n : ℕ} (hn : n = 84007) (A : Fin n → Fin n → Prop)
    {k : ℕ} (hk : k < 16) (j : ℕ) :
    0 ≤ raw A k j ∧ raw A k j ≤ (84007:ℤ)^16 := by
  unfold raw layer
  rw [finsetSum_coeff]
  constructor
  · refine sum_nonneg ?_
    intro S _
    rw [coeff_C_mul_X_pow]
    split <;> positivity
  · have aux (S : Finset (Fin n)) :
        (C (common A S:ℤ)*X^missed A S).coeff j ≤ (n:ℤ) := by
      rw [coeff_C_mul_X_pow]
      have : common A S ≤ n := by simpa [common] using card_le_univ (hits A S)
      split <;> omega
    refine (sum_le_sum (fun S _ => aux S)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,
      Nat.choose_symm (show k ≤ n by omega)]
    have z := (Nat.choose_le_pow n k).trans
      (Nat.pow_le_pow_right (show 0 < n by omega) (show k ≤ 15 by omega))
    have u : n.choose k * n ≤ n^16 := by rw [show (16:ℕ) = 15+1 by rfl,pow_succ]; exact Nat.mul_le_mul_right _ z
    subst n
    exact_mod_cast u

open Polynomial in
private theorem raw_high {n : ℕ} (hn : n = 84007) {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) {k : ℕ} (hk : k < 16) {j : ℕ} (hj : 16 ≤ j) :
    raw A k j = 0 := by
  unfold raw layer
  rw [finsetSum_coeff]
  refine sum_eq_zero ?_
  intro S hs
  have c := (mem_powersetCard.mp hs).2
  have b := missed_le hA S
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

private theorem nilpotent : τ^16 = 0 := by
  rw [show τ = (jump:Z) by rfl,← Nat.cast_pow]
  exact ZMod.natCast_self modulus

open Polynomial in
private theorem raw_eval {n : ℕ} (hn : n = 84007) {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) :
    (encoded (raw A) : Z) = score A τ ζ := by
  have aux (k : ℕ) (hk : k ∈ range 16) :
      ∑ j ∈ range 16, ζ^j * ((raw A k j):Z) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard (n-k), ζ^missed A S * (common A S:Z) := by
    unfold raw layer
    simp_rw [finsetSum_coeff,Int.cast_sum,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro S hs
    have c := (mem_powersetCard.mp hs).2
    have b := missed_le hA S
    have v := mem_range.mp hk
    rw [sum_eq_single_of_mem (missed A S) (mem_range.mpr (by omega))]
    · simp [coeff_C_mul_X_pow]
    · intro j _ ne
      rw [coeff_C_mul_X_pow,if_neg ne,Int.cast_zero,mul_zero]
  have eq (k : ℕ) : (univ : Finset (Fin n)).powersetCard (n-k) =
      univ.filter (fun S : Finset (Fin n) => S.card = n-k) := by ext; simp
  unfold encoded digits
  push_cast
  change (∑ k ∈ range 16, τ^k * ∑ j ∈ range 16, ζ^j * ((raw A k j):Z)) = _
  rw [sum_congr rfl (fun k hk => congrArg (fun x => τ^k*x) (aux k hk))]
  simp_rw [eq,sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  unfold score
  refine sum_congr rfl ?_
  intro S _
  have c : S.card ≤ n := by simpa using card_le_univ S
  unfold mass
  rw [Fintype.card_fin]
  by_cases h : n-S.card < 16
  · rw [sum_eq_single_of_mem (n-S.card) (mem_range.mpr h),if_pos (by omega),mul_assoc]
    intro k hk ne
    have := mem_range.mp hk
    exact if_neg (by omega)
  · rw [zero_of nilpotent (show 16 ≤ n-S.card by omega),zero_mul,zero_mul]
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    exact if_neg (by omega)


private def err (j : ℕ) : ℤ :=
  if j = 7 then -200 else if j = 10 then 27999 else if j = 11 then -104995 else
  if j = 12 then 151191 else if j = 13 then -97993 else if j = 14 then 23998 else 0
private def later (j : ℕ) : ℤ :=
  if j = 7 then -9070600 else if j = 8 then -7727908 else if j = 10 then 1269838647 else
  if j = 11 then -3679969755 else if j = 12 then 2800006923 else if j = 13 then 1397674159 else
  if j = 14 then -2698023146 else if j = 15 then 927271680 else 0
private def delta (k j : ℕ) : ℤ := if k = 14 then err j else if k = 15 then later j else 0

private theorem errSmall (k j : ℕ) : |delta k j| ≤ 4000000000 := by
  unfold delta
  split
  · unfold err; split_ifs <;> decide
  · split
    · unfold later; split_ifs <;> decide
    · decide

private theorem delta_eq : encoded delta =
    (jump:ℤ)^14 * ((posErr:ℤ) - negErr) + (jump:ℤ)^15 * ((posNext:ℤ) - negNext) := by
  have er : digits base (delta 14) 16 = (posErr:ℤ) - negErr := by
    norm_num [digits,Finset.sum_range_succ,delta,err,posErr,negErr]
    <;> ring
  have le : digits base (delta 15) 16 = (posNext:ℤ) - negNext := by
    norm_num [digits,Finset.sum_range_succ,delta,later,posNext,negNext]
    <;> ring
  have other : digits jump (fun k => digits base (delta k) 16) 14 = 0 := by
    apply sum_eq_zero
    intro k hk
    have h := mem_range.mp hk
    simp [digits,delta,show k ≠ 14 by omega, show k ≠ 15 by omega]
  unfold encoded
  change (∑ k ∈ range (15+1), (jump:ℤ)^k * digits base (delta k) 16) = _
  rw [sum_range_succ,show 15 = (14:ℕ)+1 by rfl,sum_range_succ]
  change digits jump (fun k => digits base (delta k) 16) 14 +
    (jump:ℤ)^14 * digits base (delta 14) 16 + (jump:ℤ)^15 * digits base (delta 15) 16 = _
  rw [other,zero_add,er,le]

private theorem enc_sub (d e : ℕ → ℕ → ℤ) :
    encoded (fun k j => d k j - e k j) = encoded d - encoded e := by
  simp only [encoded,digits,mul_sub,sum_sub_distrib]

private theorem delta_zero (k : ℕ) :
    ∑ j ∈ range 16, (delta k j:ℚ) / ((84007-j:ℕ):ℚ) = 0 := by
  by_cases h : k = 14
  · norm_num [Finset.sum_range_succ,delta,h,err]
  by_cases g : k = 15
  · norm_num [Finset.sum_range_succ,delta,g,later]
  simp [delta,h,g]

private theorem decode {n : ℕ} (hn : n = 84007)
    {A B : Fin n → Fin n → Prop} (hA : is_bonsai_ancestor_order A)
    (hB : is_bonsai_ancestor_order B)
    (eq : score A τ ζ - score B τ ζ = (encoded delta:Z)) :
    ∀ k, k < 16 → ∀ j, raw A k j - raw B k j = delta k j := by
  let d := fun k j => raw A k j - raw B k j - delta k j
  have z : (encoded d:Z) = 0 := by
    unfold d
    rw [enc_sub (fun k j => raw A k j - raw B k j) delta,enc_sub,Int.cast_sub,Int.cast_sub,
      raw_eval hn hA,raw_eval hn hB,eq,sub_self]
  have small (k) (hk : k < 16) (j) (_ : j < 16) : |d k j| < (base:ℤ) := by
    have a := raw_bound hn A hk j
    have b := raw_bound hn B hk j
    have e := abs_le.mp (errSmall k j)
    have h : (84007:ℤ)^16 + 4000000000 < (base:ℤ) := by decide
    unfold d
    rw [abs_lt]
    omega
  intro k hk j
  by_cases hj : j < 16
  · exact sub_eq_zero.mp (encoded_inj d small z k hk j hj)
  · rw [raw_high hn hA hk (by omega : 16 ≤ j),raw_high hn hB hk (by omega : 16 ≤ j)]
    unfold delta
    split
    · unfold err; split_ifs <;> omega
    · split
      · unfold later; split_ifs <;> omega
      · rfl

private theorem recover {n : ℕ} (hn : n = 84007)
    {A B : Fin n → Fin n → Prop} (hA : is_bonsai_ancestor_order A)
    (hB : is_bonsai_ancestor_order B)
    (eq : score A τ ζ - score B τ ζ = (encoded delta:Z)) :
    (∀ m : ℕ, n-14 < m → m ≤ n → bonsai_hook_row A m = bonsai_hook_row B m) ∧
    bonsai_hook_row A (n-14) ≠ bonsai_hook_row B (n-14) ∧
      bonsai_hook_row A (n-15) ≠ bonsai_hook_row B (n-15) ∧
    (∀ m : ℕ, n-15 ≤ m → m ≤ n → bonsai_hook_moment A m = bonsai_hook_moment B m) := by
  have dz := decode hn hA hB eq
  refine ⟨?_,?_,?_,?_⟩
  · intro m h u
    rw [row_eq,row_eq]
    apply Polynomial.ext
    intro j
    have z := dz (n-m) (by omega) j
    rw [raw,raw,show n-(n-m) = m by omega,delta,if_neg (by omega),if_neg (by omega)] at z
    exact sub_eq_zero.mp z
  · rw [row_eq,row_eq]
    intro bad
    have e := dz 14 (by decide) 7
    rw [raw,raw,bad,sub_self,show delta 14 7 = -200 by decide] at e
    omega
  · rw [row_eq,row_eq]
    intro bad
    have e := dz 15 (by decide) 7
    rw [raw,raw,bad,sub_self,show delta 15 7 = -9070600 by decide] at e
    omega
  · intro m h u
    rw [← read_layer,← read_layer]
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    have dif (j : ℕ) :
        ((layer A m).coeff j:ℚ) / ((n-j:ℕ):ℚ) -
        ((layer B m).coeff j:ℚ) / ((n-j:ℕ):ℚ) =
        (delta (n-m) j:ℚ)/((84007-j:ℕ):ℚ) := by
      have d := dz (n-m) (by omega) j
      rw [raw,raw,show n-(n-m) = m by omega] at d
      rw [← sub_div,← Int.cast_sub,d,hn]
    rw [sum_congr rfl (fun j _ => dif j),← delta_zero (n-m)]
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro j _ h
    have v : 16 ≤ j := Nat.le_of_not_lt (fun l => h (mem_range.mpr l))
    have zz : delta (n-m) j = 0 := by
      unfold delta
      split
      · unfold err; split_ifs <;> omega
      · split
        · unfold later; split_ifs <;> omega
        · rfl
    simp [zz]

private theorem equality (a b : Forest) (ea : E a τ ζ = (lhsForest.val:Z))
    (eb : E b τ ζ = (rhsForest.val:Z)) :
    W (make edge (pad 16 a)) τ ζ - W (make pair (pad 16 b)) τ ζ = (encoded delta:Z) := by
  have leafE : E one τ ζ = ((capB emptyB).val:Z) := by
    rw [E_one]
    change _ = ((((1+jump)*1+jump*(base-1)*(jump*base)^0)%modulus:ℕ):Z)
    rw [ZMod.natCast_mod,mul_one,pow_zero,mul_one,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul,Nat.cast_sub (show 1 ≤ base by decide),Nat.cast_one]
    unfold τ ζ
    ring
  have x : E edge τ ζ = (headA.val:Z) := by
    rw [edge,E_cap,leafE,show sz one = 1 by rw [one,sz_cap,sz_nil]]
    change _ = ((((1+jump)*(capB emptyB).val+jump*(base-1)*(jump*base)^1)%modulus:ℕ):Z)
    rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub (show 1 ≤ base by decide),Nat.cast_one,Nat.cast_pow,Nat.cast_mul]
  have y : E pair τ ζ = (headB.val:Z) := by
    rw [pair,E_add,leafE]
    change _ = ((((capB emptyB).val*(capB emptyB).val)%modulus:ℕ):Z)
    rw [ZMod.natCast_mod,Nat.cast_mul]
  rw [weight_eq headA lhsForest edge a sz_edge x ea,
    weight_eq headB rhsForest pair b sz_pair y eb,delta_eq]
  have e := congrArg (fun u : ℕ => (u:Z)) value_data
  rw [ZMod.natCast_mod,ZMod.natCast_mod] at e
  push_cast at e ⊢
  linear_combination e

private theorem result :
    ∃ n : ℕ, n = 84007 ∧ ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      bonsai_two_vertex_side A True ∧ bonsai_two_vertex_side B False ∧
      (∀ m : ℕ, n-14 < m → m ≤ n → bonsai_hook_row A m = bonsai_hook_row B m) ∧
      bonsai_hook_row A (n-14) ≠ bonsai_hook_row B (n-14) ∧
      bonsai_hook_row A (n-15) ≠ bonsai_hook_row B (n-15) ∧
      (∀ m : ℕ, n-15 ≤ m → m ≤ n → bonsai_hook_moment A m = bonsai_hook_moment B m) ∧
      (let p := fun R : Fin n → Fin n → Prop =>
        (Finset.univ.filter (fun x => (bonsai_descendants R x).card = 8 ∧
          ((bonsai_descendants R x).filter (fun y => (bonsai_descendants R y).card = 1)).card = 1)).card
       p A = p B + 198) := by
  obtain ⟨a,sa,_,pa,ea⟩ := lhsForest.sound
  obtain ⟨b,sb,_,pb,eb⟩ := rhsForest.sound
  obtain ⟨s,t,d⟩ := size_data
  rw [s] at sa
  rw [t] at sb
  let T := make edge (pad 16 a)
  let U := make pair (pad 16 b)
  let n := sz T
  have hn : n = 84007 := by rw [show n = 4 + sz (pad 16 a) from sz_make sz_edge _,sz_pad,sa]
  have hu : sz U = n := by rw [show sz U = 4 + sz (pad 16 b) from sz_make sz_pair _,sz_pad,sb,hn]
  letI : Fintype T.V := T.ft
  letI : Fintype U.V := U.ft
  let e : Fin n ≃ T.V := (Fintype.equivFin T.V).symm
  let f : Fin n ≃ U.V := (Fintype.equivFinOfCardEq hu).symm
  let A := liftA T e
  let B := liftA U f
  have hA : is_bonsai_ancestor_order A := lift_order _ e
  have hB : is_bonsai_ancestor_order B := lift_order _ f
  have he : score A τ ζ - score B τ ζ = (encoded delta:Z) := by
    unfold A B
    rw [lift_score,lift_score]
    exact equality a b ea eb
  obtain ⟨hr,hd,hd2,hm⟩ := recover hn hA hB he
  refine ⟨n,hn,A,B,hA,hB,sideA _ e,sideB _ f,hr,hd,hd2,hm,?_⟩
  have pp : paths A = paths B + 198 := by
    unfold A B
    rw [lift_paths,lift_paths,show paths T.A = paths a.A from paths_make sz_edge a (by omega),
      show paths U.A = paths b.A from paths_make sz_pair b (by omega),pa,pb,d]
  intro p
  have aux (R : Fin n → Fin n → Prop) : p R = paths R := by
    dsimp only [p,paths,pathAt,tips,down,bonsai_descendants]
    congr 2
  rw [aux,aux,pp]

end
end BonsaiEightPath

theorem bonsai_side_eight_path_loss :
    ∃ n : ℕ, n = 84007 ∧ ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      bonsai_two_vertex_side A True ∧ bonsai_two_vertex_side B False ∧
      (∀ m : ℕ, n-14 < m → m ≤ n → bonsai_hook_row A m = bonsai_hook_row B m) ∧
      bonsai_hook_row A (n-14) ≠ bonsai_hook_row B (n-14) ∧
      bonsai_hook_row A (n-15) ≠ bonsai_hook_row B (n-15) ∧
      (∀ m : ℕ, n-15 ≤ m → m ≤ n → bonsai_hook_moment A m = bonsai_hook_moment B m) ∧
      (let p := fun R : Fin n → Fin n → Prop =>
        (Finset.univ.filter (fun x => (bonsai_descendants R x).card = 8 ∧
          ((bonsai_descendants R x).filter (fun y => (bonsai_descendants R y).card = 1)).card = 1)).card
       p A = p B + 198) := by
  exact BonsaiEightPath.result
