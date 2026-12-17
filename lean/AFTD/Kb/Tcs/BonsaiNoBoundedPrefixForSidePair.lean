import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTwoVertexSide
import AFTD.Kb.Tcs.BonsaiBroomPrefix
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiBroomFactor
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# bonsai_no_bounded_prefix_for_side_pair

Topic: combinatorics   Node: effd6ef1858d

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9, Corollary 7.7 and Remark 7.8. The paper considers all hooks. Experiments 65688, 65697, 65702 and 65742 tested ambiguity with specified side branches.

For every pair of natural numbers k and N there is a natural number n with N ≤ n and k + 6 ≤ n. There exist two relations A and B on Fin n satisfying all of the following requirements in order. A is an inclusive rooted ancestor order and B is an inclusive rooted ancestor order. A satisfies bonsai_two_vertex_side with linked true (a two-vertex path beside the branch of order n−3). B satisfies bonsai_two_vertex_side with linked false (two leaves beside that branch). For every natural m, if n−k ≤ m then if m ≤ n the two rational hook moments at m are equal. Finally, explicitly require that there is no permutation e of Fin n such that for all x and y, A x y holds if and only if B (e x) (e y) holds.
-/

namespace BonsaiOmit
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
private theorem extract (A : V → V → Prop) (m : ℕ) (hm : m ≤ Fintype.card V) :
    (score A (X:Polynomial (Polynomial ℤ)) (C X)).coeff (Fintype.card V - m) = layer A m := by
  have hs (s : Finset V) :
      mass A (X:Polynomial (Polynomial ℤ)) (C X) s * (common A s:Polynomial (Polynomial ℤ)) =
      C (C (common A s:ℤ) * X^missed A s) * X^(Fintype.card V-s.card) := by
    simp [mass,map_mul,map_pow]
    ring
  unfold score layer
  simp_rw [hs]
  rw [finsetSum_coeff]
  have he : (univ : Finset V).powersetCard m =
      univ.filter (fun s : Finset V => s.card=m) := by ext; simp
  rw [he,sum_filter]
  refine sum_congr rfl ?_
  intro s _
  have h := card_le_univ s
  rw [coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | omega

open Polynomial in
private theorem layers {k m : ℕ} (A B : V → V → Prop)
    (hm : m ≤ Fintype.card V) (hk : Fintype.card V - m < k)
    (h : ∀ (R : Type) [CommRing R] (t z : R), t^k=0 → score A t z = score B t z) :
    layer A m = layer B m := by
  let P := Polynomial (Polynomial ℤ)
  let I : Ideal P := Ideal.span {(X:P)^k}
  let f := Ideal.Quotient.mk I
  have hx : (f X)^k=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz : f (score A (X:Polynomial (Polynomial ℤ)) (C X) - score B (X:Polynomial (Polynomial ℤ)) (C X)) = 0 := by
    rw [map_sub,sub_eq_zero]
    have hc (a : ℕ) : f (a:Polynomial (Polynomial ℤ)) = (a:P ⧸ I) := map_natCast f a
    simpa only [score,mass,map_sum,map_mul,map_pow,hc] using h (P ⧸ I) (f X) (f (C X)) hx
  have hd : (X:P)^k ∣ score A (X:Polynomial (Polynomial ℤ)) (C X) - score B (X:Polynomial (Polynomial ℤ)) (C X) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hc := Polynomial.X_pow_dvd_iff.mp hd _ hk
  rw [coeff_sub,extract A _ hm,extract B _ hm,sub_eq_zero] at hc
  exact hc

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

private def broom : ℕ → ℕ → Forest
  | 0,j => leaves (j+1)
  | i+1,j => cap (broom i j)

private theorem sz_leaves (n : ℕ) : sz (leaves n) = n := by
  induction n with
  | zero => exact sz_nil
  | succ n ih => rw [leaves,sz_plus,ih,one,sz_cap,sz_nil]; omega

private theorem sz_broom (i j : ℕ) : sz (broom i j) = i + (j+1) := by
  induction i with
  | zero => rw [broom,sz_leaves,zero_add]
  | succ i ih => rw [broom,sz_cap,ih]; omega

private theorem E_one (t z : R) : E one t z = 1+t*z := by
  rw [one,E_cap,E_nil,sz_nil,pow_zero]
  ring

private theorem E_leaves (n : ℕ) (t z : R) : E (leaves n) t z = (1+t*z)^n := by
  induction n with
  | zero => rw [leaves,E_nil,pow_zero]
  | succ n ih => rw [leaves,E_add,E_one,ih,pow_succ']

private theorem gap {t z x y : R} (hx : (1+t)*x = t*z) (hy : (1+t*z)*y = t*z) :
    (1+t)*(1+t*z)*(x-y) = t*(z-1)*(t*z) := by
  linear_combination (1+t*z)*hx - (1+t)*hy

private theorem E_broom (i j : ℕ) {t z x y : R} (hx : (1+t)*x = t*z) (hy : (1+t*z)*y = t*z) :
    E (broom i j) t z = (1+t)^i*(1+t*z)^(j+1)*bonsai_broom_factor x y i j := by
  induction i with
  | zero => simp [broom,E_leaves,bonsai_broom_factor]
  | succ i ih =>
    rw [broom,E_cap,sz_broom,ih]
    have extra : (1+t)^(i+1)*(1+t*z)^(j+1)*((x-y)*y^j*x^i) =
        t*(z-1)*(t*z)^(i+(j+1)) := by
      calc
        _ = ((1+t)*(1+t*z)*(x-y))*((1+t)*x)^i*((1+t*z)*y)^j := by
          rw [mul_pow,mul_pow,pow_succ,pow_succ (1+t*z)]; ring
        _ = _ := by rw [gap hx hy,hx,hy,pow_add,pow_succ]; ring
    unfold bonsai_broom_factor
    rw [sum_range_succ]
    rw [← extra,pow_succ (1+t) i]
    ring

private abbrev Row := ℕ × ℕ × ℕ
private def stems (u : Row → ℕ) (ps : List Row) := (ps.map u).sum
private def tips (ps : List Row) := (ps.map (fun p => p.1+1)).sum
private def group (u : Row → ℕ) : List Row → Forest
  | [] => nilF
  | p::ps => plus (broom (u p) p.1) (group u ps)

private theorem sz_group (u : Row → ℕ) (ps : List Row) :
    sz (group u ps) = stems u ps + tips ps := by
  induction ps with
  | nil => simp [group,sz_nil,stems,tips]
  | cons p ps ih =>
    rw [group,sz_plus,sz_broom,ih]
    simp only [stems,tips,List.map_cons,List.sum_cons]
    omega

private def prodB (u : Row → ℕ) (ps : List Row) (x y : R) :=
  (ps.map (fun p => bonsai_broom_factor x y (u p) p.1)).prod

private theorem E_group (u : Row → ℕ) (ps : List Row) {t z x y : R}
    (hx : (1+t)*x = t*z) (hy : (1+t*z)*y = t*z) :
    E (group u ps) t z = (1+t)^stems u ps * (1+t*z)^tips ps * prodB u ps x y := by
  induction ps with
  | nil => simp [group,E_nil,stems,tips,prodB]
  | cons p ps ih =>
    rw [group,E_add,E_broom _ _ hx hy,ih]
    simp only [stems,tips,prodB,List.map_cons,List.sum_cons,List.prod_cons,pow_add]
    ring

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

private theorem edge_eq {t z x y : R} (hx : (1+t)*x=t*z) (hy : (1+t*z)*y=t*z) :
    (1+t)*E edge t z + t^3*z^2 =
      (1+t)^2 * (1+t*z) * (1+(x-y)+x^2*y-x*(x-y)) := by
  rw [edge,E_cap,E_one,one,sz_cap,sz_nil]
  have hc : (1+t)^2*(1+t*z)*(x^2*y-x*(x-y))=t^3*z^2 := by
    calc
      _ = ((1+t)*x)^2 * ((1+t*z)*y) - ((1+t)*x)*((1+t)*(1+t*z)*(x-y)) := by ring
      _ = _ := by rw [gap hx hy,hx,hy]; ring
  linear_combination -(1+t)*gap hx hy - hc

private theorem pair_eq {t z x y : R} (hx : (1+t)*x=t*z) (hy : (1+t*z)*y=t*z) :
    (1+t)*E pair t z + t^3*z^2 =
      (1+t) * (1+t*z)^2 * (1+x*y^2-y*(x-y)) := by
  rw [pair,E_add,E_one]
  have hc : (1+t)*(1+t*z)^2*(x*y^2-y*(x-y))=t^3*z^2 := by
    calc
      _ = ((1+t)*x) * ((1+t*z)*y)^2 - ((1+t*z)*y)*((1+t)*(1+t*z)*(x-y)) := by ring
      _ = _ := by rw [gap hx hy,hx,hy]; ring
  linear_combination -hc

private def left (p : Row) := p.2.1
private def right (p : Row) := p.2.2
private def largeA (d : ℕ) (ps : List Row) := pad d (plus one (group left ps))
private def largeB (d : ℕ) (ps : List Row) := pad d (group right ps)

private theorem sz_A (d : ℕ) (ps : List Row) :
    sz (largeA d ps) = d+d+(1+(stems left ps+tips ps)) := by
  rw [largeA,sz_pad,sz_plus,one,sz_cap,sz_nil,sz_group]
private theorem sz_B (d : ℕ) (ps : List Row) :
    sz (largeB d ps) = d+d+(stems right ps+tips ps) := by
  rw [largeB,sz_pad,sz_group]

private theorem fractions {t z : R} {k : ℕ} (ht : t^k = 0) :
    ∃ x y : R, (1+t)*x=t*z ∧ (1+t*z)*y=t*z ∧ x^k=0 ∧ y^k=0 := by
  have htz : (t*z)^k=0 := by rw [mul_pow,ht,zero_mul]
  obtain ⟨u,hu⟩ := IsNilpotent.isUnit_one_add (show IsNilpotent t from ⟨k,ht⟩)
  obtain ⟨v,hv⟩ := IsNilpotent.isUnit_one_add (show IsNilpotent (t*z) from ⟨k,htz⟩)
  refine ⟨↑u⁻¹*(t*z),↑v⁻¹*(t*z),?_,?_,?_,?_⟩
  · rw [← hu,← mul_assoc,Units.mul_inv,one_mul]
  · rw [← hv,← mul_assoc,Units.mul_inv,one_mul]
  · rw [mul_pow,htz,mul_zero]
  · rw [mul_pow,htz,mul_zero]

private theorem equal (d : ℕ) (ps : List Row) (hs : stems left ps + 1 = stems right ps)
    (hp : ∀ (R : Type) [CommRing R] (x y : R), x^d=0 → y^d=0 →
      (1+(x-y)+x^2*y-x*(x-y))*prodB left ps x y =
      (1+x*y^2-y*(x-y))*prodB right ps x y) (t z : R) (ht : t^d=0) :
    W (make edge (largeA d ps)) t z = W (make pair (largeB d ps)) t z := by
  have ha : d ≤ sz (largeA d ps) := by rw [sz_A]; omega
  have hb : d ≤ sz (largeB d ps) := by rw [sz_B]; omega
  rw [top _ _ sz_edge ht ha (W_pad _ ht le_rfl),top _ _ sz_pair ht hb (W_pad _ ht le_rfl)]
  obtain ⟨x,y,hx,hy,h1,h2⟩ := fractions (z:=z) ht
  have h := hp R x y h1 h2
  rw [edge_eq hx hy,pair_eq hx hy,largeA,largeB,pad,pad,E_add,E_add,E_add,E_add,E_add,
    E_one,E_group _ _ hx hy,E_group _ _ hx hy,← hs,pow_succ]
  linear_combination
    ((1+t)^3*(1+t*z)^2*(E (leaves d) t z)^2*(1+t)^(stems left ps)*(1+t*z)^(tips ps))*h

private def bare {α : Type} (A : α → α → Prop) :=
  ∃ u, ∀ v, v ≠ u → ¬ A u v ∧ (A v u → ∀ w, A v w)

private theorem bare_lift {n : ℕ} (a : Forest) (e : Fin n ≃ a.V) :
    bare (liftA a e) ↔ bare a.A := by
  unfold bare liftA
  constructor
  · rintro ⟨u,h⟩
    refine ⟨e u,?_⟩
    intro v
    obtain ⟨v,rfl⟩ := e.surjective v
    intro hv
    obtain ⟨f,g⟩ := h v (fun h => hv (congrArg e h))
    refine ⟨f,fun h w => ?_⟩
    obtain ⟨w,rfl⟩ := e.surjective w
    exact g h w
  · rintro ⟨u,h⟩
    obtain ⟨u,rfl⟩ := e.surjective u
    exact ⟨u,fun v hv => ⟨(h _ (e.injective.ne hv)).1,
      fun h' w => (h _ (e.injective.ne hv)).2 h' _⟩⟩

private theorem bare_iso {α : Type} {A B : α → α → Prop}
    (e : Equiv.Perm α) (h : ∀ x y, A x y ↔ B (e x) (e y)) : bare B → bare A := by
  rintro ⟨u,hu⟩
  obtain ⟨u,rfl⟩ := e.surjective u
  refine ⟨u,fun v hv => ?_⟩
  obtain ⟨f,g⟩ := hu _ (e.injective.ne hv)
  exact ⟨fun q => f ((h _ _).mp q),fun q w => (h _ _).mpr (g ((h _ _).mp q) _)⟩

private theorem bare_pair (a : Forest) : bare (make pair a).A := by
  let leaf : one.V := Sum.inl ()
  refine ⟨Sum.inr (Sum.inl (Sum.inl leaf)),?_⟩
  change ∀ v : Unit ⊕ ((one.V ⊕ one.V) ⊕ (cap a).V), _
  rintro (_|((x|y)|w)) hv
  · exact ⟨fun h => h,fun _ _ => True.intro⟩
  · have e : x = leaf := by
      change Unit ⊕ Empty at x
      rcases x with x|x
      · cases x; rfl
      · exact nomatch x
    exact (hv (by rw [e] <;> rfl)).elim
  · exact ⟨fun h => h,fun h => h.elim⟩
  · exact ⟨fun h => h,fun h => h.elim⟩

private theorem not_bare_edge (a : Forest) (ha : 0 < sz a) : ¬ bare (make edge a).A := by
  have hne : Nonempty a.V := Fintype.card_pos_iff.mp ha
  obtain ⟨z⟩ := hne
  let r : (make edge a).V := Sum.inl ()
  let p : (make edge a).V := Sum.inr (Sum.inl (Sum.inl ()))
  let q : (make edge a).V := Sum.inr (Sum.inr (Sum.inl ()))
  let l : (make edge a).V := Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))
  let w : (make edge a).V := Sum.inr (Sum.inr (Sum.inr z))
  rintro ⟨u,h⟩
  change Unit ⊕ ((Unit ⊕ one.V) ⊕ (Unit ⊕ a.V)) at u
  rcases u with i|((i|x)|(i|y))
  · exact (h p (by simp [p])).1 True.intro
  · exact (h l (by simp [l])).1 True.intro
  · exact (h p (by simp [p])).2 True.intro r
  · exact (h w (by simp [w])).1 True.intro
  · exact (h q (by simp [q])).2 True.intro r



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

end
end BonsaiOmit

theorem bonsai_no_bounded_prefix_for_side_pair (k N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ k+6 ≤ n ∧
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      bonsai_two_vertex_side A True ∧ bonsai_two_vertex_side B False ∧
      (∀ m : ℕ, n-k ≤ m → m ≤ n → bonsai_hook_moment A m = bonsai_hook_moment B m) ∧
      ¬ ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (e x) (e y) := by
  classical
  let d := k+N+1
  obtain ⟨ps,hs,h⟩ := bonsai_broom_prefix d
  let a := BonsaiOmit.largeA d ps
  let b := BonsaiOmit.largeB d ps
  let T := BonsaiOmit.make BonsaiOmit.edge a
  let U := BonsaiOmit.make BonsaiOmit.pair b
  let n := BonsaiOmit.sz T
  have hs' : BonsaiOmit.stems BonsaiOmit.left ps + 1 =
      BonsaiOmit.stems BonsaiOmit.right ps := hs
  have sa : BonsaiOmit.sz a = d+d+(1+(BonsaiOmit.stems BonsaiOmit.left ps + BonsaiOmit.tips ps)) :=
    BonsaiOmit.sz_A d ps
  have sb := BonsaiOmit.sz_B d ps
  have hn : n=4+BonsaiOmit.sz a := BonsaiOmit.sz_make BonsaiOmit.sz_edge _
  have hu : BonsaiOmit.sz U=n := by
    rw [show BonsaiOmit.sz U = 4+BonsaiOmit.sz b from BonsaiOmit.sz_make BonsaiOmit.sz_pair _,hn]
    unfold b
    omega
  letI : Fintype T.V := T.ft
  letI : Fintype U.V := U.ft
  let e : Fin n ≃ T.V := (Fintype.equivFin T.V).symm
  let f : Fin n ≃ U.V := (Fintype.equivFinOfCardEq hu).symm
  let A := BonsaiOmit.liftA T e
  let B := BonsaiOmit.liftA U f
  refine ⟨n,by omega,by omega,A,B,BonsaiOmit.lift_order _ e,BonsaiOmit.lift_order _ f,
    BonsaiOmit.sideA _ e,BonsaiOmit.sideB _ f,?_,?_⟩
  · intro m hm hmn
    have eq := BonsaiOmit.layers (k:=d) (m:=m) A B (by simpa using hmn)
      (by rw [Fintype.card_fin]; omega) (by
        intro R _ t z ht
        unfold A B
        rw [BonsaiOmit.lift_score,BonsaiOmit.lift_score]
        exact BonsaiOmit.equal d ps hs' h t z ht)
    rw [← BonsaiOmit.read_layer,← BonsaiOmit.read_layer B,eq]
  · rintro ⟨p,hp⟩
    have hb : BonsaiOmit.bare B :=
      (BonsaiOmit.bare_lift U f).mpr (BonsaiOmit.bare_pair b)
    have ht : BonsaiOmit.bare T.A :=
      (BonsaiOmit.bare_lift T e).mp (BonsaiOmit.bare_iso p hp hb)
    exact BonsaiOmit.not_bare_edge a (by omega) ht
