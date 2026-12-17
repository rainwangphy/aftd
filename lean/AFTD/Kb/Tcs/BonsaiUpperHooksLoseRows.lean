import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_upper_hooks_lose_rows

Topic: combinatorics   Node: cf9ac424307b

Provenance: original. Related work: OP-3598, refutation of the proposed recovery of unintegrated rows from an equal upper hook prefix. Experiments 65763–65764.

For each natural d with d ≥ 5, let n = 3d² + 2d + 4 and let k = 2d + 7. There exist two binary relations A and B on Fin n with all the following properties in order. First A, then B, is an inclusive rooted ancestor order. For every natural m, if n−k < m then if m ≤ n the polynomials bonsai_hook_row A m and bonsai_hook_row B m are equal. The polynomials bonsai_hook_row A (n−k) and bonsai_hook_row B (n−k) are unequal. Finally, for every natural m, if n−k ≤ m then if m ≤ n the rational values bonsai_hook_moment A m and bonsai_hook_moment B m are equal.
-/

namespace BonsaiLoss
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



private theorem zero_of {t : R} {k m : ℕ} (ht : t^k = 0) (hle : k ≤ m) : t^m = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add,ht,zero_mul]


private def Lead (t : R) (k : ℕ) (P a : R) := ∃ s, P = t^k*(a+t*s)
private def Jet (t P a : R) := ∃ s, P = 1+t*(a+t*s)

private theorem lead_mul {t P Q a b : R} {k j : ℕ}
    (h : Lead t k P a) (g : Lead t j Q b) :
    Lead t (k+j) (P*Q) (a*b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  exact ⟨x*b+a*y+t*x*y,by rw [hx,hy,pow_add]; ring⟩

private theorem lead_fst {t P Q a b : R} {k : ℕ}
    (h : Lead t k P a) (g : Lead t 0 Q b) :
    Lead t k (P*Q) (a*b) := lead_mul h g

private theorem lead_eq {t P Q : R} {k : ℕ}
    (h : Lead t k P Q) (ht : t^(k+1) = 0) : P = t^k*Q := by
  obtain ⟨r,e⟩ := h
  rw [e,mul_add,← mul_assoc (t^k) t,← pow_succ,ht,zero_mul,add_zero]

private theorem jet_lead {t P b : R} (h : Jet t P b) : Lead t 0 P 1 := by
  obtain ⟨x,hx⟩ := h
  exact ⟨b+t*x,by rw [hx,pow_zero,one_mul]⟩

private theorem jet_mul {t P Q a b : R} (h : Jet t P a) (g : Jet t Q b) :
    Jet t (P*Q) (a+b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  exact ⟨x+y+(a+t*x)*(b+t*y),by rw [hx,hy]; ring⟩

private theorem jet_cap {v : Forest} {t z b : R} (hv : 0 < sz v)
    (h : Jet t (E v t z) b) : Jet t (E (cap v) t z) (1+b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hv
  refine ⟨x+b+t*x+(z-1)*z*(t*z)^d,?_⟩
  rw [E_cap,hx,hd,pow_add,pow_one]
  ring

private theorem jet_leaves (t z : R) (j : ℕ) :
    Jet t (E (leaves j) t z) (j*z) := by
  induction j with
  | zero => exact ⟨0,by simp [E_leaves]⟩
  | succ j ih =>
    have ho : Jet t (E one t z) z := ⟨0,by simp [E_one]⟩
    rw [leaves,E_add,show ((j+1:ℕ):R)*z = z+j*z by push_cast; ring]
    exact jet_mul ho ih

private theorem jet_chain (t z : R) (j : ℕ) :
    Jet t (E (broom j 0) t z) (j+z) := by
  induction j with
  | zero => simpa [broom] using jet_leaves t z 1
  | succ j ih =>
    rw [broom,show ((j+1:ℕ):R)+z = 1+(j+z) by push_cast; ring]
    exact jet_cap (by rw [sz_broom]; omega) ih

private abbrev star (d : ℕ) := cap (leaves (d+1))
private abbrev path (d : ℕ) := broom (d+1) 0

private theorem sizes (d : ℕ) : sz (star d) = d+2 ∧ sz (path d) = d+2 := by
  rw [star,sz_cap,sz_leaves,path,sz_broom]
  omega

private theorem apart (t z : R) (d : ℕ) :
    Lead t 1 (E (star d) t z - E (path d) t z) (d*(z-1)) := by
  obtain ⟨x,hx⟩ := jet_cap (by rw [sz_leaves]; omega : 0 < sz (leaves (d+1)))
    (jet_leaves t z (d+1))
  obtain ⟨y,hy⟩ := jet_chain t z (d+1)
  refine ⟨x-y,?_⟩
  rw [star,path,hx,hy]
  push_cast
  ring

private theorem ordinary (F : Forest) (t z : R) :
    Lead t 0 (E F t z) 1 := by
  have term (s : Finset F.V) (h : s ∈ (univ.erase univ : Finset (Finset F.V))) :
      ∃ b : R, mass F.A t z s = t*b := by
    have ne : s ≠ univ := (mem_erase.mp h).1
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,ne⟩)
    rw [card_univ] at lt
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Fintype.card F.V - s.card by omega)
    exact ⟨t^i * z^missed F.A s,by rw [mass,hi,pow_add,pow_one,mul_assoc]⟩
  choose! b hb using term
  have hu : mass F.A t z univ = 1 := by
    have eq : misses F.A univ = ∅ := by
      ext x
      simp only [misses,hits,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun h => h x trivial (F.refl x)
    simp [mass,missed,eq]
  refine ⟨∑ s ∈ (univ.erase univ : Finset (Finset F.V)), b s,?_⟩
  rw [pow_zero,one_mul,E,← add_sum_erase _ _ (mem_univ univ),hu,
    sum_congr rfl hb,← mul_sum]

private abbrev duos (a b : Forest) := cap (plus a b)
private abbrev same (d : ℕ) := plus (duos (star d) (star d)) (duos (path d) (path d))
private abbrev mix (d : ℕ) := plus (duos (star d) (path d)) (duos (star d) (path d))
private abbrev other (d : ℕ) (a b : Forest) :=
  plus (duos a (leaves (2*d+2))) (duos b (leaves (2*d+3)))
private abbrev wide (d : ℕ) := other d (star 1) (path 1)
private abbrev slim (d : ℕ) := other d (path 1) (star 1)

private theorem square (t z : R) (d : ℕ) :
    Lead t (2*d+7) (E (same d) t z - E (mix d) t z)
      (z^(2*d+4)*(z-1)^3*(d:R)^2) := by
  have e : E (same d) t z - E (mix d) t z =
      (t^(2*d+5)*(z^(2*d+4)*(z-1))) *
      ((E (star d) t z - E (path d) t z)*(E (star d) t z - E (path d) t z)) * (1+t) := by
    simp only [same,mix,duos,E_add,E_cap,sz_plus,(sizes d).1,(sizes d).2,mul_pow]
    ring
  have v : Lead t (2*d+5) (t^(2*d+5)*(z^(2*d+4)*(z-1))) (z^(2*d+4)*(z-1)) :=
    ⟨0,by ring⟩
  have u : Lead t 0 (1+t) 1 := ⟨1,by ring⟩
  have hc := lead_fst (lead_mul v (lead_mul (apart t z d) (apart t z d))) u
  rw [e,show z^(2*d+4)*(z-1)^3*(d:R)^2 =
    z^(2*d+4)*(z-1)*(d*(z-1)*(d*(z-1)))*1 by ring]
  exact hc

private theorem slide (t z : R) (d : ℕ) :
    Lead t (2*d+7) (E (wide d) t z - E (slim d) t z)
      (-(z^(2*d+5)*(z-1)^2)) := by
  have e : E (wide d) t z - E (slim d) t z =
      (t^(2*d+6)*(-(z^(2*d+5)*(z-1)))) *
      (E (star 1) t z - E (path 1) t z) * ((1+t)*E (leaves (2*d+2)) t z) := by
    simp only [wide,slim,other,duos,E_add,E_cap,sz_plus,sz_leaves,(sizes 1).1,(sizes 1).2,
      E_leaves,mul_pow]
    ring
  have v : Lead t (2*d+6) (t^(2*d+6)*(-(z^(2*d+5)*(z-1)))) (-(z^(2*d+5)*(z-1))) :=
    ⟨0,by ring⟩
  have u : Lead t 0 (1+t) 1 := ⟨1,by ring⟩
  have hc := lead_fst (lead_mul v (apart t z 1)) (lead_fst u (ordinary (leaves (2*d+2)) t z))
  rw [e,show -(z^(2*d+5)*(z-1)^2) =
    -(z^(2*d+5)*(z-1))*((1:ℕ)*(z-1))*(1*1) by norm_num; ring]
  exact hc

private abbrev leftF (d : ℕ) := plus (same d) (wide d)
private abbrev rightF (d : ℕ) := plus (mix d) (slim d)
private abbrev fill (p : ℕ) (a : Forest) := plus (leaves p) a

private theorem orders (d : ℕ) :
    sz (leftF d) = 8*d+23 ∧ sz (rightF d) = 8*d+23 := by
  simp only [leftF,rightF,same,mix,wide,slim,other,duos,sz_plus,sz_cap,sz_leaves,
    (sizes d).1,(sizes d).2,(sizes 1).1,(sizes 1).2]
  omega

private def err (d : ℕ) (z : R) := z^(2*d+4)*(z-1)^2*((d:R)^2*(z-1)-z)

private theorem core (d : ℕ) (t z : R) :
    Lead t (2*d+7) (E (leftF d) t z - E (rightF d) t z) (err d z) := by
  obtain ⟨x,hx⟩ := lead_fst (square t z d) (ordinary (wide d) t z)
  obtain ⟨y,hy⟩ := lead_fst (slide t z d) (ordinary (mix d) t z)
  refine ⟨x+y,?_⟩
  rw [leftF,rightF,E_add (same d) (wide d),E_add (mix d) (slim d),err]
  linear_combination hx + hy

private theorem collapse (p : ℕ) (a : Forest) (t z : R) {k : ℕ}
    (ht : t^k = 0) (hp : k ≤ p) (ha : k ≤ sz a) :
    W (cap (fill p a)) t z = (1+t)*E (leaves p) t z*E a t z := by
  have hc : k ≤ sz (fill p a) := by rw [fill,sz_plus,sz_leaves]; omega
  rw [W_cap _ _ _ (zero_of ht hc),fill,W_add,E_add,sz_leaves,mul_pow,mul_pow,
    zero_of ht hp,zero_of ht ha]
  ring

private theorem compare (d p : ℕ) (hp : 2*d+8 ≤ p)
    (t z : R) (ht : t^(2*d+8) = 0) :
    W (cap (fill p (leftF d))) t z - W (cap (fill p (rightF d))) t z =
      t^(2*d+7)*err d z := by
  have u : Lead t 0 (1+t) 1 := ⟨1,by ring⟩
  have h := lead_eq (lead_fst (core d t z) (lead_fst u (ordinary (leaves p) t z))) ht
  rw [mul_one,mul_one] at h
  rw [collapse p _ t z ht hp (by rw [(orders d).1]; omega),
    collapse p _ t z ht hp (by rw [(orders d).2]; omega),← h]
  ring

open Polynomial in
private theorem layer_diff {n m : ℕ} (d : ℕ) (A B : Fin n → Fin n → Prop)
    (hm : m ≤ n) (hk : n-m ≤ 2*d+7)
    (h : ∀ (R : Type) [CommRing R] (t z : R), t^(2*d+8)=0 →
      score A t z - score B t z = t^(2*d+7)*err d z) :
    layer A m - layer B m = if 2*d+7 = n-m then err d X else 0 := by
  let P := Polynomial (Polynomial ℤ)
  let I : Ideal P := Ideal.span {(X:P)^(2*d+8)}
  let f := Ideal.Quotient.mk I
  have hx : (f X)^(2*d+8)=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz : f (score A (X:P) (C X) - score B (X:P) (C X) - C (err d X)*X^(2*d+7)) = 0 := by
    have hc (a : ℕ) : f (a:Polynomial (Polynomial ℤ)) = (a:P ⧸ I) := map_natCast f a
    rw [map_sub,sub_eq_zero,map_sub,map_mul,mul_comm]
    have g : C (err d (X:Polynomial ℤ)) = err d (C X : P) := by
      simp [err]
    rw [g]
    simpa only [score,mass,err,map_sub,map_one,map_sum,map_mul,map_pow,hc]
      using h (P ⧸ I) (f X) (f (C X)) hx
  have hd : (X:P)^(2*d+8) ∣
      score A (X:P) (C X) - score B (X:P) (C X) - C (err d X)*X^(2*d+7) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hc := Polynomial.X_pow_dvd_iff.mp hd (Fintype.card (Fin n) - m) (by rw [Fintype.card_fin]; omega)
  have hmn : m ≤ Fintype.card (Fin n) := by simpa using hm
  rw [coeff_sub,coeff_sub,extract A _ hmn,extract B _ hmn,coeff_C_mul_X_pow,
    Fintype.card_fin,sub_eq_zero] at hc
  simpa [eq_comm] using hc

open Polynomial in
private theorem err_ne (d : ℕ) (hd : 5 ≤ d) : err d (X:Polynomial ℤ) ≠ 0 := by
  have h : (d:Polynomial ℤ)^2*(X-1)-X ≠ 0 := by
    intro e
    have g := congrArg (eval (0:ℤ)) e
    simp at g
    omega
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (sub_ne_zero.mpr (by
      intro e
      have := congrArg (eval (0:ℤ)) e
      simp at this)))) h

private def integrate (n : ℕ) (q : Polynomial ℤ) :=
  ∑ j ∈ range (n+1), (q.coeff j:ℚ) / ((n-j:ℕ):ℚ)

private theorem add_int (n : ℕ) (p q : Polynomial ℤ) :
    integrate n (p+q) = integrate n p + integrate n q := by
  simp [integrate,Polynomial.coeff_add,add_div,Finset.sum_add_distrib]

private theorem sub_int (n : ℕ) (p q : Polynomial ℤ) :
    integrate n (p-q) = integrate n p - integrate n q := by
  simp [integrate,Polynomial.coeff_sub,sub_div,Finset.sum_sub_distrib]

open Polynomial in
private theorem mon_int {k n : ℕ} (h : k ≤ n) (a : ℤ) :
    integrate n (C a*X^k) = (a:ℚ)/((n-k:ℕ):ℚ) := by
  unfold integrate
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · simp
  · intro j _ hj
    simp [coeff_C_mul_X_pow,hj,Ne.symm hj]

open Polynomial in
private theorem cancel {n d : ℕ} (hd : 5 ≤ d) (hn : n = 3*d^2+2*d+4) :
    integrate n (err d X) = 0 := by
  have size : 2*d+7 < n := by nlinarith
  have e : err d (X:Polynomial ℤ) =
      C (-(d:ℤ)^2)*X^(2*d+4) +
      C (3*(d:ℤ)^2-1)*X^(2*d+5) +
      C (2-3*(d:ℤ)^2)*X^(2*d+6) +
      C ((d:ℤ)^2-1)*X^(2*d+7) := by
    simp only [err,map_pow,map_neg,map_ofNat,map_natCast,map_mul,map_sub,map_one]
    ring
  rw [e,add_int,add_int,add_int,mon_int (by omega),mon_int (by omega),mon_int (by omega),
    mon_int (by omega)]
  have hn' : (n:ℚ) = 3*(d:ℚ)^2+2*d+4 := by exact_mod_cast hn
  have h1 : (0:ℚ) < n-(2*(d:ℚ)+4) := by exact sub_pos.mpr (by exact_mod_cast (show 2*d+4<n by omega))
  have h2 : (0:ℚ) < n-(2*(d:ℚ)+5) := by linarith [sub_pos.mpr (by exact_mod_cast size : (2:ℚ)*d+7 < n)]
  have h3 : (0:ℚ) < n-(2*(d:ℚ)+6) := by linarith [sub_pos.mpr (by exact_mod_cast size : (2:ℚ)*d+7 < n)]
  have h4 : (0:ℚ) < n-(2*(d:ℚ)+7) := by exact sub_pos.mpr (by exact_mod_cast size)
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  have a : (-(d:ℚ)^2)/(n-(2*(d:ℚ)+4)) = -1/3 := by
    rw [div_eq_iff h1.ne',hn']; ring
  have b : (3*(d:ℚ)^2-1)/(n-(2*(d:ℚ)+5)) = 1 := by
    rw [div_eq_iff h2.ne',hn']; ring
  have c : (2-3*(d:ℚ)^2)/(n-(2*(d:ℚ)+6)) = -1 := by
    rw [div_eq_iff h3.ne',hn']; ring
  have g : ((d:ℚ)^2-1)/(n-(2*(d:ℚ)+7)) = 1/3 := by
    rw [div_eq_iff h4.ne',hn']; ring
  rw [a,b,c,g]
  norm_num

private theorem row_eq (A : V → V → Prop) (m : ℕ) :
    bonsai_hook_row A m = layer A m := by
  unfold bonsai_hook_row layer
  apply sum_congr rfl
  intro s _
  unfold missed misses hits common
  congr 1 <;> simp only [hits] <;> rfl

private theorem recover {n d : ℕ} (hd : 5 ≤ d) (hn : n = 3*d^2+2*d+4)
    (A B : Fin n → Fin n → Prop)
    (h : ∀ (R : Type) [CommRing R] (t z : R), t^(2*d+8)=0 →
      score A t z - score B t z = t^(2*d+7)*err d z) :
    (∀ m : ℕ, n-(2*d+7) < m → m ≤ n → bonsai_hook_row A m = bonsai_hook_row B m) ∧
    bonsai_hook_row A (n-(2*d+7)) ≠ bonsai_hook_row B (n-(2*d+7)) ∧
    (∀ m : ℕ, n-(2*d+7) ≤ m → m ≤ n → bonsai_hook_moment A m = bonsai_hook_moment B m) := by
  have size : 2*d+7 < n := by nlinarith
  refine ⟨?_,?_,?_⟩
  · intro m hm hu
    have e := layer_diff d A B hu (by omega) h
    rw [if_neg (by omega),sub_eq_zero] at e
    rw [row_eq,row_eq B,e]
  · intro he
    have e := layer_diff d (m:=n-(2*d+7)) A B (by omega) (by omega) h
    rw [row_eq,row_eq B] at he
    rw [if_pos (by omega),he,sub_self] at e
    exact err_ne d hd e.symm
  · intro m hm hu
    have e := layer_diff d A B hu (by omega) h
    apply sub_eq_zero.mp
    rw [← read_layer,← read_layer B]
    change integrate n (layer A m) - integrate n (layer B m) = 0
    rw [← sub_int,e]
    split_ifs
    · exact cancel hd hn
    · simp [integrate]

end
end BonsaiLoss

theorem bonsai_upper_hooks_lose_rows (d : ℕ) (hd : 5 ≤ d) :
    let n := 3*d^2 + 2*d + 4
    let k := 2*d + 7
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      (∀ m : ℕ, n-k < m → m ≤ n → bonsai_hook_row A m = bonsai_hook_row B m) ∧
      bonsai_hook_row A (n-k) ≠ bonsai_hook_row B (n-k) ∧
      (∀ m : ℕ, n-k ≤ m → m ≤ n → bonsai_hook_moment A m = bonsai_hook_moment B m) := by
  intro n k
  let p := n - (8*d+24)
  have big : (8*d+24) + (2*d+8) ≤ n := by unfold n; nlinarith
  have hp : 2*d+8 ≤ p := by unfold p; omega
  let a := BonsaiLoss.fill p (BonsaiLoss.leftF d)
  let b := BonsaiLoss.fill p (BonsaiLoss.rightF d)
  let T := BonsaiLoss.cap a
  let U := BonsaiLoss.cap b
  have ht : BonsaiLoss.sz T = n := by
    rw [show T = BonsaiLoss.cap (BonsaiLoss.fill p (BonsaiLoss.leftF d)) from rfl,
      BonsaiLoss.sz_cap,BonsaiLoss.fill,BonsaiLoss.sz_plus,BonsaiLoss.sz_leaves,
      (BonsaiLoss.orders d).1]
    unfold p
    omega
  have hu : BonsaiLoss.sz U = n := by
    rw [show U = BonsaiLoss.cap (BonsaiLoss.fill p (BonsaiLoss.rightF d)) from rfl,
      BonsaiLoss.sz_cap,BonsaiLoss.fill,BonsaiLoss.sz_plus,BonsaiLoss.sz_leaves,
      (BonsaiLoss.orders d).2]
    unfold p
    omega
  letI : Fintype T.V := T.ft
  letI : Fintype U.V := U.ft
  let e : Fin n ≃ T.V := (Fintype.equivFinOfCardEq ht).symm
  let f : Fin n ≃ U.V := (Fintype.equivFinOfCardEq hu).symm
  let A := BonsaiLoss.liftA T e
  let B := BonsaiLoss.liftA U f
  refine ⟨A,B,BonsaiLoss.lift_order _ e,BonsaiLoss.lift_order _ f,
    BonsaiLoss.recover hd rfl A B ?_⟩
  intro R _ t z hz
  unfold A B
  rw [BonsaiLoss.lift_score,BonsaiLoss.lift_score]
  exact BonsaiLoss.compare d p hp t z hz
