import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# bonsai_six_leaf_pell_loss

Topic: combinatorics   Node: f0045aa997df

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 in the formulation of Corollary 7.7. IN-2257. Experiments 67054, 67057. The number of leaves is fixed and the disagreement uses widely separated exponents.

For every natural N there exist n,k with k≥N+6 and 2k<n and two inclusive rooted ancestor orders A and B on Fin n with exactly six leaves each. All raw hook rows above order n−k through n agree. In the difference of the raw rows A minus B at n−k, the coefficient at exponent k is 1 and the coefficient at exponent 3 is 2. Nevertheless the hook moments agree from order n−k through order n inclusive.
-/

namespace BonsaiPell
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
open Finset
open scoped Classical
noncomputable section

structure Forest where
  V : Type
  ft : Fintype V
  A : V → V → Prop
  refl : ∀ x, A x x
  antis : ∀ x y, A x y → A y x → x=y
  tr : ∀ x y z, A x y → A y z → A x z
  chain : ∀ x y z, A x z → A y z → A x y ∨ A y x

attribute [local instance] Forest.ft

abbrev sz (a : Forest) := Fintype.card a.V

def addRel (a b : Forest) : a.V ⊕ b.V → a.V ⊕ b.V → Prop
  | .inl x, .inl y => a.A x y
  | .inr x, .inr y => b.A x y
  | _, _ => False

abbrev plus (a b : Forest) : Forest where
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

def capRel (a : Forest) : Unit ⊕ a.V → Unit ⊕ a.V → Prop
  | .inl _, _ => True
  | .inr x, .inr y => a.A x y
  | .inr _, .inl _ => False

abbrev cap (a : Forest) : Forest where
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

abbrev nilF : Forest where
  V := Empty
  ft := inferInstance
  A := fun _ _ => False
  refl := fun x => nomatch x
  antis := fun x => nomatch x
  tr := fun x => nomatch x
  chain := fun x => nomatch x

theorem sz_nil : sz nilF = 0 := by change Fintype.card Empty = 0; simp

theorem sz_plus (a b : Forest) : sz (plus a b) = sz a + sz b := Fintype.card_sum
theorem sz_cap (a : Forest) : sz (cap a) = sz a + 1 := by
  change Fintype.card (Unit ⊕ a.V) = _
  rw [Fintype.card_sum,Fintype.card_unit,add_comm]

variable {V : Type} [Fintype V] {R : Type} [CommRing R]
def hits (A : V → V → Prop) (s : Finset V) :=
  univ.filter fun x => ∀ y ∈ s, A x y
def misses (A : V → V → Prop) (s : Finset V) :=
  hits (fun x y => ¬ A x y) s
def missed (A : V → V → Prop) (s : Finset V) := (misses A s).card
def common (A : V → V → Prop) (s : Finset V) := (hits A s).card
def mass (A : V → V → Prop) (t z : R) (s : Finset V) :=
  t^(Fintype.card V - s.card) * z^(missed A s)
def score (A : V → V → Prop) (t z : R) :=
  ∑ s : Finset V, mass A t z s * (common A s:R)
def E (a : Forest) (t z : R) := ∑ s : Finset a.V, mass a.A t z s
def W (a : Forest) (t z : R) := score a.A t z

theorem sum_split {U : Type} [Fintype U] (f : Finset (V ⊕ U) → R) :
    ∑ s, f s = ∑ l : Finset V, ∑ r : Finset U, f (l.disjSum r) := by
  rw [← Fintype.sum_prod_type (fun p : Finset V × Finset U => f (p.1.disjSum p.2))]
  exact (Equiv.sum_comp (Finset.sumEquiv.symm.toEquiv) f).symm

theorem mass_nil (A : V → V → Prop) (t z : R) :
    mass A t z ∅ = (t*z)^Fintype.card V := by simp [mass,missed,misses,hits,mul_pow]

theorem E_nil (t z : R) : E nilF t z = 1 := by
  change (∑ s : Finset Empty, mass nilF.A t z s) = 1
  rw [Fintype.sum_unique]
  have h : (default : Finset Empty) = ∅ := Subsingleton.elim _ _
  simp [h,mass_nil]


theorem mass_add (a b : Forest) (t z : R) (l : Finset a.V) (r : Finset b.V) :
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

theorem common_add (a b : Forest) (l : Finset a.V) (r : Finset b.V) :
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

theorem E_add (a b : Forest) (t z : R) : E (plus a b) t z = E a t z * E b t z := by
  change (∑ s, mass (addRel a b) t z s) = _
  rw [sum_split]
  simp only [mass_add,E,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]

theorem W_add (a b : Forest) (t z : R) :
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


theorem cap_parts (a : Forest) (s : Finset a.V) (t z : R) :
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

theorem sum_cap (f : Finset (Unit ⊕ V) → R) :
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

theorem E_cap (a : Forest) (t z : R) :
    E (cap a) t z = (1+t)*E a t z + t*(z-1)*(t*z)^sz a := by
  change (∑ s, mass (capRel a) t z s) = _
  rw [sum_cap]
  simp_rw [fun s => (cap_parts a s t z).1,fun s => (cap_parts a s t z).2.2.1]
  simp only [E,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true]
  ring

theorem W_cap (a : Forest) (t z : R) (ht : t^sz a=0) :
    W (cap a) t z = (1+t)*E a t z + t*W a t z := by
  change (∑ s, mass (capRel a) t z s * (common (capRel a) s:R)) = _
  rw [sum_cap]
  simp_rw [fun s => (cap_parts a s t z).1,fun s => (cap_parts a s t z).2.1,
    fun s => (cap_parts a s t z).2.2.1,fun s => (cap_parts a s t z).2.2.2]
  simp only [mul_pow,ht,zero_mul,mul_zero,ite_self,add_zero,Nat.cast_one,Nat.cast_add,
    mul_one,E,W,score,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring


open Polynomial in
def layer (A : V → V → Prop) (m : ℕ) : Polynomial ℤ :=
  ∑ s ∈ (univ : Finset V).powersetCard m, C (common A s : ℤ) * X^missed A s

open Polynomial in
theorem extract (A : V → V → Prop) (m : ℕ) (hm : m ≤ Fintype.card V) :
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
theorem read_layer {n : ℕ} (A : Fin n → Fin n → Prop) (m : ℕ) :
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

def liftA {n : ℕ} (a : Forest) (e : Fin n ≃ a.V) :=
  fun i j => a.A (e i) (e j)

theorem lift_score {n : ℕ} (a : Forest) (e : Fin n ≃ a.V) (t z : R) :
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

theorem lift_order {n : ℕ} (a : Forest) (e : Fin n ≃ (cap a).V) :
    is_bonsai_ancestor_order (liftA (cap a) e) := by
  refine ⟨fun i => (cap a).refl _,fun i j h g => e.injective ((cap a).antis _ _ h g),
    fun i j k h g => (cap a).tr _ _ _ h g,?_,
    fun i j k h g => (cap a).chain _ _ _ h g⟩
  obtain ⟨r,hr⟩ := e.surjective (Sum.inl () : Unit ⊕ a.V)
  exact ⟨r,fun i => by unfold liftA; rw [hr]; exact True.intro⟩


abbrev one := cap nilF
def leaves : ℕ → Forest
  | 0 => nilF
  | k+1 => plus one (leaves k)

def broom : ℕ → ℕ → Forest
  | 0,j => leaves (j+1)
  | i+1,j => cap (broom i j)

theorem sz_leaves (n : ℕ) : sz (leaves n) = n := by
  induction n with
  | zero => exact sz_nil
  | succ n ih => rw [leaves,sz_plus,ih,one,sz_cap,sz_nil]; omega

theorem sz_broom (i j : ℕ) : sz (broom i j) = i + (j+1) := by
  induction i with
  | zero => rw [broom,sz_leaves,zero_add]
  | succ i ih => rw [broom,sz_cap,ih]; omega

theorem E_one (t z : R) : E one t z = 1+t*z := by
  rw [one,E_cap,E_nil,sz_nil,pow_zero]
  ring

theorem E_leaves (n : ℕ) (t z : R) : E (leaves n) t z = (1+t*z)^n := by
  induction n with
  | zero => rw [leaves,E_nil,pow_zero]
  | succ n ih => rw [leaves,E_add,E_one,ih,pow_succ']



theorem zero_of {t : R} {k m : ℕ} (ht : t^k = 0) (hle : k ≤ m) : t^m = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add,ht,zero_mul]


def Lead (t : R) (k : ℕ) (P a : R) := ∃ s, P = t^k*(a+t*s)
def Jet (t P a : R) := ∃ s, P = 1+t*(a+t*s)

theorem lead_mul {t P Q a b : R} {k j : ℕ}
    (h : Lead t k P a) (g : Lead t j Q b) :
    Lead t (k+j) (P*Q) (a*b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  exact ⟨x*b+a*y+t*x*y,by rw [hx,hy,pow_add]; ring⟩

theorem lead_fst {t P Q a b : R} {k : ℕ}
    (h : Lead t k P a) (g : Lead t 0 Q b) :
    Lead t k (P*Q) (a*b) := lead_mul h g

theorem lead_eq {t P Q : R} {k : ℕ}
    (h : Lead t k P Q) (ht : t^(k+1) = 0) : P = t^k*Q := by
  obtain ⟨r,e⟩ := h
  rw [e,mul_add,← mul_assoc (t^k) t,← pow_succ,ht,zero_mul,add_zero]

theorem jet_lead {t P b : R} (h : Jet t P b) : Lead t 0 P 1 := by
  obtain ⟨x,hx⟩ := h
  exact ⟨b+t*x,by rw [hx,pow_zero,one_mul]⟩

theorem jet_mul {t P Q a b : R} (h : Jet t P a) (g : Jet t Q b) :
    Jet t (P*Q) (a+b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  exact ⟨x+y+(a+t*x)*(b+t*y),by rw [hx,hy]; ring⟩

theorem jet_cap {v : Forest} {t z b : R} (hv : 0 < sz v)
    (h : Jet t (E v t z) b) : Jet t (E (cap v) t z) (1+b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hv
  refine ⟨x+b+t*x+(z-1)*z*(t*z)^d,?_⟩
  rw [E_cap,hx,hd,pow_add,pow_one]
  ring

theorem jet_leaves (t z : R) (j : ℕ) :
    Jet t (E (leaves j) t z) (j*z) := by
  induction j with
  | zero => exact ⟨0,by simp [E_leaves]⟩
  | succ j ih =>
    have ho : Jet t (E one t z) z := ⟨0,by simp [E_one]⟩
    rw [leaves,E_add,show ((j+1:ℕ):R)*z = z+j*z by push_cast; ring]
    exact jet_mul ho ih

theorem jet_chain (t z : R) (j : ℕ) :
    Jet t (E (broom j 0) t z) (j+z) := by
  induction j with
  | zero => simpa [broom] using jet_leaves t z 1
  | succ j ih =>
    rw [broom,show ((j+1:ℕ):R)+z = 1+(j+z) by push_cast; ring]
    exact jet_cap (by rw [sz_broom]; omega) ih

def ts (a : Forest) := univ.filter fun x => ∀ y, a.A x y → x=y
def tips (a : Forest) := (ts a).card
lemma tipPlus (a b : Forest) : tips (plus a b) = tips a + tips b := by
  let A := (univ.filter fun x => ∀ y, a.A x y → x=y)
  let B := (univ.filter fun x => ∀ y, b.A x y → x=y)
  have h : ts (plus a b) = (ts a).disjSum (ts b) := by
    ext x
    cases x <;> simp [ts,plus,Sum.forall,addRel]
  exact (congrArg Finset.card h).trans (card_disjSum _ _)

lemma tipCap (a : Forest) (ha : 0<sz a) : tips (cap a)=tips a := by
  let B := (univ.filter fun x => ∀ y, a.A x y → x=y)
  have h : ts (cap a) =
      (∅ : Finset Unit).disjSum (ts a) := by
    obtain ⟨t⟩ := Fintype.card_pos_iff.mp ha
    ext x
    cases x <;> simp [ts,cap,Sum.forall,capRel]
    exact ⟨t⟩
  exact (congrArg Finset.card h).trans ((card_disjSum _ _).trans (zero_add _))

lemma tipOne : tips one=1 := by
  have h : ts one =
      (univ : Finset (Unit ⊕ Empty)) := by
    ext x
    cases x with
    | inl t => simp [ts,one,cap,nilF,Sum.forall]
    | inr t => exact nomatch t
  rw [tips,h]; simp

lemma tipLeaves (j : ℕ) : tips (leaves j)=j := by
  induction j with
  | zero => exact Nat.eq_zero_of_le_zero (le_trans (Finset.card_filter_le _ _) ((le_of_eq Finset.card_univ).trans (le_of_eq sz_nil)))
  | succ j ih => rw [leaves,tipPlus,ih,tipOne,add_comm]
lemma tipPath (j : ℕ) : tips (broom j 0)=1 := by
  induction j with
  | zero => rw [broom,tipLeaves]
  | succ j ih => rw [broom,tipCap _ (by rw [sz_broom]; omega),ih]
lemma tipLift {n : ℕ} (a : Forest) (e : Fin n ≃ a.V) :
    {x | ∀ y, liftA a e x y → x=y}.ncard=tips a := by
  rw [tips,←Set.ncard_coe_finset,← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext x
  simp only [Set.mem_image,Set.mem_ofPred_eq,Finset.mem_coe,ts,mem_filter,mem_univ,true_and,liftA]
  constructor
  · rintro ⟨v,b,rfl⟩ y
    obtain ⟨t,rfl⟩ := e.surjective y
    exact fun c => congrArg e (b _ c)
  intro u
  obtain ⟨t,rfl⟩ := e.surjective x
  exact ⟨t,fun y g => e.injective (u (e y) g),rfl⟩

def pad : ℕ → Forest → Forest
  | 0,a => a
  | j+1,a => cap (pad j a)
lemma padSize (j : ℕ) (a : Forest) : sz (pad j a) = sz a+j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pad,sz_cap,ih]; omega
lemma padTips (j : ℕ) (a : Forest) (h : 0<sz a) : tips (pad j a)=tips a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pad,tipCap _ (by rw [padSize]; omega),ih]
lemma padOrder (j : ℕ) (a : Forest) {n : ℕ} (e : Fin n ≃ (pad j a).V) (p : 0<j) :
    is_bonsai_ancestor_order (liftA (pad j a) e) := by
  cases j with
  | zero => omega
  | succ j => exact lift_order (pad j a) e

def pairA (d r : ℕ) := plus (broom (d+3) 0) (broom (r-1) 0)
def pairB (d r : ℕ) := plus (broom (d+2) 0) (broom r 0)
def mainA (d r : ℕ) := plus (broom 2 0) (pairA d r)
def mainB (d r : ℕ) := plus (leaves 3) (pairB d r)
def U (d r : ℕ) := plus (leaves 3) (cap (mainA d r))
def Vv (d r : ℕ) := plus (broom 2 0) (cap (mainB d r))

lemma szA {d r : ℕ} (hr : d+4 ≤ r) : sz (mainA d r) = d+7+r := by
  simp only [mainA,pairA,sz_plus,sz_broom]; omega
lemma szB (d r : ℕ) : sz (mainB d r) = d+7+r := by
  simp only [mainB,pairB,sz_plus,sz_broom,sz_leaves]; omega
lemma sizes {d r : ℕ} (hr : d+4 ≤ r) :
    sz (U d r)=d+11+r ∧ sz (Vv d r)=d+11+r := by
  simp only [U,Vv,sz_plus,sz_cap,szA hr,szB,sz_broom,sz_leaves]; omega
lemma six {d r : ℕ} (hr : d+4 ≤ r) :
    tips (pad d (U d r))=6 ∧ tips (pad d (Vv d r))=6 := by
  rw [padTips _ _ (by rw [(sizes hr).1]; omega),padTips _ _ (by rw [(sizes hr).2]; omega)]
  simp only [U,Vv,tipPlus,tipLeaves,tipPath,tipCap _ (show 0<sz (mainA d r) by rw [szA hr]; omega),
    tipCap _ (show 0<sz (mainB d r) by rw [szB]; omega)]
  simp only [mainA,mainB,pairA,pairB,tipPlus,tipPath,tipLeaves]; decide

lemma van {d : ℕ} {t : R} (ht : t^(d+5)=0) (z : R) (i : ℕ) (hi : d+5 ≤ i) :
    (t*z)^i = 0 := by rw [mul_pow,zero_of ht hi,zero_mul]
lemma atTop {d : ℕ} {t : R} (ht : t^(d+5)=0) (z : R) :
    (1+t)*(t^(d+4)*z)=t^(d+4)*z := by
  rw [add_mul,one_mul,←mul_assoc t,←pow_succ',ht,zero_mul,add_zero]
lemma stable {d : ℕ} {t P : R} (ht : t^(d+5)=0) (h : Lead t 0 P 1) (z : R) :
    P*(t^(d+4)*z) = t^(d+4)*z := by
  obtain ⟨u,e⟩ := h
  rw [e,pow_zero,one_mul]
  linear_combination (u*z) * ht
lemma step (j : ℕ) (t z : R) :
    E (broom (j+1) 0) t z = (1+t)*E (broom j 0) t z +
      t^(j+2)*(z-1)*z^(j+1) := by
  rw [broom,E_cap,sz_broom,mul_pow,show j+(0+1)=j+1 from rfl,pow_succ t (j+1)]
  ring
lemma swing {d r : ℕ} (hr : d+4 ≤ r) {t : R} (ht : t^(d+5)=0) (z : R) :
    E (pairA d r) t z - E (pairB d r) t z =
      t^(d+4)*((z-1)*z^(d+3)) := by
  have e : E (broom r 0) t z = (1+t)*E (broom (r-1) 0) t z := by
    have b := step (r-1) t z
    rw [zero_of ht (show d+5 ≤ r-1+2 by omega),zero_mul,zero_mul,add_zero,
      Nat.sub_add_cancel (by omega : 1 ≤ r)] at b
    exact b
  rw [pairA,pairB,E_add,E_add,e,step (d+2)]
  rw [←stable ht (jet_lead (jet_chain t z (r-1))) ((z-1)*z^(d+3))]
  ring

lemma deltaE {d r : ℕ} (hr : d+4 ≤ r) {t : R} (ht : t^(d+5)=0) (z : R) :
    E (U d r) t z - E (Vv d r) t z =
      t^(d+4)*((z-1)*z^(d+3)) := by
  rw [U,Vv,E_add,E_add,E_cap,E_cap,szA hr,szB,
    van ht z (d+7+r) (by omega),mul_zero,add_zero,add_zero,
    mainA,mainB,E_add,E_add]
  have he := sub_eq_iff_eq_add.mp (swing hr ht z)
  rw [he]
  have u := stable ht (jet_lead (jet_mul (jet_leaves t z 3) (jet_chain t z 2))) ((z-1)*z^(d+3))
  calc
    _ = (1+t) * ((E (leaves 3) t z * E (broom 2 0) t z) *
        (t^(d+4)*((z-1)*z^(d+3)))) := by ring
    _ = _ := by rw [u,atTop ht]
lemma zeroW {d r : ℕ} (hr : d+4 ≤ r) {t : R} (ht : t^(d+5)=0) (z : R) :
    W (mainA d r) t z = 0 ∧ W (mainB d r) t z = 0 := by
  have tr (a b c : Forest) (u : d+5 ≤ sz b + sz c)
      (v : d+5 ≤ sz a + sz b) (w : d+5 ≤ sz a + sz c) :
      W (plus a (plus b c)) t z = 0 := by
    rw [W_add,W_add,sz_plus,van ht z _ u,zero_mul,zero_add,mul_add,
      ←mul_assoc,←mul_assoc ((t*z)^sz a) ((t*z)^sz b),←pow_add,←pow_add,
      van ht z _ v,van ht z _ w,zero_mul,zero_mul,zero_add]
  constructor
  · apply tr <;> simp only [sz_broom] <;> omega
  apply tr <;> simp only [sz_leaves,sz_broom] <;> omega
lemma deltaW {d r : ℕ} (hr : d+4 ≤ r) {t : R} (ht : t^(d+5)=0) (z : R) :
    Lead t 4 (W (U d r) t z - W (Vv d r) t z) (-2*(z-1)*z^3) := by
  rw [U,Vv,W_add,W_add,sz_cap,sz_cap,szA hr,szB,sz_leaves,sz_broom,
    van ht z _ (show d+5 ≤ d+7+r+1 by omega),zero_mul,zero_mul,zero_add,zero_add,
    W_cap _ _ _ (zero_of ht (by rw [szA hr]; omega)),
    W_cap _ _ _ (zero_of ht (by rw [szB]; omega)),
    (zeroW hr ht z).1,(zeroW hr ht z).2,mul_zero,add_zero,add_zero]
  have a := jet_mul (jet_chain t z 2) (jet_mul (jet_chain t z (d+3)) (jet_chain t z (r-1)))
  have b := jet_mul (jet_leaves t z 3) (jet_mul (jet_chain t z (d+2)) (jet_chain t z r))
  obtain ⟨v,e⟩ := a
  obtain ⟨w,f⟩ := b
  rw [mainA,mainB,pairA,pairB,E_add,E_add,E_add,E_add,e,f]
  have g : (↑(r-1) : R) = (r:R)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [g]
  push_cast
  refine ⟨z^3*((v-w)*(1+t)-2*(z-1)),?_⟩
  ring
def err (d : ℕ) (z : R) := (z-1)*(z^(d+3)-2*z^3)

lemma carry {d r : ℕ} (hr : d+4 ≤ r) {t : R} (ht : t^(d+5)=0) (z : R) (j : ℕ) :
    E (pad j (U d r)) t z - E (pad j (Vv d r)) t z = t^(d+4)*((z-1)*z^(d+3)) := by
  induction j with
  | zero => exact deltaE hr ht z
  | succ j ih =>
    rw [pad,pad,E_cap,E_cap,padSize,padSize,(sizes hr).1,(sizes hr).2,
      add_sub_add_right_eq_sub,←mul_sub,ih,atTop ht]

lemma propagate {d r : ℕ} (hr : d+4 ≤ r) {t : R} (ht : t^(d+5)=0) (z : R) (j : ℕ) :
    W (pad (j+1) (U d r)) t z - W (pad (j+1) (Vv d r)) t z =
      t^(d+4)*((z-1)*z^(d+3)) + t^(j+1)*(W (U d r) t z - W (Vv d r) t z) := by
  have stepW (i : ℕ) :
      W (pad (i+1) (U d r)) t z - W (pad (i+1) (Vv d r)) t z =
        t^(d+4)*((z-1)*z^(d+3)) + t*(W (pad i (U d r)) t z - W (pad i (Vv d r)) t z) := by
    rw [pad,pad,W_cap _ _ _ (zero_of ht (by rw [padSize,(sizes hr).1]; omega)),
      W_cap _ _ _ (zero_of ht (by rw [padSize,(sizes hr).2]; omega)),
      add_sub_add_comm,←mul_sub,←mul_sub,carry hr ht,atTop ht]
  induction j with
  | zero => simpa [pad] using stepW 0
  | succ j ih =>
    rw [stepW,ih,mul_add,←mul_assoc t (t^(d+4)),←pow_succ',ht,zero_mul,zero_add,
      ←mul_assoc t (t^(j+1)),←pow_succ']

lemma compare {d r : ℕ} (p : 0<d) (hr : d+4 ≤ r) {t : R} (ht : t^(d+5)=0) (z : R) :
    W (pad d (U d r)) t z - W (pad d (Vv d r)) t z = t^(d+4)*err d z := by
  have e := propagate hr ht z (d-1)
  rw [Nat.sub_add_cancel p] at e
  obtain ⟨x,a⟩ := deltaW hr ht z
  rw [e,a,←mul_assoc (t^d),←pow_add,err]
  linear_combination x*ht

open Polynomial in
theorem layer_diff {n m : ℕ} (d : ℕ) (A B : Fin n → Fin n → Prop)
    (hm : m ≤ n) (hk : n-m ≤ d+4)
    (h : ∀ (R : Type) [CommRing R] (t z : R), t^(d+5)=0 →
      score A t z - score B t z = t^(d+4)*err d z) :
    layer A m - layer B m = if d+4 = n-m then err d X else 0 := by
  let P := Polynomial (Polynomial ℤ)
  let I : Ideal P := Ideal.span {(X:P)^(d+5)}
  let f := Ideal.Quotient.mk I
  have hx : (f X)^(d+5)=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz : f (score A (X:P) (C X) - score B (X:P) (C X) - C (err d X)*X^(d+4)) = 0 := by
    have hc (a : ℕ) : f (a:Polynomial (Polynomial ℤ)) = (a:P ⧸ I) := map_natCast f a
    rw [map_sub,sub_eq_zero,map_sub,map_mul]
    refine Eq.trans ?_ (mul_comm (f ((X:P)^(d+4))) (f (C (err d X))))
    have g : C (err d (X:Polynomial ℤ)) = err d (C X : P) := by
      simp only [err,map_mul,map_ofNat,map_sub,map_one,map_pow]
    rw [g]
    simpa only [score,mass,err,map_sub,map_one,map_sum,map_mul,map_pow,map_ofNat,hc]
      using h (P ⧸ I) (f X) (f (C X)) hx
  have hd : (X:P)^(d+5) ∣
      score A (X:P) (C X) - score B (X:P) (C X) - C (err d X)*X^(d+4) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hc := Polynomial.X_pow_dvd_iff.mp hd (Fintype.card (Fin n) - m) (by rw [Fintype.card_fin]; omega)
  have hmn : m ≤ Fintype.card (Fin n) := by simpa using hm
  rw [coeff_sub,coeff_sub,extract A _ hmn,extract B _ hmn,coeff_C_mul_X_pow,
    Fintype.card_fin,sub_eq_zero] at hc
  simpa [eq_comm] using hc

def integrate (n : ℕ) (q : Polynomial ℤ) :=
  ∑ j ∈ range (n+1), (q.coeff j:ℚ) / ((n-j:ℕ):ℚ)

theorem add_int (n : ℕ) (p q : Polynomial ℤ) :
    integrate n (p+q) = integrate n p + integrate n q := by
  simp [integrate,Polynomial.coeff_add,add_div,Finset.sum_add_distrib]

theorem sub_int (n : ℕ) (p q : Polynomial ℤ) :
    integrate n (p-q) = integrate n p - integrate n q := by
  simp [integrate,Polynomial.coeff_sub,sub_div,Finset.sum_sub_distrib]

open Polynomial in
theorem mon_int {k n : ℕ} (h : k ≤ n) (a : ℤ) :
    integrate n (C a*X^k) = (a:ℚ)/((n-k:ℕ):ℚ) := by
  unfold integrate
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · simp
  · intro j _ hj
    simp [coeff_C_mul_X_pow,hj,Ne.symm hj]

theorem row_eq (A : V → V → Prop) (m : ℕ) :
    bonsai_hook_row A m = layer A m := by
  unfold bonsai_hook_row layer
  apply sum_congr rfl
  intro s _
  unfold missed misses hits common
  congr 1 <;> simp only [hits] <;> rfl

open Polynomial in
lemma ends (d : ℕ) (p : 2 ≤ d) :
    (err d (X : Polynomial ℤ)).coeff (d+4)=1 ∧
    (err d (X : Polynomial ℤ)).coeff 3=2 := by
  have h : err d (X:Polynomial ℤ) = C 1*X^(d+4) - C 1*X^(d+3) -
     (C 2*X^4 - C 2*X^3) := by simp only [err,map_one,map_ofNat,pow_succ]; ring
  rw [h]
  simp only [coeff_sub,coeff_C_mul_X_pow]
  split_ifs <;> omega

open Polynomial in
lemma cancel {n m d : ℕ} (s : n=m+(d+4)) (p : 0 < m)
    (eq : (m+d)*(m+d+1)=2*m*(m+1)) :
    integrate n (err d X) = 0 := by
  have e : err d (X:Polynomial ℤ) = C 1*X^(d+4) - C 1*X^(d+3) -
     (C 2*X^4 - C 2*X^3) := by simp only [err,map_one,map_ofNat,pow_succ]; ring
  rw [e,sub_int,sub_int,sub_int,mon_int (by omega),mon_int (by omega),
    mon_int (by omega),mon_int (by omega),show n-(d+4)=m by omega,
    show n-(d+3)=m+1 by omega,show n-4=m+d by omega,show n-3=m+d+1 by omega]
  push_cast
  have u : ((m:ℚ)+d)*((m:ℚ)+d+1)=2*m*(m+1) := by exact_mod_cast eq
  field_simp
  nlinarith [u]

lemma pell (N : ℕ) :
    ∃ d m : ℕ, N+2 ≤ d ∧ 2*d+11 ≤ m ∧ (m+d)*(m+d+1) = 2*m*(m+1) := by
  induction N with
  | zero => exact ⟨35,84,by decide,by decide,by decide⟩
  | succ N ih =>
    obtain ⟨d,m,v,l,e⟩ := ih
    refine ⟨2*m+d+1,5*m+2*d+2,by omega,by omega,?_⟩
    nlinarith [e]

lemma make {n m d r : ℕ} (hr : d+4 ≤ r) (hd : 2 ≤ d)
    (hn : n=m+(d+4)) (hm : m=d+7+r) (eq : (m+d)*(m+d+1) = 2*m*(m+1)) :
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      {x | ∀ y, A x y → x=y}.ncard=6 ∧ {x | ∀ y, B x y → x=y}.ncard=6 ∧
      (∀ i : ℕ, m < i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i) ∧
      bonsai_hook_row A m - bonsai_hook_row B m = err d Polynomial.X ∧
      (∀ i : ℕ, m ≤ i → i ≤ n → bonsai_hook_moment A i = bonsai_hook_moment B i) := by
  let T := pad d (U d r)
  let Z := pad d (Vv d r)
  have ht : sz T = n := by unfold T; rw [padSize,(sizes hr).1]; omega
  have hu : sz Z = n := by unfold Z; rw [padSize,(sizes hr).2]; omega
  letI : Fintype T.V := T.ft
  letI : Fintype Z.V := Z.ft
  let e : Fin n ≃ T.V := (Fintype.equivFinOfCardEq ht).symm
  let f : Fin n ≃ Z.V := (Fintype.equivFinOfCardEq hu).symm
  let A := liftA T e
  let B := liftA Z f
  have h (R : Type) [CommRing R] (t z : R) (a : t^(d+5)=0) :
      score A t z - score B t z = t^(d+4)*err d z := by
    unfold A B
    rw [lift_score,lift_score]
    exact compare (by omega) hr a z
  refine ⟨A,B,padOrder _ _ e (by omega),padOrder _ _ f (by omega),
    (tipLift _ e).trans (six hr).1,(tipLift _ f).trans (six hr).2,?_,?_,?_⟩
  · intro i hi hu
    have q := layer_diff d A B hu (by omega) h
    rw [if_neg (by omega),sub_eq_zero] at q
    rw [row_eq,row_eq B,q]
  · have q := layer_diff d (m:=m) A B (by omega) (by omega) h
    rw [if_pos (by omega)] at q
    rw [row_eq,row_eq B,q]
  intro i hi hu
  have q := layer_diff d A B hu (by omega) h
  apply sub_eq_zero.mp
  rw [← read_layer,← read_layer B]
  change integrate n (layer A i) - integrate n (layer B i) = 0
  rw [← sub_int,q]
  split_ifs
  · exact cancel hn (by omega) eq
  simp [integrate]
end
end BonsaiPell

theorem bonsai_six_leaf_pell_loss (N : ℕ) :
    ∃ n k : ℕ, N+6 ≤ k ∧ 2*k < n ∧
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      {x | ∀ y, A x y → x=y}.ncard=6 ∧ {x | ∀ y, B x y → x=y}.ncard=6 ∧
      (∀ i : ℕ, n-k < i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i) ∧
      (bonsai_hook_row A (n-k) - bonsai_hook_row B (n-k)).coeff k = 1 ∧
      (bonsai_hook_row A (n-k) - bonsai_hook_row B (n-k)).coeff 3 = 2 ∧
      (∀ i : ℕ, n-k ≤ i → i ≤ n → bonsai_hook_moment A i = bonsai_hook_moment B i) := by
  obtain ⟨d,m,h,p,e⟩ := BonsaiPell.pell N
  refine ⟨m+(d+4),d+4,by omega,by omega,?_⟩
  obtain ⟨A,B,a,b,u,v,i,j,k⟩ := BonsaiPell.make (r:=m-(d+7)) (by omega) (by omega)
    (show m+(d+4)=m+(d+4) from rfl) (by omega) e
  rw [Nat.add_sub_cancel]
  refine ⟨A,B,a,b,u,v,i,?_,?_,k⟩
  · rw [j]; exact (BonsaiPell.ends d (by omega)).1
  rw [j]; exact (BonsaiPell.ends d (by omega)).2
