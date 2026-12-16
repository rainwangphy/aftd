import AFTD.Prelude
import AFTD.Kb.Tcs.M

/-!
# op3440_pinned_tour_parity

Topic: graphs   Node: 7740454fffdb

Provenance: helper lemma. Helper for op3440_link_signature_exchange. Incident-pin form of the parity of Hamiltonian pairs, Cycles and edge colourings, Theorem 2.1, https://www.dpmms.cam.ac.uk/~agt2/HC.pdf. Binary incidence formulation for OP-3440.

Represent edges by a finite type E of twice the size of a vertex type V with at least two vertices. Specify the set of incident edges at each vertex so each edge occurs twice. Pin two edges incident to a root to their prescribed Boolean colors. Count the colorings with two edges of each color at each vertex for which the following binary map on edge bits is injective. Read the two pinned bits, and at each nonroot vertex read the sum modulo two of the bits on each color separately. The count is zero modulo two.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Shade
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {I : V → Finset E} {r : V} {p : Bool → E} {A : E → Bool} {B : E → ZMod 2}

def atColor (I : V → Finset E) (A : E → Bool) (v : V) (b : Bool) :=
  (I v).filter fun e => A e = b

def balanced (I : V → Finset E) (p : Bool → E) (A : E → Bool) : Prop :=
  (∀ b, A (p b) = b) ∧ ∀ v b, (atColor I A v b).card = 2

abbrev Index (r : V) := ({v : V // v ≠ r} × Bool) ⊕ Bool

def matrix (I : V → Finset E) (r : V) (p : Bool → E) (A : E → Bool)
    (B : E → ZMod 2) : Index r → ZMod 2
  | .inl (v,b) => ∑ e ∈ atColor I A v b, B e
  | .inr b => B (p b)

def rhs (r : V) : Index r → ZMod 2
  | .inl _ => 1
  | .inr _ => 0

def pair (I : V → Finset E) (r : V) (p : Bool → E) (A : E → Bool) : Prop :=
  balanced I p A ∧ Function.Injective (matrix I r p A)

def flip (B : E → ZMod 2) (A : E → Bool) (e : E) :=
  if B e = 1 then !(A e) else A e

lemma flip_twice (B : E → ZMod 2) (A : E → Bool) : flip B (flip B A) = A := by
  ext e
  simp only [flip]
  split <;> simp

lemma anchor_eq (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (hM : matrix I r p A B = rhs r) (b : Bool) :
    ∑ e ∈ atColor I A r b, B e = ∑ e ∈ atColor I A r (!b), B e := by
  have zero (b : Bool) : (∑ v, ∑ e ∈ atColor I A v b, B e) = 0 := by
    have aux (v : V) : (∑ e ∈ atColor I A v b, B e) =
        ∑ e ∈ univ.filter (fun e => A e = b), if e ∈ I v then B e else 0 := by
      simp only [atColor,← sum_filter]
      congr 1
      ext e
      simp [and_comm]
    simp_rw [aux]
    rw [sum_comm]
    apply sum_eq_zero
    intro e _
    rw [← sum_filter,sum_const,hI e,two_nsmul]
    exact (by decide : ∀ x : ZMod 2, x+x=0) _
  have tail (b : Bool) : (∑ e ∈ atColor I A r b, B e) + ∑ _v ∈ univ.erase r, (1 : ZMod 2) = 0 := by
    have hh := zero b
    rw [← add_sum_erase _ _ (mem_univ r)] at hh
    refine Eq.trans ?_ hh
    exact congrArg (_ + ·) (sum_congr rfl fun v hv =>
      (congrFun hM (.inl (⟨v,(mem_erase.mp hv).1⟩,b))).symm)
  exact add_right_cancel ((tail b).trans (tail (!b)).symm)

lemma marked (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (hp : ∀ b, p b ∈ I r) (h : balanced I p A)
    (hm : matrix I r p A B = rhs r) (v : V) (b : Bool) :
    ((atColor I A v b).filter (fun e => B e = 1)).card =
      ((atColor I A v (!b)).filter (fun e => B e = 1)).card := by
  have eq : (∑ e ∈ atColor I A v b, B e) = ∑ e ∈ atColor I A v (!b), B e := by
    by_cases hv : v = r
    · subst v; exact anchor_eq hI hm b
    exact (congrFun hm (.inl (⟨v,hv⟩,b))).trans (congrFun hm (.inl (⟨v,hv⟩,!b))).symm
  have aux (d : Bool) : let k := ((atColor I A v d).filter (fun e => B e = 1)).card
    k ≤ 1 ∧ (k : ZMod 2) = ∑ e ∈ atColor I A v d, B e := by
    let S := atColor I A v d
    have hh : S.card = 2 := h.2 _ _
    have hlt : (S.filter fun e => B e = 1).card < S.card := by
      apply card_lt_card
      refine ⟨filter_subset _ _,?_⟩
      intro he
      have all (e) (h : e ∈ S) : B e = 1 := (mem_filter.mp (he h)).2
      by_cases hv : v = r
      · subst v
        have hp0 : B (p d) = 0 := congrFun hm (.inr d)
        exact zero_ne_one (hp0.symm.trans (all _ (mem_filter.mpr ⟨hp d,h.1 d⟩)))
      have hv1 : (∑ e ∈ S, B e) = 1 := congrFun hm (.inl (⟨v,hv⟩,d))
      rw [sum_congr rfl all,sum_const,hh,two_nsmul] at hv1
      exact (by decide : (1 : ZMod 2)+1 ≠ 1) hv1
    refine ⟨show (S.filter fun e => B e = 1).card ≤ 1 by omega,?_⟩
    change (((S.filter fun e => B e = 1).card : ℕ) : ZMod 2) = ∑ e ∈ S, B e
    rw [← mul_one (((S.filter fun e => B e = 1).card : ℕ) : ZMod 2),← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_congr rfl (fun e _ => (by decide : ∀ x : ZMod 2, (if x = 1 then (1 : ZMod 2) else 0) = x) _)
  obtain ⟨h1,e1⟩ := aux b
  obtain ⟨h2,e2⟩ := aux (!b)
  have eq' := e1.trans (eq.trans e2.symm)
  exact (show ∀ a c : ℕ, a ≤ 1 → c ≤ 1 → (a : ZMod 2) = c → a = c from by
    intro a c ha hc
    interval_cases a <;> interval_cases c <;> decide) _ _ h1 h2 eq'

end OP3440.Shade

namespace OP3440.Shade
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {I : V → Finset E} {r : V} {p : Bool → E} {A : E → Bool} {B : E → ZMod 2}

lemma swapped (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (hp : ∀ b, p b ∈ I r) (h : balanced I p A) (hm : matrix I r p A B = rhs r) :
    balanced I p (flip B A) ∧ matrix I r p (flip B A) B = rhs r := by
  have pin (b) : B (p b) = 0 := congrFun hm (.inr b)
  let on (v b) := (atColor I A v b).filter (fun e => B e = 1)
  let off (v b) := (atColor I A v b).filter (fun e => B e ≠ 1)
  have eq (v b) : atColor I (flip B A) v b = off v b ∪ on v (!b) := by
    ext e
    rw [atColor,mem_filter]
    by_cases he : B e = 1
    · cases b <;> simp [flip,he,on,off,atColor]
    simp only [on,off,atColor,mem_union,mem_filter,flip,if_neg he]; simp [he]
  have dis (v b c) : Disjoint (off v b) (on v c) :=
    disjoint_left.mpr (fun e he he' => (mem_filter.mp he).2 (mem_filter.mp he').2)
  refine ⟨⟨fun b => by simp [flip,pin,h.1 b],?_⟩,?_⟩
  · intro v b
    rw [eq,card_union_of_disjoint (dis _ _ _),← show (on v b).card = (on v (!b)).card from
      marked hI hp h hm v b,add_comm]
    exact (card_filter_add_card_filter_not (fun e => B e = 1)).trans (h.2 _ _)
  funext i
  rcases i with ⟨v,b⟩|b
  · change (∑ e ∈ atColor I (flip B A) v.1 b, B e) = 1
    rw [eq,sum_union (dis _ _ _)]
    have zero : (∑ e ∈ off v.1 b, B e) = 0 :=
      sum_eq_zero (fun e he => (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ (mem_filter.mp he).2)
    rw [zero,zero_add]
    have orig : (∑ e ∈ atColor I A v.1 (!b), B e) = 1 := congrFun hm (.inl (v,!b))
    rw [← orig]
    unfold on
    rw [sum_filter]
    exact sum_congr rfl (fun e _ => (by decide : ∀ x : ZMod 2, (if x = 1 then x else 0) = x) _)
  exact pin b

lemma flip_ne (hV : 2 ≤ Fintype.card V) (hm : matrix I r p A B = rhs r) : flip B A ≠ A := by
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r} : Finset V).card < (univ : Finset V).card by simp; omega)
  have h1 : (∑ e ∈ atColor I A v true, B e) = 1 :=
    congrFun hm (.inl (⟨v,by simpa using hv⟩,true))
  intro he
  have h0 : ∀ e, B e = 0 := by
    intro e
    apply (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0)
    intro hh
    have hne := congrFun he e
    cases ha : A e <;> simp [flip,hh,ha] at hne
  simp [h0] at h1

lemma two_add (a : ZMod 2) : a+a=0 := (by decide : ∀ x : ZMod 2, x+x=0) a

lemma mat_sum (I : V → Finset E) (r : V) (p : Bool → E) (A : E → Bool)
    (B C : E → ZMod 2) :
    matrix I r p A (B+C) = matrix I r p A B + matrix I r p A C := by
  funext i
  rcases i with ⟨v,b⟩|b
  · simp [matrix,sum_add_distrib]
  rfl

open scoped Classical in
lemma fiber (hcard : Fintype.card E = 2 * Fintype.card V) (I : V → Finset E)
    (r : V) (p : Bool → E) (A : E → Bool) :
    (∑ B : E → ZMod 2, if matrix I r p A B = rhs r then (1 : ZMod 2) else 0) =
    if Function.Injective (matrix I r p A) then 1 else 0 := by
  classical
  let M := matrix I r p A
  by_cases h : Function.Injective M
  · have hc : Fintype.card (E → ZMod 2) = Fintype.card (Index r → ZMod 2) := by
      have h1 := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨r⟩)
      have h2 : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
        simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun v : V => v = r)
      rw [Fintype.card_fun,Fintype.card_fun]
      congr 1
      simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,h2]
      omega
    obtain ⟨B,hB⟩ := ((Fintype.bijective_iff_injective_and_card M).mpr ⟨h,hc⟩).2 (rhs r)
    rw [if_pos h,sum_eq_single_of_mem B (mem_univ _),if_pos hB]
    intro C _ hn
    exact if_neg (fun e => hn (h (e.trans hB.symm)))
  rw [if_neg h]
  unfold Function.Injective at h
  push Not at h
  obtain ⟨C,D,hCD,hne⟩ := h
  let w := C+D
  have hw : M w = 0 := by
    unfold w M
    change matrix I r p A C = matrix I r p A D at hCD
    rw [mat_sum,hCD]
    exact funext (fun _ => two_add _)
  have hw0 : w ≠ 0 := by
    intro e
    have : D+D = 0 := funext (fun _ => two_add _)
    exact hne (add_right_cancel (e.trans this.symm))
  apply sum_involution (fun B _ => B+w)
  · intro B hB
    have he : matrix I r p A (B+w) = M B := by rw [mat_sum]; change M B + M w = M B; rw [hw,add_zero]
    rw [he]
    exact two_add _
  · intro B _ _
    exact fun e => hw0 (add_left_cancel (e.trans (add_zero B).symm))
  · exact fun _ _ => mem_univ _
  intro B _
  rw [add_assoc,show w+w = 0 from funext (fun _ => two_add _),add_zero]

end OP3440.Shade

open Finset OP3440.Shade in
open scoped Classical in
theorem op3440_pinned_tour_parity {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (hV : 2 ≤ Fintype.card V)
    (hc : Fintype.card E = 2 * Fintype.card V)
    (I : V → Finset E) (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (r : V) (p : Bool → E) (hp : ∀ b, p b ∈ I r) :
    (∑ A : E → Bool, if OP3440.Shade.pair I r p A then (1 : ZMod 2) else 0) = 0 := by
  classical
  let F (A : E → Bool) (B : E → ZMod 2) : ZMod 2 :=
    if balanced I p A ∧ matrix I r p A B = rhs r then 1 else 0
  have byA (A : E → Bool) : (if OP3440.Shade.pair I r p A then (1 : ZMod 2) else 0) =
      ∑ B, F A B := by
    by_cases h : balanced I p A
    · simp only [OP3440.Shade.pair,h,true_and,F,fiber hc]
    simp [OP3440.Shade.pair,h,F]
  simp_rw [byA]
  rw [sum_comm]
  apply sum_eq_zero
  intro B _
  have inv (A : E → Bool) : F (flip B A) B = F A B := by
    have e : (balanced I p (flip B A) ∧ matrix I r p (flip B A) B = rhs r) ↔
        (balanced I p A ∧ matrix I r p A B = rhs r) := by
      constructor
      · intro ht
        simpa only [flip_twice] using swapped hI hp ht.1 ht.2
      exact fun ht => swapped hI hp ht.1 ht.2
    simp only [F,e]
  apply sum_involution (fun A _ => flip B A)
  · intro A _
    rw [inv]; exact two_add _
  · intro A _ hn
    by_cases he : balanced I p A ∧ matrix I r p A B = rhs r
    · exact flip_ne hV he.2
    exact (hn (if_neg he)).elim
  · exact fun _ _ => mem_univ _
  exact fun _ _ => flip_twice _ _
