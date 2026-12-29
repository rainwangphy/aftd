import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSpineJetInjective
import AFTD.Kb.Tcs.BonsaiSpineGroupExpansion
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound

/-!
# bonsai_spine_jet_transfer

Topic: combinatorics   Node: 667a4a3512c8

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3381. Step toward bonsai_spine_defect_recognition in the bounded path defect argument.

Use integral polynomials in ε over the ring of integral polynomials in y. Write H₀ for evaluation at ε=0. Let S be a nondecreasing natural sequence with strict final increment at h, and w₀=y. For 0≤j<h suppose (F_j)₀=(G_j)₀=1 and F_j−G_j=ε^k E_j. Suppose each (E_j)₀ has y degree at most S(j+1)−S(j), vanishes at y=1, and at least one of them is nonzero. Write pref_F(i) for the product of F_j over 0≤j<i, likewise for G. Then the sum over 1≤i≤h of w^i (y(1+ε))^S(i) times (pref_F(i)−pref_G(i)) times the product of F_j G_j for i≤j<h, with each summand at i<h multiplied also by 1−w, is ε^k times a polynomial with nonzero value at ε=0.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiMatching
open Finset Polynomial BonsaiLeaf BonsaiLong BonsaiGaps
noncomputable section
set_option maxHeartbeats 1100000
variable {n k : ℕ} {A B : Fin n → Fin n → Prop} {p q : List (Finset (Fin n))}

def e : Plane := C X - 1

def rel (k a b : ℕ) (f g : Plane) : Prop :=
  e^k ∣ blank b * f - blank a * g

variable {a b c d : ℕ} {f g h i : Plane}

lemma rel.same (k a b : ℕ) : rel k a b (blank a) (blank b) := by
  unfold rel
  rw [mul_comm,sub_self]
  exact dvd_zero _

lemma rel.scale (p : rel k a b f g) (t : Plane) : rel k a b (t * f) (t * g) := by
  unfold rel
  rw [show blank b * (t * f) - blank a * (t * g) = t * (blank b * f - blank a * g) by ring]
  exact dvd_mul_of_dvd_right p _

lemma rel.add (p : rel k a b f g) (q : rel k a b h i) : rel k a b (f+h) (g+i) := by
  unfold rel
  rw [show blank b * (f+h) - blank a * (g+i) =
      blank b * f - blank a * g + (blank b * h - blank a * i) by ring]
  exact dvd_add p q

lemma rel.gap (p : rel k a b f g) : rel k a b (blank a-f) (blank b-g) := by
  unfold rel
  rw [show blank b*(blank a-f)-blank a*(blank b-g) = -(blank b*f-blank a*g) by ring]
  exact dvd_neg.mpr p

lemma plus (a b : ℕ) : blank (a+b) = blank a * blank b := by
  simp only [blank,pow_add,map_mul]

lemma rel.mul (p : rel k a b f g) (q : rel k c d h i) : rel k (a+c) (b+d) (f*h) (g*i) := by
  unfold rel
  rw [plus,plus,show blank b * blank d * (f*h) - blank a * blank c * (g*i) =
    blank d * h * (blank b*f-blank a*g) + blank a * g * (blank d*h-blank c*i) by ring]
  exact dvd_add (dvd_mul_of_dvd_right p _) (dvd_mul_of_dvd_right q _)

lemma rel.cross (p : rel k a b f g) (q : rel k a b h i) : e^k ∣ f*i-g*h := by
  have unit : IsCoprime e (C X : Plane) := by
    exact ⟨-1,1,by unfold e; ring⟩
  have cop : IsCoprime (e^k) (blank b) := by
    rw [blank,map_pow]
    exact unit.pow
  apply cop.dvd_of_dvd_mul_left
  rw [show blank b * (f*i-g*h) = i * (blank b*f-blank a*g) - g * (blank b*h-blank a*i) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right p _) (dvd_mul_of_dvd_right q _)

def closing (A : Fin n → Fin n → Prop) : List (Finset (Fin n)) → Plane
  | [] => 0
  | G::l => X * (form A G * closing A l +
      (blank G.card - form A G) * blank (width l))

lemma bornInner (A : Fin n → Fin n → Prop) (p : List (Finset (Fin n))) :
    born A p = e * closing A p := by
  induction p with
  | nil => simp [born,closing]
  | cons G l ih =>
    have r : residue (width l) = e * blank (width l) := by simp [residue,e,blank]
    rw [born,closing,ih,r]
    ring

lemma transfer (matchSides : List.Forall₂ (fun U V : Finset (Fin n) => rel k U.card V.card (form A U) (form B V)) p q) :
    rel k (sizeL p) (sizeL q) (mulL A p) (mulL B q) ∧
    rel k (sizeL p) (sizeL q) (BonsaiGaps.left A p) (BonsaiGaps.left B q) ∧
    rel k (sizeL p) (sizeL q) (closing A p) (closing B q) := by
  induction matchSides with
  | nil => simp [rel,mulL,left,closing,sizeL]
  | @cons F G p q fg tail ih =>
    obtain ⟨m,l,r⟩ := ih
    have f : rel k F.card G.card (form A F) (form B G) := fg
    have s := rel.same k F.card G.card
    have t : rel k (sizeL p) (sizeL q) (blank (width p)) (blank (width q)) := by
      have len : p.length = q.length := List.Forall₂.length_eq tail
      rw [width,width,plus,plus,len]
      exact (rel.same _ _ _).scale _
    have mul (A : Fin n → Fin n → Prop) (G : Finset (Fin n)) (p : List (Finset (Fin n))) :
        mulL A (G::p) = X * form A G * mulL A p := rfl
    rw [mul,mul,BonsaiGaps.left,BonsaiGaps.left,closing,closing]
    exact ⟨(f.scale X).mul m, ((f.gap.scale X).mul m).add (s.mul l),
      ((f.mul r).add (f.gap.mul t)).scale X⟩

end
end BonsaiMatching

open Finset Polynomial BonsaiLeaf BonsaiLong BonsaiGaps BonsaiMatching in
theorem bonsai_spine_side_congruence {n k : ℕ} {A B : Fin n → Fin n → Prop}
    (p q : List (Finset (Fin n)))
    (agree : List.Forall₂ (fun U V : Finset (Fin n) =>
      (C X - 1 : Plane)^k ∣ blank V.card * form A U - blank U.card * form B V) p q) :
    ((C X - 1 : Plane)^k ∣
        BonsaiGaps.left A p * mulL B q - BonsaiGaps.left B q * mulL A p) ∧
    ((C X - 1 : Plane)^(k+1) ∣
        born A p * mulL B q - born B q * mulL A p) := by
  obtain ⟨m,l,r⟩ := transfer (k:=k) (A:=A) (B:=B) (p:=p) (q:=q) agree
  refine ⟨l.cross m,?_⟩
  change e^(k+1) ∣ _
  rw [bornInner,bornInner,pow_succ',mul_assoc,mul_assoc,←mul_sub]
  exact mul_dvd_mul (dvd_refl _) (r.cross m)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiSideJet
open Finset Polynomial

/-- At the first possible mismatch, the smaller exponent would contribute
a unit coefficient after cancellation of the earlier summands. -/
lemma size_step {h r : ℕ} {S T : ℕ → ℕ} (sm : Monotone S) (tm : Monotone T)
    (eq : (∑ i ∈ Icc 1 h, (X : ℤ[X])^(i+S i) * (if i=h then 1 else 1-X)) =
          (∑ i ∈ Icc 1 h, (X : ℤ[X])^(i+T i) * (if i=h then 1 else 1-X)))
    (hr : r ∈ Icc 1 h) (earlier : ∀ i < r, i ∈ Icc 1 h → S i = T i) :
    T r ≤ S r := by
  by_contra! lt
  let f (U : ℕ → ℕ) (i : ℕ) : ℤ[X] := X^(i+U i) * (if i=h then 1 else 1-X)
  let d := r+S r
  have later (U : ℕ → ℕ) (i : ℕ) (hi : d < i + U i) : (f U i).coeff d = 0 := by
    unfold f
    rw [coeff_X_pow_mul',if_neg hi.not_ge]
  have first : (f S r).coeff d = 1 := by
    unfold f d
    rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
    split <;> simp
  have diff : (∑ i ∈ Icc 1 h, ((f S i).coeff d - (f T i).coeff d)) = 0 := by
    change (∑ i ∈ Icc 1 h, f S i) = ∑ i ∈ Icc 1 h, f T i at eq
    rw [sum_sub_distrib,←finsetSum_coeff,←finsetSum_coeff,eq,sub_self]
  rw [sum_eq_single_of_mem r hr] at diff
  · rw [first,later T r (by unfold d; omega),sub_zero] at diff
    exact one_ne_zero diff
  intro i hi ne
  rcases lt_or_gt_of_ne ne with e|e
  · simp only [f,earlier i e hi,sub_self]
  · have a := sm e.le
    have b := tm e.le
    rw [later S i (by unfold d; omega),later T i (by unfold d; omega),sub_self]

end BonsaiSideJet

open Finset Polynomial BonsaiSideJet in
theorem bonsai_spine_initial_sizes (h : ℕ) (S T : ℕ → ℕ)
    (sm : Monotone S) (tm : Monotone T)
    (eq : (∑ i ∈ Icc 1 h, (X : ℤ[X])^(i+S i) * (if i=h then 1 else 1-X)) =
          (∑ i ∈ Icc 1 h, (X : ℤ[X])^(i+T i) * (if i=h then 1 else 1-X))) :
    ∀ i ∈ Icc 1 h, S i = T i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    exact le_antisymm
      (size_step tm sm eq.symm hi (fun j e hj => (ih j e hj).symm))
      (size_step sm tm eq hi ih)

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiVariation
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1000000

abbrev Row := Polynomial ℤ
abbrev Series := Polynomial Row
def atZero : Series →+* Row := evalRingHom 0

def pref (F : ℕ → Series) (i : ℕ) : Series := ∏ j ∈ range i, F j

def front (L : ℕ → Row) (i : ℕ) : Row := ∑ j ∈ range i, L j

def weight (h : ℕ) (S : ℕ → ℕ) (w : Series) (i : ℕ) : Series :=
  w^i * (C X * (1 + X))^(S i) * (if i=h then 1 else 1-w)

def sideDiff (h : ℕ) (S : ℕ → ℕ) (w : Series) (F G : ℕ → Series) : Series :=
  ∑ i ∈ Icc 1 h, weight h S w i * (pref F i - pref G i) *
      ∏ j ∈ Ico i h, F j * G j

variable {h k : ℕ} {S : ℕ → ℕ} {w : Series} {F G E : ℕ → Series}

lemma zeroPref (one : ∀ j < h, atZero (F j) = 1) (i : ℕ) (hi : i ≤ h) :
    atZero (pref F i) = 1 := by
  rw [pref,map_prod]
  exact prod_eq_one fun j hj => one j ((mem_range.mp hj).trans_le hi)

lemma liftPref (f : ∀ j < h, atZero (F j) = 1) (g : ∀ j < h, atZero (G j) = 1)
    (diff : ∀ j < h, F j - G j = X^k * E j) (i : ℕ) (hi : i ≤ h) :
    ∃ q : Series, pref F i - pref G i = X^k * q ∧
        atZero q = front (fun j => atZero (E j)) i := by
  induction i with
  | zero =>
    refine ⟨0,?_⟩
    simp [pref,front]
  | succ i ih =>
    obtain ⟨q,b,z⟩ := ih (by omega)
    have di := diff i hi
    refine ⟨pref F i * E i + q * G i,?_,?_⟩
    · have e (P : ℕ → Series) : pref P (i+1) = pref P i * P i := prod_range_succ P i
      rw [e F,e G]
      calc
        _ = pref F i * (F i - G i) + (pref F i - pref G i) * G i := by ring
        _ = _ := by rw [b,di]; ring
    rw [map_add,map_mul,map_mul,zeroPref f i (by omega),z,g i hi,one_mul,mul_one,add_comm]
    exact (sum_range_succ _ i).symm

lemma zeroWeight (hw : atZero w = X) (i : ℕ) :
    atZero (weight h S w i) = X^(i+S i) * (if i=h then 1 else 1-X) := by
  have c : atZero (C X) = X := by simp [atZero]
  have x : atZero X = 0 := by simp [atZero]
  rw [weight,map_mul,map_mul,map_pow,map_pow,map_mul,map_add,map_one,c,x,hw,add_zero,mul_one,
    pow_add]
  split <;> simp [hw]

lemma noCancel (sm : Monotone S) (last : S (h-1) < S h)
    (bnd : ∀ j < h, (atZero (E j)).natDegree ≤ S (j+1) - S j)
    (van : ∀ j < h, (atZero (E j)).eval 1 = 0)
    (nz : ∃ j < h, atZero (E j) ≠ 0) :
    ∑ i ∈ Icc 1 h, X^(i+S i) * front (fun j => atZero (E j)) i *
        (if i=h then 1 else 1-X) ≠ 0 := by
  intro zero
  let K := front (fun j => atZero (E j))
  have increment (j : ℕ) : K (j+1) - K j = atZero (E j) := by
    simp [K,front,sum_range_succ]
  have v (i : ℕ) (mi : i ∈ Icc 1 h) : (K i).eval 1 = 0 := by
    change (evalRingHom (1:ℤ)) (K i) = 0
    unfold K front
    rw [map_sum]
    exact sum_eq_zero fun j hj => van j ((mem_range.mp hj).trans_le (mem_Icc.mp mi).2)
  have all := bonsai_spine_jet_injective h S K sm last
    (fun j hj => by rw [increment]; exact bnd j hj) v zero
  have every (i : ℕ) (hi : i ≤ h) : K i = 0 := by
    by_cases e : i=0
    · simp [e,K,front]
    exact all i (mem_Icc.mpr ⟨by omega,hi⟩)
  obtain ⟨j,hj,ne⟩ := nz
  exact ne (by rw [← increment,every _ hj,every _ hj.le,sub_zero])

end
end BonsaiVariation

open Polynomial Finset BonsaiVariation in
theorem bonsai_spine_jet_transfer {h k : ℕ} {S : ℕ → ℕ} {w : Series} {F G E : ℕ → Series}
    (sm : Monotone S) (last : S (h-1) < S h) (hw : atZero w = X)
    (f : ∀ j < h, atZero (F j) = 1) (g : ∀ j < h, atZero (G j) = 1)
    (diff : ∀ j < h, F j - G j = X^k * E j)
    (bnd : ∀ j < h, (atZero (E j)).natDegree ≤ S (j+1) - S j)
    (van : ∀ j < h, (atZero (E j)).eval 1 = 0)
    (nz : ∃ j < h, atZero (E j) ≠ 0) :
    ∃ q : Series, sideDiff h S w F G = X^k * q ∧ atZero q ≠ 0 := by
  classical
  have quot (i : ℕ) : ∃ q : Series, i ≤ h →
      pref F i - pref G i = X^k * q ∧ atZero q = front (fun j => atZero (E j)) i := by
    by_cases hi : i ≤ h
    · obtain ⟨q,hq⟩ := liftPref f g diff i hi
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun x => (hi x).elim⟩
  choose q hq using quot
  refine ⟨∑ i ∈ Icc 1 h, weight h S w i * q i * ∏ j ∈ Ico i h, F j * G j,?_,?_⟩
  · rw [sideDiff,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(hq i (mem_Icc.mp hi).2).1]
    ring
  rw [map_sum]
  refine ne_of_eq_of_ne ?_ (noCancel sm last bnd van nz)
  refine sum_congr rfl fun i hi => ?_
  have p : (∏ j ∈ Ico i h, atZero (F j * G j)) = 1 := by
    refine prod_eq_one fun j hj => ?_
    rw [map_mul,f j (mem_Ico.mp hj).2,g j (mem_Ico.mp hj).2,mul_one]
  rw [map_mul,map_mul,map_prod,p,mul_one,(hq i (mem_Icc.mp hi).2).2,zeroWeight hw]
  ring
