import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalTwoCoordinateTest

/-!
# schur_toroidal_finite_frames

Topic: quantum   Node: 5c7d73104161

Provenance: helper lemma. Helper for OP-3980, proposed here. Compare arXiv:2003.14405, §5 on toroidal correlation matrices.

For every r at least one there is a frame with r input coordinates and r−1 additional linear tests. Anchoring one coordinate at one leaves finitely many phase inputs whose outputs also have unit modulus. One can select (r−1)²+1 independent complex projector entry functions including each input against the anchor.
-/

open Complex Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace SC2303
noncomputable section
structure Frame (I K J : Type) where
  base : I
  test : (I → ℂ) →ₗ[ℂ] (K → ℂ)
  entry : J → I × I
  sel : I → J
  link : ∀ i, entry (sel i) = (i,base)

namespace Frame
variable {I K J : Type}

def points (F : Frame I K J) := {x : I → ℂ |
  x F.base = 1 ∧ (∀ i, ‖x i‖ = 1) ∧ ∀ k, ‖F.test x k‖ = 1}

def feature (F : Frame I K J) (j : J) (x : F.points) : ℂ :=
  x.val (F.entry j).1 * conj (x.val (F.entry j).2)

def Valid (F : Frame I K J) : Prop := F.points.Finite ∧ LinearIndependent ℂ F.feature

theorem inj (F : Frame I K J) : Function.Injective F.sel := by
  intro i l h
  have e := congrArg F.entry h
  simpa only [F.link,Prod.mk.injEq,and_true] using e

theorem coord (F : Frame I K J) (i) (x : F.points) : F.feature (F.sel i) x = x.val i := by
  simp [feature,F.link,x.property.1]

theorem sep (F : Frame I K J) [Fintype I] (hF : F.Valid) (p : I → ℂ)
    (hp : ∀ x : F.points, ∑ i,p i * x.val i = 0) : ∀ i,p i=0 := by
  apply Fintype.linearIndependent_iff.mp (hF.2.comp F.sel F.inj) p
  funext x
  simpa only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,coord,smul_eq_mul,Pi.zero_apply] using hp x

theorem sepConj (F : Frame I K J) [Fintype I] (hF : F.Valid) (p : I → ℂ)
    (hp : ∀ x : F.points, ∑ i,p i * conj (x.val i) = 0) : ∀ i,p i=0 := by
  have m := F.sep hF (fun i => conj (p i)) (fun x => by
    simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero] using congrArg (starRingEnd ℂ) (hp x))
  intro i
  simpa using m i

def two (F : Frame I K J) (a b c : ℂ) :
    Frame (I ⊕ Bool) (K ⊕ Bool) (J ⊕ I ⊕ I ⊕ I ⊕ I) where
  base := Sum.inl F.base
  test := {
    toFun := fun z => Sum.elim (F.test (fun i => z (.inl i))) (fun l =>
      if l then a*(z (.inl F.base)+b*z (.inr false)+c*z (.inr true))
      else a*(z (.inl F.base)+z (.inr false)+z (.inr true)))
    map_add' := by
      intro x y; funext l; cases l with
      | inl l => exact congrFun (F.test.map_add (fun i => x (.inl i)) (fun i => y (.inl i))) l
      | inr l => cases l <;> simp <;> ring
    map_smul' := by
      intro z x; funext l; cases l with
      | inl l => exact congrFun (F.test.map_smul z (fun i => x (.inl i))) l
      | inr l => cases l <;> simp <;> ring }
  entry := Sum.elim (fun j => (.inl (F.entry j).1,.inl (F.entry j).2))
    (Sum.elim (fun i => (.inr false,.inl i))
     (Sum.elim (fun i => (.inl i,.inr false))
      (Sum.elim (fun i => (.inr true,.inl i)) (fun i => (.inl i,.inr true)))))
  sel := Sum.elim (fun i => .inl (F.sel i)) (fun l =>
    if l then .inr (.inr (.inr (.inl F.base))) else .inr (.inl F.base))
  link := by
    rintro (i|(_|_)) <;> simp [F.link]

def join (x : I → ℂ) (u v : ℂ) : I ⊕ Bool → ℂ :=
  Sum.elim x fun l => if l then v else u

def pairP (a b c u v : ℂ) := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
  ‖a*(1+u+v)‖ = 1 ∧ ‖a*(1+b*u+c*v)‖ = 1

theorem two_iff (F : Frame I K J) (a b c : ℂ) (x : I → ℂ) (u v : ℂ) :
    join x u v ∈ (F.two a b c).points ↔ x ∈ F.points ∧ pairP a b c u v := by
  change x F.base = 1 ∧ _ ∧ _ ↔ (x F.base = 1 ∧ _ ∧ _) ∧ _
  by_cases e : x F.base = 1
  · simp [two,join,pairP,Sum.forall,Bool.forall_bool,e,and_assoc,and_comm,and_left_comm]
  · simp [e]

theorem two_valid (F : Frame I K J) [Fintype I] [Fintype J] (hF : F.Valid) :
    ∃ a b c : ℂ, (F.two a b c).Valid := by
  obtain ⟨a,b,c,hfin,hs⟩ := schur_toroidal_two_coordinate_test
  refine ⟨a,b,c,?_,?_⟩
  · apply ((hF.1.prod hfin).image (fun p => join p.1 p.2.1 p.2.2)).subset
    intro z hz
    have zdef : join (fun i => z (.inl i)) (z (.inr false)) (z (.inr true)) = z := by
      funext i; rcases i with i|(_|_) <;> rfl
    refine ⟨(fun i => z (.inl i),z (.inr false),z (.inr true)),?_,zdef⟩
    exact (F.two_iff _ _ _ _ _ _).mp (zdef.symm ▸ hz)
  apply Fintype.linearIndependent_iff.mpr
  intro p hp
  let A (j : J) := p (.inl j)
  let B (i : I) := p (.inr (.inl i))
  let C (i : I) := p (.inr (.inr (.inl i)))
  let D (i : I) := p (.inr (.inr (.inr (.inl i))))
  let E (i : I) := p (.inr (.inr (.inr (.inr i))))
  have split (x : F.points) :
      (∑ j,A j * F.feature j x) = 0 ∧
      (∑ i,B i * conj (x.val i)) = 0 ∧ (∑ i,C i * x.val i) = 0 ∧
      (∑ i,D i * conj (x.val i)) = 0 ∧ (∑ i,E i * x.val i) = 0 := by
    apply hs
    intro u v h
    let z : (F.two a b c).points := ⟨join x.val u v,
      (F.two_iff _ _ _ _ _ _).mpr ⟨x.property,h⟩⟩
    have e := congrFun hp z
    simp only [Fintype.sum_sum_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
    change (∑ j,A j * F.feature j x) +
      ((∑ i,B i * (u * conj (x.val i))) + ((∑ i,C i * (x.val i * conj u)) +
      ((∑ i,D i * (v * conj (x.val i))) + (∑ i,E i * (x.val i * conj v))))) = 0 at e
    rw [← e]
    simp only [sum_mul,mul_assoc,mul_comm u (conj _),mul_comm v (conj _)]
    ring
  have ra : ∀ j,A j = 0 := by
    apply Fintype.linearIndependent_iff.mp hF.2
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact (split x).1
  have rb := F.sepConj hF B fun x => (split x).2.1
  have rc := F.sep hF C fun x => (split x).2.2.1
  have rd := F.sepConj hF D fun x => (split x).2.2.2.1
  have re := F.sep hF E fun x => (split x).2.2.2.2
  rintro (j|i|i|i|i)
  · exact ra j
  · exact rb i
  · exact rc i
  · exact rd i
  · exact re i

end Frame
end
end SC2303

open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1900000
namespace SC2303
noncomputable section

def oneFrame : Frame Unit Empty Unit where
  base := ()
  test := 0
  entry _ := ((),())
  sel := id
  link := by intro i; rfl

theorem one_valid : oneFrame.Valid := by
  let x : Unit → ℂ := fun _ => 1
  have hx : x ∈ oneFrame.points := ⟨rfl,fun _ => norm_one,fun i => Empty.elim i⟩
  constructor
  · apply (Set.finite_singleton x).subset
    intro z hz
    exact show z = x by funext i; cases i; exact hz.1
  apply Fintype.linearIndependent_iff.mpr
  intro p hp i
  have e := congrFun hp ⟨x,hx⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
  cases i
  simpa [Frame.feature,oneFrame,x] using e

def binFrame (k : ℂ) : Frame Bool Unit Bool where
  base := false
  test := {
    toFun := fun z _ => k*(z false+z true)
    map_add' := by intro x y; funext; simp; ring
    map_smul' := by intro x y; funext; simp; ring }
  entry i := (i,false)
  sel := id
  link _ := rfl

theorem binary_valid : ∃ k, (binFrame k).Valid := by
  obtain ⟨k,h⟩ := scale 2 (by decide)
  let X (a : ℂ) (b : Bool) := if b then a else 1
  have hii := Complex.I_mul_I
  have key (z : Bool → ℂ) : z ∈ (binFrame k).points ↔ z = X Complex.I ∨ z = X (-Complex.I) := by
    constructor
    · rintro ⟨e,u,v⟩
      change z false = 1 at e
      have t : ‖k*(z false+z true)‖ = 1 := v ()
      rw [e,h,map_add,map_one] at t
      norm_num only [Nat.cast_ofNat] at t
      have p := (phase _).mp (u true)
      have P : (z true - Complex.I)*(z true + Complex.I) = 0 := by
        linear_combination z true * t - (1 + z true) * p - hii
      rcases mul_eq_zero.mp P with eq|eq
      · left; funext i; cases i
        · exact e
        · exact sub_eq_zero.mp eq
      · right; funext i; cases i
        · exact e
        · exact eq_neg_of_add_eq_zero_left eq
    · rintro (rfl|rfl)
      · refine ⟨rfl,fun i => by cases i <;> simp [X],fun _ => ?_⟩
        change ‖k*(1+Complex.I)‖ = 1
        rw [h,map_add,map_one,Complex.conj_I]
        norm_num only [Nat.cast_ofNat]
        linear_combination -hii
      · refine ⟨rfl,fun i => by cases i <;> simp [X],fun _ => ?_⟩
        change ‖k*(1+ -Complex.I)‖ = 1
        rw [h,map_add,map_one,map_neg,Complex.conj_I]
        norm_num only [Nat.cast_ofNat]
        linear_combination -hii
  refine ⟨k,?_,?_⟩
  · apply (Set.finite_singleton (X (-Complex.I)) |>.insert (X Complex.I)).subset
    intro z hz
    exact (key z).mp hz
  apply Fintype.linearIndependent_iff.mpr
  intro p hp
  have a := congrFun hp ⟨_,(key _).mpr (Or.inl rfl)⟩
  have b := congrFun hp ⟨_,(key _).mpr (Or.inr rfl)⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at a b
  simp [Frame.feature,binFrame,X] at a b
  intro i
  cases i
  · linear_combination (a+b)/2
  · apply (mul_eq_zero.mp (show p true * Complex.I = 0 by linear_combination (a-b)/2)).resolve_right
    exact Complex.I_ne_zero

def Available (r : ℕ) : Prop := ∃ I K J : Type, Finite I ∧ Finite K ∧ Finite J ∧
  Nat.card I = r ∧ Nat.card K + 1 = r ∧ Nat.card J = (r-1)^2 + 1 ∧
  ∃ F : Frame I K J, F.Valid

end
end SC2303

open SC2303 in

theorem schur_toroidal_finite_frames (r : ℕ) (hr : 1 ≤ r) : Available r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _|_|_|n
    · omega
    · exact ⟨Unit,Empty,Unit,inferInstance,inferInstance,inferInstance,by simp,by simp,by simp,
        oneFrame,one_valid⟩
    · obtain ⟨k,hk⟩ := binary_valid
      exact ⟨Bool,Unit,Bool,inferInstance,inferInstance,inferInstance,by simp,by simp,by norm_num,
        binFrame k,hk⟩
    obtain ⟨I,K,J,i,k,j,ci,ck,cj,F,hF⟩ := ih (n+1) (by omega) (by omega)
    letI := Fintype.ofFinite I
    letI := Fintype.ofFinite K
    letI := Fintype.ofFinite J
    obtain ⟨a,b,c,h⟩ := F.two_valid hF
    refine ⟨I ⊕ Bool,K ⊕ Bool,J ⊕ I ⊕ I ⊕ I ⊕ I,inferInstance,inferInstance,inferInstance,
      ?_,?_,?_,F.two a b c,h⟩
    · simp only [Nat.card_sum,ci,show Nat.card Bool = 2 by simp]
    · simp only [Nat.card_sum,show Nat.card Bool = 2 by simp]; omega
    · simp only [Nat.card_sum,ci,cj]
      rw [show n+1+1+1-1=n+2 by omega,show n+1-1=n by omega]
      ring
