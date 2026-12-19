import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalFiniteFrames
import AFTD.Kb.Tcs.SchurToroidalOctagonTests
import AFTD.Kb.Tcs.SchurToroidalTwoCoordinateTest
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# schur_toroidal_polygon_extension

Topic: quantum   Node: 2b65e09916e3

Provenance: helper lemma. Helper for OP-3980, proposed here. Compare arXiv:2003.14405, §5 on toroidal correlation matrices.

Adjoining one central phase and a phase for each polygon test to a valid anchored frame yields another valid frame. Its independent entries include the old ones, both directions from all new coordinates to the old, one direction from each auxiliary phase to the central phase, and both directions between distinct auxiliary phases.
-/

open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2600000

namespace SC2303
noncomputable section

variable {I : Type} [Fintype I]

def form (B C : I → ℂ) (Q : I → I → ℂ) (y : I → ℂ) :=
  ∑ i, (B i*y i + C i*conj (y i) + ∑ j, Q i j*(y i*conj (y j)))

theorem swap_row (i : I) (y v : I → ℂ) (hv : ∀ j, j ≠ i → y j = v j)
    (p : I → ℂ) : (∑ j,p j*y j) - (∑ j,p j*v j) = p i*(y i - v i) := by
  rw [← sum_sub_distrib,Finset.sum_eq_single i,mul_sub]
  · intro j _ hj; rw [hv j hj,sub_self]
  · simp

theorem swap_form (i : I) (y v : I → ℂ) (hv : ∀ j, j ≠ i → y j = v j)
    (B C : I → ℂ) (Q : I → I → ℂ) (hq : Q i i = 0) :
    form B C Q y - form B C Q v =
      (B i + ∑ j,Q i j*conj (y j))*(y i-v i) +
      (C i + ∑ j,Q j i*y j)*(conj (y i)-conj (v i)) := by
  have hc (j) (hj : j ≠ i) : conj (y j) = conj (v j) := by rw [hv j hj]
  let f (x w : I → ℂ) := ∑ j,∑ k, Q j k*(x j*conj (w k))
  have a : f y y - f v y = (∑ j,Q i j*conj (y j))*(y i-v i) := by
    unfold f
    rw [← sum_sub_distrib,Finset.sum_eq_single i]
    · rw [← sum_sub_distrib,sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro j _ hj; rw [hv j hj,sub_self]
    · simp
  have d : f v y - f v v = (∑ j,Q j i*y j)*(conj (y i)-conj (v i)) := by
    unfold f
    rw [← sum_sub_distrib,sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib,Finset.sum_eq_single i]
    · by_cases h : j = i
      · subst j; simp [hq]
      rw [hv j h]; ring
    · intro k _ hk; rw [hv k hk,sub_self]
    · simp
  simp only [form,sum_add_distrib]
  unfold f at a d
  linear_combination swap_row i y v hv B + swap_row i _ _ hc C + a + d

theorem Polygon.separate (P : Polygon I) [Nonempty I]
    (A U V : ℂ) (B C D : I → ℂ) (Q : I → I → ℂ) (diag : ∀ i,Q i i = 0)
    (h : ∀ z ∈ P.corners, ∀ y, P.sol z y →
      A+U*z+V*conj z+form (fun i => B i+D i*conj z) C Q y = 0) :
    (A = 0 ∧ U = 0 ∧ V = 0) ∧ (∀ i,B i = 0 ∧ C i = 0 ∧ D i = 0) ∧
      ∀ i j,Q i j = 0 := by
  have one (i) (z) (hz : z ∈ P.corners) (hi : ‖P.shift z i‖ < 2) (y) (hy : P.sol z y) :
      (B i+D i*conj z + ∑ j,Q i j*conj (y j))*(z+P.c i) -
      (C i + ∑ j,Q j i*y j)*conj (z+P.c i) = 0 := by
    obtain ⟨v,hv,ne,d⟩ := P.vary z hz i hi y hy
    apply eliminate (P.pos i) (hy i) (hv i) ne
    rw [← swap_form i y v d (fun j => B j+D j*conj z) C Q (diag i)]
    exact sub_eq_zero.mpr (add_left_cancel ((h z hz y hy).trans (h z hz v hv).symm))
  have off (i j) : Q i j = 0 := by
    by_cases ne : i = j
    · subst j; exact diag i
    apply P.cross i j ne _ (Q j i)
    intro z hz
    obtain ⟨y,_,hy,_,_⟩ := P.many z hz.1
    obtain ⟨v,hv,n,d⟩ := P.vary z hz.1 j hz.2.2 y hy
    have a := one i z hz.1 hz.2.1 y hy
    have b := one i z hz.1 hz.2.1 v hv
    have fy := swap_row j y v d (fun k => Q k i)
    have fc := swap_row j (fun k => conj (y k)) (fun k => conj (v k))
      (fun k e => by rw [d k e]) (Q i)
    have e : (-(Q j i)*conj (z+P.c i))*(y j-v j) +
        (Q i j*(z+P.c i))*(conj (y j)-conj (v j)) = 0 := by
      linear_combination a - b - (z+P.c i)*fc + conj (z+P.c i)*fy
    have eq := eliminate (P.pos j) (hy j) (hv j) n e
    linear_combination -eq
  have single (i) : B i = 0 ∧ C i = 0 ∧ D i = 0 := by
    apply P.single i
    intro z hz
    obtain ⟨y,_,hy,_,_⟩ := P.many z hz.1
    simpa only [off,zero_mul,Finset.sum_const_zero,add_zero] using one i z hz.1 hz.2.1 y hy
  refine ⟨?_,single,off⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  apply P.three i i
  intro z hz
  obtain ⟨y,_,hy,_,_⟩ := P.many z hz.1
  simpa only [form,off,fun j => (single j).1,fun j => (single j).2.1,fun j => (single j).2.2,
    zero_mul,Finset.sum_const_zero,add_zero] using h z hz.1 y hy

end
end SC2303

open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace SC2303
noncomputable section

abbrev Edge (L : Type) := {p : L × L // p.1 ≠ p.2}
abbrev Entries (I J L : Type) := J ⊕ (Option L × I) ⊕ (Option L × I) ⊕ L ⊕ Edge L

namespace Polygon
variable {L I K J : Type} (P : Polygon L) (F : Frame I K J)

def grow : Frame (I ⊕ Option L) (K ⊕ L) (Entries I J L) where
  base := .inl F.base
  test := {
    toFun := fun x => Sum.elim (F.test (fun i => x (.inl i)))
      (fun l => x (.inr (some l)) + (P.s l:ℂ)*(x (.inr none)+P.c l*x (.inl F.base)))
    map_add' := by
      intro x y; funext i; cases i with
      | inl i => exact congrFun (F.test.map_add (fun i => x (.inl i)) (fun i => y (.inl i))) i
      | inr i => simp; ring
    map_smul' := by
      intro z x; funext i; cases i with
      | inl i => exact congrFun (F.test.map_smul z (fun i => x (.inl i))) i
      | inr i => simp; ring }
  entry := Sum.elim (fun j => (.inl (F.entry j).1,.inl (F.entry j).2))
    (Sum.elim (fun l => (.inr l.1,.inl l.2))
     (Sum.elim (fun l => (.inl l.2,.inr l.1))
      (Sum.elim (fun i => (.inr (some i),.inr none))
        (fun p => (.inr (some p.val.1),.inr (some p.val.2))))))
  sel := Sum.elim (fun i => .inl (F.sel i)) (fun l => .inr (.inl (l,F.base)))
  link := by rintro (i|l) <;> simp [F.link]

def glue (x : I → ℂ) (z : ℂ) (y : L → ℂ) : I ⊕ Option L → ℂ :=
  Sum.elim x (fun l => Option.elim l z y)

theorem accept (x : F.points) (z : ℂ) (hz : z ∈ P.corners) (y : L → ℂ) (hy : P.sol z y) :
    glue x.val z y ∈ (P.grow F).points := by
  refine ⟨x.property.1,?_,?_⟩
  · rintro (i|(_|l))
    · exact x.property.2.1 i
    · exact hz.1
    · exact (hy l).1
  rintro (k|l)
  · exact x.property.2.2 k
  change ‖y l+(P.s l:ℂ)*(z+P.c l*x.val F.base)‖ = 1
  rw [x.property.1,mul_one]
  exact (hy l).2

theorem finite [Fintype L] (v : F.Valid) : (P.grow F).points.Finite := by
  let H (z : ℂ) := Set.pi (Set.univ : Set L) (fun i => {y | chord (P.shift z i) y})
  have f : P.corners.Finite := P.fin
  have g (x : I → ℂ) (z) (hz : z ∈ P.corners) : (glue x z '' H z).Finite :=
    (Set.Finite.pi (fun i => chord_finite (P.nz z hz.1 i))).image _
  apply (v.1.biUnion (fun x _ => f.biUnion (g x))).subset
  intro u hu
  let x (i) := u (.inl i)
  let z := u (.inr none)
  let y (i) := u (.inr (some i))
  have b : x F.base = 1 := hu.1
  have hx : x ∈ F.points := ⟨b,fun i => hu.2.1 (.inl i),fun k => hu.2.2 (.inl k)⟩
  have sol (i) : chord (P.shift z i) (y i) := by
    refine ⟨hu.2.1 (.inr (some i)),?_⟩
    have e := hu.2.2 (.inr i)
    change ‖y i+(P.s i:ℂ)*(z+P.c i*x F.base)‖ = 1 at e
    rw [b,mul_one] at e
    exact e
  have ok : z ∈ P.corners := ⟨hu.2.1 (.inr none), fun i => diameter (sol i)⟩
  refine Set.mem_biUnion hx (Set.mem_biUnion ok ⟨y,fun i _ => sol i,?_⟩)
  funext i
  rcases i with i|(_|l) <;> rfl

theorem edges [Fintype I] [DecidableEq I] (w : Edge I → ℂ) (y : I → ℂ) :
    ∑ p, w p * (y p.val.1 * conj (y p.val.2)) =
    ∑ i, ∑ j,(if h : i ≠ j then w ⟨(i,j),h⟩ else 0) * (y i*conj (y j)) := by
  let f (p : I × I) := (if h : p.1 ≠ p.2 then w ⟨p,h⟩ else 0) * (y p.1*conj (y p.2))
  have a : (∑ p : Edge I, f p.val) = ∑ p : I × I, f p := by
    rw [← sum_subtype (univ.filter (fun p : I × I => p.1 ≠ p.2))
      (show ∀ p : I × I, p ∈ univ.filter (fun q => q.1 ≠ q.2) ↔ p.1 ≠ p.2 by simp) f]
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro p _ hp
    simp at hp
    simp [f,hp]
  rw [Fintype.sum_prod_type] at a
  exact (Finset.sum_congr rfl (fun p _ => by simp [f,p.property] :
    ∀ p : Edge I, p ∈ univ → w p * (y p.val.1 * conj (y p.val.2)) = f p.val)).trans a

end Polygon
end
end SC2303

open SC2303 in

theorem schur_toroidal_polygon_extension {L I K J : Type} [Fintype L] [Nonempty L]
    [Fintype I] [Fintype J] (P : Polygon L) (F : Frame I K J) (hF : F.Valid) :
    (P.grow F).Valid := by
  classical
  refine ⟨P.finite F hF,Fintype.linearIndependent_iff.mpr ?_⟩
  intro p hp
  let A (j : J) := p (.inl j)
  let B (l : Option L) (i : I) := p (.inr (.inl (l,i)))
  let C (l : Option L) (i : I) := p (.inr (.inr (.inl (l,i))))
  let D (l : L) := p (.inr (.inr (.inr (.inl l))))
  let R (l : Edge L) := p (.inr (.inr (.inr (.inr l))))
  let Q (i j : L) := if h : i ≠ j then R ⟨(i,j),h⟩ else 0
  let a (x : F.points) := ∑ j,A j*F.feature j x
  let b (x : F.points) (l) := ∑ i,B l i*conj (x.val i)
  let c (x : F.points) (l) := ∑ i,C l i*x.val i
  have rel (x : F.points) (z) (hz : z ∈ P.corners) (y) (hy : P.sol z y) :
      a x + b x none*z + c x none*conj z +
        form (fun i => b x (some i) + D i*conj z) (fun i => c x (some i)) Q y = 0 := by
    let w : (P.grow F).points := ⟨_,P.accept F x z hz y hy⟩
    have eq := congrFun hp w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fintype.sum_option] at eq
    change a x +
      (((∑ i,B none i*(z*conj (x.val i))) + ∑ l,∑ i,B (some l) i*(y l*conj (x.val i))) +
        (((∑ i,C none i*(x.val i*conj z)) + ∑ l,∑ i,C (some l) i*(x.val i*conj (y l))) +
        ((∑ i,D i*(y i*conj z)) + ∑ l,R l*(y l.val.1*conj (y l.val.2))))) = 0 at eq
    rw [Polygon.edges R y] at eq
    simp only [form,Q,add_mul,sum_add_distrib,b,c,sum_mul,
      show ∀ i, D i * conj z * y i = D i * (y i*conj z) by intro i; ring]
    simp only [mul_assoc,mul_comm z (conj _),show ∀ i j, y i * conj (x.val j) = conj (x.val j)*y i by intro i j; ring] at eq ⊢
    linear_combination eq
  have hz (x) := P.separate (a x) (b x none) (c x none)
    (fun i => b x (some i)) (fun i => c x (some i)) D Q (by intro i; simp [Q]) (rel x)
  have ha : ∀ j, A j = 0 := by
    apply Fintype.linearIndependent_iff.mp hF.2
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact (hz x).1.1
  have hb (l : Option L) : ∀ i,B l i = 0 := by
    apply F.sepConj hF
    intro x
    cases l with
    | none => exact (hz x).1.2.1
    | some i => exact ((hz x).2.1 i).1
  have hc (l : Option L) : ∀ i,C l i = 0 := by
    apply F.sep hF
    intro x
    cases l with
    | none => exact (hz x).1.2.2
    | some i => exact ((hz x).2.1 i).2.1
  have ex : Nonempty F.points := by
    by_contra! h
    exact hF.2.ne_zero (F.sel F.base) (by funext x; exact isEmptyElim x)
  obtain ⟨x⟩ := ex
  rintro (j|⟨l,i⟩|⟨l,i⟩|l|l)
  · exact ha j
  · exact hb l i
  · exact hc l i
  · exact ((hz x).2.1 l).2.2
  · have e := (hz x).2.2 l.val.1 l.val.2
    simpa only [Q,dif_pos l.property,R] using e
