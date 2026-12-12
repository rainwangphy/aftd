import AFTD.Prelude
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuDyadicLift
import AFTD.Kb.Tcs.LuTransfer

/-!
# lu_length_sixteen

Topic: graphs   Node: 849b0d5ac89a

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Over a field of characteristic different from two, given a parameter t avoiding the ten polynomial zeros specified by LUJac.Regular, there is a signed monomial witness of length 16. Its nonzero increments have polynomial transfer diagonal entries congruent modulo X^16.
-/

namespace LUJac
variable {F : Type} [Field F]

def Regular (t : F) : Prop :=
  t ≠ 0 ∧
  t-1 ≠ 0 ∧
  t+1 ≠ 0 ∧
  t^2+1 ≠ 0 ∧
  t^2-2*t-1 ≠ 0 ∧
  t^2+2*t-1 ≠ 0 ∧
  t^4-4*t^3-6*t^2-4*t+1 ≠ 0 ∧
  t^4+4*t^3-6*t^2+4*t+1 ≠ 0 ∧
  t^6+11*t^4-8*t^3-5*t^2+8*t+1 ≠ 0 ∧
  t^6+8*t^5-5*t^4-8*t^3+11*t^2+1 ≠ 0

end LUJac

theorem lu_length_sixteen {F : Type} [Field F] (h2 : (2:F) ≠ 0) (t : F) (ht : LUJac.Regular t) :
    ∃ w : List F, w.length = 16 ∧ (∀ a ∈ w, a ≠ 0) ∧
      Polynomial.X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1 := by
  obtain ⟨ht,ha,hb,hc,hd,he,hf,hg,hy,hz⟩ := ht
  let a : F := t-1
  change a ≠ 0 at ha
  let b : F := t+1
  change b ≠ 0 at hb
  let c : F := t^2+1
  change c ≠ 0 at hc
  let d : F := t^2-2*t-1
  change d ≠ 0 at hd
  let e : F := t^2+2*t-1
  change e ≠ 0 at he
  let f : F := t^4-4*t^3-6*t^2-4*t+1
  change f ≠ 0 at hf
  let g : F := t^4+4*t^3-6*t^2+4*t+1
  change g ≠ 0 at hg
  let y : F := t^6+11*t^4-8*t^3-5*t^2+8*t+1
  change y ≠ 0 at hy
  let z : F := t^6+8*t^5-5*t^4-8*t^3+11*t^2+1
  change z ≠ 0 at hz
  have h0 : LUJac.Valid [-(t/(a*b)),t/(a*b)] := by
    simpa using LUJac.base (show -(t/(a*b)) ≠ 0 from neg_ne_zero.mpr (div_ne_zero ht (mul_ne_zero ha hb)))
  let r10 : F := -1/a
  let s10 : F := t/a
  have e10 : r10 + s10 = 1 := by
    unfold r10 s10
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r11 : F := 1/b
  let s11 : F := t/b
  have e11 : r11 + s11 = 1 := by
    unfold r11 s11
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  have h1 : LUJac.Valid [-r10,r11,s11,-s10] := by
    apply lu_dyadic_lift (r := r10) _ h0
    have m0 : -(t/(a*b)) = r10*s11 := by
      dsimp only [r10,s11]
      field_simp
    have m1 : t/(a*b) = r11*s10 := by
      dsimp only [r11,s10]
      field_simp
    change LUJac.Chain r10 r10 [-(t/(a*b)),t/(a*b)] _
    rw [m0,m1]
    exact .step e11 e10 (.nil _)
  let r20 : F := 2*a/e
  let s20 : F := c/e
  have e20 : r20 + s20 = 1 := by
    unfold r20 s20
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r21 : F := d/(2*a*b)
  let s21 : F := e/(2*a*b)
  have e21 : r21 + s21 = 1 := by
    unfold r21 s21
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r22 : F := -c/d
  let s22 : F := 2*t*a/d
  have e22 : r22 + s22 = 1 := by
    unfold r22 s22
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r23 : F := e/(a*c)
  let s23 : F := t*d/(a*c)
  have e23 : r23 + s23 = 1 := by
    unfold r23 s23
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  have h2 : LUJac.Valid [-r20,r21,s21,-s22,-r22,r23,s23,-s20] := by
    apply lu_dyadic_lift (r := r20) _ (LUJac.rotate h1)
    have m0 : r11 = r20*s21 := by
      dsimp only [r11,r20,s21]
      field_simp
    have m1 : s11 = r21*s22 := by
      dsimp only [s11,r21,s22]
      field_simp
    have m2 : -s10 = r22*s23 := by
      dsimp only [s10,r22,s23]
      field_simp
    have m3 : -r10 = r23*s20 := by
      dsimp only [r10,r23,s20]
      field_simp
    change LUJac.Chain r20 r20 [r11,s11,-s10,-r10] _
    rw [m0,m1,m2,m3]
    exact .step e21 e22 (.step e23 e20 (.nil _))
  let r30 : F := f/(2*t*b*d)
  let s30 : F := c*e/(2*t*b*d)
  have e30 : r30 + s30 = 1 := by
    unfold r30 s30
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r31 : F := -(e^2)/(a*f)
  let s31 : F := t*d^2/(a*f)
  have e31 : r31 + s31 = 1 := by
    unfold r31 s31
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r32 : F := c*d/(2*b*e)
  let s32 : F := -f/(2*b*e)
  have e32 : r32 + s32 = 1 := by
    unfold r32 s32
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r33 : F := y/(c*d^2)
  let s33 : F := -4*t*a*b*e/(c*d^2)
  have e33 : r33 + s33 = 1 := by
    unfold r33 s33
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r34 : F := 2*b*g/y
  let s34 : F := c^2*d/y
  have e34 : r34 + s34 = 1 := by
    unfold r34 s34
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r35 : F := d*z/(2*a*b*c*g)
  let s35 : F := e*y/(2*a*b*c*g)
  have e35 : r35 + s35 = 1 := by
    unfold r35 s35
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r36 : F := -(c^2)*e/z
  let s36 : F := 2*t*b*g/z
  have e36 : r36 + s36 = 1 := by
    unfold r36 s36
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  let r37 : F := -4*t*a*b*d/(c*e^2)
  let s37 : F := z/(c*e^2)
  have e37 : r37 + s37 = 1 := by
    unfold r37 s37
    field_simp
    dsimp only [a,b,c,d,e,f,g,y,z]
    ring
  have h3 : LUJac.Valid [-r30,r31,s31,-s32,-r32,r33,s33,-s34,-r34,r35,s35,-s36,-r36,r37,s37,-s30] := by
    apply lu_dyadic_lift (r := r30) _ (LUJac.rotate h2)
    have m0 : r21 = r30*s31 := by
      dsimp only [r21,r30,s31]
      field_simp
    have m1 : s21 = r31*s32 := by
      dsimp only [s21,r31,s32]
      field_simp
    have m2 : -s22 = r32*s33 := by
      dsimp only [s22,r32,s33]
      field_simp; ring
    have m3 : -r22 = r33*s34 := by
      dsimp only [r22,r33,s34]
      field_simp
    have m4 : r23 = r34*s35 := by
      dsimp only [r23,r34,s35]
      field_simp
    have m5 : s23 = r35*s36 := by
      dsimp only [s23,r35,s36]
      field_simp
    have m6 : -s20 = r36*s37 := by
      dsimp only [s20,r36,s37]
      field_simp
    have m7 : -r20 = r37*s30 := by
      dsimp only [r20,r37,s30]
      field_simp; ring
    change LUJac.Chain r30 r30 [r21,s21,-s22,-r22,r23,s23,-s20,-r20] _
    rw [m0,m1,m2,m3,m4,m5,m6,m7]
    exact .step e31 e32 (.step e33 e34 (.step e35 e36 (.step e37 e30 (.nil _))))
  exact lu_weighted_word _ h3 (Nat.zero_lt_succ 15) ⟨8,rfl⟩
