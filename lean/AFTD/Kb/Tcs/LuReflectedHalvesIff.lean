import AFTD.Prelude
import AFTD.Kb.Tcs.LuPowerReflection
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_reflected_halves_iff

Topic: graphs   Node: 379a0fc2c563

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Matching coefficients and weighted Jacobi transfers. Experiments 65069.

For d≥2 over a finite field of odd characteristic, existence of a nonzero weight word with pure trace X^d is equivalent to intersection of the set of length d word-order products modulo X^d with its image under the involution A ↦ diag(−1,1) A J, where J has rows (1,−X),(0,−1). There is no extra length cost and no determinant prescription.
-/

set_option maxHeartbeats 4800000
set_option maxRecDepth 5200
namespace LUTight
open LUEnds Polynomial Matrix LUCurve LUHeads
noncomputable section
variable {F R : Type} [Field F] [CommRing R]
def flip (x : R) (A : Two R) : Two R :=
  !![-A 0 0,x*A 0 0+A 0 1; A 1 0,-x*A 1 0-A 1 1]

lemma backwards (x : R) (c : F →+* R) (w : List F) :
    prod x c w.reverse=rev x * (prod x c w).adjugate * rev x := by
  have sq : rev x * rev x=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rev,Matrix.mul_apply,Fin.sum_univ_two]
  have keep (a : R) : rev x * (gen x a).adjugate * rev x = gen x a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adjugate_fin_two,gen,rev,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  induction w with
  | nil => simp [prod,sq]
  | cons a w ih =>
    rw [List.reverse_cons,cat,prod,prod,mul_one,ih,prod,adjugate_mul_distrib]
    conv_lhs => rhs; rw [←keep]
    simp only [←mul_assoc]
    rw [mul_assoc _ (rev x) (rev x),sq,mul_one]

lemma twice (x a z : R) (P : Two R) (h : (gen x a * P * gen x z).trace=0) :
    gen x (2*z) * (rev x * P.adjugate * rev x) * gen x a =
      flip x (gen x (2*a) * P * gen x z) := by
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at h
  simp [gen] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flip,adjugate_fin_two,gen,rev,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,Matrix.mulVec,dotProduct] <;>
    first | ring1 | linear_combination 2*h | linear_combination -x*h | linear_combination h

lemma turn (x : R) (c : F →+* R) (a z : F) (w : List F)
    (h : (prod x c (a::(w++[z]))).trace=0) :
    prod x c (2*z::(w.reverse++[a])) = flip x (prod x c (2*a::(w++[z]))) := by
  simp only [prod,cat,mul_one,←mul_assoc,map_mul,map_ofNat] at h ⊢
  rw [backwards]
  exact twice _ _ _ _ h

lemma top {w : List F} (hw : w≠[]) :
    let n := w.length
    let A := prod X C w
    Low (A 0 0-X^n) (n-1) ∧ Low (A 0 1) n ∧ Low (A 1 0) n ∧
    Low (A 1 1) (n-1) ∧ Low (X*A 1 0-X^n) (n-1) := by
  have raise {p : F[X]} {n : ℕ} (h : Low p n) : Low (X*p) (n+1) :=
    (LUCover.mul_low (natDegree_X (R:=F)).le h).mono (by omega)
  have scale {p : F[X]} {n : ℕ} (h : Low p n) (a : F) : Low (C a*p) n :=
    (LUCover.mul_low (c:=0) (by simp) h).mono (by omega)
  induction w with
  | nil => exact (hw rfl).elim
  | cons a w ih =>
    by_cases e : w=[]
    · subst w
      simp [prod,gen,Low,coeff_C,coeff_one]
      <;> grind
    have hw' : 0<w.length := List.length_pos_iff.mpr e
    obtain ⟨hp,hq,hc,ht,_⟩ := ih e
    simp only [List.length_cons,prod,Nat.add_sub_cancel,Matrix.mul_apply,Fin.sum_univ_two]
    simp [gen,neg_mul,←sub_eq_add_neg]
    have a0 := (raise hp).mono (show w.length-1+1≤w.length by omega)
    rw [mul_sub,←pow_succ'] at a0
    refine ⟨?_,sub_low (raise hq) ((scale ht a).mono (by omega)),?_,hq,a0⟩
    · rw [sub_right_comm]
      exact sub_low a0 (scale hc a)
    · simpa using add_low (hp.mono (show w.length-1≤w.length+1 by omega))
        (low_of_deg (f:=(X:F[X])^w.length) (by simp : _ < w.length+1))

lemma inject {n : ℕ} {p q : F[X]} (hp : Low p n) (hq : Low q n)
    (e : AdjoinRoot.mk (X^n) p=AdjoinRoot.mk (X^n) q) : p=q := by
  apply sub_eq_zero.mp
  apply from_low (sub_low hp hq) (degree_X_pow n)
  rw [←AdjoinRoot.mk_eq_zero,map_sub,e,sub_self]

lemma determinant (w : List F) : (prod X C w).det = C w.prod := by
  induction w with
  | nil => simp [prod]
  | cons a w ih => rw [prod,det_mul,ih];simp [gen,det_fin_two]

lemma force {d : ℕ} (hd : 2≤d) {u v : List F} (hu : u.length=d) (hv : v.length=d)
    (e : word d v=flip (point F d) (word d u)) :
    let A := prod X C u
    A 0 0 + X*A 1 0 + 2*A 1 1=2*X^d := by
  let A := prod X C u
  let B := prod X C v
  let f : F[X] →+* Res F d := AdjoinRoot.mk _
  have nil : AdjoinRoot.mk ((X:F[X])^d) (X^d)=0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  have ta := top (w:=u) (by rintro rfl; simp at hu;omega)
  have tb := top (w:=v) (by rintro rfl; simp at hv;omega)
  simp only [hu,hv] at ta tb
  have he : B.map f=flip (f X) (A.map f) := by
    unfold A B
    rw [maps,maps]
    exact e
  have r1 : B 0 0-X^d=0-(A 0 0-X^d) := by
    apply inject (tb.1.mono (Nat.sub_le d 1)) (sub_low (by simp [Low]) (ta.1.mono (Nat.sub_le d 1)))
    simp only [map_sub,map_zero,nil]
    have hh := congrFun (congrFun he 0) 0
    change f (B 0 0) = -f (A 0 0) at hh
    simpa only [sub_zero,zero_sub] using hh
  have r2 : B 0 1=X*(A 0 0-X^d)+A 0 1 := by
    apply inject tb.2.1 (add_low ((LUCover.mul_low (natDegree_X (R:=F)).le ta.1).mono
      (show 1+(d-1)≤d by omega)) ta.2.1)
    simp only [map_add,map_mul,map_sub,nil,sub_zero]
    exact congrFun (congrFun he 0) 1
  have r3 : B 1 0=A 1 0 := by
    apply inject tb.2.2.1 ta.2.2.1
    exact congrFun (congrFun he 1) 0
  have r4 : B 1 1=0-(X*A 1 0-X^d)-A 1 1 := by
    apply inject (tb.2.2.2.1.mono (Nat.sub_le d 1))
      ((sub_low (sub_low (by simp [Low]) ta.2.2.2.2) ta.2.2.2.1).mono (Nat.sub_le d 1))
    rw [map_sub,map_sub,map_sub,map_zero,map_mul,nil,sub_zero,zero_sub,←neg_mul]
    exact congrFun (congrFun he 1) 1
  have r0 : B 0 0=2*X^d-A 0 0 := by linear_combination r1
  have line : (X:F[X])^d*(2*X^d-(A 0 0+X*A 1 0+2*A 1 1))=C v.prod-C u.prod := by
    rw [←determinant,←determinant]
    change _ = B.det-A.det
    rw [det_fin_two,det_fin_two,r0,r2,r3,r4]
    ring
  have k := congrArg (eval 0) line
  simp [zero_pow (show d≠0 by omega)] at k
  rw [←map_sub,←k,map_zero] at line
  exact (sub_eq_zero.mp ((mul_eq_zero.mp line).resolve_left (pow_ne_zero _ X_ne_zero))).symm

lemma half (h2 : (2:F)≠0) (a : F) (w : List F) {d : ℕ}
    (h : let A := prod X C (a::w)
         A 0 0 + X*A 1 0 + 2*A 1 1=2*X^d) :
    (prod X C (a/2::w)).trace=X^d := by
  have eq : 2*C (a/2)=C a := by
    rw [←map_ofNat C 2,←map_mul]
    congr 1
    field_simp
  have nz : (2:F[X]) ≠ 0 := by rw [←map_ofNat C 2];exact C_ne_zero.mpr h2
  apply mul_left_cancel₀ nz
  simp only [prod,Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two] at h ⊢
  simp only [gen,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply] at h ⊢
  linear_combination h - (prod X C w) 1 0 * eq

end
end LUTight

open Polynomial LUPhase LUEnds LUTight in
theorem lu_reflected_halves_iff {F : Type} [Field F] [Fintype F] (h2 : (2:F)≠0)
    {d : ℕ} (hd : 2≤d) :
    (∃ w ∈ words F d, (LUJac.P X w.reverse).trace=X^d) ↔
      ∃ u ∈ words F d, ∃ v ∈ words F d, word d v=flip (point F d) (word d u) := by
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨len,ok⟩ := LUPhase.mem.mp hw
    obtain _|⟨a,t⟩ := w
    · simp at len; omega
    obtain ⟨t,z,rfl⟩ : ∃ t₁ z, t=t₁++[z] := by
      have ne : t≠[] := by
        rintro rfl; simp at len;omega
      cases hrev : t.reverse with
      | nil => simp at hrev; contradiction
      | cons z t₁ => exact ⟨t₁.reverse,z,by simpa using congrArg List.reverse hrev⟩
    have ha : a≠0 := ok _ (by simp)
    have hz : z≠0 := ok _ (by simp)
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx => ok _ (by simp [hx])
    refine ⟨2*a::(t++[z]), LUPhase.mem.mpr ⟨len,?_⟩,2*z::(t.reverse++[a]),
      LUPhase.mem.mpr ⟨by simpa using len,?_⟩,?_⟩
    · intro x hx
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.mem_reverse] at hx
      rcases hx with rfl | hx | rfl
      · simp [h2,ha,hz]
      · exact ht x hx
      assumption
    · intro x hx
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.mem_reverse] at hx
      rcases hx with rfl | hx | rfl
      · simp [h2,ha,hz]
      · exact ht x hx
      assumption
    apply turn
    rw [transfer_eq] at h
    change (prod (AdjoinRoot.mk ((X:F[X])^d) X) ((AdjoinRoot.mk _).comp C) _).trace=_
    rw [←maps,←AddMonoidHom.map_trace,h,AdjoinRoot.mk_eq_zero]
  · rintro ⟨u,hu,v,hv,e⟩
    obtain ⟨len,ok⟩ := LUPhase.mem.mp hu
    have k := force hd len (LUPhase.mem.mp hv).1 e
    obtain _|⟨a,t⟩ := u
    · simp at len;omega
    refine ⟨a/2::t,LUPhase.mem.mpr ⟨len,?_⟩,?_⟩
    · simp only [List.forall_mem_cons] at ok ⊢
      exact ⟨div_ne_zero ok.1 h2,ok.2⟩
    rw [transfer_eq]
    exact half h2 _ _ k
