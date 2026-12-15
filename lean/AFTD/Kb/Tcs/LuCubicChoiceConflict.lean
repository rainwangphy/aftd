import AFTD.Prelude
import AFTD.Kb.Tcs.LuSplitLinearFirstPair
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# lu_cubic_choice_conflict

Topic: graphs   Node: d42e3d2cf0d1

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Counterexample to using separate local choices at different slots of the paired test. No claim about the whole prime layer.

Over F5 with n=9, K=3 and P=X³+X²−X+1, the residue R=X²+2X+1 solves the required congruence at this irreducible cubic. At b=1 the available roots are 2 and 4. The two separate compressed one-step tests, for Y and XY and in each case its complement, admit choices 2 and 4 respectively. No common choice works. Neither of the first two leading coefficient sums 0,2 times P(1) equals ±(2−4).
-/

namespace LUCross
open Polynomial LUGap LUCurve LUHeads
noncomputable section
abbrev F := ZMod 5
scoped instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

def P : F[X] := X^3+X^2-X+1
def B : F[X] := (X-1)*P
def R : F[X] := X^2+X+X+1
def S : F[X] := X^2+X^2-X-X+1
def Y (z : F) := R+C (3*(z-4))*P
def win (i : ℕ) (z : F) : Prop :=
  splitTest B (X^i*Y z) 1 ∧ splitTest B (X^i*(X^4-Y z)) 1

lemma test {U V : F[X]} (h : V.natDegree≤3) (r : B ∣ V-U) :
    splitTest B U 1 ↔ V.coeff 3≠0 := by
  have e : B.natDegree=4 := by unfold B P;compute_degree!
  have b : B≠0 := by intro v;simp [v] at e
  exact extension (a:=3) (g:=0) (LUAffine.initial b U) e.symm
    (low_of_deg (by omega)) (fun _ _ => coeff_zero _) (by simpa using r)

lemma cases (z : F) :
    (win 0 z ↔ 3*(z-4)≠0) ∧ (win 1 z ↔ 1+3*(z-4)≠0 ∧ 1-3*(z-4)≠0) := by
  let t := 3*(z-4)
  have s : X^4=(S+B) := by unfold B P S;ring
  have q : B ∣ (S-Y z)-(X^4-Y z) := by rw [s];simp
  have r : B ∣ (X*R+C t*P)-X*Y z := by
    refine ⟨-C t,?_⟩
    change _ - X*(R+C t*P)=(X-1)*P*(-C t)
    ring
  have v : B ∣ (X*S-(X*R+C t*P))-X*(X^4-Y z) := by
    refine ⟨C t-X,?_⟩
    rw [s]
    change _ - X*(S+B-(R+C t*P))=B*(C t-X)
    unfold B
    ring
  have a : (Y z).natDegree≤3 := by unfold Y P R;compute_degree!
  have b : (S-Y z).natDegree≤3 := by unfold S Y P R;compute_degree!
  have c : (X*R+C t*P).natDegree≤3 := by unfold P R;compute_degree!
  have d : (X*S-(X*R+C t*P)).natDegree≤3 := by unfold S P R;compute_degree!
  simp only [win,pow_zero,one_mul,pow_one,test a (show B ∣ Y z-Y z by simp),test b q,test c r,test d v]
  simp only [Y,coeff_add,coeff_sub,coeff_C_mul]
  simp [S,P,R,t,coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_pow,coeff_X,coeff_one,
    show (3:ℕ)=2+1 by rfl]

end
end LUCross

open Polynomial LUGap LUCross in
theorem lu_cubic_choice_conflict :
    Irreducible P ∧ P ∣ X*R*(X^4-R)-3 ∧
    (∀ z : F, z*(1-z)=3 ↔ z=2 ∨ z=4) ∧
    (∀ z : F, (Y z).eval 1=z ∧ P ∣ Y z-R) ∧
    P.eval 1*0≠2-4 ∧ P.eval 1*0≠4-2 ∧ P.eval 1*2≠2-4 ∧ P.eval 1*2≠4-2 ∧
    win 0 2 ∧ win 1 4 ∧ ¬∃ z : F, z*(1-z)=3 ∧ win 0 z ∧ win 1 z := by
  have roots : ∀ z : F, z*(1-z)=3 ↔ z=2 ∨ z=4 := by decide +kernel
  refine ⟨?_,?_,roots,?_,?_,?_,?_,?_,(LUCross.cases 2).1.mpr (by decide +kernel),
    (LUCross.cases 4).2.mpr (by decide +kernel),?_⟩
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show P.natDegree=3 by unfold P;compute_degree!];decide
    · simp only [P,IsRoot,eval_add,eval_sub,eval_X_pow,eval_X,eval_one]
      decide +kernel
  · refine ⟨X^4+X^3+X+2,?_⟩
    have five : (5:F[X])=0 := by
      exact_mod_cast (CharP.cast_eq_zero F[X] 5)
    unfold R P
    linear_combination -(X^4+2*X^3+X^2+1)*five
  · intro z
    constructor
    · simp only [Y,R,P,eval_add,eval_sub,eval_mul,eval_C,eval_X_pow,eval_X,eval_one]
      revert z
      decide +kernel
    · simp [Y]
  · simp only [P,eval_add,eval_sub,eval_X_pow,eval_X,eval_one];decide +kernel
  · simp only [P,eval_add,eval_sub,eval_X_pow,eval_X,eval_one];decide +kernel
  · simp only [P,eval_add,eval_sub,eval_X_pow,eval_X,eval_one];decide +kernel
  · simp only [P,eval_add,eval_sub,eval_X_pow,eval_X,eval_one];decide +kernel
  · rintro ⟨z,h,v,u⟩
    rcases (roots _).mp h with rfl|rfl
    · exact ((LUCross.cases 2).2.mp u).1 (by decide +kernel)
    · exact ((LUCross.cases 4).1.mp v) (by decide +kernel)
