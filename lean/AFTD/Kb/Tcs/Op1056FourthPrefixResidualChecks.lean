import AFTD.Prelude

/-!
# op1056_fourth_prefix_residual_checks

Topic: combinatorics   Node: 375073d000f6

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2.

The displayed 23 finite modular separation certificates are valid.
-/

namespace WCPResidualSix
def valid (A B C d m k Q : ℕ) (u v w : ℤ) : Bool :=
  (List.range (2*A+1)).all fun ai =>
  (List.range (2*B+1)).all fun bi =>
  (List.range (2*C+1)).all fun ci =>
    let X : ℤ := (ai:ℤ)-A
    let Y : ℤ := (bi:ℤ)-B
    let Z : ℤ := (ci:ℤ)-C
    decide ((X=0 ∧ Y=0 ∧ Z=0) ∨
      (if X=0 then 1 else 0)+(if Y=0 then 1 else 0)+(if Z=0 then 1 else 0)+
      (if (X+Y+Z)%(d:ℤ)=0 then 1 else 0)+(if (X+2*Y+k*Z)%(m:ℤ)=0 then 1 else 0)+
      (if (u*X+v*Y+w*Z)%(Q:ℤ)=0 then 1 else 0) < (3:ℕ))
end WCPResidualSix

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem op1056_fourth_prefix_residual_checks :
WCPResidualSix.valid 1 1 1 3 6 3 11 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 1 2 3 7 4 13 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 1 2 4 8 3 15 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 1 3 4 9 4 17 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 2 2 3 8 5 15 (1) (-1) (-2) = true
    ∧ WCPResidualSix.valid 1 2 2 4 9 3 17 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 3 7 8 19 3 37 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 3 7 9 20 3 39 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 3 8 9 21 4 41 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 4 7 8 19 4 39 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 4 7 9 21 4 41 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 1 5 7 8 21 4 41 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 2 2 2 3 9 3 17 (1) (-3) (-1) = true
    ∧ WCPResidualSix.valid 2 2 7 8 19 3 37 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 2 2 7 9 20 3 39 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 2 2 7 10 21 4 41 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 2 2 8 9 21 4 41 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 2 3 7 8 19 4 39 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 2 3 7 9 21 4 41 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 2 4 7 8 21 4 41 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 2 4 13 14 33 4 65 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 3 3 7 8 21 4 41 (1) (-2) (-1) = true
    ∧ WCPResidualSix.valid 3 3 13 14 33 4 65 (1) (-2) (-1) = true := by
  repeat' constructor <;> decide
