import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cycle_antipodal_arc_count_arithmetic

Topic: graphs   Node: 77f48c4fb079

Provenance: helper lemma. Antipodal cycle signature toward arXiv:2612.00029, Conjecture 1.

The triangular counts of the two arcs left after deleting antipodal cycle vertices add to the claimed two-root excess.
-/

theorem cycle_antipodal_arc_count_arithmetic (k : ℕ) (hk : 2≤k) :
    let d := k/2
    ((d-1)*d/2) + ((k-d-1)*(k-d)/2) = (k-1)*(k-1)/4 := by
  dsimp only
  let d := k/2
  let a := d-1
  let b := k-d-1
  let A := a*(a+1)/2
  let B := b*(b+1)/2
  have hd : 1≤d := by dsimp [d]; omega
  have hkd : 1≤k-d := by dsimp [d]; omega
  have hda : d=a+1 := by dsimp [a]; omega
  have hdb : k-d=b+1 := by dsimp [b]; omega
  have hkdiv : k=2*d ∨ k=2*d+1 := by dsimp [d]; omega
  have heA : Even (a*(a+1)) := by simpa [Nat.mul_comm] using Nat.even_mul_pred_self (a+1)
  have heB : Even (b*(b+1)) := by simpa [Nat.mul_comm] using Nat.even_mul_pred_self (b+1)
  have hA : 2*A=a*(a+1) := by
    dsimp [A]
    have hh := Nat.div_two_mul_two_of_even heA
    omega
  have hB : 2*B=b*(b+1) := by
    dsimp [B]
    have hh := Nat.div_two_mul_two_of_even heB
    omega
  have hab : b=a ∨ b=a+1 := by omega
  have hpar : (k=2*d ∧ b=a) ∨ (k=2*d+1 ∧ b=a+1) := by omega
  have hlo : 4*(A+B) ≤ (k-1)*(k-1) := by
    rcases hpar with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hK : k-1=2*a+1 := by omega
      rw [hK]
      rw [h2] at hB
      nlinarith only [hA,hB]
    · have hK : k-1=2*a+2 := by omega
      rw [hK]
      rw [h2] at hB
      nlinarith only [hA,hB]
  have hhi : (k-1)*(k-1) < 4*(A+B)+4 := by
    rcases hpar with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hK : k-1=2*a+1 := by omega
      rw [hK]
      rw [h2] at hB
      nlinarith only [hA,hB]
    · have hK : k-1=2*a+2 := by omega
      rw [hK]
      rw [h2] at hB
      nlinarith only [hA,hB]
  have hdiv : (k-1)*(k-1)/4 = A+B := by omega
  have ha' : a*(a+1)=(d-1)*d := by rw [←hda]
  have hb' : b*(b+1)=(k-d-1)*(k-d) := by rw [←hdb]
  dsimp [A,B] at hdiv
  rw [ha',hb'] at hdiv
  exact hdiv.symm
