import AFTD.Prelude

/-!
# op_3013_ancestor_scales

Topic: automata   Node: 66889e1eeba4

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Sharing the initial tests for dyadic suffix bands in the double-logarithmic upper bound, as in sharing.md.

Let m be the floor of log₂ M and suppose that the gap m−b is at least 8192p for positive p. The gap determines a pair of indices bounded respectively by one plus the floor of log₂(m+1) and 32, giving a scale Y. A step cap C ensures the translated band price with overhead 2^(150+100p) is at most the floor of M/2^p. Outside 2e≤M and e³≤Mx², every x≥2^b has C+Y≤e.
-/

namespace GateWidth.Share
set_option maxHeartbeats 1500000

def gap (j : ℕ) := Nat.log 2 j - 4
def rank (j : ℕ) := j/2^gap j
def cut (u v : ℕ) := 7*(v*2^u)/8

lemma geometry (j : ℕ) (hj : 16 ≤ j) :
    rank j < 32 ∧ 3*j ≤ 4*cut (gap j) (rank j) ∧ 8*cut (gap j) (rank j) ≤ 7*j := by
  have hl : 4 ≤ Nat.log 2 j :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hj
  have lo : 16*2^gap j ≤ j := by
    rw [show (16:ℕ)=2^4 by decide, ← pow_add,show 4+gap j = Nat.log 2 j by unfold gap; omega]
    exact Nat.pow_log_le_self _ (by omega)
  have up : j < 32*2^gap j := by
    rw [show (32:ℕ)=2^5 by decide, ← pow_add,show 5+gap j = Nat.log 2 j+1 by unfold gap; omega]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have a : rank j * 2^gap j ≤ j := Nat.div_mul_le_self _ _
  have b : j < rank j * 2^gap j + 2^gap j := by
    rw [← Nat.succ_mul,Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  refine ⟨(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr up, ?_⟩
  unfold cut
  omega

end GateWidth.Share

theorem op_3013_ancestor_scales (M m b p : ℕ) (lm : m=Nat.log 2 M)
    (hp : 1 ≤ p) (lg : 8192*p ≤ m-b) :
    ∃ u < Nat.log 2 (m+1)+1, ∃ v < 32, ∃ C : ℕ,
    let Y := 2^(m-GateWidth.Share.cut u v)
    u=GateWidth.Share.gap (m-b) ∧ v=GateWidth.Share.rank (m-b) ∧
    128*2^b ≤ Y ∧ 2*Y ≤ C ∧ 8*Y ≤ M ∧
    2^(150+100*p) * (2+M/C+(Nat.log 2 M-Nat.log 2 (2^b))) * Y ≤ M/2^p ∧
    ∀ e x : ℕ, 2^b ≤ x → (2*e ≤ M → e^3 ≤ M*x^2 → False) → C+Y ≤ e := by
  let j := m-b
  have ej : j=m-b := rfl
  have jp : 8192*p ≤ j := lg
  have geo := GateWidth.Share.geometry j (by omega)
  have less := Nat.log_mono_right (b:=2) (show j ≤ m+1 by omega)
  let a := GateWidth.Share.cut (GateWidth.Share.gap j) (GateWidth.Share.rank j)
  let z := 2*j/3+3
  let Y := 2^(m-a)
  let C := 2^(m-z)
  have ea : 3*j ≤ 4*a ∧ 8*a ≤ 7*j := geo.2
  have ez : z=2*j/3+3 := rfl
  have mp : 2^m ≤ M := by
    rw [lm]
    apply Nat.pow_log_le_self
    intro bad
    rw [bad,Nat.log_zero_right] at lm
    omega
  have up : M < 2^(m+1) := by rw [lm]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have cap : 2*Y ≤ C := by
    unfold Y C
    rw [← pow_succ']
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  refine ⟨GateWidth.Share.gap j, by unfold GateWidth.Share.gap; omega,
    GateWidth.Share.rank j, geo.1, C, rfl, rfl, ?_, cap, ?_, ?_, ?_⟩
  · change 128*2^b ≤ Y
    unfold Y
    rw [show (128:ℕ) = 2^7 by decide,← pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  · change 8*Y ≤ M
    unfold Y
    rw [show (8:ℕ) = 2^3 by decide,← pow_add]
    exact le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) mp
  · have cp : 0 < C := Nat.two_pow_pos _
    have dq : M/C < 2^(z+1) := by
      apply (Nat.div_lt_iff_lt_mul cp).mpr
      unfold C
      rw [← pow_add,show z+1+(m-z)=m+1 by omega]
      exact up
    have zp : z < 2^z := Nat.lt_two_pow_self
    have count : 2+M/C+(Nat.log 2 M-Nat.log 2 (2^b)) ≤ 2^(z+2) := by
      rw [Nat.log_pow Nat.one_lt_two, ← lm, pow_succ] 
      rw [pow_succ] at dq
      rw [pow_succ]
      omega
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count))).trans ?_
    change 2^(150+100*p)*2^(z+2)*2^(m-a)*2^p ≤ M
    rw [← pow_add,← pow_add,← pow_add]
    exact le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) mp
  · intro e x low bad
    change C + Y ≤ e
    by_contra! ne
    have small : e ≤ 2^(m-z+1) := by rw [pow_succ']; change e ≤ 2*C; omega
    apply bad
    · refine (Nat.mul_le_mul_left 2 small).trans ?_
      rw [← pow_succ']
      exact le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) mp
    refine (Nat.pow_le_pow_left small 3).trans (le_trans ?_ (Nat.mul_le_mul mp
      (Nat.pow_le_pow_left low 2)))
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
