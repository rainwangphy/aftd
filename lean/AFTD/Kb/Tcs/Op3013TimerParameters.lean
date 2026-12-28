import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LateMarkerReduction

/-!
# op_3013_timer_parameters

Topic: automata   Node: f1d966bd70b8

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, three timer construction, parameter choices following op_3013_extra_tower_cut.

For every surviving excess band and the stronger bound on the suffix exponent there are block, timer and clock sizes meeting the state reserve and the distortion bound for the three timers. The launch interval has length three times the excess cap.
-/

namespace GateWidth.Fold

/-- The number of gaps long enough to change a timer table is bounded on
the whole launch interval. Its exponential still fits inside a third. -/
lemma timer_power_bound (p J v : ℕ) (big : 2^(24*J+100) ≤ p)
    (vl : 128 ≤ v) :
    8*3^(12*2^(p-2*v+4)/(3*2^(p-2*J-20))) < (3*2^(p/8))/3 := by
  have hp : 24*J+100 < p := lt_of_lt_of_le Nat.lt_two_pow_self big
  have margin : 64*2^(2*J) ≤ p := by
    refine le_trans ?_ big
    rw [show (64:ℕ) = 2^6 by decide, ←pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  let t := 12*2^(p-2*v+4)/(3*2^(p-2*J-20))
  have ht : t < 2^(2*J) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3*2^(p-2*J-20))).mpr
    calc
      _ = 3*(2^2*2^(p-2*v+4)) := by ring
      _ < 3*(2^(2*J)*2^(p-2*J-20)) := by
        rw [←pow_add, ←pow_add]
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)) (by decide)
      _ = _ := by ring
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < (3:ℕ))]
  calc
    _ ≤ 8*(2^2)^t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) t)
    _ = 2^(3+2*t) := by
      rw [show (8:ℕ) = 2^3 by decide, ←pow_mul, ←pow_add]
    _ < _ := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

end GateWidth.Fold

set_option maxHeartbeats 1600000

open GateWidth.Fold in

theorem op_3013_timer_parameters (n d p J v : ℕ) (hd : d < n)
    (ep : p = Nat.log 2 (n-(d+1))) (big : 2^(24*J+100) ≤ p)
    (vj : 8*v < J) (vl : 128 ≤ v) :
    let E := 2^(p-2*v+4)
    ∃ m B K G C A R : ℕ,
      3 ∣ m ∧ 0 < m ∧ m ∣ B ∧ d+m < A ∧ 0 < B ∧
      R = A+K*B ∧ R+6*B+1 = n ∧ m+K*(C*m) ≤ 6*B ∧
      d+E ≤ R ∧ 3*E = K*B ∧ 9*B+2 ≤ 2^(p-J) ∧
      6*B+1 < 4*2^(p-2*v) ∧ G+m ≤ B ∧ 30*m^4 ≤ G ∧
      3*G+6*m ≤ C*m ∧ 8*3^(12*E/G) < m/3 := by
  intro E
  have hp : 24*J+100 < p := lt_of_lt_of_le Nat.lt_two_pow_self big
  have ne : n-(d+1) ≠ 0 := by
    intro h
    rw [h, Nat.log_zero_right] at ep
    omega
  have hM : 2^p ≤ n-(d+1) := by rw [ep]; exact Nat.pow_log_le_self _ ne
  let a := p/8
  let b := p-J-6
  let g := p-2*J-20
  let k := J+10-2*v
  let m := 3*2^a
  let B := 3*2^b
  let G := 3*2^g
  let K := 2^k
  let R := n-(6*B+1)
  let A := R-3*E
  have mp : 0 < m := by unfold m; positivity
  have bp : 0 < B := by unfold B; positivity
  have gp : 0 < G := by unfold G; positivity
  have mb : m ∣ B := mul_dvd_mul_left 3 (pow_dvd_pow 2 (by unfold a b; omega))
  have mg : m ∣ G := mul_dvd_mul_left 3 (pow_dvd_pow 2 (by unfold a g; omega))
  obtain ⟨r,hr⟩ := mg
  let C := 3*r+6
  have cm : C*m = 3*G+6*m := by unfold C; rw [hr]; ring
  have kb : 3*E = K*B := by
    unfold E K B
    rw [mul_left_comm (2^k) 3, ←pow_add, show k+b = p-2*v+4 by unfold k b; omega]
  have room : 8*E ≤ n-(d+1) := by
    refine le_trans ?_ hM
    unfold E
    rw [show (8:ℕ) = 2^3 by decide, ←pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have timer : 30*m^4 ≤ G := by
    calc
      _ = 2430*2^(a*4) := by unfold m; rw [mul_pow, ←pow_mul]; ring
      _ ≤ (3*2^10)*2^(a*4) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 3*2^g := by
        rw [mul_assoc, ←pow_add]
        exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right Nat.zero_lt_two
          (by unfold a g; omega))
  have mG : m ≤ G := Nat.le_of_dvd gp ⟨r,hr⟩
  have kg : 16*(K*G) ≤ B := by
    calc
      _ = 3*(2^4*(2^k*2^g)) := by unfold K G; ring
      _ ≤ 3*2^b := by
        rw [←pow_add, ←pow_add]
        exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right Nat.zero_lt_two
          (by unfold k g b; omega))
  have gh : G ≤ K*G := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have fit : m+K*(C*m) ≤ 6*B := by
    calc
      _ ≤ m+K*(9*G) := Nat.add_le_add_left (Nat.mul_le_mul_left K (by omega)) _
      _ = m+9*(K*G) := by ring
      _ ≤ 6*B := by omega
  have tail : 9*B+2 ≤ 2^(p-J) := by
    have h := Nat.two_pow_pos b
    have eq : 2^(p-J) = 64*2^b := by
      rw [show (64:ℕ) = 2^6 by decide, ←pow_add, show 6+b = p-J by unfold b; omega]
    unfold B
    omega
  have win : 6*B+1 < 4*2^(p-2*v) := by
    have : 2^(p-J) ≤ 2^(p-2*v) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  have narrow : 6*B+1 < E := by
    have : 4*2^(p-2*v) ≤ E := by
      unfold E
      rw [pow_add, mul_comm 4]
      exact Nat.mul_le_mul_left _ (by decide)
    omega
  refine ⟨m,B,K,G,C,A,R,dvd_mul_right _ _,mp,mb,?_,bp,?_,?_,fit,?_,kb,tail,win,
    by omega,timer,cm.ge,timer_power_bound p J v big vl⟩
  · unfold A R
    omega
  · unfold A R
    omega
  · unfold R
    omega
  · unfold R
    omega
