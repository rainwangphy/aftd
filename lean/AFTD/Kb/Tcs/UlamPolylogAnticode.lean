import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGridOrdersLoss
import AFTD.Kb.Tcs.UlamGridSelection
import AFTD.Kb.Tcs.UlamPowerParameters
import AFTD.Kb.Tcs.UlamMaskedOrdersMeet
import AFTD.Kb.Tcs.UlamPowerConcentration
import AFTD.Kb.Tcs.UlamFrequentSuborder
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_polylog_anticode

Topic: combinatorics   Node: 1fbe89ebab79

Provenance: original. Related work: IN-3847, OP-4544. Rank grid variant of Sections 3–6 of state/campaigns/ulam_anticode_conjecture/coupling.md. Partial resolution of arXiv:2403.02276 Conjecture 1 in the direction of arXiv:2612.40620 Section 6 Problem 2.

Let n, t, d be natural numbers with n = d+t. Write r = floor(log base two of (n+2)) + 2. Assume r raised to the natural exponent (2^50) is at most t. Let F be a finite set of permutations of Fin n viewed as maps from positions to labels. Suppose that any two members of F have a longest common subsequence of length at least n−d and that |F| is at least the falling factorial n descending d. Then there are a subset Q of Fin n of size d and a permutation z of Fin n such that F consists of exactly all permutations in which the labels outside Q have the same relative order as in z, comparing inverse images of labels.
-/

set_option maxHeartbeats 1200000
namespace UPoly

private lemma scale_cost {m z : ℕ} (mp : 1 ≤ m) (pay : m*2^50 ≤ z) :
    262144*(65536*(m+256)) ≤ z/7 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr
  calc
    262144*(65536*(m+256))*7 ≤ 262144*(65536*(m*257))*7 := by omega
    _ = m*(262144*(65536*257)*7) := by ring
    _ ≤ m*2^50 := Nat.mul_le_mul_left _ (by decide)
    _ ≤ z := pay

private lemma scale_power (m : ℕ) : 65536*(m+256) ≤ 2^(m+256) := by
  have one : m+1 ≤ 2^m := Nat.lt_two_pow_self (n := m)
  have factor : 65536*256 ≤ (2 : ℕ)^256 :=
    (show 65536*256 ≤ (2 : ℕ)^24 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by decide))
  calc
    65536*(m+256) ≤ 65536*((m+1)*256) := Nat.mul_le_mul_left _ (by omega)
    _ = (m+1)*(65536*256) := mul_left_comm _ _ _
    _ ≤ 2^m*2^256 := Nat.mul_le_mul one factor
    _ = _ := (pow_add _ _ _).symm

private lemma scale_log {t u : ℕ} (tp : 0 < t) (eq : u = Nat.log 2 t / 7)
    (up : 64 ≤ u) : 2^(7*u) ≤ t ∧ t ≤ 2^(8*u) := by
  constructor
  · exact (Nat.pow_le_pow_right (by decide) (show 7*u ≤ Nat.log 2 t by omega)).trans
      (Nat.pow_log_le_self _ tp.ne')
  exact (Nat.lt_pow_of_log_lt (by decide : 1 < 2) (show Nat.log 2 t < 8*u by omega)).le

lemma params {n t : ℕ} (tn : t ≤ n) (growth : (Nat.log 2 (n+2)+2)^(2^50) ≤ t) :
    ∃ u v : ℕ, 64 ≤ u ∧ 256 ≤ v ∧ 262144*(65536*v) ≤ u ∧ 65536*v ≤ 2^v ∧
      2^(7*u) ≤ t ∧ t ≤ 2^(8*u) ∧ n+2 ≤ 2^(2^v) := by
  clear tn
  let r := Nat.log 2 (n+2)+2
  let m := Nat.log 2 r
  let u := Nat.log 2 t / 7
  let v := m+256
  have hr : 2 ≤ r := Nat.le_add_left _ _
  have rp : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hr
  have tp : 0 < t := (pow_pos rp (2^50)).trans_le growth
  have mp : 1 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hr)
  have pay : m*2^50 ≤ Nat.log 2 t := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 rp.ne') _).trans growth
  clear growth
  have vp : 256 ≤ v := Nat.le_add_left _ _
  have cost : 262144*(65536*v) ≤ u := scale_cost mp pay
  have up : 64 ≤ u := by omega
  obtain ⟨lo, hi⟩ := scale_log (u := u) tp rfl up
  have rv : r < 2^v :=
    Nat.lt_pow_of_log_lt (by decide : 1 < 2) (show Nat.log 2 r < v by unfold v m; omega)
  have nr : Nat.log 2 (n+2) < r := by unfold r; omega
  exact ⟨u, v, up, vp, cost, scale_power m, lo, hi,
    (Nat.lt_pow_of_log_lt (by decide : 1 < 2) (nr.trans rv)).le⟩

end UPoly

set_option maxHeartbeats 1200000

namespace UPoly

lemma cost {n v e q : ℕ} (vp : 256 ≤ v) (ve : v ≤ e) (nn : n+2 ≤ 2^(2^v))
    (kl : 2^(4*e) ≤ q) :
    96*(n:ℝ)*((n+2)^6 : ℕ) < Real.exp ((q:ℝ)*((2:ℝ)^e)⁻¹^2/1024) := by
  have lo : (2:ℝ)^(4*e) ≤ q := by exact_mod_cast kl
  have l : (2:ℝ)^(e+4) ≤ (q:ℝ)*((2:ℝ)^e)⁻¹^2/1024 := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0:ℝ)<1024),
      le_div_iff₀ (by positivity)]
    calc
      _ = (2:ℝ)^(e+4+10+e*2) := by
        rw [pow_add (2:ℝ) (e+4+10) (e*2),pow_add (2:ℝ) (e+4) 10,pow_mul (2:ℝ) e 2]
        norm_num
      _ ≤ _ := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (by omega : e+4+10+e*2 ≤ 4*e)).trans lo
  have d : 7+7*2^v ≤ 2^(e+4) := by
    have b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ve
    have pos : 0 < (2:ℕ)^e := by positivity
    rw [pow_add,show (2:ℕ)^4 = 16 by norm_num]
    omega
  have m : 96*n*(n+2)^6 ≤ 2^(7+7*2^v) := by
    calc
      _ ≤ 2^7 * 2^(2^v) * (2^(2^v))^6 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (by omega)) (Nat.pow_le_pow_left nn 6)
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; ring
  have z : 0 < 7+7*2^v := by omega
  calc
    _ ≤ (2:ℝ)^(7+7*2^v) := by exact_mod_cast m
    _ < Real.exp 1 ^ (7+7*2^v) :=
      pow_lt_pow_left₀ (by linarith only [Real.exp_one_gt_d9]) (by norm_num) z.ne'
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp]
      exact le_trans (by exact_mod_cast d) l

private lemma room_bounds {u a J : ℕ} (ap : 64 ≤ a)
    (large : 262144*a ≤ u) (ju : J ≤ 2^(7*a)) :
    9*a ≤ u ∧ J ≤ 2^u ∧ 64*(256*(J+3+1)) ≤ 2^(9*a) := by
  refine ⟨by omega,ju.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  have p : 0 < (2:ℕ)^(7*a) := by positivity
  calc
    _ ≤ 2^17 * 2^(7*a) := by
      rw [show (2:ℕ)^17 = 131072 by norm_num]
      omega
    _ = 2^(17+7*a) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private lemma incidence_price {u a K : ℕ} (ap : 64 ≤ a) (large : 262144*a ≤ u)
    (cap : 64*K ≤ 2^(9*a)) :
    let b := ((2:ℝ)^u)⁻¹
    16*((2*K:ℕ):ℝ)*(b+2*(800*b)) ≤ 1 := by
  intro b
  have count : 16*(2*K)*1601 ≤ 2^u := by
    calc
      _ ≤ 2^10 * (64*K) := by rw [show (2:ℕ)^10 = 1024 by norm_num]; omega
      _ ≤ 2^10 * 2^(9*a) := Nat.mul_le_mul_left _ cap
      _ = 2^(10+9*a) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show b+2*(800*b) = 1601*b by ring,← mul_assoc]
  unfold b
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast count

-- Rounding the desired cell width up by one still leaves room for
-- both the thin mask and the lower bound on the covered interval.
private lemma width {t h N J u : ℕ} (tp : 0 < t) (hp : 0 < h) (tn : t ≤ N)
    (jt : J ≤ t) (budget : 30*h*2^u ≤ t) :
    ∃ M : ℕ, 5*M*2^u ≤ N ∧ 0 < M ∧ M*(t+J) ≤ 16*h*N ∧ 5*h*N ≤ t*M := by
  let M := 5*h*N/t+1
  have low : 5*h*N ≤ t*M := by
    unfold M
    rw [mul_add,mul_one]
    have eq := Nat.div_add_mod (5*h*N) t
    have rem := Nat.mod_lt (5*h*N) tp
    omega
  have high : t*M ≤ 6*h*N := by
    unfold M
    rw [mul_add,mul_one]
    calc
      _ ≤ 5*h*N + h*N := Nat.add_le_add (Nat.mul_div_le _ _)
        (tn.trans (Nat.le_mul_of_pos_left _ hp))
      _ = _ := by ring
  refine ⟨M,?_,Nat.succ_pos _,?_,low⟩
  · apply Nat.le_of_mul_le_mul_left _ tp
    calc
      _ = (t*M)*(5*2^u) := by ring
      _ ≤ (6*h*N)*(5*2^u) := Nat.mul_le_mul_right _ high
      _ = (30*h*2^u)*N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ budget
  calc
    _ ≤ M*(t+t) := Nat.mul_le_mul_left _ (Nat.add_le_add_left jt _)
    _ = t*M + t*M := by ring
    _ ≤ 6*h*N + 6*h*N := Nat.add_le_add high high
    _ = 12*h*N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 12 ≤ 16))

private lemma endroom {J K D h e : ℕ} (j : J ≤ e) (kp : 64*K ≤ e) (ud : e ≤ D)
    (dh : 8*D ≤ h) : 3*J+2*D+2*K ≤ h := by omega

lemma finalprice {t n u v a J : ℕ} (hp : 64 ≤ u) (vp : 256 ≤ v) (vu : v ≤ u) (ap : 64 ≤ a)
    (large : 262144*a ≤ u) (tl : 2^(7*u) ≤ t) (tu : t ≤ 2^(8*u)) (tn : t ≤ n)
    (nn : n+2 ≤ 2^(2^v)) (ju : J ≤ 2^(7*a)) :
    let K := 256*(J+3+1)
    let N : ℕ := (n+2)^6
    let D := 2^(4*u)
    let b := ((2:ℝ)^u)⁻¹
    let p := b
    let h : ℕ := 2^(5*u)
    let g : ℕ := 16*h
    ∃ M : ℕ, 16*((2*K:ℕ):ℝ)*(p+2*(800*b)) ≤ 1 ∧ 40*K*b ≤ 1 ∧ 5*(M:ℝ) ≤ N*b ∧
      16*J*h ≤ t/2 ∧ 3*J+2*D+2*K ≤ h ∧ h ≤ t ∧ h ≤ g ∧ 0 < M ∧
      M*(t+J) ≤ g*N ∧ 5*h*N ≤ t*M ∧ 64*(g:ℝ) ≤ p*(↑(t/2):ℝ) := by
  intro K N D b p h g
  obtain ⟨au,j,cap⟩ := room_bounds ap large ju
  have kp : 64*K ≤ 2^u := cap.trans (Nat.pow_le_pow_right (by decide) au)
  have tp : 0 < t := lt_of_lt_of_le (by positivity) tl
  have hn : 0 < h := by unfold h; positivity
  have nt : t ≤ N :=
    (tn.trans (by omega : n ≤ n+2)).trans (Nat.le_self_pow (by decide : 6 ≠ 0) (n+2))
  have ht : h ≤ t := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 5*u ≤ 7*u)).trans tl
  have jt : J ≤ t := j.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : u ≤ 7*u)).trans tl)
  have reserve : 2^u*(64*(16*h)) ≤ t/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    calc
      _ = 2^(u+(10+5*u)+1) := by
        unfold h
        rw [pow_succ (2:ℕ) (u+(10+5*u)),pow_add (2:ℕ) u (10+5*u),
          pow_add (2:ℕ) 10 (5*u),show (2:ℕ)^10 = 1024 by norm_num]
        ring
      _ ≤ _ := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (by omega : u+(10+5*u)+1 ≤ 7*u)).trans tl
  have budget : 30*h*2^u ≤ t := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega : 30*h ≤ 64*(16*h))).trans
      (reserve.trans (Nat.div_le_self _ _))
  obtain ⟨M,fit,mp,span,cover⟩ := width tp hn nt jt budget
  refine ⟨M,incidence_price ap large cap,?_,?_,?_,?_,ht,
    Nat.le_mul_of_pos_left _ (by decide : 0 < 16),mp,span,cover,?_⟩
  · unfold b
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show 40*K ≤ 2^u by omega)
  · unfold b
    rw [le_mul_inv_iff₀ (by positivity)]
    exact_mod_cast fit
  · rw [show 16*J*h = J*(16*h) by ring]
    exact (Nat.mul_le_mul j (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))).trans reserve
  · have ud : 2^u ≤ D := Nat.pow_le_pow_right (by decide) (by omega)
    have dh : 8*D ≤ h := by
      unfold D h
      rw [show (8:ℕ)=2^3 by norm_num,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact endroom j kp ud dh
  · unfold p b g
    rw [le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast reserve

lemma dkwprice {t n u v a J l : ℕ} (hp : 64 ≤ u) (vp : 256 ≤ v) (vu : v ≤ u) (ap : 64 ≤ a)
    (large : 262144*a ≤ u) (tl : 2^(7*u) ≤ t) (tu : t ≤ 2^(8*u)) (tn : t ≤ n)
    (nn : n+2 ≤ 2^(2^v)) (ju : J ≤ 2^(7*a)) (lt : t ≤ l) (lu : l ≤ t+J) :
    let N : ℕ := (n+2)^6
    let h : ℕ := 2^(5*u)
    4*(N:ℝ)*2^(J+2) ≤ Real.exp ((l:ℝ)*((h:ℝ)/l)^2/1024) := by
  intro N h
  obtain ⟨_,j,_⟩ := room_bounds ap large ju
  let E := 6*2^v+J+4
  have size : N ≤ 2^(6*2^v) := by
    refine (Nat.pow_le_pow_left nn 6).trans_eq ?_
    rw [← pow_mul]
    congr 1
    ring
  have left : 4*N*2^(J+2) ≤ 2^E := by
    calc
      _ ≤ 4*2^(6*2^v)*2^(J+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)
      _ = 2^E := by
        rw [show (4:ℕ)=2^2 by norm_num,← pow_add,← pow_add]
        congr 1
        unfold E
        omega
  have el : E ≤ 2^(u+4) := by
    have log := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) vu
    have pos : 0 < (2:ℕ)^u := by positivity
    unfold E
    rw [pow_add,show (2:ℕ)^4 = 16 by norm_num]
    omega
  have len : l ≤ 2^(8*u+1) := by
    have jt : J ≤ 2^(8*u) := j.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ]
    omega
  have bill : E*l*1024 ≤ h^2 := by
    calc
      _ ≤ 2^(u+4)*2^(8*u+1)*1024 := Nat.mul_le_mul_right _ (Nat.mul_le_mul el len)
      _ ≤ _ := by
        unfold h
        rw [show (1024:ℕ)=2^10 by norm_num,← pow_add,← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have lp : (0:ℝ) < l := by
    have pos : 0 < l := lt_of_lt_of_le (by positivity) (tl.trans lt)
    exact_mod_cast pos
  have upper : (E:ℝ) ≤ (l:ℝ)*((h:ℝ)/l)^2/1024 := by
    rw [div_pow,← mul_div_assoc,sq (l:ℝ),mul_div_mul_left _ _ lp.ne',
      le_div_iff₀ (by norm_num : (0:ℝ) < 1024),le_div_iff₀ lp,mul_right_comm]
    exact_mod_cast bill
  calc
    _ ≤ (2:ℝ)^E := by exact_mod_cast left
    _ ≤ Real.exp (E:ℝ) := by
      rw [← Real.exp_one_pow E]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
    _ ≤ _ := Real.exp_le_exp.mpr upper

end UPoly

namespace UPoly

private lemma grid_sizes {t l v a k : ℕ} (vp : 256 ≤ v) (au : a ≤ 2^v)
    (lt : l ≤ t) (tk : 2^v*l ≤ 2^(3*v)*k) (kp : 0 < k) :
    256*(16*a*(2^v*l)+1+1) ≤ 2^(6*v)*k ∧
      t+16*a*(2^v*l) ≤ 2^(3*v)*t := by
  have short := Nat.mul_le_mul au tk
  have long := Nat.mul_le_mul au (Nat.mul_le_mul_left (2^v) lt)
  have pos : 0 < 2^v*(2^(3*v)*k) := by positivity
  have low : t ≤ 2^v*(2^v*t) := by
    have h : t ≤ 2^v*t := Nat.le_mul_of_pos_left _ (by positivity)
    exact h.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have top : 8192*(2^v*(2^(3*v)*k)) ≤ 2^(6*v)*k := by
    rw [show (8192:ℕ) = 2^13 by norm_num, ← mul_assoc (2^v) (2^(3*v)) k,
      ← mul_assoc _ _ k, ← pow_add, ← pow_add]
    exact Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) (by omega))
  have cap : 32*(2^v*(2^v*t)) ≤ 2^(3*v)*t := by
    rw [show (32:ℕ) = 2^5 by norm_num, ← mul_assoc (2^v) (2^v) t,
      ← mul_assoc _ _ t, ← pow_add, ← pow_add]
    exact Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_assoc 16 a]
  constructor <;> omega

private lemma grid_width {t j v : ℕ} (vp : 256 ≤ v) (bt : 2^(48*v) ≤ t)
    (cap : t+j ≤ 2^(3*v)*t) :
    let B : ℕ := 2^(48*v)
    let L : ℕ := (t+j)/B+1
    0 < L ∧ t+j < L*B ∧ 2^(40*v)*(4*B*L^2) ≤ (t/2)^2 := by
  intro B L
  have bp : 0 < B := by unfold B; positivity
  have bb : B ≤ t := bt
  have two : 2 ≤ B := by
    unfold B
    exact (show 2 ≤ (2:ℕ)^1 by norm_num).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have scale : t ≤ 2^(3*v)*t := Nat.le_mul_of_pos_left _ (by positivity)
  have price : B*L ≤ 2^(3*v+1)*t := by
    have h := Nat.div_mul_le_self (t+j) B
    unfold L
    rw [mul_comm B,add_mul,one_mul,pow_succ (2:ℕ) (3*v),mul_right_comm (2^(3*v)) 2 t]
    omega
  have ratio : B*L ≤ 2^(3*v+3)*(t/2) := by
    calc
      _ ≤ 2^(3*v+1)*(4*(t/2)) :=
        price.trans (Nat.mul_le_mul_left _ (by omega : t ≤ 4*(t/2)))
      _ = _ := by
        rw [show (4:ℕ) = 2^2 by norm_num, ← mul_assoc, ← pow_add,
          show 3*v+1+2 = 3*v+3 by omega]
  have gain : 2^(40*v)*4*(2^(3*v+3))^2 ≤ B := by
    unfold B
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨Nat.succ_pos _,(Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self _),?_⟩
  apply Nat.le_of_mul_le_mul_left _ bp
  calc
    _ = (2^(40*v)*4)*(B*L)^2 := by ring
    _ ≤ (2^(40*v)*4)*(2^(3*v+3)*(t/2))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio _)
    _ = (2^(40*v)*4*(2^(3*v+3))^2)*(t/2)^2 := by rw [mul_pow,← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ gain

private lemma grid_terms {v k K : ℕ} (vp : 256 ≤ v) (budget : K ≤ 2^(6*v)*k) :
    let B : ℕ := 2^(48*v)
    let δ := ((2:ℝ)^(8*v))⁻¹
    let H : ℕ := 2^(14*v)*k
    let p := ((2:ℝ)^(40*v))⁻¹
    let b := ((2:ℝ)^(60*v))⁻¹
    (K:ℝ) ≤ δ*H ∧ 32*((δ+2*(800*b))*K) ≤ k ∧
      128*B*((p+2*(800*b))*((H:ℝ)^2*p)) ≤ (k:ℝ)^2 := by
  intro B δ H p b
  have flag : 2^(8*v)*K ≤ H := by
    refine (Nat.mul_le_mul_left _ budget).trans_eq ?_
    unfold H
    rw [← mul_assoc,← pow_add,show 8*v+6*v = 14*v by omega]
  have bill : 64*K ≤ 2^(8*v)*k := by
    refine (Nat.mul_le_mul_left 64 budget).trans ?_
    rw [show (64:ℕ) = 2^6 by norm_num, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) (by omega))
  have rate : (2:ℕ)^(40*v)*(2*800) ≤ 2^(60*v) := by
    refine (Nat.mul_le_mul_left _ (show 2*800 ≤ 2^11 by norm_num)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eps : 2*(800*b) ≤ p := by
    unfold b p
    rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast rate
  have pd : p ≤ δ := by
    unfold p δ
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 8*v ≤ 40*v))
  have pn : 0 ≤ p := by unfold p; positivity
  have sqcost : 256*B*H^2 ≤ 2^(40*v)*(2^(40*v)*k^2) := by
    have coef : 256*B*(2^(14*v))^2 ≤ 2^(40*v)*2^(40*v) := by
      unfold B
      rw [show (256:ℕ) = 2^8 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    unfold H
    rw [mul_pow, ← mul_assoc _ _ (k^2), ← mul_assoc _ _ (k^2)]
    exact Nat.mul_le_mul_right _ coef
  refine ⟨?_,?_,?_⟩
  · unfold δ
    rw [le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast flag
  · calc
      _ ≤ 32*((δ+δ)*(K:ℝ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (eps.trans pd)) (by positivity))
        (by norm_num)
      _ = δ*(64*(K:ℝ)) := by ring
      _ ≤ _ := by
        unfold δ
        rw [inv_mul_le_iff₀ (by positivity)]
        exact_mod_cast bill
  · calc
      _ = 128*(B:ℝ)*((p+2*(800*b))*((H:ℝ)^2*p)) := by simp
      _ ≤ 128*(B:ℝ)*((p+p)*((H:ℝ)^2*p)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl eps) (mul_nonneg (sq_nonneg _) pn))
        (by positivity)
      _ = p*(p*(256*(B:ℝ)*(H:ℝ)^2)) := by ring
      _ ≤ _ := by
        unfold p
        rw [inv_mul_le_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
        exact_mod_cast sqcost

lemma gridprice {t l v a k : ℕ} (vp : 256 ≤ v) (av : 65536*v ≤ a)
    (au : a ≤ 2^v) (lt : l ≤ t) (tk : 2^v*l ≤ 2^(3*v)*k)
    (kl : 2^(4*a) ≤ k) (kt : 20*k ≤ t) :
    let j : ℕ := 16*a*(2^v*l)
    let K : ℕ := 256*(j+1+1)
    let B : ℕ := 2^(48*v)
    let L : ℕ := (t+j)/B+1
    let δ := ((2:ℝ)^(8*v))⁻¹
    let H : ℕ := 2^(14*v)*k
    let p := ((2:ℝ)^(40*v))⁻¹
    let b := ((2:ℝ)^(60*v))⁻¹
    4*B ≤ k ∧ 0 < L ∧ t+j < L*B ∧ 4*(B:ℝ)*(L:ℝ)^2 ≤ p*(↑(t/2):ℝ)^2 ∧
      (K:ℝ) ≤ δ*H ∧ 32*((δ+2*(800*b))*K) ≤ k ∧
      128*B*((p+2*(800*b))*((H:ℝ)^2*p)) ≤ (k:ℝ)^2 := by
  intro j K B L δ H p b
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  obtain ⟨budget,cap⟩ : K ≤ 2^(6*v)*k ∧ t+j ≤ 2^(3*v)*t := grid_sizes vp au lt tk kp
  have bk : 4*B ≤ k := by
    unfold B
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : 2+48*v ≤ 4*a)).trans kl
  have bt : B ≤ t := by omega
  obtain ⟨lp,cover,cost⟩ :
      0 < L ∧ t+j < L*B ∧ 2^(40*v)*(4*B*L^2) ≤ (t/2)^2 :=
    grid_width vp bt cap
  refine ⟨bk,lp,cover,?_,grid_terms vp budget⟩
  unfold p
  rw [le_inv_mul_iff₀ (by positivity)]
  exact_mod_cast cost

end UPoly


open UBound USlice Finset in
lemma UPoly.exact_meet {n t N J K D w h g M : ℕ} [NeZero N] {p b : ℝ}
    (le : n ≤ N) (space : 4*n^2 ≤ N) (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024))
    (kp : K = 256 * (J+3+1)) (small : 16*((2*K:ℕ):ℝ)*(p+2*(800*b)) ≤ 1)
    (cheap : 40*K*b ≤ 1) (thin : 5*(M:ℝ) ≤ N*b)
    (hp : 1 ≤ h) (wp : 0 < w) (ex : 16*J*h ≤ w) (large : 3*J+2*D+2*K ≤ h)
    (ht : h ≤ t) (hg : h ≤ g) (mp : 0 < M) (room : M*(t+J) ≤ g*N)
    (pay : 5*h*N ≤ t*M) (pp : 64*(g:ℝ) ≤ p*w)
    (A B : Pool n) (F G : Fam n) (a c : Word n) (ha : a ∈ F) (hc : c ∈ G)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J) (meet : t ≤ (A ∩ B).card)
    (fa : Uniform F A) (gb : Uniform G B) (sf : Spread F A w) (sg : Spread G B w)
    (mf : n.descFactorial (n-A.card) ≤ 2^J*F.card)
    (mg : n.descFactorial (n-B.card) ≤ 2^J*G.card)
    (ea : 4*(N:ℝ)*2^(J+2) ≤ Real.exp ((A.card:ℝ)*((h:ℝ)/A.card)^2/1024))
    (eb : 4*(N:ℝ)*2^(J+2) ≤ Real.exp ((B.card:ℝ)*((h:ℝ)/B.card)^2/1024))
    (cross : ∀ x ∈ F, ∀ y ∈ G, t ≤ ulam_lcs n x y) :
    ∃ L ⊆ A ∩ B, t ≤ L.card ∧ Same a c L := by
  classical
  have jh : J ≤ h := by omega
  obtain ⟨X,xn,xm,xx,xs⟩ := URank.table A B F a c ha ac bc meet fa sf mf
    le space hp wp ex jh ht hg mp room pp ea
  obtain ⟨Y,yn,ym,yy,ys⟩ := URank.table B A G c a hc bc ac (by rwa [inter_comm]) gb sg mg
    le space hp wp ex jh ht hg mp room pp eb
  have gp : 0 < g := by omega
  have pn : 0 < p := pos_of_mul_pos_left ((by positivity : (0:ℝ)<64*g).trans_le pp)
    (Nat.cast_nonneg _)
  obtain ⟨x,hx,y,hy,r,S,sz,sums,mask⟩ := ulam_grid_selection le dp bp bs cost
    kp pn small cheap (URank.colors M) URank.two (URank.thin mp thin)
    X Y xn yn xm ym (univ \ (A ∪ B))
    (fun i hi => xs i (fun ia => (mem_sdiff.mp hi).2 (mem_union_left _ ia)))
    (fun i hi => ys i (fun ib => (mem_sdiff.mp hi).2 (mem_union_right _ ib)))
  obtain ⟨u,uf,fr,dx⟩ := xx x hx
  obtain ⟨v,vg,fs,dy⟩ := yy y hy
  exact URank.exact_match A B (fa a ha u uf) (gb c hc v vg) dx dy ac bc meet fr fs r S sz sums mask
    mp (by omega) pay large (cross u uf v vg)

namespace UPoly
open Finset UBound USlice
lemma last {n t d J u v a : ℕ}
    (dn : n=d+t) (ht : 4 ≤ t) (hu : 64 ≤ u) (vp : 256 ≤ v) (vu : v ≤ u) (ap : 64 ≤ a)
    (large : 262144*a ≤ u) (tl : 2^(7*u) ≤ t) (tu : t ≤ 2^(8*u))
    (nn : n+2 ≤ 2^(2^v)) (ju : J ≤ 2^(7*a)) :
    UFinal.Meet n t J (t/2) d 0 := by
  have tn : t ≤ n := by omega
  let N := (n+2)^6
  haveI : NeZero N := ⟨by unfold N; positivity⟩
  have le : n ≤ N := by
    have h := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ 6 by decide)
    rw [pow_one] at h
    omega
  have small : 4*n^2 ≤ N := by
    calc
      _ ≤ 4*(n+2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (n+2)^4*(n+2)^2 := Nat.mul_le_mul_right _
        ((show 4 ≤ (2 : ℕ)^4 by decide).trans (Nat.pow_le_pow_left (by omega) _))
      _ = N := by rw [← pow_add]
  obtain ⟨M,inc,cheap,thin,ex,large',ht',hg,mp,room,pay,pp⟩ :=
    finalprice hu vp vu ap large tl tu tn nn ju
  have bp : 0 < ((2:ℝ)^u)⁻¹ := by positivity
  intro F anti A B H I a c ha hc hf ig ac bc meet fa gb sf sg mf mg
  have ea := dkwprice hu vp vu ap large tl tu tn nn ju (meet.trans (card_le_card inter_subset_left)) ac
  have eb := dkwprice hu vp vu ap large tl tu tn nn ju (meet.trans (card_le_card inter_subset_right)) bc
  refine UPoly.exact_meet le small (by positivity) bp (UFinal.bsmall hu)
    (cost vp vu nn (le_refl (2^(4*u)))) rfl inc cheap thin
    (show 0 < (2:ℕ)^(5*u) by positivity) (by omega) ex large' ht' hg mp room pay pp A B H I a c ha hc ac bc meet
    fa gb sf sg mf mg ea eb ?_
  intro x hx y hy
  have := anti x (hf hx) y (ig hy)
  omega
end UPoly
namespace UPoly
open UBound USlice Finset
lemma middle {n t d a v : ℕ}
    (dn : n=d+t) (ht : 4 ≤ t) (vp : 256 ≤ v)
    (av : 65536*v ≤ a) (au : a ≤ 2^v)
    (nn : n+2 ≤ 2^(2^v)) (th : t+1 ≤ 2^(2^v))
    (l : ℕ) (high : 2^(6*a) < l) (lt : l ≤ t) :
    ∃ j k : ℕ,
      (t+1)*2^(2^300*(2^v)^4)*(2*t*(t+1))^l ≤ 2^j ∧ 0 < k ∧ 20*k+1+20*k*2^v < l ∧
      2592*(j+20*k) ≤ (10*k)*(10*k) ∧ n+1 ≤ 2^(10*k) ∧ UFinal.Meet n t j (t/2) d (10*k) := by
  have ap : 64 ≤ a := by omega
  have room : 16384*1*(3*v) ≤ a := by omega
  have pv : 8 ≤ 3*v := by omega
  have va := au.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : v ≤ 3*v))
  obtain ⟨tk,width,drop,kl,_,rate,bill⟩ := UFinal.midprice vp av au high lt
  let k := l/2^(2*v)+1
  have kp : 0 < k := Nat.succ_pos _
  have small : 0+2 ≤ 2^(8*a*1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ 8*a*1 by omega)
  obtain ⟨pay,ct,_⟩ := ULoad.coreprice ap pv (show 0<1 by decide) va room tk kl small
  have vk : 2^v ≤ k := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : v ≤ 4*a)).trans kl
  have cn : n+1 ≤ 2^(10*k) := by
    exact (le_trans (by omega : n+1 ≤ n+2) nn).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨_,k,UFinal.score vp av th high.le,kp,drop,ct,cn,?_⟩
  let N := (n+2)^6
  haveI : NeZero N := ⟨by unfold N; positivity⟩
  have le : n ≤ N := by
    have h := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ 6 by decide)
    rw [pow_one] at h
    omega
  have space : 4*n^2 ≤ N := by
    calc
      _ ≤ 4*(n+2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (n+2)^4*(n+2)^2 := Nat.mul_le_mul_right _
        ((show 4 ≤ (2 : ℕ)^4 by decide).trans (Nat.pow_le_pow_left (by omega) _))
      _ = N := by rw [← pow_add]
  have bp : 0 < ((2:ℝ)^(60*v))⁻¹ := by positivity
  have pp : 0 < ((2:ℝ)^(a*k))⁻¹ := by positivity
  have kl' : 2^(4*(60*v)) ≤ k :=
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 4*(60*v) ≤ 4*a)).trans kl
  obtain ⟨sz,lp,cap,price,hs,lr,ld⟩ := gridprice vp av au lt tk kl width
  intro F anti A B H I a₀ c ha hc hf ig ac bc meet fa gb sf sg mf mg
  refine ulam_grid_orders_loss le space kp (by omega) rfl pay bp (UFinal.bsmall (by omega))
    (cost vp (by omega) nn kl') pp rate bill (by positivity) (by positivity) (by positivity)
    sz lp cap price hs lr ld A B H I a₀ c ha hc ac bc meet fa gb sf sg mf mg ?_
  intro x hx y hy
  have := anti x (hf hx) y (ig hy)
  omega
end UPoly
open UBound Finset

theorem ulam_polylog_anticode {n t d : ℕ} (dn : n=d+t)
    (growth : (Nat.log 2 (n+2)+2)^(2^50) ≤ t)
    (F : Fam n) (anti : Anti F d) (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (z : Word n), Q.card=d ∧ F=cylinder z Q := by
  classical
  by_cases dp : 0 < d
  · obtain ⟨u,v,hu,vp,us,au,tl,tu,nn⟩ := UPoly.params (show t ≤ n by omega) growth
    let a := 65536*v
    have ap : 64 ≤ a := by unfold a; omega
    have av : 65536*v ≤ a := le_rfl
    have vu : v ≤ u := by omega
    have th : t+1 ≤ 2^(2^v) := by omega
    have ht : 4 ≤ t :=
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ 7*u by omega)).trans tl
    have wide : 2^100*(2^v)^2 ≤ t := by
      rw [← pow_mul, ← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans tl
    obtain ⟨ju,stab⟩ := UFinal.finalSize vp av au us tl
    refine UFinal.iteration (U := 2^(6*a)) dn dp ht (show 0 < (2:ℕ)^v by positivity) (by omega) wide
      (le_refl _) (UFinal.tiny vp th) (by omega) (by omega)
      (UFinal.score vp av th le_rfl) stab (UPoly.last dn ht hu vp vu ap us tl tu nn ju)
      (UPoly.middle dn ht vp av au nn th) F anti big
  have zero : d = 0 := by omega
  subst d
  obtain ⟨z,hz⟩ := card_pos.mp ((show 0 < n.descFactorial 0 by simp).trans_le big)
  refine ⟨∅,z,card_empty, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨D,_,dc,agree⟩ := deletion x z univ
    have eq : D = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
      (dc.le.trans (dist_of_lcs (anti x hx z hz))))
    exact mem_cylinder.mpr (eq ▸ agree)
  · simpa only [card_cylinder,card_empty] using big
