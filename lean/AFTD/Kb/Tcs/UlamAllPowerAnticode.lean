import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPowerParameters
import AFTD.Kb.Tcs.UlamFrequentSuborder
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict

/-!
# ulam_all_power_anticode

Topic: combinatorics   Node: 1cc8349a007b

Provenance: original. Related work: IN-3847, OP-4544. Growing common subsequence case of arXiv:2403.02276 Conjecture 1, improving the sufficient threshold asked for in arXiv:2612.40620 Section 6 Problem 2 with equality classification as in Theorem 1.2.

For every real ε > 0 there is a natural n₀ such that for all natural numbers n,t,d with n ≥ n₀, n = d+t and n^ε ≤ t (real power), the following holds. Let F be a finite set of permutations on Fin n, viewed as maps from positions to labels. Suppose that every two members have a longest common subsequence of length at least n−d, and that |F| is at least n descending d, the falling factorial. Then there are a subset Q of Fin n of size d and a permutation z of Fin n such that F is exactly the set of all permutations agreeing with z in the relative order of all labels outside Q. Relative order compares inverse images of labels.
-/

namespace UFinal

private lemma ratio_round {m d : ℕ} (dp : 0 < d) (large : 1 ≤ m/d) :
    m ≤ 2*(m/d)*d := by
  have hi : m < (m/d+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  exact hi.le.trans (Nat.mul_le_mul_right d (by omega))

private lemma ratio_log {P n t u : ℕ} (tp : 0 < t) (np : n ≤ t^P)
    (eq : u = Nat.log 2 t / 7) (up : 64 ≤ u) :
    2^(7*u) ≤ t ∧ t ≤ 2^(8*u) ∧ n+2 ≤ 2^(8*u*(P+1)) := by
  have lo : 2^(7*u) ≤ t :=
    (Nat.pow_le_pow_right (by decide) (show 7*u ≤ Nat.log 2 t by omega)).trans
      (Nat.pow_log_le_self _ tp.ne')
  have hi : t ≤ 2^(8*u) :=
    (Nat.lt_pow_of_log_lt (by decide : 1 < 2) (show Nat.log 2 t < 8*u by omega)).le
  have three : 3 ≤ 2^(8*u) :=
    (show 3 ≤ (2 : ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have pos : 0 < ((2 : ℕ)^(8*u))^P := by positivity
  refine ⟨lo, hi, ?_⟩
  calc
    n+2 ≤ (2^(8*u))^P+2 := Nat.add_le_add_right (np.trans (Nat.pow_le_pow_left hi P)) _
    _ ≤ (2^(8*u))^P*3 := by omega
    _ ≤ (2^(8*u))^P*2^(8*u) := Nat.mul_le_mul_left _ three
    _ = 2^(8*u*(P+1)) := by rw [pow_mul 2 (8*u) (P+1), pow_succ]

lemma parameters (P : ℕ) : ∃ T : ℕ, ∀ n t : ℕ, T ≤ t → n ≤ t^P →
    ∃ u v a R W : ℕ, 64 ≤ u ∧ 256 ≤ v ∧ 64 ≤ a ∧ 1 ≤ R ∧ 1 ≤ W ∧
      262144*R*a ≤ u ∧ 65536*W*v ≤ a ∧ 2^(7*u) ≤ t ∧ t ≤ 2^(8*u) ∧
      n+2 ≤ 2^(8*u*R) ∧ 8*u*R ≤ 8*a*W ∧ 8*a*W ≤ 2^v := by
  let R := P+1
  let D := 262144*R
  let W := 2*D*R
  let C := 65536*W
  let V := 256+C*W
  have rp : 0 < R := Nat.succ_pos _
  have dp : 0 < D := Nat.mul_pos (by decide) rp
  have wp : 0 < W := Nat.mul_pos (Nat.mul_pos (by decide) dp) rp
  have cp : 0 < C := Nat.mul_pos (by decide) wp
  -- Choose the threshold so all three integer divisions retain the required lower bounds.
  refine ⟨2^(V*C*D*7), ?_⟩
  intro n t ht np
  let u := Nat.log 2 t / 7
  let a := u/D
  let v := a/C
  have umin : V*C*D ≤ u := (Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr
    (Nat.le_log_of_pow_le (by decide) ht)
  have amin : V*C ≤ a := (Nat.le_div_iff_mul_le dp).mpr umin
  have vmin : V ≤ v := (Nat.le_div_iff_mul_le cp).mpr amin
  have vp : 256 ≤ v := (Nat.le_add_right _ _).trans vmin
  have room : C*W ≤ v := (Nat.le_add_left _ _).trans vmin
  have v64 : 64 ≤ v := le_trans (by decide : 64 ≤ 256) vp
  have ap : 64 ≤ a := v64.trans (Nat.div_le_self a C)
  have up : 64 ≤ u := ap.trans (Nat.div_le_self u D)
  have tp : 0 < t := lt_of_lt_of_le (pow_pos (by decide) _) ht
  obtain ⟨lo, hi, size⟩ := ratio_log (u := u) tp np rfl up
  refine ⟨u, v, a, R, W, up, vp, ap, rp, wp, ?_, ?_, lo, hi, size, ?_, ?_⟩
  · change D*a ≤ u
    rw [mul_comm]
    exact Nat.div_mul_le_self u D
  · change C*v ≤ a
    rw [mul_comm]
    exact Nat.div_mul_le_self a C
  · have ua : u ≤ 2*a*D := ratio_round dp (le_trans (by decide : 1 ≤ 64) ap)
    calc
      8*u*R ≤ 8*(2*a*D)*R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left 8 ua)
      _ = 8*a*W := by unfold W; ac_rfl
  · have av : a ≤ 2*v*C := ratio_round cp (le_trans (by decide : 1 ≤ 64) v64)
    calc
      8*a*W ≤ 8*(2*v*C)*W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 8 av)
      _ = 16*v*(C*W) := by ring
      _ ≤ 16*v*v := Nat.mul_le_mul_left _ room
      _ = 16*v^2 := by rw [pow_two, mul_assoc]
      _ ≤ 64*v^2 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 2^v := UFrequent.power v64

end UFinal

theorem ulam_all_power_anticode :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n t d : ℕ, n₀ ≤ n → n = d+t → (n:ℝ)^ε ≤ (t:ℝ) →
      ∀ F : UBound.Fam n, UBound.Anti F d → n.descFactorial d ≤ F.card →
        ∃ (Q : UBound.Pool n) (z : UBound.Word n), Q.card=d ∧ F=UBound.cylinder z Q := by
  intro ε ep
  obtain ⟨P,high⟩ := exists_nat_ge (1/ε)
  have power : 1 ≤ ε*(P:ℝ) := by simpa [mul_comm] using (div_le_iff₀ ep).mp high
  obtain ⟨T,ready⟩ := UFinal.parameters P
  refine ⟨T^P+1,?_⟩
  intro n t d lower dn exp F anti size
  have np : 1 ≤ n := by omega
  have bound : n ≤ t^P := by
    have real : (n:ℝ) ≤ (t:ℝ)^P := calc
      _ = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (n:ℝ)^(ε*(P:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast np) power
      _ = ((n:ℝ)^ε)^P := by rw [Real.rpow_mul (by positivity),Real.rpow_natCast] 
      _ ≤ _ := pow_le_pow_left₀ (by positivity) exp P
    exact_mod_cast real
  have tl : T ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le P
    omega
  obtain ⟨u,v,a,R,W,up,vp,ap,rp,wp,large,cap,lo,hi,nn,shift,logn⟩ := ready n t tl bound
  exact ulam_power_parameters dn up vp ap rp wp large cap lo hi nn shift logn F anti size
