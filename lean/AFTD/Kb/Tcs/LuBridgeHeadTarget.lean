import AFTD.Prelude
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuGirthCentralBridgeIff

/-!
# lu_bridge_head_target

Topic: graphs   Node: 538f1a0c3b3b

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Simultaneously imposing local data on both fractions of lu_bridge_completion_test.

Over a field let d>0, d+e=m, b≤m. For monic W of degree d, A below d, V below b and N of degree e there is a monic degree m polynomial M with X^b(X^m W−N)−(W(X^b+V)+X^b A)M below d+m. Use division by the monic W(X^b+V)+X^b A of degree d+b. The numerator is monic of degree d+m+b. Apply natDegree_divByMonic, leadingCoeff_divByMonic_of_monic and degree_modByMonic_lt.
-/

open Polynomial LUCurve in
lemma lu_bridge_head_target_low_of_degree_lt {F : Type} [Field F] {f : F[X]} {n : ℕ} (h : f.degree < ↑n) :
    Low f n := by
  intro i hi
  exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le h (WithBot.coe_le_coe.mpr hi))

open Polynomial LUCurve in
lemma lu_bridge_head_target_low_iff_degree_lt {F : Type} [Field F] (f : F[X]) (n : ℕ) :
    Low f n ↔ f.degree < (n : WithBot ℕ) := by
  constructor
  · intro h
    by_cases hf : f = 0
    · rw [hf, degree_zero]
      exact WithBot.bot_lt_coe n
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      exact h m hm
  · exact lu_bridge_head_target_low_of_degree_lt

open Polynomial LUCurve in
lemma lu_bridge_head_target_monic_add_of_degree_lt {R : Type*} [Semiring R] [Nontrivial R] {p q : R[X]}
    (hp : p.Monic) (h : q.degree < p.degree) : (p + q).Monic := by
  rw [Monic, leadingCoeff_add_of_degree_lt' h, hp]

open Polynomial LUCurve in
lemma lu_bridge_head_target_natDegree_add_of_degree_lt {R : Type*} [Semiring R] {p q : R[X]}
    (h : q.degree < p.degree) : (p + q).natDegree = p.natDegree := by
  have : (p + q).degree = p.degree := degree_add_eq_left_of_degree_lt h
  exact natDegree_eq_of_degree_eq this

open Polynomial LUCurve in
lemma lu_bridge_head_target_monic_sub_of_degree_lt {R : Type*} [Ring R] [Nontrivial R] {p q : R[X]}
    (hp : p.Monic) (h : q.degree < p.degree) : (p - q).Monic := by
  have hneg : (-q).degree < p.degree := by rwa [degree_neg]
  rw [sub_eq_add_neg]
  exact lu_bridge_head_target_monic_add_of_degree_lt hp hneg

open Polynomial LUCurve in
lemma lu_bridge_head_target_natDegree_sub_of_degree_lt {R : Type*} [Ring R] {p q : R[X]}
    (h : q.degree < p.degree) : (p - q).natDegree = p.natDegree := by
  have hneg : (-q).degree < p.degree := by rwa [degree_neg]
  rw [sub_eq_add_neg]
  have : (p + -q).degree = p.degree := degree_add_eq_left_of_degree_lt hneg
  exact natDegree_eq_of_degree_eq this

open Polynomial LUCurve in
lemma lu_bridge_head_target_degree_X_pow_mul_lt {F : Type*} [Field F] (b : ℕ) {A : F[X]} {d : ℕ}
    (ha : A.degree < ↑d) : (X^b * A).degree < ↑(b + d) := by
  rw [degree_mul, degree_X_pow]
  rcases eq_or_ne A 0 with rfl | hne
  · simp
  · have : ∃ k : ℕ, A.degree = ↑k := ⟨A.natDegree, degree_eq_natDegree hne⟩
    rcases this with ⟨k, hk⟩
    rw [hk] at ha ⊢
    norm_cast at ha ⊢
    omega

open Polynomial LUCurve in
lemma lu_bridge_head_target_monic_degree_eq {R : Type*} [Semiring R] [Nontrivial R] {p : R[X]} (hp : p.Monic) :
    p.degree = ↑p.natDegree :=
  degree_eq_natDegree hp.ne_zero

open Polynomial LUCurve in
theorem lu_bridge_head_target {F : Type} [Field F] {W A N V : F[X]} {m d e b : ℕ}
    (hd : 0 < d) (sum : d+e=m) (hb : b ≤ m)
    (mon : W.Monic) (deg : W.natDegree=d) (ha : Low A d) (hv : Low V b)
    (hn : N.degree=↑e) :
    ∃ M : F[X], M.Monic ∧ M.natDegree=m ∧
      Low (X^b*(X^m*W-N)-(W*(X^b+V)+X^b*A)*M) (d+m) := by
  set num := X^b * (X^m * W - N)
  set den := W * (X^b + V) + X^b * A
  -- Properties of den
  have V_deg : V.degree < ↑b := (lu_bridge_head_target_low_iff_degree_lt V b).mp hv
  have Xb_V_mon : (X^b + V).Monic :=
    lu_bridge_head_target_monic_add_of_degree_lt (monic_X_pow b) (by rw [degree_X_pow]; exact V_deg)
  have Xb_V_nat : (X^b + V).natDegree = b := by
    rw [lu_bridge_head_target_natDegree_add_of_degree_lt (by rw [degree_X_pow]; exact V_deg), natDegree_X_pow]
  have W_Xb_V_mon : (W * (X^b + V)).Monic := mon.mul Xb_V_mon
  have W_Xb_V_nat : (W * (X^b + V)).natDegree = d + b := by
    rw [mon.natDegree_mul Xb_V_mon, deg, Xb_V_nat]
  have W_Xb_V_deg : (W * (X^b + V)).degree = ↑(d + b) := by
    rw [lu_bridge_head_target_monic_degree_eq W_Xb_V_mon, W_Xb_V_nat]
  have A_deg : A.degree < ↑d := (lu_bridge_head_target_low_iff_degree_lt A d).mp ha
  have Xb_A_deg : (X^b * A).degree < ↑(b + d) := lu_bridge_head_target_degree_X_pow_mul_lt b A_deg
  have hlt_den : (X^b * A).degree < (W * (X^b + V)).degree := by
    rw [W_Xb_V_deg, add_comm]
    exact Xb_A_deg
  have den_mon : den.Monic := lu_bridge_head_target_monic_add_of_degree_lt W_Xb_V_mon hlt_den
  have den_nat : den.natDegree = d + b := by
    rw [show den = W * (X^b + V) + X^b * A from rfl,
        lu_bridge_head_target_natDegree_add_of_degree_lt hlt_den, W_Xb_V_nat]
  have den_deg : den.degree = ↑(d + b) := by
    rw [lu_bridge_head_target_monic_degree_eq den_mon, den_nat]

  -- Properties of num
  have mon_Xm_W : (X^m * W).Monic := (monic_X_pow m).mul mon
  have nat_Xm_W : (X^m * W).natDegree = m + d := by
    rw [(monic_X_pow m).natDegree_mul mon, natDegree_X_pow, deg]
  have deg_Xm_W : (X^m * W).degree = ↑(m + d) := by
    rw [lu_bridge_head_target_monic_degree_eq mon_Xm_W, nat_Xm_W]
  have hlt_N : N.degree < (X^m * W).degree := by
    rw [hn, deg_Xm_W]
    norm_cast
    omega
  have mon_sub : (X^m * W - N).Monic := lu_bridge_head_target_monic_sub_of_degree_lt mon_Xm_W hlt_N
  have nat_sub : (X^m * W - N).natDegree = m + d := by
    rw [lu_bridge_head_target_natDegree_sub_of_degree_lt hlt_N, nat_Xm_W]
  have num_mon : num.Monic := (monic_X_pow b).mul mon_sub
  have num_nat : num.natDegree = d + m + b := by
    rw [show num = X^b * (X^m * W - N) from rfl,
        (monic_X_pow b).natDegree_mul mon_sub, natDegree_X_pow, nat_sub]
    omega
  have num_deg : num.degree = ↑(d + m + b) := by
    rw [lu_bridge_head_target_monic_degree_eq num_mon, num_nat]

  -- Choose M
  use num /ₘ den
  refine ⟨?_, ?_, ?_⟩
  · -- Monic
    have hle : den.degree ≤ num.degree := by
      rw [den_deg, num_deg]
      norm_cast
      omega
    rw [Monic, leadingCoeff_divByMonic_of_monic den_mon hle, num_mon]
  · -- natDegree
    rw [natDegree_divByMonic num den_mon, num_nat, den_nat]
    omega
  · -- Low
    rw [show X^b * (X^m * W - N) - (W * (X^b + V) + X^b * A) * (num /ₘ den) = num %ₘ den by
          exact (modByMonic_eq_sub_mul_div num den).symm]
    have hrem : (num %ₘ den).degree < den.degree := degree_modByMonic_lt num den_mon
    have hden_le : den.degree ≤ (↑(d + m) : WithBot ℕ) := by
      rw [den_deg]
      norm_cast
      omega
    have hrem_lt : (num %ₘ den).degree < ↑(d + m) := lt_of_lt_of_le hrem hden_le
    exact lu_bridge_head_target_low_of_degree_lt hrem_lt
