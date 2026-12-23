import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpEvenTrial
import AFTD.Kb.Tcs.SphericalZonalTailEnergy
import AFTD.Kb.Tcs.SphericalDesignLpDualBound
import AFTD.Kb.Tcs.SphericalDesignLpBounded
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeries

/-!
# spherical_design_lp_four_moment_test

Topic: combinatorics   Node: 431646be6cb5

Provenance: original. Related work: OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Fix z>0. For all sufficiently large natural n and every d≥5 with n²≤2d and 0.99999 n²≤d≤n²+2 set α=z m_n/h_n², using monic zonal modes P_i with endpoint h_i and square mass m_i. Suppose W is a nonnegative rule on n+1 real nodes with x²≤512/n on its support, W(P_i P_j)=δ_ij m_i−α h_i h_j for i,j≤n, and W(P_(n+1)²)≤2048 m_n/n. If adding the atom α at 1 gives nonnegative P_0 P_(2n+s) moments for 1≤s≤4, then the unrestricted spherical design LP at strength 2n has supremum at most 1/α.
-/

namespace CompactRule
open EvenZonal Filter Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
lemma sqbound {x y z B u r : ℝ} {i : ℕ}
    (e : z=x*y-B*u) (xh : x^2 ≤ 512*r) (bh : B^2 ≤ 64*r^2)
    (rp : 0 < r) (yh : y^2 ≤ (2048*r)^(i+1)) (uh : u^2 ≤ (2048*r)^i) :
    z^2 ≤ (2048*r)^(i+2) := by
  have yb := mul_le_mul xh yh (sq_nonneg _) (by positivity)
  have ub := mul_le_mul bh uh (sq_nonneg _) (by positivity)
  rw [pow_succ (2048*r) i] at yb
  rw [e,pow_add]
  linarith only [yb,ub,sq_nonneg (x*y+B*u),show 0 ≤ r^2*(2048*r)^i by positivity]

lemma tiny {d n : ℕ} (hd : 5 ≤ d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d)
    {x : ℝ} (hx : x^2 ≤ 512/(n:ℝ)) (i : ℕ) (hi : i ≤ 3*n) :
    (spherical_zonal_term d i x)^2 ≤ (8192/(n:ℝ))^i := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have small (j : ℕ) (hj : j ≤ 3*n) :
      (P d j x)^2 ≤ (2048*(1/(n:ℝ)))^j ∧ (1/2:ℝ)^j ≤ h d j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [pzero hd,h]
      | succ j =>
        obtain ⟨p,l⟩ := ih j (by omega) (by omega)
        obtain ⟨a,b',u,al,_⟩ := bsmall hd (by omega : 4 ≤ n) hb j (by omega)
        constructor
        · cases j with
          | zero =>
            have t := step hd 0 x
            simp [pzero hd,b,B] at t
            rw [← t,pow_one]
            linarith [show 2048*(1/(n:ℝ)) = 4*(512/n) by ring,sq_nonneg x]
          | succ j =>
            have z := step hd (j+1) x
            rw [Nat.add_sub_cancel] at z
            refine sqbound (i:=j) (x:=x) (y:=P d (j+1) x) (B:=b d (j+1)) (u:=P d j x) (by linear_combination -z) (by rw [mul_one_div]; exact hx) ?_
              (by positivity) p (ih j (by omega) (by omega)).1
            have w := pow_le_pow_left₀ a (b'.trans u) 2
            linarith [show (8/(n:ℝ))^2=64*(1/n)^2 by ring]
        · rw [h,pow_succ']
          exact mul_le_mul al l (by positivity) (apos hd _).le
  obtain ⟨sq,hh⟩ := small i hi
  have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2)
    (sq_nonneg (spherical_zonal_term d i x))
  rw [P,mul_pow] at sq
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((1/2:ℝ)^i)^2)
  apply (l.trans sq).trans
  rw [← pow_mul,mul_comm i, pow_mul,← mul_pow]
  exact le_of_eq (by congr 1; ring)

lemma tail {d n : ℕ} (hd : 5 ≤ d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d)
    {α : ℝ} (ha : 0 < α) (small : (8192/(n:ℝ))^(2*n+n/100000) ≤ α^2/10)
    {x : ℝ} (hx : x^2 ≤ 512/(n:ℝ)) :
    ∀ k, 2*n+n/100000 < k → |spherical_zonal_term d k x| ≤ α := by
  let m := 2*n+n/100000
  have np : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have xu : x^2 ≤ 1/2 := hx.trans ((div_le_iff₀ p).mpr (by linarith))
  have x1 : |x| < 1 := by nlinarith [sq_abs x]
  have e := (tiny hd hn hb hx m (by unfold m; omega)).trans small
  have f := tiny hd hn hb hx (m+1) (by unfold m; omega)
  have r : 8192/(n:ℝ) ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  rw [pow_succ] at f
  have g := f.trans ((mul_le_of_le_one_right (by positivity : 0 ≤ (8192/(n:ℝ))^m) r).trans small)
  apply (spherical_zonal_tail_energy d (by omega) x x1 α ha).2 m
  let y := spherical_zonal_term d m x
  let z := spherical_zonal_term d (m+1) x
  have b : (x*z)^2 ≤ α^2/10 := by rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith : x^2 ≤ 1)).trans g
  change (1-x^2)*z^2 + (y-x*z)^2 ≤ (1-x^2)*α^2
  change y^2 ≤ α^2/10 at e
  change z^2 ≤ α^2/10 at g
  linarith [mul_le_mul_of_nonneg_right xu (sq_nonneg α),sq_nonneg (y+x*z),sq_nonneg (x*z)]

lemma dimension_bound {d n : ℕ} (hd : 5 ≤ d) (hn : 4 ≤ n) (hu : d ≤ n^2+2) :
    h d n^2 / mass d n ≤ (4*Real.exp 1*n)^n := by
  have dp : (5:ℝ) ≤ d := by exact_mod_cast hd
  have np : (4:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have q : 0 < (d:ℝ)+n-2 := by linarith
  have cs : ((d+n-2).choose n : ℝ) ≤ (2*Real.exp 1*n)^n := by
    apply (Nat.choose_le_pow_div _ _).trans
    rw [Nat.cast_sub (by omega)]
    push_cast
    have dh : (d:ℝ) ≤ (n:ℝ)^2+2 := by exact_mod_cast hu
    have upper : (d:ℝ)+n-2 ≤ 2*n*n := by nlinarith
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ q.le upper n)
      (by positivity : 0 ≤ (n.factorial:ℝ))).trans
    calc
      _ = (2*(n:ℝ))^n * ((n:ℝ)^n/n.factorial) := by rw [mul_pow,mul_div_assoc]
      _ ≤ (2*(n:ℝ))^n * Real.exp n :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ p.le n) (by positivity)
      _ = _ := by rw [show Real.exp (n:ℝ)=(Real.exp 1)^n by rw [← Real.exp_nat_mul, mul_one],← mul_pow]; congr 1; ring
  rw [dim hd, mul_div_assoc]
  apply (mul_le_mul cs (show ((d:ℝ)+2*n-2)/(d+n-2) ≤ 2 from
    (div_le_iff₀ q).mpr (by linarith)) (div_nonneg (by linarith) q.le) (by positivity)).trans
  rw [show 4*Real.exp 1*n=(2*Real.exp 1*n)*2 by ring,mul_pow (2*Real.exp 1*n) 2]
  exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ n)) (by positivity)
end
end CompactRule

namespace CompactRule
open EvenZonal Filter Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
def atom (d n : ℕ) (z : ℝ) := z / (h d n ^2 / mass d n)
lemma eventual_tail (z : ℝ) (hz : 0 < z) : ∀ᶠ n : ℕ in atTop, ∀ d, 5 ≤ d → d ≤ n^2+2 →
    (8192/(n:ℝ))^(2*n+n/100000) ≤ (atom d n z)^2/10 := by
  let C := 8192*(4*Real.exp 1)
  have c1 : 1 ≤ C := by unfold C; linarith [Real.add_one_le_exp 1]
  have cp : 0 < C := by linarith
  have H : Tendsto (fun n : ℕ => 8192/(n:ℝ)*C^400000) atTop (𝓝 0) := by
    have Q : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    simpa only [mul_zero,zero_mul,div_eq_mul_inv] using ((Q.const_mul 8192).mul_const (C^400000))
  filter_upwards [eventually_ge_atTop 1000000,
    H.eventually (gt_mem_nhds (by positivity : 0 < z^2/10)),
    H.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hz' h1
  intro d hd hu
  let m := n/100000
  have mp := mpos hd n
  have hp := hpos hd n
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have dp := dimension_bound hd (by omega : 4 ≤ n) hu
  have ep : 0 < h d n^2 / mass d n := by positivity
  have eq : (8192/(n:ℝ))^(2*n)*((4*Real.exp 1*n)^n)^2 = C^(2*n) := by
    rw [← pow_mul,mul_comm n 2,← mul_pow]
    rw [show 8192/(n:ℝ)*(4*Real.exp 1*n) = C by unfold C; field_simp]
  have powle : (8192/(n:ℝ)*C^400000)^m ≤ z^2/10 := by
    apply le_trans _ hz'.le
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity) h1.le
      (show 1 ≤ m by unfold m; omega)
  unfold atom
  rw [div_pow z,div_right_comm,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (8192/(n:ℝ))^(2*n+m)*((4*Real.exp 1*n)^n)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep.le dp 2) (by positivity)
    _ = (8192/(n:ℝ))^m*C^(2*n) := by
      rw [pow_add,← eq]; ring
    _ ≤ (8192/(n:ℝ)*C^400000)^m := by
      rw [mul_pow (8192/(n:ℝ)) (C^400000),← pow_mul C]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c1 (by unfold m; omega)) (by positivity)
    _ ≤ _ := powle
end
end CompactRule

namespace CompactRule
open EvenZonal Finset
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500

variable {ι : Type} [Fintype ι]
lemma CS (w x : ι → ℝ) (hw : ∀ l, 0 ≤ w l) (d i j : ℕ) :
    W w x d i j ^2 ≤ W w x d i i * W w x d j j := by
  unfold W
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro l _; rw [← sq]; exact mul_nonneg (hw l) (sq_nonneg _)
  · intro l _; rw [← sq]; exact mul_nonneg (hw l) (sq_nonneg _)
  · intro l _; exact le_of_eq (by ring)

lemma square_decay (w x : ι → ℝ) (hw : ∀ l, 0 ≤ w l) {d n : ℕ}
    (hd : 5 ≤ d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d)
    (nodes : ∀ l, w l ≠ 0 → x l ^ 2 ≤ 512/n)
    (base : W w x d n n ≤ mass d n) (one : W w x d (n+1) (n+1) ≤ (2048/n)*mass d n) :
    ∀ s ≤ n, W w x d (n+s) (n+s) ≤ (2048/(n:ℝ))^s*mass d n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    rcases s with _|(_|s)
    · simpa using base
    · simpa using one
    have v := ih s (by omega) (by omega)
    have u := ih (s+1) (by omega) (by omega)
    let i := n+s+1
    obtain ⟨bp,bl,bu,_⟩ := bsmall hd (by omega : 4 ≤ n) hb i (by unfold i; omega)
    have z : W w x d (i+1) (i+1) ≤
        2*(512/n)*W w x d i i + 2*(8/n)^2*W w x d (n+s) (n+s) := by
      unfold W
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro l _
      by_cases h : w l = 0
      · simp [h]
      have p := step hd i (x l)
      rw [show i-1=n+s by unfold i; omega] at p
      rw [show P d (i+1) (x l)=x l*P d i (x l)-b d i*P d (n+s) (x l) by linear_combination -p]
      have a := mul_le_mul_of_nonneg_right (nodes l h)
        (mul_nonneg (hw l) (sq_nonneg (P d i (x l))))
      have b' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp (bl.trans bu) 2)
        (mul_nonneg (hw l) (sq_nonneg (P d (n+s) (x l))))
      linarith only [a,b',mul_nonneg (hw l)
        (sq_nonneg (x l*P d i (x l)+b d i*P d (n+s) (x l)))]
    rw [← Nat.add_assoc] at u
    change W w x d (i+1) (i+1) ≤ _
    apply z.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*(512/(n:ℝ))))
      (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 2*(8/(n:ℝ))^2))).trans
    rw [pow_succ (2048/(n:ℝ)) s, pow_succ (2048/(n:ℝ)) (s+1),pow_succ (2048/(n:ℝ)) s]
    have mp := mpos hd n
    rw [show 512/(n:ℝ)=64*(8/n) by ring,show 2048/(n:ℝ)=256*(8/n) by ring]
    linarith only [show 0 ≤ (256*(8/(n:ℝ)))^s * mass d n * (8/n)^2 by positivity]

lemma hclose {d n : ℕ} (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d)
    (s : ℕ) (hs : s ≤ n) :
    1 - s*(8/(n:ℝ)) ≤ h d (n+s) / h d n ∧ h d (n+s)/h d n ≤ 1 := by
  induction s with
  | zero => simp [(hpos hd n).ne']
  | succ s ih =>
    obtain ⟨l,u⟩ := ih (by omega)
    have a := hpos hd n
    have a' := hpos hd (n+s)
    have y := (bsmall hd hn hb (n+s) (by omega)).2.2
    have eq : 1-A d (n+s)=B d (n+s) := by
      have dp : (5:ℝ) ≤ d := by exact_mod_cast hd
      unfold A B
      field_simp (disch := (first | positivity | linarith))
      ring
    rw [← Nat.add_assoc,h,mul_div_assoc,Nat.cast_succ]
    have f := mul_le_mul_of_nonneg_right y.1 (div_pos a' a).le
    rw [← eq] at f
    have g := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 8/(n:ℝ))
    exact ⟨by linarith, (mul_le_of_le_one_left (div_pos a' a).le y.2.2).trans u⟩

lemma center_close (w x : ι → ℝ) (hw : ∀ l, 0 ≤ w l) {d n : ℕ}
    (hd : 5 ≤ d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d) (z : ℝ) (hz : 0 < z)
    (nz : 2048/(n:ℝ) ≤ (0.005*z)^2)
    (dec : ∀ s ≤ n, W w x d (n+s) (n+s) ≤ (2048/(n:ℝ))^s*mass d n) :
    ∀ s, 1 ≤ s → s ≤ n/100000 →
      |M w x (atom d n z) d n (n+s)/(z*mass d n) - 1| ≤ 0.01 := by
  intro s hs su
  have np : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have mp := mpos hd n
  have hp := hpos hd n
  have upper : (2048/(n:ℝ))^s ≤ (0.005*z)^2 := by
    apply le_trans _ nz
    simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ 2048/(n:ℝ))
      ((div_le_iff₀ p).mpr (by linarith) : 2048/(n:ℝ) ≤ 1) hs
  have c : |W w x d n (n+s)/(z*mass d n)| ≤ 0.005 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < z*mass d n),div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (CS w x hw d n (n+s)).trans
    apply (mul_le_mul (show W w x d n n ≤ mass d n by simpa using dec 0 (by omega))
      (dec s (by omega)) (sum_nonneg (fun l _ => mul_nonneg (hw _) (mul_self_nonneg _))) mp.le).trans
    linarith only [mul_le_mul_of_nonneg_right upper (sq_nonneg (mass d n))]
  have e : M w x (atom d n z) d n (n+s)/(z*mass d n) =
      W w x d n (n+s)/(z*mass d n) + h d (n+s)/h d n := by
    unfold M atom
    field_simp
  obtain ⟨l,u⟩ := hclose hd (by omega : 4 ≤ n) hb s (by omega)
  have a : s*(8/(n:ℝ)) ≤ 0.005 := by
    have : (s:ℝ)*100000 ≤ n := by exact_mod_cast (show s*100000 ≤ n by omega)
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith
  rw [e,abs_le]
  obtain ⟨cl,cu⟩ := abs_le.mp c
  constructor <;> linarith
end
end CompactRule

namespace CompactRule
open EvenZonal Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {ι : Type} [Fintype ι]

lemma cap (w x : ι → ℝ) (hw : ∀ l, 0 ≤ w l) {d n : ℕ} (hd : 5 ≤ d)
    (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d) {α : ℝ} (ha : 0 < α)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j)
    (nodes : ∀ l, w l ≠ 0 → x l ^ 2 ≤ 512/n)
    (small : (8192/(n:ℝ))^(2*n+n/100000) ≤ α^2/10)
    (high : ∀ k, 2*n < k → k ≤ 2*n+n/100000 → 0 ≤ μ w x α d k) :
    sSup (spherical_design_lp_values d (2*n)) ≤ 1/α := by
  have np : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have s : ∑ l, w l = 1-α := by
    simpa only [W,pzero hd,one_mul,mul_one,G,if_true,mass,h] using base 0 (by omega) 0 (by omega)
  let a : Option ι → ℝ := fun l => l.elim α w
  let y : Option ι → ℝ := fun l => l.elim 1 (fun i => if w i=0 then 0 else x i)
  have pos (l : Option ι) (_ : l ∈ univ) : 0 ≤ a l ∧ |y l| ≤ 1 := by
    cases l with
    | none => exact ⟨ha.le,by simp [y]⟩
    | some i =>
      refine ⟨hw i,?_⟩
      by_cases e : w i = 0
      · simp [y,e]
      have r := (nodes i e).trans ((div_le_iff₀ p).mpr (by linarith) : 512/(n:ℝ) ≤ 1)
      simp only [y,Option.elim_some,if_neg e]
      nlinarith [sq_abs (x i)]
  have mass1 : ∑ l, a l = 1 := by rw [Fintype.sum_option]; change α+(∑ i,w i)=1; linarith
  have mom (k : ℕ) (hk : 1 ≤ k) :
      let u := ∑ l, a l * spherical_zonal_term d k (y l)
      0 ≤ u ∧ (k ≤ 2*n → u = 0) := by
    intro u
    have eq : u = α + ∑ l, w l * spherical_zonal_term d k (x l) := by
      unfold u
      rw [Fintype.sum_option]
      simp only [a,y,Option.elim_none,Option.elim_some,(spherical_zonal_term_one d k (by omega)).1,mul_one]
      congr 1
      apply sum_congr rfl
      intro l _
      by_cases e : w l = 0 <;> simp [e]
    by_cases cut : k ≤ 2*n+n/100000
    · have r : μ w x α d k = h d k*u := by
        rw [eq,μ,M,W,mul_add,mul_sum]
        simp only [pzero hd,h,one_mul]
        rw [add_comm]
        congr 1
        · ring
        · apply sum_congr rfl; intro l _; unfold P; ring
      by_cases low : k ≤ 2*n
      · have e := (exactLow w x α hd base).2 k hk low
        rw [r] at e
        have v := (mul_eq_zero.mp e).resolve_left (hpos hd k).ne'
        exact ⟨v.ge,fun _ => v⟩
      have h := high k (by omega) cut
      rw [r] at h
      exact ⟨nonneg_of_mul_nonneg_right h (hpos hd k),fun h => (low h).elim⟩
    refine ⟨?_,fun h => by omega⟩
    rw [eq]
    have e : ∑ l, w l * (-α) ≤ ∑ l, w l * spherical_zonal_term d k (x l) := by
      apply sum_le_sum
      intro l hl
      by_cases h : w l = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (tail hd hn hb ha small (nodes l h) k
        (by omega))).1 (hw l)
    rw [← sum_mul,s] at e
    nlinarith
  apply csSup_le ⟨1,(spherical_design_lp_bounded d _ (by omega)).1⟩
  intro r hr
  have eff := spherical_design_lp_dual_bound d (2*n) (by omega) univ a y pos mass1 mom r hr
  have rp : 0 ≤ r := by
    obtain ⟨m,f,_,_,e,rfl⟩ := hr
    exact e 1 (by simp)
  have atomle : α ≤ ∑ i, if y i = 1 then a i else 0 := by
    rw [Fintype.sum_option]
    simp only [a,y,Option.elim_none,Option.elim_some,if_true]
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun i _ => by split_ifs <;> first | exact hw i | exact le_rfl)
  exact (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact
    (mul_le_mul_of_nonneg_right atomle rp).trans eff)
end
end CompactRule

open EvenZonal Filter in
theorem spherical_design_lp_four_moment_test (z : ℝ) (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 5 ≤ d → n^2 ≤ 2*d →
      0.99999*(n:ℝ)^2 ≤ d → d ≤ n^2+2 →
      let α := z / (h d n ^2 / mass d n)
      ∀ w x : Fin (n+1) → ℝ, (∀ l, 0 ≤ w l) → (∀ l, w l ≠ 0 → x l ^ 2 ≤ 512/n) →
        let W (i j : ℕ) := ∑ l, w l * (P d i (x l)*P d j (x l))
        (∀ i ≤ n, ∀ j ≤ n, W i j = (if i=j then mass d i else 0)-α*h d i*h d j) →
        W (n+1) (n+1) ≤ (2048/n)*mass d n →
        (∀ s, 1 ≤ s → s ≤ 4 → 0 ≤ W 0 (2*n+s) + α*(h d 0*h d (2*n+s))) →
        sSup (spherical_design_lp_values d (2*n)) ≤ 1/α := by
  have T : Tendsto (fun n : ℕ => 2048/(n:ℝ)) atTop (nhds 0) := by
    simpa only [mul_zero,div_eq_mul_inv] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2048
  filter_upwards [CompactRule.eventual_tail z hz,eventually_ge_atTop (1000000:ℕ),
    T.eventually (gt_mem_nhds (by positivity : 0 < (0.005*z)^2))] with n small hn nz
  intro d hd hb lo hi α w x hw nodes W base one four
  have mp := mpos hd n
  have hp := hpos hd n
  have ha : 0 < α := by unfold α; positivity
  have high := show (d:ℝ) ≤ (n:ℝ)^2+2 by exact_mod_cast hi
  apply CompactRule.cap w x hw hd hn hb ha base nodes (small d hd hi)
  have b : W n n ≤ mass d n := by
    rw [base n le_rfl n le_rfl,if_pos rfl]
    exact sub_le_self _ (by positivity)
  have dec := CompactRule.square_decay w x hw hd hn hb nodes b one
  have c := CompactRule.center_close w x hw hd hn hb z hz nz.le dec
  intro k hk ku
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk.le
  by_cases h : s ≤ 4
  · exact four s (by omega) h
  exact CompactRule.middle w x α hd hn hb lo high base (mul_pos hz mp) c s (by omega) (by omega)
