import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252EdgeShortMoments
import AFTD.Kb.Tcs.SphericalDesignLpTwoModeInterior
import AFTD.Kb.Tcs.Op4252BandDiagonalEstimate
import AFTD.Kb.Tcs.Op4252TwoModeParameters
import AFTD.Kb.Tcs.SphericalDesignLpTwoModeSignTest
import AFTD.Kb.Tcs.SphericalDesignLpFourMomentTest
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpTwoZeroRule
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spherical_design_lp_two_mode_eventually

Topic: combinatorics   Node: 63d9a24f760c

Provenance: original. Related work: OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

For all sufficiently large natural n and every natural d with n²≤2d and d≤n²−2, there exists a real sequence f on the natural numbers with f_0=1, f_k≥0 for 1≤k≤2n, f_(2n+1)=f_(2n+2)=0 and f_(2n+3),f_(2n+4) strictly negative. Its zonal series F=spherical_zonal_series d (2n+4) f is nonnegative on [−1,1] and F(1) is a greatest element of spherical_design_lp_values d (2n), allowing tests of arbitrary finite degree.
-/

namespace BandDiag
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
lemma late_endpoint {ρ : ℝ} (rl : 1 ≤ ρ) (ru : ρ ≤ 2) {s : ℕ} (hs : 11≤ s) :
    1/15 ≤ (lower ρ s).val 1 := by
  have hp : 0 ≤ 2-ρ := by linarith
  have p : 0 ≤ ρ := by linarith
  have h : ¬ s≤10 := by omega
  simp only [lower,if_neg (by omega : ¬s ≤ 2),if_neg (by omega : ¬s ≤ 4),
    if_neg (by omega : ¬s ≤ 6),if_neg (by omega : ¬s ≤ 8),if_neg h,Curve.val]
  linarith only [hp,mul_nonneg hp (sq_nonneg (2-ρ)),show 0 ≤ (2-ρ)^5 by positivity,
    mul_nonneg hp p,mul_nonneg (show 0≤(2-ρ)^3 by positivity) (show 0≤2+ρ by linarith),
    mul_nonneg (sq_nonneg (2-ρ)) (show 0 ≤ 2*ρ-2 by linarith),sq_nonneg (2-ρ),
    show 0 ≤ (2-ρ)^4 by positivity]

lemma compare_late {ρ δ q : ℝ} {n m : ℕ} (rl : 1≤ρ) (ru : ρ≤2)
    (dp : 0<δ) (du : δ≤1/1024) (qp : 0<q) (qu : 1000000*q ≤ δ)
    (nq : n*q=1) (X : ℕ → ℕ → ℝ)
    (base : ∀ s, 1 ≤ s → s ≤ m → |X s 0-(if s≤2 then 1/ρ else 1)| ≤ δ)
    (start : ∀ s, 1 ≤ s → s ≤ 2 → s ≤ m → ∀ i, i≤n → X s i=X s 0)
    (step : ∀ s, 3 ≤ s → s ≤ m → ∀ i, i<n →
      ∃ a b : ℝ, |a| ≤ 8*q ∧ |b| ≤ 8*q ∧ |a-b-2*ρ*((i+1:ℕ)*q)*q| ≤ δ/1000*q ∧
        (i+1=n → b=0) ∧ X s (i+1)-X s i = -a*X (s-2) (i+1)+b*X (s-2) (i+2)) :
    ∀ s, 11≤ s → s≤ m → 1/15 ≤ X s n+1024*δ := by
  have all (s : ℕ) (hs : 1 ≤ s) (hm : s≤ m) :
      (∀ i, i≤n → RangeOK ρ δ q s i (X s i)) ∧
      (∀ i, i<n → |X s (i+1)-X s i| ≤ 2000*q) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      have b := abs_le.mp (base s hs hm)
      by_cases tiny : s≤2
      · rw [if_pos tiny] at b
        constructor
        · intro i hi
          have h := (coord qp nq hi).1
          have w : 1 ≤ weight (i*q) := one_le_pow₀ (by linarith : 1≤1+i*q)
          rw [start s hs tiny hm i hi]
          simp only [RangeOK,upper,lower,if_pos tiny, if_pos (by omega : s≤10),
            Curve.val,zero_mul,sub_zero,add_zero]
          constructor <;> linarith only [b,mul_le_mul_of_nonneg_left w dp.le]
        intro i hi
        rw [start s hs tiny hm (i+1) hi,start s hs tiny hm i hi.le,sub_self,abs_zero]
        positivity
      rw [if_neg tiny] at b
      have h3 : 3 ≤ s := by omega
      obtain ⟨prev,diff⟩ := ih (s-2) (by omega) (by omega) (by omega)
      have pair (i : ℕ) (hi : i<n) :
          |X s (i+1)-X s i| ≤ 2000*q ∧
          |X s (i+1)-X s i+2*ρ*((i+1:ℕ)*q)*q*X (s-2) (i+1)| ≤ δ*q/4 := by
        obtain ⟨a,b,ha,hb,e,last,eq⟩ := step s h3 hm i hi
        have u := bound rl ru dp du qp nq hi (prev (i+1) hi)
        by_cases hn : i+1=n
        · rw [last hn,zero_mul,← zero_mul (X (s-2) (i+1))] at eq
          rw [last hn] at hb e
          exact reduce qp qu ha hb e u u (Or.inl rfl) eq
        have v := bound rl ru dp du qp nq (by omega : i+2 ≤ n) (prev (i+2) (by omega))
        exact reduce qp qu ha hb e u v (Or.inr (diff (i+1) (by omega))) eq
      refine ⟨?_,fun i hi => (pair i hi).1⟩
      intro i hi
      induction i with
      | zero =>
        simp only [RangeOK, Nat.cast_zero,zero_mul]
        have z : (lower ρ s).val 0 = 1 ∧ (upper ρ s).val 0 = 1 := by
          simp only [upper,lower,if_neg tiny]
          split_ifs <;> norm_num [Curve.val]
        rw [z.1,z.2,show weight 0=1 by norm_num [weight]]
        constructor <;> linarith
      | succ i h =>
        have t := h (by omega)
        have e : (↑(i+1)*q:ℝ)-q=i*q := by push_cast; ring
        apply propagate rl ru dp du qp qu h3 (by rw [← sub_nonneg,e]; positivity)
          (coord qp nq hi).2 _ (prev (i+1) hi) (pair i hi).2
        rw [e]; exact t
  intro s hs hm
  have h := ((all s (by omega) hm).1 n le_rfl).1
  rw [nq,show weight 1=1024 by norm_num [weight]] at h
  linarith only [late_endpoint rl ru hs,h]
end
end BandDiag

namespace BandDiag
open EvenZonal CompactRule
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200

lemma middle_late {ι : Type} [Fintype ι] (w x : ι → ℝ) (α : ℝ) {d n m : ℕ}
    (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (hm : m ≤ n)
    {ρ δ : ℝ} (hr : ρ=(n:ℝ)^2/d) (rl : 1 ≤ ρ) (ru : ρ ≤ 2)
    (dp : 0<δ) (du : δ≤1/1024) (qu : 1000000*(1/(n:ℝ)) ≤ δ)
    (se : 1000000*m*(1/(n:ℝ)) ≤ δ)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j)
    {Z : ℝ} (zp : 0 < Z)
    (center : ∀ s, 1 ≤ s → s ≤ m →
      |CompactRule.M w x α d n (n+s)/Z - (if s≤2 then 1/ρ else 1)| ≤ δ) :
    ∀ s, 11 ≤ s → s ≤ m → 1/15 ≤ μ w x α d (2*n+s)/Z+1024*δ := by
  let X := fun s r => CompactRule.M w x α d (n-r) (n+s+r)/Z
  let q := 1/(n:ℝ)
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have qp : 0<q := by unfold q; positivity
  have nq : n*q=1 := by unfold q; field_simp
  have const (s : ℕ) (hs : 1 ≤ s) (h2 : s ≤ 2) (_ : s ≤ m) (r : ℕ) (hr : r ≤ n) :
      X s r = X s 0 := by
    unfold X
    rw [firstTwo w x α hd base (n-r) (n+s+r) (by omega) (by omega) (by omega),
        if_neg (by omega : n-r ≠ n+s+r),firstTwo w x α hd base (n-0) (n+s+0)
          (by omega) (by omega) (by omega),if_neg (by omega : n-0 ≠ n+s+0),
        show n-r+(n+s+r)=n-0+(n+s+0) by omega]
  have step (s : ℕ) (hs : 3 ≤ s) (sm : s ≤ m) (r : ℕ) (hi : r < n) :
      ∃ a b' : ℝ, |a| ≤ 8*q ∧ |b'| ≤ 8*q ∧ |a-b'-2*ρ*((r+1:ℕ)*q)*q| ≤ δ/1000*q ∧
        (r+1=n → b'=0) ∧ X s (r+1)-X s r = -a*X (s-2) (r+1)+b'*X (s-2) (r+2) := by
    have ss : 1000000*s*q ≤ δ := by
      apply le_trans _ se
      change 1000000*s*q ≤ 1000000*m*q
      gcongr
    obtain ⟨a,b',e⟩ := drift hd hn hb (show q=1/(n:ℝ) from rfl) hr qu hs (sm.trans hm) ss hi
    refine ⟨_,_,a,b',e,?_,?_⟩
    · intro he; rw [he,Nat.sub_self]; simp [b,B]
    · have y := CompactRule.comm w x α hd (n-(r+1)) (n+s+r)
      rw [show n-(r+1)+1=n-r by omega, show n-(r+1)-1=n-(r+2) by omega,
        show n+s+r-1=n+(s-2)+(r+1) by omega,
        show n+s+r+1=n+s+(r+1) by omega] at y
      unfold X
      rw [show n+(s-2)+(r+2)=n+s+r by omega]
      linear_combination -y/Z
  have bd : ∀ s, 1 ≤ s → s ≤ m → |X s 0-(if s≤2 then 1/ρ else 1)| ≤ δ := by
    intro s hs h
    simpa [X] using center s hs h
  intro s hs sm
  have e := compare_late rl ru dp du qp qu nq X bd const step s hs sm
  simp only [X,Nat.sub_self,show n+s+n=2*n+s by omega] at e
  exact e
end
end BandDiag

namespace BandRule
open EvenZonal CompactRule Finset Filter Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5600

lemma high_late (n d m : ℕ) (hd : 5≤d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d)
    (hi : d ≤ n^2-2) (hm : m<n) {ρ δ : ℝ} (hr : ρ = (n:ℝ)^2/d)
    (rl : 1≤ρ) (ru : ρ≤2) (dp : 0<δ) (du : δ≤1/1024)
    (gap : 1024*δ ≤ 1/15)
    (dn : 1000000*(1/(n:ℝ))≤δ) (dt : ∀ t : ℝ, t^2 ≤ 64/(n:ℝ) → 1000000*t ≤ δ)
    (ds : (2048/(n:ℝ))^3 ≤ (δ/2*(1/n/8))^2) (dm : 1000000*m*(1/(n:ℝ)) ≤ δ)
    (tail : ∀ z : ℝ, 1/(n:ℝ)≤8*z → (8192/(n:ℝ))^(2*n+m) ≤ (atom d n z)^2/10)
    {p t q D v α : ℝ} (w x : Fin (n+1) → ℝ) (wp : ∀ i, 0≤w i)
    (pp : 0<p) (pa : p<A d n) (tl : B d (n+1)<t) (tsq : t^2 ≤ 64/(n:ℝ))
    (ap : 0<α) (vp : 0<v) (vl : v*(h d n/mass d n)=p+t)
    (hv : v*(1-α*K d n)=α*(h d (n+1)+t*h d n))
    (D0 : D = R d (2*n+4)-2*R d (n+1))
    (q0 : q = A d n*(p+t)-t*p-b d (n+1))
    (first : (D-b d (2*n+3)+B d n*p-A d n*t)*p=(1-t)*(q+b d (n+1)))
    (second : (D-b d (n+1)+B d n*p-A d n*t)*q+b d (n+1)*b d (n+2) =
      (1-t)*(D-b d (n+1)-b d (2*n+3))*p+b d n*p^2)
    (base : ∀ i≤n, ∀ j≤n, W w x d i j = G d α i j)
    (last : W w x d n (n+1) = G d α n (n+1) + (v*h d n-t*mass d n))
    (sq : W w x d (n+1) (n+1) = -t * W w x d n (n+1) + v*α*h d (n+1)*K d n)
    (root : ∀ l, w l ≠ 0 → P d (n+1) (x l)+t*P d n (x l)+v*ker d n (x l)=0)
    (m1 : μ w x α d (2*n+1)=p*mass d n) (m2 : μ w x α d (2*n+2)=q*mass d n) :
    ∀ k, 2*n+10<k → 0 ≤ MonicOrder.moment w x α d k := by
  have n4 : 4≤n := by omega
  have mp := mpos hd n
  have hp := hpos hd n
  let z := α*(h d n^2/mass d n)
  have zp : 0<z := by unfold z; positivity
  have ze := BandRule.scale hd vl hv (show z=α*(h d n^2/mass d n) from rfl)
  obtain ⟨zl,pay,pz,qz⟩ := premise hd n4 hb hi dp du dn (dt _ tsq) hr rl ru pp pa tl tsq zp ze D0 q0 first second
  have y : |v| *(h d n/mass d n) ≤ 2 := by
    rw [abs_of_pos vp,vl]
    linarith only [pa,(bsmall hd n4 hb n (by omega)).2.2.2.2,dt _ tsq,du]
  have nodes := fun i h => support64 hd n4 hb tsq y (root i h)
  have one := square w x hd vl (show z=α*(h d n^2/mass d n) from rfl) last sq pay
  have b : W w x d n n ≤ mass d n := by
    rw [base n le_rfl n le_rfl,G,if_pos rfl]
    exact sub_le_self _ (by positivity)
  have dec := square_decay w x wp hd hn hb nodes b one
  have cf := center w x wp hd hn hb hm.le dp dm ds zp zl rfl base pz qz m1 m2 dec
  intro k hk
  by_cases h : k≤2*n+m
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 2*n ≤ k by omega)
    have a := BandDiag.middle_late w x α hd n4 hb hm.le hr rl ru dp du dn dm base
      (mul_pos zp mp) cf s (by omega) (by omega)
    have u : 0 ≤ μ w x α d (2*n+s)/(z*mass d n) := by linarith only [gap,a]
    have hμ := (le_div_iff₀ (mul_pos zp mp)).mp u
    rw [zero_mul] at hμ
    rw [MonicOrder.convertμ hd] at hμ
    exact nonneg_of_mul_nonneg_right hμ (hpos hd _)
  have e : atom d n z = α := by unfold atom z; field_simp
  exact late n d m hd hn hb hm w x wp α ap base nodes (by rw [← e]; exact tail z zl) k (by omega)
end
end BandRule

open EvenZonal CompactRule MonicOrder Finset Filter Topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 6400

theorem spherical_design_lp_two_mode_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, n^2 ≤ 2*d → d ≤ n^2-2 →
      ∃ f : ℕ → ℝ, f 0 = 1 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 2*n → 0 ≤ f k) ∧
        f (2*n+1) = 0 ∧ f (2*n+2) = 0 ∧ f (2*n+3) < 0 ∧ f (2*n+4) < 0 ∧
        (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d (2*n+4) f z) ∧
        IsGreatest (spherical_design_lp_values d (2*n))
          (spherical_zonal_series d (2*n+4) f 1) := by
  obtain ⟨ε,he,hshort⟩ := op4252_edge_short_moments
  let δ : ℝ := 1/15360
  have dp : 0<δ := by unfold δ; norm_num
  have du : δ≤1/1024 := by unfold δ; norm_num
  filter_upwards [BandRule.thresholds dp du,hshort,spherical_design_lp_two_mode_interior ε he]
    with n H edgeRule rest
  obtain ⟨hn',dn,dt,ds,m,hm,dm,tail⟩ := H
  intro d hb hu
  have hn : 4≤n := by omega
  have hd : 12≤d := by nlinarith
  have h5 : 5≤d := by omega
  have nd : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  let ρ := (n:ℝ)^2/d
  have rl : 1≤ρ := (le_div_iff₀ nd).mpr (by rw [one_mul]; exact_mod_cast (show d≤n^2 by omega))
  have ru : ρ≤2 := (div_le_iff₀ nd).mpr (by exact_mod_cast hb)
  by_cases close : 2-ρ ≤ ε
  case neg => exact rest d ((div_le_iff₀ nd).mp (show ρ≤2-ε by linarith)) hu
  have gap : 1024*δ ≤ 1/15 := by unfold δ; norm_num
  obtain ⟨p,t,r,pp,pa,tp,tu,tb,rp,tl,tc,qp,first,second,eq,ep,up,gp⟩ :=
    op4252_two_mode_parameters (by omega : 8≤d) hn hb hu
  have tsq := (tc (by omega)).2
  let D := R d (2*n+4)-2*R d (n+1)
  let q := A d n*(p+t)-t*p-b d (n+1)
  let L := (p+t)*B d n
  let u := b d (n+1)+L-t
  let e := D+2*L+t^2+2*t*r-1-r
  have D0 : D = R d (2*n+4)-2*R d (n+1) := rfl
  have q0 : q = A d n*(p+t)-t*p-b d (n+1) := rfl
  have mp := mpos h5 n
  have hp := hpos h5 n
  have hn1 := hpos h5 (n+1)
  have kp : 0 ≤ K d n := sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (mpos h5 i).le)
  let v := (p+t)*mass d n/h d n
  have vp : 0 < v := by unfold v; positivity
  have vl : v*(h d n/mass d n) = p+t := by unfold v; field_simp
  let Z := h d (n+1)+t*h d n+v*K d n
  have zp : 0 < Z := by unfold Z; positivity
  let α := v/Z
  have ap : 0 < α := div_pos vp zp
  have small : α*K d (n+1) < 1 := by
    rw [K,sum_range_succ]
    change v/Z * (K d n+h d n^2/mass d n) < 1
    rw [div_mul_eq_mul_div,div_lt_iff₀ zp,one_mul,mul_add]
    have e : v*(h d n^2/mass d n) = (p+t)*h d n := by
      linear_combination h d n * vl
    unfold Z
    rw [h,e]
    linarith [mul_lt_mul_of_pos_right pa hp]
  have hv : v*(1-α*K d n) = α*(h d (n+1)+t*h d n) := by
    unfold α
    field_simp
    unfold Z
    ring
  obtain ⟨w,x,wp,base,last,roots,sq⟩ := rule (n:=n) h5 α t v ap.le small hv
  have rr := last n le_rfl
  rw [if_pos rfl] at rr
  obtain ⟨low,lows⟩ := exactLow w x α h5 base
  obtain ⟨m1,m2,m3,m4⟩ := finite_moments h5 hn w x α vl base rr roots D0 q0 first second
  have nodes := fun i hi => inside h5 hn pp pa tp tu vp vl (roots i hi)
  have conv (k : ℕ) : μ w x α d k = h d k * moment w x α d k := convertμ h5 k
  rw [conv,h,one_mul] at low
  have zero (k : ℕ) (z : μ w x α d k = 0) : moment w x α d k = 0 := by
    rw [conv] at z
    exact (mul_eq_zero.mp z).resolve_left (hpos h5 _).ne'
  have ml := fun k hk hl => zero k (lows k hk hl)
  have z3 := zero _ m3
  have z4 := zero _ m4
  have l1 : 0 < moment w x α d (2*n+1) := by
    apply pos_of_mul_pos_right _ (hpos h5 (2*n+1)).le
    rw [← conv,m1]; positivity
  have l2 : 0 < moment w x α d (2*n+2) := by
    apply pos_of_mul_pos_right _ (hpos h5 (2*n+2)).le
    rw [← conv,m2]; positivity
  let F := fun z => (e+1+r-r*z-z^2)*nodal d n t v z ^ 2
  have Fp (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ F z := by
    have za := abs_le.mp hz
    have z2 : z^2 ≤ 1 := by nlinarith
    exact mul_nonneg (by nlinarith [mul_le_mul_of_nonneg_left za.2 rp] :
      0 ≤ e+1+r-r*z-z^2) (sq_nonneg _)
  have F1 : 0 < F 1 := by
    have h : nodal d n t v 1 = Z := by
      rw [nodal,pone h5,pone h5]
      have c : CompactRule.ker d n 1 = K d n := by
        unfold CompactRule.ker K
        apply sum_congr rfl
        intro i _
        rw [pone h5]; ring
      rw [c]
    unfold F
    rw [h,show e+1+r-r*1-1^2=e by ring]
    positivity
  have F0 (i : Fin (n+1)) (hi : w i≠0) : F (x i)=0 := by
    simp only [F,nodal,roots i hi,zero_pow (by decide : 2≠0),mul_zero]
  have rep := primal h5 (by omega : 2 ≤ n) vp pp tp (show coeff d v n = p+t from vl)
    D0 (show L=(p+t)*B d n from rfl) (show u=b d (n+1)+L-t from rfl)
    (show e=D+2*L+t^2+2*t*r-1-r from rfl) rfl eq tb rp ep gp up
  obtain ⟨f,f0,fp,f1,f2,f3,f4,fz,contact,fv⟩ :=
    MonicOrder.normalize h5 ap low ml z3 z4 (show 0 < 2*t+r by positivity)
      (F:=F) rep Fp F1 F0
  have small (k : ℕ) (hk : 2*n<k) (hu : k ≤ 2*n+4) : 0 ≤ moment w x α d k := by
    rcases (by omega : k=2*n+1 ∨ k=2*n+2 ∨ k=2*n+3 ∨ k=2*n+4) with rfl|rfl|rfl|rfl
    · exact l1.le
    · exact l2.le
    · exact z3.ge
    · exact z4.ge
  have late := BandRule.high_late n d m h5 hn' hb hu hm rfl rl ru dp du gap dn dt ds dm
    (tail d h5 (by omega)) w x wp pp pa tl tsq ap vp vl hv D0 q0 first second base rr sq roots m1 m2
  have early := edgeRule d hd hb close p t q v α w x pp pa tp tu tsq q0 first second vl base rr roots
  have mh (k : ℕ) (hk : 2*n+4<k) : 0 ≤ moment w x α d k := by
    by_cases cut : 2*n+10<k
    · exact late k cut
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*n≤k)
    have v0 := early s (by omega) (by omega)
    rw [conv] at v0
    exact (pos_of_mul_pos_right v0 (hpos h5 _).le).le
  refine ⟨f,f0,fp,f1,f2,f3,f4,fz,?_⟩
  constructor
  · refine ⟨2*n+4,f,f0,?_,fz,rfl⟩
    intro k hk hu
    rcases (by omega : k=2*n+1 ∨ k=2*n+2 ∨ k=2*n+3 ∨ k=2*n+4) with rfl|rfl|rfl|rfl
    · exact f1.le
    · exact f2.le
    · exact f3.le
    · exact f4.le
  · rintro _ ⟨j,g,g0,gt,gz,rfl⟩
    apply le_of_mul_le_mul_left _ ap
    rw [fv]
    exact MonicOrder.upper h5 wp nodes low ml
      (fun k hk _ => if h : k ≤ 2*n+4 then small k hk h else mh k (by omega)) g g0 gt gz
