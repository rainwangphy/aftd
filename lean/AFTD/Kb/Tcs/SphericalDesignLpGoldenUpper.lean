import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.SphericalDesignLpFourMomentTest
import AFTD.Kb.Tcs.SphericalDesignLpEvenTrial
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.SphericalDesignLpGoldenLower
import AFTD.Kb.Tcs.Op4252TransitionInBand
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalDesignFisherNumber

/-!
# spherical_design_lp_golden_upper

Topic: combinatorics   Node: 0de7707ebcc1

Provenance: original. Related work: OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

For any positive real c and ε, for all sufficiently large natural n, putting d=n²+2−floor(c n), the unrestricted spherical design LP supremum at strength 2n divided by the even Fisher number is at most (c+sqrt(c²+4))/2 + ε.
-/

namespace CompactRule
open EvenZonal Finset Filter Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
def e1 (d n : ℕ) (z t L : ℝ) := -t*(L-t-z*A d n)+L*z*A d n*Y d n
def m2 (d n : ℕ) (z t L : ℝ) := z*A d n^2 + e1 d n z t L - b d (n+1)
def R3 (d n : ℕ) := R d (2*n+3)-R d (n+1)-R d (n+2)
def R4 (d n : ℕ) := R d (2*n+4)-R d (n+2)-R d (n+2)
def gap3 (d n : ℕ) (z t L : ℝ) := z*A d n^2*A d (n+1) - R3 d n*(L-t)
def gap4 (d n : ℕ) (z t L : ℝ) := z*A d n^2*A d (n+1)^2 -
  R4 d n*m2 d n z t L-b d (n+1)*b d (n+2)

structure Good (d n : ℕ) (z t L : ℝ) : Prop where
  small : z*(Y d n + 1) < 1
  balance : L*(1-z*Y d n) = z*(A d n + t)
  tsmall : t^2 ≤ 1/(n:ℝ)
  Lsmall : |L| ≤ 2
  energy : e1 d n z t L ≤ 2048/n
  first : 0 < L-t
  second : 0 < m2 d n z t L
  third : z ≤ n*gap3 d n z t L
  fourth : 0 ≤ n*gap4 d n z t L
  error : 2048^3/(n:ℝ) ≤ z^2

lemma build {d n : ℕ} (hd : 5 ≤ d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d)
    {z t L : ℝ} (hz : 0 < z) (good : Good d n z t L) :
    ∃ w x : Fin (n+1) → ℝ, (∀ l, 0 ≤ w l) ∧ (∀ l, w l ≠ 0 → x l ^ 2 ≤ 512/n) ∧
      (∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d (atom d n z) i j) ∧
      M w x (atom d n z) d n (n+1) = (L-t)*mass d n ∧
      W w x d (n+1) (n+1) = e1 d n z t L*mass d n := by
  have mp := mpos hd n
  have hp := hpos hd n
  have ap : 0 < atom d n z := by unfold atom; positivity
  let v := L * mass d n / h d n
  have vq : v * (h d n / mass d n) = L := by unfold v; field_simp
  have hw : |v| * (h d n/mass d n) ≤ 2 := by
    rw [← abs_of_pos (div_pos hp mp),← abs_mul,vq]
    exact good.Lsmall
  have small : atom d n z * (K d n + h d n ^2 / mass d n) < 1 := by
    rw [kernel_mass hd]
    convert good.small using 1
    unfold atom
    field_simp
  have balance : v * (1-atom d n z*K d n) = atom d n z * (h d (n+1)+t*h d n) := by
    rw [kernel_mass hd,h]
    unfold atom v
    field_simp
    linear_combination good.balance
  obtain ⟨w,x,wp,nodes,base,last,square⟩ := op4252_compact_quadrature d n hd
    (by omega) hb _ _ _ ap.le good.tsmall hw small balance
  change W w x d n (n+1) = _ at last
  change W w x d (n+1) (n+1) = -t * W w x d n (n+1) + v*atom d n z*h d (n+1)*K d n at square
  refine ⟨w,x,wp,nodes,base,?_,?_⟩
  · rw [M,last]
    unfold v
    field_simp
    ring
  · rw [square,last,kernel_mass hd,h]
    unfold e1 v atom
    field_simp

lemma sign4 {d n : ℕ} (hd : 5 ≤ d) (hn : 1000000 ≤ n) (hb : n^2 ≤ 2*d)
    {z t L : ℝ} (hz : 0 < z) (good : Good d n z t L)
    (w x : Fin (n+1) → ℝ) (hw : ∀ l, 0 ≤ w l) (nodes : ∀ l, w l ≠ 0 → x l ^ 2 ≤ 512/n)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d (atom d n z) i j)
    (one : M w x (atom d n z) d n (n+1) = (L-t)*mass d n)
    (square : W w x d (n+1) (n+1) = e1 d n z t L*mass d n) :
    ∀ s, 1 ≤ s → s ≤ 4 → 0 ≤ μ w x (atom d n z) d (2*n+s) := by
  have mp := mpos hd n
  have hp := hpos hd n
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let α := atom d n z
  have ap : 0 < α := by unfold α atom; positivity
  have f1 := firstTwo w x α hd base n (n+1) (by omega) (by omega) (by omega)
  rw [if_neg (by omega : n≠n+1),zero_add,show n+(n+1)=2*n+1 by omega,one] at f1
  have f2 := firstTwo w x α hd base (n+1) (n+1) le_rfl (by omega) (by omega)
  rw [if_pos rfl,show n+1+(n+1)=2*n+2 by omega] at f2
  have e2 : α * (h d (n+1)*h d (n+1)) = z*A d n^2*mass d n := by
    rw [h]
    unfold α atom
    field_simp
  have f2' : μ w x α d (2*n+2) = m2 d n z t L * mass d n := by
    rw [M,square,e2,mass] at f2
    unfold m2
    linarith
  intro s hs hu
  interval_cases s
  · exact f1 ▸ mul_nonneg good.first.le mp.le
  · rw [f2']; exact mul_nonneg good.second.le mp.le
  · have r := nextTwo w x α hd base (n+1) (n+2) (by omega) (by omega) (by omega)
    rw [if_neg (by omega : n+1≠n+2),zero_add,show n+1+(n+2)=2*n+3 by omega,
        show 2*n+3-2=2*n+1 by omega,← f1,M] at r
    have et : α*(h d (n+1)*h d (n+2)) = z*A d n^2*A d (n+1)*mass d n := by
      rw [show h d (n+2) = A d (n+1)*h d (n+1) by rfl]
      linear_combination A d (n+1)*e2
    rw [et] at r
    have C := square_decay w x hw hd hn hb nodes
      (by rw [base n le_rfl n le_rfl,G,if_pos rfl]; exact sub_le_self _ (by positivity))
      (by rw [square]; exact mul_le_mul_of_nonneg_right good.energy mp.le)
    have small : |(n:ℝ)*W w x d (n+1) (n+2)| ≤ z*mass d n := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,mul_pow]
      have c := (CS w x hw d (n+1) (n+2)).trans (mul_le_mul (C 1 (by omega)) (C 2 (by omega))
        (sum_nonneg (fun l _ => mul_nonneg (hw l) (mul_self_nonneg _))) (by positivity))
      apply (mul_le_mul_of_nonneg_left c (sq_nonneg (n:ℝ))).trans
      have v := good.error
      rw [div_le_iff₀ np] at v
      field_simp
      linarith only [v,mul_le_mul_of_nonneg_right v (sq_nonneg (mass d n))]
    have a := mul_le_mul_of_nonneg_right good.third mp.le
    unfold gap3 R3 at a
    apply nonneg_of_mul_nonneg_right _ np
    linarith only [(abs_le.mp small).1,a,congrArg (fun y => (n:ℝ)*y) r]
  · have r := nextTwo w x α hd base (n+2) (n+2) le_rfl (by omega) (by omega)
    rw [if_pos rfl, show n+2+(n+2)=2*n+4 by omega,show 2*n+4-2=2*n+2 by omega,
      f2',M,show mass d (n+2)=b d (n+2)*(b d (n+1)*mass d n) by rfl] at r
    have et : α*(h d (n+2)*h d (n+2)) = z*A d n^2*A d (n+1)^2*mass d n := by
      rw [show h d (n+2) = A d (n+1)*h d (n+1) by rfl]
      linear_combination A d (n+1)^2*e2
    rw [et] at r
    have a := mul_nonneg (nonneg_of_mul_nonneg_right good.fourth np) mp.le
    have p : 0 ≤ W w x d (n+2) (n+2) :=
      sum_nonneg (fun l _ => mul_nonneg (hw l) (mul_self_nonneg _))
    unfold gap4 R4 at a
    linarith only [a,p,r]
end
end CompactRule

namespace CompactRule
open Filter Topology EvenZonal
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

lemma near {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    Tendsto (fun n => n*B (dimAt c n) (a*n+b)) atTop (𝓝 (a:ℝ)) ∧
    Tendsto (fun n => A (dimAt c n) (a*n+b)) atTop (𝓝 1) := by
  have Q : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have l := ((Q.const_mul (b:ℝ)).const_add (a:ℝ)).div (LL hc (2*a) (2*b-2)) one_ne_zero
  rw [mul_zero,add_zero,div_one] at l
  have h : Tendsto (fun n => n*B (dimAt c n) (a*n+b)) atTop (𝓝 (a:ℝ)) := by
    apply l.congr'
    filter_upwards [large hc] with n hn
    have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
    simp only [Pi.div_apply]
    unfold L B
    push_cast
    rw [div_div_eq_mul_div,
      show ((a:ℝ)+b*(n:ℝ)⁻¹)*(n:ℝ)^2 = n*((a:ℝ)*n+b) by field_simp]
    ring
  refine ⟨h,?_⟩
  have u := (h.mul Q).const_sub 1
  rw [mul_zero,sub_zero] at u
  apply u.congr'
  filter_upwards [large hc] with n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have dp : (5:ℝ) ≤ dimAt c n := by exact_mod_cast hn.2.1
  rw [mul_comm (n:ℝ),mul_assoc,mul_inv_cancel₀ p.ne',mul_one]
  unfold B A
  field_simp (disch := (first | positivity | linarith))
  ring

lemma nY {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => n*Y (dimAt c n) n) atTop (𝓝 1) := by
  have u := (LL hc 2 (-3)).div ((LL hc 0 (-1)).mul (LL hc 2 (-2))) (by norm_num)
  rw [one_mul,div_one] at u
  apply u.congr'
  filter_upwards [large hc] with n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  simp only [Pi.div_apply]
  unfold L Y
  rw [div_mul_div_comm,div_div_eq_mul_div]
  simp only [zero_mul,add_zero,← sub_eq_add_neg]
  have dp : (5:ℝ) ≤ dimAt c n := by exact_mod_cast hn.2.1
  field_simp (disch := (first | positivity | linarith))

lemma dropN {f : ℕ → ℝ} {a : ℝ} (H : Tendsto (fun n => n*f n) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 0) := by
  have h := H.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [mul_comm (n:ℝ),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

lemma regular {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => n*(R3 (dimAt c n) n-1)) atTop (𝓝 (c-3)) ∧
    Tendsto (fun n => n*(R4 (dimAt c n) n-1)) atTop (𝓝 (c-2)) := by
  have a := (limits hc 0).1
  have b1 := (limits hc 0).2.2.2.1
  have u := (near hc 2 3).1.mul (near hc 2 2).2
  norm_num at u
  norm_num at a
  constructor
  · have l := (a.sub u).sub b1
    rw [show c-2-1=c-3 by ring] at l
    apply l.congr'
    filter_upwards [large hc] with n hn
    unfold R3 D
    rw [rstep hn.2.1 (2*n+3),rstep hn.2.1 (n+1)]
    simp only [EvenZonal.b,Nat.add_sub_cancel,show 2*n+3-1=2*n+2 by omega]
    ring
  · have l := a.sub (b1.const_mul 2)
    rw [mul_one] at l
    apply l.congr'
    filter_upwards [large hc] with n hn
    unfold R4 D
    rw [rstep hn.2.1 (n+1)]
    ring
end
end CompactRule

namespace CompactRule
open EvenZonal Filter Topology
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000

lemma eventually_good {c z : ℝ} (hc : 0 < c) (hz : 0 < z) (zu : z < 1)
    (zd : 0 < 1-c*z-z^2) :
    ∀ᶠ n : ℕ in atTop, ∃ t L, Good (dimAt c n) n z t L := by
  let d := dimAt c
  let T := (z*(c+1)+z^2)/(1-z)
  let t (n : ℕ) := T/(n:ℝ)
  let l (n : ℕ) := z*(A (d n) n + t n)/(1-z*Y (d n) n)
  have q : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have tt : Tendsto t atTop (𝓝 0) := by
    simpa only [t,div_eq_mul_inv,mul_zero] using q.const_mul T
  have an : Tendsto (fun n => A (d n) n) atTop (𝓝 1) := (limits hc 0).2.1
  have yn : Tendsto (fun n => n*Y (d n) n) atTop (𝓝 1) := nY hc
  have y : Tendsto (fun n => Y (d n) n) atTop (𝓝 0) := dropN yn
  have den := (y.const_mul z).const_sub 1
  rw [mul_zero,sub_zero] at den
  have ll : Tendsto l atTop (𝓝 z) := by
    have p := ((an.add tt).const_mul z).div den one_ne_zero
    rw [add_zero,mul_one,div_one] at p
    exact p
  have diff : Tendsto (fun n => n*(l n-t n-z*A (d n) n)) atTop (𝓝 (-z*(c+1))) := by
    have xx := (((yn.const_mul z).mul ((an.const_mul z).add tt)).const_add (T*(z-1))).div den one_ne_zero
    rw [show (T*(z-1)+z*1*(z*1+0))/1 = -z*(c+1) by
      unfold T; have : 0 < 1-z := by linarith
      field_simp; ring] at xx
    apply xx.congr'
    filter_upwards [large hc,den.eventually (lt_mem_nhds zero_lt_one)] with n hn hp
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change 0 < 1-z*Y (d n) n at hp
    simp only [Pi.div_apply]
    unfold l t
    field_simp
    ring
  have en : Tendsto (fun n => n*e1 (d n) n z (t n) (l n)) atTop (𝓝 (z^2)) := by
    have h := (tt.neg.mul diff).add (((ll.mul_const z).mul an).mul yn)
    rw [show - (0:ℝ)*(-z*(c+1))+z*z*1*1=z^2 by ring] at h
    apply h.congr
    intro n
    unfold e1
    ring
  have ub : Tendsto (fun n => n*B (d n) n) atTop (𝓝 1) := by simpa [d] using (near hc 1 0).1
  have ub1 : Tendsto (fun n => n*B (d n) (n+1)) atTop (𝓝 1) := by simpa [d] using (near hc 1 1).1
  have an1 : Tendsto (fun n => A (d n) (n+1)) atTop (𝓝 1) := by simpa [d] using (near hc 1 1).2
  have bn : Tendsto (fun n => n*b (d n) (n+1)) atTop (𝓝 1) := (limits hc 0).2.2.2.1
  have b2 : Tendsto (fun n => b (d n) (n+2)) atTop (𝓝 0) := by
    apply dropN (a:=1)
    simpa [b,d,mul_assoc] using (near hc 1 2).1.mul an1
  have m : Tendsto (fun n => m2 (d n) n z (t n) (l n)) atTop (𝓝 z) := by
    have e := (((an.pow 2).const_mul z).add (dropN en)).sub (dropN bn)
    rw [one_pow,mul_one,add_zero,sub_zero] at e
    exact e
  have reg3 := (regular hc).1
  have reg4 := (regular hc).2
  have h3 : Tendsto (fun n => R3 (d n) n) atTop (𝓝 1) := by
    have u := (dropN reg3).add_const 1
    simpa [d] using u
  have h4 : Tendsto (fun n => R4 (d n) n) atTop (𝓝 1) := by
    have u := (dropN reg4).add_const 1
    simpa [d] using u
  have three : Tendsto (fun n => n*gap3 (d n) n z (t n) (l n)) atTop (𝓝 (2*z)) := by
    have e := ((an.const_mul z).mul (((ub.neg.mul an1).sub ub1).sub reg3)).sub (h3.mul diff)
    rw [show z*1*(-(1:ℝ)*1-1-(c-3))-1*(-z*(c+1))=2*z by ring] at e
    apply e.congr'
    filter_upwards [large hc] with n hn
    have eq (i : ℕ) : B (d n) i = 1-A (d n) i := by
      have p : (5:ℝ) ≤ d n := by exact_mod_cast hn.2.1
      unfold B A
      field_simp (disch := (first | positivity | linarith))
      ring
    rw [eq n,eq (n+1)]
    unfold gap3 d
    ring
  have four : Tendsto (fun n => n*gap4 (d n) n z (t n) (l n)) atTop (𝓝 (1-c*z-z^2)) := by
    have e := ((((an.pow 2).const_mul z).mul ((ub1.neg.mul (an1.add_const 1)).sub reg4)).sub
      (h4.mul (en.sub bn))).sub (bn.mul b2)
    rw [show z*(1:ℝ)^2*(-1*(1+1)-(c-2))-1*(z^2-1)-1*0=1-c*z-z^2 by ring] at e
    apply e.congr'
    filter_upwards [large hc] with n hn
    have eq : B (d n) (n+1) = 1-A (d n) (n+1) := by
      have p : (5:ℝ) ≤ d n := by exact_mod_cast hn.2.1
      unfold B A
      field_simp (disch := (first | positivity | linarith))
      ring
    rw [eq]
    unfold gap4 m2 d
    ring
  have sm := (y.add_const 1).const_mul z
  rw [zero_add,mul_one] at sm
  have fst := ll.sub tt
  rw [sub_zero] at fst
  have nz : z^2 < 2048 := by nlinarith
  have az : |z| < 2 := by rw [abs_of_pos hz]; linarith
  filter_upwards [large hc,sm.eventually (gt_mem_nhds zu),
    den.eventually (lt_mem_nhds zero_lt_one),ll.abs.eventually (gt_mem_nhds az),
    en.eventually (gt_mem_nhds nz),fst.eventually (lt_mem_nhds hz),
    m.eventually (lt_mem_nhds hz),three.eventually (lt_mem_nhds (by linarith : z < 2*z)),
    four.eventually (lt_mem_nhds zd),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (T^2)),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2048^3/z^2))] with n hn s dn u e f g j k nt ne
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨t n,l n,s,div_mul_cancel₀ _ dn.ne',?_,u.le,?_,f,g,j.le,k.le,?_⟩
  · unfold t
    field_simp
    exact nt
  · exact (le_div_iff₀ np).mpr (by rw [mul_comm]; exact e.le)
  · exact (div_le_iff₀ np).mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp ne)
end
end CompactRule

open EvenZonal Filter Topology in
theorem spherical_design_lp_golden_upper (c : ℝ) (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let d := n^2+2-⌊c*n⌋₊
                       sSup (spherical_design_lp_values d (2*n)) /
                         (spherical_design_fisher_number d (2*n) : ℝ) ≤
                           (c+Real.sqrt (c^2+4))/2 + ε := by
  let a := (c+Real.sqrt (c^2+4))/2
  have sq := Real.sq_sqrt (by positivity : 0 ≤ c^2+4)
  have ap : 1 < a := by
    unfold a
    nlinarith [Real.sqrt_nonneg (c^2+4)]
  have root : a^2-c*a-1=0 := by unfold a; linarith
  have p : 0 < a+ε/2 := by linarith
  let z := 1/(a+ε/2)
  have hz : 0 < z := by unfold z; positivity
  have zu : z < 1 := (div_lt_iff₀ p).mpr (by linarith)
  have zd : 0 < 1-c*z-z^2 := by
    have ac : 0 < 2*a-c := by
      unfold a
      linarith [Real.sqrt_pos.mpr (show 0 < c^2+4 by positivity)]
    unfold z
    field_simp
    nlinarith [mul_pos ac hε]
  have u := (limits hc 0).2.2.1.div_const z
  have e : 1/z < a+ε := by unfold z; rw [one_div_one_div]; linarith
  have ll := LL hc 0 0
  filter_upwards [large hc,op4252_transition_in_band c hc,
    eventually_ge_atTop (1000000:ℕ),CompactRule.eventually_good hc hz zu zd,
    spherical_design_lp_four_moment_test z hz,u.eventually (gt_mem_nhds e),
    ll.eventually (lt_mem_nhds (by norm_num : (0.99999:ℝ)<1))]
    with n hn hb nb gd test vu low
  let d := dimAt c n
  have hd : 5 ≤ d := hn.2.1
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have dl : 0.99999*(n:ℝ)^2 ≤ d := by
    have r : 0.99999 < (d:ℝ)/n^2 := by simpa [EvenZonal.L,d] using low
    exact ((lt_div_iff₀ (by positivity)).mp r).le
  have du : d ≤ n^2+2 := Nat.sub_le _ _
  obtain ⟨t,L,good⟩ := gd
  obtain ⟨w,x,wp,nodes,base,one,square⟩ :=
    CompactRule.build hd nb hb.2.1 hz good
  have mp := mpos hd n
  have cap := test d hd hb.2.1 dl du w x wp nodes base
    (square.le.trans (mul_le_mul_of_nonneg_right good.energy mp.le))
    (CompactRule.sign4 hd nb hb.2.1 hz good w x wp nodes base one square)
  obtain ⟨fp,fe⟩ := fisher hd (show 3 ≤ n by omega)
  apply (div_le_div_of_nonneg_right cap fp.le).trans
  apply le_trans _ vu.le
  change _ ≤ V d n/z
  rw [← fe,one_div_div,div_right_comm]
