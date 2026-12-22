import AFTD.Prelude

/-!
# op4040_mixed_midpoint_cost

Topic: combinatorics   Node: 84f819d1c89e

Provenance: helper lemma. OP-4040. IN-2547. Mixed radial midpoint route for the distance potential question related to arXiv:2612.17520 and arXiv:2612.00830. Experiments 73075, 73090, 73124 and 73151.

For integer p at least two, let x,y be positive reals with x less than y. Give T>1 the coordinate 1/((T²−1)T^(2p−2)). If M>1 has the average coordinate of cosh x and cosh y, then (cosh x cosh y/M²)^p is strictly below cosh(p(y−x)).
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

namespace MixedMidpoint
open Real

lemma step (c z : ℝ) (n : ℕ) :
    cosh (c + ((n+2:ℕ):ℝ)*z) =
      2*cosh z*cosh (c+((n+1:ℕ):ℝ)*z) - cosh (c+(n:ℝ)*z) := by
  let x := c+((n+1:ℕ):ℝ)*z
  have e : cosh (x+z)+cosh (x-z) = 2*cosh z*cosh x := by
    rw [cosh_add,cosh_sub]; ring
  rw [show c + ((n+2:ℕ):ℝ)*z = x+z by unfold x; push_cast; ring,
      show c+(n:ℝ)*z = x-z by unfold x; push_cast; ring]
  exact eq_sub_of_add_eq e

lemma ratio (h z a t : ℝ) (hz : cosh z ≤ cosh t)
    (hi : cosh (h+z)*cosh a ≤ cosh (a+t)*cosh h) (n : ℕ) :
    cosh (h+((n+1:ℕ):ℝ)*z)*cosh (a+(n:ℝ)*t) ≤
    cosh (a+((n+1:ℕ):ℝ)*t)*cosh (h+(n:ℝ)*z) := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [step,step]
    have e := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hz (cosh_pos (h+((n+1:ℕ):ℝ)*z)).le)
      (cosh_pos (a+((n+1:ℕ):ℝ)*t)).le
    linarith only [e,ih]

lemma ratio_all (h z a t : ℝ) (hz : cosh z ≤ cosh t)
    (hi : cosh (h+z)*cosh a ≤ cosh (a+t)*cosh h) (n : ℕ) :
    cosh (h+(n:ℝ)*z) * cosh a ≤ cosh (a+(n:ℝ)*t) * cosh h := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    apply le_of_mul_le_mul_right _ (cosh_pos (a+(n:ℝ)*t))
    have u := mul_le_mul_of_nonneg_right (ratio h z a t hz hi n) (cosh_pos a).le
    have v := mul_le_mul_of_nonneg_right ih (cosh_pos (a+((n+1:ℕ):ℝ)*t)).le
    linarith only [u,v]

lemma growth (t : ℝ) (n : ℕ) :
    cosh (2*t)^(n+2) ≤ cosh (2*t+(n:ℝ)*t)^2 := by
  have init : cosh (t+t)*cosh (2*t) ≤ cosh (2*t+t)*cosh t := by
    rw [←two_mul,cosh_add]
    have e := Real.sinh_sq t
    rw [sinh_two_mul,cosh_two_mul]
    nlinarith only [sq_nonneg (sinh t),congrArg (fun x => x^2) e, e]
  induction n with
  | zero => simp
  | succ n ih =>
    have v := ratio t t (2*t) t le_rfl init n
    rw [show t+((n+1:ℕ):ℝ)*t=2*t+(n:ℝ)*t by push_cast; ring] at v
    have u : cosh (2*t)*cosh (t+(n:ℝ)*t) ≤ cosh t*cosh (2*t+(n:ℝ)*t) := by
      simpa [mul_comm] using ratio_all t t (2*t) t le_rfl init n
    have hw : cosh (2*t+(n:ℝ)*t) * cosh (2*t) ≤
        cosh (2*t+((n+1:ℕ):ℝ)*t) * cosh t := by
      apply le_of_mul_le_mul_right _ (cosh_pos (2*t+n*t))
      have p := mul_le_mul_of_nonneg_right v (cosh_pos (2*t)).le
      have q := mul_le_mul_of_nonneg_right u (cosh_pos (2*t+((n+1:ℕ):ℝ)*t)).le
      linarith only [p,q]
    rw [show n.succ+2=n+2+1 by omega,pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_right ih (cosh_pos _).le)
    apply le_of_mul_le_mul_right _ (cosh_pos (2*t))
    have hc : cosh t ^ 2 ≤ cosh (2*t) := by rw [cosh_two_mul]; exact le_add_of_nonneg_right (sq_nonneg _)
    have h1 := pow_le_pow_left₀ (mul_pos (cosh_pos _) (cosh_pos _)).le hw 2
    have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg (cosh (2*t+((n+1:ℕ):ℝ)*t)))
    linarith only [h1,h2]

lemma base_alg (A B L : ℝ) (ha : 1 < A) (hb : A < B)
    (hl : 0 < L) (hL : 2*A^2-1 ≤ L^2) :
    (A+B-2*L)*((2*A^2-1)*(2*B^2-1)-1) <
      (B-A)*(2*A^2-1)*((2*B^2-1)-(2*A^2-1)) := by
  let H := 2*A^2-1
  let R := Real.sqrt H
  have a : 0 < A := by linarith
  have ht : 1 < H := by unfold H; nlinarith
  have ht' : A^2 < H := by unfold H; nlinarith
  have he : R^2=H := Real.sq_sqrt (by linarith)
  have hr : 0 ≤ R := Real.sqrt_nonneg H
  have h1 : A < R := by nlinarith
  have h2 : R ≤ L := by change H ≤ L^2 at hL; nlinarith
  have h3 : 0 < H*B^2-A^2 := by nlinarith [show 1<B^2 by nlinarith]
  have h4 : (R+A)*A^2 < 2*H*A := by
    rw [←he]; nlinarith [mul_pos (sub_pos.mpr h1) (mul_pos a a),mul_pos (sub_pos.mpr h1) (mul_pos (by linarith : 0 < R) a)]
  have h5 : (B-A)*((R+A)*A^2) < H*B^2-A^2 := by
    have e := mul_lt_mul_of_pos_left h4 (sub_pos.mpr hb)
    nlinarith only [e, mul_nonneg (show 0 ≤ H by linarith) (sq_nonneg (B-A)),mul_pos (show 0<H-1 by linarith) (pow_pos a 2)]
  have h6 := mul_lt_mul_of_pos_left h5 (sub_pos.mpr h1)
  have h7 := mul_le_mul_of_nonneg_right h2 h3.le
  have h8 : (R-A)*(R+A)=A^2-1 := by unfold H at he; linarith
  have h9 := congrArg (fun v => (B-A)*v*A^2) h8
  unfold H at h6 h7
  linarith only [h6,h7,h9]

lemma start_alg (A B U V h z t : ℝ) (ha : 1 < A) (hb : A < B)
    (hu : 0 < U) (_hv : 0 < V) (hv2 : V^2=B^2-1)
    (hz : cosh z ≤ cosh t)
    (h1 : cosh h * ((2*B^2-1)-(2*A^2-1)) = (2*A^2-1)*(2*B^2-1)-1)
    (h2 : sinh h * ((2*B^2-1)-(2*A^2-1)) = 4*A*U*B*V)
    (h3 : sinh z * (B+A)=V*U)
    (h4 : cosh (2*t)=2*A^2-1) (h5 : sinh (2*t)=2*A*U) :
    cosh (h+z)*cosh (2*t) ≤ cosh (2*t+t)*cosh h := by
  have ha' : 0 < A := by linarith
  have hb' : 0 < B := by linarith
  have hp : 0 < (2*B^2-1)-(2*A^2-1) := by nlinarith
  have e : sinh h * sinh z * cosh (2*t) ≤ sinh (2*t) * sinh t * cosh h := by
    have ueq : sinh t=U := by
      have aeq : cosh t=A := by nlinarith [cosh_two_mul t, Real.sinh_sq t,cosh_pos t]
      rw [sinh_two_mul,aeq] at h5
      apply mul_left_cancel₀ (by positivity : (2:ℝ)*A≠0)
      linarith
    apply le_of_mul_le_mul_right _ (mul_pos hp (add_pos hb' ha'))
    rw [ueq,h4,h5]
    have e : 2*B*((2*A^2-1)*V^2) ≤ ((2*A^2-1)*(2*B^2-1)-1)*(B+A) := by
      rw [hv2]
      have e1 : 1 < 2*A^2-1 := by nlinarith
      have e2 : 1 < 2*B^2-1 := by nlinarith
      have e3 := mul_nonneg (sub_nonneg.mpr e1.le) hb'.le
      have e4 := mul_nonneg (show 0 ≤ (2*A^2-1)*(2*B^2-1)-1 by nlinarith) ha'.le
      linarith only [e3,e4]
    calc
      _ = (2*A*U^2)*(2*B*((2*A^2-1)*V^2)) := by
        rw [show sinh h*sinh z*(2*A^2-1)*(((2*B^2-1)-(2*A^2-1))*(B+A)) =
              (sinh h*((2*B^2-1)-(2*A^2-1)))*(sinh z*(B+A))*(2*A^2-1) by ring,h2,h3]
        ring
      _ ≤ (2*A*U^2)*(((2*A^2-1)*(2*B^2-1)-1)*(B+A)) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = _ := by rw [← h1]; ring
  have f := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (cosh_pos h).le)
    (cosh_pos (2*t)).le
  rw [cosh_add,cosh_add (2*t)]
  linarith only [e,f]

lemma data (x y : ℝ) (hx : 0 < x) (hy : x < y) :
    let t := y-x
    let A := cosh t
    let B := cosh (y+x)
    let z := log (cosh y / cosh x)
    let h := log (sinh y * cosh y / (sinh x * cosh x))
    1 < A ∧ A < B ∧
    A+B=2*cosh x*cosh y ∧ B-A=2*sinh x*sinh y ∧
    cosh h * ((2*B^2-1)-(2*A^2-1)) = (2*A^2-1)*(2*B^2-1)-1 ∧
    cosh z ≤ cosh t ∧ cosh (h+z)*cosh (2*t) ≤ cosh (2*t+t)*cosh h := by
  let t := y-x
  let s := y+x
  let A := cosh t
  let B := cosh s
  let U := sinh t
  let V := sinh s
  let z := log (cosh y / cosh x)
  let h := log (sinh y * cosh y / (sinh x * cosh x))
  have ht : 0 < t := sub_pos.mpr hy
  have hs : t < s := by unfold t s; linarith
  have ha := one_lt_cosh.mpr ht.ne'
  have hb : A<B := cosh_lt_cosh.mpr (by rw [abs_of_pos ht,abs_of_pos (ht.trans hs)];exact hs)
  have hA : A+B = 2*cosh x*cosh y := by unfold A B t s; rw [cosh_sub,cosh_add]; ring
  have hB : B-A = 2*sinh x*sinh y := by unfold A B t s; rw [cosh_sub,cosh_add]; ring
  have hU := sinh_pos_iff.mpr ht
  have hV := sinh_pos_iff.mpr (ht.trans hs)
  have hcx := cosh_pos x
  have hcy := cosh_pos y
  have hsx := sinh_pos_iff.mpr hx
  have hsy := sinh_pos_iff.mpr (hx.trans hy)
  have h3 : sinh z * (B+A)=V*U := by
    unfold z
    rw [sinh_log (by positivity),add_comm B,hA]
    unfold V U s t
    rw [sinh_sub,sinh_add]
    field_simp
    linear_combination (cosh y)^2 * (Real.sinh_sq x) - (cosh x)^2 * (Real.sinh_sq y)
  have hz : cosh z ≤ cosh t := by
    have hi : 0 ≤ z := Real.log_nonneg ((one_le_div hcx).mpr
      (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hx,abs_of_pos (hx.trans hy)];exact hy.le)))
    have hh : sinh z ≤ U := by
      apply le_of_mul_le_mul_right _ (add_pos (cosh_pos s) (cosh_pos t))
      rw [h3,mul_comm U]
      exact mul_le_mul_of_nonneg_right (by
        have hvs : 0 < B-V := by unfold B V; rw [cosh_sub_sinh]; positivity
        linarith [show 0 < A from cosh_pos t]) hU.le
    exact cosh_le_cosh.mpr (by rw [abs_of_nonneg hi,abs_of_pos ht];exact sinh_le_sinh.mp hh)
  have D : ((2*B^2-1)-(2*A^2-1)) = 8*(sinh x*cosh x)*(sinh y*cosh y) := by
    calc
      _ = 2*(B-A)*(A+B) := by ring
      _ = _ := by rw [hA,hB]; ring
  have hxy : 2*B^2-1 = cosh (2*s) := by rw [cosh_two_mul,Real.sinh_sq]; unfold B; ring
  have h4 : cosh (2*t)=2*A^2-1 := by rw [cosh_two_mul,Real.sinh_sq]; unfold A; ring
  have h5 : sinh (2*t)=2*A*U := by rw [sinh_two_mul]; unfold A U; ring
  have h1 : cosh h * ((2*B^2-1)-(2*A^2-1)) = (2*A^2-1)*(2*B^2-1)-1 := by
    rw [D]
    calc
      _ = 4*((sinh y*cosh y)^2+(sinh x*cosh x)^2) := by
        unfold h; rw [cosh_log (by positivity)]; field_simp; ring
      _ = (cosh (2*(2*y)) + cosh (2*(2*x)))/2 - 1 := by
        rw [cosh_two_mul,cosh_two_mul (2*x),cosh_sq (2*y),cosh_sq (2*x),sinh_two_mul,sinh_two_mul]
        ring
      _ = _ := by
        rw [show 2*(2*y)=2*s+2*t by unfold s t; ring,
            show 2*(2*x)=2*s-2*t by unfold s t; ring,cosh_add,cosh_sub,←hxy,h4]
        ring
  have h2 : sinh h * ((2*B^2-1)-(2*A^2-1)) = 4*A*U*B*V := by
    rw [D]
    calc
      _ = 4*((sinh y*cosh y)^2-(sinh x*cosh x)^2) := by
        unfold h; rw [sinh_log (by positivity)]; field_simp; ring
      _ = (cosh (2*(2*y))-cosh (2*(2*x)))/2 := by
        rw [cosh_two_mul,cosh_two_mul (2*x),cosh_sq (2*y),cosh_sq (2*x),sinh_two_mul,sinh_two_mul]
        ring
      _ = _ := by
        rw [show 2*(2*y)=2*s+2*t by unfold s t; ring,
            show 2*(2*x)=2*s-2*t by unfold s t; ring,cosh_add,cosh_sub,h5,sinh_two_mul]
        unfold B V
        ring
  exact ⟨ha,hb,hA,hB,h1,hz,start_alg A B U V h z t ha hb hU hV (Real.sinh_sq s) hz h1 h2 h3 h4 h5⟩

lemma mean_eq (n : ℕ) (x y M : ℝ) (hx : 0 < x) (hy : x < y) (hm : 1 < M)
    (he : 2/((M^2-1)*M^(2*(n+1))) =
      1/((sinh x)^2*(cosh x)^(2*(n+1))) + 1/((sinh y)^2*(cosh y)^(2*(n+1)))) :
    let L := cosh x*cosh y/M^2
    let z := log (cosh y / cosh x)
    let h := log (sinh y * cosh y / (sinh x * cosh x))
    (cosh x*cosh y-L)*cosh (h+(n:ℝ)*z) = sinh x*sinh y*L^(n+2) := by
  have hcx := cosh_pos x
  have hcy := cosh_pos y
  have hsx := sinh_pos_iff.mpr hx
  have hsy := sinh_pos_iff.mpr (hx.trans hy)
  have hm' : 0 < M := by linarith
  have em : 0 < M^2-1 := by nlinarith
  dsimp only
  rw [←Real.log_pow,←Real.log_mul (by positivity) (by positivity),Real.cosh_log (by positivity)]
  simp only [pow_mul,pow_add,pow_one,div_pow,mul_pow] at he ⊢
  field_simp at he ⊢
  rw [←pow_mul (cosh x) 2 n, ←pow_mul (cosh y) 2 n, mul_comm 2 n,pow_mul,pow_mul] at he
  linarith only [he]
end MixedMidpoint

open Real in
theorem op4040_mixed_midpoint_cost (p : ℕ) (hp : 2 ≤ p)
    (x y M : ℝ) (hx : 0 < x) (hy : x < y) (hm : 1 < M)
    (he : 2/((M^2-1)*M^(2*(p-1))) =
      1/((sinh x)^2*(cosh x)^(2*(p-1))) + 1/((sinh y)^2*(cosh y)^(2*(p-1)))) :
    (cosh x*cosh y/M^2)^p < cosh (p*(y-x)) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, p=n+2 := ⟨p-2,by omega⟩
  let L := cosh x*cosh y/M^2
  let t := y-x
  let A := cosh t
  let B := cosh (y+x)
  let z := log (cosh y / cosh x)
  let h := log (sinh y * cosh y / (sinh x * cosh x))
  have hcx := cosh_pos x
  have hcy := cosh_pos y
  have hm' : 0 < M := by linarith
  have hl : 0 < L := by unfold L; positivity
  have hl' : 0 < cosh x*cosh y-L := sub_pos.mpr
    (div_lt_self (by positivity) (by nlinarith))
  rw [show ((n+2:ℕ):ℝ)*(y-x)=2*t+(n:ℝ)*t by push_cast; unfold t; ring]
  by_contra! hn
  have hL : 2*A^2-1 ≤ L^2 := by
    have e := (MixedMidpoint.growth t n).trans (pow_le_pow_left₀ (cosh_pos _).le hn 2)
    change _ ≤ (L^(n+2))^2 at e
    rw [←pow_mul,mul_comm (n+2),pow_mul] at e
    have ee := (pow_le_pow_iff_left₀ (cosh_pos (2*t)).le (sq_nonneg L) (by omega : n+2 ≠ 0)).mp e
    rw [cosh_two_mul,Real.sinh_sq] at ee
    unfold A; linarith
  obtain ⟨ha,hb,hA,hB,h1,hz,hi⟩ := MixedMidpoint.data x y hx hy
  have hbase : (cosh x*cosh y-L)*cosh h < sinh x*sinh y*cosh (2*t) := by
    have u := MixedMidpoint.base_alg A B L ha hb hl hL
    change cosh h * ((2*B^2-1)-(2*A^2-1)) = _ at h1
    change 1 < A at ha
    change A < B at hb
    change A+B=2*cosh x*cosh y at hA
    change B-A=2*sinh x*sinh y at hB
    apply lt_of_mul_lt_mul_right _ (by nlinarith : 0 ≤ 2*((2*B^2-1)-(2*A^2-1)))
    rw [show cosh (2*t)=2*A^2-1 by rw [cosh_two_mul,Real.sinh_sq];unfold A;ring]
    rw [show cosh x*cosh y=(A+B)/2 by linarith,show sinh x*sinh y=(B-A)/2 by linarith]
    change cosh h * ((2*B^2-1)-(2*A^2-1)) = (2*A^2-1)*(2*B^2-1)-1 at h1
    rw [←h1] at u
    linarith only [u]
  have e := MixedMidpoint.mean_eq n x y M hx hy hm he
  change (cosh x*cosh y-L)*cosh (h+(n:ℝ)*z) = sinh x*sinh y*L^(n+2) at e
  have hs : 0 < sinh x*sinh y := mul_pos (sinh_pos_iff.mpr hx) (sinh_pos_iff.mpr (hx.trans hy))
  have v := mul_le_mul_of_nonneg_left (MixedMidpoint.ratio_all h z (2*t) t hz hi n) hl'.le
  have w := mul_lt_mul_of_pos_right hbase (cosh_pos (2*t+(n:ℝ)*t))
  change cosh (2*t+(n:ℝ)*t) ≤ L^(n+2) at hn
  have k := mul_le_mul_of_nonneg_right hn (mul_pos hs (cosh_pos (2*t))).le
  have e' := congrArg (fun y => y*cosh (2*t)) e
  linarith only [v,w,k,e']
