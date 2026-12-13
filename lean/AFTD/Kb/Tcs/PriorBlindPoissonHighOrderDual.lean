import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonHighOrderMoments
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# prior_blind_poisson_high_order_dual

Topic: online_algorithms   Node: d030ad8d1769

Provenance: helper lemma. OP-3532, higher-order lattice splitting in prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting.

For order five or six, natural capacity k with square root x at least 160, and L the least upper bound of the finite Poisson losses, x³ times (1/(2x) minus L) is at least the predicted lattice coefficient at the distance of x to the integers, minus 30000/x.
-/

set_option maxHeartbeats 3000000
namespace PBHigh
open Finset Filter Matrix
open scoped Topology Matrix
noncomputable section
private def delta (t : ℕ) (u : ℝ) : ℝ := if t = 6 then 3/16 else -(gam t u)^2/4
private def eta (t : ℕ) : ℝ := if t = 6 then -9/16 else 0

private def dual (t : ℕ) (q u : ℝ) : Fin 6 → ℝ :=
  let a := u/2-1/4
  let b := 2*gam t u-2-a
  let A := u*(1-u)/4
  let B := u^2/4+b*u
  ![(1+A+B)/2, (1+q*(B-A))/2, 1+q*(b-a)/2, gam t u, delta t u, eta t]

private theorem dual_props (t : ℕ) (q u : ℝ) (hq : q = 1 ∨ q = -1)
    (hu : 0 ≤ u) (hh : u ≤ 1/2) :
    let p := dual t q u
    p 0 + p 3/2 + 2*p 4 = mark t u ∧
    (t ≠ 6 → p 5 = 0) ∧ (∀ i, |p i| ≤ 3) ∧
    (∀ v : ℝ, ∀ y : ℝ, 0 ≤ y → -1-y ≤ v →
       p 3*v/2 + p 4*v^2 + p 5*v^3 ≤ 1/4 + 2*y*(1+v^2)) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rcases gam_cases t hh with ⟨h,e⟩|⟨h,l,e⟩|⟨h,l,e⟩
    · norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,delta,mark,if_pos h,e]
      <;> ring
    · norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,delta,mark,if_neg h,if_pos l,e]
      <;> ring
    · norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,delta,mark,if_neg h,if_neg (not_le.mpr l),e]
      <;> ring
  · intro h
    simp [dual,eta,h]
  · have ge : 3/4 ≤ gam t u := by rcases gam_cases t hh with h|h|h <;> linarith
    have le : gam t u ≤ 1 := by rcases gam_cases t hh with h|h|h <;> linarith
    have gg := mul_nonneg (sub_nonneg.mpr ge) (sub_nonneg.mpr le)
    have uu := mul_nonneg hu (sub_nonneg.mpr hh)
    have gu := mul_nonneg hu (sub_nonneg.mpr ge)
    have ug := mul_nonneg hu (sub_nonneg.mpr le)
    intro i
    fin_cases i
    · norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,abs_le]
      constructor <;> nlinarith only [hu,hh,gu,ug]
    · rcases hq with rfl|rfl <;> norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,abs_le] <;>
        constructor <;> nlinarith only [hu,hh,gu,ug,uu,sq_nonneg u]
    · rcases hq with rfl|rfl <;> norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,abs_le] <;> constructor <;> linarith
    · norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,abs_le]; constructor <;> linarith
    · by_cases h : t = 6
      · norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,delta,h]
      · norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,delta,h,abs_le] <;> try constructor
        all_goals nlinarith [sq_nonneg (gam t u)]
    · by_cases h : t = 6 <;> norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,eta,h]
  · intro v y hy hv
    by_cases h : t = 6
    · norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,gam,delta,eta,h]
      linarith only [mul_nonneg (show 0 ≤ 1+v+y by linarith) (sq_nonneg (3*v-2)),
        mul_nonneg hy (sq_nonneg (v+1)),mul_nonneg hy (sq_nonneg v),hy]
    · norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,delta,eta,if_neg h]
      nlinarith only [sq_nonneg (1-gam t u*v),mul_nonneg hy (show 0 ≤ 1+v^2 by positivity)]

private theorem ineq_lattice (d u b : ℝ) (lo : -u/2 - 1/4 ≤ b) (hi : b ≤ -u/2 + 1/4)
    (h : ∃ m : ℤ, d+u = m) :
    u^2/4 + b*u + b*d ≤ d^2/4 := by
  obtain ⟨m,hm⟩ := h
  rcases lt_trichotomy m 0 with l|l|l
  · have hl : d+u ≤ -1 := by rw [hm]; exact_mod_cast (show m ≤ -1 by omega)
    nlinarith only [mul_nonneg (show 0 ≤ -(d+u) by linarith) (sub_nonneg.mpr lo),
      mul_nonneg (show 0 ≤ -(d+u) by linarith) (show 0 ≤ -1-(d+u) by linarith)]
  · rw [l, Int.cast_zero] at hm
    rw [show d = -u by linarith]
    exact le_of_eq (by ring)
  · have hl : 1 ≤ d+u := by rw [hm]; exact_mod_cast (show 1 ≤ m by omega)
    nlinarith only [mul_nonneg (show 0 ≤ d+u by linarith) (sub_nonneg.mpr hi),
      mul_nonneg (show 0 ≤ d+u by linarith) (show 0 ≤ d+u-1 by linarith)]

private theorem dual_lattice (t : ℕ) (q u s d : ℝ) (hq : q = 1 ∨ q = -1)
    (hu : 0 ≤ u) (hh : u ≤ 1/2) (hs : s = 1 ∨ s = -1)
    (hd : ∃ m : ℤ, d+s*(q*u) = m) :
    let p := dual t q u
    p 0 + p 1*s + (p 2*s+p 3)*d ≤ baseCost s d := by
  have ge : 3/4 ≤ gam t u := by rcases gam_cases t hh with h|h|h <;> linarith
  have le : gam t u ≤ 1 := by rcases gam_cases t hh with h|h|h <;> linarith
  have lo : -u/2-1/4 ≤ 2*gam t u-2-(u/2-1/4) := by linarith
  have hi : 2*gam t u-2-(u/2-1/4) ≤ -u/2+1/4 := by linarith
  have A := ineq_lattice d (-u) (u/2-1/4) (by linarith) (by linarith)
  have B := ineq_lattice d u _ lo hi
  rcases hq with rfl|rfl <;> rcases hs with rfl|rfl <;>
    norm_num [indexSix2,indexSix3,indexSix4,indexSix5,dual,baseCost] at hd ⊢
  · linarith only [B hd]
  · linarith only [A hd]
  · linarith only [A hd]
  · linarith only [B hd]
private theorem fee_coercive (x z s d : ℝ) (hx : 160 ≤ x)
    (hs : s = 1 ∨ s = -1) (he : |fee x z - baseCost s d| ≤ 10*(1+d^2)/x) :
    1 + d^2 ≤ 8*(fee x z + 20) := by
  have A := (abs_le.mp he).1
  have E : 10*(1+d^2)/x ≤ (1+d^2)/16 := by
    rw [div_le_iff₀ (by linarith : 0 < x)]
    linarith only [hx,mul_le_mul_of_nonneg_right hx (sq_nonneg d)]
  rcases hs with rfl|rfl <;> unfold baseCost at A <;>
    linarith only [A,E,sq_nonneg (d+16),sq_nonneg d]

private theorem abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem dual_remote (p : Fin 6 → ℝ) (d v y s : ℝ)
    (hy : 0 < y) (hs : |s| = 1) (hp : ∀ i, |p i| ≤ 3)
    (line : p 0 + p 1*s + (p 2*s+p 3)*d ≤ baseCost s d)
    (far : p 3*v/2 + p 4*v^2 + p 5*v^3 ≤ 1/4 + 2*y*(1+v^2))
    (near : |d| * y ≤ 1 → |v| ≤ 3*y)
    (hy1 : y ≤ 1) :
    p 0 + p 1*s + (p 2*s+p 3)*d + (p 3*v/2 + p 4*v^2 + p 5*v^3)*d^2 ≤
      baseCost s d + 120*y*(1+d^2+v^2*d^2) := by
  have y2 := mul_nonneg hy.le (sq_nonneg d)
  have y4 := mul_nonneg y2 (sq_nonneg v)
  by_cases h : |d| * y ≤ 1
  · have v1 := near h
    have v2 : |v^2| ≤ 9*y := by
      rw [sq]
      exact (abs_mul_bound v1 (by linarith : |v| ≤ 3)).trans (by linarith)
    have v3 : |v^3| ≤ 27*y := by
      rw [pow_succ]
      exact (abs_mul_bound v2 (by linarith : |v| ≤ 3)).trans (by linarith)
    have b : p 3*v/2+p 4*v^2+p 5*v^3 ≤ 120*y := by
      linarith only [(le_abs_self _).trans (abs_mul_bound (hp 3) v1),
        (le_abs_self _).trans (abs_mul_bound (hp 4) v2),
        (le_abs_self _).trans (abs_mul_bound (hp 5) v3),hy]
    linarith only [line,mul_le_mul_of_nonneg_right b (sq_nonneg d),y4,hy]
  · have m : 1 ≤ |d| := by
      linarith only [h,mul_le_mul_of_nonneg_left hy1 (abs_nonneg d)]
    have big : |d| ≤ y*d^2 := by
      have D := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg d)
      rw [← mul_assoc,←sq,sq_abs] at D
      linarith
    have g : |1+s| ≤ 2 := by
      have h := abs_add_le (1:ℝ) s
      rw [hs,abs_one] at h
      linarith
    have a : |2*d+1| ≤ 3*|d| := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    have c : |p 2*s+p 3| ≤ 6 :=
      (abs_add_le _ _).trans (by linarith [(abs_mul_bound (hp 2) hs.le),hp 3])
    unfold baseCost
    linarith only [mul_le_mul_of_nonneg_right far (sq_nonneg d),
      (abs_le.mp (hp 0)).2,(abs_le.mp (abs_mul_bound (hp 1) hs.le)).2,
      (abs_le.mp (abs_mul_bound c (le_refl |d|))).2,(abs_le.mp (abs_mul_bound g a)).1,
      big,m,hy,y4,y2]

private theorem dual_decomp (p : Fin 6 → ℝ) (x z s d v : ℝ)
    (xp : 0 < x) (hs : s = 1 ∨ s = -1) (hd : d = z-s*x) (hv : v = (z+s*x)/x^2) :
    col x z 4 = v^2*d^2 ∧
    (∑ j, p j * col x z j) = p 0 + p 1*s + (p 2*s+p 3)*d +
      (p 3*v/2 + p 4*v^2 + p 5*v^3)*d^2 +
      (1/x)*(p 1*d + (p 2+p 3*s)*d^2/2 - p 5*s*(v^2*d^2)) := by
  rw [hv,hd]
  rcases hs with rfl|rfl <;> constructor <;>
    norm_num [sumSix,indexSix2,indexSix3,indexSix4,indexSix5,col] <;> field_simp <;> ring

private theorem dual_fee (p : Fin 6 → ℝ) (x z s d : ℝ)
    (hx : 160 ≤ x) (hz : -x^2 ≤ z) (hd : d = z-s*x)
    (hs : (s = 1 ∧ 0 ≤ z) ∨ (s = -1 ∧ z ≤ -1)) (hp : ∀ i, |p i| ≤ 3)
    (line : p 0 + p 1*s + (p 2*s+p 3)*d ≤ baseCost s d)
    (far : ∀ v : ℝ, ∀ y : ℝ, 0 ≤ y → -1-y ≤ v →
       p 3*v/2 + p 4*v^2 + p 5*v^3 ≤ 1/4 + 2*y*(1+v^2)) :
    (∑ j, p j * col x z j) ≤
      (1 + 1200/x)*fee x z + (1/x)*(24000 + 150*col x z 4) := by
  have xp : 0 < x := by linarith
  let v := (z+s*x)/x^2
  let y := 1/x
  have yp : 0 < y := by unfold y; positivity
  have y1 : y ≤ 1 := by unfold y; rw [div_le_iff₀ xp];linarith
  have hss : s = 1 ∨ s = -1 := hs.imp And.left And.left
  have s1 : |s| = 1 := by rcases hss with rfl|rfl <;> norm_num
  have vl : -1-y ≤ v := by
    dsimp [y,v]
    rw [le_div_iff₀ (by positivity)]
    field_simp
    rcases hss with rfl|rfl <;> linarith
  have vn : |d| * y ≤ 1 → |v| ≤ 3*y := by
    dsimp [y,v]
    rw [←mul_div_assoc,mul_one,div_le_iff₀ xp,abs_div,abs_of_pos (show 0 < x^2 by positivity),
      ←mul_div_assoc,mul_one]
    intro h
    rw [one_mul,abs_le,hd] at h
    rw [div_le_div_iff₀ (by positivity) xp,show 3*x^2=3*x*x by ring]
    apply mul_le_mul_of_nonneg_right _ xp.le
    rw [abs_le]
    rcases hss with rfl|rfl <;> constructor <;> linarith
  have bd := dual_remote p d v y s yp s1 hp line (far v y yp.le vl) vn y1
  have he := fee_approx x z s d (by linarith) hd hs
  have co := fee_coercive x z s d hx hss he
  have left : baseCost s d ≤ fee x z + 10*y*(1+d^2) := by
    rw [show 10*y*(1+d^2) = 10*(1+d^2)/x by unfold y; ring]
    linarith only [(abs_le.mp he).1]
  have e1 : p 1*d ≤ 3*(1+d^2) :=
    (le_abs_self _).trans (abs_mul_bound (hp 1) (by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (d+1),sq_nonneg (d-1)]))
  have e2 : p 2+p 3*s ≤ 6 := by
    linarith [(abs_le.mp (hp 2)).2,(abs_le.mp (abs_mul_bound (hp 3) s1.le)).2]
  have e3 : -3 ≤ p 5*s := by linarith [(abs_le.mp (abs_mul_bound (hp 5) s1.le)).1]
  have e : p 1*d + (p 2+p 3*s)*d^2/2 - p 5*s*(v^2*d^2) ≤ 10*(1+d^2+v^2*d^2) := by
    have W : 0 ≤ v^2*d^2 := by positivity
    linarith only [e1,mul_le_mul_of_nonneg_right e2 (sq_nonneg d),
      mul_le_mul_of_nonneg_right e3 W,sq_nonneg d,W]
  obtain ⟨eq4,eq⟩ := dual_decomp p x z s d v xp hss hd rfl
  rw [eq,eq4,show 1200/x=1200*y by unfold y; ring]
  change _ + y*_ ≤ _ + y*_
  linarith only [bd,left,mul_le_mul_of_nonneg_left co yp.le,
    mul_le_mul_of_nonneg_left e yp.le,yp,mul_nonneg yp.le (sq_nonneg d),
    mul_nonneg yp.le (show 0 ≤ v^2*d^2 by positivity)]

private theorem dual_loss (t k : ℕ) (ht : t = 5 ∨ t = 6)
    (x : ℝ) (hx : 160 ≤ x) (xk : x^2 = k)
    (L : ℝ) (hl : L ∈ prior_blind_poisson_losses t k) :
    mark t |phase x| - 30000/x ≤ x^3 * (1/(2*x)-L) := by
  obtain ⟨n,a,w,hw,hm,rfl⟩ := hl
  have xp : 0 < x := by linarith
  have hc := (prior_blind_poisson_high_order_moments t k ht x xp xk a w).mp hm
  rw [←cost_eq t k ht x xp xk a w hc]
  let u := |phase x|
  have hu : 0 ≤ u := abs_nonneg _
  have hh : u ≤ 1/2 := (phase_abs xp.le).2
  obtain ⟨q,hq,hqu⟩ : ∃ q : ℝ, (q=1 ∨ q= -1) ∧ q*u = phase x := by
    by_cases h : 0 ≤ phase x
    · exact ⟨1,Or.inl rfl,by rw [one_mul];exact abs_of_nonneg h⟩
    · exact ⟨-1,Or.inr rfl,by dsimp [u];rw [abs_of_neg (not_le.mp h)];ring⟩
  let p := dual t q u
  obtain ⟨eq,absent,hp,far⟩ := dual_props t q u hq hu hh
  have pt (i : Fin n) : (∑ j, p j * col x (a i-k) j) ≤
      (1+1200/x)*fee x (a i-k) + (1/x)*(24000 + 150*col x (a i-k) 4) := by
    obtain ⟨s,hs⟩ : ∃ s : ℝ, (s=1 ∧ 0 ≤ (a i:ℝ)-k) ∨ (s= -1 ∧ (a i:ℝ)-k ≤ -1) := by
      by_cases h : k ≤ a i
      · exact ⟨1,Or.inl ⟨rfl,sub_nonneg.mpr (by exact_mod_cast h)⟩⟩
      · have : (a i:ℝ)+1 ≤ k := by exact_mod_cast (show a i+1 ≤ k by omega)
        exact ⟨-1,Or.inr ⟨rfl,by linarith⟩⟩
    apply dual_fee p x _ s ((a i:ℝ)-k-s*x) hx (by linarith [Nat.cast_nonneg (α:=ℝ) (a i)]) rfl hs hp _ far
    have hss : s=1 ∨ s= -1 := hs.imp And.left And.left
    apply dual_lattice t q u s _ hq hu hh hss
    rw [hqu,phase]
    rcases hss with rfl|rfl
    · exact ⟨(a i:ℤ)-k-center x,by push_cast;ring⟩
    · exact ⟨(a i:ℤ)-k+center x,by push_cast;ring⟩
  have H := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (pt i) (hw i).le)
  have lhs : (∑ i, w i * ∑ j, p j * col x (a i-k) j) = ∑ j, p j * goal x j := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp_rw [show ∀ i, w i*(p j*col x (a i-k) j) = p j*(w i*col x (a i-k) j)
      from fun i => mul_left_comm _ _ _,←mul_sum]
    by_cases h : j.val < t
    · rw [hc j h]
    · have : j = 5 := Fin.ext (show j.val = 5 by omega)
      rw [this,show p 5 = 0 from absent (by omega),zero_mul,zero_mul]
  have w0 : ∑ i, w i = 1 := by simpa [col,goal] using hc 0 (by simp;omega)
  have w4 : ∑ i, w i * col x (a i-k) 4 = 2+1/x^2 := hc 4 (by simp;omega)
  have rhs (i : Fin n) : w i * ((1+1200/x)*fee x (a i-k) + (1/x)*(24000+150*col x (a i-k) 4)) =
      (1+1200/x)*(w i * fee x (a i-k)) + (24000/x)*w i + (150/x)*(w i * col x (a i-k) 4) := by ring
  rw [lhs] at H
  simp only [rhs,sum_add_distrib,←mul_sum,w0,w4] at H
  let y := 1/x
  have yp : 0 < y := by unfold y; positivity
  have yl : y ≤ 1 := by unfold y;rw [div_le_iff₀ xp];linarith
  have yy : y^2 ≤ y := by nlinarith
  have yz : y^4 ≤ y := by nlinarith [sq_nonneg (y-y^2),pow_le_pow_left₀ (sq_nonneg y) yy 2]
  have trig : (∑ j, p j * goal x j) =
      mark t u + p 4*y^2 + p 5*(8*y^2+y^4) := by
    change p 0 + p 3/2 + 2*p 4 = mark t u at eq
    rw [← eq]
    norm_num [sumSix,indexSix2,indexSix3,indexSix4,indexSix5,goal,y]
    ring
  have mark2 : mark t u ≤ 2 := by unfold mark; split_ifs <;> nlinarith [sq_nonneg u]
  have low : mark t u - 30*y ≤ ∑ j, p j * goal x j := by
    rw [trig]
    linarith only [yy,yz,mul_le_mul_of_nonneg_right (abs_le.mp (hp 4)).1 (sq_nonneg y),
      mul_le_mul_of_nonneg_right (abs_le.mp (hp 5)).1 (show 0 ≤ 8*y^2+y^4 by positivity)]
  rw [show 1200/x=1200*y by unfold y;ring,show 24000/x=24000*y by unfold y;ring,
    show 150/x=150*y by unfold y;ring,show 1/x^2=y^2 by unfold y;ring] at H
  rw [show 30000/x=30000*y by unfold y;ring]
  change mark t u - _ ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 1+1200*y by positivity)
  change ∀ i, |p i| ≤ 3 at hp
  linarith only [low,H,mul_le_mul_of_nonneg_left mark2 yp.le,
    mul_le_mul_of_nonneg_left yy yp.le, sq_nonneg y,yp]

private theorem cost_lower (t k : ℕ) (ht : t = 5 ∨ t = 6)
    (x : ℝ) (hx : 160 ≤ x) (xk : x^2 = k)
    (L : ℝ) (hl : IsLUB (prior_blind_poisson_losses t k) L) :
    mark t |phase x| - 30000/x ≤ x^3 * (1/(2*x)-L) := by
  have xp : 0 < x := by linarith
  have p : 0 < x^3 := by positivity
  rw [← div_le_iff₀' p,le_sub_comm]
  apply hl.2
  intro y hy
  rw [le_sub_comm,div_le_iff₀' p]
  exact dual_loss t k ht x hx xk y hy

end
end PBHigh

theorem prior_blind_poisson_high_order_dual (t k : ℕ) (ht : t = 5 ∨ t = 6)
    (x : ℝ) (hx : 160 ≤ x) (xk : x^2 = k)
    (L : ℝ) (hl : IsLUB (prior_blind_poisson_losses t k) L) :
    PBHigh.mark t |PBHigh.phase x| - 30000/x ≤ x^3 * (1/(2*x)-L) := by
  exact PBHigh.cost_lower t k ht x hx xk L hl
