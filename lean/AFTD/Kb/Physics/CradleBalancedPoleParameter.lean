import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainSecantComparison
import AFTD.Kb.Physics.CradleRoundingMonotoneCorrection
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.Delta

/-!
# cradle_balanced_pole_parameter

Topic: classical_mechanics   Node: fab2eddd1cf7

Provenance: helper lemma. AFTD helper for the long-chain construction in OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V.

For N = n+1 ≥ K ≥ 10¹² and an odd integer D between 16K and 32K, take h = 10¹⁶/K². There exists a grid G with the stated cutoff and sine spacing bounds and a parameter 0 ≤ b ≤ h²/100. With t = π/(2N), set sᵢ = sin(it), q(x) = b max(0,1/(1+h−x)−2) and g(u) = u√(1−q(u²)). Use g(sᵢ) through the cutoff a, followed by g(sₐ) + 65537(i−a)t/D. The sum of relative squared changes from sᵢ over i > 0 is at most h + 2nb + 100/K, with equality if b is positive.
-/

namespace CradlePole
open Finset CradleWave
open CradleCuts hiding P
noncomputable section

def q (h b x : ℝ) := b * max 0 (1/(1+h-x)-2)
def g (h b u : ℝ) := u * Real.sqrt (1-q h b (u^2))

structure Param (h b : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1
  nonneg : 0 ≤ b
  cap : b ≤ h^2/100

variable {h b x y u v : ℝ} (p : Param h b)

theorem zero_q (h b x : ℝ) (hp : 0 < h) (xu : x < 1/4) : q h b x = 0 := by
  have e : 1/(1+h-x) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [q,max_eq_left (by linarith : 1/(1+h-x)-2 ≤ 0),mul_zero]

include p
theorem qb (xu : x ≤ 1) : 0 ≤ q h b x ∧ q h b x ≤ h/100 := by
  have a := p.pos
  have c := p.nonneg
  have d : max 0 (1/(1+h-x)-2) ≤ 1/h :=
    max_le (by positivity) ((sub_le_self _ (by norm_num)).trans
      (one_div_le_one_div_of_le a (by linarith)))
  exact ⟨mul_nonneg c (le_max_left _ _),(mul_le_mul_of_nonneg_left d c).trans
    (by field_simp; linarith [p.cap])⟩

theorem qdiff (xy : x ≤ y) (yu : y ≤ 1) :
    0 ≤ q h b y - q h b x ∧
    q h b y - q h b x ≤ b/(1+h-x)/(1+h-y)*(y-x) := by
  have h1 : 0 < 1+h-y := by linarith [p.pos]
  have h2 : 0 < 1+h-x := by linarith
  have d := one_div_le_one_div_of_le h1 (show 1+h-y ≤ 1+h-x by linarith)
  have e : max 0 (1/(1+h-y)-2) - max 0 (1/(1+h-x)-2) ≤
      1/(1+h-y)-1/(1+h-x) := by
    rcases max_choice (0:ℝ) (1/(1+h-y)-2) with w|w
    · linarith [le_max_left (0:ℝ) (1/(1+h-x)-2)]
    · linarith [le_max_right (0:ℝ) (1/(1+h-x)-2)]
  rw [q,q,←mul_sub]
  exact ⟨mul_nonneg p.nonneg (sub_nonneg.mpr (max_le_max le_rfl (by linarith))),
    (mul_le_mul_of_nonneg_left e p.nonneg).trans_eq (by field_simp;ring)⟩

theorem qlip (xy : x ≤ y) (yu : y ≤ 1) :
    q h b y-q h b x ≤ (y-x)/100 := by
  have hp := p.pos
  refine (qdiff p xy yu).2.trans ?_
  have c : b/(1+h-x)/(1+h-y) ≤ 1/100 := by
    rw [div_le_iff₀ (by linarith),div_le_iff₀ (by linarith)]
    nlinarith [p.cap,mul_le_mul (show h ≤ 1+h-y by linarith)
      (show h ≤ 1+h-x by linarith) hp.le (by linarith)]
  exact (mul_le_mul_of_nonneg_right c (sub_nonneg.mpr xy)).trans_eq (by ring)

theorem gb (pu : 0 ≤ u) (uu : u ≤ 1) : u/2 ≤ g h b u ∧ g h b u ≤ u := by
  obtain ⟨l,r⟩ := qb p (show u^2 ≤ 1 by nlinarith)
  have sq := Real.sq_sqrt (show 0 ≤ 1-q h b (u^2) by linarith [p.small])
  have a := Real.sqrt_nonneg (1-q h b (u^2))
  have e : 1/2 ≤ Real.sqrt (1-q h b (u^2)) := by nlinarith [p.small]
  have c : Real.sqrt (1-q h b (u^2)) ≤ 1 := by nlinarith
  exact ⟨by unfold g;linarith [mul_le_mul_of_nonneg_left e pu],
    mul_le_of_le_one_right pu c⟩

theorem gdiff (pu : 0 ≤ u) (uv : u ≤ v) (vv : v ≤ 1) :
    (v-u)/2 ≤ g h b v-g h b u ∧ g h b v-g h b u ≤ v-u := by
  have a : u^2 ≤ v^2 := by nlinarith
  have c : v^2 ≤ 1 := by nlinarith
  obtain ⟨l,r⟩ := qb p c
  obtain ⟨l',r'⟩ := qb p (a.trans c)
  have d := p.small
  let U := Real.sqrt (1-q h b (u^2))
  let V := Real.sqrt (1-q h b (v^2))
  have vs : V^2 = 1-q h b (v^2) := Real.sq_sqrt (by linarith)
  have us : U^2 = 1-q h b (u^2) := Real.sq_sqrt (by linarith)
  have pv : 3/4 ≤ V := by
    have : 0 ≤ V := Real.sqrt_nonneg _
    nlinarith
  have up : U ≤ 1 := by nlinarith
  have vu : V ≤ U := Real.sqrt_le_sqrt (by linarith [(qdiff p a c).1])
  have w : U-V ≤ (v-u)/4 := by
    have b1 : (v^2-u^2) ≤ 2*(v-u) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr uv) (show 0 ≤ 2-v-u by linarith)]
    nlinarith only [us,vs,qlip p a c,b1,uv,mul_nonneg (sub_nonneg.mpr vu)
      (show 0 ≤ U+V-1 by linarith)]
  change (v-u)/2 ≤ v*V-u*U ∧ v*V-u*U ≤ v-u
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right pv (sub_nonneg.mpr uv),
      mul_le_of_le_one_left (sub_nonneg.mpr vu) (show u ≤ 1 by linarith),w]
  · nlinarith only [mul_le_mul_of_nonneg_right up (sub_nonneg.mpr uv),
      mul_le_mul_of_nonneg_left vu (pu.trans uv)]

theorem inv_g (pu : 0 ≤ u) (uu : u ≤ 1) {z : ℝ} (pz : 0 ≤ z) (zu : z ≤ g h b u) :
    ∃ v ∈ Set.Icc 0 u, g h b v = z := by
  have a : ContinuousOn (g h b) (Set.Icc 0 u) := by
    unfold g q
    have c : ∀ x ∈ Set.Icc 0 u, 1+h-x^2 ≠ 0 :=
      fun x hx => ne_of_gt (by nlinarith [hx.1,hx.2,p.pos])
    fun_prop (disch := assumption)
  exact intermediate_value_Icc pu a ⟨by simpa [g] using pz,zu⟩


theorem qfactor (xu : x ≤ 1) :
    b/(1+h-x) ≤ q h b x + 2*b := by
  unfold q
  linarith only [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ)
    (1/(1+h-x)-2)) p.nonneg,show b*(1/(1+h-x)-2) = b/(1+h-x)-2*b by ring]

theorem bulk_num (px : 0 ≤ x) (xu : x ≤ 1) (py : 0 ≤ y) (yu : y ≤ 1)
    {r s : ℝ} (pr : 0 ≤ r)
    (rs : s*(1+h-y) ≤ (q h b x+2*b)*r) (sp : 0 ≤ s) :
    s*(1+h/2-y) ≤ (q h b x+2*b)*((1-q h b x)*r-y*s) := by
  obtain ⟨c,d⟩ := qb p xu
  have z : b ≤ h/100 := by nlinarith [p.cap,p.pos,p.small]
  have a : (1+h/2-y) + (q h b x+2*b)*y ≤ (1-q h b x)*(1+h-y) := by
    nlinarith [p.pos,p.small,mul_le_of_le_one_right p.nonneg yu,
      mul_le_of_le_one_right c p.small]
  linarith only [mul_le_mul_of_nonneg_left a sp, mul_le_mul_of_nonneg_left rs
    (show 0 ≤ 1-q h b x by linarith [p.small])]

theorem both_bulk (px : 0 ≤ x) (xy : x < y) (yu : y ≤ 1)
    {z w : ℝ} (rz : z = (1+ -q h b x)*x) (rw : w = (1+ -q h b y)*y)
    (zw : z < w) :
    link h b x y z w (-q h b x) (-q h b y) ∧
    link h b y x w z (-q h b y) (-q h b x) := by
  have py := px.trans xy.le
  have xu := xy.le.trans yu
  obtain ⟨l,u⟩ := qdiff p xy.le yu
  have a : 0 < 1+h-y := by linarith [p.pos]
  have c : 0 < 1+h-x := by linarith
  have t := sub_nonneg.mpr xy.le
  constructor
  · have v := bulk_num p px xu py yu t (s := q h b y-q h b x) (by
      refine (mul_le_mul_of_nonneg_right u a.le).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (qfactor p xu) t)
      field_simp) l
    unfold link
    rw [← neg_div_neg_eq (-q h b x- -q h b y),neg_sub,neg_sub,div_le_div_iff₀ (show 0 < 1+h/2-y by linarith [p.pos]) (sub_pos.mpr zw)]
    rw [rw,rz]
    linarith only [v]
  · have v := bulk_num p py yu px xu t (s := q h b y-q h b x) (by
      refine (mul_le_mul_of_nonneg_right u c.le).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (qfactor p yu) t)
      field_simp) l
    unfold link
    rw [div_le_div_iff₀ (show 0 < 1+h/2-x by linarith [p.pos]) (sub_pos.mpr zw),rw,rz]
    linarith only [v]

theorem both_tail (xy : x ≤ y) (yu : y ≤ 1)
    {z w d e : ℝ} (zw : z < w) (t : w-z ≤ 2*(e-d)) (du : d ≤ h/10) (eu : e ≤ h/10) :
    link h b x y z w d e ∧ link h b y x w z e d := by
  have v : 1/2 ≤ (e-d)/(w-z) := (le_div_iff₀ (sub_pos.mpr zw)).mpr (by linarith)
  constructor
  · rw [link,← neg_div_neg_eq (d-e),neg_sub,neg_sub]
    exact le_trans ((div_le_iff₀ (by linarith [p.pos])).mpr (by linarith [p.pos,p.nonneg])) v
  · exact le_trans ((div_le_iff₀ (by linarith [p.pos])).mpr (by linarith [p.pos,p.nonneg])) v

theorem cross (xy : x < y) (yu : y ≤ 1)
    {z w d e m s r : ℝ} (zw : z < s) (sw : s ≤ w)
    (nz : d ≤ 0) (nr : r ≤ 0) (re : r ≤ e)
    (bound : w-z ≤ 1+h/2-x)
    (a : link h b x m z s d r) (c : link h b m x s z r d) (my : m ≤ y) :
    link h b x y z w d e ∧ link h b y x w z e d := by
  have u : 0 < 1+h/2-y := by linarith [p.pos]
  have v : 0 < 1+h/2-x := by linarith
  have t : 0 < 1+h/2-m := by linarith
  have f : 0 < w-z := by linarith
  have g : 0 < s-z := by linarith
  have k := p.nonneg
  have negdiv {a b c : ℝ} (na : a ≤ 0) (bp : 0 < b) (bc : b ≤ c) : a/b ≤ a/c :=
    (div_le_div_iff₀ bp (bp.trans_le bc)).mpr (mul_le_mul_of_nonpos_left bc na)
  constructor
  · rw [link,←neg_div_neg_eq (d-e),neg_sub,neg_sub]
    rw [link,←neg_div_neg_eq (d-r),neg_sub,neg_sub] at a
    by_cases q : 0 ≤ e-d
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) u.le).trans (div_nonneg q f.le)
    refine le_trans (negdiv (by linarith : d-2*b ≤ 0) u
      (show 1+h/2-y ≤ 1+h/2-m by linarith)) (a.trans ?_)
    exact (negdiv (by linarith : r-d ≤ 0) g (by linarith : s-z ≤ w-z)).trans
      (div_le_div_of_nonneg_right (by linarith) f.le)
  · rw [link,div_le_div_iff₀ v f]
    rw [link,div_le_div_iff₀ v g] at c
    linarith only [c,mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr re),
      mul_nonpos_of_nonpos_of_nonneg (show r-2*b ≤ 0 by linarith) (sub_nonneg.mpr sw)]

end
end CradlePole


namespace CradlePole
open CradleCuts Finset CradleWave
noncomputable section
variable {n K D : ℕ} {h b : ℝ}

def sn (i : Fin (n+1)) := Real.sin (i.val*t (n+1))
def jt (i : Fin (n+1)) := i.val*t (n+1)
def gap (a i : Fin (n+1)) := 65537*((i.val:ℝ)-a.val)
def rate (n D : ℕ) := (D:ℝ) / t (n+1)
def width (K : ℕ) := 10^16/(K:ℝ)^2

structure Grid (n K D : ℕ) (h : ℝ) where
  a : Fin (n+1)
  odd : Odd D
  cap : 65537 ≤ D
  big : 16384 ≤ K
  wide : 16*(K:ℝ) ≤ D
  init : 0 < h
  stop : h ≤ 1/100
  start : 0 < a
  cut : 32*((n+1:ℕ):ℝ) ≤ K*(((n+1:ℕ):ℝ)-a.val)
  tail : 1-h/4 ≤ (sn a)^2
  last : 3/4 ≤ sn a
  high : ∀ i, a ≤ i → gap a i / rate n D ≤ h/100000
  thin : ∀ i j, a ≤ i → i ≤ j → sn j-sn i ≤ gap i j / rate n D / 24

theorem sb (i : Fin (n+1)) : 0 ≤ sn i ∧ sn i < 1 := by
  obtain ⟨p,u,_⟩ := angle i.isLt
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi p (by linarith [Real.pi_pos]),
    (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos],u.le⟩
      ⟨by linarith [Real.pi_pos],le_rfl⟩ u).trans_eq Real.sin_pi_div_two⟩

theorem sm (n : ℕ) : StrictMono (sn (n:=n)) := by
  intro i j h
  obtain ⟨p,u,_⟩ := angle i.isLt
  obtain ⟨p',u',_⟩ := angle j.isLt
  exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos],u.le⟩
    ⟨by linarith [Real.pi_pos],u'.le⟩
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (tp (by omega)))

theorem gp (i j : Fin (n+1)) (ij : i ≤ j) : 0 ≤ gap i j :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr ij))

theorem tb (n : ℕ) : t (n+1)*((n+1:ℕ):ℝ) ≤ 2 := by
  unfold t
  field_simp
  linarith [Real.pi_lt_four]

theorem mk_grid (hn : K ≤ n+1) (large : 10^12 ≤ K) (odd : Odd D)
    (low : 16*K ≤ D) (hi : D ≤ 32*K) :
    Nonempty (Grid n K D (width K)) := by
  let N := n+1
  let h := width K
  have pn : 2 ≤ N := by unfold N;omega
  have kp : (10:ℝ)^12 ≤ K := by exact_mod_cast large
  have lp : (16:ℝ)*K ≤ D := by exact_mod_cast low
  have up : (D:ℝ) ≤ 32*K := by exact_mod_cast hi
  have kn : (K:ℝ) ≤ N := by exact_mod_cast hn
  have dp : 0 < (D:ℝ) := by linarith
  have pk : 0 < (K:ℝ) := by linarith
  have np : 0 < (N:ℝ) := by linarith
  have pt := tp (show 0 < N by omega)
  obtain ⟨B,hb,nb,cut,c⟩ := choose_cut pn (show 128 ≤ K by omega)
  let a : Fin (n+1) := ⟨B,hb⟩
  have A : a.val = B := rfl
  have d : (K:ℝ)*(N-B) ≤ 33*N := by linarith
  have ht : t N * N ≤ 2 := tb n
  have e : ((N:ℝ)-B)*t N ≤ 66/K := by
    rw [le_div_iff₀ pk]
    linarith only [mul_le_mul_of_nonneg_right d pt.le,ht]
  have cos (x : ℝ) (l : B*t N ≤ x) (u : x ≤ Real.pi/2) :
      Real.cos x ≤ 66/K := by
    rw [← Real.sin_pi_div_two_sub]
    have v : (N:ℝ)*t N = Real.pi/2 := by unfold t;field_simp
    exact (Real.sin_le (sub_nonneg.mpr u)).trans (by linarith)
  have ss : 1-h/4 ≤ (sn a)^2 := by
    have c0 := cos (B*t N) le_rfl (angle hb).2.1.le
    have cp : 0 ≤ Real.cos (B*t N) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(angle hb).1,Real.pi_pos],(angle hb).2.1.le⟩
    have u : (66/(K:ℝ))^2 ≤ h/4 := by unfold h width;field_simp;norm_num
    change 1-h/4 ≤ Real.sin (B*t N)^2
    linarith [pow_le_pow_left₀ cp c0 2,Real.sin_sq_add_cos_sq (B*t N)]
  have hp : 0 < h := by unfold h width; positivity
  have hu : h ≤ 1/100 := by
    unfold h width
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨a, odd, by omega, by omega, lp,hp,hu,
    (show 0 < a.val from A.symm ▸ (show 0 < B by omega)),cut,ss,?_,?_,?_⟩
  · nlinarith [(sb a).1]
  · intro i _
    have l : (i.val:ℝ) ≤ N := by exact_mod_cast i.isLt.le
    change 65537*((i.val:ℝ)-B) / (D/t N) ≤ h/100000
    rw [div_div_eq_mul_div,div_le_iff₀ dp]
    have v : ((i.val:ℝ)-B)*t N ≤ 66/K :=
      (mul_le_mul_of_nonneg_right (by linarith) pt.le).trans e
    have u : 65537*(66/(K:ℝ)) ≤ h/100000*(16*K) := by
      unfold h width;field_simp;norm_num
    linarith only [v,u,mul_le_mul_of_nonneg_left lp (show 0 ≤ h/100000 by positivity)]
  · intro i j ai ij
    have l : (B:ℝ) ≤ i.val := by exact_mod_cast (show B ≤ i.val from ai)
    have r : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from ij)
    have il := mul_le_mul_of_nonneg_right l pt.le
    have ir := mul_le_mul_of_nonneg_right r pt.le
    have ju : (j.val:ℝ)*t N ≤ Real.pi/2 := (angle j.isLt).2.1.le
    let u := ((j.val:ℝ)*t N + i.val*t N)/2
    let v := ((j.val:ℝ)*t N - i.val*t N)/2
    have cu := cos u (by unfold u;linarith) (by unfold u;linarith)
    have pu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
      ⟨by unfold u;linarith [(angle hb).1,Real.pi_pos],by unfold u;linarith⟩
    have pv : 0 ≤ v := by unfold v;linarith
    have m := mul_le_mul_of_nonneg_right (Real.sin_le pv) pu
    have a1 : 66/(K:ℝ) ≤ 65537/D/24 := by
      field_simp; linarith
    have a2 := mul_le_mul_of_nonneg_left (cu.trans a1) pv
    unfold sn
    rw [Real.sin_sub_sin]
    change 2 * Real.sin v * Real.cos u ≤ 65537*((j.val:ℝ)-i.val)/(D/t N)/24
    rw [div_div_eq_mul_div]
    have id : 65537*((j.val:ℝ)-i.val)*t N/D/24 = 2*(v*(65537/D/24)) := by unfold v;ring
    linarith only [id,m,a2]

variable (G : Grid n K D h)
include G

theorem rate_bound : 8*K*((n+1:ℕ):ℝ) ≤ rate n D := by
  unfold rate
  rw [le_div_iff₀ (tp (by omega))]
  linarith only [mul_le_mul_of_nonneg_left (tb n) (Nat.cast_nonneg (α:=ℝ) K),G.wide]

theorem rp : 8 ≤ rate n D := by
  have pk : (16384:ℝ) ≤ K := by exact_mod_cast G.big
  have l : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
  exact le_trans (by nlinarith) (rate_bound G)

theorem scale_small : 1/rate n D ≤ 1/(8*K*((n+1:ℕ):ℝ)) := by
  have pk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by have := G.big;omega)
  exact one_div_le_one_div_of_le (by positivity) (rate_bound G)

theorem gap_size {S : ℝ} (lo : rate n D ≤ S) (hi : S ≤ rate n D + 8)
    (i : Fin (n+1)) (ai : G.a ≤ i) :
    0 ≤ gap G.a i / S ∧ gap G.a i / S ≤ h/100000 ∧
      |gap G.a i/S-gap G.a i/rate n D| ≤ 8/rate n D := by
  have t := rp G
  have p : 0 < rate n D := by linarith
  have s : 0 < S := by linarith
  have l := gp _ _ ai
  have v := G.high i ai
  have u : gap G.a i/S ≤ gap G.a i/rate n D := div_le_div_of_nonneg_left l p lo
  refine ⟨div_nonneg l s.le,u.trans v,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr u),neg_sub]
  have r : gap G.a i ≤ rate n D := by
    exact (div_le_one p).mp (by linarith [G.stop])
  field_simp
  nlinarith

end
end CradlePole


namespace CradlePole
open CradleCuts Finset CradleWave
noncomputable section
variable {n K D : ℕ} {h b : ℝ} (G : Grid n K D h)

def delta (G : Grid n K D h) (b S : ℝ) (u : Vec n) (i : Fin (n+1)) :=
  if i ≤ G.a then -q h b ((u i)^2)
  else ((g h b (sn G.a) + gap G.a i / S)/sn i)^2 - 1

def balance (G : Grid n K D h) (b : ℝ) :=
  total (delta G b (rate n D) sn) - (h + 2*n*b + 100/K)

theorem continuous_balance : Continuous (balance G) := by
  unfold balance total
  refine Continuous.sub (continuous_finsetSum _ fun i _ => ?_) (by fun_prop)
  unfold delta
  split <;> simp only [g,q] <;> fun_prop

theorem tail_val (p : Param h b) (S : ℝ) (u : Vec n) (ua : u G.a = sn G.a)
    {i : Fin (n+1)} (hi : G.a ≤ i) :
    delta G b S u i = ((g h b (sn G.a) + gap G.a i/S)/sn i)^2-1 := by
  unfold delta
  split
  · next w =>
    have ee : i = G.a := le_antisymm w hi
    subst i
    have pu : 0 < sn G.a := by linarith [G.last]
    have a := (qb p (show (sn G.a)^2 ≤ 1 by nlinarith [(sb G.a).1,(sb G.a).2])).2
    rw [ua,gap,sub_self,mul_zero,zero_div,add_zero,g,mul_div_cancel_left₀ _ pu.ne',
      Real.sq_sqrt (by linarith [p.small])]
    ring
  · rfl

theorem upper_choice : balance G (h^2/100) ≤ 0 := by
  have hp := G.init
  have hu := G.stop
  have p : Param h (h^2/100) := ⟨hp,by linarith,by positivity,le_rfl⟩
  have a : 0 < 1+h-(sn G.a)^2 := by nlinarith [(sb G.a).1,(sb G.a).2]
  have l : h/400 ≤ q h (h^2/100) ((sn G.a)^2) := by
    have v : 1/(4*h) ≤ 1/(1+h-(sn G.a)^2)-2 := by
      rw [le_sub_iff_add_le,le_div_iff₀ a]
      refine le_trans (mul_le_mul_of_nonneg_left
        (show 1+h-(sn G.a)^2 ≤ 2*h by linarith [G.tail]) (by positivity)) ?_
      field_simp; nlinarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (v.trans (le_max_right _ _)) (show 0 ≤ h^2/100 by positivity))
    field_simp;norm_num
  have ga : g h (h^2/100) (sn G.a) ≤ sn G.a-h/100000 := by
    have w := (qb p (show (sn G.a)^2 ≤ 1 by nlinarith [(sb G.a).1,(sb G.a).2])).2
    have c := Real.sq_sqrt (show 0 ≤ 1-q h (h^2/100) ((sn G.a)^2) by linarith)
    have r : Real.sqrt (1-q h (h^2/100) ((sn G.a)^2)) ≤ 1-h/800 := by nlinarith
    unfold g
    nlinarith only [mul_le_mul_of_nonneg_left r (sb G.a).1,
      mul_le_mul_of_nonneg_right G.last hp.le,hp]
  have e : total (delta G (h^2/100) (rate n D) sn) ≤ 0 := by
    apply sum_nonpos
    intro i _
    unfold delta
    split
    · exact neg_nonpos.mpr (qb p (show (sn i)^2 ≤ 1 by nlinarith [(sb i).1,(sb i).2])).1
    next z =>
      have ai := (not_le.mp z).le
      have se := (sm n).monotone ai
      have pi : 0 < sn i := by linarith [G.last]
      obtain ⟨lo,up,_⟩ := gap_size G (le_refl (rate n D)) (by linarith) i ai
      have v : 0 ≤ (g h (h^2/100) (sn G.a)+gap G.a i/rate n D)/sn i :=
        div_nonneg (by linarith [(gb p (sb G.a).1 (sb G.a).2.le).1,G.last]) pi.le
      have w : (g h (h^2/100) (sn G.a)+gap G.a i/rate n D)/sn i ≤ 1 :=
        (div_le_one pi).mpr (by linarith)
      nlinarith
  unfold balance
  exact sub_nonpos.mpr (e.trans (by positivity))

theorem choose_b :
    ∃ b, Param h b ∧ balance G b ≤ 0 ∧ (b = 0 ∨ balance G b = 0) := by
  by_cases a : balance G 0 ≤ 0
  · exact ⟨0,⟨G.init,by linarith [G.stop],le_rfl,by positivity⟩,a,Or.inl rfl⟩
  obtain ⟨b,⟨pb,ub⟩,e⟩ := intermediate_value_Icc'
    (show 0 ≤ h^2/100 by positivity) (continuous_balance G).continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨upper_choice G,(not_le.mp a).le⟩)
  exact ⟨b,⟨G.init,by linarith [G.stop],pb,ub⟩,e.le,Or.inr e⟩

end
end CradlePole

theorem cradle_balanced_pole_parameter{n K D : ℕ}
    (hn : K ≤ n+1) (large : 10^12 ≤ K) (odd : Odd D)
    (low : 16*K ≤ D) (hi : D ≤ 32*K) :
    ∃ (G : CradlePole.Grid n K D (CradlePole.width K)) (b : ℝ),
      CradlePole.Param (CradlePole.width K) b ∧ CradlePole.balance G b ≤ 0 ∧
      (b = 0 ∨ CradlePole.balance G b = 0) := by
  obtain ⟨G⟩ := CradlePole.mk_grid hn large odd low hi
  exact ⟨G,CradlePole.choose_b G⟩
