import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Weight

/-!
# cradle_trigonometric_cardinal_decay

Topic: classical_mechanics   Node: 584df3fd40c6

Provenance: helper lemma. OP-3551. AFTD low-mode rounding route on arXiv:2008.01685. A local estimate for the trigonometric cardinal products used in the reflected trials. Related interpolation and sampling estimates in arXiv:1612.04018 and arXiv:2202.04722.

Let M≥1 be an integer and K=2M+1. Let 0≤e≤10⁻⁸, |a|≤e and real nodes bⱼ for −M≤j≤M satisfy |bⱼ−j|≤e. Write Lₘ(a)=∏_{−M≤j≤M, j≠m} sin(π(a−bⱼ)/K)/sin(π(bₘ−bⱼ)/K). Then (1+|m|)³(Lₘ(a)−[m=0])⁴≤(10000e)⁴ at each index m.
-/

namespace CradleCard
open Finset Real
noncomputable section
set_option maxHeartbeats 1500000
variable {M T : ℕ} {e a u x y : ℝ} {b : ℤ → ℝ} {j m : ℤ}

def I (M : ℕ) := Icc (-(M:ℤ)) (M:ℤ)
def W (M : ℕ) (d : ℤ) := if d < -(M:ℤ) then d+(2*(M:ℤ)+1)
  else if (M:ℤ) < d then d-(2*(M:ℤ)+1) else d
def K (M : ℕ) : ℝ := 2*(M:ℝ)+1
def S (M : ℕ) (x : ℝ) := sin (π*x/K M)
def R (M : ℕ) (m j : ℤ) := |(W M (m-j):ℝ)|
def L (M : ℕ) (x : ℝ) := Real.log |S M x|
def B (T : ℕ) (r : ℝ) := 1/r-1/(r+T)

lemma kp (M : ℕ) : 0<K M := by unfold K;positivity
lemma zi (M : ℕ) : 0 ∈ I M := by simp [I]
lemma wrap (hm : m ∈ I M) (hj : j ∈ I M) :
    W M (m-j) ∈ I M ∧ W M (m-W M (m-j))=j ∧ (W M (m-j)=0 ↔ j=m) := by
  simp only [I,mem_Icc] at *
  unfold W
  split_ifs <;> omega
lemma low (hm : m ∈ I M) (hj : j ∈ (I M).erase m) : 1 ≤ R M m j := by
  have ne := mt (wrap hm (mem_erase.mp hj).2).2.2.mp (mem_erase.mp hj).1
  have o : (1:ℤ) ≤ |W M (m-j)| := by have := abs_pos.mpr ne;omega
  unfold R
  exact_mod_cast o

lemma rr (hm : m ∈ I M) : R M 0 m=|(m:ℝ)| := by
  have : W M (0-m) = -m := by
    simp only [I,mem_Icc] at hm
    unfold W
    split_ifs <;> omega
  rw [R,this,Int.cast_neg,abs_neg]

lemma cancel (hm : m ∈ I M) (f : ℤ → ℝ) :
    ∑ j ∈ (I M).erase m, f (W M (m-j)) = ∑ d ∈ (I M).erase 0, f d := by
  refine sum_bij' (fun j _ => W M (m-j)) (fun d _ => W M (m-d)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j h
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨mt (wrap hm mem).2.2.mp ne,(wrap hm mem).1⟩
  · intro d h
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    refine mem_erase.mpr ⟨fun e => ne ?_,(wrap hm mem).1⟩
    rw [←(wrap hm mem).2.1,e]
    exact (wrap hm hm).2.2.mpr rfl
  · exact fun _ h => (wrap hm (mem_erase.mp h).2).2.1
  exact fun _ h => (wrap hm (mem_erase.mp h).2).2.1

lemma periodic (M : ℕ) (d : ℤ) (t : ℝ) :
    |S M ((d:ℝ)+t)|=|S M ((W M d:ℝ)+t)| := by
  have kp' := kp M
  unfold W
  split_ifs
  · have eq : π*((↑(d+(2*(M:ℤ)+1)):ℝ)+t)/K M = π*((d:ℝ)+t)/K M+π := by
      push_cast
      unfold K
      field_simp
      ring
    rw [S,S,eq,sin_add_pi,abs_neg]
  · have eq : π*((↑(d-(2*(M:ℤ)+1)):ℝ)+t)/K M = π*((d:ℝ)+t)/K M-π := by
      push_cast
      unfold K
      field_simp
      ring
    rw [S,S,eq,sin_sub_pi,abs_neg]
  rfl

lemma floor (hm : m ∈ I M) (hj : j ∈ (I M).erase m) :
    2*R M m j ≤ K M*|S M ((m:ℝ)-j)| := by
  let d := W M (m-j)
  have dd : |(d:ℝ)| ≤ M := by
    have u : |d| ≤ (M:ℤ) := abs_le.mpr (mem_Icc.mp (wrap hm (mem_erase.mp hj).2).1)
    exact_mod_cast u
  have v := periodic M (m-j) 0
  simp only [Int.cast_sub,add_zero] at v
  rw [v]
  have k := kp M
  have bp : 0<π := Real.pi_pos
  have e : |π*(d:ℝ)/K M| ≤ π/2 := by
    rw [abs_div,abs_mul,abs_of_pos k,abs_of_pos bp,div_le_iff₀ k,K]
    nlinarith
  have y := Real.mul_abs_le_abs_sin e
  rw [abs_div,abs_mul,abs_of_pos k,abs_of_pos bp] at y
  change 2*|(d:ℝ)| ≤ K M*|sin (π*(d:ℝ)/K M)|
  calc
    _ = K M*(2/π*(π*|(d:ℝ)|/K M)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left y k.le

lemma bp (T : ℕ) {r : ℝ} (p : 0 < r) : 0 ≤ B T r :=
  sub_nonneg.mpr (one_div_le_one_div_of_le p (le_add_of_nonneg_right (Nat.cast_nonneg _)))

lemma series (M T : ℕ) :
    ∑ j ∈ range M, B T ((j:ℝ)+1) ≤ 1+Real.log T := by
  let f (j : ℕ) := 1/((j:ℝ)+1)
  have eq : (∑ j ∈ range M, f j)-(∑ j ∈ range M, f (T+j)) =
      (∑ j ∈ range T, f j)-(∑ j ∈ range T, f (M+j)) := by
    have y := sum_range_add f M T
    rw [Nat.add_comm M T,sum_range_add] at y
    linarith
  have e (j : ℕ) : B T ((j:ℝ)+1) = f j - f (T+j) := by
    unfold B f;push_cast;ring
  simp_rw [e]
  rw [sum_sub_distrib,eq]
  apply le_trans (sub_le_self _ (sum_nonneg fun _ _ => by unfold f;positivity))
  have y := harmonic_le_one_add_log T
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at y
  apply le_trans _ y
  apply le_of_eq
  refine sum_bij' (fun j _ => j+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ ?_
  · intro j h;rw [mem_range] at h;rw [mem_Icc];omega
  · intro j h;rw [mem_Icc] at h;rw [mem_range];omega
  · intro j _;omega
  · intro j h;rw [mem_Icc] at h;omega
  intro j _;simp [f]

lemma center (M T : ℕ) :
    ∑ j ∈ (I M).erase 0, B T |(j:ℝ)| ≤ 2*(1+Real.log T) := by
  have eq : (I M).erase 0 = Icc 1 (M:ℤ) ∪ Icc (-(M:ℤ)) (-1) := by
    ext j;simp only [mem_erase,I,mem_Icc,mem_union];omega
  have dis : Disjoint (Icc 1 (M:ℤ)) (Icc (-(M:ℤ)) (-1)) := by
    rw [disjoint_left];intro a h g;rw [mem_Icc] at h g;omega
  have pos : ∑ j ∈ range M, B T ((j:ℝ)+1) =
      ∑ j ∈ Icc 1 (M:ℤ), B T |(j:ℝ)| := by
    refine sum_bij' (fun j _ => (j:ℤ)+1) (fun i _ => i.toNat-1) ?_ ?_ ?_ ?_ ?_
    · intro j h;rw [mem_range] at h;rw [mem_Icc];omega
    · intro j h;rw [mem_Icc] at h;rw [mem_range];omega
    · intro j _;omega
    · intro j h;rw [mem_Icc] at h;omega
    intro j _;push_cast;rw [abs_of_pos (by positivity)]
  have neg : ∑ j ∈ range M, B T ((j:ℝ)+1) =
      ∑ j ∈ Icc (-(M:ℤ)) (-1), B T |(j:ℝ)| := by
    refine sum_bij' (fun j _ => -((j:ℤ)+1)) (fun i _ => (-i).toNat-1) ?_ ?_ ?_ ?_ ?_
    · intro j h;rw [mem_range] at h;rw [mem_Icc];omega
    · intro j h;rw [mem_Icc] at h;rw [mem_range];omega
    · intro j _;omega
    · intro j h;rw [mem_Icc] at h;omega
    intro j _;push_cast;rw [abs_neg,abs_of_pos (by positivity)]
  rw [eq,sum_union dis,←pos,←neg,two_mul]
  exact add_le_add (series M T) (series M T)

lemma radial (hm : m ∈ I M) {s : Finset ℤ} (sub : s ⊆ (I M).erase m) (T : ℕ) :
    ∑ j ∈ s, B T (R M m j) ≤ 2*(1+Real.log T) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => bp T (by linarith [low hm hj])))
  exact le_trans (cancel hm (fun d => B T |(d:ℝ)|)).le (center M T)

def Q (M : ℕ) (x u : ℝ) := S M (x+u)/S M x

lemma sine (M : ℕ) (x : ℝ) : K M*|S M x| ≤ 4*|x| := by
  have k := kp M
  have t := Real.abs_sin_le_abs (x:=π*x/K M)
  rw [abs_div,abs_mul,abs_of_pos k,abs_of_pos pi_pos,le_div_iff₀ k] at t
  rw [mul_comm]
  exact t.trans (mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg x))

lemma diff (M : ℕ) (x u : ℝ) : K M*|S M (x+u)-S M x| ≤ 4*|u| := by
  have k := kp M
  have t := Real.abs_sin_sub_sin_le (π*(x+u)/K M) (π*x/K M)
  rw [show π*(x+u)/K M-π*x/K M=π*u/K M by ring,
    abs_div,abs_mul,abs_of_pos k,abs_of_pos pi_pos,le_div_iff₀ k] at t
  rw [mul_comm]
  exact t.trans (mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg u))

variable {r s : ℝ}

lemma nz (pr : 1 ≤ r) (xr : r ≤ K M*|S M x|) : S M x ≠ 0 := by
  intro g;rw [g,abs_zero,mul_zero] at xr;linarith

lemma qest (pr : 1 ≤ r) (xr : r ≤ K M*|S M x|) (pu : |u| ≤ e) :
    |Q M x u-1| ≤ 4*e/r := by
  have pe := (abs_nonneg _).trans pu
  have ne := nz pr xr
  rw [Q,div_sub_one ne,abs_div]
  apply le_trans (b:=4*e/(K M*|S M x|)) _ (div_le_div_of_nonneg_left (by positivity)
    (by linarith) xr)
  rw [div_le_div_iff₀ (abs_pos.mpr ne) (by linarith)]
  have t := diff M x u
  nlinarith only [mul_le_mul_of_nonneg_right (show K M*|S M (x+u)-S M x| ≤ 4*e by
    linarith only [t,pu]) (abs_nonneg (S M x))]

lemma qpos (pr : 1 ≤ r) (xr : r ≤ K M*|S M x|) (pu : |u| ≤ e) (se : e ≤ 1/10^8) :
    1/2 ≤ Q M x u := by
  have b := (qest pr xr pu).trans (show 4*e/r ≤ 1/2 by
    rw [div_le_iff₀ (by linarith)];linarith)
  linarith only [abs_le.mp b]

lemma loglip (px : 1/2 ≤ x) (py : 1/2 ≤ y) :
    |Real.log x-Real.log y| ≤ 2*|x-y| := by
  have a : 0<x := by linarith
  have b : 0<y := by linarith
  have e := Real.log_le_sub_one_of_pos (div_pos a b)
  have f := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div a.ne' b.ne',div_sub_one b.ne',le_div_iff₀ b] at e
  rw [Real.log_div b.ne' a.ne',div_sub_one a.ne',le_div_iff₀ a] at f
  rw [abs_le]
  constructor
  · by_cases t : 0 ≤ Real.log y-Real.log x
    · nlinarith only [f,neg_le_abs (x-y),mul_le_mul_of_nonneg_right px t]
    linarith [abs_nonneg (x-y)]
  by_cases t : 0 ≤ Real.log x-Real.log y
  · nlinarith only [e,le_abs_self (x-y),mul_le_mul_of_nonneg_right py t]
  linarith [abs_nonneg (x-y)]

lemma small (pr : 1 ≤ r) (xr : r ≤ K M*|S M x|) (pu : |u| ≤ e) (se : e ≤ 1/10^8) :
    S M (x+u) ≠ 0 ∧ |L M (x+u)-L M x| ≤ 8*e := by
  have g := qpos pr xr pu se
  have ne : S M (x+u) ≠ 0 := by
    intro h;rw [Q,h,zero_div] at g;norm_num at g
  have p := loglip g (show (1:ℝ)/2 ≤ 1 by norm_num)
  rw [log_one,sub_zero] at p
  have b := (qest pr xr pu).trans (show 4*e/r ≤ 4*e by
    exact div_le_self (by linarith [abs_nonneg u]) pr)
  simp only [L,Real.log_abs]
  rw [Q,Real.log_div ne (nz pr xr)] at p
  unfold Q at b
  exact ⟨ne,by linarith⟩

lemma fine (pr : 1 ≤ r) (xr : r ≤ K M*|S M x|) (ps : 1 ≤ s)
    (ys : s ≤ K M*|S M y|) (pu : |u| ≤ e) (xy : |y-x| ≤ (T:ℝ)) :
    |Q M x u-Q M y u| ≤ 16*e*T/(r*s) := by
  have a := nz pr xr
  have b := nz ps ys
  have h : S M (x+u)*S M y-S M x*S M (y+u)=S M u*S M (y-x) := by
    unfold S
    rw [mul_add,mul_add π y u,mul_sub,add_div,add_div,sub_div,
      sin_add,sin_add,sin_sub]
    ring
  rw [Q,Q,div_sub_div _ _ a b,h,abs_div,abs_mul,abs_mul]
  have p := (abs_nonneg _).trans pu
  have w := mul_le_mul ((sine M u).trans (mul_le_mul_of_nonneg_left pu (by norm_num : (0:ℝ)≤4)))
    ((sine M (y-x)).trans (mul_le_mul_of_nonneg_left xy (by norm_num : (0:ℝ)≤4)))
    (mul_nonneg (kp M).le (abs_nonneg _)) (by positivity)
  rw [div_le_div_iff₀ (mul_pos (abs_pos.mpr a) (abs_pos.mpr b))
    (mul_pos (by linarith) (by linarith))]
  have z := mul_le_mul xr ys (by linarith) (mul_nonneg (kp M).le (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left z (mul_nonneg (abs_nonneg (S M u)) (abs_nonneg (S M (y-x)))),
    mul_le_mul_of_nonneg_right w (mul_nonneg (abs_nonneg (S M x)) (abs_nonneg (S M y)))]

lemma mix (pr : 1 ≤ r) (ps : 1 ≤ s) (pt : 1 ≤ T) (pe : 0≤e) (h : r ≤ s)
    (a : x ≤ 4*e/r+4*e/s) (f : x ≤ 16*e*T/(r*s)) :
    x ≤ 32*e*(B T r+B T s) := by
  have pr' : 0<r := by linarith
  have ps' : 0<s := by linarith
  have pt' : (0:ℝ)<T := by exact_mod_cast pt
  apply le_trans (b:=32*e*B T r) _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (bp T ps')) (by positivity))
  unfold B
  by_cases w : r ≤ T
  · apply le_trans a
    have d := div_le_div_of_nonneg_left (show 0≤4*e by positivity) pr' h
    apply le_trans (b:=4*e/r+4*e/r) (by linarith)
    field_simp
    nlinarith
  apply le_trans f
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (show r+(T:ℝ)≤2*s by linarith)
    (show 0≤e*T by positivity)]

lemma cross (pr : 1 ≤ r) (xr : r ≤ K M*|S M x|) (ps : 1 ≤ s)
    (ys : s ≤ K M*|S M y|) (pu : |u| ≤ e) (se : e ≤ 1/10^8)
    (pt : 1 ≤ T) (xy : |y-x| ≤ (T:ℝ)) :
    |(L M (x+u)-L M x)-(L M (y+u)-L M y)| ≤ 64*e*(B T r+B T s) := by
  have v := loglip (qpos pr xr pu se) (qpos ps ys pu se)
  simp only [L,Real.log_abs]
  rw [Q,Q,Real.log_div (small pr xr pu se).1 (nz pr xr),Real.log_div
    (small ps ys pu se).1 (nz ps ys)] at v
  have p := (abs_nonneg _).trans pu
  have a : |Q M x u-Q M y u| ≤ 4*e/r+4*e/s := by
    have z := qest ps ys pu
    rw [abs_sub_comm] at z
    exact (abs_sub_le _ 1 _).trans (add_le_add (qest pr xr pu) z)
  have f := fine pr xr ps ys pu xy
  have z : |Q M x u-Q M y u| ≤ 32*e*(B T r+B T s) := by
    rcases le_total r s with h|h
    · exact mix pr ps pt p h a f
    rw [add_comm] at a
    rw [mul_comm r s] at f
    rw [add_comm]
    exact mix ps pr pt p h a f
  unfold Q at z
  linarith

def U (M : ℕ) (b : ℤ → ℝ) (m : ℤ) (x : ℝ) :=
  ∑ j ∈ (I M).erase m, L M (x-b j)
def N (j : ℤ) := (j:ℝ)
def H (M : ℕ) (t : ℝ) := ∑ d ∈ (I M).erase 0, L M ((d:ℝ)+t)

lemma grid (hm : m ∈ I M) (t : ℝ) :
    U M N m ((m:ℝ)+t) = H M t := by
  rw [H,←cancel hm (fun d => L M ((d:ℝ)+t))]
  refine sum_congr rfl fun j _ => ?_
  rw [L,L,←periodic,N,Int.cast_sub]
  ring_nf

lemma even (M : ℕ) (t : ℝ) : H M (-t)=H M t := by
  have flip (j : ℤ) (h : j ∈ (I M).erase 0) : -j ∈ (I M).erase 0 := by
    simp only [I,mem_erase,mem_Icc] at *
    omega
  refine sum_bij' (fun d _ => -d) (fun j _ => -j) flip flip
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro d _
  rw [L,L,S,S,Int.cast_neg,show π*(-(d:ℝ)+t)/K M=-(π*((d:ℝ)+ -t)/K M) by ring,
    sin_neg,abs_neg]

lemma above (hm : m ∈ I M) (hej : j ∈ (I M).erase m) (hu : |u| ≤ e)
    (se : e≤1/10^8) :
    R M m j ≤ K M*|S M ((m:ℝ)+u-j)| := by
  have d := mul_le_mul_of_nonneg_left
    (abs_sub_abs_le_abs_sub (S M ((m:ℝ)-j)) (S M ((m:ℝ)+u-j))) (kp M).le
  rw [abs_sub_comm (S M _)] at d
  rw [show (m:ℝ)+u-j=(m:ℝ)-j+u by ring] at d ⊢
  linarith only [d,low hm hej,floor hm hej,diff M ((m:ℝ)-j) u,hu,se]

lemma at0 (hj : j ∈ (I M).erase 0) (hu : |u|≤e) (se : e≤1/10^8) :
    |(L M ((j:ℝ)+u)-L M j)-(L M j-L M ((j:ℝ)+ -u))| ≤
      128*e*B 1 |(j:ℝ)| := by
  have r := low (zi M) hj
  rw [rr (mem_erase.mp hj).2] at r
  have h (t : ℝ) (ht : |t|≤e) : |(j:ℝ)| ≤ K M*|S M ((j:ℝ)+t)| := by
    have y := above (zi M) hj (show |-t|≤e by rwa [abs_neg]) se
    rw [rr (mem_erase.mp hj).2,Int.cast_zero,zero_add,
      show -t-(j:ℝ) = -((j:ℝ)+t) by ring,S,mul_neg,neg_div,sin_neg,abs_neg] at y
    exact y
  have a := h 0 (by rw [abs_zero];exact (abs_nonneg _).trans hu)
  rw [add_zero] at a
  have v := cross r a r (h (-u) (by rwa [abs_neg])) hu se (T:=1) le_rfl
    (by rw [add_sub_cancel_left,abs_neg,Nat.cast_one];linarith)
  rw [show (j:ℝ)+ -u+u=j by ring] at v
  linarith only [v]

lemma near0 (M : ℕ) (hu : |u| ≤ e) (se : e≤1/10^8) :
    |H M u-H M 0| ≤ 128*e := by
  let A (d : ℤ) := L M ((d:ℝ)+u)-L M d
  let D (d : ℤ) := L M d-L M ((d:ℝ)+ -u)
  have z : |∑ d ∈ (I M).erase 0, (A d-D d)| ≤ 128*e*2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have a := sum_le_sum (s:=(I M).erase 0) (fun j h => at0 h hu se)
    rw [←mul_sum] at a
    have b := center M 1
    norm_num at b
    exact a.trans (mul_le_mul_of_nonneg_left b (by linarith [abs_nonneg u]))
  have eq : (∑ d ∈ (I M).erase 0, (A d-D d)) = (H M u-H M 0)-(H M 0-H M (-u)) := by
    simp only [A,D,sum_sub_distrib,H,add_zero]
  rw [eq,even,show (H M u-H M 0)-(H M 0-H M u)=2*(H M u-H M 0) by ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at z
  linarith

structure Info (M : ℕ) (e : ℝ) (b : ℤ → ℝ) : Prop where
  pe : 0 ≤ e
  se : e ≤ 1/10^8
  sb : ∀ j ∈ I M, |b j-(j:ℝ)|≤e

variable (h : Info M e b)
include h

lemma shift (hm : m ∈ I M) (sa : |a-(m:ℝ)|≤e) :
    |U M b m a-U M b m (m:ℝ)| ≤ 384*e := by
  let t := a-(m:ℝ)
  have v : a=(m:ℝ)+t := by unfold t;ring
  have z (j : ℤ) (hj : j ∈ (I M).erase m) :
      |(L M (a-b j)-L M (a-j))-(L M ((m:ℝ)-b j)-L M ((m:ℝ)-j))| ≤
        128*e*B 1 (R M m j) := by
    have pr := low hm hj
    have xx := above hm hj sa h.se
    rw [add_sub_cancel] at xx
    have yy : R M m j ≤ K M*|S M ((m:ℝ)-j)| := by linarith only [floor hm hj,pr]
    have r := cross pr xx pr yy (show |(j:ℝ)-b j| ≤ e by
      rw [abs_sub_comm];exact h.sb _ (mem_erase.mp hj).2) h.se (T:=1) le_rfl
        (by rw [sub_sub_sub_cancel_right,abs_sub_comm,Nat.cast_one];linarith [h.se])
    rw [sub_add_sub_cancel,sub_add_sub_cancel] at r
    linarith only [r]
  have y : |(U M b m a-U M N m a)-(U M b m m-U M N m m)| ≤ 128*e*2 := by
    unfold U N
    rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have r := sum_le_sum z
    rw [←mul_sum] at r
    have c := radial hm (Subset.refl _) 1
    norm_num at c
    exact r.trans (mul_le_mul_of_nonneg_left c (by linarith [h.pe]))
  have a' : U M N m a = H M t := by rw [v,grid hm]
  have b' := grid hm 0
  rw [add_zero] at b'
  rw [a',b'] at y
  have w := near0 M (show |t| ≤ e from sa) h.se
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp y,abs_le.mp w]

def Z (M : ℕ) (b : ℤ → ℝ) (m j : ℤ) :=
  L M ((m:ℝ)-b j)-L M ((m:ℝ)-j)

lemma point (hm : m ∈ I M) (hj : j ∈ (I M).erase m) :
    |Z M b m j| ≤ 8*e := by
  have pr := low hm hj
  have x : R M m j ≤ K M*|S M ((m:ℝ)-j)| := by linarith only [floor hm hj,pr]
  have y := (small pr x (show |(j:ℝ)-b j| ≤ e by
    rw [abs_sub_comm];exact h.sb j (mem_erase.mp hj).2) h.se).2
  rwa [sub_add_sub_cancel] at y

lemma common (hm : m ∈ I M) (pt : 1 ≤ T) (st : |(m:ℝ)| ≤ (T:ℝ))
    {s : Finset ℤ} (sm : s ⊆ (I M).erase m) (sz : s ⊆ (I M).erase 0) :
    |∑ j ∈ s, (Z M b 0 j-Z M b m j)| ≤ 256*e*(1+Real.log T) := by
  have z (j : ℤ) (hj : j ∈ s) :
      |Z M b 0 j-Z M b m j| ≤ 64*e*(B T (R M 0 j)+B T (R M m j)) := by
    have pr := low (zi M) (sz hj)
    have ps := low hm (sm hj)
    have x : R M 0 j ≤ K M*|S M ((↑(0:ℤ):ℝ)-j)| := by linarith only [floor (zi M) (sz hj),pr]
    have y : R M m j ≤ K M*|S M ((m:ℝ)-j)| := by linarith only [floor hm (sm hj),ps]
    have v := cross pr x ps y (show |(j:ℝ)-b j| ≤ e by
      rw [abs_sub_comm];exact h.sb j (mem_erase.mp (sm hj)).2) h.se pt
        (by rw [sub_sub_sub_cancel_right,Int.cast_zero,sub_zero];exact st)
    rwa [sub_add_sub_cancel,sub_add_sub_cancel] at v
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have v := sum_le_sum z
  rw [←mul_sum,sum_add_distrib] at v
  apply le_trans v
  have t := add_le_add (radial (zi M) sz T) (radial hm sm T)
  linarith only [mul_le_mul_of_nonneg_left t h.pe]

lemma move (hm : m ∈ I M) (mz : m≠0) (pt : 1 ≤ T) (st : |(m:ℝ)| ≤ (T:ℝ)) :
    |U M b 0 0-U M b m m| ≤ 256*e*(1+Real.log T)+16*e := by
  have eq (i : ℤ) (hi : i ∈ I M) :
      U M b i i = H M 0 + ∑ j ∈ (I M).erase i, Z M b i j := by
    have z := grid hi 0
    rw [add_zero] at z
    rw [←z]
    simp only [Z,U,N,sum_sub_distrib,add_sub_cancel]
  let s := ((I M).erase 0).erase m
  have sm : s ⊆ (I M).erase m :=
    fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1,(mem_erase.mp (mem_erase.mp hj).2).2⟩
  have sz : s ⊆ (I M).erase 0 := erase_subset _ _
  have z := common h hm pt st sm sz
  have a : m ∈ (I M).erase 0 := mem_erase.mpr ⟨mz,hm⟩
  have c : 0 ∈ (I M).erase m := mem_erase.mpr ⟨mz.symm,zi M⟩
  have eb := sum_erase_add _ (Z M b m) c
  rw [show ((I M).erase m).erase 0=((I M).erase 0).erase m by
    ext j;simp only [mem_erase];tauto] at eb
  rw [show (0:ℝ) = (↑(0:ℤ):ℝ) from (Int.cast_zero).symm,eq _ (zi M),eq m hm,
    ←sum_erase_add _ (Z M b 0) a,←eb,abs_le]
  unfold s at z
  rw [sum_sub_distrib] at z
  constructor <;> linarith only [abs_le.mp z,abs_le.mp (point h (zi M) a),abs_le.mp (point h hm c)]

def D (M : ℕ) (b : ℤ → ℝ) (m : ℤ) (x : ℝ) := ∏ j ∈ (I M).erase m, |S M (x-b j)|

lemma ss (hm : m ∈ I M) (sa : |a-(m:ℝ)|≤e) (hj : j ∈ (I M).erase m) :
    R M m j ≤ K M*|S M (a-b j)| ∧ 0 < S M (a-b j)/S M ((m:ℝ)-j) := by
  let u := (a-b j)-((m:ℝ)-j)
  have back : (m:ℝ)-j+u=a-b j := by unfold u;ring
  have bnd : |u| ≤ 2*e := by
    rw [show u=(a-m)-(b j-j) by unfold u;ring]
    exact (abs_sub _ _).trans (by linarith only [sa,h.sb j (mem_erase.mp hj).2])
  have pr := low hm hj
  have g := floor hm hj
  have z := mul_le_mul_of_nonneg_left
    (abs_sub_abs_le_abs_sub (S M ((m:ℝ)-j)) (S M (a-b j))) (kp M).le
  rw [abs_sub_comm (S M _)] at z
  have t := diff M ((m:ℝ)-j) u
  rw [back] at t
  have q := qest pr (show R M m j ≤ K M*|S M ((m:ℝ)-j)| by linarith) bnd
  have ne : 4*(2*e)/R M m j < 1 := by
    rw [div_lt_iff₀ (by linarith)];linarith [h.se]
  rw [Q,back] at q
  exact ⟨by linarith [h.se],by linarith only [abs_le.mp q,ne]⟩

lemma dp (hm : m ∈ I M) (sa : |a-(m:ℝ)|≤e) :
    0 < D M b m a ∧ Real.log (D M b m a)=U M b m a := by
  have p (j : ℤ) (hj : j ∈ (I M).erase m) : 0 < |S M (a-b j)| :=
    abs_pos.mpr (nz (low hm hj) (ss h hm sa hj).1)
  exact ⟨prod_pos p,Real.log_prod (fun j hj => (p j hj).ne')⟩

def card (M : ℕ) (a : ℝ) (b : ℤ → ℝ) (m : ℤ) :=
  ∏ j ∈ (I M).erase m, S M (a-b j)/S M (b m-b j)
def weight (M : ℕ) (a : ℝ) (b : ℤ → ℝ) (m : ℤ) :=
  D M b 0 a / D M b m (b m)

lemma origin (sa : |a|≤e) : |card M a b 0-1|≤1536*e := by
  have sa' : |a-(↑(0:ℤ):ℝ)|≤e := by simpa
  have w := h.sb 0 (zi M)
  have r : 0 < card M a b 0 := by
    refine prod_pos fun j hj => ?_
    have n := nz (low (zi M) hj) (show R M 0 j ≤ K M*|S M ((↑(0:ℤ):ℝ)-j)| by
      linarith only [floor (zi M) hj,low (zi M) hj])
    have p := div_pos (ss h (zi M) sa' hj).2 (ss h (zi M) w hj).2
    rwa [div_div_div_cancel_right₀ n] at p
  have q : card M a b 0=weight M a b 0 := by
    rw [←abs_of_pos r,card,prod_div_distrib,abs_div,abs_prod,abs_prod]
    rfl
  have g := dp h (zi M) sa'
  have t := dp h (zi M) w
  have z : |Real.log (card M a b 0)| ≤ 768*e := by
    rw [q,weight,Real.log_div g.1.ne' t.1.ne',g.2,t.2,abs_le]
    constructor <;> linarith only [abs_le.mp (shift h (zi M) sa'),abs_le.mp (shift h (zi M) w)]
  have v := Real.abs_exp_sub_one_le (z.trans (by linarith only [h.se]))
  rw [Real.exp_log r] at v
  linarith

lemma bound (sa : |a|≤e) (hm : m ∈ I M) (mz : m≠0) :
    (weight M a b m)^4 ≤ 3*|(m:ℝ)| := by
  let t := m.natAbs
  have tv : (t:ℝ) = |(m:ℝ)| := by simp [t]
  have pt : 1≤t := by unfold t;omega
  have p : 1≤(t:ℝ) := by exact_mod_cast pt
  have po : 0≤Real.log (t:ℝ) := Real.log_nonneg p
  have sa' : |a-(↑(0:ℤ):ℝ)|≤e := by simpa
  have g := dp h (zi M) sa'
  have y := dp h hm (h.sb m hm)
  have z : Real.log (weight M a b m) ≤ 1040*e*(1+Real.log (t:ℝ)) := by
    rw [weight,Real.log_div g.1.ne' y.1.ne',g.2,y.2]
    have w := (abs_le.mp (shift h (zi M) sa')).2
    rw [Int.cast_zero] at w
    linarith only [w,(abs_le.mp (move h hm mz pt tv.ge)).2,
      (abs_le.mp (shift h hm (h.sb m hm))).1,mul_nonneg h.pe po]
  have ep : 0<weight M a b m := div_pos g.1 y.1
  have bnd : Real.log ((weight M a b m)^4) ≤ 1+Real.log (t:ℝ) := by
    rw [Real.log_pow];push_cast
    linarith only [z,mul_le_mul_of_nonneg_right h.se (show 0≤1+Real.log (t:ℝ) by linarith),
      po]
  have tt : 0 < (t:ℝ) := by linarith
  have w := Real.exp_le_exp.mpr bnd
  rw [Real.exp_log (by positivity),Real.exp_add,Real.exp_log tt,tv] at w
  exact w.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (abs_nonneg _))

lemma tail (sa : |a|≤e) (hm : m ∈ I M) (mz : m≠0) :
    (1+|(m:ℝ)|)^3*(card M a b m)^4 ≤ (10000*e)^4 := by
  have sa' : |a-(↑(0:ℤ):ℝ)|≤e := by simpa
  have g := dp h (zi M) sa'
  have z := dp h hm (h.sb m hm)
  have wp : 0<weight M a b m := div_pos g.1 z.1
  have equ : |card M a b m| *|S M (a-b m)|=weight M a b m*|S M (a-b 0)| := by
    have y := (prod_erase_mul _ (fun j => |S M (a-b j)|) hm).trans
      (prod_erase_mul _ (fun j => |S M (a-b j)|) (zi M)).symm
    rw [card,prod_div_distrib,abs_div,abs_prod,abs_prod,weight,D,D,
      div_mul_eq_mul_div,div_mul_eq_mul_div,y]
  have sm : m ∈ (I M).erase 0 := mem_erase.mpr ⟨mz,hm⟩
  have dy := (ss h (zi M) sa' sm).1
  have pr := low (zi M) sm
  rw [rr hm] at dy pr
  have b0 := h.sb 0 (zi M)
  rw [Int.cast_zero,sub_zero] at b0
  have v : K M*|S M (a-b 0)| ≤ 8*e := (sine _ _).trans (by linarith [abs_sub a (b 0)])
  have u : |card M a b m| *|(m:ℝ)| ≤ weight M a b m*(8*e) := by
    linarith only [mul_le_mul_of_nonneg_left dy (abs_nonneg (card M a b m)),
      congrArg (fun z => z*K M) equ,mul_le_mul_of_nonneg_left v wp.le]
  have a1 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) u 4
  rw [mul_pow,mul_pow,show |card M a b m|^4=(card M a b m)^4 from Even.pow_abs (by decide : Even 4) _] at a1
  have b1 := mul_le_mul_of_nonneg_right (bound h sa hm mz) (show 0≤(8*e)^4 by positivity)
  have c1 := pow_le_pow_left₀ (show 0≤1+|(m:ℝ)| by positivity)
    (show 1+|(m:ℝ)| ≤ 2*|(m:ℝ)| by linarith) 3
  apply le_of_mul_le_mul_right _ (show 0 < |(m:ℝ)| by linarith)
  linarith only [mul_le_mul_of_nonneg_right c1
      (show 0 ≤ (card M a b m)^4*|(m:ℝ)| by positivity),a1,b1,
    show 0≤e^4*|(m:ℝ)| by positivity]

end
end CradleCard

theorem cradle_trigonometric_cardinal_decay {M : ℕ} {e a : ℝ}
    (pM : 1 ≤ M) (pe : 0 ≤ e) (se : e ≤ 1/10^8) (sa : |a| ≤ e)
    (b : ℤ → ℝ) (sb : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |b j-(j:ℝ)| ≤ e)
    (m : ℤ) (hm : m ∈ Finset.Icc (-(M:ℤ)) (M:ℤ)) :
    let K := 2*(M:ℝ)+1
    let L := ∏ j ∈ (Finset.Icc (-(M:ℤ)) (M:ℤ)).erase m,
      Real.sin (Real.pi*(a-b j)/K) / Real.sin (Real.pi*(b m-b j)/K)
    (1+|(m:ℝ)|)^3 * (L - if m=0 then 1 else 0)^4 ≤ (10000*e)^4 := by
  have h : CradleCard.Info M e b := ⟨pe,se,sb⟩
  change (1+|(m:ℝ)|)^3 * (CradleCard.card M a b m - if m=0 then 1 else 0)^4 ≤ _
  by_cases z : m=0
  · subst m
    rw [if_pos rfl,Int.cast_zero,abs_zero,add_zero,one_pow,one_mul]
    have g := (CradleCard.origin h sa).trans (show 1536*e ≤ 10000*e by linarith)
    simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg _) g 4
  rw [if_neg z,sub_zero]
  exact CradleCard.tail h sa hm z
