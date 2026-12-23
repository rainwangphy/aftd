import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpTwoZeroRule

/-!
# op4252_edge_branch_expansion

Topic: combinatorics   Node: 612fa37e6a5c

Provenance: helper lemma. OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Let natural sequences n,d and real sequences p,t,q indexed by naturals satisfy n≥8 and d≥12 everywhere, n tending to infinity, and y=2−n²/d tending to zero. Put x=1/n. Use the following formulas and hypotheses at every index. Use A_j=(j+d−2)/(2j+d−2), B_j=j/(2j+d−2), b_j=B_j A_(j−1) and R_j=j(j−1)/(2(2j+d−4)) at dimension d. Put D=R_(2n+4)−2R_(n+1), g=b_(n+1), u=b_(2n+3). Suppose 0<p<A_n, 0<t<1, t²≤64/n, q=A_n(p+t)−tp−g, (D−u+B_n p−A_n t)p=(1−t)(q+g) and (D−g+B_n p−A_n t)q+g b_(n+2)=(1−t)(D−g−u)p+b_n p². There are real sequences C,E,F,G on naturals tending respectively to 10,0,−6,0 such that eventually p=2x+C x²+E y and t=2x+F x²+G y.
-/

namespace BandTop
open CompactRule EvenZonal
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def coeff (d i : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => -coeff d i k * (i-2*k) * (i-2*k-1) /
      (2*(k+1:ℝ)*(d+2*i-4-2*k))

def coef (d i k : ℕ) := coeff d i k

lemma recC {d : ℕ} (hd : 12 ≤ d) (i k : ℕ) (h : k≤3) :
    coef d (i+1) (k+1) = coef d i (k+1)-b d i*coef d (i-1) k := by
  have d0 : (12:ℝ) ≤ d := by exact_mod_cast hd
  by_cases z : i=0
  · subst i
    interval_cases k <;> norm_num [coef,coeff,b,B]
  have i0 : (1:ℝ)≤ i := by exact_mod_cast (by omega : 1≤ i)
  unfold coef b A B
  rw [Nat.cast_sub (by omega : 1≤ i)]
  interval_cases k <;> norm_num [coeff] <;>
    field_simp (disch := (first | positivity | linarith)) <;> ring

def combine (a c : ℕ → ℝ) (r : ℕ → ℝ) (s : ℕ) : ℝ :=
  r s + (a 1+c 1)*r (s-2) +
    (a 2+a 1*c 1+c 2)*r (s-4) +
    (a 3+a 2*c 1+a 1*c 2+c 3)*r (s-6) +
    (a 4+a 3*c 1+a 2*c 2+a 1*c 3+c 4)*r (s-8)

def calcM (d n : ℕ) (r : ℕ → ℝ) (i j : ℕ) :=
  combine (coef d i) (coef d j) r (i+j-2*n)

lemma shift {d n : ℕ} (hd : 12 ≤ d) (r : ℕ → ℝ) (z : r 0=0) (i j : ℕ)
    (h : i+1+(j+1)≤2*n+10) :
    calcM d n r (i+1) (j+1) = calcM d n r i (j+2) +
      b d (j+1)*calcM d n r i j - b d i*calcM d n r (i-1) (j+1) := by
  unfold calcM
  let s := i+1+(j+1)-2*n
  have l : i+j-2*n=s-2 := by unfold s; omega
  have g : b d i*combine (coef d (i-1)) (coef d (j+1)) r (i-1+(j+1)-2*n) =
      b d i*combine (coef d (i-1)) (coef d (j+1)) r (s-2) := by
    by_cases a : i=0
    · simp [a,b,B]
    rw [show i-1+(j+1)-2*n=s-2 by unfold s; omega]
  rw [g,l,show i+(j+2)-2*n=s by unfold s; omega]
  change combine _ _ r s = _
  have h0 : s-2-8=0 := by unfold s; omega
  unfold combine
  rw [h0,z,show s-2-2=s-4 by omega,show s-2-4=s-6 by omega,show s-2-6=s-8 by omega]
  have a (i : ℕ) : coef d i 0 = 1 := rfl
  rw [recC hd i 0 (by omega),recC hd i 1 (by omega),recC hd i 2 (by omega),recC hd i 3 (by omega),
    recC hd (j+1) 0 (by omega),recC hd (j+1) 1 (by omega),
    recC hd (j+1) 2 (by omega),recC hd (j+1) 3 (by omega)]
  simp only [Nat.add_sub_cancel,a]
  ring

def raw (d n : ℕ) (v : ℕ → ℝ) (s : ℕ) : ℝ :=
  if h : s=0 then 0 else
    v (2*n+s) -
      (coef d (2*n+s) 1*raw d n v (s-2)+coef d (2*n+s) 2*raw d n v (s-4)+
       coef d (2*n+s) 3*raw d n v (s-6)+coef d (2*n+s) 4*raw d n v (s-8))
termination_by s
decreasing_by all_goals omega

lemma matchM {d n : ℕ} (hd : 12 ≤ d) {v : ℕ → ℝ}
    (z : ∀ i, 1 ≤ i → i≤2*n → v i=0)
    (j : ℕ) (hj : 1≤j) : calcM d n (raw d n v) 0 j = v j := by
  unfold calcM combine
  have c (k : ℕ) (h : 1≤k) (u : k≤4) : coef d 0 k = 0 := by
    interval_cases k <;> norm_num [coef,coeff]
  simp only [c 1 (by omega) (by omega),c 2 (by omega) (by omega),c 3 (by omega) (by omega),
    c 4 (by omega) (by omega),zero_add,zero_mul,Nat.zero_add]
  by_cases h : j ≤ 2*n
  · rw [show j-2*n=0 by omega,z j hj h]
    simp [raw]
  rw [raw,dif_neg (by omega : ¬ j-2*n=0),show 2*n+(j-2*n)=j by omega]
  ring

variable {ι : Type} [Fintype ι]
lemma top {d n : ℕ} (hd : 12 ≤ d) (hn : 8≤n) (w x : ι → ℝ) (α : ℝ)
    (base : ∀ i≤n, ∀ j≤n, W w x d i j=G d α i j) (i j : ℕ) (ij : i≤j)
    (hi : i+j≤2*n+10) :
    CompactRule.M w x α d i j = (if i=j then mass d i else 0)+
      calcM d n (raw d n (μ w x α d)) i j := by
  have h5 : 5≤d := by omega
  obtain ⟨h0,hk⟩ := exactLow w x α h5 base
  let r := raw d n (μ w x α d)
  have z : r 0=0 := by unfold r; rw [raw,dif_pos rfl]
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    by_cases hl : i+j≤2*n
    · have a : calcM d n r i j=0 := by
        unfold calcM combine
        rw [show i+j-2*n=0 by omega]
        simp [z]
      rw [show calcM d n (raw d n (μ w x α d)) i j=0 from a]
      by_cases zz : i+j=0
      · have ei : i=0 := by omega
        have ej : j=0 := by omega
        subst i j
        rw [if_pos rfl,add_zero]
        exact h0
      have e := getTop w x α h5 h0 i j ij (by omega) (fun k hk' hlt _ => hk k hk' (by omega))
      rw [hk _ (by omega) hl] at e
      exact e
    cases i with
    | zero =>
      rw [if_neg (by omega : 0≠j),zero_add,matchM hd hk j (by omega)]
      rfl
    | succ i =>
      obtain _|j := j
      · omega
      have a := ih i (by omega) (j+2) (by omega) (by omega)
      have c := ih i (by omega) j (by omega) (by omega)
      have e := ih (i-1) (by omega) (j+1) (by omega) (by omega)
      have m := CompactRule.comm w x α h5 i (j+1)
      rw [Nat.add_sub_cancel,a,c,e,if_neg (by omega : i≠j+2),
        if_neg (by omega : i-1≠j+1)] at m
      rw [shift hd r z i j (by omega)]
      by_cases eq : i=j
      · subst j
        rw [if_pos rfl,mass]
        rw [if_pos rfl] at m
        linear_combination m
      rw [if_neg (by omega : i+1≠j+1)]
      rw [if_neg eq] at m
      linear_combination m
end
end BandTop

namespace BandJet
noncomputable section
open Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

structure Four where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
deriving DecidableEq

def Four.const (x : ℚ) : Four := ⟨x,0,0,0⟩
def Four.add (x y : Four) : Four := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def Four.sub (x y : Four) : Four := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def Four.mul (x y : Four) : Four :=
  ⟨x.a*y.a,x.b*y.a+x.a*y.b,x.b*y.b+x.a*y.c+x.c*y.a,x.a*y.d+x.d*y.a⟩
def Four.div (x y : Four) : Four :=
  let a := x.a/y.a
  let b := (x.b-a*y.b)/y.a
  ⟨a,b,(x.c-a*y.c-b*y.b)/y.a,(x.d-a*y.d)/y.a⟩

structure Frame where
  h : ℕ → ℝ
  y : ℕ → ℝ
  hz : Tendsto h atTop (𝓝 0)
  yz : Tendsto y atTop (𝓝 0)

def Fit (r : Frame) (X : ℕ → ℝ) (u : Four) : Prop :=
  ∃ C D : ℕ → ℝ, Tendsto C atTop (𝓝 (u.c:ℝ)) ∧ Tendsto D atTop (𝓝 (u.d:ℝ)) ∧
    ∀ᶠ i in atTop, X i = u.a + (u.b:ℝ)*r.h i+C i*(r.h i)^2+D i*r.y i

variable {r : Frame} {X Y : ℕ → ℝ} {u v : Four}

lemma Fit.retag (f : Fit r X u) (e : u=v) : Fit r X v := e ▸ f

lemma Fit.congr (f : Fit r X u) (e : ∀ᶠ i in atTop, X i = Y i) : Fit r Y u := by
  obtain ⟨C,D,c,d,g⟩ := f
  refine ⟨C,D,c,d,?_⟩
  filter_upwards [e,g] with i hi hj using hi.symm.trans hj

lemma Fit.lim (f : Fit r X u) : Tendsto X atTop (𝓝 (u.a:ℝ)) := by
  obtain ⟨C,D,c,d,g⟩ := f
  have h := (((r.hz.const_mul (u.b:ℝ)).const_add (u.a:ℝ)).add (c.mul (r.hz.pow 2))).add
    (d.mul r.yz)
  simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero] at h
  apply h.congr'
  filter_upwards [g] with i hi using hi.symm

lemma cn (r : Frame) (a : ℚ) : Fit r (fun _ => (a:ℝ)) (Four.const a) := by
  refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_⟩ <;> simp [Four.const]

lemma stepH (r : Frame) : Fit r r.h ⟨0,1,0,0⟩ := by
  refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_⟩ <;> simp

lemma stepR (r : Frame) : Fit r (fun i => 2-r.y i) ⟨2,0,0,-1⟩ := by
  refine ⟨fun _ => 0,fun _ => -1,?_,?_,?_⟩ <;> simp [sub_eq_add_neg]

lemma Fit.add (f : Fit r X u) (g : Fit r Y v) :
    Fit r (fun i => X i+Y i) (u.add v) := by
  obtain ⟨A,B,a,b,e⟩ := f
  obtain ⟨C,D,c,d,j⟩ := g
  refine ⟨fun i => A i+C i,fun i => B i+D i,?_,?_,?_⟩
  · simpa only [Four.add,Rat.cast_add] using a.add c
  · simpa only [Four.add,Rat.cast_add] using b.add d
  filter_upwards [e,j] with i hi hj
  simp only [hi,hj,Four.add,Rat.cast_add]
  ring

lemma Fit.sub (f : Fit r X u) (g : Fit r Y v) :
    Fit r (fun i => X i-Y i) (u.sub v) := by
  obtain ⟨A,B,a,b,e⟩ := f
  obtain ⟨C,D,c,d,j⟩ := g
  refine ⟨fun i => A i-C i,fun i => B i-D i,?_,?_,?_⟩
  · simpa only [Four.sub,Rat.cast_sub] using a.sub c
  · simpa only [Four.sub,Rat.cast_sub] using b.sub d
  filter_upwards [e,j] with i hi hj
  simp only [hi,hj,Four.sub,Rat.cast_sub]
  ring

lemma Fit.mul (f : Fit r X u) (g : Fit r Y v) :
    Fit r (fun i => X i*Y i) (u.mul v) := by
  have gy := g.lim
  obtain ⟨A,B,a,b,e⟩ := f
  obtain ⟨C,D,c,d,j⟩ := g
  refine ⟨fun i => (u.b:ℝ)*v.b+((u.a:ℝ)+u.b*r.h i)*C i+A i*Y i,
    fun i => ((u.a:ℝ)+u.b*r.h i)*D i+B i*Y i,?_,?_,?_⟩
  · simpa only [Four.mul,Rat.cast_add,Rat.cast_mul,mul_zero,add_zero] using
      (((((r.hz.const_mul (u.b:ℝ)).const_add (u.a:ℝ)).mul c).const_add
        ((u.b:ℝ)*v.b)).add (a.mul gy))
  · simpa only [Four.mul,Rat.cast_add,Rat.cast_mul,mul_zero,add_zero] using
      ((((r.hz.const_mul (u.b:ℝ)).const_add (u.a:ℝ)).mul d).add (b.mul gy))
  filter_upwards [e,j] with i hi hj
  simp only [hi,hj,Four.mul,Rat.cast_add,Rat.cast_mul]
  ring

lemma Fit.div (f : Fit r X u) (g : Fit r Y v) (nz : v.a ≠ 0) :
    Fit r (fun i => X i/Y i) (u.div v) := by
  have gy := g.lim
  have n : (v.a:ℝ)≠0 := by exact_mod_cast nz
  let s : ℝ := (u.a:ℝ)/v.a
  let t : ℝ := ((u.b:ℝ)-s*v.b)/v.a
  have l : Tendsto (fun i => s+t*r.h i) atTop (𝓝 s) := by
    simpa only [mul_zero,add_zero] using (r.hz.const_mul t).const_add s
  obtain ⟨A,B,a,b,e⟩ := f
  obtain ⟨C,D,c,d,j⟩ := g
  refine ⟨fun i => (A i-(s+t*r.h i)*C i-t*v.b)/Y i,
          fun i => (B i-(s+t*r.h i)*D i)/Y i,?_,?_,?_⟩
  · simpa only [Four.div,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,s,t] using!
      (((a.sub (l.mul c)).sub_const (t*v.b)).div gy n)
  · simpa only [Four.div,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,s,t] using!
      ((b.sub (l.mul d)).div gy n)
  filter_upwards [e,j,gy.eventually (isOpen_ne.mem_nhds n)] with i hi hj hn
  have y0 : Y i≠0 := hn
  simp only [Four.div,Rat.cast_sub,Rat.cast_mul,Rat.cast_div]
  change X i/Y i = s+t*r.h i+(A i-(s+t*r.h i)*C i-t*v.b)/Y i*(r.h i)^2+
    (B i-(s+t*r.h i)*D i)/Y i*r.y i
  have s0 : s*v.a = u.a := div_mul_cancel₀ _ n
  have t0 : t*v.a = (u.b:ℝ)-s*v.b := div_mul_cancel₀ _ n
  field_simp
  linear_combination hi - (s+t*r.h i)*hj - s0 - r.h i*t0

lemma Fit.positive (f : Fit r X u) (a : u.a=0) (b : u.b=0) (c : 0<u.c) (d : 0<u.d)
    (h : ∀ᶠ i in atTop, 0<r.h i ∧ 0≤r.y i) : ∀ᶠ i in atTop, 0<X i := by
  obtain ⟨C,D,hc,hd,e⟩ := f
  filter_upwards [h,e,hc.eventually (lt_mem_nhds (by exact_mod_cast c : (0:ℝ)<u.c)),
    hd.eventually (lt_mem_nhds (by exact_mod_cast d : (0:ℝ)<u.d))] with i hi ei ci di
  rw [ei,a,b]
  obtain ⟨h0,h1⟩ := hi
  change 0<C i at ci
  change 0<D i at di
  simp only [Rat.cast_zero,zero_mul,zero_add]
  positivity

lemma Fit.positive1 (f : Fit r X u) (a : u.a=0) (b : 0<u.b) (d : 0<u.d)
    (h : ∀ᶠ i in atTop, 0<r.h i ∧ 0≤r.y i) : ∀ᶠ i in atTop, 0<X i := by
  obtain ⟨C,D,hc,hd,e⟩ := f
  have t : Tendsto (fun i => (u.b:ℝ)+C i*r.h i) atTop (𝓝 (u.b:ℝ)) := by
    simpa only [mul_zero,add_zero] using (hc.mul r.hz).const_add (u.b:ℝ)
  filter_upwards [h,e,t.eventually (lt_mem_nhds (by exact_mod_cast b : (0:ℝ)<u.b)),
    hd.eventually (lt_mem_nhds (by exact_mod_cast d : (0:ℝ)<u.d))] with i hi ei ci di
  rw [ei,a]
  obtain ⟨h0,h1⟩ := hi
  change 0 < (u.b:ℝ)+C i*r.h i at ci
  change 0<D i at di
  simp only [Rat.cast_zero,zero_add]
  linarith only [mul_pos ci h0,mul_nonneg di.le h1]
end
end BandJet

namespace BandJet
open Filter Topology EvenZonal BandTop
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500

def H : Four := ⟨0,1,0,0⟩
def Rho : Four := ⟨2,0,0,-1⟩
def U (e c : ℚ) := (Four.const e).add ((Four.const c).mul H)
def V (e c : ℚ) := (Four.const 1).add ((Rho.mul H).mul (U e c))
def bigB (e c : ℚ) := (Rho.mul (U e c)).div (V (2*e) (2*c-2))
def Jt (e c : ℚ) : ℕ → Four
  | 0 => Four.const 1
  | k+1 =>
    let a := ((Four.const (-1)).mul (Jt e c k)).mul Rho
    let b := (a.mul (U e (c-2*k))).mul (U e (c-2*k-1))
    b.div ((Four.const (2*(k+1:ℚ))).mul (V (2*e) (2*c-4-2*k)))

lemma oneF (r : Frame) : Fit r (fun _ => 1) (Four.const 1) := by
  simpa using cn r 1
lemma zeroF (r : Frame) : Fit r (fun _ => 0) (Four.const 0) := by
  simpa using cn r 0
lemma uF (r : Frame) (e c : ℚ) :
    Fit r (fun i => (e:ℝ)+c*r.h i) (U e c) :=
  (cn r e).add ((cn r c).mul (stepH r))
lemma vF (r : Frame) (e c : ℚ) :
    Fit r (fun i => 1+(2-r.y i)*r.h i*((e:ℝ)+c*r.h i)) (V e c) :=
  (oneF r).add (((stepR r).mul (stepH r)).mul (uF r e c))

structure Regime extends Frame where
  n : ℕ → ℕ
  d : ℕ → ℕ
  spec : ∀ i, 8 ≤ n i ∧ 12 ≤ d i ∧ h i=1/(n i:ℝ) ∧ y i=2-(n i:ℝ)^2/d i

variable (r : Regime)
def Idx (k : ℕ → ℕ) (e c : ℚ) :=
  ∀ i, (k i:ℝ) = (e:ℝ)*r.n i+c

lemma fitB {k : ℕ → ℕ} (e c : ℚ) (z : Idx r k e c) :
    Fit r.toFrame (fun i => B (r.d i) (k i)/r.h i) (bigB e c) := by
  apply Fit.congr (((stepR r.toFrame).mul (uF r.toFrame e c)).div
      (vF r.toFrame (2*e) (2*c-2)) (by simp [V,Four.const,Four.add,Four.mul,Rho,H]))
  apply Eventually.of_forall
  intro i
  obtain ⟨n8,d12,h,y⟩ := r.spec i
  have np : 0<(r.n i:ℝ) := by exact_mod_cast (by omega : 0<r.n i)
  have dp : 0<(r.d i:ℝ) := by exact_mod_cast (by omega : 0<r.d i)
  unfold B
  rw [z i,y,h]
  push_cast
  rw [show 1+(2-(2-(r.n i:ℝ)^2/r.d i))*(1/r.n i)*(2*e+(2*c-2)*(1/r.n i)) =
    (2*((e:ℝ)*r.n i+c)+r.d i-2)/r.d i by field_simp; ring]
  rw [div_div_eq_mul_div,div_div_eq_mul_div]
  field_simp
  <;> ring

lemma terms {k : ℕ → ℕ} (e c : ℚ) (z : Idx r k e c) (l : ℕ) :
    Fit r.toFrame (fun i => coef (r.d i) (k i) l) (Jt e c l) := by
  induction l with
  | zero => exact oneF _
  | succ l ih =>
    let a := ((cn r.toFrame (-1)).mul ih).mul (stepR r.toFrame)
    let b := (a.mul (uF r.toFrame e (c-2*l))).mul (uF r.toFrame e (c-2*l-1))
    let j := (cn r.toFrame (2*(l+1:ℚ))).mul (vF r.toFrame (2*e) (2*c-4-2*l))
    have dz : ((Four.const (2*(l+1:ℚ))).mul (V (2*e) (2*c-4-2*l))).a ≠ 0 := by
      simp [V,Four.add,Four.mul,Four.const,Rho,H]
      <;> positivity
    apply (b.div j dz).congr
    apply Eventually.of_forall
    intro i
    obtain ⟨n8,d12,h,y⟩ := r.spec i
    have np : 0<(r.n i:ℝ) := by exact_mod_cast (by omega : 0<r.n i)
    have dp : 0<(r.d i:ℝ) := by exact_mod_cast (by omega : 0<r.d i)
    unfold coef
    rw [coeff,y,h,z i]
    push_cast
    rw [show 1+(2-(2-(r.n i:ℝ)^2/r.d i))*(1/r.n i)*(2*e+(2*c-4-2*l)*(1/r.n i)) =
      ((r.d i:ℝ)+2*((e:ℝ)*r.n i+c)-4-2*l)/r.d i by field_simp; ring]
    rw [← mul_div_assoc (2*((l:ℝ)+1)),div_div_eq_mul_div]
    field_simp
    <;> ring
end
end BandJet

namespace BandJet
open Filter Topology EvenZonal
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def Regime.A (r : Regime) (i : ℕ) := EvenZonal.A (r.d i) (r.n i)
def Regime.B (r : Regime) (i : ℕ) := EvenZonal.B (r.d i) (r.n i)
def Regime.D (r : Regime) (i : ℕ) := R (r.d i) (2*r.n i+4)-2*R (r.d i) (r.n i+1)
def Regime.v (r : Regime) (i : ℕ) := b (r.d i) (r.n i)
def Regime.g (r : Regime) (i : ℕ) := b (r.d i) (r.n i+1)
def Regime.f (r : Regime) (i : ℕ) := b (r.d i) (r.n i+2)
def Regime.u (r : Regime) (i : ℕ) := b (r.d i) (2*r.n i+3)

variable (r : Regime)
lemma Regime.pos (i : ℕ) : 0 < r.h i := by
  have m := (r.spec i).1
  have g : 0 < r.n i := by omega
  rw [(r.spec i).2.2.1]
  positivity

lemma bFit {k : ℕ → ℕ} (e c : ℚ) (z : Idx r k e c) (hk : ∀ i, 1 ≤ k i) :
    Fit r.toFrame (fun i => b (r.d i) (k i)/r.h i)
      ((bigB e c).mul ((Four.const 1).sub ((bigB e (c-1)).mul H))) := by
  have y : Idx r (fun i => k i-1) e (c-1) := by
    intro i
    rw [Nat.cast_sub (hk i),z i]
    push_cast
    ring
  apply ((fitB r e c z).mul ((oneF _).sub ((fitB r e (c-1) y).mul (stepH _)))).congr
  apply Eventually.of_forall
  intro i
  have hd := (r.spec i).2.1
  rw [div_mul_cancel₀ _ (r.pos i).ne',b,show 1-B (r.d i) (k i-1) = A (r.d i) (k i-1) by
    linarith only [CompactRule.splitA (by omega : 5≤r.d i) (k i-1)]]
  ring

lemma basic :
    Fit r.toFrame r.A ⟨1,-2,8,0⟩ ∧
    Fit r.toFrame r.B ⟨0,2,-8,0⟩ ∧
    Fit r.toFrame r.D ⟨2,-12,92,-1⟩ ∧
    Fit r.toFrame r.v ⟨0,2,-12,0⟩ ∧
    Fit r.toFrame r.g ⟨0,2,-10,0⟩ ∧
    Fit r.toFrame r.f ⟨0,2,-8,0⟩ ∧
    Fit r.toFrame r.u ⟨0,4,-42,0⟩ ∧
    Tendsto (fun i => r.g i/r.h i) atTop (𝓝 2) ∧
    Tendsto (fun i => r.B i/r.h i) atTop (𝓝 2) ∧
    Tendsto (fun i => r.u i/r.h i) atTop (𝓝 4) := by
  have z : Idx r r.n 1 0 := by intro i; simp
  have z1 : Idx r (fun i => r.n i+1) 1 1 := by intro i; simp
  have z2 : Idx r (fun i => r.n i+2) 1 2 := by intro i; simp
  have z3 : Idx r (fun i => 2*r.n i+3) 2 3 := by intro i; push_cast; ring
  have b0 := fitB r _ _ z
  have b3 := fitB r _ _ z3
  have v0 := bFit r _ _ z (by intro i; exact le_trans (by decide : 1≤8) (r.spec i).1)
  have v1 := bFit r _ _ z1 (by intro i; omega)
  have v2 := bFit r _ _ z2 (by intro i; omega)
  have v3 := bFit r _ _ z3 (by intro i; omega)
  have mul {X : ℕ → ℝ} {u : Four} (f : Fit r.toFrame (fun i => X i/r.h i) u) :
      Fit r.toFrame X (u.mul H) := by
    apply (f.mul (stepH r.toFrame)).congr
    exact Eventually.of_forall (fun i => div_mul_cancel₀ _ (r.pos i).ne')
  have bf : Fit r.toFrame r.B ⟨0,2,-8,0⟩ :=
    (mul (X:=r.B) b0).retag (by decide +kernel)
  refine ⟨?_,bf,?_,(mul (X:=r.v) v0).retag (by decide +kernel),
    (mul (X:=r.g) v1).retag (by decide +kernel),(mul (X:=r.f) v2).retag (by decide +kernel),
    (mul (X:=r.u) v3).retag (by decide +kernel),?_,?_,?_⟩
  · apply ((oneF _).sub bf).retag (v:=⟨1,-2,8,0⟩) (by decide +kernel) |>.congr
    apply Eventually.of_forall
    intro i
    have hd := (r.spec i).2.1
    unfold Regime.A Regime.B
    linarith only [CompactRule.splitA (by omega : 5≤r.d i) (r.n i)]
  · have a := ((uF r.toFrame 1 2).mul b3).sub (((oneF r.toFrame).add (stepH _)).mul b0)
    apply (a.retag (v:=⟨2,-12,92,-1⟩) (by decide +kernel)).congr
    apply Eventually.of_forall
    intro i
    have np := (r.pos i)
    rw [(r.spec i).2.2.1] at np
    have q : (0:ℝ)<r.n i := by simpa using np
    unfold Regime.D R B
    rw [(r.spec i).2.2.1]
    push_cast
    have dl : (12:ℝ)≤r.d i := by exact_mod_cast (r.spec i).2.1
    field_simp (disch := (first | positivity | linarith))
    ring
  · have l := v1.lim
    norm_num [bigB,V,U,H,Rho,Four.mul,Four.const,Four.div,Four.add,Four.sub] at l
    exact l
  · have l := b0.lim
    norm_num [bigB,V,U,H,Rho,Four.mul,Four.const,Four.div,Four.add,Four.sub] at l
    exact l
  · have l := v3.lim
    norm_num [bigB,V,U,H,Rho,Four.mul,Four.const,Four.div,Four.add,Four.sub] at l
    exact l
end
end BandJet

namespace BandJet
open Filter Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600

structure Data extends Regime where
  p : ℕ → ℝ
  t : ℕ → ℝ
  q : ℕ → ℝ
  hp : ∀ i, 0<p i ∧ p i<toRegime.A i
  ht : ∀ i, 0<t i ∧ t i<1 ∧ t i^2 ≤ 64*h i
  q0 : ∀ i, q i=toRegime.A i*(p i+t i)-t i*p i-toRegime.g i
  first : ∀ i, (toRegime.D i-toRegime.u i+toRegime.B i*p i-toRegime.A i*t i)*p i=(1-t i)*(q i+toRegime.g i)
  second : ∀ i, (toRegime.D i-toRegime.g i+toRegime.B i*p i-toRegime.A i*t i)*q i+toRegime.g i*toRegime.f i=
    (1-t i)*(toRegime.D i-toRegime.g i-toRegime.u i)*p i+toRegime.v i*p i^2

variable (r : Data)
lemma prelim :
    Tendsto r.p atTop (𝓝 0) ∧ Tendsto r.t atTop (𝓝 0) ∧
    Tendsto (fun i => r.p i/r.h i) atTop (𝓝 2) ∧
    Tendsto (fun i => r.t i/r.h i) atTop (𝓝 2) ∧
    Tendsto (fun i => r.q i/r.h i) atTop (𝓝 2) := by
  obtain ⟨a,b,d,v,g,f,u,g0,b0,u0⟩ := basic r.toRegime
  have aa := a.lim
  have bb := b.lim
  have dd := d.lim
  have vv := v.lim
  have gg := g.lim
  have ff := f.lim
  have uu := u.lim
  norm_num at aa bb dd vv gg ff uu
  have t : Tendsto r.t atTop (𝓝 0) := by
    have hh := (r.hz.const_mul 64).sqrt
    simp only [mul_zero,Real.sqrt_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun i => (r.ht i).1.le)
      (fun i => Real.le_sqrt_of_sq_le (r.ht i).2.2)
  have bp : Tendsto (fun i => r.B i*r.p i) atTop (𝓝 0) := by
    have w := bb.mul aa
    rw [zero_mul] at w
    have bpos (i : ℕ) : 0≤r.B i := by
      have hd := (r.spec i).2.1
      have gd : (12:ℝ) ≤ r.d i := by exact_mod_cast hd
      unfold Regime.B EvenZonal.B
      exact div_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (r.n i)])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
      (fun i => mul_nonneg (bpos i) (r.hp i).1.le)
      (fun i => mul_le_mul_of_nonneg_left (r.hp i).2.le (bpos i))
  have pr : Tendsto (fun i => r.p i/r.t i) atTop (𝓝 1) := by
    have c := (((dd.sub aa).sub uu).add bp).add (t.mul (t.const_sub 1))
    norm_num at c
    have h := (aa.mul (t.const_sub 1)).div c (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards [c.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with i hi
    apply (div_eq_div_iff (ne_of_gt hi) (r.ht i).1.ne').mpr
    have j := r.first i
    rw [r.q0] at j
    linear_combination -j
  have p : Tendsto r.p atTop (𝓝 0) := by
    have g := pr.mul t
    rw [mul_zero] at g
    exact g.congr' (Eventually.of_forall (fun i => div_mul_cancel₀ _ (r.ht i).1.ne'))
  have G := ((dd.sub gg).add bp).sub (aa.mul t)
  have R := ((t.const_sub 1).mul ((dd.sub gg).sub uu)).add (vv.mul p)
  have c := (G.mul ((aa.mul (pr.add_const 1)).sub p)).sub (R.mul pr)
  norm_num at G R c
  have th : Tendsto (fun i => r.t i/r.h i) atTop (𝓝 2) := by
    have j := (g0.mul (G.sub ff)).div c (by norm_num)
    norm_num at j
    apply j.congr'
    filter_upwards [c.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2))] with i hi
    apply (div_eq_div_iff (ne_of_gt hi) (r.pos i).ne').mpr
    rw [mul_assoc, mul_comm _ (r.h i), ← mul_assoc,div_mul_cancel₀ _ (r.pos i).ne']
    have m := r.second i
    rw [r.q0] at m
    have e := div_mul_cancel₀ (r.p i) (r.ht i).1.ne'
    linear_combination -m + ((1-r.t i)*(r.D i-r.g i-r.u i)+r.v i*r.p i -
      (r.D i-r.g i+r.B i*r.p i-r.A i*r.t i)*r.A i)*e
  have ph : Tendsto (fun i => r.p i/r.h i) atTop (𝓝 2) := by
    have g := pr.mul th
    norm_num at g
    apply g.congr'
    apply Eventually.of_forall
    intro i
    dsimp only
    rw [← mul_div_assoc,div_mul_cancel₀ _ (r.ht i).1.ne']
  refine ⟨p,t,ph,th,?_⟩
  have q := ((aa.mul (ph.add th)).sub (t.mul ph)).sub g0
  norm_num at q
  apply q.congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [r.q0]
  ring

lemma secondFit (s : Frame) {X : ℕ → ℝ} {a : ℚ} (m : Tendsto X atTop (𝓝 (a:ℝ))) :
    Fit s (fun i => X i*s.h i^2) ⟨0,0,a,0⟩ := by
  refine ⟨X,fun _ => 0,m,?_,?_⟩ <;> simp

lemma expansions :
    Fit r.toFrame r.p ⟨0,2,10,0⟩ ∧ Fit r.toFrame r.t ⟨0,2,-6,0⟩ := by
  obtain ⟨a,b,d,v,g,f,u,g0,b0,u0⟩ := basic r.toRegime
  obtain ⟨p,t,ph,th,qh⟩ := prelim r
  have aa := a.lim
  have bb := b.lim
  have dd := d.lim
  have vv := v.lim
  have gg := g.lim
  have uu := u.lim
  norm_num at aa bb dd vv gg uu
  have e := ((((b0.mul (dd.sub gg)).sub u0).mul ph).add ((uu.mul th).mul ph) |>.sub
    (((bb.mul ph).sub (aa.mul th)).mul qh)).add ((vv.mul ph).mul ph)
  have j := ((bb.mul ph).mul ph).add ((th.mul (t.const_sub 1)).mul ph)
  norm_num at e j
  have e2 := secondFit r.toFrame (a:=4) (by norm_num; exact e)
    (X:=fun i => (r.B i/r.h i*(r.D i-r.g i)-r.u i/r.h i)*(r.p i/r.h i)+
      r.u i*(r.t i/r.h i)*(r.p i/r.h i) -
      (r.B i*(r.p i/r.h i)-r.A i*(r.t i/r.h i))*(r.q i/r.h i)+
      r.v i*(r.p i/r.h i)*(r.p i/r.h i))
  have j2 := secondFit r.toFrame (a:=4) (by norm_num; exact j)
    (X:=fun i => r.B i*(r.p i/r.h i)*(r.p i/r.h i)+
      (r.t i/r.h i)*(1-r.t i)*(r.p i/r.h i))
  have tg := (((((d.sub g).sub f).mul g).add e2).div ((d.sub g).mul a) (by decide +kernel))
  have tf : Fit r.toFrame r.t ⟨0,2,-6,0⟩ := by
    have l := ((d.sub g).mul a).lim
    norm_num [Four.sub,Four.mul] at l
    apply (tg.retag (v:=⟨0,2,-6,0⟩) (by decide +kernel)).congr
    filter_upwards [l.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2))] with i hi
    apply (div_eq_iff (ne_of_gt hi)).mpr
    have x := r.second i
    rw [r.q0] at x
    rw [r.q0 i]
    have hh := r.pos i
    have ab : r.A i+r.B i=1 := CompactRule.splitA (by have := (r.spec i).2.1; omega) _
    field_simp
    linear_combination -x + ((r.D i-r.g i)*r.p i)*ab
  have pg := ((a.mul (tf.mul ((oneF _).sub tf))).sub j2).div ((d.sub a).sub u) (by decide +kernel)
  refine ⟨?_,tf⟩
  have l := ((d.sub a).sub u).lim
  norm_num [Four.sub] at l
  apply (pg.retag (v:=⟨0,2,10,0⟩) (by decide +kernel)).congr
  filter_upwards [l.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with i hi
  apply (div_eq_iff (ne_of_gt hi)).mpr
  have x := r.first i
  rw [r.q0] at x
  have hh := r.pos i
  field_simp
  linear_combination -x

lemma branch :
    Fit r.toFrame (fun i => r.q i/r.p i) ⟨1,-4,22,0⟩ ∧
    Fit r.toFrame (fun i => 1-r.t i) ⟨1,-2,6,0⟩ ∧
    Fit r.toFrame (fun i => r.g i+r.B i*r.p i-r.A i*r.t i) ⟨0,0,4,0⟩ ∧
    Fit r.toFrame (fun i => r.p i*r.v i) ⟨0,0,4,0⟩ := by
  obtain ⟨a,b,d,v,g,f,u,_⟩ := basic r.toRegime
  obtain ⟨p,t⟩ := expansions r
  have h := (oneF r.toFrame).sub t
  refine ⟨?_,h.retag (by decide +kernel),((g.add (b.mul p)).sub (a.mul t)).retag (by decide +kernel),
    (p.mul v).retag (by decide +kernel)⟩
  have lhs := (((d.sub g).add (b.mul p)).sub (a.mul t)).sub f
  have k := (((d.sub u).add (b.mul p)).sub (a.mul t))
  have nom := (((h.mul ((d.sub g).sub u)).add (v.mul p)).sub ((f.mul k).div h (by decide +kernel)))
  have j := nom.div lhs (by decide +kernel)
  have l := lhs.lim
  norm_num [Four.sub,Four.mul,Four.add] at l
  apply (j.retag (v:=⟨1,-4,22,0⟩) (by decide +kernel)).congr
  filter_upwards [l.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2))] with i hi
  apply (div_eq_div_iff (ne_of_gt hi) (r.hp i).1.ne').mpr
  have w := sub_pos.mpr (r.ht i).2.1
  field_simp
  linear_combination -r.f i * r.first i - (1-r.t i) * r.second i
end
end BandJet

open Filter Topology EvenZonal
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500

theorem op4252_edge_branch_expansion     (n d : ℕ → ℕ) (p t q : ℕ → ℝ)
    (hn : ∀ i, 8≤n i) (hd : ∀ i, 12≤d i) (hn' : Tendsto n atTop atTop)
    (hy : Tendsto (fun i => 2-(n i:ℝ)^2/d i) atTop (𝓝 0))
    (spec : ∀ i, let N := n i
                 let D := R (d i) (2*N+4)-2*R (d i) (N+1)
                 let a := A (d i) N
                 let e := B (d i) N
                 let u := b (d i) (2*N+3)
                 let g := b (d i) (N+1)
                 0<p i ∧ p i<a ∧ 0<t i ∧ t i<1 ∧ t i^2 ≤ 64/(N:ℝ) ∧
                 q i=a*(p i+t i)-t i*p i-g ∧
                 (D-u+e*p i-a*t i)*p i=(1-t i)*(q i+g) ∧
                 (D-g+e*p i-a*t i)*q i+g*b (d i) (N+2)=
                   (1-t i)*(D-g-u)*p i+b (d i) N*p i^2) :
    ∃ C E F G : ℕ → ℝ, Tendsto C atTop (𝓝 10) ∧ Tendsto E atTop (𝓝 0) ∧
      Tendsto F atTop (𝓝 (-6)) ∧ Tendsto G atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, let x := 1/(n i:ℝ)
                     let y := 2-(n i:ℝ)^2/d i
                     p i = 2*x+C i*x^2+E i*y ∧ t i=2*x+F i*x^2+G i*y := by
  let r : BandJet.Regime := {
    n := n
    d := d
    h := fun i => 1/(n i:ℝ)
    y := fun i => 2-(n i:ℝ)^2/d i
    hz := by simpa [Function.comp_def] using (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hn'
    yz := hy
    spec := fun i => ⟨hn i,hd i,rfl,rfl⟩ }
  let a : BandJet.Data := {
    toRegime := r
    p := p
    t := t
    q := q
    hp := fun i => ⟨(spec i).1,(spec i).2.1⟩
    ht := fun i => ⟨(spec i).2.2.1,(spec i).2.2.2.1,
      (spec i).2.2.2.2.1.trans_eq (by change _ = 64*(1/(n i:ℝ)); ring)⟩
    q0 := fun i => (spec i).2.2.2.2.2.1
    first := fun i => (spec i).2.2.2.2.2.2.1
    second := fun i => (spec i).2.2.2.2.2.2.2 }
  obtain ⟨⟨C,E,c,e,g⟩,⟨F,G,f,j,l⟩⟩ := BandJet.expansions a
  norm_num at c e f j
  refine ⟨C,E,F,G,c,e,f,j,?_⟩
  filter_upwards [g,l] with i hi hj
  norm_num at hi hj
  exact ⟨hi,hj⟩
