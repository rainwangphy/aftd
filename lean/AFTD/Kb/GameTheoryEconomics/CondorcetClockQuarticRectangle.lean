import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuarticAtomCover
import AFTD.Kb.GameTheoryEconomics.CondorcetClockResidueSign
import AFTD.Kb.GameTheoryEconomics.CondorcetClockOrderedAtoms
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateRulesOfSigns
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuinticFloor
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Weight

/-!
# condorcet_clock_quartic_rectangle

Topic: social_choice   Node: 1cd64aebc3df

Provenance: helper lemma. OP-4157, IN-2762. Private comparison with one shared clock. See state/campaigns/condorcet_four_tools/twenty.md and tangent/layout.md. Exact comparison experiments 78866, 78936, 79121, 79173, 79188 and 79270.

The packed integer check of an arc, curvature, slope or terminal polynomial implies its pointwise nonnegativity on the whole closed unit cube.
-/

section
namespace ClockArea
open LateSign Filter Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Numerator and three denominator exponents, for a polynomial evaluated at
x/(1+x), y/(1+y), w/(1+w). Equalizing the exponents before addition keeps the degrees low. -/
structure Form {β : Type} (R : LateSign.Ring β) where
  p : Po R
  u : ℕ
  v : ℕ
  w : ℕ

variable {β : Type} {R : LateSign.Ring β}

def extend (a : Po R) (i n : ℕ) : Po R :=
  cond (Nat.beq n 0) a (a*pw (one + Po.var R i) n)
def grow (a : Form R) (u v w : ℕ) :=
  extend (extend (extend a.p 1 (Nat.sub u a.u)) 2 (Nat.sub v a.v)) 0 (Nat.sub w a.w)
def join (op : Po R → Po R → Po R) (a b : Form R) : Form R :=
  let u := nmax a.u b.u
  let v := nmax a.v b.v
  let w := nmax a.w b.w
  ⟨op (grow a u v w) (grow b u v w),u,v,w⟩

instance : Add (Form R) := ⟨join (·+·)⟩
instance : Sub (Form R) := ⟨join (·-·)⟩
instance : Mul (Form R) := ⟨fun a b => ⟨a.p*b.p,Nat.add a.u b.u,Nat.add a.v b.v,Nat.add a.w b.w⟩⟩
instance : Cst (Form R) := ⟨fun n d => ⟨cst n d,0,0,0⟩⟩
def fst (R : LateSign.Ring β) : Form R := ⟨Po.var R 1,1,0,0⟩
def snd (R : LateSign.Ring β) : Form R := ⟨Po.var R 2,0,1,0⟩
def thd (R : LateSign.Ring β) : Form R := ⟨Po.var R 0,0,0,1⟩

def weight (z : ℕ → ℝ) (u v w : ℕ) := (1+z 1)^u * (1+z 2)^v * (1+z 0)^w
def fit (z : ℕ → ℝ) (a : Form R) (r : ℝ) := frac R z a.p (r*weight z a.u a.v a.w)

variable {z : ℕ → ℝ}
lemma plus_frac {a b : Po R} {r s : ℝ} (f : frac R z a r) (g : frac R z b s) :
    frac R z (a+b) (r+s) := (show Gh R z from (⟨_,_,f⟩ : Gh R z)+⟨_,_,g⟩).h
lemma minus_frac {a b : Po R} {r s : ℝ} (f : frac R z a r) (g : frac R z b s) :
    frac R z (a-b) (r-s) := (show Gh R z from (⟨_,_,f⟩ : Gh R z)-⟨_,_,g⟩).h
lemma times_frac {a b : Po R} {r s : ℝ} (f : frac R z a r) (g : frac R z b s) :
    frac R z (a*b) (r*s) := (show Gh R z from (⟨_,_,f⟩ : Gh R z)*⟨_,_,g⟩).h
lemma frac_pw {a : Po R} {r : ℝ} (f : frac R z a r) (n : ℕ) :
    frac R z (pw a n) (r^n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero]
    have e := (one : Gh R z).h
    have t : (one : Gh R z).r = 1 := by change (one:ℝ) = 1; simp [one,cst]
    rw [t] at e
    exact e
  | one => simpa only [pw,pow_one] using f
  | more n _ ih =>
    rw [pw,pow_succ']
    exact times_frac f ih

lemma extend_fit (hv : vars 3 _ R) {a : Po R} {r : ℝ} (f : frac R z a r) (i n : ℕ) (hi : i < 3) :
    frac R z (extend a i n) (r*(1+z i)^n) := by
  have pow : frac R z (one+Po.var R i) (1+z i) :=
    plus_frac (by simpa only [pw,pow_zero] using frac_pw f 0) (Gh.var (x:=z) 3 hv i hi).h
  unfold extend
  cases e : Nat.beq n 0 with
  | true =>
    have : n = 0 := Nat.eq_of_beq_eq_true e
    simpa [this] using f
  | false => exact times_frac f (frac_pw pow n)

lemma grow_fit (hv : vars 3 _ R) {a : Form R} {r : ℝ} (f : fit z a r) {u v w : ℕ}
    (hu : a.u ≤ u) (hv' : a.v ≤ v) (hw : a.w ≤ w) : frac R z (grow a u v w) (r*weight z u v w) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hv'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hw
  have e := extend_fit hv (extend_fit hv (extend_fit hv f 1 i (by decide)) 2 j (by decide)) 0 l (by decide)
  unfold grow
  simp only [show ∀ a b : ℕ, Nat.sub (a+b) a = b from Nat.add_sub_cancel_left]
  convert e using 1
  unfold weight
  rw [pow_add,pow_add,pow_add]
  ring

lemma fit_plus (hv : vars 3 _ R) {a b : Form R} {r s : ℝ} (f : fit z a r) (g : fit z b s) :
    fit z (a+b) (r+s) := by
  obtain ⟨h,i⟩ := le_nmax a.u b.u
  obtain ⟨j,k⟩ := le_nmax a.v b.v
  obtain ⟨l,m⟩ := le_nmax a.w b.w
  unfold fit; rw [add_mul]
  exact plus_frac (grow_fit hv f h j l) (grow_fit hv g i k m)
lemma fit_minus (hv : vars 3 _ R) {a b : Form R} {r s : ℝ} (f : fit z a r) (g : fit z b s) :
    fit z (a-b) (r-s) := by
  obtain ⟨h,i⟩ := le_nmax a.u b.u
  obtain ⟨j,k⟩ := le_nmax a.v b.v
  obtain ⟨l,m⟩ := le_nmax a.w b.w
  unfold fit; rw [sub_mul]
  exact minus_frac (grow_fit hv f h j l) (grow_fit hv g i k m)
lemma fit_times {a b : Form R} {r s : ℝ} (f : fit z a r) (g : fit z b s) :
    fit z (a*b) (r*s) := by
  change frac _ _ (a.p*b.p) (r*s*weight z (a.u+b.u) (a.v+b.v) (a.w+b.w))
  rw [show weight z (a.u+b.u) (a.v+b.v) (a.w+b.w) = weight z a.u a.v a.w * weight z b.u b.v b.w by
    unfold weight; rw [pow_add,pow_add,pow_add]; ring,mul_mul_mul_comm]
  exact times_frac f g

/-- Carries a formal numerator and a continuous reading at every point of the square. -/
structure Val (hv : vars 3 β R) where
  m : Form R
  r : ℝ → ℝ → ℝ → ℝ
  c : ∀ u v w : ℝ, Continuous fun t : ℝ => r (t*u) (t*v) (t*w)
  ok : ∀ z : ℕ → ℝ, (∀ i, 0 ≤ z i) → fit z m (r (z 1/(1+z 1)) (z 2/(1+z 2)) (z 0/(1+z 0)))

variable {hv : vars 3 _ R}
instance : Add (Val hv) := ⟨fun a b =>
  ⟨a.m+b.m,fun u v w => a.r u v w+b.r u v w,fun u v w => (a.c u v w).add (b.c u v w),
    fun z hz => fit_plus hv (a.ok z hz) (b.ok z hz)⟩⟩
instance : Sub (Val hv) := ⟨fun a b =>
  ⟨a.m-b.m,fun u v w => a.r u v w-b.r u v w,fun u v w => (a.c u v w).sub (b.c u v w),
    fun z hz => fit_minus hv (a.ok z hz) (b.ok z hz)⟩⟩
instance : Mul (Val hv) := ⟨fun a b =>
  ⟨a.m*b.m,fun u v w => a.r u v w*b.r u v w,fun u v w => (a.c u v w).mul (b.c u v w),
    fun z hz => fit_times (a.ok z hz) (b.ok z hz)⟩⟩
instance : Cst (Val hv) := ⟨fun n d =>
  ⟨cst n d,fun _ _ _ => cst n d,fun _ _ _ => continuous_const,
    fun z _ => by
      change frac R z (cst n d) ((cst n d:ℝ)*weight z 0 0 0)
      simp only [weight,pow_zero,mul_one]
      exact (cst n d:Gh R z).h⟩⟩

def first (hv : vars 3 _ R) : Val hv :=
  ⟨fst R,fun u _ _ => u,fun _ _ _ => continuous_id.mul continuous_const,
    fun z hz => by
      have h := hz 1
      change frac R z (Po.var R 1) (z 1/(1+z 1)*weight z 1 0 0)
      simp only [weight,pow_one,pow_zero,one_mul,mul_one,div_mul_cancel₀ _ (show 1+z 1 ≠ 0 by positivity)]
      exact (Gh.var (x:=z) 3 hv 1 (by decide)).h⟩
def second (hv : vars 3 _ R) : Val hv :=
  ⟨snd R,fun _ u _ => u,fun _ _ _ => continuous_id.mul continuous_const,
    fun z hz => by
      have h := hz 2
      change frac R z (Po.var R 2) (z 2/(1+z 2)*weight z 0 1 0)
      simp only [weight,pow_one,pow_zero,one_mul,mul_one,div_mul_cancel₀ _ (show 1+z 2 ≠ 0 by positivity)]
      exact (Gh.var (x:=z) 3 hv 2 (by decide)).h⟩
def third (hv : vars 3 _ R) : Val hv :=
  ⟨thd R,fun _ _ u => u,fun _ _ _ => continuous_id.mul continuous_const,
    fun z hz => by
      have h := hz 0
      change frac R z (Po.var R 0) (z 0/(1+z 0)*weight z 0 0 1)
      simp only [weight,pow_one,pow_zero,one_mul,mul_one,div_mul_cancel₀ _ (show 1+z 0 ≠ 0 by positivity)]
      exact (Gh.var (x:=z) 3 hv 0 (by decide)).h⟩
def asPoly (hv : vars 3 _ R) : Hm (Val hv) (Form R) :=
  ⟨Val.m,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
def asReal (hv : vars 3 _ R) (u v w : ℝ) : Hm (Val hv) ℝ :=
  ⟨fun a => a.r u v w,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

lemma Val.nonneg (a : Val hv) (ok : a.m.p.good = true)
    {u v w : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) (wl : 0 ≤ w) (wu : w ≤ 1) :
    0 ≤ a.r u v w := by
  have lim := ((a.c u v w).continuousWithinAt (x:=1) (s:=Set.Iio 1)).tendsto
  simp only [one_mul] at lim
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  have g (r : ℝ) (l : 0 ≤ r) (h : r ≤ 1) :
      0 ≤ t*r/(1-t*r) ∧ t*r/(1-t*r)/(1+t*r/(1-t*r)) = t*r := by
    have p : 0 < 1-t*r := by nlinarith [ht.1,ht.2]
    refine ⟨div_nonneg (mul_nonneg ht.1.le l) p.le,?_⟩
    have pos : 0 < 1+t*r/(1-t*r) := by have := ht.1; positivity
    rw [div_eq_iff pos.ne']; field_simp; ring
  let z : ℕ → ℝ := fun i => if i = 1 then t*u/(1-t*u) else
    if i = 2 then t*v/(1-t*v) else t*w/(1-t*w)
  have hz : ∀ i, 0 ≤ z i := fun i => by
    dsimp only [z]; split
    · exact (g _ ul uu).1
    split
    · exact (g _ vl vu).1
    · exact (g _ wl wu).1
  have e := a.ok z hz
  have e0 : z 1/(1+z 1) = t*u := (g _ ul uu).2
  have e1 : z 2/(1+z 2) = t*v := (g _ vl vu).2
  have e2 : z 0/(1+z 0) = t*w := (g _ wl wu).2
  rw [e0,e1,e2] at e
  have f : 0 ≤ a.r (t*u) (t*v) (t*w)*weight z a.m.u a.m.v a.m.w :=
    Gh.nonneg hz (⟨_,_,e⟩ : Gh R z) ok
  have hp : 0 < weight z a.m.u a.m.v a.m.w := by
    have h₀ := hz 0
    have h₁ := hz 1
    have h₂ := hz 2
    unfold weight; positivity
  exact nonneg_of_mul_nonneg_left f hp
end
end ClockArea
end

section
namespace ClockGrid
open LateSign
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

def fastAt {α : Type} [Add α] [Sub α] [Mul α] [Cst α] (l r : ℤ) (z : α) :=
  interp z (cst l 99999999999) (cst r 99999999999)

inductive Task where
  | arc (s : Cut) (i : ℕ)
  | convex (i j l : Fin 8) (p : ℕ)
  | slope (i j : Fin 8) (p : ℕ)
  | last (i j l : Fin 8) (e : ℕ) (a b : ℤ)

def read {α : Type} [Add α] [Sub α] [Mul α] [Cst α] (m : Sheet) (u v z : α) : Task → α
  | .arc s i => arcCheck m.t s u v i
  | .convex i j l p => curveF m u v i j l p
  | .slope i j p => slopeF m u v i j p
  | .last i j l e a b => endF m u v (fastAt a b z) i j l e

section
variable {α γ : Type} [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] (φ : Hm α γ)
attribute [local simp] map_scalars map_cut map_score map_del

@[local simp] lemma map_interp (u a b : α) : φ.f (interp u a b) = interp (φ.f u) (φ.f a) (φ.f b) := by
  simp [interp]

@[local simp] lemma map_act (m : Tile) (q d : α) : φ.f (act m q d) = act m (φ.f q) (φ.f d) := by
  unfold act; split <;> simp [lowF,kF,extraF,ggF,nF,H,liveF,hF]

@[local simp] lemma map_gapAt (s u v) : φ.f (gapAt s u v) = gapAt s (φ.f u) (φ.f v) := by
  simp [gapAt,height]
@[local simp] lemma map_xi (m i) : φ.f (xi m i) = xi m i := by
  cases i <;> simp [xi,mark]
@[local simp] lemma map_eta (m u v i) : φ.f (eta m u v i) = eta m (φ.f u) (φ.f v) i := by
  cases i <;> simp [eta]
@[local simp] lemma map_accum (f : ℕ → α) (n) : φ.f (accum f n) = accum (fun i => φ.f (f i)) n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => simp [accum,ih]

@[local simp] lemma map_amount (m u v a b c) :
    φ.f (amount m u v a b c) = amount m (φ.f u) (φ.f v) (φ.f a) (φ.f b) (φ.f c) := by
  simp [amount,pieceF,dform,qAt,dAt,loc]
@[local simp] lemma map_rowsF (m u v a b c j) : φ.f (rowsF m u v a b c j) =
    rowsF m (φ.f u) (φ.f v) (fun i => φ.f (a i)) (fun i => φ.f (b i)) (fun i => φ.f (c i)) j := by
  simp [rowsF]
@[local simp] lemma map_target (m u v a b c) : φ.f (target m u v a b c) =
    target m (φ.f u) (φ.f v) (fun i => φ.f (a i)) (fun i => φ.f (b i)) (fun i => φ.f (c i)) := by
  simp [target,totalF,linF,bend0,bend1,bend2,qAt,dAt,loc]

@[local simp] lemma map_q (m u) : φ.f (qAt m u) = qAt m (φ.f u) := by simp [qAt]
@[local simp] lemma map_d (m v) : φ.f (dAt m v) = dAt m (φ.f v) := by simp [dAt,loc]
@[local simp] lemma map_angle (m) : φ.f (angle m) = angle m := by simp [angle]
@[local simp] lemma map_k (q) : φ.f (kF q) = kF (φ.f q) := by simp [kF,nF,H,liveF,hF]
@[local simp] lemma map_n (q) : φ.f (nF q) = nF (φ.f q) := by simp [nF,H]
@[local simp] lemma map_live (q) : φ.f (liveF q) = liveF (φ.f q) := by simp [liveF,hF]
@[local simp] lemma map_axis (q t) : φ.f (axis q t) = axis (φ.f q) (φ.f t) := by
  simp [axis,denomF,hF,bF,ggF]
@[local simp] lemma map_lowY (q d) : φ.f (lowY q d) = lowY (φ.f q) (φ.f d) := by
  simp [lowY,extraF,ggF]
@[local simp] lemma map_bandY (m q d) : φ.f (bandY m q d) = bandY m (φ.f q) (φ.f d) := by
  simp [bandY]
@[local simp] lemma map_readF (m q d) : φ.f (readF m q d) = readF m (φ.f q) (φ.f d) := by
  unfold readF; split <;> simp [cap0,capF]
@[local simp] lemma map_obsF (r a b c i) : φ.f (obsF r a b c i) = obsF (φ.f r) (φ.f a) (φ.f b) (φ.f c) i := by
  unfold obsF; split <;> simp [zeroF]
@[local simp] lemma map_basis (q t i j) : φ.f (basisF q t i j) = basisF (φ.f q) (φ.f t) i j := by
  fin_cases i <;>
    norm_num [basisF,zeroF,halfF,joinF,jointV,planeF,maxF,denomF,lowF,extraF,hF,bF,ggF]
@[local simp] lemma map_diff (p i) : φ.f (diff p i) = diff p i := by
  unfold diff; split <;> simp [zeroF]
@[local simp] lemma map_alive (q t i) : φ.f (alive q t i) = alive (φ.f q) (φ.f t) i := by
  simp [alive,globalF]
@[local simp] lemma map_inert (q t i) : φ.f (inert q t i) = inert (φ.f q) (φ.f t) i := by
  simp [inert]

@[local simp] lemma map_arcCheck (m s u v i) :
    φ.f (arcCheck m s u v i) = arcCheck m s (φ.f u) (φ.f v) i := by
  unfold arcCheck; dsimp only; split <;> simp [scaledArc,coeff0,accel0,cap0,capF,mark]
@[local simp] lemma map_curve (m u v i j l p) :
    φ.f (curveF m u v i j l p) = curveF m (φ.f u) (φ.f v) i j l p := by
  unfold curveF; dsimp only; split <;> simp [bend0,bend1,bend2]
@[local simp] lemma map_slope (m u v i j p) :
    φ.f (slopeF m u v i j p) = slopeF m (φ.f u) (φ.f v) i j p := by
  unfold slopeF; dsimp only; split <;> simp

@[local simp] lemma map_correction (m q d r x y z f) :
    φ.f (correction m q d r x y z f) =
    correction m (φ.f q) (φ.f d) (φ.f r) (φ.f x) (φ.f y) (φ.f z) f := by
  cases f <;> by_cases h : m.theta = 0 <;>
    simp [h,correction,quarter,part,L,zeroF,halfF,cap0,capF,accel0]

@[local simp] lemma map_edge (m u v w i j l e) :
    φ.f (edgeF m u v w i j l e) = edgeF m (φ.f u) (φ.f v) (φ.f w) i j l e := by
  unfold edgeF; dsimp only
  split <;> split <;>
    simp [globalF,L,zeroF,gain,velocity,jointF,mixT,lossF,part,gammaAt,KF,JF,slowF,capF,gapF]
@[local simp] lemma map_endF (m u v w i j l e) :
    φ.f (endF m u v w i j l e) = endF m (φ.f u) (φ.f v) (φ.f w) i j l e := by
  unfold endF; split <;> simp [L]

lemma map_read (m u v w t) : φ.f (read m u v w t) = read m (φ.f u) (φ.f v) (φ.f w) t := by
  cases t <;> simp [read,fastAt]

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockArea
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def bitsR (K D E : ℕ) := LateSign.lift (Packed.two K D E) (Packed.two_mono K D E)
lemma vR (K D E : ℕ) : vars 3 _ (bitsR K D E) :=
  vars_lift _ _ 2 (Packed.vars_two K D E)

def check (K D E : ℕ) (m : Sheet) (t : Task) :=
  let r := bitsR K D E
  (read m (ClockArea.fst r) (ClockArea.snd r) (ClockArea.thd r) t).p.good

lemma check_true {K D E : ℕ} {m : Sheet} {t : Task} (h : check K D E m t = true)
    {u v z : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) (zl : 0 ≤ z) (zu : z ≤ 1) :
    0 ≤ read m u v z t := by
  let hv := vR K D E
  let a := read m (first hv) (second hv) (third hv) t
  have good : a.m.p.good = true := by
    have e := map_read (asPoly hv) m (first hv) (second hv) (third hv) t
    exact (congrArg (fun f => f.p.good) e).trans h
  have e := map_read (asReal hv u v z) m (first hv) (second hv) (third hv) t
  exact (a.nonneg good ul uu vl vu zl zu).trans_eq e

def inspect (m : Sheet) (t : Task) : Bool :=
  match t with
  | .arc .. => check 480 16 4 m t
  | .convex .. => check 1152 54 2 m t
  | .slope .. => check 1344 54 4 m t
  | .last .. => check 2752 116 10 m t

lemma inspect_true {m : Sheet} {t : Task} (h : inspect m t = true)
    {u v z : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) (zl : 0 ≤ z) (zu : z ≤ 1) :
    0 ≤ read m u v z t := by
  cases t <;> simp only [inspect] at h <;> exact check_true h ul uu vl vu zl zu

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign
noncomputable section
set_option maxHeartbeats 500000

/-- For a price affine in the common duration all three curvature forms vanish. -/
def affineTable (m : Tile) : Bool :=
  [false,true].all fun s => [false,true].all fun f =>
    [2,3,4].all fun j => (m.tab s f j).all fun z => decide (z = 0)

lemma comb_vanish (a b c : Fin 5 → ℝ) (L : List ℤ) (h : ∀ z ∈ L, z = 0)
    (I : List (Fin 5 × Fin 5 × Fin 5)) : comb one 0 a b c (scalars L) I = 0 := by
  induction L generalizing I with
  | nil => simp [scalars,comb,cst]
  | cons z l ih =>
    have zz := h z (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem z hy))
    cases I with
    | nil => simp [scalars,comb,cst]
    | cons i is =>
      change cst z 99999999999 * _ + comb one 0 a b c (scalars l) is = (0:ℝ)
      rw [hs,zz]
      simp [cst]

lemma vanish (m : Tile) (h : affineTable m = true) (u v : ℝ) (a b c : Fin 5 → ℝ)
    (j : ℕ) (hj : j ∈ [2,3,4]) : rowsF m u v a b c j = 0 := by
  have mem (s : Bool) : s ∈ [false,true] := by cases s <;> simp
  have H (s f : Bool) := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h s (mem s)) f (mem f)) j hj
  have g (s f : Bool) : comb one 0 a b c (scalars (m.tab s f j)) (indices j) = 0 :=
    comb_vanish _ _ _ _ (fun z hz => of_decide_eq_true (List.all_eq_true.mp (H s f) z hz)) _
  simp [rowsF,g,interp]

lemma flat_curvature {m : Sheet} (h : affineTable m.t = true)
    (u v : ℝ) (i j l : Fin 8) (p : ℕ) : 0 ≤ curveF m u v i j l p := by
  have a := fun x y z => vanish m.t h u v x y z 2 (by simp)
  have b := fun x y z => vanish m.t h u v x y z 3 (by simp)
  have c := fun x y z => vanish m.t h u v x y z 4 (by simp)
  unfold curveF
  dsimp only
  split <;> simp [bend0,bend1,bend2,a,b,c]

end
end ClockGrid
end

section
namespace ClockGrid.Light
open LateSign ClockFive
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

/-- Only row 3 needs the seam denominator. Only rows 5 and 7 need the live denominator. -/
structure Mask where
  seam : Bool
  live : Bool

def useLive (i : Fin 8) : Prop := i = 5 ∨ i = 7
instance (i : Fin 8) : Decidable (useLive i) := by unfold useLive; infer_instance
def mask (i j l : Fin 8) : Mask :=
  ⟨decide (i = 3 ∨ j = 3 ∨ l = 3), decide (useLive i ∨ useLive j ∨ useLive l)⟩

def fits (s : Mask) (i : Fin 8) : Prop :=
  (i = 3 → s.seam = true) ∧ (useLive i → s.live = true)

lemma fits_mask (i j l : Fin 8) :
    fits (mask i j l) i ∧ fits (mask i j l) j ∧ fits (mask i j l) l := by
  simp only [fits,mask,decide_eq_true_eq]
  tauto

section poly
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]

def E (s : Mask) (q t : α) := if s.seam then denomF q t else one
def H (s : Mask) (q : α) := if s.live then hF q else one
def M (s : Mask) (q t : α) := E s q t*H s q
def R (s : Mask) (q t : α) := kF q*M s q t

def row (s : Mask) (q t : α) (i : Fin 8) : Fin 5 → α :=
  let m := M s q t
  let u := joinF q t*H s q
  let v := jointV q t*H s q
  let f := lowF q*m
  let l := maxF q*E s q t
  match i.val with
  | 0 => obsF m zeroF zeroF zeroF
  | 1 => obsF m (kF q*m) (kF q*m) zeroF
  | 2 => obsF m (halfF*t*m) zeroF (halfF*t*m)
  | 3 => obsF m u v (u-v)
  | 4 => obsF m f zeroF zeroF
  | 5 => obsF m f l zeroF
  | 6 => obsF m f zeroF (planeF t m f zeroF)
  | _ => obsF m f l (planeF t m f l)

def X (s : Mask) (q t : α) (i : Fin 8) := R s q t-nF q*row s q t i 1
def B (s : Mask) (q t : α) (i : Fin 8) := X s q t i-liveF q*row s q t i 2

def quoteAt (m : Sheet) (u v : α) (a b c : Fin 5 → α) :=
  if affineTable m.t then
    let r := rowsF m.t u v a b c
    r 0 + act m.t (qAt m.t u) (dAt m.t v)*r 1
  else target m u v a b c

def curve (s : Mask) (m : Sheet) (u v : α) (i j l : Fin 8) (p : ℕ) :=
  let r := row s (qAt m.t u) (angle m)
  let a := rowsF m.t u v (r i) (r j) (r l)
  match p with
  | 0 => bend0 a
  | 1 => bend1 a
  | _ => bend2 a

def slope (s : Mask) (m : Sheet) (u v : α) (i j : Fin 8) (p : ℕ) :=
  let q := qAt m.t u
  let d := dAt m.t v
  let t := angle m
  let k := kF q
  let r := row s q t
  let h := quoteAt m u v (diff p) (r i) (r j)
  let y := bandY m.t q d
  let b := B s q t
  if p = 2 then h else
    pw k 4*h + (cst 56 99*y-cst 60 99*readF m.t q d)*liveF q*b i*b j

def gross (m : Sheet) (q d w g mu r x y z a b c price due : α) (e : ℕ) :=
  let k := kF q
  let Y := bandY m.t q d
  let P := x*y*z
  let Q := a*b*c
  let T := jointF one x y z a b c
  let br := m.t.br
  let paid := pw k 9*pw mu 4*price
  let net := k*scoreF br r (mu*Y) x y z+correction m q d r x y z (decide (e ≤ 1))
  let S := if e = 0 then
      net+(one-part m)*(k*lossF r (mu*Y) x y z-Y*cst 50 28*lossF r (r*L) x y z)
    else net
  gain w g*(Y*S) + gapF br one w *
    (k*pw r 4*(due*mixT w P Q T-Y*KF one w*(P-Q)) - JF one w*paid)

def fee (m : Sheet) (q d : α) (e : ℕ) :=
  match e with
  | 0 => zeroF
  | 1 => bandY m.t q d-kF q*L
  | _ => readF m.t q d

def edge (s : Mask) (m : Sheet) (u v w : α) (i j l : Fin 8) (e : ℕ) :=
  let q := qAt m.t u
  let d := dAt m.t v
  let t := angle m
  let x := X s q t
  let b := B s q t
  let r := row s q t
  gross m q d w (gammaAt m.t u) (M s q t) (R s q t) (x i) (x j) (x l) (b i) (b j) (b l)
    (quoteAt m u v (r i) (r j) (r l)) (fee m q d e) e

def last (s : Mask) (m : Sheet) (u v w : α) (i j l : Fin 8) (e : ℕ) :=
  if m.t.band = 2 ∧ e ≠ 0 then
    let q := qAt m.t u
    let d := dAt m.t v
    let b := readF m.t q d
    b*edge s m u v w i j l 1+(bandY m.t q d-b-kF q*L)*edge s m u v w i j l 0
  else edge s m u v w i j l e

def eval (m : Sheet) (u v z : α) : Task → α
  | .arc c i => arcCheck m.t c u v i
  | .convex i j l p => curve (mask i j l) m u v i j l p
  | .slope i j p => slope (mask i j 0) m u v i j p
  | .last i j l e a b => last (mask i j l) m u v (fastAt a b z) i j l e
end poly

lemma quote_eq (m : Sheet) (u v : ℝ) (a b c : Row) :
    quoteAt m u v a b c = target m u v a b c := by
  unfold quoteAt
  split
  · rename_i h
    have h0 := vanish m.t h u v a b c
    simp [target,totalF,linF,bend0,bend1,bend2,h0 2 (by simp),h0 3 (by simp),h0 4 (by simp)]
  · rfl

def factor (s : Mask) (q t : ℝ) :=
  (if s.seam then 1 else denomF q t)*(if s.live then 1 else hF q)

lemma axis_factor (s : Mask) (q t : ℝ) : axis q t = factor s q t*M s q t := by
  cases a : s.seam <;> cases b : s.live <;>
    simp [a,b,axis,factor,M,E,H,one_eq] <;> ring

lemma global_factor (s : Mask) (q t : ℝ) : globalF q t = factor s q t*R s q t := by
  rw [globalF,axis_factor s,R]; ring

lemma row_factor {s : Mask} {i : Fin 8} (ok : fits s i) (q t : ℝ) :
    basisF q t i = fun j => factor s q t*row s q t i j := by
  funext j
  by_cases a : i = 3
  · have h : hF q = factor s q t*H s q := by
      cases b : s.live <;> simp [factor,H,ok.1 a,b,one_eq]
    subst i
    fin_cases j <;> norm_num [basisF,row,obsF,zero_eq,axis_factor s,h] <;> ring
  by_cases b : useLive i
  · have h : denomF q t = factor s q t*E s q t := by
      cases c : s.seam <;> simp [factor,E,ok.2 b,c,one_eq]
    rcases b with rfl|rfl <;> fin_cases j <;>
      norm_num [basisF,row,obsF,zero_eq,axis_factor s,h,planeF] <;> ring
  have v : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by unfold useLive at b; omega
  rcases v with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;>
    norm_num [basisF,row,obsF,zero_eq,axis_factor s,planeF] <;> ring

lemma alive_factor {s : Mask} {i : Fin 8} (ok : fits s i) (q t : ℝ) :
    alive q t i = factor s q t*X s q t i := by
  rw [alive,global_factor s,row_factor ok,X]; ring
lemma inert_factor {s : Mask} {i : Fin 8} (ok : fits s i) (q t : ℝ) :
    inert q t i = factor s q t*B s q t i := by
  rw [inert,alive_factor ok,row_factor ok,B]; ring

lemma rows_smul (m : Tile) (u v s t w : ℝ) (a b c : Row) (p : ℕ) :
    rowsF m u v (fun j => s*a j) (fun j => t*b j) (fun j => w*c j) p =
      s*t*w*rowsF m u v a b c p := by
  simp only [rowsF,one_eq,comb_pl,pl_smul,interp]
  ring

lemma target_smul (m : Sheet) (u v s t w : ℝ) (a b c : Row) :
    target m u v (fun j => s*a j) (fun j => t*b j) (fun j => w*c j) =
      s*t*w*target m u v a b c := by
  simp only [target,totalF,linF,bend0,bend1,bend2,rows_smul]
  ring

lemma target_pair (m : Sheet) (u v s : ℝ) (a b c : Row) :
    target m u v a (fun j => s*b j) (fun j => s*c j) =
      s^2*target m u v a b c := by
  simpa only [one_mul,pow_two] using target_smul m u v 1 s s a b c

lemma curve_factor {s : Mask} {i j l : Fin 8} (fi : fits s i) (fj : fits s j) (fl : fits s l)
    (m : Sheet) (u v : ℝ) (p : ℕ) :
    curveF m u v i j l p = factor s (qAt m.t u) (angle m)^3*curve s m u v i j l p := by
  unfold curveF curve
  dsimp only
  split <;> simp only [bend0,bend1,bend2,row_factor fi,row_factor fj,row_factor fl,rows_smul] <;> ring

lemma slope_factor {s : Mask} {i j : Fin 8} (fi : fits s i) (fj : fits s j)
    (m : Sheet) (u v : ℝ) (p : ℕ) :
    slopeF m u v i j p = factor s (qAt m.t u) (angle m)^2*slope s m u v i j p := by
  simp only [slopeF,slope,quote_eq,row_factor fi,row_factor fj,inert_factor fi,inert_factor fj,target_pair]
  split <;> ring

lemma tail_smul (s x r : ℝ) : tailF (s*x) (s*r) = s^7*tailF x r := by
  simp only [tailF,pw_real]; ring

lemma score_smul (br : Bool) (s r Y x y z : ℝ) :
    scoreF br (s*r) (s*Y) (s*x) (s*y) (s*z) = s^7*scoreF br r Y x y z := by
  let m := meanF Y x y z
  have a : meanF (s*Y) (s*x) (s*y) (s*z) = s*m := by unfold m meanF; ring
  have b : cst 50 20*(s*r-s*m) = s*(cst 50 20*(r-m)) := by ring
  simp only [scoreF,a,b,tail_smul,pw_real,sqF]
  unfold m
  ring

lemma loss_smul (s r Y x y z : ℝ) :
    lossF (s*r) (s*Y) (s*x) (s*y) (s*z) = s^7*lossF r Y x y z := by
  simp only [lossF,score_smul,pw_real]; ring

lemma cor_smul (m : Sheet) (s q d r x y z : ℝ) (f : Bool) :
    correction m q d (s*r) (s*x) (s*y) (s*z) f = s^7*correction m q d r x y z f := by
  unfold correction
  split <;> simp only [pw_real,zero_eq] <;> ring

lemma joint_smul (s x y z a b c : ℝ) :
    jointF one (s*x) (s*y) (s*z) (s*a) (s*b) (s*c) = s^3*jointF one x y z a b c := by
  unfold jointF
  ring

lemma gross_smul (m : Sheet) (s q d w g mu r x y z a b c price due : ℝ) (e : ℕ) :
    gross m q d w g (s*mu) (s*r) (s*x) (s*y) (s*z) (s*a) (s*b) (s*c)
      (s*s*s*price) due e = s^7*gross m q d w g mu r x y z a b c price due e := by
  simp only [gross,mul_assoc s mu,mul_assoc s r,score_smul,cor_smul,loss_smul,joint_smul,pw_real,mixT]
  split <;> ring

lemma edge_factor {s : Mask} {i j l : Fin 8} (fi : fits s i) (fj : fits s j) (fl : fits s l)
    (m : Sheet) (u v w : ℝ) (e : ℕ) :
    edgeF m u v w i j l e = factor s (qAt m.t u) (angle m)^7*edge s m u v w i j l e := by
  let q := qAt m.t u
  let d := dAt m.t v
  let t := (angle m : ℝ)
  change gross m q d w (gammaAt m.t u) (axis q t) (globalF q t)
    (alive q t i) (alive q t j) (alive q t l) (inert q t i) (inert q t j) (inert q t l)
    (target m u v (basisF q t i) (basisF q t j) (basisF q t l)) (fee m q d e) e = _
  simp only [edge,quote_eq]
  rw [axis_factor s,global_factor s,alive_factor fi,alive_factor fj,alive_factor fl,
    inert_factor fi,inert_factor fj,inert_factor fl,row_factor fi,row_factor fj,row_factor fl,
    target_smul,gross_smul]

lemma last_factor {s : Mask} {i j l : Fin 8} (fi : fits s i) (fj : fits s j) (fl : fits s l)
    (m : Sheet) (u v w : ℝ) (e : ℕ) :
    endF m u v w i j l e = factor s (qAt m.t u) (angle m)^7*last s m u v w i j l e := by
  unfold endF last
  split <;> simp only [edge_factor fi fj fl] <;> ring

def admissible (m : Sheet) :=
  decide (0 ≤ m.t.l ∧ m.t.l ≤ 1000 ∧ 0 ≤ m.t.r ∧ m.t.r ≤ 1000 ∧ m.tangent ≤ 100000000000)

lemma factor_nn {m : Sheet} (hm : admissible m = true) {u : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1)
    (s : Mask) : 0 ≤ factor s (qAt m.t u) (angle m) := by
  simp only [admissible,decide_eq_true_eq] at hm
  obtain ⟨a,b,c,d,f⟩ := hm
  let q := qAt m.t u
  have left : 0 ≤ (cst m.t.l 999 : ℝ) ∧ (cst m.t.l 999 : ℝ) ≤ 1 := by
    have a' : (0:ℝ) ≤ m.t.l := by exact_mod_cast a
    have b' : (m.t.l:ℝ) ≤ 1000 := by exact_mod_cast b
    norm_num [cst]
    constructor <;> linarith
  have right : 0 ≤ (cst m.t.r 999 : ℝ) ∧ (cst m.t.r 999 : ℝ) ≤ 1 := by
    have c' : (0:ℝ) ≤ m.t.r := by exact_mod_cast c
    have d' : (m.t.r:ℝ) ≤ 1000 := by exact_mod_cast d
    norm_num [cst]
    constructor <;> linarith
  have th : (angle m:ℝ) ≤ 1 := by
    have f' : (m.tangent:ℝ) ≤ 100000000000 := by exact_mod_cast f
    norm_num [angle,cst]; linarith
  have ql : 0 ≤ q := by
    unfold q qAt interp
    linarith only [mul_nonneg (sub_nonneg.mpr uu) left.1,mul_nonneg ul right.1]
  have qu : q ≤ 1 := by
    unfold q qAt interp
    linarith only [mul_le_mul_of_nonneg_left left.2 (sub_nonneg.mpr uu),
      mul_le_mul_of_nonneg_left right.2 ul]
  have hp : 0 ≤ hF q := by rw [hF_eq]; linarith
  have bp : 0 ≤ bF q := by
    rw [bF_eq]
    have w := (ClockGuard.zone ql qu).2.2.1
    exact mul_nonneg (sub_nonneg.mpr qu) (by positivity)
  have ep : 0 ≤ denomF q (angle m) := by
    rw [denomF,liveF,one_eq,show (cst 1 1:ℝ) = 1/2 by norm_num [cst]]
    exact add_nonneg (mul_nonneg ql hp) (mul_nonneg (by linarith) bp)
  unfold factor
  exact mul_nonneg (by split; exact zero_le_one; exact ep) (by split; exact zero_le_one; exact hp)

lemma eval_nn {m : Sheet} (hm : admissible m = true) {u v z : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1)
    {t : Task} (h : 0 ≤ eval m u v z t) : 0 ≤ read m u v z t := by
  cases t with
  | arc _ _ => exact h
  | convex i j l p =>
    obtain ⟨a,b,c⟩ := fits_mask i j l
    rw [read,curve_factor a b c]
    exact mul_nonneg (pow_nonneg (factor_nn hm ul uu _) _) h
  | slope i j p =>
    obtain ⟨a,b,_⟩ := fits_mask i j 0
    rw [read,slope_factor a b]
    exact mul_nonneg (sq_nonneg _) h
  | last i j l e a b =>
    obtain ⟨x,y,w⟩ := fits_mask i j l
    rw [read,last_factor x y w]
    exact mul_nonneg (pow_nonneg (factor_nn hm ul uu _) _) h

section
variable {α γ : Type} [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] (φ : Hm α γ)
attribute [local simp] map_interp map_act map_q map_d map_angle map_k map_n map_live
  map_bandY map_readF map_obsF map_diff map_arcCheck map_rowsF map_target map_correction
  map_cut map_score map_del

@[local simp] lemma map_E (s q t) : φ.f (E s q t) = E s (φ.f q) (φ.f t) := by
  unfold E; split <;> simp [denomF,hF,bF,ggF]
@[local simp] lemma map_H (s q) : φ.f (H s q) = H s (φ.f q) := by
  unfold H; split <;> simp [hF]
@[local simp] lemma map_M (s q t) : φ.f (M s q t) = M s (φ.f q) (φ.f t) := by simp [M]
@[local simp] lemma map_R (s q t) : φ.f (R s q t) = R s (φ.f q) (φ.f t) := by simp [R]
@[local simp] lemma map_row (s q t i j) : φ.f (row s q t i j) = row s (φ.f q) (φ.f t) i j := by
  fin_cases i <;>
    norm_num [row,zeroF,halfF,joinF,jointV,planeF,maxF,denomF,lowF,extraF,hF,bF,ggF]
@[local simp] lemma map_X (s q t i) : φ.f (X s q t i) = X s (φ.f q) (φ.f t) i := by simp [X]
@[local simp] lemma map_B (s q t i) : φ.f (B s q t i) = B s (φ.f q) (φ.f t) i := by simp [B]
@[local simp] lemma map_quoteAt (m u v a b c) : φ.f (quoteAt m u v a b c) =
    quoteAt m (φ.f u) (φ.f v) (fun i => φ.f (a i)) (fun i => φ.f (b i)) (fun i => φ.f (c i)) := by
  unfold quoteAt; split <;> simp
@[local simp] lemma map_curve (s m u v i j l p) :
    φ.f (curve s m u v i j l p) = curve s m (φ.f u) (φ.f v) i j l p := by
  unfold curve; dsimp only; split <;> simp [bend0,bend1,bend2]
@[local simp] lemma map_slope (s m u v i j p) :
    φ.f (slope s m u v i j p) = slope s m (φ.f u) (φ.f v) i j p := by
  unfold slope; dsimp only; split <;> simp
@[local simp] lemma map_fee (m q d e) : φ.f (fee m q d e) = fee m (φ.f q) (φ.f d) e := by
  unfold fee; split <;> simp [L,zeroF]
@[local simp] lemma map_gross (m q d w g mu r x y z a b c price due e) :
    φ.f (gross m q d w g mu r x y z a b c price due e) =
      gross m (φ.f q) (φ.f d) (φ.f w) (φ.f g) (φ.f mu) (φ.f r) (φ.f x) (φ.f y) (φ.f z)
        (φ.f a) (φ.f b) (φ.f c) (φ.f price) (φ.f due) e := by
  unfold gross; dsimp only
  split <;> simp [L,gain,velocity,jointF,mixT,lossF,part,KF,JF,slowF,capF,gapF]
@[local simp] lemma map_edge (s m u v w i j l e) :
    φ.f (edge s m u v w i j l e) = edge s m (φ.f u) (φ.f v) (φ.f w) i j l e := by
  simp [edge,gammaAt]
@[local simp] lemma map_last (s m u v w i j l e) :
    φ.f (last s m u v w i j l e) = last s m (φ.f u) (φ.f v) (φ.f w) i j l e := by
  unfold last; split <;> simp [L]

lemma map_eval (m u v w t) : φ.f (eval m u v w t) = eval m (φ.f u) (φ.f v) (φ.f w) t := by
  cases t <;> simp [eval,fastAt]

end

open ClockArea

/-- Bounds on digit width and the two packed degrees. Each is checked at evaluation. -/
def limits : Task → ℕ × ℕ × ℕ
  | .arc .. => (480,16,4)
  | .convex i j l _ =>
    let s := mask i j l
    if s.seam then (if s.live then (1152,54,2) else (800,40,2))
    else (if s.live then (736,36,2) else (384,21,2))
  | .slope i j _ =>
    let s := mask i j 0
    if s.seam then (if s.live then (1344,54,4) else (1056,42,4))
    else (if s.live then (1024,42,4) else (768,30,4))
  | .last i j l .. =>
    let s := mask i j l
    if s.seam then (if s.live then (2752,116,10) else (2560,108,10))
    else (if s.live then (1728,74,10) else (1568,66,10))

def inspect (m : Sheet) (t : Task) : Bool :=
  let a := limits t
  let r := bitsR a.1 a.2.1 a.2.2
  admissible m && (eval m (ClockArea.fst r) (ClockArea.snd r) (ClockArea.thd r) t).p.good

lemma inspect_true {m : Sheet} {t : Task} (h : inspect m t = true)
    {u v z : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) (zl : 0 ≤ z) (zu : z ≤ 1) :
    0 ≤ read m u v z t := by
  simp only [inspect,Bool.and_eq_true] at h
  let k := limits t
  let hv := vR k.1 k.2.1 k.2.2
  let a := eval m (first hv) (second hv) (third hv) t
  have good : a.m.p.good = true := by
    have e := map_eval (asPoly hv) m (first hv) (second hv) (third hv) t
    exact (congrArg (fun f => f.p.good) e).trans h.2
  have e := map_eval (asReal hv u v z) m (first hv) (second hv) (third hv) t
  exact eval_nn h.1 ul uu ((a.nonneg good ul uu vl vu zl zu).trans_eq e)

end
end ClockGrid.Light
end

open ClockGrid.Light ClockGrid in
theorem condorcet_clock_quartic_rectangle {m : Sheet} {t : Task} (h : ClockGrid.Light.inspect m t = true)
    {u v z : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) (zl : 0 ≤ z) (zu : z ≤ 1) :
    0 ≤ read m u v z t := by
  exact ClockGrid.Light.inspect_true h ul uu vl vu zl zu
