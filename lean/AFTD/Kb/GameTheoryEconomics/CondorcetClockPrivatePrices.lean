import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrefixCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix

/-!
# condorcet_clock_private_prices

Topic: social_choice   Node: 98fa675ab2ef

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77413–19, 77421, 77424 and state/campaigns/condorcet_four_tools/clock_affine.md. A sufficient criterion only.

For four finite clock histories matched at the observation, let each earlier pair of survival and inactive probability lie in a strip with affine upper boundary and a quadratic or linear inactive floor. If rates at the five designated points of each of the four strips satisfy a price budget, the private term in the variance-corrected price is nonnegative at the observation. The prices include a multiplier for prefix credit and one potential per survival gap.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockDual
open ClockMean
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

abbrev Pair := ℝ × ℝ

structure Strip where
  s : ℝ
  r : ℝ
  side : Bool
  lo : ℝ
  hi : ℝ
  bias : ℝ
  slope : ℝ

def top (w : Strip) (c : ℝ) := w.bias+w.slope*c

def fits (w : Strip) (y : Pair) : Prop :=
  if w.s=0 then y.1=1 ∧ w.lo ≤ y.2 ∧ y.2 ≤ w.hi
  else ClockMean.Param w.s w.r w.side ∧ ClockMean.startAt w.s w.side ≤ w.lo ∧ w.hi ≤ 1 ∧
    ∃ c, w.lo ≤ c ∧ c ≤ w.hi ∧ y.1 = ClockMean.base w.s c ∧
      ClockMean.off w.s c ≤ y.2 ∧ y.2 ≤ top w c

def pivot (w : Strip) := max w.lo (min (1-ClockMean.den w.r) w.hi)
def lower (w : Strip) (c : ℝ) : Pair := (ClockMean.base w.s c, ClockMean.off w.s c)
def upper (w : Strip) (c : ℝ) : Pair := (ClockMean.base w.s c, top w c)
def vertex (w : Strip) (i : Fin 5) : Pair :=
  if w.s=0 then (1,if i=0 then w.lo else w.hi)
  else ![lower w w.lo, lower w (pivot w), lower w w.hi, upper w w.lo, upper w w.hi] i

def affine (f : Pair → ℝ) := ∀ (a b : Pair) (t : ℝ),
  f ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2) = (1-t)*f a+t*f b

lemma blend {f : Pair → ℝ} (af : affine f) {a b y : Pair} {t : ℝ}
    (tp : 0 ≤ t) (th : t ≤ 1)
    (e : y.1 = (1-t)*a.1+t*b.1) (d : y.2 = (1-t)*a.2+t*b.2) :
    f y ≤ max (f a) (f b) := by
  have h : f y = (1-t)*f a+t*f b := by rw [← af,← e,← d]
  rw [h]
  rcases le_total (f a) (f b) with l|l
  · rw [max_eq_right l]
    linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr th)]
  · rw [max_eq_left l]
    linarith only [mul_le_mul_of_nonneg_left l tp]

lemma vertical {f : Pair → ℝ} (af : affine f) {a b y : Pair}
    (e : y.1 = a.1) (r : y.1 = b.1) (l : a.2 ≤ y.2) (u : y.2 ≤ b.2) :
    f y ≤ max (f a) (f b) := by
  obtain ⟨t,tp,th,eq⟩ := ClockMean.lin l u
  exact blend af tp th (by rw [← e,← r]; ring) eq

lemma floor_mix (w : Strip) (p : ClockMean.Param w.s w.r w.side)
    {c : ℝ} (lc : w.lo ≤ c) (cu : c ≤ w.hi)
    (l : ClockMean.startAt w.s w.side ≤ w.lo) (h : w.hi ≤ 1) :
    ∃ i j : Fin 5, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ClockMean.base w.s c = (1-t)*(vertex w i).1+t*(vertex w j).1 ∧
      (1-t)*(vertex w i).2+t*(vertex w j).2 ≤ ClockMean.off w.s c := by
  have lt : w.s ≠ 0 := p.zp.ne'
  have a : w.lo ≤ pivot w := le_max_left _ _
  have b : pivot w ≤ w.hi := max_le (lc.trans cu) (min_le_right _ _)
  rcases le_total c (1-ClockMean.den w.r) with le|ge
  · have pc : c ≤ pivot w := le_max_of_le_right (le_min le cu)
    have pg : pivot w ≤ 1-ClockMean.den w.r := max_le (lc.trans le) (min_le_left _ _)
    obtain ⟨t,tp,th,eq⟩ := ClockMean.lin lc pc
    refine ⟨0,1,t,tp,th,?_⟩
    simp only [vertex,if_neg lt]
    change ClockMean.base w.s c = (1-t)*ClockMean.base w.s w.lo+t*ClockMean.base w.s (pivot w) ∧
      (1-t)*ClockMean.off w.s w.lo+t*ClockMean.off w.s (pivot w) ≤ ClockMean.off w.s c
    constructor
    · unfold ClockMean.base; rw [eq]; ring
    · rw [ClockMean.active p l (lc.trans le),ClockMean.active p (l.trans a) pg,ClockMean.active p (l.trans lc) le]
      exact ClockMean.shape_le lc pc eq
  · have pc : pivot w ≤ c := max_le lc (min_le_of_left_le ge)
    have pg : 1-ClockMean.den w.r ≤ pivot w := le_max_of_le_right (le_min le_rfl (ge.trans cu))
    obtain ⟨t,tp,th,eq⟩ := ClockMean.lin pc cu
    refine ⟨1,2,t,tp,th,?_⟩
    simp only [vertex,if_neg lt]
    change ClockMean.base w.s c = (1-t)*ClockMean.base w.s (pivot w)+t*ClockMean.base w.s w.hi ∧
      (1-t)*ClockMean.off w.s (pivot w)+t*ClockMean.off w.s w.hi ≤ ClockMean.off w.s c
    constructor
    · unfold ClockMean.base; rw [eq]; ring
    · rw [ClockMean.dormant p pg (b.trans h),ClockMean.dormant p (ge.trans cu) h,ClockMean.dormant p ge (cu.trans h)]
      exact eq.symm.le

lemma max_vertex {w : Strip} {y : Pair} (fit : fits w y)
    (f : Pair → ℝ) (af : affine f) :
    ∃ i, f y ≤ f (vertex w i) := by
  have both (i j : Fin 5) (p : f y ≤ max (f (vertex w i)) (f (vertex w j))) :
      ∃ k, f y ≤ f (vertex w k) := by
    rcases le_max_iff.mp p with l|l
    · exact ⟨i,l⟩
    · exact ⟨j,l⟩
  unfold fits at fit
  split at fit
  next hz =>
    apply both 0 1
    simp only [vertex,if_pos hz]
    change f y ≤ max (f (1,w.lo)) (f (1,w.hi))
    exact vertical af fit.1 fit.1 fit.2.1 fit.2.2
  next hn =>
    obtain ⟨p,l,u,c,lc,cu,ey,low,high⟩ := fit
    obtain ⟨i,j,t,tp,th,e,d⟩ := floor_mix w p lc cu l u
    let v : Pair := (ClockMean.base w.s c,(1-t)*(vertex w i).2+t*(vertex w j).2)
    have v1 : f v ≤ max (f (vertex w i)) (f (vertex w j)) :=
      blend af tp th e rfl
    have v2 : f (upper w c) ≤ max (f (vertex w 3)) (f (vertex w 4)) := by
      simp only [vertex,if_neg hn]
      change f (upper w c) ≤ max (f (upper w w.lo)) (f (upper w w.hi))
      obtain ⟨r,rp,rh,re⟩ := ClockMean.lin lc cu
      apply blend af rp rh
      · dsimp only [upper,ClockMean.base]; rw [re]; ring
      · dsimp only [upper,top]; rw [re]; ring
    have bound : f y ≤ max (f v) (f (upper w c)) :=
      vertical af ey ey (d.trans low) high
    rcases le_max_iff.mp bound with h|h
    · exact both i j (h.trans v1)
    · exact both 3 4 (h.trans v2)
end
end ClockDual

namespace ClockDual
open ClockMean ClockPrefix
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

def privateShare (b c d : Pair) :=
  ClockPrivate.A c.1 c.2 d.1 d.2 * b.1 - ClockPrivate.B c.1 c.2 d.1 d.2 * b.2

def channel (Y γ : ℝ) (a b c d : Pair) :=
  let i := privateShare b c d
  i+a.2*((b.1*c.1*d.1-i)-b.2*c.2*d.2)/Y-γ*(a.1*b.1*c.1*d.1-a.2*b.2*c.2*d.2)

def toll (h : ℝ) (k : ℕ) (c u v : ℝ) (x : Pair) :=
  let g := ClockPrefix.line h c k-x.1
  u*g-v*((1-h)*g+h*(c-x.2))

abbrev Marks := Fin 4 → ℝ

def rate (h Y γ : ℝ) (k : ℕ) (m u v : Marks) (a b c d : Pair) :=
  h*channel Y γ a b c d +
    (toll h k (m 0) (u 0) (v 0) a + toll h k (m 1) (u 1) (v 1) b +
      toll h k (m 2) (u 2) (v 2) c + toll h k (m 3) (u 3) (v 3) d)

lemma linear_row (h Y γ : ℝ) (k : ℕ) (m u v : Marks) (a b c d : Pair) :
    affine (fun x => rate h Y γ k m u v x b c d) ∧
    affine (fun x => rate h Y γ k m u v a x c d) ∧
    affine (fun x => rate h Y γ k m u v a b x d) ∧
    affine (fun x => rate h Y γ k m u v a b c x) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro l r t <;>
    dsimp only [rate,channel,toll,privateShare,ClockPrivate.A,ClockPrivate.B] <;> ring

def row (h Y γ : ℝ) (k : ℕ) (m u v : Marks) (w : Fin 4 → Strip) (i j l r : Fin 5) :=
  rate h Y γ k m u v (vertex (w 0) i) (vertex (w 1) j) (vertex (w 2) l) (vertex (w 3) r)

lemma majorize (h Y γ : ℝ) (k : ℕ) (m u v : Marks) (w : Fin 4 → Strip)
    (a b c d : Pair) (A : ℝ) (fa : fits (w 0) a) (fb : fits (w 1) b)
    (fc : fits (w 2) c) (fd : fits (w 3) d)
    (test : ∀ i j l r, row h Y γ k m u v w i j l r ≤ A) :
    rate h Y γ k m u v a b c d ≤ A := by
  have ha := linear_row h Y γ k m u v
  obtain ⟨i,e⟩ := max_vertex fa _ (ha a b c d).1
  obtain ⟨j,f⟩ := max_vertex fb _ (ha (vertex (w 0) i) b c d).2.1
  obtain ⟨l,g⟩ := max_vertex fc _ (ha (vertex (w 0) i) (vertex (w 1) j) c d).2.2.1
  obtain ⟨r,p⟩ := max_vertex fd _
    (ha (vertex (w 0) i) (vertex (w 1) j) (vertex (w 2) l) d).2.2.2
  exact e.trans (f.trans (g.trans (p.trans (test i j l r))))

def potential (h : ℝ) (k : ℕ) (m u x : Marks) :=
  ∑ i, u i*(ClockPrefix.line h (m i) k-x i)

lemma roll (h Y γ : ℝ) (k : ℕ) (m u v x z y : Marks)
    (step : ∀ i, y i = (1-h)*x i+h*z i) :
    rate h Y γ k m u v (x 0,z 0) (x 1,z 1) (x 2,z 2) (x 3,z 3) =
      h*channel Y γ (x 0,z 0) (x 1,z 1) (x 2,z 2) (x 3,z 3) +
        (potential h k m u x-potential h (k+1) m v y) := by
  unfold potential
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [rate,toll,ClockPrefix.line_next,step]
  ring
end
end ClockDual

namespace ClockDual
open Finset ClockPrefix
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def running (h Y γ : ℝ) (x z : ℕ → Marks) (k : ℕ) :=
  ∑ j ∈ range k, h*channel Y γ (x j 0,z j 0) (x j 1,z j 1) (x j 2,z j 2) (x j 3,z j 3)

lemma bound (h Y γ : ℝ) (k : ℕ) (x z : ℕ → Marks) (m : Marks)
    (start : ∀ i, x 0 i = 1)
    (stop : ∀ i, x k i = ClockPrefix.line h (m i) k)
    (step : ∀ j < k, ∀ i, x (j+1) i = (1-h)*x j i+h*z j i)
    (w : ℕ → Fin 4 → Strip) (a : ℕ → Marks) (A : ℕ → ℝ)
    (cover : ∀ j < k, ∀ i, fits (w j i) (x j i,z j i))
    (test : ∀ j < k, ∀ l r s t, row h Y γ j m (a j) (a (j+1)) (w j) l r s t ≤ A j) :
    running h Y γ x z k ≤ ∑ j ∈ range k, A j := by
  let g (j) := potential h j m (a j) (x j)
  have e (j) (hj : j ∈ range k) :
      h*channel Y γ (x j 0,z j 0) (x j 1,z j 1) (x j 2,z j 2) (x j 3,z j 3) +
        (g j-g (j+1)) ≤ A j := by
    have lt := mem_range.mp hj
    have u := cover j lt
    exact (roll h Y γ j m (a j) (a (j+1)) (x j) (z j) (x (j+1)) (step j lt)).symm.le.trans
      (majorize _ _ _ _ _ _ _ _ _ _ _ _ _ (u 0) (u 1) (u 2) (u 3) (test j lt))
  have u := sum_le_sum e
  have g0 : g 0 = 0 := by simp [g,potential,start,ClockPrefix.line]
  have gk : g k = 0 := by simp [g,potential,stop]
  rw [sum_add_distrib,sum_range_sub',g0,gk,sub_zero,add_zero] at u
  exact u

def stream (x z : ℕ → Marks) (i : Fin 4) : ClockPrivate.Stream :=
  ⟨fun j => x j i,fun j => z j i⟩

def residual (x z : ℕ → Marks) (j : ℕ) :=
  x j 1*x j 2*x j 3-ClockPrivate.I (stream x z 1) (stream x z 2) (stream x z 3) j-
    z j 1*z j 2*z j 3

lemma decompose (h Y γ : ℝ) (x z : ℕ → Marks) (k : ℕ) :
    running h Y γ x z k =
    ClockPrivate.total h k (stream x z 1) (stream x z 2) (stream x z 3) +
      (∑ j ∈ range k, h*z j 0*residual x z j)/Y-γ*ClockReserve.fast h x z k := by
  unfold running ClockPrivate.total ClockReserve.fast
  rw [Finset.sum_div, Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [ClockMean.four,ClockMean.four]
  dsimp only [channel,privateShare,residual,ClockPrivate.I,stream]
  ring

lemma collect (p G K U w J L E σ C γ R : ℝ)
    (j : 0 ≤ J) (pp : 0 < p) (eq : w = p*L)
    (pos : 0 ≤ K*U+J*w*(1-γ)) (ge : p*G ≤ 1)
    (price : C-γ*L ≤ R)
    (profit : J*R ≤ (K*U+J*w*(1-γ))*G-K*E+σ) :
    0 ≤ K*(U/p-E)+J*(L-C)+σ := by
  have a := mul_le_mul_of_nonneg_left price j
  have b := mul_le_mul_of_nonneg_left ((le_div_iff₀ pp).mpr
    (show G*p ≤ 1 by rwa [mul_comm])) pos
  have c : (K*U+J*w*(1-γ))*(1/p) = K*(U/p)+J*L*(1-γ) := by
    rw [eq]
    field_simp
    <;> ring
  rw [c] at b
  linarith only [a,b,profit]
end
end ClockDual

theorem condorcet_clock_private_prices
    (h : ℝ) (k : ℕ) (x z : ℕ → ClockDual.Marks) (m : ClockDual.Marks)
    (start : ∀ i, x 0 i = 1)
    (stop : ∀ i, x k i = ClockPrefix.line h (m i) k)
    (step : ∀ j < k, ∀ i, x (j+1) i = (1-h)*x j i+h*z j i)
    (w : ℕ → Fin 4 → ClockDual.Strip) (a : ℕ → ClockDual.Marks) (A : ℕ → ℝ)
    (cover : ∀ j < k, ∀ i, ClockDual.fits (w j i) (x j i,z j i))
    (p G γ : ℝ) (pp : 0 < p) (ge : p*G ≤ 1)
    (test : ∀ j < k, ∀ l r s t,
      ClockDual.row h (x k 0) γ j m (a j) (a (j+1)) (w j) l r s t ≤ A j) :
    let L := ClockReserve.fast h x z k
    let v := p*L
    let y := 1-v-ClockReserve.allowed v
    let J := 4*((1-v)^2+(1-v)*y+y^2)-56/25
    let K := (1-v)^2+2*(1-v)*y+3*y^2
    let E := x k 1*x k 2*x k 3-z k 1*z k 2*z k 3
    let I := ClockPrivate.total h k (ClockDual.stream x z 1)
      (ClockDual.stream x z 2) (ClockDual.stream x z 3)
    let M := ∑ j ∈ Finset.range k, h*z j 0*ClockDual.residual x z j
    let r := (x k 0-z k 0)/x k 0
    let σ := r*(28/25*(4/5*ClockDual.residual x z k-4/25*E)-
      (4/5+13/10*v)*(z k 1*z k 2*z k 3))
    let T := K*ClockReserve.allowed v+J*v*(1-γ)
    0 ≤ J → 0 ≤ T → J*(∑ j ∈ Finset.range k, A j) ≤ T*G-K*E+σ →
    0 ≤ K*(ClockReserve.allowed v/p-E)+J*(L-I-M/x k 0)+σ := by
  intro L v y J K E I M r σ T j t s
  have f := ClockDual.bound h (x k 0) γ k x z m start stop step w a A cover test
  rw [ClockDual.decompose] at f
  rw [sub_sub L I (M/x k 0)]
  exact ClockDual.collect p G K (ClockReserve.allowed v) v J L E σ (I+M/x k 0) γ _
    j pp rfl t ge f s
