import AFTD.Prelude
import AFTD.Kb.Tcs.WseptSlotCorrectionLower
import AFTD.Kb.Tcs.WseptLevelWindow
import AFTD.Kb.Tcs.WseptStaircaseLK
import AFTD.Kb.Tcs.WseptIntegralCost
import AFTD.Kb.Tcs.IsGreedyAssignment
import AFTD.Kb.Tcs.ParallelGreedyLastJobs
import AFTD.Kb.Tcs.ParallelAssignmentSquaredLoadIdentity
import AFTD.Kb.Tcs.WseptSlotCorrection
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# wsept_integral_bound_at_minimum

Topic: approximation   Node: d8c0a3cb280c

Provenance: helper lemma. OP-3624, integral WSEPT comparison and sharp independent three-wave lists. Related to arXiv:2611.30731, Theorem 3 and Lemma 4.

For 0 < q ≤ 1/2 and any index k minimizing the staircase levels over integers at least two, the greedy integral cost on nonnegative jobs is at most 1+1/(2qL_k) times the cost of every assignment.
-/

namespace SlotBound
noncomputable section

def capSq (a b x : ℝ) := (max 0 (x-a))^2 - (max 0 (x-b))^2
def clipSlope (a b x : ℝ) := min (b-a) (max 0 (x-a))

lemma cap_repr {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    capSq a b x = 2*(x-a)*clipSlope a b x - (clipSlope a b x)^2 ∧
      0 ≤ clipSlope a b x ∧ clipSlope a b x ≤ b-a := by
  unfold capSq clipSlope
  refine ⟨?_, le_min (by linarith) (le_max_left ..), min_le_left ..⟩
  rcases le_total x a with h|h
  · rw [max_eq_left (by linarith : x-a ≤ 0), max_eq_left (by linarith : x-b ≤ 0),
        min_eq_right (by linarith)]
    ring
  rw [max_eq_right (by linarith : 0 ≤ x-a)]
  rcases le_total x b with h'|h'
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  ring

lemma cap_minorant {a b t : ℝ} (ht : 0 ≤ t) (hu : t ≤ b-a) (x : ℝ) :
    2*(x-a)*t - t^2 ≤ capSq a b x := by
  unfold capSq
  rcases le_total x a with h|h
  · rw [max_eq_left (by linarith : x-a ≤ 0), max_eq_left (by linarith : x-b ≤ 0)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht]
  rw [max_eq_right (by linarith : 0 ≤ x-a)]
  rcases le_total x b with h'|h'
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg (x-a-t)]
  rw [max_eq_right (by linarith)]
  nlinarith [sq_nonneg (b-a-t),mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hu)]

lemma cap_spread {a b z x y w : ℝ} (h : a ≤ b)
    (h1 : z ≤ x) (h2 : x ≤ y) (h3 : z+w=x+y) :
    capSq a b x + capSq a b y ≤ capSq a b z + capSq a b w := by
  obtain ⟨ex,lx,ux⟩ := cap_repr h x
  obtain ⟨ey,ly,uy⟩ := cap_repr h y
  have mono : clipSlope a b x ≤ clipSlope a b y := by unfold clipSlope; gcongr
  linarith only [cap_minorant lx ux z,cap_minorant ly uy w, ex, ey,
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr mono),
    congrArg (fun q => q * clipSlope a b y) h3]

def curv (u : ℝ) := (1-1/u)*(u+1)^2

lemma curv_le {u : ℝ} (hu : 2 ≤ u) : u+1 ≤ curv u := by
  have up : 0 < u := by linarith
  unfold curv
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu up.le]

lemma curv_id {u x : ℝ} (hu : 2 ≤ u) (hx : 0 ≤ x) :
    wsept_slot_correction u x + curv u * x^2 =
      x + (curv u - (u+1)) * capSq 0 (1/(u+1)) x
        + (curv u + u*(u+1)) * capSq (1/(u+1)) (1/u) x
        + curv u * capSq (1/u) (u/(u+1)) x := by
  have up : 0 < u := by linarith
  have vp : 0 < u+1 := by linarith
  have h1 : 1/(u+1) ≤ 1/u := by gcongr; linarith
  have h2 : 1/u ≤ u/(u+1) := by
    rw [div_le_div_iff₀ up vp]
    nlinarith
  unfold capSq wsept_slot_correction curv
  rw [sub_zero,max_eq_right hx]
  split_ifs with H H'
  · have x1 : x ≤ 1/(u+1) := (le_div_iff₀ vp).mpr (by nlinarith)
    rw [max_eq_left (sub_nonpos.mpr x1), max_eq_left (sub_nonpos.mpr (x1.trans h1)),
      max_eq_left (sub_nonpos.mpr ((x1.trans h1).trans h2))]
    ring
  · have x1 : 1/(u+1) ≤ x := (div_le_iff₀ vp).mpr (by nlinarith)
    have x2 : x ≤ 1/u := (le_div_iff₀ up).mpr (by nlinarith)
    rw [max_eq_right (sub_nonneg.mpr x1), max_eq_left (sub_nonpos.mpr x2),
      max_eq_left (sub_nonpos.mpr (x2.trans h2))]
    field_simp
    ring
  · have x2 : 1/u ≤ x := (div_le_iff₀ up).mpr (by nlinarith)
    rw [max_eq_right (sub_nonneg.mpr (h1.trans x2)), max_eq_right (sub_nonneg.mpr x2)]
    rcases le_total x (u/(u+1)) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),
        max_eq_left (show (u+1)*x-u ≤ 0 by nlinarith [(le_div_iff₀ vp).mp h])]
      field_simp
      ring
    · rw [max_eq_right (sub_nonneg.mpr h),
        max_eq_right (show 0 ≤ (u+1)*x-u by nlinarith [(div_le_iff₀ vp).mp h])]
      field_simp
      ring

lemma spread_cost {u z x y w : ℝ} (hu : 2 ≤ u) (hz : 0 ≤ z)
    (h1 : z ≤ x) (h2 : x ≤ y) (h3 : z+w=x+y) :
    (wsept_slot_correction u x + curv u * x^2) + (wsept_slot_correction u y + curv u * y^2) ≤
    (wsept_slot_correction u z + curv u * z^2) + (wsept_slot_correction u w + curv u * w^2) := by
  have up : 0 < u := by linarith
  have vp : 0 < u+1 := by linarith
  have c := curv_le hu
  have a := cap_spread (show 0 ≤ 1/(u+1) by positivity) h1 h2 h3
  have b := cap_spread (show 1/(u+1) ≤ 1/u by gcongr; linarith) h1 h2 h3
  have e := cap_spread (show 1/u ≤ u/(u+1) by rw [div_le_div_iff₀ up vp]; nlinarith) h1 h2 h3
  rw [curv_id hu (hz.trans h1),curv_id hu ((hz.trans h1).trans h2),curv_id hu hz,
    curv_id hu (show 0 ≤ w by linarith)]
  linarith only [h3,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr c),
    mul_le_mul_of_nonneg_left b (show 0 ≤ curv u + u*(u+1) by nlinarith),
    mul_le_mul_of_nonneg_left e (show 0 ≤ curv u by linarith)]

end
end SlotBound
namespace SlotBound
noncomputable section

structure Market where
  u : ℕ
  k : ℝ
  a : ℝ
  d : ℝ
  L : ℝ
  W : ℝ
  hu : 2 ≤ u
  hd : 0 ≤ d
  hd' : d ≤ 1
  hk : (k = u ∧ a = u + d) ∨ (k = (u:ℝ)+1 ∧ a = (u:ℝ)+1-d)
  hb : L+1 = k*a
  hw : W = L*(L+1)-k-a

namespace Market
variable (p : Market)
def A := p.L*(p.L+1)
def P (x : ℝ) := p.A*x - (p.L+1)*x^2 + p.d*wsept_slot_correction p.u x
def H (x : ℝ) := p.P x + p.W/2*x^2
def price (x : ℝ) := if x ≤ 1 then p.P x else max (p.L^2-x^2) (2*p.L*x-x^2)

lemma u2 : (2:ℝ) ≤ p.u := by exact_mod_cast p.hu
lemma slow : (p.u:ℝ)^2 + p.u*p.d ≤ p.L+1 ∧ p.k+p.a+p.d ≤ p.L+1 := by
  have h := p.u2
  have dd := p.hd
  rw [p.hb]
  rcases p.hk with ⟨hk,ha⟩|⟨hk,ha⟩ <;> rw [hk,ha]
  · constructor <;> nlinarith
  · have := p.hd'
    constructor <;> nlinarith
lemma l3 : 3 ≤ p.L := by nlinarith [p.slow.1,p.u2,p.hd]
lemma wlow : p.A - (p.L+1) + p.d ≤ p.W := by unfold A; linarith [p.hw,p.slow.2]
lemma wp : 0 ≤ p.W := by
  have h := p.wlow
  unfold A at h
  nlinarith [p.l3,p.hd]
lemma trans_cost : p.A+p.d ≤ p.W*(p.L/2) := by
  have l := p.l3
  have d := p.hd
  have a : 0 ≤ p.A := by unfold A; nlinarith
  have h := mul_le_mul_of_nonneg_left l a
  unfold A at *
  have t := mul_le_mul_of_nonneg_right p.wlow (show 0 ≤ p.L/2 by linarith)
  unfold A at t
  nlinarith
lemma w2 : p.L^2 - 2 ≤ p.W := by
  have h := p.wlow
  unfold A at h
  linarith [p.hd]
lemma curvature : p.d*curv p.u ≤ p.W/2-(p.L+1) := by
  have h := p.u2
  have l := p.l3
  have d := p.hd
  have up : 0 < (p.u:ℝ) := by linarith
  have cub : 2*curv p.u ≤ (p.u:ℝ)^3+1 := by
    unfold curv
    field_simp
    have sq : 4 ≤ (p.u:ℝ)^2 := by nlinarith
    have cube : 8 ≤ (p.u:ℝ)^3 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (p.u:ℝ)^3 - 2*p.u - 1 by nlinarith)]
  have h1 : (p.u:ℝ)^2 ≤ p.L+1 := by nlinarith [p.slow.1]
  have h2 : (p.u:ℝ)*p.d ≤ (p.L+1)-4 := by nlinarith [p.slow.1]
  have h3 := mul_le_mul h1 h2 (show 0 ≤ (p.u:ℝ)*p.d by positivity) (by linarith)
  have h4 := p.wlow
  unfold A at h4
  linarith only [h3,h4,mul_le_mul_of_nonneg_left cub d]

lemma g_upper (x : ℝ) (hx : 0 ≤ x) :
    wsept_slot_correction p.u x ≤ x ∧
    wsept_slot_correction p.u x ≤ (1-p.u*x)*(1-((p.u:ℝ)+1)*x) := by
  have u := p.u2
  have up : 0 < (p.u:ℝ) := by linarith
  unfold wsept_slot_correction
  split_ifs with h h'
  · constructor
    · nlinarith [mul_nonneg (show 0 ≤ (p.u:ℝ)+1 by positivity) (sq_nonneg x)]
    · nlinarith [sq_nonneg (((p.u:ℝ)+1)*x-1)]
  · exact ⟨(mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans hx, le_rfl⟩
  have inv : 0 ≤ 1/(p.u:ℝ) := by positivity
  have ie : 1/(p.u:ℝ) ≤ 1 := by rw [div_le_iff₀ up]; linarith
  have l := mul_nonneg (sub_nonneg.mpr ie) (sq_nonneg (max 0 (((p.u:ℝ)+1)*x-p.u)))
  have eq : (1-p.u*x)*(1-((p.u:ℝ)+1)*x) - (x - 1/(p.u:ℝ)) =
      ((p.u:ℝ)+1)/p.u * (p.u*x-1)^2 := by field_simp; ring
  constructor <;> linarith [mul_nonneg (show 0 ≤ ((p.u:ℝ)+1)/p.u by positivity)
    (sq_nonneg ((p.u:ℝ)*x-1))]

lemma small_le (x : ℝ) (hx : 0 ≤ x) : p.P x ≤ (p.A+p.d)*x := by
  unfold P
  linarith [mul_le_mul_of_nonneg_left (p.g_upper x hx).1 p.hd,
    mul_nonneg (show 0 ≤ p.L+1 by linarith [p.l3]) (sq_nonneg x)]

lemma slot_le (x : ℝ) (hx : 0 ≤ x) : p.P x ≤ p.W*x + 1 := by
  have id : 1-(p.k+p.a)*x+p.k*p.a*x^2 =
    (1-p.d)*(1-p.k*x)^2+p.d*((1-p.u*x)*(1-((p.u:ℝ)+1)*x)) := by
    rcases p.hk with ⟨hk,ha⟩|⟨hk,ha⟩ <;> rw [hk,ha] <;> ring
  unfold P A
  rw [p.hw, p.hb]
  linarith only [id,mul_le_mul_of_nonneg_left (p.g_upper x hx).2 p.hd,
    mul_nonneg (sub_nonneg.mpr p.hd') (sq_nonneg (1-p.k*x))]

lemma Pbound (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) : p.P x ≤ p.L^2 := by
  unfold P A
  have d := mul_le_mul_of_nonneg_left ((p.g_upper x hx).1.trans h) p.hd
  have prod := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (p.L+1)*(p.L-1-x) by
      apply mul_nonneg <;> linarith [p.l3])
  linarith only [d,prod,p.hd']

lemma Pone : p.P 1 = p.L^2-1 := by
  have h := p.u2
  have e : wsept_slot_correction p.u 1 = 0 := by
    unfold wsept_slot_correction
    rw [if_neg (by linarith),if_neg (by linarith),
      show ((p.u:ℝ)+1)*1-p.u=1 by ring,max_eq_right (by norm_num)]
    ring
  unfold P A
  rw [e]
  ring

lemma Hzero : p.H 0 = 0 := by simp [H,P,wsept_slot_correction]
lemma spread_aux {z x y w : ℝ} (hz : 0 ≤ z) (h1 : z ≤ x)
    (h2 : x ≤ y) (h3 : z+w=x+y) :
    p.H x + p.H y ≤ p.H z + p.H w := by
  have id : ∀ t, p.H t = p.A*t + (p.W/2-(p.L+1)-p.d*curv p.u)*t^2 +
      p.d*(wsept_slot_correction p.u t + curv p.u*t^2) := by intro t; unfold H P; ring
  simp only [id]
  have hg := mul_le_mul_of_nonneg_left (spread_cost p.u2 hz h1 h2 h3) p.hd
  have he : x^2+y^2 ≤ z^2+w^2 := by
    rw [show w=x+y-z by linarith]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (h1.trans h2))]
  have hm : p.A*(z+w)=p.A*(x+y) := by rw [h3]
  linarith only [hg,hm,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr p.curvature)]

lemma spread {z x y w : ℝ} (hz : 0 ≤ z) (h1 : z ≤ x)
    (h2 : z ≤ y) (h3 : z+w=x+y) :
    p.H x + p.H y ≤ p.H z + p.H w := by
  rcases le_total x y with a|a
  · exact p.spread_aux hz h1 a h3
  · rw [add_comm (p.H x)]
    exact p.spread_aux hz h2 a (by linarith)

end Market
end
end SlotBound
namespace SlotBound
noncomputable section
open Finset
namespace Market
variable (p : Market)

def phi (s : ℝ) := if s ≤ 1 then p.P s
    else if s ≤ 2 then p.P 1 + p.P (s-1) - p.W*(s-1)
    else p.L^2

lemma phi_bound (s : ℝ) (hs : 0 ≤ s) : p.phi s ≤ p.L^2 := by
  unfold phi
  split_ifs with h h'
  · exact p.Pbound _ hs h
  · linarith [p.Pone,p.slot_le (s-1) (by linarith)]
  · exact le_rfl

lemma tail (y : ℝ) (hy : 0 ≤ y) : p.P y ≤ 2*p.W*y := by
    have l := p.l3
    have w := p.w2
    have : p.A+p.d ≤ 2*p.W := by
      unfold A
      nlinarith [p.hd']
    exact (p.small_le y hy).trans (mul_le_mul_of_nonneg_right this hy)

lemma phi_step {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    p.phi s + p.P y - p.W * s * y ≤ p.phi (s+y) := by
  unfold phi
  by_cases h : s ≤ 1
  · rw [if_pos h]
    by_cases hh : s+y ≤ 1
    · rw [if_pos hh]
      have e := p.spread (le_refl 0) hs hy (show 0+(s+y)=s+y by ring)
      rw [p.Hzero] at e
      unfold H at e
      linarith only [e]
    rw [if_neg hh,if_pos (by linarith)]
    have e := p.spread (by linarith : 0 ≤ s+y-1) (show s+y-1 ≤ s by linarith)
      (show s+y-1 ≤ y by linarith) (show s+y-1+1=s+y by ring)
    unfold H at e
    linarith only [e]
  rw [if_neg h,if_neg (show ¬ s+y ≤ 1 by linarith)]
  by_cases hs2 : s ≤ 2
  · rw [if_pos hs2]
    by_cases h2 : s+y ≤ 2
    · rw [if_pos h2]
      have e := p.spread (le_refl 0) (show 0 ≤ s-1 by linarith) hy
        (show 0+(s+y-1)=s-1+y by ring)
      rw [p.Hzero] at e
      unfold H at e
      linarith only [e]
    rw [if_neg h2]
    have e := p.spread (show 0 ≤ s+y-2 by linarith)
      (show s+y-2 ≤ s-1 by linarith) (show s+y-2 ≤ y by linarith)
      (show s+y-2+1=s-1+y by ring)
    unfold H at e
    linarith only [e,p.Pone,p.w2,p.tail (s+y-2) (by linarith)]
  rw [if_neg hs2,if_neg (show ¬ s+y ≤ 2 by linarith)]
  linarith only [p.tail y hy,mul_le_mul_of_nonneg_right (show 2 ≤ s by linarith) (mul_nonneg p.wp hy)]

lemma small_comparison {ι : Type} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    (∑ i ∈ s, p.P (x i)) - p.W/2*((∑ i ∈ s, x i)^2-∑ i ∈ s, x i^2) ≤ p.phi (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phi,P,wsept_slot_correction]
  | @insert i s hi ih =>
    have ht := fun j hj => hx j (mem_insert_of_mem hj)
    obtain ⟨h0,h1⟩ := hx i (mem_insert_self _ _)
    simp only [sum_insert hi]
    have step := p.phi_step (show 0 ≤ ∑ j ∈ s, x j from sum_nonneg fun j hj => (ht j hj).1) h0 h1
    rw [add_comm (x i) (∑ j ∈ s, x j)]
    linarith only [step,ih ht]

lemma price_linear {x : ℝ} (hx : 0 ≤ x) : p.price x ≤ (p.A+p.d)*x := by
  unfold price
  split_ifs with h
  · exact p.small_le _ hx
  have l := p.l3
  refine max_le ?_ ?_
  · have hl : p.L^2 ≤ p.A+p.d := by unfold A; nlinarith [p.hd]
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ p.A+p.d by nlinarith)]
  · have hl : 2*p.L ≤ p.A+p.d := by unfold A; nlinarith [p.hd]
    nlinarith [mul_le_mul_of_nonneg_right hl hx]

lemma pairmono {ι : Type} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ x i) :
    (∑ i ∈ s, y i)^2 - ∑ i ∈ s, y i^2 ≤
      (∑ i ∈ s, x i)^2 - ∑ i ∈ s, x i^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht := fun j hj => hx j (mem_insert_of_mem hj)
    obtain ⟨h0,h1⟩ := hx i (mem_insert_self _ _)
    have e := mul_le_mul h1 (sum_le_sum (s:=s) fun j hj => (ht j hj).2)
      (sum_nonneg fun j hj => (ht j hj).1) (h0.trans h1)
    simp only [sum_insert hi]
    linarith only [ih ht,e]

lemma compare {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, p.price (x i)) - p.W/2*((∑ i ∈ s, x i)^2-∑ i ∈ s, x i^2) ≤ p.L^2 := by
  classical
  by_cases h : ∃ i ∈ s, p.L/2 ≤ x i
  · obtain ⟨i,hi,hm⟩ := h
    have hmax : p.price (x i) ≤ p.L^2 := by
      unfold price
      split_ifs with g
      · exact p.Pbound _ (hx i hi) g
      · exact max_le (by nlinarith) (by nlinarith [sq_nonneg (x i-p.L)])
    have b : ∑ j ∈ s.erase i, p.price (x j) ≤ p.W*x i * ∑ j ∈ s.erase i, x j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have he := hx j (mem_of_mem_erase hj)
      exact (p.price_linear he).trans
        (mul_le_mul_of_nonneg_right (p.trans_cost.trans (mul_le_mul_of_nonneg_left hm p.wp)) he)
    have r := pairmono (s.erase i) (y:=fun _ => 0) (x:=x)
      (fun j hj => ⟨le_refl _,hx j (mem_of_mem_erase hj)⟩)
    simp only [sum_const_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at r
    rw [← add_sum_erase s _ hi,← add_sum_erase s x hi,← add_sum_erase s (fun j => x j^2) hi]
    linarith only [b,hmax,mul_nonneg p.wp r]
  push Not at h
  let y := fun i => min 1 (x i)
  have hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1 := fun i hi =>
    ⟨le_min (by norm_num) (hx _ hi),min_le_left ..⟩
  have pt : ∑ i ∈ s, p.price (x i) ≤ ∑ i ∈ s, p.P (y i) := by
    apply sum_le_sum
    intro i hi
    unfold price y
    split_ifs with g
    · rw [min_eq_right g]
    rw [min_eq_left (le_of_not_ge g),p.Pone]
    exact max_le (by nlinarith) (by nlinarith [mul_le_mul_of_nonneg_left (h i hi).le (show 0 ≤ p.L by linarith [p.l3])])
  have sq := pairmono s (y:=y) (x:=x) fun i hi => ⟨(hy i hi).1,min_le_right ..⟩
  linarith only [pt,mul_le_mul_of_nonneg_left sq (div_nonneg p.wp (by norm_num : (0:ℝ) ≤ 2)),
    (p.small_comparison s y hy).trans (p.phi_bound _ (sum_nonneg fun i hi => (hy i hi).1))]

end Market
end
end SlotBound
namespace SlotBound
noncomputable section
open Finset
namespace Market
variable (p : Market)

lemma small_formula {ι : Type} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    p.L * (∑ i ∈ s, x i)^2 - (p.L+1)*(∑ i ∈ s, x i^2) - ∑ i ∈ s, p.price (x i) =
    p.L * (∑ i ∈ s, x i)^2 - p.A*(∑ i ∈ s, x i) -
      p.d * (∑ i ∈ s, wsept_slot_correction p.u (x i)) := by
  have eq : ∀ i ∈ s, p.price (x i) = p.P (x i) := fun i hi => if_pos (hx i hi).2
  rw [sum_congr rfl eq]
  unfold P
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum]
  ring

lemma short_prefix {ι : Type} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) (hs : (∑ i ∈ s, x i) ≤ 1) :
    p.L * (∑ i ∈ s, x i)^2 - (p.L+1)*(∑ i ∈ s, x i^2) - ∑ i ∈ s, p.price (x i) ≤
      -p.L^2 * (∑ i ∈ s, x i) := by
  rw [p.small_formula s x hx]
  have hh := wsept_slot_correction_lower p.u p.hu s x hx
  rw [abs_of_nonpos (sub_nonpos.mpr hs)] at hh
  have h0 := sum_nonneg (s:=s) (f:=x) fun i hi => (hx i hi).1
  have h1 := sum_nonneg (s:=s) fun i hi => g_nonneg p.u2 (hx i hi).1 (hx i hi).2
  rw [sum_add_distrib] at h1
  unfold A
  have htwo : p.d*2 ≤ p.L := by linarith [p.hd',p.l3]
  rcases le_total (∑ i ∈ s, x i) (1/2) with he|he
  · have g : p.d ≤ p.L*(1-∑ i ∈ s, x i) := by nlinarith [p.l3]
    linarith only [mul_nonneg p.hd h1, mul_le_mul_of_nonneg_right g h0]
  · have g : p.d ≤ p.L*(∑ i ∈ s, x i) := by nlinarith [p.l3]
    linarith only [mul_le_mul_of_nonneg_left hh p.hd, mul_le_mul_of_nonneg_right g (sub_nonneg.mpr hs)]

lemma greedy {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hs : 1 ≤ ∑ i ∈ s, x i) (j : ι) (hj : j ∈ s)
    (hl : (∑ i ∈ s, x i) ≤ 1 + x j) :
    p.L * (∑ i ∈ s, x i)^2 - (p.L+1)*(∑ i ∈ s, x i^2) - ∑ i ∈ s, p.price (x i) ≤
      -p.L^2 := by
  classical
  have eq := add_sum_erase s x hj
  have ht : (∑ i ∈ s.erase j, x i) ≤ 1 := by linarith
  have ht' : ∀ i ∈ s.erase j, 0 ≤ x i ∧ x i ≤ 1 := fun i hi =>
    ⟨hx i (mem_of_mem_erase hi), (single_le_sum (f:=x)
      (fun i hi => hx i (mem_of_mem_erase hi)) hi).trans ht⟩
  by_cases h : x j ≤ 1
  · have ha : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := by
      intro i hi
      by_cases he : i = j
      · exact ⟨hx i hi, he.symm ▸ h⟩
      exact ht' i (mem_erase.mpr ⟨he,hi⟩)
    rw [p.small_formula s x ha]
    have hh := wsept_slot_correction_lower p.u p.hu s x ha
    rw [abs_of_nonneg (sub_nonneg.mpr hs)] at hh
    have g : p.d ≤ p.L*(p.L-∑ i ∈ s, x i) := by
      have ub : (∑ i ∈ s, x i) ≤ 2 := by linarith
      nlinarith [p.l3,p.hd']
    unfold A
    linarith only [mul_le_mul_of_nonneg_left hh p.hd,mul_le_mul_of_nonneg_right g (sub_nonneg.mpr hs)]
  have hn : 0 ≤ (∑ i ∈ s.erase j, x i) := sum_nonneg fun i hi => (ht' i hi).1
  have hl1 : p.L^2 ≤ p.price (x j) + x j^2 := by
    rw [price,if_neg h]
    exact sub_le_iff_le_add.mp (le_max_left ..)
  have hl2 : 2*p.L*x j ≤ p.price (x j) + x j^2 := by
    rw [price,if_neg h]
    exact sub_le_iff_le_add.mp (le_max_right ..)
  rw [← eq,← add_sum_erase s (fun i => x i^2) hj,← add_sum_erase s (fun i => p.price (x i)) hj]
  linarith only [p.short_prefix _ _ ht' ht, mul_le_mul_of_nonneg_right hl1 (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right hl2 hn]

end Market
end
end SlotBound
namespace SlotBound
noncomputable section
open Finset
variable {n m : ℕ}
def jobs (G : Fin n → Fin m) (i : Fin m) := univ.filter fun j => G j = i
def load (p : Fin n → ℝ) (G : Fin n → Fin m) (i : Fin m) := ∑ j ∈ jobs G i, p j
def wait (p : Fin n → ℝ) (G : Fin n → Fin m) :=
  ∑ j, p j * ∑ k ∈ univ.filter (fun k => k < j ∧ G k = G j), p k

lemma cost (p : Fin n → ℝ) (G : Fin n → Fin m) (q : ℝ) :
    wsept_integral_cost q p G = q*(∑ j, p j^2) + wait p G := by
  unfold wsept_integral_cost wait
  rw [sum_comm (f:=fun i j => if i < j ∧ G i = G j then p i * p j else 0)]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sum_filter,mul_sum]
  simp only [ite_mul,zero_mul,mul_comm (p j)]

lemma energy (p : Fin n → ℝ) (G : Fin n → Fin m) :
    ∑ i, (load p G i)^2 = ∑ j, p j^2 + 2*wait p G := by
  simp only [load,jobs,sum_filter]
  exact parallel_assignment_squared_load_identity univ p G

lemma sum_jobs (f : Fin n → ℝ) (G : Fin n → Fin m) :
    ∑ i, ∑ j ∈ jobs G i, f j = ∑ j, f j := by
  unfold jobs
  simp only [sum_filter]
  rw [sum_comm]
  simp

lemma sum_prices (a : Market) (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (G M : Fin n → Fin m) (hl : ∀ i, 1 ≤ load p G i)
    (e : Fin m → Fin n) (he : ∀ i, G (e i) = i)
    (hu : ∀ i, load p G i ≤ 1+p (e i)) :
    2*a.L * wait p G ≤ (∑ j, p j^2) + a.W * wait p M := by
  have hg := sum_le_sum (s:=univ) (fun i _ => a.greedy (jobs G i) p
    (fun j _ => hp j) (hl i) (e i) (mem_filter.mpr ⟨mem_univ _,he i⟩) (hu i))
  have hc := sum_le_sum (s:=univ) (fun i _ => a.compare (jobs M i) p (fun j _ => hp j))
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_jobs,sum_jobs,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hg
  rw [sum_sub_distrib,sum_jobs,← mul_sum,sum_sub_distrib,sum_jobs,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  have eg := energy p G
  have em := energy p M
  unfold load at eg em
  rw [eg] at hg
  rw [em] at hc
  linarith only [hg,hc]

lemma scale_wait (p : Fin n → ℝ) (G : Fin n → Fin m) (z : ℝ) :
    wait (fun i => p i/z) G = wait p G / z^2 := by
  unfold wait
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_div,div_mul_div_comm,pow_two]

lemma all_prices (a : Market) (hm : 1 ≤ m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (G M : Fin n → Fin m) (greedy : is_greedy_assignment p G) :
    2*a.L * wait p G ≤ (∑ j, p j^2) + a.W * wait p M := by
  have hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩, mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ (load p G) hn
  let z := load p G i
  have hz : 0 ≤ z := sum_nonneg fun j _ => hp j
  rcases hz.eq_or_lt with e|pos
  · have hw : wait p G = 0 := by
      apply sum_eq_zero
      intro j _
      have le := (greedy j i).trans (sum_le_sum_of_subset_of_nonneg (t:=jobs G i)
        (fun r hr => mem_filter.mpr ⟨mem_univ r,(mem_filter.mp hr).2.2⟩)
        (fun k _ _ => hp k))
      have ge : 0 ≤ ∑ k ∈ univ.filter (fun k => k < j ∧ G k = G j), p k :=
        sum_nonneg fun k _ => hp k
      rw [le_antisymm (le.trans e.ge) ge, mul_zero]
    rw [hw,mul_zero]
    have h : 0 ≤ wait p M := sum_nonneg fun j _ => mul_nonneg (hp j) (sum_nonneg fun k _ => hp k)
    exact add_nonneg (sum_nonneg fun j _ => sq_nonneg _) (mul_nonneg a.wp h)
  have zp : ∀ w, 0 < load p G w := fun w => pos.trans_le (hi w (mem_univ w))
  obtain ⟨last,_,he,hl⟩ := parallel_greedy_last_jobs univ p hp G (fun j _ v => greedy j v) zp
  let x := fun i => p i / z
  have hx : ∀ i, 0 ≤ x i := fun i => div_nonneg (hp i) pos.le
  have eql : ∀ i, load x G i = load p G i / z := by
    intro j
    exact (sum_div _ _ _).symm
  have lo : ∀ w, 1 ≤ load x G w := fun w => by
    rw [eql,one_le_div pos]
    exact hi w (mem_univ w)
  have up : ∀ w, load x G w ≤ 1+x (last w) := by
    intro w
    rw [eql,show 1 = z/z from (div_self pos.ne').symm]
    unfold x
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hl w i) pos.le
  have r := sum_prices a x hx G M lo last (fun w => (he w).2) up
  unfold x at r
  simp only [scale_wait,div_pow,← sum_div,← mul_div_assoc,← add_div] at r
  exact (div_le_div_iff_of_pos_right (show 0 < z^2 by positivity)).mp r

end
end SlotBound
namespace SlotBound
noncomputable section
lemma eq_level (q : ℝ) (hq : 0 < q) (k : ℕ) (hk : 2 ≤ k) :
    let L := wsept_staircase_L_k k q
    L^2-L = k+(L+1)/k+1/q := by
  intro L
  let a : ℝ := (1+1/(k:ℝ))/2
  have h : 0 ≤ a^2+(k:ℝ)+1/(k:ℝ)+1/q := by positivity
  have e : (L-a)^2=a^2+(k:ℝ)+1/(k:ℝ)+1/q := by
    rw [show L = a+Real.sqrt (a^2+(k:ℝ)+1/(k:ℝ)+1/q) from rfl, add_sub_cancel_left,Real.sq_sqrt h]
  unfold a at e
  rw [div_eq_mul_inv (L+1),one_div]
  rw [one_div,one_div] at e
  linarith only [e]

lemma mk_market (q : ℝ) (_hq : 0 < q) (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hw : 3 ≤ L ∧ (k : ℝ) * (k - 1 : ℝ) ≤ L + 1 ∧ L + 1 ≤ (k : ℝ) * (k + 1 : ℝ))
    (he : L^2-L = k+(L+1)/k+1/q) :
    ∃ p : Market, p.L=L ∧ p.W=2*L+1/q := by
  let a := (L+1)/(k:ℝ)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  have low : (k:ℝ)-1 ≤ a := (le_div_iff₀ kp).mpr (by linarith [hw.2.1])
  have high : a ≤ (k:ℝ)+1 := (div_le_iff₀ kp).mpr (by linarith [hw.2.2])
  have hb : L+1 = (k:ℝ)*a := (mul_div_cancel₀ _ kp.ne').symm
  have ee : 2*L+1/q=L*(L+1)-k-a := by unfold a; linarith only [he]
  rcases le_or_gt (k:ℝ) a with h|h
  · exact ⟨⟨k,k,a,a-k,L,2*L+1/q,hk,by linarith,by linarith,
      Or.inl ⟨rfl,by ring⟩,hb,ee⟩,rfl,rfl⟩
  have nn : 3 ≤ k := by
    by_contra! nh
    have eq : (k:ℝ) = 2 := by norm_cast; omega
    rw [eq] at hb h
    linarith [hw.1]
  have eq : ((k-1:ℕ):ℝ)+1=k := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  exact ⟨⟨k-1,k,a,(k:ℝ)-a,L,2*L+1/q,by omega,by linarith,by linarith,
    Or.inr ⟨eq.symm,by linarith⟩,hb,ee⟩,rfl,rfl⟩
end
end SlotBound

theorem wsept_integral_bound_at_minimum (q : ℝ) (hq : 0 < q) (hu : q ≤ 1 / 2)
    (k : ℕ) (hk : 2 ≤ k)
    (hmn : ∀ j : ℕ, 2 ≤ j → wsept_staircase_L_k k q ≤ wsept_staircase_L_k j q) :
    ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) →
      ∀ G M : Fin n → Fin m, is_greedy_assignment p G →
        wsept_integral_cost q p G ≤
          (1 + 1 / (2 * q * wsept_staircase_L_k k q)) * wsept_integral_cost q p M := by
  intro m n hm _ p hp G M hg
  let L := wsept_staircase_L_k k q
  have hl := wsept_level_window q hq hu k hk hmn
  obtain ⟨a,ha,hw⟩ := SlotBound.mk_market q hq k hk L hl (SlotBound.eq_level q hq k hk)
  have h := SlotBound.all_prices a hm p hp G M hg
  rw [ha,hw] at h
  rw [SlotBound.cost,SlotBound.cost]
  change _ ≤ (1 + 1 / (2*q*L))*_
  have lp : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hl.1
  field_simp
  have he := mul_le_mul_of_nonneg_left h hq.le
  field_simp at he
  linarith only [he]
