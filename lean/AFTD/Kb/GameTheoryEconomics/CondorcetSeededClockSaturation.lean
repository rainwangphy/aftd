import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSaturationBand

/-!
# condorcet_seeded_clock_saturation

Topic: social_choice   Node: c31443f66f5c

Provenance: helper lemma. OP-4157, IN-2587. The independent-clock obstruction test for the fold approach to https://hexagonmath.org/pdf/2611.00898v1. The 28-component floor law mixture in experiment 74479 motivates producing stationary distributions with a prescribed first arrival time. See state/campaigns/condorcet_four_tools/floor_laws.md.

For stationary arrival distributions on (c,t] with a strictly increasing seed of total mass at most e tending to zero, use the lower and upper gate increment inequalities in the statement. The update uses the function U(x)=(1−e)G(x), with G(x)=A x+B(1−(1−x)⁴), A nonnegative and B positive. If r in [0,1] satisfies c times the polynomial G(r)/r and t G′(r) both at most one, with one tight or r zero, then F(t) tends to r. The quotient is extended at zero by the derivative.
-/

open Set Filter Topology
set_option maxHeartbeats 3500000
namespace ClockSaturation
noncomputable section
def P (A B x : ℝ) := A+B*(1+(1-x)+(1-x)^2+(1-x)^3)
def S (A B x : ℝ) := A+4*B*(1-x)^3
def G (A B x : ℝ) := A*x+B*(1-(1-x)^4)

lemma factor (A B x : ℝ) : G A B x = x*P A B x := by
  unfold G P
  ring

lemma antiP {B x y : ℝ} (A : ℝ) (hb : 0 < B) (xy : x < y) (u : y ≤ 1) :
    P A B y < P A B x := by
  have h : 1-y < 1-x := by linarith
  have nn : 0 ≤ 1-y := by linarith
  have a := pow_le_pow_left₀ nn h.le 2
  have b := pow_le_pow_left₀ nn h.le 3
  unfold P
  exact add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) hb) _

lemma antiS {B x y : ℝ} (A : ℝ) (hb : 0 < B) (xy : x < y) (u : y ≤ 1) :
    S A B y < S A B x := by
  have h : 1-y < 1-x := by linarith
  have nn : 0 ≤ 1-y := by linarith
  have z := pow_lt_pow_left₀ h nn (by decide : 3 ≠ 0)
  unfold S
  linarith only [mul_lt_mul_of_pos_left z hb]

lemma tangent (A B x y : ℝ) (bp : 0 ≤ B) (xy : x ≤ y) (h : y ≤ 1) :
    S A B y*(y-x) ≤ G A B y-G A B x := by
  have hx : 0 ≤ 1-x := by linarith
  have hy : 0 ≤ 1-y := by linarith
  have h1 : 0 ≤ B*(y-x)^2*((1-x)^2+2*(1-x)*(1-y)+3*(1-y)^2) := by positivity
  unfold S G
  linarith only [h1]

lemma stable {A B c t : ℝ} (hb : 0 ≤ B) (hc : 0 < c)
    (F H : ℝ → ℝ) (fm : MonotoneOn F (Ioc c t)) (hm : StrictMonoOn H (Ioc c t))
    (ub : ∀ x ∈ Ioc c t, F x ≤ 1)
    (lower : ∀ x ∈ Ioc c t, ∀ y ∈ Ioc c t, x ≤ y →
      H y-H x + x*(G A B (F y)-G A B (F x)) ≤ F y-F x)
    (y) (hy : y ∈ Ioc c t) : y*S A B (F y) ≤ 1 := by
  by_contra! h
  have yp := hc.trans hy.1
  have sp : 0 < S A B (F y) := pos_of_mul_pos_right (by linarith : 0 < y*S A B (F y)) yp.le
  obtain ⟨x,l,xy⟩ := exists_between
    (show max c (1/S A B (F y)) < y from max_lt hy.1 ((div_lt_iff₀ sp).2 h))
  obtain ⟨cx,d⟩ := max_lt_iff.mp l
  have hx : x ∈ Ioc c t := ⟨cx,xy.le.trans hy.2⟩
  have slope := tangent A B _ _ hb (fm hx hy xy.le) (ub y hy)
  have a := mul_le_mul_of_nonneg_right ((div_lt_iff₀ sp).1 d).le
    (sub_nonneg.mpr (fm hx hy xy.le))
  have b := mul_le_mul_of_nonneg_left slope (hc.trans cx).le
  linarith only [a,b,lower x hx y hy xy.le,hm hx hy xy]

lemma small_seed {A B c t r : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hc : 0 < c) (ct : c < t) (hr : 0 < r) (ur : r ≤ 1)
    (cp : c*P A B r < 1) (ts : t*S A B r < 1)
    (F H : ℕ → ℝ → ℝ) (e : ℕ → ℝ) (en : ∀ n, e n ∈ Icc (0:ℝ) 1)
    (ez : Tendsto e atTop (𝓝 0))
    (bd : ∀ n, ∀ x ∈ Ioc c t, F n x ∈ Ioc (0:ℝ) 1)
    (fd : ∀ n, ∀ x ∈ Ioc c t, H n x ∈ Icc (0:ℝ) (e n))
    (fm : ∀ n, MonotoneOn (F n) (Ioc c t))
    (hm : ∀ n, MonotoneOn (H n) (Ioc c t))
    (st : ∀ n, ∀ x ∈ Ioc c t, x*S ((1-e n)*A) ((1-e n)*B) (F n x) ≤ 1)
    (base : ∀ n, ∀ x ∈ Ioc c t, F n x ≤ e n+x*(1-e n)*G A B (F n x))
    (inc : ∀ n, ∀ x ∈ Ioc c t, ∀ y ∈ Ioc c t, x ≤ y →
      F n y - F n x ≤ H n y - H n x + y*
       (G ((1-e n)*A) ((1-e n)*B) (F n y)-G ((1-e n)*A) ((1-e n)*B) (F n x)))
    {z : ℝ} (rz : r < z) : ∀ᶠ n in atTop, F n t < z := by
  have p : 0 < P A B r := by
    have : 0 ≤ 1-r := by linarith
    unfold P
    positivity
  obtain ⟨a,ca,l⟩ := exists_between
    (show c < min t (1/P A B r) from lt_min ct ((lt_div_iff₀ p).mpr cp))
  obtain ⟨at',ap⟩ := lt_min_iff.mp l
  have aa : a ∈ Ioc c t := ⟨ca,at'.le⟩
  have all (x) (hx : x ∈ Icc a t) : x ∈ Ioc c t := ⟨ca.trans_le hx.1,hx.2⟩
  have atp := (lt_div_iff₀ p).mp ap
  let δ := 1-t*S A B r
  have dp : 0 < δ := sub_pos.mpr ts
  have rp := mul_pos hr (sub_pos.mpr atp)
  have ep := div_pos (mul_pos dp (sub_pos.mpr rz)) (by norm_num : (0:ℝ) < 8)
  filter_upwards [ez.eventually (gt_mem_nhds rp),ez.eventually (gt_mem_nhds ep)] with n h k
  have le : 0 ≤ 1-e n := sub_nonneg.mpr (en n).2
  have ab : F n a ≤ r := by
    by_contra! x
    have pa := antiP A hb x (bd n a aa).2
    have ub : (1-e n)*P A B (F n a) ≤ P A B r := by
      have hlow : 0 ≤ 1-F n a := sub_nonneg.mpr (bd n a aa).2
      have pn : 0 ≤ P A B (F n a) := by unfold P; positivity
      linarith only [pa,mul_nonneg (en n).1 pn]
    have v := base n a aa
    rw [factor] at v
    have c1 := mul_le_mul_of_nonneg_left ub (mul_pos (hc.trans ca) (bd n a aa).1).le
    linarith only [v,c1,h,mul_pos (sub_pos.mpr x) (sub_pos.mpr atp)]
  have goal : t*S ((1-e n)*A) ((1-e n)*B) r ≤ 1-δ := by
    have : 0 ≤ 1-r := by linarith
    have sn : 0 ≤ S A B r := by unfold S; positivity
    have v := mul_nonneg (mul_nonneg (hc.trans ct).le (en n).1) sn
    unfold δ S
    unfold S at v
    linarith only [v]
  have out := condorcet_clock_saturation_band ((1-e n)*A) ((1-e n)*B) a t δ r
    (mul_nonneg le ha) (mul_nonneg le hb.le) (hc.trans ca) at'.le dp ur
    (F n) (H n) ((fm n).mono (fun {x} hx => all x hx)) ((hm n).mono (fun {x} hx => all x hx))
    (fun x hx => (bd n x (all x hx)).2) ab (fun x hx => st n x (all x hx)) goal
    (fun x hx y hy hxy => inc n x (all x hx) y (all y hy) hxy)
  by_contra! bad
  linarith only [out,mul_le_mul_of_nonneg_left bad dp.le,k,(fd n a aa).1,(fd n t ⟨ct,le_rfl⟩).2]

end
end ClockSaturation
open ClockSaturation

theorem condorcet_seeded_clock_saturation
    (A B c t r : ℝ) (ha : 0 ≤ A) (hb : 0 < B) (hc : 0 < c) (ct : c < t)
    (hr : r ∈ Set.Icc (0:ℝ) 1)
    (cp : c*(A+B*(1+(1-r)+(1-r)^2+(1-r)^3)) ≤ 1)
    (ts : t*(A+4*B*(1-r)^3) ≤ 1)
    (tight : r = 0 ∨ c*(A+B*(1+(1-r)+(1-r)^2+(1-r)^3)) = 1 ∨ t*(A+4*B*(1-r)^3) = 1)
    (F H : ℕ → ℝ → ℝ) (e : ℕ → ℝ) (en : ∀ n, e n ∈ Set.Icc (0:ℝ) 1)
    (ez : Filter.Tendsto e Filter.atTop (nhds 0))
    (bd : ∀ n, ∀ x ∈ Set.Ioc c t, F n x ∈ Set.Ioc (0:ℝ) 1)
    (fd : ∀ n, ∀ x ∈ Set.Ioc c t, H n x ∈ Set.Icc (0:ℝ) (e n))
    (fm : ∀ n, MonotoneOn (F n) (Set.Ioc c t))
    (hm : ∀ n, StrictMonoOn (H n) (Set.Ioc c t)) :
    let U := fun (n : ℕ) (x : ℝ) => (1-e n)*(A*x+B*(1-(1-x)^4))
    (∀ n, ∀ x ∈ Set.Ioc c t, c*U n (F n x) ≤ F n x ∧ F n x ≤ e n+x*U n (F n x)) →
    (∀ n, ∀ x ∈ Set.Ioc c t, ∀ y ∈ Set.Ioc c t, x ≤ y →
      H n y-H n x + x*(U n (F n y)-U n (F n x)) ≤ F n y-F n x ∧
      F n y-F n x ≤ H n y-H n x + y*(U n (F n y)-U n (F n x))) →
    Filter.Tendsto (fun n => F n t) Filter.atTop (nhds r) := by
  intro U base inc
  change c*P A B r ≤ 1 at cp
  change t*S A B r ≤ 1 at ts
  change r = 0 ∨ c*P A B r = 1 ∨ t*S A B r = 1 at tight
  have h1 (n) (a) : U n a = G ((1-e n)*A) ((1-e n)*B) a := by
    unfold U G
    ring
  have et (n) := sub_nonneg.mpr (en n).2
  have st (n) (y) (hy : y ∈ Ioc c t) : y*S ((1-e n)*A) ((1-e n)*B) (F n y) ≤ 1 := by
    refine ClockSaturation.stable (mul_nonneg (et n) hb.le) hc (F n) (H n) (fm n) (hm n)
      (fun z hz => (bd n z hz).2) ?_ y hy
    intro x hx z hz l
    rw [←h1,←h1]
    exact (inc n x hx z hz l).1
  have ht : t ∈ Ioc c t := ⟨ct,le_rfl⟩
  have tp := hc.trans ct
  have lb (n) : (1-e n)*(c*P A B (F n t)) ≤ 1 ∧ (1-e n)*(t*S A B (F n t)) ≤ 1 := by
    constructor
    · have l : c*((1-e n)*G A B (F n t)) ≤ F n t := (base n t ht).1
      rw [factor] at l
      apply le_of_mul_le_mul_left _ (bd n t ht).1
      linarith only [l]
    · have l := st n t ht
      unfold S at l ⊢
      linarith only [l]
  have below (z : ℝ) (zr : z < r) : ∀ᶠ n in atTop, z < F n t := by
    have trivial' : z < 0 → ∀ᶠ n in atTop, z < F n t :=
      fun h => Eventually.of_forall fun n => h.trans (bd n t ht).1
    have evt (x : ℝ) (u : 1 < x) : ∀ᶠ n in atTop, 1 < (1-e n)*x := by
      have lim : Tendsto (fun n => (1-e n)*x) atTop (𝓝 x) := by
        simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub ez).mul_const x
      exact lim.eventually (lt_mem_nhds u)
    rcases tight with h|h|h
    · exact trivial' (zr.trans_eq h)
    · have u : 1 < c*P A B z := h ▸ (mul_lt_mul_of_pos_left (antiP A hb zr hr.2) hc)
      filter_upwards [evt _ u] with n hn
      by_contra! e'
      have cmp : P A B z ≤ P A B (F n t) := by
        rcases e'.eq_or_lt with le|le
        · rw [le]
        exact (antiP A hb le (zr.trans_le hr.2).le).le
      exact (not_le.mpr hn) ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left cmp hc.le) (et n)).trans (lb n).1)
    · have u : 1 < t*S A B z := h ▸ (mul_lt_mul_of_pos_left (antiS A hb zr hr.2) tp)
      filter_upwards [evt _ u] with n hn
      by_contra! e'
      have cmp : S A B z ≤ S A B (F n t) := by
        rcases e'.eq_or_lt with le|le
        · rw [le]
        exact (antiS A hb le (zr.trans_le hr.2).le).le
      exact (not_le.mpr hn) ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left cmp tp.le) (et n)).trans (lb n).2)
  refine tendsto_order.2 ⟨below,?_⟩
  intro z rz
  by_cases zu : 1 < z
  · exact Eventually.of_forall fun n => (bd n t ht).2.trans_lt zu
  obtain ⟨x,rx,xz⟩ := exists_between rz
  have ux := xz.le.trans (le_of_not_gt zu)
  have p := lt_of_lt_of_le (mul_lt_mul_of_pos_left (antiP A hb rx ux) hc) cp
  have s := lt_of_lt_of_le (mul_lt_mul_of_pos_left (antiS A hb rx ux) tp) ts
  refine small_seed ha hb hc ct (hr.1.trans_lt rx) ux p s F H e en ez bd fd fm
      (fun n => (hm n).monotoneOn) st ?_ ?_ xz
  · intro n y hy
    rw [mul_assoc y]
    exact (base n y hy).2
  · intro n u hu v hv le
    rw [←h1,←h1]
    exact (inc n u hu v hv le).2
