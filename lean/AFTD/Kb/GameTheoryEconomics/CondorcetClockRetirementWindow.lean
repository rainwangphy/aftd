import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockObservation
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetainedParameters
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPowerFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_retirement_window

Topic: social_choice   Node: 1c8430662a8a

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2737, existing retirement argument for condorcet_clock_private_drift in CD2737BTransfer.lean. See state/campaigns/condorcet_four_tools/clock_duration.md and clock_tail.md. This is conditional on the stated hypotheses and supplies no coverage data.

At a positive observation tick the retention is positive. One of its two branches binds and its observed survival and inactivity vectors satisfy the indicated time, retained mass and remaining credit inequalities.
-/

namespace ClockOffer
open ClockEcho Finset
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

def band (Z : ℝ) (x b : Fin 4 → ℝ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 ∧ R^32 = (1-Z)^41 ∧
    ∀ i, 58/100 ≤ x i ∧ x i ≤ 1 ∧ 0 ≤ b i ∧ b i ≤ x i ∧
      x i-b i ≤ cap (1-x i) ∧ x i ≤ 1-Z+Z*b i ∧
      58/100+(21/50)*(269/500)*R/(999/1000-461/1000*R) ≤ x i

def lower (x d : Fin 4 → ℝ) := ClockMean.fee x d + (∏ i, ClockMean.sc (d i))*
    ClockMean.correction (ClockMean.res d x) - 1/50000000

def window (Z w S : ℝ) (i : Bool) (x b : Fin 4 → ℝ) : Prop :=
  0 < Z ∧ Z < 1 ∧ 0 ≤ w ∧ w ≤ 21/50 ∧
  (ClockQuad.β-cut i-w)*floorP ≤ S-delta i ∧
  w*(S-delta i)*(1-Z) ≤ Z*(ClockQuad.β-cut i-w) ∧
  (∀ d, d ≤ b → lower x d ≤ S) ∧ band Z x b

lemma speed (u : ℝ) : ClockReserve.allowed u = cap u := by
  unfold ClockReserve.allowed ClockReserve.cap cap ClockQuad.H
  ring

lemma tick_bound (h : ℝ) (hp : 0 < h) (h1 : h < 1) (k : ℕ)
    (x z : ℕ → Fin 4 → ℝ)
    (l : ∀ j < k, ∀ i, 0 ≤ x j i)
    (u : ∀ j < k, ∀ i, x j i ≤ 1)
    (b : ∀ j < k, ∀ i, 0 ≤ z j i) :
    ClockReserve.fast h x z k*(1-h)^k ≤ 1-(1-h)^k := by
  have hi : ClockReserve.fast h x z k ≤ k*h := by
    have e : (k:ℝ)*h = ∑ _ ∈ range k, h := by simp
    rw [e]
    apply sum_le_sum
    intro j hj
    have a := mem_range.mp hj
    apply mul_le_of_le_one_right hp.le
    apply sub_le_iff_le_add.mpr
    have s : (∏ i,x j i) ≤ 1 := prod_le_one (fun i _ => l j a i) (fun i _ => u j a i)
    exact s.trans (le_add_of_nonneg_right (prod_nonneg (fun i _ => b j a i)))
  have q : 0 ≤ 1-h := sub_nonneg.mpr h1.le
  have e := one_add_mul_le_pow (show -2 ≤ h by linarith) k
  have t : (1+h)*(1-h) ≤ 1 := by nlinarith [sq_nonneg h]
  have t1 := pow_le_one₀ (mul_nonneg (by linarith) q) t (n:=k)
  rw [mul_pow] at t1
  linarith only [mul_le_mul_of_nonneg_right hi (pow_nonneg q k),
    (mul_le_mul_of_nonneg_right e (pow_nonneg q k)).trans t1]

lemma bound_rate {h : ℝ} {k : ℕ} {x z : ℕ → Fin 4 → ℝ} (hp : 0 < h)
    (rate : ∀ j < k, ∀ i, x j i-z j i ≤ ClockReserve.allowed (1-x j i))
    (tick : ∀ j < k, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) (i) (j) (hj : j < k) :
    x j i-h*cap (1-x j i) ≤ x (j+1) i := by
  rw [tick j hj i,← speed]
  linarith only [mul_le_mul_of_nonneg_left (rate j hj i) hp.le]

end
end ClockOffer

open ClockOffer ClockEcho Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

theorem condorcet_clock_retirement_window
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n) (kp : 0 < k)
    (x z : ℕ → Fin 4 → ℝ)
    (start : ∀ i, x 0 i = 1)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let W := ClockReserve.fast h x z n + ∏ i, x n i
    let B := (1-ClockReserve.target)^4
    let p := max ((ClockReserve.target-249/1000*B)/W) ((ClockReserve.target-B)/(W-B))
    let L := ClockReserve.fast h x z k
    let w := p*L
    let Z := 1-(1-h)^k
    0 < p ∧ ∃ i, p*(W-delta i) = ClockQuad.β-cut i ∧ window Z w (W-L) i (x k) (z k) := by
  intro W B p L w Z
  obtain ⟨lw,lf,uf,lower',marks⟩ := condorcet_clock_observation h pos small n k kn
    x z start bounds inactive nextTick
  obtain ⟨pp,wl,wh,inv,br,sat⟩ := condorcet_clock_retained_parameters W L lw lf uf
  change 0 < p at pp
  change 0 ≤ w at wl
  change w ≤ 21/50 at wh
  change p*(W-delta br) = ClockQuad.β-cut br at sat
  change floorP ≤ 1/p at inv
  have h1 : h < 1 := by linarith
  have root := sub_pos.mpr h1
  have zp : 0 < Z := sub_pos.mpr (pow_lt_one₀ root.le (show 1-h < 1 by linarith) kp.ne')
  have zh : Z < 1 := sub_lt_self _ (pow_pos root _)
  have paid : (ClockQuad.β-cut br-w)*(1/p) = W-L-delta br := by
    rw [← sat,show w = p*L from rfl,← mul_sub,one_div,mul_comm _ p⁻¹,← mul_assoc,
      inv_mul_cancel₀ pp.ne',one_mul]
    ring
  have bds (j) (hj : j ≤ k) := bounds j (hj.trans kn)
  have lo (j) (hj : j ≤ k) (i) := (bds j hj i).2.2.1
  have ux (j) (hj : j ≤ k) (i) := (bds j hj i).2.1
  have lx (j) (hj : j ≤ k) (i) : 58/100 ≤ x j i := by
    have m := (bds j hj i).1
    unfold ClockReserve.cap at m
    linarith only [m]
  have tick := fun j (hj : j < k) => nextTick j (hj.trans_le kn)
  have rate := fun j (hj : j < k) i => (bds j hj.le i).2.2.2.2
  refine ⟨pp,br,sat,zp,zh,wl,wh,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left inv (budget br wh).le).trans_eq paid
  · have e := tick_bound h pos h1 k x z (fun j hj i => (lo j hj.le i).trans
        (bds j hj.le i).2.2.2.1) (fun j hj i => ux j hj.le i) (fun j hj i => lo j hj.le i)
    have f : L*(1-Z) ≤ Z := by simpa only [Z,sub_sub_cancel] using e
    have g : w*(1/p) = L := by rw [show w = p*L from rfl]; field_simp
    rw [← paid,mul_comm Z]
    convert mul_le_mul_of_nonneg_left f (budget br wh).le using 1 <;> try rfl
    rw [← g]
    ring
  · intro d db
    exact sub_le_iff_le_add.mpr (lower' d db).2
  · let r := (1-h)^(((32:ℕ):ℝ)⁻¹)
    have rp : 0 ≤ r := Real.rpow_nonneg root.le _
    have rt : r^32 = 1-h := Real.rpow_inv_natCast_pow root.le (by decide : (32:ℕ) ≠ 0)
    have rh : r ≤ 1 := condorcet_clock_power_floor_r_le_one h r pos rp rt
    refine ⟨(r^41)^k,pow_nonneg (pow_nonneg rp _) _,pow_le_one₀ (pow_nonneg rp _)
      (pow_le_one₀ rp rh),?_,?_⟩
    · unfold Z
      rw [sub_sub_cancel,← rt]
      simp only [← pow_mul]
      congr 1
      ring
    · obtain ⟨_,_,c,_,m,_⟩ := marks kp
      intro i
      have u := (bds k le_rfl i).2.2.2.2
      rw [speed] at u
      refine ⟨lx k le_rfl i,ux k le_rfl i,lo k le_rfl i,(bds k le_rfl i).2.2.2.1,
        u,?_,?_⟩
      · have v : c i ≤ z k i := (le_max_left _ _).trans (m i).2.2
        rw [(m i).2.1]
        exact add_le_add_right (mul_le_mul_of_nonneg_left v zp.le) _
      · exact condorcet_clock_power_floor h r k (fun j => x j i) pos small rp rt (start i)
          (fun j hj => ux j hj i) (bound_rate pos rate tick i)
