import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingGain

/-!
# condorcet_clock_waiting_scaled

Topic: social_choice   Node: a0e6e50b2785

Provenance: helper lemma. OP-4157, IN-2737. Helper for condorcet_clock_private_drift via state/campaigns/condorcet_four_tools/clock_duration.md. Experiments 77798, 77801 and 77825.

Keep the forward payment in the scaled suffix bound when the common inactive floor is no higher than .58. Use the scaling in condorcet_clock_spread_suffix with condorcet_clock_waiting_suffix in place of spread_fast. The common scale is one. The product of scales is at most sixteen, so the same error allowance works.
-/

open ClockRace ClockMean ClockBand Finset

theorem condorcet_clock_waiting_scaled
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ)
    (x z : ℕ → Profile) (c : Profile) (d : ℝ)
    (dp : 0 ≤ d) (du : d ≤ 2/5) (cl : ClockRace.floor (x 0) 0 ≤ c 0) (cu : c 0 ≤ L)
    (bounds : ∀ j ≤ n, ∀ i, L ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ ClockRace.floor (x j) i ≤ z j i ∧ c i ≤ z j i)
    (step : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    fee (x 0) c + (∏ i, sc (c i))*(correction (res c (x 0)) +
      ClockWait.extra (res c (x 0))*ClockWait.area (x 0 0) (c 0) d) ≤
      stream h x z n + 1/50000000 := by
  let X := fun j => res c (x j)
  let Z := fun j => res c (z j)
  have l (j) (e : j ≤ n) : low ≤ X j := fun i =>
    scale_lo (bounds j e i).1 ((bounds j e i).2.2.2.2.2.trans (bounds j e i).2.2.2.1)
  have u (j) (e : j ≤ n) : X j ≤ 1 := fun i => scale_hi (bounds j e i).2.1
  have f (j) (e : j < n) : floor (X j) ≤ Z j := by
    intro i
    obtain ⟨la,ua,p,q,r,s⟩ := bounds j e.le i
    by_cases eq : c i / L ≤ 1
    · simpa [floor,X,Z,res,sc,max_eq_left eq] using r
    · have a := (ClockRace.order L (X j i) le_rfl (u j e.le i) (l j e.le i)).1
      have t : inactive (ClockRace.norm L) = L := by norm_num [inactive,ClockRace.norm,state,ClockQuad.shape,ClockQuad.H,L]
      rw [t] at a
      refine a.trans ?_
      change L ≤ z j i / sc (c i)
      rw [le_div_iff₀ (scale_pos _),sc,max_eq_right (le_of_not_ge eq)]
      rwa [mul_div_cancel₀ _ (by norm_num [L])]
  have s0 : sc (c 0) = 1 := by
    unfold sc
    exact max_eq_left ((div_le_one (by norm_num [L])).mpr cu)
  have x0 (j) : X j 0 = x j 0 := by change x j 0/sc (c 0) = _; rw [s0,div_one]
  have z0 (j) : Z j 0 = z j 0 := by change z j 0/sc (c 0) = _; rw [s0,div_one]
  have st : ∀ j < n, X (j+1) = shift h (X j) (Z j) :=
    fun j e => funext fun i => by unfold X Z shift res; rw [step j e i]; ring
  have i0 : ClockRace.floor (X 0) 0 ≤ c 0 := by
    have t : ClockRace.floor (X 0) 0 = ClockRace.floor (x 0) 0 := by
      unfold ClockRace.floor; rw [x0]
    rw [t]; exact cl
  have a := condorcet_clock_waiting_suffix h (c 0) d hp hs cu dp du X Z n l u
    (fun j e i => div_le_div_of_nonneg_right (bounds j e.le i).2.2.2.1 (scale_pos _).le)
    f (fun j e => by rw [z0]; exact (bounds j e.le 0).2.2.2.2.2) st i0
  rw [x0] at a
  let m := ∏ i, sc (c i)
  have mp : 0 < m := prod_pos fun i _ => scale_pos _
  have mu : m ≤ 16 := by
    have b (i : Fin 4) : sc (c i) ≤ 2 := by
      have t := bounds n le_rfl i
      unfold sc L
      exact max_le (by norm_num) (by linarith [t.2.1,t.2.2.2.1,t.2.2.2.2.2])
    calc
      _ ≤ ∏ _ : Fin 4, (2:ℝ) := prod_le_prod (fun _ _ => (scale_pos _).le) (fun i _ => b i)
      _ = 16 := by norm_num
  have prodR (v : Profile) : (∏ i, res c v i) = (∏ i, v i)/m := prod_div_distrib _ _
  have se : stream h X Z n = stream h x z n / m := by
    simp only [stream,X,Z,prodR,add_div,sum_div,sub_div,mul_div_assoc]
  rw [spreadPred,se] at a
  have a := mul_le_mul_of_nonneg_right a mp.le
  rw [add_mul (stream h x z n / m),div_mul_cancel₀ _ mp.ne'] at a
  have eq : (∏ i, X 0 i)*m = ∏ i, x 0 i := by
    unfold X
    rw [prodR,div_mul_cancel₀ _ mp.ne']
  have t := mul_le_mul_of_nonneg_right (box (l 0 (by omega)) (u 0 (by omega))).2 mp.le
  have hm := mul_le_mul_of_nonneg_left mu hp.le
  change (∏ i, x 0 i) - m*R (avg (X 0)) 1 + m*(correction (X 0) + ClockWait.extra (X 0)*ClockWait.area (x 0 0) (c 0) d) ≤ _
  linarith only [a,eq,t,mu,hm,hs]
