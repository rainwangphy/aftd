import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawExcess
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawGrid
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_rank_fixed_redraw_obstruction

Topic: social_choice   Node: 251ec98931b1

Provenance: original. Related work: OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/fixed_redraw.md.

Let n be a natural number and h and ρ real numbers with 0<h, n h=1, h≤1/100000000, 0≤ρ and ρ≤85/1000. Let A, B, C, D be any four conditional rank profiles of type RankHigh.Profile. Use the existing saturation relation RankHigh.Saturates n h for each transition from an input profile to a pure output. Assume A satisfies this relation for input RankHigh.start h, the maximum of two private uniforms and the shared maximum of two uniforms. From each pure output Y form its mixture RankCooling.mix h ρ Y with an independent uniform, then take the pointwise fourth power with RankHigh.power to represent four independent copies conditional on the shared maximum. Assume B satisfies the same saturation relation for the fourth power of the mixture of A, C for the fourth power of the mixture of B, and D for the fourth power of the mixture of C. Apply the mixture once more to D. The cutoff price RankHigh.joint n h of this mixed final profile is the probability that both shared ranks and two conditionally independent mixed outputs are strictly below floor(660n/1000), plus the uniform mass at or above that cutoff. Then one minus ρ times this price, meaning (1−ρ) multiplied by RankHigh.joint n h (RankCooling.mix h ρ D), plus ρ/3, is strictly less than 1/2.
-/

open Finset RankHigh
set_option maxHeartbeats 3800000
set_option maxRecDepth 4500
namespace RankCold
noncomputable section
def lowSum (T : RankHigh.Table) (j : ℕ) := RankHigh.r (RankHigh.tail (fun i => (T i).l) j)*RankHigh.r 99999
def uppSum (T : RankHigh.Table) (j : ℕ) := RankHigh.r (RankHigh.tail (fun i => (T i).u) j)*RankHigh.r 100001
lemma under_sum {n : ℕ} {h : ℝ} (hh : 0<h) (full : (n:ℝ)*h=1)
    (hs : h ≤ 1/100000000) (T : RankHigh.Table) (j : ℕ) (hi : j ≤ 1000) (p : ℕ → ℝ)
    (rates : ∀ k, j ≤ k → k < 1000 → ∀ i ∈ Ico (RankHigh.cut n k) (RankHigh.cut n (k+1)),
      RankHigh.r (T k).l*h ≤ p i) :
    lowSum T j ≤ ∑ i ∈ Ico (RankHigh.cut n j) n, p i := by
  induction hi using Nat.decreasingInduction with
  | self => simp [RankHigh.cut_full,lowSum,RankHigh.tail,acc,RankHigh.r]
  | of_succ j hj ih =>
    have jm := RankHigh.cut_mono n hj
    rw [RankHigh.cut_full] at jm
    rw [← sum_Ico_consecutive _ (RankHigh.cut_mono n (Nat.le_succ j)) jm]
    have a := sum_le_sum (rates j le_rfl hj)
    rw [sum_const,nsmul_eq_mul] at a
    have b := ih fun k l u => rates k (by omega) u
    have c := mul_le_mul_of_nonneg_left (RankHigh.piece n j h hh full hs).1 (RankHigh.nn (T j).l)
    unfold lowSum at *
    rw [RankHigh.add_tail _ hj]
    linarith only [a,b,c]

lemma over_sum {n : ℕ} {h : ℝ} (hh : 0<h) (full : (n:ℝ)*h=1)
    (hs : h ≤ 1/100000000) (T : RankHigh.Table) (j : ℕ) (hi : j ≤ 1000) (p : ℕ → ℝ)
    (rates : ∀ k, j ≤ k → k < 1000 → ∀ i ∈ Ico (RankHigh.cut n k) (RankHigh.cut n (k+1)),
      p i ≤ RankHigh.r (T k).u*h) :
    (∑ i ∈ Ico (RankHigh.cut n j) n, p i) ≤ uppSum T j := by
  induction hi using Nat.decreasingInduction with
  | self => simp [RankHigh.cut_full,uppSum,RankHigh.tail,acc,RankHigh.r]
  | of_succ j hj ih =>
    have jm := RankHigh.cut_mono n hj
    rw [RankHigh.cut_full] at jm
    rw [← sum_Ico_consecutive _ (RankHigh.cut_mono n (Nat.le_succ j)) jm]
    have a := sum_le_sum (rates j le_rfl hj)
    rw [sum_const,nsmul_eq_mul] at a
    have b := ih fun k l u => rates k (by omega) u
    have c := mul_le_mul_of_nonneg_left (RankHigh.piece n j h hh full hs).2 (RankHigh.nn (T j).u)
    unfold uppSum at *
    rw [RankHigh.add_tail _ hj]
    linarith only [a,b,c]

variable {n i j l u : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile} {R : Grid} {T : RankHigh.Table}
lemma tail_eq (fin : ∀ x < n, Y x n=1) {i x : ℕ} (inn : i ≤ n) (xn : x<n) :
    ∑ k ∈ Ico i n, RankHigh.delta Y x k = 1-Y x i := by
  rw [sum_Ico_eq_sub _ inn]
  unfold RankHigh.delta
  rw [sum_range_sub (Y x),sum_range_sub (Y x),fin x xn]
  ring

lemma same_high (after : Changed n h Y T) (fin : ∀ x < n, Y x n=1)
    {j i x : ℕ} (lo : 660 ≤ j) (hi : j<1000) (ii : RankHigh.cut n j ≤ i) (inn : i<n) (xi : x ≤ i) :
    Y x (i+1) = Y 0 (i+1) := by
  have xn := xi.trans_lt inn
  have yn : 0 < n := by omega
  have su : (∑ k ∈ Ico (i+1) n, RankHigh.delta Y x k) =
      ∑ k ∈ Ico (i+1) n, RankHigh.delta Y 0 k := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨a,b⟩ := mem_Ico.mp hk
    obtain ⟨z,u,v,p⟩ := RankHigh.inside hi.le (ii.trans (by omega : i ≤ k)) b
    obtain ⟨s,g,row,_⟩ := after z (lo.trans u) v k p
    rw [row.1 x (by omega),row.1 0 (by omega)]
  rw [tail_eq fin inn xn,tail_eq fin inn yn] at su
  linarith only [su]

lemma window (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (fin : ∀ x < n, Y x n=1) (mono : ∀ x < n, ∀ z < n, 0 ≤ RankHigh.delta Y x z) (after : Changed n h Y T)
    {i j : ℕ} (lo : 660 ≤ j) (hi : j < 1000) (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1))) :
    1-uppSum T j ≤ Y 0 (i+1) ∧ Y 0 (i+1) ≤ 1-lowSum T (j+1) := by
  obtain ⟨inn,l,_⟩ := RankHigh.index_bounds hh full hs lo hi p
  have yn : 0 < n := by omega
  have band (k : ℕ) (lk : j ≤ k) (hk : k < 1000) (z : ℕ)
      (e : z ∈ Ico (RankHigh.cut n k) (RankHigh.cut n (k+1))) :
      RankHigh.r (T k).l*h ≤ RankHigh.delta Y 0 z ∧ RankHigh.delta Y 0 z ≤ RankHigh.r (T k).u*h := by
    have t := lo.trans lk
    have m := (RankHigh.index_bounds hh full hs t hk e).2.1
    have u : 0 < z := by
      by_contra! v
      have r0 : 0 < RankHigh.left k := by unfold RankHigh.left;omega
      have a : 0 < RankHigh.r (RankHigh.left k) := by unfold RankHigh.r;positivity
      simp [RankHigh.point,show z=0 by omega] at m
      exact a.not_ge m
    obtain ⟨s,g,row,a,b,_⟩ := after k t hk z e
    rw [row.1 0 u,mul_comm h]
    exact ⟨mul_le_mul_of_nonneg_right a hh.le,mul_le_mul_of_nonneg_right b hh.le⟩
  have up := over_sum hh full hs T j hi.le (RankHigh.delta Y 0)
    (fun k lk hk z e => (band k lk hk z e).2)
  have dn := under_sum hh full hs T (j+1) hi (RankHigh.delta Y 0)
    (fun k lk hk z e => (band k (by omega) hk z e).1)
  have sub (a b : ℕ) (ab : a ≤ b) :
      (∑ k ∈ Ico b n, RankHigh.delta Y 0 k) ≤ ∑ k ∈ Ico a n, RankHigh.delta Y 0 k :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ab le_rfl)
      fun k hk _ => mono 0 yn k (mem_Ico.mp hk).2
  have g := sub (RankHigh.cut n j) (i+1) (le_trans (mem_Ico.mp p).1 (Nat.le_succ i))
  have z := sub (i+1) (RankHigh.cut n (j+1)) (mem_Ico.mp p).2
  rw [tail_eq fin inn yn] at g z
  constructor <;> linarith only [up,dn,g,z]

end
end RankCold

open Finset RankHigh
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500
namespace RankCold
noncomputable section
variable {n i j l u : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile} {R : Grid}

lemma bot_le (b : ℕ) (y : ℝ) (pos : 0 ≤ y) (lb : 1-RankHigh.r b*RankHigh.r 100001 ≤ y) :
    RankHigh.r (RankHigh.K-(b*100001/RankHigh.K+1)) ≤ y := by
  rcases le_total (b*100001/RankHigh.K+1) RankHigh.K with e|e
  · have a := nat_high (b*100001) RankHigh.K (by decide)
    unfold RankHigh.r
    rw [Nat.cast_sub e,Nat.cast_add,Nat.cast_one]
    unfold RankHigh.r at lb
    unfold RankHigh.K at a ⊢
    push_cast at a ⊢
    linarith only [a,lb]
  rw [Nat.sub_eq_zero_of_le e]
  simpa [RankHigh.r] using pos

lemma le_top (b : ℕ) (y : ℝ) (ub : y ≤ 1-RankHigh.r b*RankHigh.r 99999) :
    y ≤ RankHigh.r (RankHigh.K-b*99999/RankHigh.K) := by
  have a := nat_low (b*99999) RankHigh.K
  have d : (RankHigh.K:ℝ) ≤ ↑(RankHigh.K-b*99999/RankHigh.K)+(↑(b*99999/RankHigh.K):ℝ) := by
    exact_mod_cast (show RankHigh.K ≤ (RankHigh.K-b*99999/RankHigh.K)+b*99999/RankHigh.K by omega)
  unfold RankHigh.r at ub ⊢
  unfold RankHigh.K at a d ⊢
  push_cast at a d
  linarith only [a,d,ub]

lemma monotone (hh : 0<h) (rate : Rate l u ρ) (sat : RankHigh.Saturates n h A Y) :
    ∀ x<n, ∀ z<n, 0 ≤ RankHigh.delta (RankCooling.mix h ρ Y) x z := by
  intro x xn z zn
  rw [RankCooling.diff_mix]
  exact add_nonneg (mul_nonneg rate.nn hh.le)
    (mul_nonneg (sub_nonneg.mpr rate.up) (sat.mono x xn z zn))

lemma edges (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (sat : RankHigh.Saturates n h A Y)
    (after : Changed n h (RankCooling.mix h ρ Y) (post l u R))
    (lo : 660 ≤ j) (hi : j<1000) (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1))) :
    RankHigh.r (bot l u R j) ≤ RankCooling.mix h ρ Y 0 (i+1) ∧
    RankCooling.mix h ρ Y 0 (i+1) ≤ RankHigh.r (topB l u R j) := by
  have inn := (RankHigh.index_bounds hh full hs lo hi p).1
  have pos := RankCooling.pos_mix hh rate.nn rate.up sat 0 (i+1) (by omega) inn
  obtain ⟨a,b⟩ := window hh full hs (RankCooling.full_mix sat full) (monotone hh rate sat) after lo hi p
  exact ⟨bot_le (hiT l u R j) _ pos a, le_top (loT l u R (j+1)) _ b⟩

lemma inc_low (p a z : ℕ) (e : z ≤ a) :
    RankHigh.r (p*RankHigh.f a (a-z)/RankHigh.K^3) ≤ RankHigh.r p*RankHigh.cub (RankHigh.r a) (RankHigh.r a-RankHigh.r z) := by
  have d := nat_low (p*RankHigh.f a (a-z)) (RankHigh.K^3)
  unfold RankHigh.f at d ⊢
  unfold RankHigh.K at d ⊢
  unfold RankHigh.r RankHigh.cub
  push_cast [Nat.cast_sub e] at d
  linarith only [d]

lemma inc_up (p a z : ℕ) (e : z ≤ a) :
    RankHigh.r p*RankHigh.cub (RankHigh.r a) (RankHigh.r a-RankHigh.r z) ≤ RankHigh.r (p*RankHigh.f a (a-z)/RankHigh.K^3+1) := by
  have d := nat_high (p*RankHigh.f a (a-z)) (RankHigh.K^3) (by decide)
  unfold RankHigh.f at d ⊢
  unfold RankHigh.K at d ⊢
  unfold RankHigh.r RankHigh.cub
  push_cast [Nat.cast_sub e] at d ⊢
  linarith only [d]

lemma shift_le (p : ℕ) : RankHigh.r p/100000000 ≤ RankHigh.r (p/RankHigh.K+1) := by
  have a := nat_high p RankHigh.K (by decide)
  unfold RankHigh.r RankHigh.K at *
  push_cast at a ⊢
  linarith only [a]

lemma amplified {s g y : ℝ}
    (hs : h ≤ 1/100000000) (hh : 0<h)
    (ls : RankHigh.r (post l u R j).l ≤ s) (su : s ≤ RankHigh.r (post l u R j).u)
    (bg : RankHigh.r (post l u R j).g ≤ g) (gb : g ≤ RankHigh.r (post l u R j).G)
    (cert : Good l u R j) (ay : RankHigh.r (bot l u R j) ≤ y) (yc : y ≤ RankHigh.r (topB l u R j)) :
    RankHigh.r (advance l u R j).box.l ≤ s*RankHigh.cub y (y-h*s) ∧
    s*RankHigh.cub y (y-h*s) ≤ RankHigh.r (advance l u R j).box.u ∧
    RankHigh.r (advance l u R j).box.g ≤ g*RankHigh.cub y (y-g) ∧
    g*RankHigh.cub y (y-g) ≤ RankHigh.r (advance l u R j).box.G := by
  obtain ⟨_,sm,bm,bc,_⟩ := cert
  have lt (x y : ℕ) (e : x ≤ y) : RankHigh.r x ≤ RankHigh.r y :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by norm_num)
  have y0 := (RankHigh.nn _).trans ay
  have s0 := (RankHigh.nn _).trans ls
  have g0 := (RankHigh.nn _).trans bg
  have l0 := RankHigh.nn (bot l u R j)
  have l1 := sub_nonneg.mpr (lt _ _ sm)
  have l2 := sub_nonneg.mpr (lt _ _ bm)
  have v : h*s ≤ RankHigh.r (off l u R j) := le_trans (mul_le_mul hs su s0 (by norm_num))
    (by have z := shift_le (post l u R j).u;unfold off;linarith only [z])
  have l3 := sub_le_sub ay v
  have l4 := sub_le_sub ay gb
  have u1 : y-h*s ≤ RankHigh.r (topB l u R j) := le_trans (sub_le_self _ (mul_nonneg hh.le s0)) yc
  have u2 := sub_le_sub yc bg
  have up : RankHigh.r (post l u R j).u*RankHigh.cub (RankHigh.r (topB l u R j)) (RankHigh.r (topB l u R j)) ≤
      RankHigh.r (advance l u R j).box.u := by
    have z := inc_up (post l u R j).u (topB l u R j) 0 (Nat.zero_le _)
    rw [Nat.sub_zero,show RankHigh.r 0=0 by norm_num [RankHigh.r],sub_zero] at z
    exact z
  exact ⟨(inc_low _ _ _ sm).trans (mul_le_mul ls (RankHigh.mono_cub l0 l1 ay l3) (RankHigh.cub_pos l0 l1) s0),
    (mul_le_mul su (RankHigh.mono_cub y0 (l1.trans l3) yc u1) (RankHigh.cub_pos y0 (l1.trans l3)) (RankHigh.nn _)).trans up,
    (inc_low _ _ _ bm).trans (mul_le_mul bg (RankHigh.mono_cub l0 l2 ay l4) (RankHigh.cub_pos l0 l2) g0),
    (mul_le_mul gb (RankHigh.mono_cub y0 (l2.trans l4) yc u2) (RankHigh.cub_pos y0 (l2.trans l4)) (RankHigh.nn _)).trans (inc_up _ _ _ bc)⟩
end
end RankCold

open Finset RankHigh
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace RankCold
noncomputable section
variable {n i j k l u : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile} {R : Grid}

lemma tangent_low (t v c l : ℕ) (tk : t ≤ RankHigh.K) :
    RankHigh.r (l*tangent t v c/(1000*RankHigh.K^3)) ≤
    RankHigh.r l * max 0 (108/25*(RankHigh.r t-RankHigh.r v^2*RankHigh.r c)-216/125*(1-RankHigh.r t^2)) := by
  by_cases h : tangent t v c = 0
  · rw [h,mul_zero,Nat.zero_div,show RankHigh.r 0=0 by norm_num [RankHigh.r]]
    exact mul_nonneg (RankHigh.nn l) (le_max_left _ _)
  have hp := Nat.pos_of_ne_zero h
  unfold tangent at hp
  have a := Nat.lt_of_sub_pos hp
  have b : v^2*c ≤ t*RankHigh.K^2 := by
    by_contra! g
    simp only [Nat.sub_eq_zero_of_le g.le,mul_zero,not_lt_zero] at a
  have d := nat_low (l*tangent t v c) (1000*RankHigh.K^3)
  have e := Nat.pow_le_pow_left tk 2
  unfold tangent at d ⊢
  rw [Nat.cast_mul (α:=ℝ) l, Nat.cast_sub a.le, Nat.cast_mul (α:=ℝ) 4320,Nat.cast_sub b,
    Nat.cast_mul (α:=ℝ) (1728*RankHigh.K),Nat.cast_sub e] at d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (RankHigh.nn _))
  unfold RankHigh.r RankHigh.K at *
  push_cast at d
  linarith only [d]

lemma tangent_estimate (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (sat : RankHigh.Saturates n h A Y)
    (lo : 660 ≤ j) (hi : j<1000) (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1)))
    (cap : ∀ x ≤ i, RankCooling.mix h ρ Y x (i+1) ≤ RankHigh.r (topB l u R j)) :
    RankHigh.r (advance l u R j).fee ≤
      RankCooling.extra n i h (RankHigh.power (RankCooling.mix h ρ Y)) (fun _ => 1) := by
  obtain ⟨inn,ti,iv⟩ := RankHigh.index_bounds hh full hs lo hi p
  have low := RankCooling.low_total hh full rate.nn rate.up sat inn cap
  have c := RankHigh.nn (topB l u R j)
  have u1 := ti.trans (by rw [RankHigh.point_step];linarith only [hh] :
    RankHigh.point h i ≤ RankHigh.point h (i+1))
  rw [← RankHigh.point_step] at iv
  have nonneg : 0 ≤ RankCooling.extra n i h (RankHigh.power (RankCooling.mix h ρ Y)) (fun _ => 1) := by
    simp only [RankCooling.extra, RankCooling.weightedTail, RankHigh.delta, RankHigh.power]
    refine sum_nonneg fun x hx => mul_nonneg (RankHigh.prob_pos hh x).le
      (mul_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr ?_) hh.le))
    exact pow_le_pow_left₀ (RankCooling.pos_mix hh rate.nn rate.up sat _ _ (mem_Ico.mp hx).2 inn.le)
      (RankCooling.monotone_mix hh rate.nn rate.up sat x (mem_Ico.mp hx).2 i (i+1) (Nat.le_succ _) inn) 4
  have tk : RankHigh.left j ≤ RankHigh.K := by unfold RankHigh.left RankHigh.K; omega
  refine (tangent_low _ (RankHigh.right j) (topB l u R j) l tk).trans
    ((mul_le_mul_of_nonneg_right rate.low (le_max_left _ _)).trans ?_)
  rw [mul_max_of_nonneg _ _ rate.nn,mul_zero]
  refine max_le nonneg (le_trans (mul_le_mul_of_nonneg_left ?_ rate.nn) low)
  linarith only [ti, pow_le_pow_left₀ (RankHigh.nn _) u1 2,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (RankHigh.point_nn hh _) iv 2) c]

lemma carry_up (p a b : ℕ) (e : b ≤ a) :
    RankHigh.r p*(4*(RankHigh.r a-RankHigh.r b)^3) ≤ RankHigh.r (p*(4*(a-b)^3)/RankHigh.K^3+1) := by
  have c := nat_high (p*(4*(a-b)^3)) (RankHigh.K^3) (by decide)
  unfold RankHigh.r RankHigh.K at *
  push_cast [Nat.cast_sub e] at c ⊢
  linarith only [c]

lemma prod_up (p a b : ℕ) (e : b ≤ a) :
    RankHigh.r p*(4*(RankHigh.r a-RankHigh.r b)^3) ≤ RankHigh.r (carry p (4*(a-b)^3)) := by
  unfold carry
  split_ifs with h
  · simp [h,RankHigh.r]
  exact carry_up _ _ _ e

lemma coeff_up (l b : ℕ) (lk : l ≤ RankHigh.K) (t s g e : ℕ) (hD : RankHigh.K^3 ≤ widthE t s g e) :
    RankHigh.r b*(1-RankHigh.r l) ≤ RankHigh.r (b*(RankHigh.K-l)*RankHigh.K^2/widthE t s g e+1)*(RankHigh.wt (RankHigh.r t) (RankHigh.r s) (RankHigh.r g)+RankHigh.r e) := by
  have a := nat_high (b*(RankHigh.K-l)*RankHigh.K^2) (widthE t s g e) (lt_of_lt_of_le (by decide : 0<RankHigh.K^3) hD)
  unfold widthE RankHigh.width at a ⊢
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub lk] at a
  unfold RankHigh.r RankHigh.wt RankHigh.K at *
  push_cast at a ⊢
  linarith only [a]

lemma carry_bound (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (before : highBox n h A R) (table : RankHigh.Bit (Good l u R) 340=true)
    (lo : 660 ≤ j) (hi : j<1000) (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1))) (b : ℕ) :
    (1-ρ)/RankCooling.density n h A i*RankHigh.r b ≤ RankHigh.r (b*(RankHigh.K-l)*RankHigh.K^2/minD R j+1) := by
  have big := density_high hh full hs before table lo hi p
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (zero_lt_one.trans_le big)).mpr
  rw [mul_comm (1-ρ)]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left rate.low 1) (RankHigh.nn b)).trans
    ((coeff_up l b (rate.lu.trans rate.uk) (RankHigh.left j) (R j).box.l (R j).box.g (R j).fee
       (RankHigh.rows table j lo hi).1).trans
      (mul_le_mul_of_nonneg_left (density_low hh full hs before lo hi p) (RankHigh.nn _)))

lemma transfer (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (before : highBox n h A R) (table : RankHigh.Bit (Good l u R) 340=true)
    (lo : 660 ≤ j) (hi : j<1000) (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1)))
    (jk : j ≤ k) (kl : k<1000) :
    4*(RankHigh.r (topB l u R k)-RankHigh.r (post l u R k).g)^3*
      (ρ+(1-ρ)/RankCooling.density n h A i*dot (R j) (R k)) ≤
    dot (advance l u R j) (advance l u R k) := by
  obtain ⟨_,_,_,bc,_,_,zero⟩ := RankHigh.rows table k (lo.trans jk) kl
  have nn1 := sub_nonneg.mpr (show RankHigh.r (post l u R k).g ≤ RankHigh.r (topB l u R k) from
    div_le_div_of_nonneg_right (Nat.cast_le.mpr bc) (by norm_num))
  have zn : 0 ≤ 4*(RankHigh.r (topB l u R k)-RankHigh.r (post l u R k).g)^3 := by positivity
  have w := density_high hh full hs before table lo hi p
  have nz := div_nonneg (sub_nonneg.mpr rate.up) (zero_le_one.trans w)
  have m : ρ*(4*(RankHigh.r (topB l u R k)-RankHigh.r (post l u R k).g)^3) ≤
      RankHigh.r (advance l u R j).a * RankHigh.r (advance l u R k).u := by
    rw [show RankHigh.r (advance l u R j).a=1 by change RankHigh.r RankHigh.K=1; norm_num [RankHigh.r,RankHigh.K], one_mul]
    exact (mul_le_mul_of_nonneg_right rate.high zn).trans (carry_up _ _ _ bc)
  have g (x y : ℕ) := mul_le_mul (carry_bound hh full hs rate before table lo hi p x)
    (prod_up y _ _ bc) (mul_nonneg (RankHigh.nn _) zn) (RankHigh.nn _)
  have a := g (R j).a (R k).u
  have b := g (R j).b (R k).v
  change _ ≤ RankHigh.r (advance l u R j).b*RankHigh.r (advance l u R k).v at a
  change _ ≤ RankHigh.r (advance l u R j).c*RankHigh.r (advance l u R k).w at b
  unfold dot
  rw [zero,show RankHigh.r 0=0 by norm_num [RankHigh.r]]
  linarith only [a,b,m]
end
end RankCold

open Finset RankHigh
set_option maxHeartbeats 5000000
set_option maxRecDepth 5400
namespace RankCold
noncomputable section
variable {n i j k l u : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile} {R : Grid}

lemma future (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (sat : RankHigh.Saturates n h A Y)
    (before : highBox n h A R) (table : RankHigh.Bit (Good l u R) 340=true)
    (after : Changed n h (RankCooling.mix h ρ Y) (post l u R))
    (lo : 660 ≤ j) (hi : j<1000) (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1)))
    (jk : j ≤ k) (kl : k<1000) {x : ℕ} (xp : x ∈ Ico (RankHigh.cut n k) (RankHigh.cut n (k+1))) (ix : i<x) :
    RankHigh.delta (RankHigh.power (RankCooling.mix h ρ Y)) x i/h ≤ dot (advance l u R j) (advance l u R k) := by
  have xn := (RankHigh.index_bounds hh full hs (lo.trans jk) kl xp).1
  have inn := ix.trans xn
  have big := density_high hh full hs before table lo hi p
  obtain ⟨_,_,_,_,_,_,_,_,ex⟩ := before j lo hi i p
  let Z := RankCooling.mix h ρ Y
  have upper : Z x x ≤ RankHigh.r (topB l u R k)-RankHigh.r (post l u R k).g := by
    obtain ⟨s,g,sh,_,_,bg,_⟩ := after k (lo.trans jk) kl x xp
    have q := same_high after (RankCooling.full_mix sat full) (lo.trans jk) kl (mem_Ico.mp xp).1 xn (le_refl x)
    have z := (edges hh full hs rate sat after (lo.trans jk) kl xp).2
    have a := sh.2
    unfold RankHigh.delta at a
    unfold Z
    linarith only [z,q,bg,a]
  have pos : 0 ≤ Z x i := RankCooling.pos_mix hh rate.nn rate.up sat x i xn inn.le
  have mon : Z x i ≤ Z x (i+1) := RankCooling.monotone_mix hh rate.nn rate.up sat _ xn _ _ (Nat.le_succ i) inn
  have x1 : Z x (i+1) ≤ Z x x := RankCooling.monotone_mix hh rate.nn rate.up sat _ xn _ _ ix xn.le
  have a := (RankCooling.chord (Z x i) (Z x (i+1)) pos mon).2
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos.trans mon) (x1.trans upper) 3)
    (by norm_num : (0:ℝ) ≤ 4)
  have e := mul_le_mul_of_nonneg_right g (sub_nonneg.mpr mon)
  refine le_trans ?_ (transfer hh full hs rate before table lo hi p jk kl)
  have t := (div_le_div_of_nonneg_right (a.trans e) hh.le)
  rw [mul_div_assoc] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (le_trans
    (mul_nonneg (by norm_num) (pow_nonneg (pos.trans mon) 3)) g))
  have copy := RankCooling.copy (ρ:=ρ) hh inn sat big x xn
  change RankHigh.delta Z x i/h ≤ _
  unfold Z
  rw [copy]
  have denp := zero_lt_one.trans_le big
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (ex k jk kl x xp ix) (div_nonneg (sub_nonneg.mpr rate.up) denp.le)))
  field_simp
  <;> ring

lemma step (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (sat : RankHigh.Saturates n h A Y)
    (before : highBox n h A R) (table : RankHigh.Bit (Good l u R) 340=true) :
    highBox n h (RankHigh.power (RankCooling.mix h ρ Y)) (advance l u R) := by
  have after := scale_row hh full hs rate before sat table
  intro j lo hi i p
  have inn := (RankHigh.index_bounds hh full hs lo hi p).1
  obtain ⟨s,g,sh,ls,su,bg,gb⟩ := after j lo hi i p
  have same (x : ℕ) (xi : x ≤ i) := same_high after (RankCooling.full_mix sat full)
    lo hi (mem_Ico.mp p).1 inn xi
  obtain ⟨ay,yc⟩ := edges hh full hs rate sat after lo hi p
  obtain ⟨a,b,c,d⟩ := amplified hs hh ls su bg gb (RankHigh.rows table j lo hi) ay yc
  refine ⟨_,_,RankCooling.amplify hh sh same,a,b,c,d,?_,?_⟩
  · exact tangent_estimate hh full hs rate sat lo hi p (fun x xi => (same x xi).le.trans yc)
  exact fun k jk kl x xp ix => future hh full hs rate sat before table after lo hi p jk kl xp ix

lemma last (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (sat : RankHigh.Saturates n h A Y)
    (before : highBox n h A R) (table : RankHigh.Bit (Last l u R) 340=true)
    (x : ℕ) (xl : x < RankHigh.cut n 660) :
    RankCooling.mix h ρ Y x (RankHigh.cut n 660) ≤ RankHigh.r (endpoint l u R) := by
  have tn := RankHigh.cut_mono n (show 660 ≤ 1000 by decide)
  rw [RankHigh.cut_full] at tn
  have xn := xl.trans_le tn
  have claim (j : ℕ) (lo : 660 ≤ j) (hi : j<1000) (i : ℕ)
      (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1))) :
      RankHigh.r (post l u R j).l * h ≤ RankHigh.delta (RankCooling.mix h ρ Y) x i := by
    obtain ⟨inn,_,v⟩ := RankHigh.index_bounds hh full hs lo hi p
    obtain ⟨s,g,row,ls,su,bg,gb,ec,ex⟩ := before j lo hi i p
    have ce := high_cost hh full hs lo hi p ex
    have lpos : 0 < (R j).box.l := RankHigh.rows table j lo hi
    have l0 : 0 < RankHigh.r (R j).box.l := by unfold RankHigh.r; positivity
    have ip := xl.trans_le ((RankHigh.cut_mono n lo).trans (mem_Ico.mp p).1)
    have a := sat.keep i inn x xn
    have eq : RankHigh.mass n h A i = h*RankCooling.density n h A i := by
      unfold RankCooling.density; field_simp
    rw [row.1 x ip,eq] at a
    have e : RankHigh.r (raw R j).l ≤ RankHigh.r (R j).box.l ∧
        RankHigh.r (raw R j).l*(RankHigh.wt (RankHigh.r (RankHigh.right j)) (RankHigh.r (R j).box.l) (RankHigh.r (R j).box.G)+RankHigh.r (upperFee R j))
          ≤ RankHigh.r (R j).box.l := floor_rate _ _ _ _ _
    have den1 := lower_ratio (RankHigh.nn _) l0 (RankHigh.nn _) (RankHigh.point_nn hh i) hh v ls ((RankHigh.nn _).trans bg) gb
      ((RankHigh.nn _).trans ec) ce e.2
    rw [← RankCooling.actual_density hh inn row] at den1
    have pos : 0 < max h (h*RankCooling.density n h A i) := hh.trans_le (le_max_left _ _)
    have kept : RankHigh.r (raw R j).l*h ≤ RankHigh.delta Y x i := by
      apply le_of_mul_le_mul_left _ pos
      refine le_trans ?_ a
      rw [max_mul_of_nonneg _ _ (mul_nonneg (RankHigh.nn _) hh.le)]
      exact max_le
        (by linarith only [mul_le_mul_of_nonneg_right (e.1.trans ls) (sq_nonneg h)])
        (by linarith only [mul_le_mul_of_nonneg_right den1 (sq_nonneg h)])
    rw [RankCooling.diff_mix]
    have t := low_blend (raw R j).l l u rate.lu rate.uk rate.low rate.high
    change RankHigh.r (post l u R j).l ≤ _ at t
    linarith only [mul_le_mul_of_nonneg_right t hh.le,
      mul_le_mul_of_nonneg_left kept (sub_nonneg.mpr rate.up)]
  have m := under_sum hh full hs (post l u R) 660 (by decide)
    (RankHigh.delta (RankCooling.mix h ρ Y) x) claim
  rw [tail_eq (RankCooling.full_mix sat full) tn xn] at m
  apply le_top (loT l u R 660)
  change RankHigh.r (loT l u R 660)*RankHigh.r 99999 ≤ _ at m
  linarith only [m]
end
end RankCold

open Finset RankHigh
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000
namespace RankCold
noncomputable section
variable {n l u : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile} {R : Grid}

lemma cap_joint (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (sat : RankHigh.Saturates n h A Y)
    (before : highBox n h A R) (table : RankHigh.Bit (Last l u R) 340=true) :
    RankHigh.joint n h (RankCooling.mix h ρ Y) ≤
      34000001/100000000+(66/100)^2*RankHigh.r (endpoint l u R)^2 := by
  have tn := RankHigh.cut_mono n (show 660 ≤ 1000 by decide)
  rw [RankHigh.cut_full] at tn
  let Z := RankCooling.mix h ρ Y
  have a : (∑ x ∈ range (RankHigh.cut n 660), RankHigh.prob h x*(Z x (RankHigh.cut n 660))^2) ≤
      RankHigh.point h (RankHigh.cut n 660)^2*RankHigh.r (endpoint l u R)^2 := by
    rw [← RankHigh.total,Finset.sum_mul]
    refine sum_le_sum fun x hx => ?_
    have xl := mem_range.mp hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (RankCooling.pos_mix hh rate.nn rate.up sat x _ (xl.trans_le tn) tn)
      (last hh full hs rate sat before table x xl) 2) (RankHigh.prob_pos hh x).le
  obtain ⟨lo,hi⟩ := RankHigh.position n h hh full 660
  push_cast at lo hi
  unfold RankHigh.joint
  unfold Z at a
  linarith only [a,lo,hs,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (RankHigh.point_nn hh _) hi 2)
    (sq_nonneg (RankHigh.r (endpoint l u R)))]

lemma price (rate : Rate l u ρ) (R : Grid)
    (cheap : 6*(RankHigh.K-l)*credit l u R+2*l*RankHigh.K^4 < 3*RankHigh.K^5) (y : ℝ)
    (val : y ≤ 34000001/100000000+(66/100)^2*RankHigh.r (endpoint l u R)^2) :
    (1-ρ)*y+ρ/3 < 1/2 := by
  have m := Nat.cast_lt (α:=ℝ) |>.mpr cheap
  unfold credit at m
  push_cast [Nat.cast_sub (rate.lu.trans rate.uk)] at m
  unfold RankHigh.K at m
  push_cast at m
  have b : (1-RankHigh.r l)*(34000001/100000000+(66/100)^2*RankHigh.r (endpoint l u R)^2)+RankHigh.r l/3 < 1/2 := by
    unfold RankHigh.r
    linarith only [m]
  linarith only [b, mul_le_mul_of_nonneg_left val (sub_nonneg.mpr rate.up),
    mul_nonneg (sub_nonneg.mpr rate.low) (sq_nonneg (RankHigh.r (endpoint l u R))),rate.low]

lemma complete (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (table : Check l u)
    (A B C D : RankHigh.Profile)
    (a : RankHigh.Saturates n h (RankHigh.start h) A)
    (b : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h ρ A)) B)
    (c : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h ρ B)) C)
    (d : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h ρ C)) D) :
    (1-ρ)*RankHigh.joint n h (RankCooling.mix h ρ D)+ρ/3 < 1/2 := by
  obtain ⟨t1,t2,t3,t4,bill⟩ := table
  have p := step hh full hs rate a (base hh full hs) t1
  have q := step hh full hs rate b p t2
  have r0 := step hh full hs rate c q t3
  exact price rate _ bill _ (cap_joint hh full hs rate d r0 t4)

end
end RankCold

set_option maxHeartbeats 42000000
set_option maxRecDepth 9500
namespace RankCold
lemma part13 : Check 4870000 5200000 := by decide +kernel
lemma part14 : Check 5200000 5520000 := by decide +kernel
lemma part15 : Check 5520000 5840000 := by decide +kernel
lemma part16 : Check 5840000 6150000 := by decide +kernel
lemma part17 : Check 6150000 6460000 := by decide +kernel
lemma part18 : Check 6460000 6760000 := by decide +kernel
lemma part19 : Check 6760000 7060000 := by decide +kernel
lemma part20 : Check 7060000 7360000 := by decide +kernel
lemma part21 : Check 7360000 7660000 := by decide +kernel
lemma part22 : Check 7660000 7950000 := by decide +kernel
lemma part23 : Check 7950000 8240000 := by decide +kernel
lemma part24 : Check 8240000 8500000 := by decide +kernel
end RankCold

namespace RankCold
lemma opt (ρ : ℝ) (hp : 0 ≤ ρ) (hr : ρ ≤ 85/1000) :
    ∃ l u : ℕ, RankCold.Rate l u ρ ∧ RankCold.Check l u := by
  rcases le_total ρ (487/10000) with h12|h12
  · exact condorcet_rank_redraw_grid ρ hp h12
  rcases le_total ρ (5200000/100000000) with h13|h13
  · exact ⟨4870000, 5200000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part13⟩
  rcases le_total ρ (5520000/100000000) with h14|h14
  · exact ⟨5200000, 5520000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part14⟩
  rcases le_total ρ (5840000/100000000) with h15|h15
  · exact ⟨5520000, 5840000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part15⟩
  rcases le_total ρ (6150000/100000000) with h16|h16
  · exact ⟨5840000, 6150000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part16⟩
  rcases le_total ρ (6460000/100000000) with h17|h17
  · exact ⟨6150000, 6460000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part17⟩
  rcases le_total ρ (6760000/100000000) with h18|h18
  · exact ⟨6460000, 6760000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part18⟩
  rcases le_total ρ (7060000/100000000) with h19|h19
  · exact ⟨6760000, 7060000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part19⟩
  rcases le_total ρ (7360000/100000000) with h20|h20
  · exact ⟨7060000, 7360000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part20⟩
  rcases le_total ρ (7660000/100000000) with h21|h21
  · exact ⟨7360000, 7660000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part21⟩
  rcases le_total ρ (7950000/100000000) with h22|h22
  · exact ⟨7660000, 7950000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part22⟩
  rcases le_total ρ (8240000/100000000) with h23|h23
  · exact ⟨7950000, 8240000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part23⟩
  exact ⟨8240000, 8500000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part24⟩
end RankCold

theorem condorcet_rank_fixed_redraw_obstruction (n : ℕ) (h ρ : ℝ)
    (hh : 0 < h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (hp : 0 ≤ ρ) (hr : ρ ≤ 85/1000)
    (A B C D : RankHigh.Profile)
    (a : RankHigh.Saturates n h (RankHigh.start h) A)
    (b : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h ρ A)) B)
    (c : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h ρ B)) C)
    (d : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h ρ C)) D) :
    (1-ρ)*RankHigh.joint n h (RankCooling.mix h ρ D)+ρ/3 < 1/2 := by
  obtain ⟨l,u,rat,tab⟩ := RankCold.opt ρ hp hr
  exact RankCold.complete hh full hs rat tab A B C D a b c d
