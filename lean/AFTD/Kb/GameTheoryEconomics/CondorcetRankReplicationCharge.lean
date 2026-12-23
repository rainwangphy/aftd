import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankTwoStepGuard
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReplicationClipped
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReplicationMesh
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReplicationEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetRankDirectProfiles
import AFTD.Kb.GameTheoryEconomics.CondorcetRankClippedProfile

/-!
# condorcet_rank_replication_charge

Topic: social_choice   Node: b29b6adea304

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/clipped_recurrence.md.

On a uniform grid with 2000m ranks take a downward uniformizing gate at the maximum of four uniforms, with independent redraw probability rho and first diagonal credit times one minus rho plus rho/5 at least .501. Let d be the mass function after the maximum of four conditionally independent copies given the maximum of two of the original uniforms. In each bin the conditional mass given shared maximum zero, minus a specified charge for missed copies and redraws, times the explicit block weight is at most d.
-/

open Finset RankDual RankCubic
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

namespace RankLow

def z (j : ℕ) := if j < 800 then 27 else 40
def R (j : ℕ) := 27*2000^3 + z j*j^3
def Good (j : ℕ) :=
  inverse j*27*2000^5 ≤ 10000000000*j^2*R j ∧
  100*z j^2*(j+1)^3*2000^7 ≤ 484*j^4*R j^2 ∧
  160000*z j^2*(j+1)^7*j^6 ≤ 529*j^4*R j^2*2000^3 ∧
  4*j^3 ≤ 2000^3 ∧
  (800 ≤ j → 3*j^3+2000^3 ≤ 3*j*2000^2)
instance goodDec (j : ℕ) : Decidable (Good j) := by unfold Good; infer_instance
def scan : ℕ → Bool
  | 0 => true
  | k+1 => scan k && decide (Good (500+k))

lemma scans (k i : ℕ) (a : scan k=true) (b : i<k) : Good (500+i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with e|lt
    · subst i
      exact of_decide_eq_true a.2
    exact ih a.1 lt

lemma test : scan 480=true := by decide +kernel

noncomputable section
def Y0 (j : ℕ) : ℝ := if j < 800 then 0 else 1/3
def major (x y : ℝ) := x^2*(1+x^3*RankDual.g y)
structure Fit (x v y w : ℝ) : Prop where
  le : w ≤ major x y
  fee : 100*RankDual.g y^2*v^3 ≤ 484*major x y^2
  red : 160000*RankDual.g y^2*v^7*x^6 ≤ 529*major x y^2
  cap : 4*x^3 ≤ 1
  gap : y=0 ∨ 4*x^3 ≤ 2*(3*x-1)*(1-y)

lemma certified (j : ℕ) (lo : 500 ≤ j) (hi : j < 980) :
    Fit (RankDual.t j) (RankDual.t (j+1)) (Y0 j) (RankCubic.weight j) := by
  have good := scans 480 (j-500) test (by omega)
  rw [Nat.add_sub_of_le lo] at good
  obtain ⟨a,b,c,d,e⟩ := good
  have f : RankDual.g (Y0 j) = (z j:ℝ)/27 := by
    unfold Y0 z RankDual.g
    split <;> norm_num
  have aa := Nat.cast_le (α:=ℝ) |>.mpr a
  have bb := Nat.cast_le (α:=ℝ) |>.mpr b
  have cc := Nat.cast_le (α:=ℝ) |>.mpr c
  have dd := Nat.cast_le (α:=ℝ) |>.mpr d
  unfold R at aa bb cc
  push_cast at aa bb cc dd
  unfold RankDual.t RankCubic.weight
  constructor
  · unfold major; rw [f]; linarith only [aa]
  · unfold major; rw [f]; push_cast; linarith only [bb]
  · unfold major; rw [f]; push_cast; linarith only [cc]
  · linarith only [dd]
  rcases lt_or_ge j 800 with l|l
  · exact Or.inl (if_pos l)
  have ee := Nat.cast_le (α:=ℝ) |>.mpr (e l)
  push_cast at ee
  right
  rw [Y0,if_neg (not_lt.mpr l)]
  linarith only [ee]

variable {x v y w : ℝ}
lemma Fit.charges (q : Fit x v y w) (x0 : 0 < x) (y0 : 0 ≤ y) (A t : ℝ)
    (a0 : 0 ≤ A) (ht : 0 ≤ t) (tv : t ≤ v) (av : A^2 ≤ v) :
    RankDual.g y*A^3 ≤ (22/10)*major x y ∧
    RankDual.g y*A^3*(4*x^3)*v^2 ≤ (23/100)*major x y := by
  have v0 := ht.trans tv
  have gg : 0 ≤ RankDual.g y := by unfold RankDual.g; positivity
  have gg' : 0 ≤ major x y := by unfold major; positivity
  have p : (A^3)^2 ≤ v^3 := by linarith only [pow_le_pow_left₀ (sq_nonneg _) av 3]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [q.fee,mul_le_mul_of_nonneg_left p (sq_nonneg (RankDual.g y))]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [q.red,mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ RankDual.g y^2*v^4*x^6)]

lemma Fit.retained (q : Fit x v y w) (t h A B ρ f : ℝ)
    (x0 : 0 < x) (xt : x ≤ t) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (hh : 0 < h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (hf : 0 ≤ f)
    (hb : 0 ≤ B) (ba : B ≤ A)
    (level : (1-ρ)*((3*t-1)/(2*t))+ρ*t ≤ A)
    (diag : (1-ρ)*(4*x^3-f)/(4*t) ≤ A-B) :
    h/2*(1-ρ)*(4*x^3-f)*A^3*RankDual.g y ≤ ((t+h)^2-t^2)*(A^4-B^4) := by
  have a0 := hb.trans ba
  have gg : 0 ≤ RankDual.g y := by unfold RankDual.g; positivity
  have t0 := x0.trans_le xt
  have pp := sub_nonneg.mpr hr
  have right := sub_nonneg.mpr (pow_le_pow_left₀ hb ba 4)
  rcases le_total (4*x^3) f with l|l
  · refine le_trans ?_ (mul_nonneg
      (sub_nonneg.mpr (pow_le_pow_left₀ t0.le (by linarith : t ≤ t+h) 2)) right)
    have r := sub_nonneg.mpr l
    linarith only [show 0 ≤ h*(1-ρ)*(f-4*x^3)*A^3*RankDual.g y by positivity]
  let d := (1-ρ)*(4*x^3-f)/(4*t)
  have d0 : 0 ≤ d := div_nonneg (mul_nonneg pp (sub_nonneg.mpr l)) (by positivity)
  have le : y*A ≤ A-d := by
    rcases q.gap with eq|gap
    · rw [eq,zero_mul]
      change d ≤ A-B at diag
      linarith only [diag,hb]
    have low : (1-ρ)*((3*t-1)/(2*t)) ≤ A :=
      le_trans (le_add_of_nonneg_right (mul_nonneg hp t0.le)) level
    have high : (4*x^3-f)/(4*t) ≤ ((3*t-1)/(2*t))*(1-y) := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have st := mul_le_mul_of_nonneg_right xt (sub_nonneg.mpr y1)
      linarith only [mul_le_mul_of_nonneg_left gap t0.le,
        mul_le_mul_of_nonneg_left st t0.le,mul_nonneg t0.le hf]
    unfold d
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left high pp,mul_le_mul_of_nonneg_right low (sub_nonneg.mpr y1)]
  have b := RankDual.retain A B d y a0 hb (by unfold d;linarith only [diag]) d0 y0 le
  have left := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*h*t)
  have id : 2*h*t*(d*A^3*RankDual.g y)=h/2*(1-ρ)*(4*x^3-f)*A^3*RankDual.g y := by
    unfold d
    field_simp
    <;> ring
  rw [id] at left
  exact left.trans (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg h]) right)

lemma Fit.compare (q : Fit x v y w) (t h a A B d c f ρ : ℝ)
    (x0 : 0 < x) (xt : x ≤ t) (y0 : 0 ≤ y) (y1 : y ≤ 1) (w0 : 0 ≤ w)
    (hh : 0 < h) (ht : h ≤ t) (tv : t+h ≤ v) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (hf : 0 ≤ f)
    (a0 : 0 ≤ a) (a1 : a ≤ A) (b0 : 0 ≤ B) (b1 : B ≤ A)
    (sq : A^2 ≤ v)
    (tail : (1-ρ)*((3*t-1)/(2*t))+ρ*t ≤ A)
    (step : t^2*(A-a) ≤ h*((1-ρ)/2+ρ*t^2))
    (loss : min h ((t+h)^4-t^4) - c ≤ h*f)
    (diag : ((t+h)^4-t^4)*(A-B) ≥ (1-ρ)*(t+h)^2*c)
    (mass : t^2*(A^4-a^4)+((t+h)^2-t^2)*(A^4-B^4) ≤ d) :
    w*((A^4-a^4)-h*(11/10*f+ρ*(23/100))) ≤ d := by
  have t0 := x0.trans_le xt
  have v0 : t ≤ v := by linarith
  have pp := sub_nonneg.mpr hr
  have ap := a0.trans a1
  have gg : 0 ≤ RankDual.g y := by unfold RankDual.g; positivity
  have delta := sub_nonneg.mpr (pow_le_pow_left₀ a0 a1 4)
  have d0 : 0 ≤ d := le_trans
    (add_nonneg (mul_nonneg (sq_nonneg _) delta) (mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ t0.le (by linarith : t ≤ t+h) 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ b0 b1 4)))) mass
  have less : h*(4*x^3-f) ≤ c := by
    have le : h*(4*x^3) ≤ min h ((t+h)^4-t^4) := by
      refine le_min (mul_le_of_le_one_right hh.le q.cap) ?_
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0.le xt 3) hh.le,
        show 0 ≤ h^4 by positivity,show 0 ≤ t^2*h^2 by positivity,show 0 ≤ t*h^3 by positivity]
    linarith only [le,loss]
  have r := q.retained t h A B ρ f x0 xt y0 y1 hh hp hr hf b0 b1 tail
    (RankDual.gate_mass t h c A B (4*x^3) ρ f t0 hh ht hr less diag b1)
  have u : t^2*(A^4-a^4) ≤ 2*h*A^3*(1-ρ+2*t^2*ρ) := by
    linarith only [mul_le_mul_of_nonneg_left (RankDual.diff4 a A a0 a1) (sq_nonneg t),
      mul_le_mul_of_nonneg_left step (pow_nonneg ap 3)]
  obtain ⟨fee,red⟩ := q.charges x0 y0 A t ap t0.le v0 sq
  have red' := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le v0 2)
    (by positivity : 0 ≤ RankDual.g y*A^3*(4*x^3))) red
  rcases le_total (A^4-a^4-h*(11/10*f+ρ*(23/100))) 0 with l|l
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos w0 l) d0
  refine le_trans (mul_le_mul_of_nonneg_right q.le l) ?_
  have cc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x0.le xt 2)
    (mul_nonneg (show 0 ≤ 1+x^3*RankDual.g y by positivity) delta)
  unfold major at *
  linarith only [cc, mass, r, mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ x^3*RankDual.g y),
    mul_le_mul_of_nonneg_right fee (mul_nonneg hh.le hf),
    mul_le_mul_of_nonneg_right red' (mul_nonneg hh.le hp),
    show 0 ≤ h*ρ*f*A^3*RankDual.g y by positivity]
end
end RankLow

open RankDual RankCubic RankTransport SharedEnvelope Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 3200
namespace RankLow
noncomputable section
def levy (j : ℕ) := if j<500 then 0 else if j<980 then (23:ℝ)/100 else RankDual.rate j

lemma levy_nonneg (j : ℕ) : 0 ≤ levy j := by
  unfold levy
  split
  · exact le_rfl
  split
  · norm_num
  exact RankDual.scale_nn _

lemma weight_nonneg (j : ℕ) : 0 ≤ RankCubic.weight j := by unfold RankCubic.weight;positivity

lemma firstPart (j : ℕ) (lo : j < 500) : RankCubic.weight j ≤ (RankDual.t j)^2 := by
  have e : inverse j*D^2 ≤ W*j^2 := by rw [inverse,if_pos lo]; exact Nat.div_mul_le_self _ _
  have v := Nat.cast_le (α:=ℝ) |>.mpr e
  unfold W D at v
  push_cast at v
  unfold RankCubic.weight RankDual.t
  linarith only [v]

lemma finalPart (j : ℕ) (lo : 980 ≤ j) : RankCubic.weight j*RankDual.price j ≤ 1 := by
  have e : inverse j*RankDual.rr j ≤ W*K := by
    rw [inverse,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact Nat.div_mul_le_self _ _
  have v := Nat.cast_le (α:=ℝ) |>.mpr e
  unfold W K at v
  push_cast at v
  unfold RankCubic.weight RankDual.price RankDual.scale
  linarith only [v]

lemma weight_inc (j k : ℕ) (jk : j ≤ k) (kn : k < 2000) : RankCubic.weight j ≤ RankCubic.weight k := by
  induction k,jk using Nat.le_induction with
  | base => exact le_rfl
  | succ k jk ih =>
    exact (ih (by omega)).trans (RankCubic.step (k+1) kn).1

lemma allLevy (m : ℕ) (h : ℝ) (hm : 0 < m) (mh : (m:ℝ)*h=1/2000) :
    ∑ i ∈ range (2000*m), levy (i/m)*h ≤ 3311/10000 := by
  rw [← sum_range_add_sum_Ico _ (show 500*m ≤ 2000*m by omega),
    ← sum_Ico_consecutive _ (show 500*m ≤ 980*m by omega) (show 980*m ≤ 2000*m by omega)]
  have a : ∑ i ∈ range (500*m), levy (i/m)*h=0 := by
    exact sum_eq_zero fun i hi => by
      rw [levy,if_pos ((Nat.div_lt_iff_lt_mul hm).mpr (mem_range.mp hi)),zero_mul]
  have b : ∑ i ∈ Ico (500*m) (980*m), levy (i/m)*h = (23:ℝ)/100*(480*m*h) := by
    rw [sum_congr rfl (g:=fun _ => (23:ℝ)/100*h) (fun i hi => by
      obtain ⟨l,r⟩ := mem_Ico.mp hi
      rw [levy,if_neg (not_lt.mpr ((Nat.le_div_iff_mul_le hm).mpr l)),
        if_pos ((Nat.div_lt_iff_lt_mul hm).mpr r)])]
    rw [sum_const,Nat.card_Ico,show 980*m-500*m=480*m by omega,nsmul_eq_mul]
    push_cast
    ring
  have c : ∑ i ∈ Ico (980*m) (2000*m), levy (i/m)*h = RankDual.integral zz 980 := by
    rw [← RankDual.blocks zz m 980 h hm mh (by decide)]
    exact sum_congr rfl fun i hi => by
      have l : 980 ≤ i/m := (Nat.le_div_iff_mul_le hm).mpr (mem_Ico.mp hi).1
      rw [levy,if_neg (by omega),if_neg (not_lt.mpr l),RankDual.rate]
  rw [a,b,c]
  have z := Nat.cast_le (α:=ℝ) |>.mpr RankDual.redraw_cost
  push_cast at z
  unfold RankDual.integral
  linarith only [mh,z]

def charge {m : ℕ} {h : ℝ} (P : RankTransport.Gate (2000*m) h (SharedEnvelope.inc 4 h)) (ρ : ℝ) (i : ℕ) :=
  h*(11/10*RankTransport.shortfall P i+ρ*levy (i/m))
variable {m : ℕ} {h ρ : ℝ} (P : RankTransport.Gate (2000*m) h (SharedEnvelope.inc 4 h))

lemma short_pos (hh : 0 < h) (i : ℕ) (il : i < 2000*m) : 0 ≤ RankTransport.shortfall P i :=
  div_nonneg (sub_nonneg.mpr (RankTransport.diag_le P hh i il)) hh.le

lemma charge_pos (hh : 0 < h) (hp : 0 ≤ ρ) (i : ℕ) (il : i < 2000*m) :
    0 ≤ charge P ρ i := by
  have a := short_pos P hh i il
  have b := levy_nonneg (i/m)
  unfold charge
  positivity

lemma charge_sum (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (win : 501/1000 ≤ RankTransport.mixCost P ρ) :
    ∑ i ∈ range (2000*m), charge P ρ i ≤ 2926/100000 := by
  have b := (RankTransport.budget_all m P hh mh hp hr win).2
  have w := mul_le_mul_of_nonneg_left (allLevy m h hm mh) hp
  have e : ∑ i ∈ range (2000*m), charge P ρ i =
      11/10*(∑ i ∈ range (2000*m), h*RankTransport.shortfall P i)+
      ρ*(∑ i ∈ range (2000*m), levy (i/m)*h) := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold charge
    ring
  linarith only [e,b,w]
end
end RankLow

open RankLow

theorem condorcet_rank_replication_charge (m : ℕ) (h ρ : ℝ)
    (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (P : RankTransport.Gate (2000*m) h (SharedEnvelope.inc 4 h))
    (win : 501/1000 ≤ RankTransport.mixCost P ρ) (i : ℕ) (il : i < 2000*m) :
    RankCubic.weight (i/m)*(RankTransport.branch P ρ 0 i-RankLow.charge P ρ i) ≤
      RankTransport.density P ρ i := by
  have full : SharedEnvelope.cell h (2000*m)=1 := by unfold SharedEnvelope.cell;push_cast;linarith only [mh]
  have top := RankTransport.first_mono P hh hp hr i i il
  rw [RankTransport.input_cut P ρ i (i+1) (by omega) il] at top
  have u := RankTransport.first_square P hh hp hr full (i+1) il
  have e := RankTransport.loss_eq P hh i
  have d := RankTransport.hit P hh hp hr i il
  have mass := RankTransport.density_lead P hh hp hr i il
  have f := RankLow.short_pos P hh i il
  have old := RankTransport.first_pos P hh hp hr 0 i il.le
  have up := RankTransport.first_mono P hh hp hr 0 i il
  have low := RankTransport.first_pos P hh hp hr i i il.le
  have grow := RankTransport.first_growth P hh hr i il
  have sw := RankLow.weight_nonneg (i/m)
  obtain ⟨l,r⟩ := RankDual.position m i h hm hh mh
  have h1 := (Nat.div_lt_iff_lt_mul hm).mpr il
  by_cases small : i/m < 500
  · have wl := (RankLow.firstPart _ small).trans
      (pow_le_pow_left₀ (by unfold RankDual.t;positivity) l 2)
    have a := mul_le_mul_of_nonneg_right wl (RankTransport.branch_pos P hh hp hr 0 i il)
    have b := mul_nonneg sw (RankLow.charge_pos P hh hp i il)
    have c := mul_nonneg (SharedEnvelope.inc_pos 2 i hh.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ low top 4))
    change RankCubic.weight (i/m)*RankTransport.branch P ρ 0 i ≤ SharedEnvelope.cell h i ^ 2 * RankTransport.branch P ρ 0 i at a
    linarith only [a,b,c,mass]
  have ip : 0 < i := by
    have l0 : 500*m ≤ i := (Nat.le_div_iff_mul_le hm).mp (by omega)
    omega
  have q := RankTransport.first_tail P hh hp hr full i ip il
  simp only [SharedEnvelope.inc,RankTransport.branch,SharedEnvelope.cs] at e d mass
  have x : ((i:ℝ)+1)*h = SharedEnvelope.cell h (i+1) := by simp [SharedEnvelope.cell]
  rw [← x] at u
  by_cases mid : i/m < 980
  · have q0 := RankLow.certified (i/m) (by omega) mid
    have t0 : 0 < RankDual.t (i/m) := by
      have p0 : 0 < i/m := by omega
      unfold RankDual.t
      positivity
    have y0 : 0 ≤ RankLow.Y0 (i/m) := by unfold RankLow.Y0;split <;> norm_num
    have y1 : RankLow.Y0 (i/m) ≤ 1 := by unfold RankLow.Y0;split <;> norm_num
    have lt : h ≤ (i:ℝ)*h := le_mul_of_one_le_left hh.le (by exact_mod_cast ip)
    rw [RankLow.charge,RankLow.levy,if_neg small,if_pos mid]
    exact q0.compare ((i:ℝ)*h) h _ _ _ _ _ _ ρ t0 l y0 y1 sw hh lt
      (by linarith only [r]) hp hr f old up low top (u.trans r) q grow e.le d mass
  have ge : 980*m ≤ i := (Nat.le_div_iff_mul_le hm).mp (by omega)
  have a := condorcet_rank_replication_mesh m i h ρ _ _ _ _ _ _ hm hh mh ge il hp
    (RankTransport.budget_all m P hh mh hp hr win).1 f old up low top u q grow e.le d mass
  have b := mul_le_mul_of_nonneg_right (RankLow.finalPart (i/m) (by omega)) (RankTransport.density_pos P hh hp hr i il)
  rw [RankLow.charge,RankLow.levy,if_neg small,if_neg mid,RankTransport.branch]
  linarith only [b,mul_le_mul_of_nonneg_left a sw]
