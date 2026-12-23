import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankClippedProfile

/-!
# condorcet_rank_direct_profiles

Topic: social_choice   Node: 96f57e7883f0

Provenance: helper lemma. OP-4157, IN-2610. Testing the rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/direct_profiles.md.

Consider k independent uniform shared inputs with 1 ≤ k ≤ 3, and 4-k response profiles, on a uniform grid including .694 and .8 of mesh at most .0001. Each profile starts at zero and ends at one. Its increments come from applying a downward kernel to the maximum of 4-s independent uniform private ranks, mixed with an independent uniform redraw. Here s may vary from one to k. Each kernel must map the maximum of four independent uniforms to a uniform rank. In the maximum CDF given by t^k times the product of the response profiles, the total of bin masses clipped at the uniform mass is at least .502. The statement uses three profiles and ignores the first k-1 in the product.
-/

open Finset
open SharedEnvelope
set_option maxHeartbeats 2800000
set_option maxRecDepth 3000
noncomputable section
namespace SharedEnvelope

def inc (d : ℕ) (h : ℝ) (i : ℕ) := (cell h (i+1))^d - (cell h i)^d
def row (d n : ℕ) (h : ℝ) (R : ℕ → ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range n, inc d h i * R i j
structure Direct (k n : ℕ) (h : ℝ) (A : ℕ → ℝ) where
  shared : ℕ
  used : 1 ≤ shared ∧ shared ≤ k
  R : ℕ → ℕ → ℝ
  ρ : ℝ
  mix : 0 ≤ ρ ∧ ρ ≤ 1
  pos : ∀ i<n, ∀ j<n, 0 ≤ R i j
  down : ∀ i<n, ∀ j<n, i<j → R i j = 0
  unit : ∀ j<n, row 4 n h R j = h
  prob : A 0=0 ∧ A n=1
  cdf : ∀ j<n, A (j+1)-A j = ρ*h+(1-ρ)*row (4-shared) n h R j

variable {k n mid : ℕ} {h : ℝ} {A : ℕ → ℝ}
lemma inc_pos (d i : ℕ) (hh : 0 ≤ h) : 0 ≤ inc d h i := by
  unfold inc
  rw [cs]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (by unfold cell; positivity) (by linarith) _)

lemma ratios (s : ℕ) (hs : 1 ≤ s ∧ s ≤ 3) (t h : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    slope s * ((t+h)^4-t^4) ≤ (t+h)^s*((t+h)^(4-s)-t^(4-s)) ∧
    t^s*((t+h)^(4-s)-t^(4-s)) ≤ slope s * ((t+h)^4-t^4) := by
  have a : 0 ≤ t^2*h^2 := by positivity
  have b : 0 ≤ t*h^3 := by positivity
  have c : 0 ≤ h^4 := by positivity
  rcases (show s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl <;>
    norm_num [slope] <;> constructor <;> linarith only [a,b,c]

lemma Direct.rowBound (p : Direct k n h A) (hk : k ≤ 3) (cn : cell h n=1)
    (hh : 0 ≤ h) (j : ℕ) (hj : j<n) :
    slope p.shared*h ≤ row (4-p.shared) n h p.R j ∧
    cell h j ^ p.shared * row (4-p.shared) n h p.R j ≤ slope p.shared*h := by
  have hs := p.used.2.trans hk
  have both (i : ℕ) (hi : i ∈ range n) :
      slope p.shared*(inc 4 h i*p.R i j) ≤ inc (4-p.shared) h i*p.R i j ∧
      cell h j ^ p.shared*(inc (4-p.shared) h i*p.R i j) ≤
        slope p.shared*(inc 4 h i*p.R i j) := by
    have il := mem_range.mp hi
    rcases lt_or_ge i j with ij|ij
    · simp [p.down i il j hj ij]
    have ij' : cell h j ≤ cell h i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ij) hh
    have vi : cell h (i+1) ≤ 1 := by
      rw [← cn]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr il) hh
    have x : 0 ≤ cell h i := by unfold cell; positivity
    obtain ⟨l,r⟩ := ratios p.shared ⟨p.used.1,hs⟩ (cell h i) h x hh
    rw [← cs] at l r
    have d := inc_pos (4-p.shared) i hh
    have e := pow_le_pow_left₀ (show 0 ≤ cell h j by unfold cell; positivity) ij' p.shared
    have f := pow_le_one₀ (by unfold cell; positivity : 0 ≤ cell h (i+1)) vi (n:=p.shared)
    have u := p.pos i il j hj
    rw [← mul_assoc,← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (l.trans (mul_le_of_le_one_left d f)) u,
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right e d).trans r) u⟩
  have lo := sum_le_sum (s:=range n) (fun i hi => (both i hi).1)
  have up := sum_le_sum (s:=range n) (fun i hi => (both i hi).2)
  rw [← mul_sum] at lo
  rw [← mul_sum,← mul_sum] at up
  have unit := p.unit j hj
  unfold row at unit
  rw [unit] at lo up
  exact ⟨lo,up⟩

lemma Direct.off (p : Direct k n h A) (hk : k ≤ 3) (cn : cell h n=1)
    (hh : 0 ≤ h) (j : ℕ) (hj : j<n) (x : ℝ)
    (cx : slope p.shared ≤ x*cell h j ^ p.shared) (xx : 0 ≤ x)
    (jx : 0 < cell h j) :
    A (j+1) - A j ≤ p.ρ*h+(1-p.ρ)*(x*h) := by
  rw [p.cdf j hj]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr p.mix.2)
  apply le_of_mul_le_mul_left _ (pow_pos jx p.shared)
  have a := (p.rowBound hk cn hh j hj).2.trans (mul_le_mul_of_nonneg_right cx hh)
  linarith only [a]

lemma Direct.cross (p : Direct k n h A) (hk : k ≤ 3) (hh : 0 ≤ h)
    (cm : cell h mid=cut) (cn : cell h n=1)
    (e : ℕ) (me : mid ≤ e) (en : e ≤ n) (ce : cell h e=4/5) : cut ≤ A mid := by
  have hs : p.shared=1 ∨ p.shared=2 ∨ p.shared=3 := by have := p.used; omega
  have f (lo hi : ℕ) (u x : ℝ) (l : lo ≤ hi) (r : hi ≤ n)
      (lc : cell h lo=u) (up : 0 < u) (xp : 0 ≤ x)
      (fit : slope p.shared ≤ x*u^p.shared) :
      A hi-A lo ≤ (cell h hi-cell h lo)*(p.ρ+(1-p.ρ)*x) := by
    have a (j : ℕ) (hj : j ∈ Ico lo hi) :
        A (j+1)-A j ≤ p.ρ*h+(1-p.ρ)*(x*h) := by
      obtain ⟨b,c⟩ := mem_Ico.mp hj
      have w : u ≤ cell h j := by
        rw [← lc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) hh
      exact p.off hk cn hh j (c.trans_le r) x
        (fit.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le w _) xp)) xp (up.trans_le w)
    have b := sum_le_sum a
    rw [sum_Ico_eq_sub _ l,sum_range_sub,sum_range_sub,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub l] at b
    unfold cell
    linarith only [b]
  have r := f mid e cut (109/100) me en cm (by norm_num [cut]) (by norm_num) (by
    rcases hs with a|a|a <;> rw [a] <;> norm_num [slope,cut])
  have v := f e n (4/5) (15/16) en le_rfl ce (by norm_num) (by norm_num) (by
    rcases hs with a|a|a <;> rw [a] <;> norm_num [slope])
  rw [ce,cm] at r
  rw [p.prob.2,cn,ce] at v
  unfold cut at *
  linarith only [r,v,p.mix.2]

lemma upperPrice (s k : ℕ) (hs : 1 ≤ s ∧ s ≤ k) (hk : k ≤ 3)
    (t v : ℝ) (t0 : 0 ≤ t) (tv : t ≤ v) (v1 : v ≤ cut) :
    t^k ≤ w k v ∧ t^(k-s)*slope s ≤ w k v := by
  have x := t0.trans tv
  have u : t ≤ 3/4 := by unfold cut at *; linarith
  have y := pow_le_pow_left₀ t0 tv 2
  have z := mul_le_mul_of_nonneg_right u (sq_nonneg t)
  rcases (show (k=1 ∧ s=1) ∨ (k=2 ∧ s=1) ∨ (k=2 ∧ s=2) ∨
      (k=3 ∧ s=1) ∨ (k=3 ∧ s=2) ∨ (k=3 ∧ s=3) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    simp only [w,slope,show (2:ℕ)≠1 by decide,show (3:ℕ)≠1 by decide,show (3:ℕ)≠2 by decide,if_false,if_true,Nat.reduceSub,pow_one,pow_zero]
    constructor <;> first | linarith | nlinarith | apply le_max_of_le_right; nlinarith |
      apply le_max_of_le_left; nlinarith | apply le_max_of_le_right; apply le_max_of_le_right; nlinarith |
      apply le_max_of_le_right; apply le_max_of_le_left; nlinarith

lemma Direct.valid (p : Direct k n h A) (hk : k ≤ 3) (hh : 0 ≤ h)
    (cm : cell h mid=cut) (cn : cell h n=1)
    (e : ℕ) (me : mid ≤ e) (en : e ≤ n) (ce : cell h e=4/5) : Path k n mid h A := by
  refine ⟨p.prob.1.ge,?_,p.cross hk hh cm cn e me en ce,?_⟩
  · intro j hj
    have q : slope k ≤ slope p.shared := by
      have hs := p.used
      unfold slope
      split_ifs <;> first | norm_num1 <;> done | omega
    rw [p.cdf j hj]
    have a := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hh (den k).2.1) p.mix.1
    have b := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right q hh).trans (p.rowBound hk cn hh j hj).1) (sub_nonneg.mpr p.mix.2)
    linarith only [a,b]
  intro j hj
  have jn : j < n := by omega
  have x : 0 ≤ cell h j := by unfold cell; positivity
  have u : cell h (j+1) ≤ cut := by
    rw [← cm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh
  obtain ⟨a,b⟩ := upperPrice p.shared k p.used hk _ _ x (by rw [cs]; linarith) u
  have d := mul_le_mul_of_nonneg_left (p.rowBound hk cn hh j jn).2 (pow_nonneg x (k-p.shared))
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel p.used.2] at d
  rw [p.cdf j jn]
  have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a hh) p.mix.1
  have a2 := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr p.mix.2)
  have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b hh) (sub_nonneg.mpr p.mix.2)
  linarith only [a1,a2,a3]

end SharedEnvelope
end
open SharedEnvelope

theorem condorcet_rank_direct_profiles (k n mid e : ℕ) (h : ℝ)
    (hk : 1 ≤ k ∧ k ≤ 3) (me : mid ≤ e) (en : e ≤ n)
    (hh : 0 ≤ h) (small : h ≤ 1/10000) (cm : SharedEnvelope.cell h mid = SharedEnvelope.cut)
    (ce : SharedEnvelope.cell h e=4/5) (cn : SharedEnvelope.cell h n=1)
    (A B C : ℕ → ℝ) (a : SharedEnvelope.Direct k n h A)
    (b : SharedEnvelope.Direct k n h B) (c : SharedEnvelope.Direct k n h C) :
    502/1000 ≤ ∑ i ∈ Finset.range n, SharedEnvelope.paid k h A B C i :=
  condorcet_rank_clipped_profile k n mid h hk (me.trans en) hh small cm cn A B C
    (a.valid hk.2 hh cm cn e me en ce) (b.valid hk.2 hh cm cn e me en ce)
    (c.valid hk.2 hh cm cn e me en ce)
