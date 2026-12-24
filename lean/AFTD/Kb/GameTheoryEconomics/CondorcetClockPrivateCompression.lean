import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrefixCompression

/-!
# condorcet_clock_private_compression

Topic: social_choice   Node: d85cf55abe6d

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77316–18. See state/campaigns/condorcet_four_tools/clock_transfer.md for the private-echo expression.

For three independent clock histories with nondecreasing inactive masses and step h in (0,1/2], take the cumulative rate of a private echo when a fourth clock is always ready but silent. Replacing the three histories by ordinary exponentials with matching terminal survivals can only increase this cumulative rate. The constant inactive masses are no larger than those at the observation.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockPrivate
open Finset ClockPrefix
noncomputable section
set_option maxHeartbeats 6000000

structure Stream where
  a : ℕ → ℝ
  b : ℕ → ℝ

def valid (h : ℝ) (n : ℕ) (s : Stream) :=
  s.a 0 = 1 ∧
  (∀ j ≤ n, 0 ≤ s.b j ∧ s.b j ≤ s.a j ∧ s.a j ≤ 1) ∧
  (∀ j < n, s.b j ≤ s.b (j+1)) ∧
  (∀ j < n, s.a (j+1) = (1-h)*s.a j+h*s.b j)

def fixed (h c : ℝ) : Stream := ⟨line h c, fun _ => c⟩

def A (x b y c : ℝ) := (9*x*y-b*y-x*c-b*c)/12
def B (x b y c : ℝ) := (x*y+b*y+x*c+3*b*c)/12
def potential (h x b y c : ℝ) := h*A x b y c+(1-h)*B x b y c
def I (s t u : Stream) (j : ℕ) :=
  A (t.a j) (t.b j) (u.a j) (u.b j) * s.a j -
  B (t.a j) (t.b j) (u.a j) (u.b j) * s.b j
def total (h : ℝ) (n : ℕ) (s t u : Stream) :=
  ∑ j ∈ range n, h*I s t u j

lemma cycle (h : ℝ) (n : ℕ) (s t u : Stream) :
    total h n s t u = total h n t u s := by
  refine sum_congr rfl fun j _ => ?_
  unfold I A B
  ring

lemma fixed_ok {h c : ℝ} (n : ℕ) (hp : 0 < h) (hs : h < 1)
    (cp : 0 ≤ c) (cs : c ≤ 1) : valid h n (fixed h c) := by
  refine ⟨by simp [fixed,line],?_,fun _ _ => le_refl _,fun j _ => line_next h c j⟩
  intro j hj
  have lo := pow_nonneg (sub_nonneg.mpr hs.le) j
  have hi := pow_le_one₀ (sub_nonneg.mpr hs.le) (by linarith : 1-h ≤ 1) (n := j)
  dsimp only [fixed,line]
  refine ⟨cp,?_,?_⟩
  · linarith only [mul_nonneg lo (sub_nonneg.mpr cs)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr cs)]

lemma increase {h x b y c d e : ℝ} (hs : h ≤ 1/2)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (bp : 0 ≤ b) (cp : 0 ≤ c)
    (bd : b ≤ d) (ce : c ≤ e) :
    potential h x b y c ≤ potential h x d y e := by
  have a := sub_nonneg.mpr bd
  have f := sub_nonneg.mpr ce
  have g := sub_nonneg.mpr (show 2*h ≤ 1 by linarith)
  have k := sub_nonneg.mpr (show 4*h ≤ 3 by linarith)
  unfold potential A B
  linarith only [mul_nonneg g (mul_nonneg a yp),mul_nonneg g (mul_nonneg f xp),
    mul_nonneg k (sub_nonneg.mpr (mul_le_mul bd ce cp (bp.trans bd)))]

lemma mass {h x b y c : ℝ} (hp : 0 < h) (hs : h ≤ 1/2)
    (bp : 0 ≤ b) (cp : 0 ≤ c) (bx : b ≤ x) (cy : c ≤ y) :
    B x b y c ≤ potential h ((1-h)*x+h*b) b ((1-h)*y+h*c) c := by
  have poly (v w : ℝ) (vp : 0 ≤ v) (wp : 0 ≤ w) :
      B (b+v) b (c+w) c ≤ potential h (b+(1-h)*v) b (c+(1-h)*w) c := by
    have hl := sub_nonneg.mpr hs
    unfold potential A B
    -- The two terms correspond to one or two other ready private inputs.
    have m : 0 ≤ h*(4-6*h) := mul_nonneg hp.le (by linarith)
    have k : 0 ≤ h*(6-15*h+8*h^2) := by
      apply mul_nonneg hp.le
      nlinarith [sq_nonneg (h-1/2)]
    linarith only [mul_nonneg m (mul_nonneg vp cp),mul_nonneg m (mul_nonneg wp bp),
      mul_nonneg k (mul_nonneg vp wp)]
  convert poly (x-b) (y-c) (sub_nonneg.mpr bx) (sub_nonneg.mpr cy) using 1 <;> simp only [potential,A,B] <;> ring

lemma advance {h : ℝ} {n : ℕ} {t u : Stream} (hp : 0 < h) (hs : h ≤ 1/2)
    (ht : valid h n t) (hu : valid h n u) (j : ℕ) (jn : j < n) :
    B (t.a j) (t.b j) (u.a j) (u.b j) ≤
      potential h (t.a (j+1)) (t.b (j+1)) (u.a (j+1)) (u.b (j+1)) := by
  obtain ⟨bt,xt,_⟩ := ht.2.1 j jn.le
  obtain ⟨bu,xu,_⟩ := hu.2.1 j jn.le
  refine le_trans ?_ (increase hs ((ht.2.1 (j+1) jn).1.trans (ht.2.1 (j+1) jn).2.1)
    ((hu.2.1 (j+1) jn).1.trans (hu.2.1 (j+1) jn).2.1) bt bu
    (ht.2.2.1 j jn) (hu.2.2.1 j jn))
  rw [ht.2.2.2 j jn,hu.2.2.2 j jn]
  exact mass hp hs bt bu xt xu
end
end ClockPrivate

namespace ClockPrivate
open Finset ClockPrefix
noncomputable section
set_option maxHeartbeats 5000000
lemma pick {h : ℝ} {n : ℕ} {s : Stream} (hp : 0 < h) (hs : h ≤ 1/2) (ok : valid h n s) :
    ∃ c : ℝ, (0 ≤ c ∧ c ≤ s.b n ∧ s.a n = line h c n) ∧ valid h n (fixed h c) ∧
    ∀ t u, valid h n t → valid h n u → total h n s t u ≤ total h n (fixed h c) t u := by
  have small : h < 1 := by linarith
  obtain ⟨c,cp,cs,last,le⟩ :=
    compress h hp small n s.a s.b ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  have cs1 := cs.trans ((ok.2.1 n le_rfl).2.1.trans (ok.2.1 n le_rfl).2.2)
  refine ⟨c,⟨cp,cs,last⟩,fixed_ok n hp small cp cs1,?_⟩
  intro t u ht hu
  let g (j : ℕ) := potential h (t.a j) (t.b j) (u.a j) (u.b j) * (line h c j - s.a j)
  have one (j : ℕ) (jn : j < n) :
      h * I s t u j + (g j - g (j+1)) ≤ h * I (fixed h c) t u j := by
    let l := B (t.a j) (t.b j) (u.a j) (u.b j)
    have v := mul_le_mul_of_nonneg_right (advance hp hs ht hu j jn)
      (sub_nonneg.mpr (le (j+1) jn).1)
    have w := congrArg (l * ·) (ok.2.2.2 j jn)
    have r := congrArg (l * ·) (line_next h c j)
    dsimp only [g,I,fixed,l] at *
    unfold potential at *
    linarith only [v,w,r]
  have q := sum_le_sum (s:=range n) (fun j hj => one j (mem_range.mp hj))
  rw [sum_add_distrib,sum_range_sub'] at q
  have g0 : g 0=0 := by simp [g,line,ok.1]
  have gn : g n=0 := by simp [g,last]
  simpa only [total,g0,gn,sub_zero,add_zero] using q
end
end ClockPrivate

theorem condorcet_clock_private_compression (h : ℝ) (n : ℕ) (hp : 0 < h) (hs : h ≤ 1/2)
    (s t u : ClockPrivate.Stream)
    (os : ClockPrivate.valid h n s) (ot : ClockPrivate.valid h n t)
    (ou : ClockPrivate.valid h n u) :
    ∃ a b c : ℝ, (0 ≤ a ∧ a ≤ s.b n ∧ s.a n = ClockPrefix.line h a n) ∧
      (0 ≤ b ∧ b ≤ t.b n ∧ t.a n = ClockPrefix.line h b n) ∧
      (0 ≤ c ∧ c ≤ u.b n ∧ u.a n = ClockPrefix.line h c n) ∧
      ClockPrivate.total h n s t u ≤ ClockPrivate.total h n
        (ClockPrivate.fixed h a) (ClockPrivate.fixed h b) (ClockPrivate.fixed h c) := by
  obtain ⟨a,oa,ha,da⟩ := ClockPrivate.pick hp hs os
  obtain ⟨b,ob,hb,db⟩ := ClockPrivate.pick hp hs ot
  obtain ⟨c,oc,hc,dc⟩ := ClockPrivate.pick hp hs ou
  refine ⟨a,b,c,oa,ob,oc,?_⟩
  refine le_trans (da t u ot ou) ?_
  rw [ClockPrivate.cycle h n (ClockPrivate.fixed h a) t u]
  refine le_trans (db u _ ou ha) ?_
  rw [ClockPrivate.cycle h n (ClockPrivate.fixed h b) u _]
  exact le_trans (dc _ _ ha hb) (ClockPrivate.cycle h n _ _ _).le
