import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockForwardGap
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_clock_waiting_comparison

Topic: social_choice   Node: 06a77bae9361

Provenance: helper lemma. OP-4157, IN-2737. Forward payment for condorcet_clock_private_drift. See state/campaigns/condorcet_four_tools/clock_duration.md, experiments 77793, 77798 and 77804.

If the common inactive mass never falls below B at most .58, suffix credit dominates any longer run of the fastest histories with that additional floor on the common clock.
-/

open ClockQuad ClockRace ClockMean ClockBand Finset
namespace ClockWait
noncomputable section
set_option maxHeartbeats 7000000

def restrict (B : ℝ) (x : Profile) (i : Fin 4) :=
  if i = 0 then max B (ClockRace.floor x i) else ClockRace.floor x i

lemma raised (B : ℝ) (x : Profile) : ClockRace.floor x ≤ restrict B x := by
  intro i
  by_cases h : i=0 <;> simp [restrict,h]

lemma good {B h : ℝ} (hp : 0 < h) (hs : 4*h ≤ 1) (hb : B ≤ L) :
    Good h low (restrict B) := by
  have D := ClockRace.law h hp hs
  refine ⟨hp,D.small,D.low,?_,?_,?_⟩
  · intro x l u i
    have f := D.floor x l u i
    refine ⟨f.1.trans (raised B x i),?_⟩
    by_cases e : i = 0
    · rw [restrict,if_pos e]
      exact max_le (hb.trans (l i)) f.2
    · simpa [restrict,e] using f.2
  · intro x l u i
    exact (D.keep x l u i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (raised B x i) hp.le))
  · intro x y i lx ux ly uy e
    obtain ⟨fb,fs⟩ := D.localStep x y i lx ux ly uy e
    by_cases e0 : i = 0
    · have sh (r : Profile) :
          shift h r (restrict B r) i =
          max ((1-h)*r i+h*B) (shift h r (ClockRace.floor r) i) := by
        simp only [shift,restrict,if_pos e0,mul_max_of_nonneg _ _ hp.le,add_max]
      rw [sh,sh,restrict,restrict,if_pos e0,if_pos e0]
      exact ⟨max_le_max le_rfl fb,max_le_max
        (add_le_add (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr D.small)) le_rfl) fs⟩
    · simpa only [shift,restrict,if_neg e0] using And.intro fb fs

def path (h : ℝ) (b : Profile → Profile) (x : Profile) : ℕ → Profile
  | 0 => x
  | j+1 => shift h (path h b x j) (b (path h b x j))

variable {h : ℝ} {x : Profile} {b : Profile → Profile}

lemma box (D : Good h low b) (l : low ≤ x) (u : x ≤ 1) (j : ℕ) :
    low ≤ path h b x j ∧ path h b x j ≤ x := by
  induction j with
  | zero => exact ⟨l,le_rfl⟩
  | succ j ih =>
    rw [path]
    exact ⟨D.keep _ ih.1 (ih.2.trans u), (ClockBand.between D ih.1 (ih.2.trans u)).2.trans ih.2⟩

lemma stream_eq (h : ℝ) (b : Profile → Profile) (x : Profile) (m : ℕ) :
    stream h (path h b x) (fun j => b (path h b x j)) m = credit h b m x := by
  induction m generalizing x with
  | zero => simp [stream,path,credit]
  | succ m ih =>
    have aux (j : ℕ) :
        path h b x (j+1) = path h b (shift h x (b x)) j := by
      induction j with
      | zero => rfl
      | succ j h0 => rw [path,h0]; rfl
    rw [split_stream,credit]
    simp only [aux]
    exact congrArg (fun v => h*((∏ i, x i)-∏ i, b x i)+v) (ih _)

lemma truncate (D : Good h low b) (l : low ≤ x) (u : x ≤ 1) (n k : ℕ) :
    credit h b (n+k) x ≤ credit h b n x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have s : shift h x x = x := by funext i; unfold shift; ring
    have e := (ClockBand.tick D l u (fun i => (D.low i).trans (l i)) (le_refl x)
      (by rw [s]; exact l) (n+k)).1 (fun i => (D.floor x l u i).2)
    rw [s,sub_self,mul_zero,zero_add] at e
    exact e.trans ih

end
end ClockWait
open ClockWait ClockBand ClockRace ClockMean
set_option maxHeartbeats 5000000

theorem condorcet_clock_waiting_comparison
    (h B : ℝ) (hp : 0 < h) (hs : 4*h ≤ 1) (hb : B ≤ L)
    (x z : ℕ → Profile) (n m : ℕ)
    (xl : ∀ j ≤ n, low ≤ x j) (xu : ∀ j ≤ n, x j ≤ 1)
    (zt : ∀ j < n, z j ≤ x j) (bound : ∀ j < n, ClockRace.floor (x j) ≤ z j)
    (off : ∀ j < n, B ≤ z j 0)
    (step : ∀ j < n, x (j+1) = shift h (x j) (z j)) :
    let X := ClockWait.path h (ClockWait.restrict B) (x 0)
    stream h X (fun j => ClockWait.restrict B (X j)) (n+m) ≤ stream h x z n := by
  have D := ClockWait.good hp hs hb
  have g : ∀ j < n, ClockWait.restrict B (x j) ≤ z j := by
    intro j hj i
    by_cases e : i = 0
    · subst i
      exact max_le (off j hj) (bound j hj 0)
    · simpa only [ClockWait.restrict,if_neg e] using bound j hj i
  have p (j) (hj : j < n) (i) := (D.floor _ (xl j hj.le) (xu j hj.le) i).1.trans (g j hj i)
  dsimp only
  rw [ClockWait.stream_eq]
  exact (ClockWait.truncate D (xl 0 (Nat.zero_le _)) (xu 0 (Nat.zero_le _)) n m).trans
    ((condorcet_clock_product_comparison D n x z xl xu p zt step).1 g)
