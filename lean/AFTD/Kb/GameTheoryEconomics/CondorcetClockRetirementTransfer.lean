import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression

/-!
# condorcet_clock_retirement_transfer

Topic: social_choice   Node: 9e3ace992466

Provenance: helper lemma. OP-4157, IN-2737. Retirement times for condorcet_clock_private_drift. See state/campaigns/condorcet_four_tools/clock_duration.md, experiments 77774, 77793, 77798, 77801 and 77804.

The joint private prefix price for three private clocks and one common clock follows from bounds on all quadruples of deterministic retirement times. The three nonpositive-mean common terms need nonnegative coefficients only after averaging the three private clocks. The denominator stays fixed throughout the comparison.
-/

namespace ClockExit
noncomputable section
open Finset ClockPrivate
set_option maxHeartbeats 5000000

def inst (Y γ : ℝ) (d a b c : Stream) (j : ℕ) :=
  let P := a.a j*b.a j*c.a j
  let Q := a.b j*b.b j*c.b j
  let I := ClockPrivate.I a b c j
  I + d.b j*(P-I-Q)/Y - γ*(d.a j*P-d.b j*Q)
def cost (h : ℝ) (n : ℕ) (Y γ : ℝ) (d a b c : Stream) :=
  ∑ j ∈ range n, h * inst Y γ d a b c j

lemma cost_cycle (h : ℝ) (n : ℕ) (Y γ : ℝ) (d a b c : Stream) :
    cost h n Y γ d a b c = cost h n Y γ d b c a := by
  refine sum_congr rfl fun j _ => ?_
  dsimp only [inst,I,A,B]
  ring

variable {h : ℝ} {n : ℕ} {s : Stream} {w : ℕ → ℝ}

lemma mean_congr {f g : ℕ → ℝ} (e : ∀ m < n+2, f m = g m) :
    mean n w f = mean n w g := sum_congr rfl fun m hm => by rw [e m (mem_range.mp hm)]

lemma mean_swap (n : ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    mean n w (fun m => ∑ j ∈ range n, h * f m j) =
    ∑ j ∈ range n, h * mean n w (fun m => f m j) := by
  unfold mean
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
  ring

lemma mean_apply (p : Law h n s w) (f : Stream → ℝ) (j : ℕ) (hj : j ≤ n)
    (a b c : ℝ) (e : ∀ t, f t = a*t.a j + b*t.b j + c) :
    mean n w (fun m => f (atom h m)) = f s := by
  simp_rw [e]
  rw [mean_plus,mean_plus,mean_smul,mean_smul,p.surv j hj,p.off j hj,const_mean p.mass]

lemma mean_common (p : Law h n s w) (Y γ : ℝ) (a b c : Stream) :
    mean n w (fun m => cost h n Y γ (atom h m) a b c) = cost h n Y γ s a b c := by
  unfold cost
  rw [mean_swap]
  refine sum_congr rfl fun j hj => congrArg (h * ·) ?_
  let P := a.a j*b.a j*c.a j
  let Q := a.b j*b.b j*c.b j
  let i := I a b c j
  refine mean_apply p (fun t => inst Y γ t a b c j) j (mem_range.mp hj).le
    (-γ*P) ((P-i-Q)/Y+γ*Q) i ?_
  intro t
  dsimp only [P,Q,i,inst]
  ring

lemma mean_private (p : Law h n s w) (Y γ : ℝ) (d b c : Stream) :
    mean n w (fun m => cost h n Y γ d (atom h m) b c) = cost h n Y γ d s b c := by
  unfold cost
  rw [mean_swap]
  refine sum_congr rfl fun j hj => congrArg (h * ·) ?_
  let g := A (b.a j) (b.b j) (c.a j) (c.b j)
  let f := B (b.a j) (b.b j) (c.a j) (c.b j)
  refine mean_apply p (fun t => inst Y γ d t b c j) j (mem_range.mp hj).le
    (g+d.b j*(b.a j*c.a j-g)/Y-γ*d.a j*b.a j*c.a j)
    (-f+d.b j*(f-b.b j*c.b j)/Y+γ*d.b j*b.b j*c.b j) 0 ?_
  intro t
  dsimp only [inst,I,g,f]
  ring

def triple (n : ℕ) (wa wb wc : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :=
  mean n wa fun i => mean n wb fun j => mean n wc fun k => f i j k

lemma mean_triple {a b c : Stream} {wa wb wc : ℕ → ℝ}
    (pa : Law h n a wa) (pb : Law h n b wb) (pc : Law h n c wc)
    (Y γ : ℝ) (d : Stream) :
    triple n wa wb wc (fun i j k => cost h n Y γ d (atom h i) (atom h j) (atom h k)) =
      cost h n Y γ d a b c := by
  unfold triple
  have aux (u v : Stream) :
      mean n wc (fun k => cost h n Y γ d u v (atom h k)) = cost h n Y γ d c u v := by
    rw [← mean_private pc]
    refine mean_congr fun k _ => ?_
    exact (cost_cycle _ _ _ _ _ _ _ _).trans (cost_cycle _ _ _ _ _ _ _ _)
  have aux2 (u : Stream) :
      mean n wb (fun j => cost h n Y γ d c u (atom h j)) = cost h n Y γ d b c u := by
    rw [← mean_private pb]
    refine mean_congr fun j _ => ?_
    exact (cost_cycle _ _ _ _ _ _ _ _).trans (cost_cycle _ _ _ _ _ _ _ _)
  simp_rw [aux,aux2]
  rw [← mean_private pa]
  refine mean_congr fun i _ => ?_
  exact (cost_cycle _ _ _ _ _ _ _ _).trans (cost_cycle _ _ _ _ _ _ _ _)

lemma triple_mono {a b c : Stream} {wa wb wc : ℕ → ℝ}
    (pa : Law h n a wa) (pb : Law h n b wb) (pc : Law h n c wc)
    {f g : ℕ → ℕ → ℕ → ℝ}
    (e : ∀ i < n+2, ∀ j < n+2, ∀ k < n+2, f i j k ≤ g i j k) :
    triple n wa wb wc f ≤ triple n wa wb wc g :=
  mean_mono pa fun i hi => mean_mono pb fun j hj => mean_mono pc fun k hk => e i hi j hj k hk

lemma triple_price (n : ℕ) (wa wb wc : ℕ → ℝ) (G P U V W : ℕ → ℕ → ℕ → ℝ) (x y z r : ℝ) :
    triple n wa wb wc (fun i j k => G i j k + x*P i j k + y*U i j k + z*V i j k + r*W i j k) =
    triple n wa wb wc G + x * triple n wa wb wc P +
      y * triple n wa wb wc U + z * triple n wa wb wc V + r * triple n wa wb wc W := by
  unfold triple
  simp only [mean_plus,mean_smul]

end
end ClockExit

open ClockExit ClockPrivate Finset
set_option maxHeartbeats 5000000

theorem condorcet_clock_retirement_transfer
    (h : ℝ) (n : ℕ) (Y γ : ℝ) (d a b c : Stream) (wd wa wb wc : ℕ → ℝ)
    (pd : Law h n d wd) (pa : Law h n a wa) (pb : Law h n b wb) (pc : Law h n c wc)
    (x y z r : ℕ → ℝ) (mx : mean n wd x = 0) (my : mean n wd y ≤ 0) (mz : mean n wd z ≤ 0)
    (mr : mean n wd r ≤ 0)
    (G P U V W : ℕ → ℕ → ℕ → ℝ)
    (up : 0 ≤ triple n wa wb wc U) (vp : 0 ≤ triple n wa wb wc V)
    (wp : 0 ≤ triple n wa wb wc W)
    (price : ∀ m < n+2, ∀ i < n+2, ∀ j < n+2, ∀ k < n+2,
      cost h n Y γ (atom h m) (atom h i) (atom h j) (atom h k) ≤
        G i j k + x m*P i j k + y m*U i j k + z m*V i j k + r m*W i j k) :
    cost h n Y γ d a b c ≤ triple n wa wb wc G := by
  let val := triple n wa wb wc
  rw [← mean_common pd]
  calc
    _ ≤ mean n wd (fun m => val G + val P * x m + val U * y m + val V * z m + val W * r m) := by
      refine mean_mono pd fun m hm => ?_
      dsimp only [val]
      rw [mul_comm _ (x m),mul_comm _ (y m),mul_comm _ (z m),mul_comm _ (r m),← triple_price,
        ← mean_triple pa pb pc]
      exact triple_mono pa pb pc (price m hm)
    _ ≤ _ := by
      rw [mean_plus,mean_plus,mean_plus,mean_plus,mean_smul,mean_smul,mean_smul,mean_smul,
        const_mean pd.mass,mx,mul_zero,add_zero]
      dsimp only [val]
      linarith only [mul_nonpos_of_nonneg_of_nonpos up my,mul_nonpos_of_nonneg_of_nonpos vp mz,
        mul_nonpos_of_nonneg_of_nonpos wp mr]
