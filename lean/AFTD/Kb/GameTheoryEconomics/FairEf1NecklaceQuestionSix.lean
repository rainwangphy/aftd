import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceAdditiveShares
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceExtraCuts
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting

/-!
# fair_ef1_necklace_question_six

Topic: fair_division   Node: ef34df4edf24

Provenance: original. Related work: OP-3243, arXiv:2612.09956 Question 6.1 in Section 6.2, both parts. The main sharp EF1 bound is Conjecture 1.2.

Take any open necklace of n ordered beads in k colors, an integer t at least two dividing the number of beads of each color, and one shared nonnegative real valuation v on the beads. A fair assignment gives every recipient the same number of beads of each color. First, there is a fair assignment to the t recipients with at most (t−1)(k+1)+48t³ transitions, satisfying EF1. For every ordered pair i,j the value of i is at least the value of j after removing at most one bead of j. Second, for every nonnegative real M bounding the difference v(a)−v(b) for all ordered pairs of beads of the same color, there is a fair assignment with at most (t−1)(k+1) transitions whose total values for any two recipients differ in absolute value by at most 2(t−1)M. The two assignments can differ.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace NeckAnswers
open Finset

lemma quotas {n t k : ℕ} (ht : 0 < t) (A : Fin k → Finset (Fin n)) (q : Fin k → ℕ)
    (hq : ∀ c, (A c).card = t * q c)
    (x : Fin t → Fin n → ℝ) (hx : ∀ b, ∑ i, x i b = 1)
    (he : ∀ c i j, ∑ b ∈ A c, x i b = ∑ b ∈ A c, x j b) :
    ∀ i c, ∑ b ∈ A c, x i b = (q c : ℝ) := by
  intro i c
  have h : (t:ℝ) * (∑ b ∈ A c, x i b) = (t:ℝ) * (q c:ℝ) := by
    calc
      _ = ∑ j, ∑ b ∈ A c, x j b := by simp_rw [fun j => he c j i]; simp
      _ = _ := by rw [sum_comm]; simp [hx,hq]
  exact mul_left_cancel₀ (by positivity : (t:ℝ) ≠ 0) h

lemma additive {n t k : ℕ} (ht : 0 < t) (color : Fin n → Fin k) :
    NeckRepair.ContinuousInput t ((t-1)*(k+1)) color := by
  classical
  intro A w hq _
  let D (c) := A.filter fun b => color b = c
  let u : Fin n → ℝ := fun b => if b ∈ A then w b else 0
  let a : Fin k → Fin n → ℝ := fun c b => if b ∈ D c then 1 else 0
  let f : Fin (k+1) → Fin n → ℝ := Fin.cons u a
  obtain ⟨x,hx,col,eq,cuts⟩ := necklace_additive_shares ht f
  have equal (c : Fin k) (i j : Fin t) : ∑ b ∈ D c, x i b = ∑ b ∈ D c, x j b := by
    simpa [f,a,ite_mul,← sum_filter] using eq c.succ i j
  have cnt (c) : (D c).card = t * ((D c).card / t) :=
    (Nat.mul_div_cancel' (hq c)).symm
  refine ⟨x,hx,col,quotas ht D _ cnt x col equal,?_,cuts⟩
  intro i j
  simpa [f,u,ite_mul,← sum_filter] using eq 0 i j

end NeckAnswers

open Finset in
theorem fair_ef1_necklace_question_six {n t k : ℕ} (ht : 2 ≤ t)
    (color : Fin n → Fin k) (v : Fin n → ℝ) (hv : ∀ b, 0 ≤ v b)
    (hc : ∀ c, t ∣ (univ.filter (fun b => color b = c)).card) :
    (∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ (t-1)*(k+1)+48*t^3 ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ) ∧
    (∀ M : ℝ, 0 ≤ M → (∀ a b, color a = color b → v a - v b ≤ M) →
      ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ (t-1)*(k+1) ∧
        is_fair_necklace_splitting color σ ∧
        ∀ i j, |(∑ b ∈ bundle_of σ i, v b) - (∑ b ∈ bundle_of σ j, v b)| ≤
          2 * ((t-1:ℕ):ℝ) * M) := by
  have h := NeckAnswers.additive (by omega : 0 < t) color
  refine ⟨fair_ef1_necklace_extra_cuts ht color v hv hc h,?_⟩
  intro M hm hM
  obtain ⟨σ,f,c,d⟩ := NeckRepair.residual color v ht h univ hc M hm
    (fun a _ b _ => hM a b)
  exact ⟨σ,c,f,d⟩
