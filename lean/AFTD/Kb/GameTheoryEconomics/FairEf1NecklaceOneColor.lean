import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceOneContinuousScore
import AFTD.Kb.GameTheoryEconomics.NecklaceAdditiveShares
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceOfConvexScore
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting

/-!
# fair_ef1_necklace_one_color

Topic: fair_division   Node: e32378306586

Provenance: original. Related work: OP-3243, arXiv:2612.09956 Conjecture 1.2 for a single color, extending the cases in Section 6 and the power-of-two splitting result.

Take n ordered beads of one color, any integer t at least two dividing n, and a common nonnegative real value on each bead. There is an assignment to t recipients with equal bead counts using at most 2(t−1) adjacent transitions. For every ordered pair i,j the value held by i is at least the value held by j after removing at most one bead from j.
-/

set_option maxHeartbeats 800000

open Finset in
theorem fair_ef1_necklace_one_color {n t : ℕ} (ht : 2 ≤ t) (hn : t ∣ n)
    (color : Fin n → Fin 1) (v : Fin n → ℝ) (hv : ∀ b, 0 ≤ v b) :
    ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ (t-1)*2 ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  obtain ⟨m,hm⟩ := hn
  by_cases hz : m = 0
  · rw [hz,Nat.mul_zero] at hm
    subst n
    let i : Fin t := ⟨0,by omega⟩
    exact ⟨fun _ => i, by simp [open_necklace_cuts],
      fun _ _ _ => by simp [bundle_of],fun _ _ => Or.inl (by simp [bundle_of])⟩
  obtain ⟨ε,he,f,cf,round⟩ := necklace_continuous_rounding hm (Nat.pos_of_ne_zero hz) v hv
  let w : Fin 1 → Fin n → ℝ := fun _ _ => 1
  obtain ⟨y,hy,col,eq,score,cuts⟩ := necklace_one_continuous_score
    (by omega : 0 < t) w f cf
  have row (i : Fin t) : ∑ b, y i b = m := by
    have h := NeckCombine.value _ _ col (eq 0) i
    simp [w,hm] at h
    exact h.resolve_right (by omega)
  obtain ⟨σ,s,all⟩ := round y hy row col
  refine ⟨σ,cuts σ (fun b => he.trans (s b)),?_,?_⟩
  · intro i j b
    simpa [show ∀ a, color a = b from fun _ => Subsingleton.elim _ _] using
      ((all i).1.trans (all j).1.symm)
  · intro i j
    obtain ⟨a,h,h'⟩ := (all j).2.2
    exact Or.inr ⟨a,h,h'.trans ((score j i).le.trans (all i).2.1)⟩
