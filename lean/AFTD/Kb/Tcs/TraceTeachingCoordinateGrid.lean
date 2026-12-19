import AFTD.Prelude
import AFTD.Kb.Tcs.TraceTeachingChainCover
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# trace_teaching_coordinate_grid

Topic: learning   Node: d4c744d02abd

Provenance: helper lemma. OP-3800. Grid in An Exponential Separation Between Stable and Unrestricted Sample Compression, https://hexagonmath.org/2612.04045v1 (2026-12-18), Section 1. Helpers record the coordinate order characterization and realizability of samples with strictly separated labels.

For natural numbers M,q,N with M ≤ 2^q, the class G(M,N) has projected no-clash teaching at budget 2q+1. The grid class G(M,N) consists of the functions f from (Fin M → Fin N) to Bool for which there exists a coordinate j such that x j ≤ y j implies f x ≤ f y for all x,y. Projected no-clash teaching at budget p means that on every finite coordinate subset U separately each distinct restriction to U is assigned at most p points of U, with every two different restrictions disagreeing at a point assigned to one of them.
-/

open Finset

namespace StableChains

def column {M : ℕ} (N : ℕ) (j : Fin M) : Set ((Fin M → Fin N) → Bool) :=
  {f | ∀ x y, x j ≤ y j → f x ≤ f y}

def grid (M N : ℕ) : Set ((Fin M → Fin N) → Bool) :=
  {f | ∃ j, f ∈ column N j}

lemma ordered {M N : ℕ} (j : Fin M) : linear (column N j) := by
  intro f hf g hg
  by_cases h : f ≤ g
  · exact Or.inl h
  obtain ⟨x,hx⟩ := not_forall.mp (Pi.le_def.not.mp h)
  obtain ⟨gx,fx⟩ := Bool.lt_iff.mp (lt_of_not_ge hx)
  right
  intro y
  rcases le_total (y j) (x j) with h | h
  · exact (hg y x h).trans (by rw [gx]; cases f y <;> decide)
  have h' : g y ≤ f x := by rw [fx]; cases g y <;> decide
  exact h'.trans (hf x y h)

end StableChains

theorem coordinate_grid_realizable_of_separated {M N : ℕ}
    {S : Finset ((Fin M → Fin N) × Bool)}
    (hs : ∃ j : Fin M, ∀ a ∈ S, ∀ b ∈ S, a.2 = false → b.2 = true → a.1 j < b.1 j) :
    is_realizable_sample (StableChains.grid M N) S := by
  classical
  obtain ⟨j,hj⟩ := hs
  let f := fun x : Fin M → Fin N => decide (∃ b ∈ S, b.2 = true ∧ b.1 j ≤ x j)
  refine ⟨f, ⟨j,?_⟩, ?_⟩
  · intro x y hle
    by_contra h
    obtain ⟨hy,hx⟩ := Bool.lt_iff.mp (lt_of_not_ge h)
    obtain ⟨b,hb,hb',hx'⟩ := of_decide_eq_true hx
    exact Bool.false_ne_true (hy.symm.trans (decide_eq_true ⟨b,hb,hb',hx'.trans hle⟩))
  intro a ha
  cases e : a.2
  · apply decide_eq_false
    rintro ⟨b,hb,hb',hl⟩
    exact not_le_of_gt (hj a ha b hb e hb') hl
  exact decide_eq_true ⟨a,ha,e,le_rfl⟩

theorem trace_teaching_coordinate_grid {M q : ℕ} (hM : M ≤ 2^q) (N : ℕ) :
    has_trace_no_clash_teaching (StableChains.grid M N) (2*q + 1) := by
  apply trace_teaching_chain_cover _ (StableChains.column N) StableChains.ordered q univ
  · simpa using hM
  rintro f ⟨j,hj⟩
  exact ⟨j,mem_univ _,hj⟩
