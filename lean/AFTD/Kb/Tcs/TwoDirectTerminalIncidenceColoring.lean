import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoDirectOneCriticalSideHasColoring
import AFTD.Kb.Tcs.TwoDirectTerminalPinHallOrCriticalSubset
import AFTD.Kb.Tcs.TwoDirectOppositePinHallGivesColoring

/-!
# two_direct_terminal_incidence_coloring

Topic: graphs   Node: 8a905ae1e4d2

Provenance: helper lemma.

A terminal rank-at-most-three incidence system with two direct edges admits a nontrivial coloring in which each center has at most two mismatches, counting a direct edge whenever its endpoints have opposite colors. The edges may become parallel after contracting centers.
-/

open Finset
open scoped Classical
noncomputable section
namespace CriticalWing2092
variable {H L : Type} [DecidableEq H] [DecidableEq L]
theorem terminal_cut (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C)
    (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (loc : term C N a b c d) :
    feasible C N a b c d := by
  rcases obstruction C N a b c d ab cd loc with hall | ⟨A,sub,_,aA,bA,split,critical⟩
  · obtain ⟨R,T,ar,br,ok⟩ := free_hall_cut C N a b c d ab cd hall
    exact ⟨R,T,⟨a,ac,ar⟩,⟨b,bc,br⟩,ok⟩
  · exact oriented C A N a b c d sub aA bA cc dc ab split critical loc
end CriticalWing2092
end

theorem two_direct_terminal_incidence_coloring {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (rank : ∀ l, (C.filter (fun i => l ∈ N i)).card ≤ 3) (terminal : ∀ S ⊆ C, 2 ≤ S.card → 3 * (∑ i ∈ S, (N i).card) + 7 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 7 * (if c ∈ S ∧ d ∈ S then 1 else 0) < 3 * (S.biUnion N).card + 15 * (S.card - 1)) : ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C, ImmuneOne2092.errors N R B i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  apply CriticalWing2092.terminal_cut C N a b c d ac bc cc dc ab cd
  intro S sub sm
  have h := terminal S sub sm
  by_cases u : a ∈ S ∧ b ∈ S <;> by_cases v : c ∈ S ∧ d ∈ S <;>
    simp only [u,v,if_false,if_true] at h ⊢ <;> omega
