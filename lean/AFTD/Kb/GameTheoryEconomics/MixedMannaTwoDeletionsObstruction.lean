import AFTD.Prelude

/-!
# mixed_manna_two_deletions_obstruction

Topic: fair_division   Node: 9a13be0bfa01

Provenance: helper lemma. OP-13 campaign, experiments 79200 and 79201. Obstruction to extending the minimum-deletion induction to two chore types.

In the two-agent table (1,−3,−3,−1,−1) and (2,−2,−2,−1,−1), there is a complete EF1 allocation in which deleting at most two chores suffices to make both utilities nonnegative, but there is no such allocation that is also Pareto optimal before deletion.
-/

namespace MannaDeletionTest
open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def u : Fin 2 → Fin 5 → ℤ := ![![1,-3,-3,-1,-1],![2,-2,-2,-1,-1]]
def w (a : Fin 5 → Fin 2) (i j : Fin 2) (s : Finset (Fin 5)) : ℤ :=
  ∑ g ∈ s, if a g = j then u i g else 0
def fair (a : Fin 5 → Fin 2) : Prop :=
  ∀ i j, w a i j univ ≤ w a i i univ ∨
    ∃ g : Fin 5, (a g = i ∨ a g = j) ∧ w a i j (univ.erase g) ≤ w a i i (univ.erase g)
def cover (a : Fin 5 → Fin 2) : Prop :=
  ∃ x y : Fin 5, x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, 0 ≤ w a i i ((univ.erase x).erase y)
def beats (a b : Fin 5 → Fin 2) : Prop :=
  (∀ i, w a i i univ ≤ w b i i univ) ∧ ∃ i, w a i i univ < w b i i univ

theorem check : ∀ i j k l m : Fin 2, let a := ![i,j,k,l,m];
    fair a → cover a → beats a ![1,1,1,0,0] := by
  unfold fair cover beats
  decide +kernel

end MannaDeletionTest
open MannaDeletionTest

theorem mixed_manna_two_deletions_obstruction :
    (∃ a, fair a ∧ cover a) ∧
    ¬ ∃ a, fair a ∧ cover a ∧ ¬ ∃ b, beats a b := by
  constructor
  · refine ⟨![1,0,1,1,1], ?_⟩
    unfold fair cover
    decide +kernel
  · rintro ⟨a,hf,hc,hp⟩
    have he : ![a 0, a 1, a 2, a 3, a 4] = a := by
      funext i
      fin_cases i <;> rfl
    have hh := MannaDeletionTest.check (a 0) (a 1) (a 2) (a 3) (a 4)
    dsimp only at hh
    rw [he] at hh
    exact hp ⟨_,hh hf hc⟩
