import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLayerCriterion
import AFTD.Kb.GameTheoryEconomics.Ef1FourSevenSecretive
import AFTD.Kb.GameTheoryEconomics.Ef1FourTinySecretive

/-!
# ef1_four_equal_layer_secretive

Topic: fair_division   Node: 1667874dc469

Provenance: original. Related work: OP-4560, Section 6 of https://hexagonmath.org/2612.03439v2. For the secretive guarantee with monotone goods see https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf, pp. 6–7. The balanced construction uses the two-color matching bound discussed at https://web.math.princeton.edu/~nalon/PDFS/Publications/The%20chromatic%20number%20of%20Kneser%20hypergraphs.pdf#page=2.

Let m be any natural number. Each of three agents has a real valuation on subsets of Fin m and assigns the same value to every set of cardinality floor(m/4), with the value allowed to differ by agent. There are no other restrictions on their valuations. There exists a partition into four indexed bundles, possibly empty, such that for every reserved index, the three agents can be assigned distinct unreserved bundles. For every agent and every comparison bundle including the reserved one, the agent values its assigned bundle at least as much, either directly or after erasing a single item in the union from both wherever present. The deletion may depend on the comparison.
-/

namespace EfBalanced
open Finset
variable {m : ℕ}

lemma many (hm : 4 ≤ m) (v : Values m) (u : Fin 3 → ℝ) (h : Flat (m/4) v u) :
    Supported v := by
  by_cases he : m = 7
  · subst m
    exact exceptional h
  apply regular (t := m % 4) (flat_test h) (by omega) (by omega)
  have hh : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hh with H|H|H|H <;> rw [H] <;> omega

lemma realize (v : Fin 4 → Finset (Fin m) → ℝ)
    (h : Supported (fun i => v i.succ)) :
    ∃ a : Fin m → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  obtain ⟨B,hs,hB⟩ := h
  obtain ⟨s,_,ht⟩ := exists_max_image (univ : Finset (Fin 4)) (fun i => v 0 (B i))
    ⟨0,mem_univ _⟩
  obtain ⟨a,ha,hne,hacc⟩ := hB s
  let e : Fin 4 → Fin 4 := Fin.cons s a
  have hi : Function.Injective e := by
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (hne _ eq.symm).elim
    · exact (hne _ eq).elim
    · exact congrArg Fin.succ (ha eq)
  have hcov (g : Fin m) : ∃ i, g ∈ B (e i) := by
    obtain ⟨p,hp,_⟩ := hs g
    obtain ⟨i,rfl⟩ := (Finite.injective_iff_surjective.mp hi) p
    exact ⟨i,hp⟩
  choose r hr using hcov
  have eq (i : Fin 4) : (univ.filter fun g => r g = i) = B (e i) := by
    ext g
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => h ▸ hr g,fun h => hi ((hs g).unique (hr g) h)⟩
  refine ⟨r,fun i j => ?_⟩
  dsimp only
  rw [eq i,eq j]
  cases i using Fin.cases with
  | zero => exact Or.inl (ht _ (mem_univ _))
  | succ i => exact hacc i (e j)
end EfBalanced

open EfBalanced in
theorem ef1_four_equal_layer_secretive {m : ℕ}
    (v : Fin 3 → Finset (Fin m) → ℝ)
    (h : ∀ i, ∃ u : ℝ, ∀ A : Finset (Fin m), A.card = m/4 → v i A = u) :
    ∃ B : Fin 4 → Finset (Fin m), (∀ g : Fin m, ∃! p, g ∈ B p) ∧
      ∀ s : Fin 4, ∃ a : Fin 3 → Fin 4, Function.Injective a ∧ (∀ i, a i ≠ s) ∧
      ∀ i p, v i (B p) ≤ v i (B (a i)) ∨
        ∃ g ∈ B (a i) ∪ B p, v i ((B p).erase g) ≤ v i ((B (a i)).erase g) := by
  choose u hu using h
  by_cases hm : 4 ≤ m
  · exact many hm v u hu
  exact tiny (by omega) v
