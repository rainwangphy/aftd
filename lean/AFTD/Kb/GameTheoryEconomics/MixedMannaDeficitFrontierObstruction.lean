import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mixed_manna_deficit_frontier_obstruction

Topic: fair_division   Node: 77d07b503904

Provenance: original. Related work: OP-13, arXiv:1807.10684. The deficit objective from mixed_manna_minimum_deficit_structure is tested against all componentwise improvements in experiment 80441.

There is a three-agent, seven-item real additive valuation profile with a complete EF1 and integrally Pareto-optimal allocation, such that every complete EF1 allocation a admits another complete allocation b with weakly smaller deficit for all three agents and strictly smaller deficit for at least one agent. The deficit of agent i is the maximum of zero and the negative of the value i assigns to its own bundle. EF1 allows deleting a single item from either compared bundle.
-/

namespace MannaCyclic
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
def u : Fin 3 → Fin 7 → ℤ :=
  ![![8,-1,-1,-10,-10,-3,-3],![8,-3,-3,-1,-1,-10,-10],![8,-10,-10,-3,-3,-1,-1]]
def U (a : Fin 7 → Fin 3) (i : Fin 3) : ℤ := ∑ g ∈ bundle_of a i, u i g
def D (a : Fin 7 → Fin 3) (i : Fin 3) := max 0 (-U a i)
def fair (a : Fin 7 → Fin 3) : Prop :=
  ∀ i j, (∑ g ∈ bundle_of a j, u i g) ≤ U a i ∨
    ∃ g ∈ bundle_of a i ∪ bundle_of a j,
      (∑ x ∈ (bundle_of a j).erase g, u i x) ≤ ∑ x ∈ (bundle_of a i).erase g, u i x
def test (a : Fin 7 → Fin 3) : Prop :=
  ((2 ≤ D a 0 ∨ 2 ≤ D a 1 ∨ 2 ≤ D a 2) ∧
      (2 < D a 0 + D a 1 + D a 2 ∨ ¬ fair a)) ∧
    (U a 0 < 3 ∨ U a 1 < -1 ∨ U a 2 < -4 ∨ (U a 0 = 3 ∧ U a 1 = -1 ∧ U a 2 = -4))
theorem block0 : ∀ a b c d e f : Fin 3, test ![0,a,b,c,d,e,f] := by
  unfold test fair
  decide +kernel
theorem block1 : ∀ a b c d e f : Fin 3, test ![1,a,b,c,d,e,f] := by
  unfold test fair
  decide +kernel
theorem block2 : ∀ a b c d e f : Fin 3, test ![2,a,b,c,d,e,f] := by
  unfold test fair
  decide +kernel
theorem all (a : Fin 7 → Fin 3) : test a := by
  have he : ![a 0,a 1,a 2,a 3,a 4,a 5,a 6] = a := by funext i; fin_cases i <;> rfl
  have h (k : Fin 3) : test ![k,a 1,a 2,a 3,a 4,a 5,a 6] := by
    fin_cases k
    · exact block0 _ _ _ _ _ _
    · exact block1 _ _ _ _ _ _
    · exact block2 _ _ _ _ _ _
  exact he ▸ h (a 0)
def witness : Fin 7 → Fin 3 := ![0,0,0,1,2,0,2]
def axis : Fin 3 → Fin 7 → Fin 3 :=
  ![![2,0,0,2,2,2,2], ![0,0,0,1,1,0,0], ![1,1,1,1,1,2,2]]
theorem check : fair witness ∧ U witness 0 = 3 ∧ U witness 1 = -1 ∧ U witness 2 = -4 ∧
    ∀ i j : Fin 3, D (axis i) j = if i = j then 2 else 0 := by
  unfold fair
  decide +kernel
end MannaCyclic

namespace MannaCyclic

theorem worse (a : Fin 7 → Fin 3) (ha : fair a) :
    ∃ b, (∀ i, D b i ≤ D a i) ∧ ∃ i, D b i < D a i := by
  obtain ⟨he,h⟩ := (all a).1
  have ht := h.resolve_right (not_not.mpr ha)
  obtain ⟨i,hi⟩ : ∃ i, 2 ≤ D a i := by
    rcases he with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have le (j : Fin 3) : D (axis i) j ≤ D a j := by
    rw [check.2.2.2.2]
    split
    · subst j; exact hi
    · exact le_max_left _ _
  refine ⟨axis i,le,?_⟩
  by_contra! hn
  have e (j) := le_antisymm (le j) (hn j)
  rw [← e 0,← e 1,← e 2,check.2.2.2.2,check.2.2.2.2,check.2.2.2.2] at ht
  revert ht
  fin_cases i <;> decide

theorem maximal : ¬ ∃ b, (∀ i, U witness i ≤ U b i) ∧ ∃ i, U witness i < U b i := by
  rintro ⟨b,h,i,hi⟩
  obtain ⟨_,w0,w1,w2,_⟩ := check
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rcases (all b).2 with h'|h'|h'|⟨e0,e1,e2⟩
  · exact h'.not_ge (w0 ▸ h0)
  · exact h'.not_ge (w1 ▸ h1)
  · exact h'.not_ge (w2 ▸ h2)
  · fin_cases i
    · exact hi.ne (w0.trans e0.symm)
    · exact hi.ne (w1.trans e1.symm)
    · exact hi.ne (w2.trans e2.symm)
end MannaCyclic
open MannaCyclic

theorem mixed_manna_deficit_frontier_obstruction :
    ∃ v : Fin 3 → Fin 7 → ℝ,
      let D := fun (a : Fin 7 → Fin 3) i => max 0 (-additive_valuation (v i) (bundle_of a i))
      (∃ a, ef1_po_mixed_manna_is_ef1 v a ∧ ef1_po_mixed_manna_is_po v a) ∧
      ∀ a, ef1_po_mixed_manna_is_ef1 v a →
        ∃ b, (∀ i, D b i ≤ D a i) ∧ ∃ i, D b i < D a i := by
  let v (i : Fin 3) (x : Fin 7) := (u i x : ℝ)
  have V (i) (s) : additive_valuation (v i) s = ((∑ x ∈ s, u i x : ℤ) : ℝ) := by
    simp [v,additive_valuation]
  have f (a) : ef1_po_mixed_manna_is_ef1 v a ↔ fair a := by
    simp only [ef1_po_mixed_manna_is_ef1,fair,U,V,Int.cast_le]
  refine ⟨v,⟨witness,(f _).2 check.1,?_⟩,?_⟩
  · simpa only [ef1_po_mixed_manna_is_po,V,Int.cast_le,Int.cast_lt,U] using maximal
  · intro a ha
    obtain ⟨b,h,i,hi⟩ := worse a ((f _).1 ha)
    have castD (c j) : max 0 (-additive_valuation (v j) (bundle_of c j)) = (D c j : ℝ) := by
      simp [D,U,V]
    exact ⟨b,fun j => by simpa only [castD,Int.cast_le] using h j,
      i,by simpa only [castD,Int.cast_lt] using hi⟩
