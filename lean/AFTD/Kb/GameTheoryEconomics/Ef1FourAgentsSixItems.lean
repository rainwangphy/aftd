import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSingleSupporter
import AFTD.Kb.GameTheoryEconomics.Ef1FourOneFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoEligible
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeEligible
import AFTD.Kb.GameTheoryEconomics.Ef1FourPositiveUnion
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_agents_six_items

Topic: fair_division   Node: 4be13c9223bd

Provenance: original. Related work: OP-4560. Six-item test of the four-agent question, allowing arbitrary values on all bundles, including empty. See Section 6 of https://hexagonmath.org/2612.03439v2.

For every four real-valued set functions, one per agent, on subsets of six items there is a complete allocation of all six items to the four agents such that for every ordered pair i,j, agent i values its own bundle at least as highly as j’s, either directly or after deleting a single item from the union from both bundles wherever it occurs.
-/

namespace EfFinal
open Finset EfRich Ef1SmallPairs

/-- Rank a finite family by value, using any enumeration to break ties.
Every weak comparison of ranks is valid for the original values. -/
lemma breakTies {α : Type*} [Fintype α] (u : α → ℝ) :
    ∃ w : α → ℝ, Function.Injective w ∧ ∀ x y, w x ≤ w y → u x ≤ u y := by
  classical
  let n := Fintype.equivFin α
  let lower (x : α) := univ.filter (fun z => u z < u x ∨ (u z = u x ∧ n z < n x))
  let w (x : α) : ℝ := (lower x).card
  have step (x y : α) (h : u x < u y ∨ (u x = u y ∧ n x < n y)) : w x < w y := by
    have hx : x ∈ lower y := mem_filter.mpr ⟨mem_univ _,h⟩
    have hn : x ∉ lower x := by simp [lower]
    have sub : lower x ⊆ lower y := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases (mem_filter.mp hz).2 with p|⟨p,q⟩ <;> rcases h with r|⟨r,s⟩
      · exact Or.inl (lt_trans p r)
      · exact Or.inl (lt_of_lt_of_eq p r)
      · exact Or.inl (lt_of_eq_of_lt p r)
      exact Or.inr ⟨p.trans r,lt_trans q s⟩
    have proper : lower x ⊂ lower y := ⟨sub,fun rev => hn (rev hx)⟩
    exact Nat.cast_lt.mpr (card_lt_card proper)
  have weak (x y : α) (h : w x ≤ w y) : u x ≤ u y :=
    le_of_not_gt (fun g => (not_lt_of_ge h) (step y x (Or.inl g)))
  refine ⟨w,?_,weak⟩
  intro x y h
  have e := le_antisymm (weak x y h.le) (weak y x h.ge)
  apply n.injective
  apply le_antisymm
  · exact le_of_not_gt (fun g => (not_lt_of_ge h.le) (step y x (Or.inr ⟨e.symm,g⟩)))
  exact le_of_not_gt (fun g => (not_lt_of_ge h.ge) (step x y (Or.inr ⟨e,g⟩)))

lemma strictProfile (v : Fin 4 → Finset (Fin 6) → ℝ) (inj : ∀ i, Function.Injective (v i)) :
    Solution v := by
  classical
  let H := univ.filter (fun x : Fin 6 => ∃ i, Eligible (v i) x)
  have hE (x : Fin 6) : x ∈ H ↔ ∃ i, Eligible (v i) x := by simp [H]
  have hS (i : Fin 4) (x y : Fin 6) (ne : x ≠ y) : v i {x} ≠ v i {y} :=
    fun e => ne (Finset.singleton_inj.mp (inj i e))
  have h0 (i : Fin 4) (x : Fin 6) : v i {x} ≠ v i ∅ :=
    fun e => Finset.singleton_ne_empty x (inj i e)
  obtain ⟨r,hr⟩ := EfRich.top (v 0)
  have pos := card_pos.mpr (show H.Nonempty from ⟨r,(hE r).mpr ⟨0,Or.inr hr⟩⟩)
  have sz : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ 3 < H.card := by omega
  rcases sz with h1|h2|h3|h4
  · obtain ⟨a,eq⟩ := card_eq_one.mp h1
    apply ef1_four_one_favorite v a
    intro i
    have lone : Lonely (v i) a := by
      intro z za e
      exact za (by simpa [eq] using (hE z).mpr ⟨i,e⟩)
    exact EfSparse.apexOf lone
  · exact ef1_four_two_eligible v H h2 hE hS h0
  · exact ef1_four_three_eligible v H h3 hE hS h0
  apply ef1_four_positive_union v
  intro a b c
  have lt : ({a,b,c} : Finset (Fin 6)).card < H.card := lt_of_le_of_lt card_le_three h4
  obtain ⟨x,hx,ne⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨i,hi⟩ := (hE x).mp hx
  simp only [mem_insert,mem_singleton,not_or] at ne
  exact ⟨i,x,ne.1,ne.2.1,ne.2.2,hi⟩

end EfFinal

theorem ef1_four_agents_six_items :
    ∀ v : Fin 4 → Finset (Fin 6) → ℝ,
    ∃ a : Fin 6 → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  intro v
  choose w inj weak using fun i : Fin 4 => EfFinal.breakTies (v i)
  obtain ⟨a,ha⟩ := EfFinal.strictProfile w inj
  refine ⟨a,fun i j => ?_⟩
  rcases ha i j with h|⟨g,hg,h⟩
  · exact Or.inl (weak i _ _ h)
  exact Or.inr ⟨g,hg,weak i _ _ h⟩
