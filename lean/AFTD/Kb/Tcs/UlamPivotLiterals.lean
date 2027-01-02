import AFTD.Prelude

/-!
# ulam_pivot_literals

Topic: combinatorics   Node: 4f6b47d86ffe

Provenance: helper lemma. IN-3904, OP-4544. Boolean step of the countable pivot argument in state/campaigns/ulam_three_anticode/selectors.md. Uniform stability approach to arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6.

On the subsets of a finite set, let f and g be increasing truth values, both false at the empty set and both true at the full set. If both are false at S, no single addition can turn both on, and for each of f and g at most one element can turn it on by addition to S. If both are true at S, for each of f and g at most one element can turn it off by removal from S. Then f and g are membership tests for two fixed distinct elements.
-/

open Finset
namespace USquare
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Rules (f g : Finset ι → Prop) : Prop where
  mono : ∀ ⦃S T⦄, S ⊆ T → f S → f T
  bot : ¬ f ∅
  top : f univ
  edge : ∀ S i, ¬ f S → ¬ g S → f (insert i S) → ¬ g (insert i S)
  low : ∀ S i j, i ≠ j → ¬ f S → ¬ g S → f (insert i S) → ¬ f (insert j S)
  high : ∀ S i j, i ≠ j → f S → g S → ¬ f (S.erase i) → f (S.erase j)

variable {f g : Finset ι → Prop}

lemma persist (F : Rules f g) (G : Rules g f) {S : Finset ι} (yes : f S) (no : ¬ g S)
    (i z : ι) (hi : i ∈ S) (hz : z ∉ S) (off : ¬ f (S.erase i)) :
    ¬ f ((insert z S).erase i) := by
  have e : z ≠ i := by rintro rfl; contradiction
  have ng : ¬ g (S.erase i) := fun h => no (G.mono (erase_subset _ _) h)
  have on : f (insert i (S.erase i)) := by rwa [insert_erase hi]
  rw [erase_insert_of_ne e]
  exact F.low _ i z e.symm off ng on

lemma single_drop (F : Rules f g) (G : Rules g f)
    (S : Finset ι) (h : f S) (i j : ι) (ne : i ≠ j)
    (ni : ¬ f (S.erase i)) (nj : ¬ f (S.erase j)) : False := by
  have hi : i ∈ S := by
    by_contra e
    exact ni (by rwa [erase_eq_of_notMem e])
  have hj : j ∈ S := by
    by_contra e
    exact nj (by rwa [erase_eq_of_notMem e])
  have more (T : Finset ι) :
      ¬ f ((T ∪ S).erase i) ∧ ¬ f ((T ∪ S).erase j) := by
    induction T using Finset.induction_on with
    | empty => simpa using And.intro ni nj
    | @insert z T nz ih =>
      rw [insert_union]
      by_cases mem : z ∈ T ∪ S
      · rwa [insert_eq_of_mem mem]
      have sub : S ⊆ T ∪ S := subset_union_right
      have y := F.mono sub h
      have n : ¬ g (T ∪ S) := fun w => ih.2 (F.high _ i j ne y w ih.1)
      exact ⟨persist F G y n i z (sub hi) mem ih.1, persist F G y n j z (sub hj) mem ih.2⟩
  have t := more univ
  rw [show (univ : Finset ι) ∪ S = univ by ext; simp] at t
  exact t.2 (F.high _ i j ne F.top G.top t.1)

lemma witness (F : Rules f g) (G : Rules g f)
    (S : Finset ι) (h : f S) : ∃ i ∈ S, f {i} := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have n : S.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl; exact F.bot h)
    obtain ⟨i,hi⟩ := n
    by_cases e : S = {i}
    · exact ⟨i,hi,e ▸ h⟩
    obtain ⟨j,hj,ne⟩ : ∃ j ∈ S, j ≠ i := by
      by_contra! bad
      apply e
      ext j
      simp only [mem_singleton]
      exact ⟨bad j,fun a => a.symm ▸ hi⟩
    have reduce (k : ι) (hk : k ∈ S) (h' : f (S.erase k)) : ∃ i ∈ S, f {i} := by
      obtain ⟨a,ha,ok⟩ := ih _ (erase_ssubset hk) h'
      exact ⟨a, mem_of_mem_erase ha,ok⟩
    by_cases w : f (S.erase i)
    · exact reduce i hi w
    by_cases v : f (S.erase j)
    · exact reduce j hj v
    exact (single_drop F G S h i j ne.symm w v).elim

lemma literal (F : Rules f g) (G : Rules g f) :
    ∃ i : ι, ∀ S : Finset ι, f S ↔ i ∈ S := by
  obtain ⟨i,_,a⟩ := witness F G _ F.top
  refine ⟨i, fun S => ⟨fun h => ?_, fun hi => F.mono (singleton_subset_iff.mpr hi) a⟩⟩
  obtain ⟨j,hj,b⟩ := witness F G S h
  by_cases e : i = j
  · exact e.symm ▸ hj
  exact (F.low ∅ i j e F.bot G.bot a b).elim

end USquare

theorem ulam_pivot_literals {ι : Type} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → Prop) (F : USquare.Rules f g) (G : USquare.Rules g f) :
    ∃ i j : ι, i ≠ j ∧ (∀ S, f S ↔ i ∈ S) ∧ (∀ S, g S ↔ j ∈ S) := by
  obtain ⟨i,a⟩ := USquare.literal F G
  obtain ⟨j,b⟩ := USquare.literal G F
  refine ⟨i,j,?_,a,b⟩
  rintro rfl
  exact F.edge ∅ i F.bot G.bot ((a _).mpr (mem_insert_self _ _)) ((b _).mpr (mem_insert_self _ _))
