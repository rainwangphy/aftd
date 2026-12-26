import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPickAgainstMatching
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation

/-!
# mms_seventh_three_boards_four_colors

Topic: fair_division   Node: 3eb98e84c7e2

Provenance: helper lemma. OP-4106, IN-2833. Sharpness of the three-board obstruction, using mms_pick_against_matching. Local bid responses for subadditive_one_seventh_mms. See state/campaigns/subadditive_one_seventh_mms/response.md and arXiv:2612.31277 §3.

The four-loser hypothesis in mms_seventh_three_picking_boards is sharp. On four goods there is a monotone predicate for which singletons lose, four losing sets are necessary and sufficient to cover the goods, and four boards have all pairwise unions equal to the whole universe but every board loses moving second.
-/

open Finset
set_option maxHeartbeats 1500000

theorem mms_seventh_three_boards_four_colors :
    ∃ (W : Finset (Fin 4) → Prop) (A : Fin 4 → Finset (Fin 4)),
      Monotone W ∧ (∀ x, ¬ W {x}) ∧
      (∀ S T U, ¬ W S → ¬ W T → ¬ W U → ∃ x, x ∉ S ∧ x ∉ T ∧ x ∉ U) ∧
      (∃ G : Fin 4 → Finset (Fin 4), (∀ i, ¬ W (G i)) ∧ ∀ x, ∃ i, x ∈ G i) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ A i ∨ x ∈ A j) ∧
      ∀ i, ¬ MmsPicking.play (A i) W false := by
  let W (S : Finset (Fin 4)) := ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  let A (i : Fin 4) := univ.erase i
  have m : Monotone W := by
    rintro S T s ⟨x,u,y,v,n⟩
    exact ⟨x,s u,y,s v,n⟩
  have one (x) : ¬ W {x} := by simp [W]
  refine ⟨W,A,m,one,?_,⟨fun i => {i},one,fun x => ⟨x,mem_singleton_self _⟩⟩,?_,?_⟩
  · have atom (S) (h : ¬ W S) : ∃ a, ∀ x ∈ S, x = a := by
      by_cases n : S.Nonempty
      · obtain ⟨a,ha⟩ := n
        exact ⟨a,fun x hx => Classical.byContradiction fun ne => h ⟨x,hx,a,ha,ne⟩⟩
      exact ⟨0,fun x hx => (n ⟨x,hx⟩).elim⟩
    intro S T U s t u
    obtain ⟨a,r⟩ := atom S s
    obtain ⟨b,q⟩ := atom T t
    obtain ⟨c,p⟩ := atom U u
    have free : ∀ a b c : Fin 4, ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c := by decide
    obtain ⟨x,j,k,l⟩ := free a b c
    exact ⟨x,fun z => j (r x z),fun z => k (q x z),fun z => l (p x z)⟩
  · intro i j ne x
    simp only [A,mem_erase,mem_univ,and_true]
    grind
  intro i h
  have small : ∀ i x y z : Fin 4, x ≠ i → x ≠ i+1 → y ≠ i → y ≠ i+1 → z ≠ i → z ≠ i+1 →
      x ≠ y → x ≠ z → y=z := by
    intro u x y z
    have n : ∀ a : Fin 4, a + 1 ≠ a := by decide
    have := n u
    omega
  obtain ⟨S,_,⟨x,hx,y,hy,ne⟩,pair⟩ := mms_pick_against_matching _ W m (i+1)
    (fun _ _ => True) (fun _ _ t => t) (by
      simp only [A,mem_erase,mem_univ,and_true]
      rintro x ⟨u,v⟩ y ⟨a,b⟩ z ⟨c,d⟩ xy xz _ _
      exact small i x y z v u b a d c xy xz) h
  exact ne (pair x hx y hy trivial)
