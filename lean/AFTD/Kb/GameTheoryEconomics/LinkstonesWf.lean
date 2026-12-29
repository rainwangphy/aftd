import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinkstonesMove

/-!
# linkstones_wf

Topic: combinatorial_games   Node: ba16ac5ceb3f

Provenance: helper lemma. arXiv:2612.31793 Sec. 5 -- A New Combinatorial Game, LinkStones: Definition and Properties

For any finite type V with decidable equality and simple graph G on V, the converse of the LinkStones move relation (fun S' S => linkstones_move G S S') on Finset V is well-founded.
-/

/-- The converse of the LinkStones move relation is well-founded since the number of occupied vertices strictly increases on a finite vertex set. -/
lemma linkstones_wf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) :
    WellFounded (fun (S' S : Finset V) => linkstones_move G S S') := by
  let f : Finset V → ℕ := fun S => Fintype.card V - S.card
  have hwf : WellFounded (fun (a b : Finset V) => f a < f b) :=
    InvImage.wf f Nat.lt_wfRel.wf
  refine Subrelation.wf (r := fun (a b : Finset V) => f a < f b) ?_ hwf
  intro S' S h
  change Fintype.card V - S'.card < Fintype.card V - S.card
  rcases h with ⟨rfl, v, rfl⟩ | ⟨hne, hss, _⟩
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    simp
    omega
  · have hc : S.card < S'.card := Finset.card_lt_card hss
    have hcV' : S'.card ≤ Fintype.card V := Finset.card_le_univ S'
    omega
