import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinTwoShareBound
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_twin_raise_minimum

Topic: fair_division   Node: 52cfcada2111

Provenance: helper lemma. OP-7, IN-3967. Application of efx_twin_two_share_bound at a unique minimum. Replaces the draft argument attempting to construct an EFX solution from equality of the ordinary maximin share and the free-triple maximum.

Take three positive additive helper rows and a positive additive comparison row w on finitely many goods. Call a triple of disjoint sets free when two distinct helpers divide all remaining goods in mutual EFX and cover every one-good deletion of each free set. The pair of helpers may be chosen. If a given five-way partition has a unique least part for w, some free triple has all three parts strictly better for w than this least part.
-/

open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_raise_minimum {m : ℕ} {u : Rows m} {w : Row m} {T A B J L : Bag m}
    (hu : ∀ i, Pos (u i)) (hw : Pos w)
    (e : Pack L T A B J) (high : EfxTwin.V w T < EfxTwin.V w L)
    (ha : EfxTwin.V w T < EfxTwin.V w A) (hb : EfxTwin.V w T < EfxTwin.V w B)
    (hj : EfxTwin.V w T < EfxTwin.V w J) :
    ∃ X Y Z, Free u X Y Z ∧ EfxTwin.V w T < EfxTwin.V w X ∧
      EfxTwin.V w T < EfxTwin.V w Y ∧ EfxTwin.V w T < EfxTwin.V w Z := by
  by_contra! fail
  have cap : Cap u w (EfxTwin.V w T) := fun X Y Z f x y z => (fail X Y Z f x y).not_gt z
  have more (X : Bag m) (h : X ∈ ({L,A,B,J} : Finset (Bag m))) : EfxTwin.V w T < EfxTwin.V w X := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨D,hd,low⟩ := efx_twin_two_share_bound hu hw cap e (fun X h => (more X h).le)
  linarith only [low,more D hd]
