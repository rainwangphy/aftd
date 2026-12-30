import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselTournament
import AFTD.Kb.Tcs.CanonicalCarouselTournament
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.DigraphInduce

/-!
# carousel_induced_copy_count_eq_canonical

Topic: combinatorics   Node: 60b22e22ca06

Provenance: helper lemma. step towards odd_carousel_limit_forcing

For any natural k and host digraph T on Fin n, the number of induced copies of the circulant carousel tournament on ZMod (2k+1) equals the number of induced copies of the canonical carousel tournament on Fin (2k+1).
-/

/-- The number of induced copies of the carousel tournament carousel_tournament k equals the number of induced copies of the canonical carousel tournament canonical_carousel_tournament (2 * k + 1) in any host tournament. -/
theorem carousel_induced_copy_count_eq_canonical (k : ℕ) (n : ℕ)
    (T : Digraph (Fin n)) :
    digraph_induced_copy_count (carousel_tournament k) T =
      digraph_induced_copy_count (canonical_carousel_tournament (2 * k + 1)) T := by
  classical
  let e : Fin (2*k+1) ≃ ZMod (2*k+1) :=
    { toFun := fun i => (i.val : ZMod (2*k+1))
      invFun := fun x => ⟨x.val,ZMod.val_lt x⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  have adj (i j : Fin (2*k+1)) :
      (carousel_tournament k).Adj (e i) (e j) ↔
        (canonical_carousel_tournament (2*k+1)).Adj i j := by
    change _ ↔ (carousel_tournament ((2*k+1)/2)).Adj (i.val : ZMod (2*((2*k+1)/2)+1)) (j.val : ZMod (2*((2*k+1)/2)+1))
    generalize h : (2*k+1)/2 = p
    have : p = k := by omega
    clear h; subst p; rfl
  unfold digraph_induced_copy_count
  rw [ZMod.card,Fintype.card_fin]
  apply congrArg Finset.card
  ext X
  rw [Finset.mem_filter,Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨e.toEmbedding.trans f, fun i j => (hf (e i) (e j)).trans (adj i j)⟩
  rintro ⟨f,hf⟩
  refine ⟨e.symm.toEmbedding.trans f, fun i j => (hf (e.symm i) (e.symm j)).trans ?_⟩
  rw [← adj, e.apply_symm_apply, e.apply_symm_apply]
