import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryErasureRank

/-!
# binary_erasure_rank_mono

Topic: information   Node: 1efcfea13318

Provenance: helper lemma. PR-3003, arXiv:2612.27233, Lemma V.9 (Rank and nullity), equation (33). Proof step.

For any binary linear code H of length n, its dimension after restriction to R is at most |R| for every set of coordinates R, and is monotone under inclusion of R.
-/

theorem binary_erasure_rank_mono {n : ℕ} (H : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (∀ R, binary_erasure_rank H R ≤ R.card) ∧ Monotone (binary_erasure_rank H) := by
  constructor
  · intro R
    unfold binary_erasure_rank
    refine (Submodule.finrank_le _).trans ?_
    simp [Module.finrank_pi]
  · intro R S h
    let i : R → S := fun x => ⟨x.val,h x.property⟩
    let f := LinearMap.funLeft (ZMod 2) (ZMod 2) (fun x : S => (x : Fin n))
    let g := LinearMap.funLeft (ZMod 2) (ZMod 2) i
    have e : LinearMap.funLeft (ZMod 2) (ZMod 2) (fun x : R => (x : Fin n)) = g.comp f := by
      ext x y
      rfl
    unfold binary_erasure_rank
    rw [e,Submodule.map_comp]
    exact Submodule.finrank_map_le _ _
