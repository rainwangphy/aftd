import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalFrameRealization
import AFTD.Kb.Tcs.SchurToroidalFiniteFrames
import AFTD.Kb.Tcs.IsToroidal
import AFTD.Kb.Tcs.ToroidalRank

/-!
# schur_toroidal_frame_interval

Topic: quantum   Node: c40e9a976ae2

Provenance: helper lemma. Helper for the range of attainable costs in OP-3980. Compare arXiv:2003.14405 §5.

For any valid anchored frame, every integer between the number of inputs and the number of selected projector entries occurs as the exact toroidal rank of a toroidal correlation matrix whose ordinary rank is the number of inputs, at any order at least the total number of input and test coordinates.
-/

open SC2303 Finset
open scoped ComplexOrder
set_option maxHeartbeats 1400000

theorem schur_toroidal_frame_interval {I K J : Type} [Fintype I] [Fintype K] [Fintype J]
    (F : Frame I K J) (hF : F.Valid) (n d : ℕ)
    (hn : Fintype.card I + Fintype.card K ≤ n)
    (hd : Fintype.card I ≤ d) (hj : d ≤ Fintype.card J) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ, (C.PosSemidef ∧ ∀ i,C i i = 1) ∧
      is_toroidal C ∧ C.rank = Fintype.card I ∧ toroidal_rank C = d := by
  classical
  have card : (univ.image F.sel).card = Fintype.card I := by
    rw [card_image_of_injective _ F.inj, card_univ]
  obtain ⟨s,hs,_,cs⟩ := exists_subsuperset_card_eq (subset_univ (univ.image F.sel))
    (card.trans_le hd) (by simpa only [card_univ] using hj)
  let m := n - (Fintype.card I + Fintype.card K)
  let G : Frame I (K ⊕ Fin m) s := {
    base := F.base
    test := {
      toFun x := Sum.elim (F.test x) (fun _ => x F.base)
      map_add' x y := by
        funext k
        cases k <;> simp
      map_smul' z x := by
        funext k
        cases k <;> simp }
    entry j := F.entry j.val
    sel i := ⟨F.sel i,hs (mem_image_of_mem F.sel (mem_univ i))⟩
    link := F.link }
  have sub : G.points ⊆ F.points := fun _ h => ⟨h.1,h.2.1,fun k => h.2.2 (.inl k)⟩
  have ext : F.points ⊆ G.points := by
    intro x hx
    refine ⟨hx.1,hx.2.1,?_⟩
    rintro (k|k)
    · exact hx.2.2 k
    · exact hx.2.1 _
  have good : G.Valid := by
    refine ⟨hF.1.subset sub,Fintype.linearIndependent_iff.mpr ?_⟩
    intro p hp
    apply Fintype.linearIndependent_iff.mp (hF.2.comp (fun j : s => j.val) Subtype.val_injective) p
    funext x
    have h := congrFun hp ⟨x.val,ext x.property⟩
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at h ⊢
    exact h
  have hd0 : 0 < d := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨F.base⟩) hd
  let e : Fin n ≃ I ⊕ (K ⊕ Fin m) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    unfold m
    omega)).symm
  exact schur_toroidal_frame_realization G good n d hd0 (by simpa using cs) e
