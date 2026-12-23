import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_pack_family

Topic: fair_division   Node: 383c9770c7dd

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A packing of k unrestricted wins of one type inside M is equivalent to a family indexed by Fin k of pairwise disjoint winning subsets of M.
-/

theorem mms_pack_family {α ι : Type} [DecidableEq α] {W : ι → Finset α → Prop}
    {M : Finset α} {i : ι} {k : ℕ} :
    mms_pack_slots W ∅ M (List.replicate k (i,false)) ↔
    ∃ F : Fin k → Finset α, (∀ j, F j ⊆ M ∧ W i (F j)) ∧
      Pairwise (fun j l => Disjoint (F j) (F l)) := by
  induction k generalizing M with
  | zero =>
    exact ⟨fun _ => ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩,fun _ => trivial⟩
  | succ k ih =>
    rw [List.replicate_succ]
    constructor
    · rintro ⟨S,hs,hw,_,ht⟩
      obtain ⟨F,hf,hp⟩ := ih.mp ht
      have hd (j) : Disjoint (F j) S :=
        Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp ((hf j).1 hx)).2
      refine ⟨Fin.cons S F,?_,?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact ⟨hs,hw⟩
        | succ l => exact ⟨(hf l).1.trans Finset.sdiff_subset,(hf l).2⟩
      · intro j l hne
        cases j using Fin.cases <;> cases l using Fin.cases
        · exact (hne rfl).elim
        · exact (hd _).symm
        · exact hd _
        · exact hp (fun e => hne (congrArg Fin.succ e))
    · rintro ⟨F,hf,hp⟩
      refine ⟨F 0,(hf 0).1,(hf 0).2,by simp,ih.mpr ⟨fun j => F j.succ,?_,?_⟩⟩
      · intro j
        refine ⟨fun _ hx => Finset.mem_sdiff.mpr ⟨(hf j.succ).1 hx,?_⟩,(hf j.succ).2⟩
        exact Finset.disjoint_left.mp (hp (Fin.succ_ne_zero j)) hx
      · exact fun _ _ he => hp (Fin.succ_injective _ |>.ne he)
