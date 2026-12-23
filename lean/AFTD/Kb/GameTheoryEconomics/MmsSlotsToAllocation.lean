import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_slots_to_allocation

Topic: fair_division   Node: 1dbff3e33e31

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Given a packing of requests for the types of n positive agents, the goods can all be assigned so that each agent receives a superset of a win for its type.
-/

theorem mms_slots_to_allocation {ι : Type} {m n : ℕ} {W : ι → Finset (Fin m) → Prop} {T : Fin n → ι} (hn : 0 < n)
    (h : mms_pack_slots W ∅ Finset.univ (List.ofFn fun i => (T i,false))) :
    ∃ σ : Fin m → Fin n, ∀ i, ∃ S ⊆ bundle_of σ i, W (T i) S := by
  classical
  have get : ∀ {k : ℕ} (f : Fin k → ι) (M : Finset (Fin m)),
      mms_pack_slots W ∅ M (List.ofFn fun i => (f i,false)) →
      ∃ A : Fin k → Finset (Fin m), (∀ i, A i ⊆ M ∧ W (f i) (A i)) ∧
        Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro k
    induction k with
    | zero => exact fun _ _ _ => ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ k ih =>
      intro f M hf
      rw [List.ofFn_succ] at hf
      obtain ⟨S,hs,hw,_,hh⟩ := hf
      obtain ⟨A,ha,hp⟩ := ih (fun i => f i.succ) (M \ S) hh
      have hdis (i) : Disjoint (A i) S :=
        Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp ((ha i).1 hx)).2
      refine ⟨Fin.cons S A, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨hs,hw⟩
        | succ j => exact ⟨(ha j).1.trans Finset.sdiff_subset,(ha j).2⟩
      · intro i j he
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (he rfl).elim
        · exact (hdis _).symm
        · exact hdis _
        · exact hp (fun e => he (congrArg Fin.succ e))
  obtain ⟨A,ha,hp⟩ := get T _ h
  have assign (x : Fin m) : ∃ i, ∀ j, x ∈ A j → i = j := by
    by_cases hu : ∃ i, x ∈ A i
    · obtain ⟨i,hi⟩ := hu
      exact ⟨i,fun j hj => Classical.byContradiction fun hne =>
        Finset.disjoint_left.mp (hp hne) hi hj⟩
    exact ⟨⟨0, hn⟩,fun j hj => (hu ⟨j,hj⟩).elim⟩
  choose σ hs using assign
  exact ⟨σ,fun i => ⟨A i,fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hs x i hx⟩,(ha i).2⟩⟩
