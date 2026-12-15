import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ZonePairBlocker

/-!
# op3440_stitch_runs

Topic: graphs   Node: 865f79780b98

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Reassignment of disjoint runs and tests of the gate length conditions.

In a simple graph take n+1 distinct vertices in order and n pairwise disjoint sets avoiding all of them. Join each consecutive pair by a simple path whose internal vertices lie in the corresponding set. There is a simple path from the first to the last of length the sum of these lengths, supported on the given vertices and the union of the sets.
-/

set_option maxHeartbeats 3000000

open Finset in
theorem op3440_stitch_runs {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (x : Fin (n+1) → V) (hx : Function.Injective x) (F : Fin n → Set V)
    (hf : ∀ j k, x k ∉ F j) (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (R : ∀ j : Fin n, G.Walk (x j.castSucc) (x j.succ))
    (hr : ∀ j, (R j).IsPath)
    (hs : ∀ j z, z ∈ (R j).support → z = x j.castSucc ∨ z = x j.succ ∨ z ∈ F j) :
    ∃ P : G.Walk (x 0) (x (Fin.last n)), P.IsPath ∧ P.length = ∑ j, (R j).length ∧
      ∀ z ∈ P.support, (∃ i, z = x i) ∨ ∃ j, z ∈ F j := by
  induction n with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil,by simp,by simp,?_⟩
    intro z hz
    exact Or.inl ⟨0,by simpa using hz⟩
  | succ n ih =>
    obtain ⟨Q,hQ,he,hsub⟩ := ih (fun i => x i.succ)
      (fun i j h => Fin.succ_injective _ (hx h)) (fun i => F i.succ)
      (fun i j => hf _ _) (fun i j hij => hd _ _ (by simpa using hij))
      (fun j => R j.succ) (fun j => hr _) (fun j => hs _)
    refine ⟨(R 0).append Q, OP3440.join (hr 0) hQ ?_,?_,?_⟩
    · intro z hz hw
      rcases hs 0 z hz with h|h|h
      · rcases hsub z hw with ⟨i,hi⟩|⟨i,hi⟩
        · have e := hx (h.symm.trans hi)
          have := congrArg Fin.val e
          simp at this
        · exact (hf _ _ (h ▸ hi)).elim
      · exact h
      · rcases hsub z hw with ⟨i,hi⟩|⟨i,hi⟩
        · exact (hf _ _ (hi ▸ h)).elim
        · exact (Set.disjoint_left.mp (hd 0 i.succ (Fin.succ_ne_zero i).symm) h hi).elim
    · exact (SimpleGraph.Walk.length_append (R 0) Q).trans
        ((congrArg (fun l => (R 0).length + l) he).trans
          (Fin.sum_univ_succ (fun j => (R j).length)).symm)
    · intro z hz
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h|h
      · rcases hs 0 z h with he'|he'|he'
        · exact .inl ⟨_,he'⟩
        · exact .inl ⟨_,he'⟩
        · exact .inr ⟨_,he'⟩
      · rcases hsub z h with ⟨i,hi⟩|⟨i,hi⟩
        · exact .inl ⟨i.succ,hi⟩
        · exact .inr ⟨i.succ,hi⟩
