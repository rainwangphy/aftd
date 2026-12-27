import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013TwoPassGate

/-!
# op_3013_linear_long_tail_cover

Topic: automata   Node: b62f153771e2

Provenance: helper lemma. Helper for OP-3013, arXiv:2612.05989 Section 5. Removes the remaining logarithm on the final band in op_3013_calibrated_residual.

There is a positive integer C such that for every finite alphabet, strictly advancing counter f on the natural numbers, natural letter labels t and d<n, there are at most C n admissible factors jointly rejecting all prepared words with positive D, certified suffix length d−r at least n−d−1, and terminal label in [r,d).
-/

theorem op_3013_linear_long_tail_cover :
    ∃ C : ℕ, 0 < C ∧ ∀ {α : Type} [Finite α] (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ),
      d < n → (∀ q a, q+1 ≤ f q a) →
      ∃ S : Finset (Language α), S.card ≤ C*n ∧
        (∀ K ∈ S, GateWidth.admissible f n d K) ∧
        ∀ (w : List α) (e r D : ℕ), GateWidth.Ready f t w n d e r D →
          0 < D → n-(d+1) ≤ d-r → ∀ hw : n+D < w.length,
          r ≤ t w[n+D] → t w[n+D] < d → ∃ K ∈ S, w ∉ K := by
  classical
  refine ⟨340, by decide, ?_⟩
  intro α _ f t n d hd hf
  let F : Set ℕ := {i | i ≤ n}
  obtain ⟨B,_,cB,vB,hit⟩ := op_3013_progress_base_cover f n F hf (show n ≤ n from le_rfl)
    (fun _ h => h)
  obtain ⟨G,cG,vG,tail⟩ := op_3013_full_path_long_tail_cover f t n d hd hf
  refine ⟨B ∪ G, (Finset.card_union_le _ _).trans (by omega), ?_, ?_⟩
  · intro K hk
    rcases Finset.mem_union.mp hk with h|h
    · exact ⟨(vB K h).1,(vB K h).2.1,fun w h' _ => (vB K h).2.2 w h'⟩
    exact vG K h
  intro w e r D ready pos big hw rt td
  by_contra! acc
  have grow (v : List α) (i : ℕ) : i+v.length ≤ v.foldl f i := by
    induction v generalizing i with
    | nil => simp
    | cons a v ih =>
      have h := ih (f i a)
      have := hf i a
      rw [List.foldl_cons,List.length_cons]
      omega
  have out : w.foldl f 0 ∉ F := by
    have := ready.len
    have := grow w 0
    change ¬ w.foldl f 0 ≤ n
    omega
  obtain ⟨_,pre⟩ := hit w out (fun K hk => acc K (Finset.mem_union_left G hk))
  obtain ⟨K,hk,hout⟩ := tail w e r D ready pre pos big hw rt td.le
  exact hout (acc K (Finset.mem_union_right B hk))
