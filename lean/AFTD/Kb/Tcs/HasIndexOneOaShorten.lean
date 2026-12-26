import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa

/-!
# has_index_one_oa_shorten

Topic: combinatorics   Node: 98bbdfc74391

Provenance: helper lemma. Shortening step for OP-4505 using the projection definition in arXiv:2612.40199, Section 1.

If an index-one array OA(t+1,k+1,v) exists, then an index-one array OA(t,k,v) exists.
-/

theorem has_index_one_oa_shorten {t k v : ℕ}
    (h : has_index_one_oa (t + 1) (k + 1) v) : has_index_one_oa t k v := by
  obtain ⟨hv, hk, A, hA⟩ := h
  let a : Fin v := ⟨0, by omega⟩
  let extend (r : Fin k → Fin v) : Fin (k + 1) → Fin v := Fin.cons a r
  refine ⟨hv, by omega, {r | extend r ∈ A}, ?_⟩
  intro c hc y
  let d : Fin (t+1) → Fin (k+1) := Fin.cons 0 (fun i => (c i).succ)
  have hd : Function.Injective d :=
    Fin.cons_injective_iff.mpr ⟨by simp, Fin.succ_injective k |>.comp hc⟩
  obtain ⟨r, ⟨hr, hy⟩, hu⟩ := hA d hd (Fin.cons a y)
  have hr0 : r 0 = a := hy 0
  let s (i : Fin k) := r i.succ
  have hs : extend s = r := by
    funext i
    cases i using Fin.cases with
    | zero => exact hr0.symm
    | succ j => simp [extend, s]
  refine ⟨s, ⟨show extend s ∈ A from hs.symm ▸ hr, fun i => ?_⟩, ?_⟩
  · simpa [s, d] using hy i.succ
  · rintro z ⟨hz, he⟩
    have ez : extend z = r := by
      refine hu _ ⟨hz, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp [d, extend, he]
    funext i
    simpa [extend, s] using congrFun ez i.succ
