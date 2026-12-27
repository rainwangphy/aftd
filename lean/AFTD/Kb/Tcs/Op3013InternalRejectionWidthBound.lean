import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.IsLanguageDecomposition
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover

/-!
# op_3013_internal_rejection_width_bound

Topic: automata   Node: 5c2c02446862

Provenance: original. Related work: OP-3013, arXiv:2612.05989 Section 5 and Appendix D.1.2. The non-safety linear case of Claim D.1(b) uses a quadratic times logarithmic upper bound. The natural counter represents the chain, with all positions above n rejecting.

For every finite alphabet α, language L over α, transition f from a natural state and a letter to a natural state, set F of natural states, and natural numbers n and d, assume that a word belongs to L exactly when its left fold with f from zero ends in F. Assume that f advances by at least one at every state on every letter, n belongs to F, every element of F is at most n, d is less than n and outside F, and for each letter a some i less than n has f i a different from i+1. If the index of L equals n+2, then there exists a finite set S of languages decomposing L with cardinality at most n+1+(d+1)*(n+1-d), and the width of L is at most n+1+(d+1)*(n+1-d).
-/

theorem op_3013_internal_rejection_width_bound {α : Type} [Finite α]
    (L : Language α) (f : ℕ → α → ℕ) (F : Set ℕ) (n d : ℕ)
    (hL : ∀ w : List α, w ∈ L ↔ w.foldl f 0 ∈ F)
    (hf : ∀ q a, q+1 ≤ f q a)
    (hn : n ∈ F) (hF : ∀ q ∈ F, q ≤ n)
    (hd : d < n) (hr : d ∉ F)
    (hs : ∀ a, ∃ i < n, f i a ≠ i+1)
    (hi : myhill_nerode_index L = n+2) :
    (∃ S : Finset (Language α), is_language_decomposition L S ∧
      S.card ≤ n+1+(d+1)*(n+1-d)) ∧ language_width L ≤ n+1+(d+1)*(n+1-d) := by
  classical
  obtain ⟨B,hB,hBc,hBs,hBr⟩ := op_3013_progress_base_cover f n F hf hn hF
  obtain ⟨G,hGc,hGs,hGr⟩ := op_3013_single_wait_residual_cover f n d hd hf hs
  have hcard := (Finset.card_union_le B G).trans (Nat.add_le_add hBc hGc)
  have hdec : is_language_decomposition L (B ∪ G) := by
    refine ⟨hB.mono Finset.subset_union_left,?_,?_⟩
    · intro K h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨reg,s,_⟩ := hBs K h
        exact ⟨reg,by omega⟩
      · obtain ⟨reg,s,_⟩ := hGs K h
        exact ⟨reg,by omega⟩
    · intro w
      rw [hL]
      constructor
      · intro hw K h
        rcases Finset.mem_union.mp h with h|h
        · exact (hBs K h).2.2 w hw
        · exact (hGs K h).2.2 w (hF _ hw) (fun e => hr (e ▸ hw))
      · intro hall
        by_contra bad
        obtain ⟨hl,hp⟩ := hBr w bad (fun K h => hall K (Finset.mem_union_left _ h))
        obtain ⟨K,hk,hno⟩ := hGr w hl hp
        exact hno (hall K (Finset.mem_union_right _ hk))
  refine ⟨⟨_,hdec,hcard⟩,le_trans ?_ hcard⟩
  unfold language_width
  exact Nat.sInf_le ⟨B ∪ G,rfl,hdec⟩
