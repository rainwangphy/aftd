import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.NoClashTeachingTwoQuadraticBound
import AFTD.Kb.Tcs.StableCompressionOfClassCardLtTwoPow

/-!
# stable_compression_trace_two_quadratic

Topic: learning   Node: 8deb2ae7451e

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Pull back the teaching map of the full projection and apply the sharp ordinary size bound followed by halving.

For a binary class H on n≥3 coordinates with projected no-clash teaching budget two, if 9n² < 8·2^(k+1)+4n, then there is a stable learner of size k. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset

theorem stable_compression_trace_two_quadratic {X : Type*} [Fintype X]
    (H : Set (X → Bool)) (k : ℕ) (n : 3 ≤ Fintype.card X)
    (ht : has_trace_no_clash_teaching H 2)
    (hk : 9*(Fintype.card X)^2 < 8*2^(k+1) + 4*Fintype.card X) :
    has_stable_sample_compression H k := by
  classical
  obtain ⟨T,hT,hN⟩ := ht univ
  let r : (X → Bool) → (↥(univ : Finset X) → Bool) := (univ : Finset X).restrict
  have a : 8*H.ncard + 4*Fintype.card X ≤ 9*(Fintype.card X)^2 := by
    refine no_clash_teaching_two_quadratic_bound H (fun h => (T (r h)).image Subtype.val)
      n (fun h hh => card_image_le.trans (hT _ ⟨h, hh, rfl⟩)) ?_
    intro g hg h hh hne
    have hr : r g ≠ r h := fun he => hne (funext fun x => congrFun he ⟨x, mem_univ x⟩)
    obtain ⟨x,hx,hd⟩ := hN _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩ hr
    exact ⟨x.val,hx.imp (mem_image_of_mem _) (mem_image_of_mem _),hd⟩
  apply stable_compression_of_class_card_lt_two_pow
  omega
