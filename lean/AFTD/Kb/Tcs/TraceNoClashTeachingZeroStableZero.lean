import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching

/-!
# trace_no_clash_teaching_zero_stable_zero

Topic: learning   Node: 9861e440962f

Provenance: helper lemma. AFTD open problem OP-3800 (a question raised here, building on arXiv:2612.23478, Lemma 39 and Theorem 2); its case p = 0.

Let H be a nonempty class of functions X → Bool on a finite set X. If has_trace_no_clash_teaching H 0, then has_stable_sample_compression H 0. A sample is a finite set S of labelled examples (x,b) in X × Bool; it is realizable by H if some h in H has h(x) = b for every (x,b) in S. has_stable_sample_compression H k means: there is one map A from finite sets of labelled examples to functions X → Bool such that for every sample S realizable by H, A(S) agrees with every example of S, and some C ⊆ S with at most k examples satisfies A(R) = A(S) for every R with C ⊆ R ⊆ S. A(S) need not lie in H. has_trace_no_clash_teaching H p means: for every finite U ⊆ X separately, there is a map T from functions U → Bool to finite subsets of U such that, over the restrictions of members of H to U, every T(g) has at most p points and any two distinct restrictions g, h differ at some point of T(g) ∪ T(h).
-/

theorem trace_no_clash_teaching_zero_stable_zero {X : Type*} [Fintype X] (H : Set (X → Bool)) (hne : H.Nonempty)
    (ht : has_trace_no_clash_teaching H 0) : has_stable_sample_compression H 0 := by
  classical
  obtain ⟨f, hf⟩ := hne
  have huniq : ∀ g ∈ H, g = f := by
    intro g hg
    by_contra hgf
    obtain ⟨T, h1, h2⟩ := ht Finset.univ
    have hr : (Finset.univ : Finset X).restrict g ≠ (Finset.univ : Finset X).restrict f := by
      intro h
      exact hgf (funext fun x => congrFun h ⟨x, Finset.mem_univ x⟩)
    obtain ⟨x, hx, _⟩ := h2 _ ⟨g, hg, rfl⟩ _ ⟨f, hf, rfl⟩ hr
    have e1 := Finset.card_eq_zero.1 (Nat.le_zero.1 (h1 _ ⟨g, hg, rfl⟩))
    have e2 := Finset.card_eq_zero.1 (Nat.le_zero.1 (h1 _ ⟨f, hf, rfl⟩))
    rw [e1, e2] at hx
    simp at hx
  refine ⟨fun _ => f, fun S ⟨h, hh, hS⟩ => ⟨fun e he => ?_, ∅, Finset.empty_subset _, by simp, fun _ _ _ => rfl⟩⟩
  rw [← huniq h hh]; exact hS e he
