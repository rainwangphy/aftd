import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching

/-!
# trace_no_clash_teaching_of_stable_compression

Topic: learning   Node: deccd21fe92e

Provenance: formalization of a published result. Source: arXiv:2612.23478, Lemma 39, applied to the full samples on each subset U of the domain; the paper states it for the whole domain.

Let H be a class of functions X → Bool on a finite set X and k a natural number. If has_stable_sample_compression H k, then has_trace_no_clash_teaching H k. A sample is a finite set S of labelled examples (x,b) in X × Bool; it is realizable by H if some h in H has h(x) = b for every (x,b) in S. has_stable_sample_compression H k means: there is one map A from finite sets of labelled examples to functions X → Bool such that for every sample S realizable by H, A(S) agrees with every example of S, and some C ⊆ S with at most k examples satisfies A(R) = A(S) for every R with C ⊆ R ⊆ S. A(S) need not lie in H. has_trace_no_clash_teaching H p means: for every finite U ⊆ X separately, there is a map T from functions U → Bool to finite subsets of U such that, over the restrictions of members of H to U, every T(g) has at most p points and any two distinct restrictions g, h differ at some point of T(g) ∪ T(h).
-/

theorem trace_no_clash_teaching_of_stable_compression {X : Type*} [Fintype X] (H : Set (X → Bool)) (k : ℕ)
    (hs : has_stable_sample_compression H k) : has_trace_no_clash_teaching H k := by
  classical
  obtain ⟨A, hA⟩ := hs
  intro U
  let S : (U → Bool) → Finset (X × Bool) := fun g => U.attach.image (fun x => (x.1, g x))
  have mS (g : U → Bool) (e : X × Bool) : e ∈ S g ↔ ∃ h : e.1 ∈ U, g ⟨e.1, h⟩ = e.2 := by
    obtain ⟨x, b⟩ := e
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨y, rfl, h⟩; exact ⟨y.2, h⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨x, h⟩, rfl, h'⟩
  have hr : ∀ g ∈ U.restrict '' H, is_realizable_sample H (S g) := by
    rintro g ⟨f, hf, rfl⟩
    refine ⟨f, hf, fun e he => ?_⟩
    obtain ⟨_, h2⟩ := (mS _ e).1 he
    exact h2
  have key : ∀ g, ∃ C : Finset (X × Bool), g ∈ U.restrict '' H → C ⊆ S g ∧ C.card ≤ k ∧
      ∀ R, C ⊆ R → R ⊆ S g → A R = A (S g) := by
    intro g
    by_cases hg : g ∈ U.restrict '' H
    · obtain ⟨_, C, h1, h2, h3⟩ := hA _ (hr g hg); exact ⟨C, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hg⟩
  choose C hC using key
  refine ⟨fun g => U.attach.filter (fun x => x.1 ∈ (C g).image Prod.fst), ?_, ?_⟩
  · intro g hg
    refine le_trans ?_ ((Finset.card_image_le (s := C g) (f := Prod.fst)).trans (hC g hg).2.1)
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ (fun a _ b _ h => Subtype.ext h)
    intro x hx
    exact (Finset.mem_filter.1 hx).2
  · intro g hg h hh hne
    by_contra hcon
    push Not at hcon
    have agree : ∀ e ∈ C g ∪ C h, e ∈ S g ∧ e ∈ S h := by
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · have e1 := (hC g hg).1 he
        obtain ⟨hu, hv⟩ := (mS _ _).1 e1
        have := hcon ⟨e.1, hu⟩ (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_attach _ _, Finset.mem_image_of_mem _ he⟩))
        exact ⟨e1, (mS _ _).2 ⟨hu, this ▸ hv⟩⟩
      · have e1 := (hC h hh).1 he
        obtain ⟨hu, hv⟩ := (mS _ _).1 e1
        have := hcon ⟨e.1, hu⟩ (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_attach _ _, Finset.mem_image_of_mem _ he⟩))
        exact ⟨(mS _ _).2 ⟨hu, this.trans hv⟩, e1⟩
    have a1 := (hC g hg).2.2 (C g ∪ C h) Finset.subset_union_left (fun e he => (agree e he).1)
    have a2 := (hC h hh).2.2 (C g ∪ C h) Finset.subset_union_right (fun e he => (agree e he).2)
    apply hne
    funext x
    have b1 := (hA _ (hr g hg)).1 (x.1, g x) ((mS _ _).2 ⟨x.2, rfl⟩)
    have b2 := (hA _ (hr h hh)).1 (x.1, h x) ((mS _ _).2 ⟨x.2, rfl⟩)
    simp only at b1 b2
    rw [← b1, ← b2, ← a1, ← a2]
