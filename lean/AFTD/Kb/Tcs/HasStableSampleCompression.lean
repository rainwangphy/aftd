import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample

/-!
# has_stable_sample_compression

Topic: learning   Node: 2403fb4e2ad6

Provenance: formalization of a published result. Source: arXiv:2612.23478, Section A.1, condition (23): stable schemes of size k, improper reconstruction allowed. Written with the reconstruction as a function A of the sample; side information is dispensable for stable schemes, as that section shows.

For a class H of functions X → Bool and a natural number k, has_stable_sample_compression H k says that there is a map A : Finset (X × Bool) → X → Bool such that for every S with is_realizable_sample H S, first A S e.1 = e.2 for every e in S, and second there is C ⊆ S with C.card ≤ k such that A R = A S for every finite set R with C ⊆ R and R ⊆ S.
-/

def has_stable_sample_compression {X : Type*} (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ A : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool), is_realizable_sample H S →
    (∀ e ∈ S, A S e.1 = e.2) ∧
      ∃ C ⊆ S, C.card ≤ k ∧ ∀ R : Finset (X × Bool), C ⊆ R → R ⊆ S → A R = A S
