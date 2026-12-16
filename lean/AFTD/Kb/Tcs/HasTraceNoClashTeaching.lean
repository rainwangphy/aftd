import AFTD.Prelude

/-!
# has_trace_no_clash_teaching

Topic: learning   Node: eb0c3b4524b6

Provenance: original. Related work: AFTD open problem OP-3800 (a question raised here, building on arXiv:2612.23478, Lemma 39 and Theorem 2); the non-clashing teaching dimension of arXiv:2612.23478, Section 1.1, bounded on every coordinate projection.

For a class H of functions X → Bool and a natural number p, has_trace_no_clash_teaching H p says that for every finite set U of points of X there is a map T : (U → Bool) → Finset U such that, writing H|U for the set of restrictions to U of members of H, (T g).card ≤ p for every g in H|U, and for all g, h in H|U with g ≠ h there is x in U lying in T g or in T h with g x ≠ h x.
-/

def has_trace_no_clash_teaching {X : Type*} (H : Set (X → Bool)) (p : ℕ) : Prop :=
  ∀ U : Finset X, ∃ T : (U → Bool) → Finset U,
    (∀ g ∈ U.restrict '' H, (T g).card ≤ p) ∧
      ∀ g ∈ U.restrict '' H, ∀ h ∈ U.restrict '' H, g ≠ h →
        ∃ x : U, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x
