import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_copy_family

Topic: combinatorics   Node: e1a6977ec5a7

Provenance: helper lemma. OP-3598. Abstract deletion condition for bonsai_copy_hook_polynomial. Fixed lists of branches with arbitrary root multiplicities motivate experiments 66159 and 66174.

A family of rooted ancestor orders indexed by d natural multiplicities. At any index and coordinate i, tag the vertices so that retaining any subset I of the first a(i) tags, together with all vertices tagged at least a(i), induces an ancestor-closed copy of the family member with multiplicity i replaced by |I|.
-/

def bonsai_copy_family {d : ℕ} (n : (Fin d → ℕ) → ℕ)
    (A : ∀ a, Fin (n a) → Fin (n a) → Prop) : Prop :=
  (∀ a, is_bonsai_ancestor_order (A a)) ∧
  ∀ a (i : Fin d), ∃ tag : Fin (n a) → ℕ, ∀ I : Finset ℕ, I ⊆ Finset.range (a i) →
    ∃ e : Fin (n (Function.update a i I.card)) ↪ Fin (n a),
      (∀ x, (∃ y, e y = x) ↔ (tag x < a i → tag x ∈ I)) ∧
      (∀ x y, A (Function.update a i I.card) x y ↔ A a (e x) (e y)) ∧
      ∀ x y, A a x (e y) → ∃ w, e w = x
