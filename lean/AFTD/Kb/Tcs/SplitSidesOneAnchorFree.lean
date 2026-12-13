import AFTD.Prelude

/-!
# split_sides_one_anchor_free

Topic: combinatorics   Node: 070e1d6ff832

Provenance: helper lemma. step towards near_quadratic_packing_two_weakly_compatible_splits

A finite family S of sides of unordered splits of Fin n is one-anchor-free (it avoids the forbidden configuration F₁ = {12|345, 13|245, 14|235, 15|234}) if there is no anchor point p and no four-element set A avoiding p such that, for each a in A, some side B of S has exactly one element of A on p's side, namely a. Formally: for each a in A there is B in S with, for every b in A, b agreeing with p about membership in B exactly when b = a. The condition only involves the agreement relation "b ∈ B ↔ p ∈ B" for both b and p simultaneously, so it is invariant under replacing a side by its complement: it is a property of the underlying split system.
-/

/-- A family of split sides avoids the one-anchor forbidden configuration F₁ (anchor p plus four private elements). -/
def split_sides_one_anchor_free {n : ℕ} (S : Finset (Finset (Fin n))) : Prop := ¬ ∃ (p : Fin n) (A : Finset (Fin n)), p ∉ A ∧ A.card = 4 ∧
    ∀ a ∈ A, ∃ B ∈ S, ∀ b ∈ A, ((b ∈ B ↔ p ∈ B) ↔ b = a)
