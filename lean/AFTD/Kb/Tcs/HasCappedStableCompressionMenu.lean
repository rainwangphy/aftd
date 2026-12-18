import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample

/-!
# has_capped_stable_compression_menu

Topic: learning   Node: 830aad493fa9

Provenance: formalization of a published result. Source: OP-3956

For a binary concept class H on X and natural numbers m, c, w, has_capped_stable_compression_menu H m c w states that there exist m prediction rules A_j : Finset (X × Bool) → X → Bool such that for every H-realizable sample S, each rule A_j extends S, and there exist certificates C_j ⊆ S with |C_j| ≤ c and ∑_j |C_j| ≤ w such that A_j(R) = A_j(S) whenever C_j ⊆ R ⊆ S.
-/

/-- A menu of m stable prediction rules with per-rule certificate cap c and total certificate size cap w. -/
def has_capped_stable_compression_menu {X : Type*} (H : Set (X → Bool)) (m c w : ℕ) : Prop :=
  ∃ A : Fin m → Finset (X × Bool) → X → Bool,
    ∀ S : Finset (X × Bool), is_realizable_sample H S →
      (∀ j : Fin m, ∀ e ∈ S, A j S e.1 = e.2) ∧
        ∃ C : Fin m → Finset (X × Bool),
          (∀ j : Fin m, C j ⊆ S ∧ (C j).card ≤ c) ∧
          (∑ j, (C j).card) ≤ w ∧
          ∀ (j : Fin m) (R : Finset (X × Bool)), C j ⊆ R → R ⊆ S → A j R = A j S
