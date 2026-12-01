import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree

/-!
# not_matroid_hidden_anchored_distinct_two_queries

Topic: algorithms   Node: 3c9e86e18128

Provenance: original. Related work: refutes `matroid_hidden_anchored_distinct_two_queries`

The statement `matroid_hidden_anchored_distinct_two_queries` is false: For two anchors and two rows, both rows can have the first color; the two tests pass although the multiplicities are not one each.
-/

theorem not_matroid_hidden_anchored_distinct_two_queries : ¬ (∀ (k : ℕ) (hk : 2 ≤ k) (x y : Fin k) (hxy : x ≠ y)
    (g : Fin k → Option (Fin k)) (o : Finset (Fin k ⊕ Fin k) → Bool)
    (raw : ∀ Q, o Q=true ↔ (Finset.univ.filter fun z : Fin k => Sum.inl z ∈ Q ∧
      ∀ i : Fin k, g i=some z → Sum.inr i ∈ Q).card ≤ 1),
    let Qx : Finset (Fin k ⊕ Fin k) :=
      (Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr x}
    let Qy : Finset (Fin k ⊕ Fin k) :=
      (Finset.univ : Finset (Fin k)).image Sum.inl ∪ {Sum.inr y}
    (o Qx=true ∧ o Qy=true) ↔ ∀ c : Fin k, (Finset.univ.filter fun i => g i=some c).card=1
) := by
  intro h
  let g : Fin 2 → Option (Fin 2) := fun _ => some 0
  let o (Q : Finset (Fin 2 ⊕ Fin 2)) : Bool :=
    decide ((Finset.univ.filter fun z : Fin 2 => Sum.inl z ∈ Q ∧
      ∀ i : Fin 2, g i=some z → Sum.inr i ∈ Q).card ≤ 1)
  have raw : ∀ Q, o Q=true ↔ (Finset.univ.filter fun z : Fin 2 => Sum.inl z ∈ Q ∧
      ∀ i : Fin 2, g i=some z → Sum.inr i ∈ Q).card ≤ 1 := by
    intro Q
    simp [o]
  have claim := h 2 (by decide) 0 1 (by decide) g o raw
  dsimp only at claim
  have positive :
      o ((Finset.univ : Finset (Fin 2)).image Sum.inl ∪ {Sum.inr (0 : Fin 2)})=true ∧
      o ((Finset.univ : Finset (Fin 2)).image Sum.inl ∪ {Sum.inr (1 : Fin 2)})=true := by
    decide
  have exact_count := (claim.mp positive) 0
  have actual_count : (Finset.univ.filter fun i : Fin 2 => g i=some 0).card=2 := by decide
  omega
