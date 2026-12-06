import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryCodeParityClassAvoidsOddDist

/-!
# op1056_binary_even_radius_next_colorable

Topic: combinatorics   Node: 8f388049268d

Provenance: helper lemma. Parity-class lemma already in the AFTD knowledge base.

For a binary Hamming product with at least one factor and an even radius, all pairs at the next distance can be colored with one plus the degree colors; hence every maximal code at that radius is liftable.
-/

theorem op1056_binary_even_radius_next_colorable (n r : ℕ) (hn : 1 ≤ n) (hr : Even r) :
    ∃ f : (Fin n → Fin 2) → Fin (n + 1),
      ∀ x y, hammingDist x y = r + 1 → f x ≠ f y := by
  refine ⟨fun x => ⟨(∑ i, x i).val, by have := (∑ i, x i).isLt; omega⟩, ?_⟩
  intro x y hdist hfeq
  have hodd : Odd (r + 1) := Even.add_odd hr odd_one
  have hsumeq : (∑ i, x i) = (∑ i, y i) := Fin.ext (by injection hfeq)
  exact binary_code_parity_class_avoids_odd_dist n (r + 1) hodd (∑ i, x i) x y rfl hsumeq.symm hdist
