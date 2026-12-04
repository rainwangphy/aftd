import AFTD.Prelude

/-!
# ccz_hyperstar_p1_parity_class

Topic: quantum_mechanics   Node: 16bb1338be5f

Provenance: helper lemma. step towards uniform_ccz_hyperstar_randomized_negativity_one

The parity class of a basis index p = ((z, alpha), beta) of the p = 1 hyperstar partial-transpose matrix: the triple (z, parity of the Hamming weight of alpha, parity of the Hamming weight of beta) in Fin 2 × Fin 2 × Fin 2.
-/

/-- Parity class (central bit, weight parity of the left branch, weight parity of the right branch) of a basis index. -/
def ccz_hyperstar_p1_parity_class (m : ℕ) (p : (Fin 2 × (Fin m → Fin 2)) × (Fin m → Fin 2)) : Fin 2 × Fin 2 × Fin 2 := (p.1.1,
   ⟨(Finset.univ.filter (fun i => p.1.2 i = 1)).card % 2, Nat.mod_lt _ (by norm_num)⟩,
   ⟨(Finset.univ.filter (fun i => p.2 i = 1)).card % 2, Nat.mod_lt _ (by norm_num)⟩)
