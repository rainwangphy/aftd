import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BivaluedMultiplicityInput
import AFTD.Kb.Tcs.Ks2InstanceCodeInjective
import AFTD.Kb.Tcs.NatSelfDelimitingCodePrefixFree
import AFTD.Kb.Tcs.RatSelfDelimitingCodePrefixFree
import AFTD.Kb.Tcs.RatSelfDelimitingCode
import AFTD.Kb.Tcs.NatSelfDelimitingCode

/-!
# bivalued_multiplicity_input_prefix_free

Topic: fair_division   Node: dbb9ed71585f

Provenance: helper lemma. OP-4779, sanity check for the input encoding in the binary version of arXiv:2612.48002 §8.

Equality of two encoded instances with arbitrary trailing bit strings forces equal dimensions, equal multiplicities and valuations after transport, and equal trailers.
-/

theorem bivalued_multiplicity_input_prefix_free {n k n' k' : ℕ}
    (m : Fin k → ℕ) (v : Fin n → Fin k → ℚ)
    (m' : Fin k' → ℕ) (v' : Fin n' → Fin k' → ℚ)
    (s t : List Bool)
    (h : bivalued_multiplicity_input m v ++ s = bivalued_multiplicity_input m' v' ++ t) :
    n = n' ∧ k = k' ∧ HEq m m' ∧ HEq v v' ∧ s = t := by
  simp only [bivalued_multiplicity_input, List.append_assoc] at h
  obtain ⟨rfl, h⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  obtain ⟨rfl, h⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  obtain ⟨eq, h⟩ := ks2_flat_code_prefix _ nat_self_delimiting_code_prefix_free
    (List.ofFn m) (List.ofFn m') _ _ (by simp) h
  let row := fun a : Fin k → ℚ => (List.ofFn a).flatMap rat_self_delimiting_code
  have rows (a b : Fin k → ℚ) (x y : List Bool) (e : row a ++ x = row b ++ y) :
      a = b ∧ x = y := by
    obtain ⟨ab,xy⟩ := ks2_flat_code_prefix _ rat_self_delimiting_code_prefix_free
      (List.ofFn a) (List.ofFn b) x y (by simp) e
    exact ⟨List.ofFn_injective ab, xy⟩
  obtain ⟨vv, st⟩ := ks2_flat_code_prefix row rows (List.ofFn v) (List.ofFn v') s t (by simp) h
  exact ⟨rfl, rfl, heq_of_eq (List.ofFn_injective eq), heq_of_eq (List.ofFn_injective vv), st⟩
