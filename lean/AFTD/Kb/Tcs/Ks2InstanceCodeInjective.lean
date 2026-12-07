import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2InstanceCode
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.NatSelfDelimitingCodePrefixFree
import AFTD.Kb.Tcs.RatSelfDelimitingCode
import AFTD.Kb.Tcs.RatSelfDelimitingCodePrefixFree

/-!
# ks2_instance_code_injective

Topic: np_completeness   Node: 3ad26c6da114

Provenance: helper lemma. Original two-copy rotation reduction for OP-2182, arXiv:2611.27740, Section 4. The proof uses the precise scaled-rational frame encoding.

Equality of two encoded frame words implies equality of the rational parameters, dimensions and complete lists of scaled rational complex coordinate lists. Read the signed rational fields and the length-prefixed coordinate lists in succession.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_flat_code_prefix {A : Type*} (f : A → List Bool)
    (hf : ∀ a b x y, f a ++ x = f b ++ y → a = b ∧ x = y)
    (as bs : List A) (x y : List Bool) (hl : as.length = bs.length)
    (h : as.flatMap f ++ x = bs.flatMap f ++ y) : as = bs ∧ x = y := by
  induction as generalizing bs with
  | nil =>
    cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, hh⟩ := hf a b _ _ h
      obtain ⟨rfl, rfl⟩ := ih bs (by simpa using hl) hh
      exact ⟨rfl, rfl⟩

theorem ks2_instance_code_injective (a b : ℚ) (d e : ℕ)
    (u v : List (ℚ × List (ℚ × ℚ))) (h : ks2_instance_code a d u = ks2_instance_code b e v) :
    a = b ∧ d = e ∧ u = v := by
  let z := fun p : ℚ × ℚ => rat_self_delimiting_code p.1 ++ rat_self_delimiting_code p.2
  have hz (p q : ℚ × ℚ) (x y : List Bool) (hh : z p ++ x = z q ++ y) : p = q ∧ x = y := by
    simp only [z, List.append_assoc] at hh
    obtain ⟨h1, hh⟩ := rat_self_delimiting_code_prefix_free _ _ _ _ hh
    obtain ⟨h2, hh⟩ := rat_self_delimiting_code_prefix_free _ _ _ _ hh
    exact ⟨Prod.ext h1 h2, hh⟩
  let f := fun p : ℚ × List (ℚ × ℚ) => rat_self_delimiting_code p.1 ++
    nat_self_delimiting_code p.2.length ++ p.2.flatMap z
  have hf (p q : ℚ × List (ℚ × ℚ)) (x y : List Bool) (hh : f p ++ x = f q ++ y) :
      p = q ∧ x = y := by
    simp only [f, List.append_assoc] at hh
    obtain ⟨h1, hh⟩ := rat_self_delimiting_code_prefix_free _ _ _ _ hh
    obtain ⟨hl, hh⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ hh
    obtain ⟨h2, hh⟩ := ks2_flat_code_prefix z hz _ _ _ _ hl hh
    exact ⟨Prod.ext h1 h2, hh⟩
  unfold ks2_instance_code at h
  simp only [List.append_assoc] at h
  obtain ⟨hd, h⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  obtain ⟨ha, h⟩ := rat_self_delimiting_code_prefix_free _ _ _ _ h
  obtain ⟨hl, h⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  exact ⟨ha, hd, (ks2_flat_code_prefix f hf u v [] [] hl (by simpa [f,z] using h)).1⟩
