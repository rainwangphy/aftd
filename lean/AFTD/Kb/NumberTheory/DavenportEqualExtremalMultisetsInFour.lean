import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportExtremalTriplesInFourEqual
import AFTD.Kb.NumberTheory.DavenportExtremalSupportSymmetryInjective
import AFTD.Kb.NumberTheory.IntSquareSymmetry

/-!
# davenport_equal_extremal_multisets_in_four

Topic: elementary_number_theory   Node: 07c95cebfd67

Provenance: helper lemma.

Two symmetry images of the same canonical extremal multiset with three-point supports contained in one four-point set are equal.
-/

theorem davenport_equal_extremal_multisets_in_four
    (m q : ℤ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : q < 2*m)
    (U : Finset (ℤ × ℤ)) (hU : U.card ≤ 4)
    (E s t : Multiset (ℤ × ℤ))
    (hE : E.toFinset = {(m,m),(-m,m-1),(m-q,-m)})
    (hs : s.toFinset.card = 3) (ht : t.toFinset.card = 3)
    (hsU : s.toFinset ⊆ U) (htU : t.toFinset ⊆ U)
    (e₁ e₂ f₁ f₂ : ℤˣ) (sw tw : Bool)
    (hseq : s = E.map (int_square_symmetry e₁ e₂ sw))
    (hteq : t = E.map (int_square_symmetry f₁ f₂ tw)) : s = t := by
  have hsF : ({(m,m),(-m,m-1),(m-q,-m)} : Finset (ℤ × ℤ)).image
      (int_square_symmetry e₁ e₂ sw) = s.toFinset := by
    rw [← hE, ← Multiset.toFinset_map, ← hseq]
  have htF : ({(m,m),(-m,m-1),(m-q,-m)} : Finset (ℤ × ℤ)).image
      (int_square_symmetry f₁ f₂ tw) = t.toFinset := by
    rw [← hE, ← Multiset.toFinset_map, ← hteq]
  have heq := davenport_extremal_triples_in_four_equal m q hm hq hqm e₁ e₂ f₁ f₂ sw tw U hU
    (by simpa [hsF] using hs) (by simpa [htF] using ht)
    (by simpa [hsF] using hsU) (by simpa [htF] using htU)
  have ⟨he₁,he₂,hsw⟩ := davenport_extremal_support_symmetry_injective m q hm hq hqm e₁ e₂ f₁ f₂ sw tw heq
  rw [he₁,he₂,hsw] at hseq
  exact hseq.trans hteq.symm
