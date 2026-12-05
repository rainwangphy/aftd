import AFTD.Prelude

/-!
# admissible_five_row_support_profile

Topic: combinatorics   Node: 3194c86b9856

Provenance: helper lemma. Normalized minimal-cover support coordinates for the two optimizations in arXiv:2612.00371v1, Theorem 7.11.

On all subsets of five rows the masses belong to the unit interval. Nonempty supports of size at most three are allowed. Their masses sum to one on each row, and any two allowed supports covering all five rows have mass product zero.
-/

namespace FiveListSymmetricCertificate
open Finset
def classes : Finset (Finset (Fin 5)) := univ.filter (fun S => 0< S.card ∧ S.card≤ 3)
end FiveListSymmetricCertificate
open Finset FiveListSymmetricCertificate

def admissible_five_row_support_profile (x : Finset (Fin 5) → ℝ) : Prop := (∀ S, 0 ≤ x S ∧ x S ≤ 1) ∧ (∀ i : Fin 5, ∑ S ∈ FiveListSymmetricCertificate.classes.filter (fun S => i ∈ S), x S=1) ∧
  ∀ S ∈ FiveListSymmetricCertificate.classes, ∀ T ∈ FiveListSymmetricCertificate.classes, S ∪ T = Finset.univ → x S*x T=0
