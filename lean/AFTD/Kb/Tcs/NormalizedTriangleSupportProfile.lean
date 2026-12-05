import AFTD.Prelude

/-!
# normalized_triangle_support_profile

Topic: combinatorics   Node: 6ba54b958307

Provenance: helper lemma. Normalized minimal-cover support coordinates for the two optimizations in arXiv:2612.00371v1, Theorem 7.11.

A four-row mass assignment takes values between zero and one on every subset. On each row the masses of allowed supports containing that row sum to one. Allowed supports are the nonempty subsets meeting rows 0, 1, and 2 in at most two places.
-/

namespace TriangleMomentCertificate
open Finset

def triangle : Finset (Fin 4) := {0,1,2}
def classes : Finset (Finset (Fin 4)) :=
  univ.filter (fun S => S.Nonempty ∧ (S ∩ triangle).card ≤ 2)
def actual := classes.erase ({3} : Finset (Fin 4))
end TriangleMomentCertificate
open Finset TriangleMomentCertificate

def normalized_triangle_support_profile (x : Finset (Fin 4) → ℝ) : Prop := (∀ S, 0 ≤ x S ∧ x S ≤ 1) ∧ ∀ i : Fin 4, ∑ S ∈ TriangleMomentCertificate.classes.filter (fun S => i ∈ S), x S = 1
