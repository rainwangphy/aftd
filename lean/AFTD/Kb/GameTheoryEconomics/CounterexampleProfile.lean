import AFTD.Prelude

/-!
# counterexample_profile

Topic: social_choice   Node: d24dcd7c8e36

Provenance: formalization of a published result. Source: arXiv:2612.37812 Proof 5.18

The function counterexample_profile from Fin 12 to Finset (Fin 4) mapping voters 0, 1, 2 to {0}; voters 3, 4, 5 to {1}; voter 6 to {0, 2}; voter 7 to {1, 3}; voter 8 to {1, 2}; voter 9 to {0, 3}; and voters 10, 11 to {2, 3}.
-/

/-- The 12-voter profile on 4 candidates witnessing incompatibility of consistency and perfect representation. -/
def counterexample_profile : Fin 12 → Finset (Fin 4)
| 0 => {0}
| 1 => {0}
| 2 => {0}
| 3 => {1}
| 4 => {1}
| 5 => {1}
| 6 => {0, 2}
| 7 => {1, 3}
| 8 => {1, 2}
| 9 => {0, 3}
| 10 => {2, 3}
| 11 => {2, 3}
