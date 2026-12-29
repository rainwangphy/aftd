import AFTD.Prelude

/-!
# generalized_davenport_three_sequence

Topic: elementary_number_theory   Node: 2b1fb07d822a

Provenance: formalization of a published result. Source: arXiv:2612.32250 Lemma 7.1

The sequence S over (ZMod n)^3 defined by e₁ repeated n - 1 times, e₂ repeated n - 1 times, e₃ repeated n - 1 times, e₁ + e₂ repeated (n - 1) / 2 times, e₁ + e₃ repeated (n - 1) / 2 times, and e₂ + e₃ repeated (n - 1) / 2 + 1 times, where e₁, e₂, e₃ is the standard basis.
-/

/-- The candidate sequence S over (ZMod n)^3 for Lemma 7.1 of arXiv:2612.32250. -/
def generalized_davenport_three_sequence (n : ℕ) : Multiset (Fin 3 → ZMod n) :=
  let e₁ : Fin 3 → ZMod n := Pi.single 0 1
  let e₂ : Fin 3 → ZMod n := Pi.single 1 1
  let e₃ : Fin 3 → ZMod n := Pi.single 2 1
  let g₁ : Fin 3 → ZMod n := e₁ + e₂
  let g₂ : Fin 3 → ZMod n := e₁ + e₃
  let g₃ : Fin 3 → ZMod n := e₂ + e₃
  let h := (n - 1) / 2
  Multiset.replicate (n - 1) e₁ +
  Multiset.replicate (n - 1) e₂ +
  Multiset.replicate (n - 1) e₃ +
  Multiset.replicate h g₁ +
  Multiset.replicate h g₂ +
  Multiset.replicate (h + 1) g₃
