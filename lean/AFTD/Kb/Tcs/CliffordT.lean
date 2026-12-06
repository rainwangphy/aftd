import AFTD.Prelude

/-!
# cliffordT

Topic: quantum   Node: c66d28087933

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (13), (16)

The i-th Clifford generator matrix T_i on the n-qubit computational basis (Fin n → Bool) → ℂ, acting as a bit flip at coordinate i with a sign (-1)^{s_i(x)} given by the parity of preceding bits.
-/

/-- The i-th Clifford generator matrix T_i on the n-qubit computational basis. -/
def cliffordT (n : ℕ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.of fun y x =>
    if y = Function.update x i (!x i) then
      (if (Finset.univ.filter (fun k : Fin n => k < i ∧ x k = true)).card % 2 = 1 then (-1 : ℂ) else 1)
    else 0
