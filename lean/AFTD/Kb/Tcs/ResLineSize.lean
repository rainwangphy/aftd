import AFTD.Prelude

/-!
# res_line_size

Topic: proof_complexity   Node: aa18151225b8

Provenance: formalization of a published result. Source: arXiv:2612.38111 §§2.1, 2.3. Explicit binary symbol count up to polynomial equivalence. Tree structure gives implicit premise references and multipliers are recoverable.

Binary tree node cost for a line D, a finite set (Finset) of pairs f=(a,b) of type (Fin n → ℚ) × ℚ, with implicit n : ℕ. The exact cost is one plus the sum over f in D of the following. Charge 1 + Nat.size(b.num.natAbs) + Nat.size(b.den) for the atom and its rational right side. Add a sum over i : Fin n, charging zero if a i = 0 and otherwise 1 + Nat.size(i.val + 1) + Nat.size((a i).num.natAbs) + Nat.size((a i).den). Here Nat.size counts binary digits with zero of size zero. The coefficient vector is sparse in this accounting.
-/

def res_line_size {n : ℕ} (D : Finset ((Fin n → ℚ) × ℚ)) : ℕ := 1 + ∑ f ∈ D, (1 + f.2.num.natAbs.size + f.2.den.size +
    ∑ i : Fin n, if f.1 i = 0 then 0 else
      1 + (i.val + 1).size + (f.1 i).num.natAbs.size + (f.1 i).den.size)
