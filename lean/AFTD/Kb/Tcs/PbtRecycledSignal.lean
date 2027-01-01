import AFTD.Prelude
import AFTD.Kb.Tcs.PbtPortSignal

/-!
# pbt_recycled_signal

Topic: quantum   Node: cc5d7740b4a7

Provenance: helper lemma. OP-4840, matrix-block contraction of the retained state in arXiv:2612.48981 §VII.4, proof of Proposition 11 and Eq. (46). The scaled first operator has squared Hilbert–Schmidt norm d^(n+2). Tracing the other receivers out of an unnormalized Bell vector outer product contributes d times the port signal. Consequently multiplying the normalized marginal by d^(n−1) leaves the factor 1/d².

For K : PbtOp (n+1) d and j : Fin n, return the sum of L_ab P_j L_ab† divided by d², where P_j = pbt_port_signal n d j. Each L_ab is the block of K with discarded port and old input fixed to a on rows and b on columns, tensored with the identity on the new input. Both indices run independently through Fin d × Fin d. For the scaled global Lüders operator this is d^(n−1) times the retained marginal with receiver j relabeled as the new input.
-/

open scoped MatrixOrder ComplexOrder Matrix

noncomputable def pbt_block {n d : ℕ} (K : PbtOp (n+1) d) (a b : Fin d × Fin d) : PbtOp n d :=
  Matrix.of fun x y => if x.2 = y.2 then
    K (Fin.cons a.1 x.1, a.2) (Fin.cons b.1 y.1, b.2) else 0

noncomputable def pbt_recycled_signal {n d : ℕ} (K : PbtOp (n+1) d) (j : Fin n) : PbtOp n d :=
  ((d : ℂ)^2)⁻¹ • ∑ a, ∑ b, pbt_block K a b * pbt_port_signal n d j * (pbt_block K a b)ᴴ
