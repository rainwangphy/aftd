import AFTD.Prelude

/-!
# flat_transverse_pair

Topic: quantum   Node: 21990a4ec0c8

Provenance: helper lemma. OP-4076, simultaneous flatness and transverse tangent hypotheses.

For natural r,m, real c and families A,B of m complex r by r matrices, flat_transverse_pair A B c means that the Aᵢ are traceless Hermitian, trace(Aᵢ Aⱼ)=δᵢⱼ, and ∑ᵢ(xᴴ Aᵢ x)²=c(xᴴ x)² for all complex columns x. Also each Bᵢ is traceless Hermitian, trace(Aᵢ Bⱼ)=0 for all i,j, and ∑ᵢ(AᵢBᵢ−BᵢAᵢ)=0.
-/

def flat_transverse_pair {r m : ℕ} (A B : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) : Prop :=
  (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
  (∀ i j, (A i * A j).trace = if i = j then 1 else 0) ∧
  (∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
    (c:ℂ) * ((x.conjTranspose * x) () ())^2) ∧
  (∀ i, (B i).IsHermitian) ∧ (∀ i, (B i).trace = 0) ∧
  (∀ i j, (A i * B j).trace = 0) ∧ ∑ i, (A i * B i - B i * A i) = 0
