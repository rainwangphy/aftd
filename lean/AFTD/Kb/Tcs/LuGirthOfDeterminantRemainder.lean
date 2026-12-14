import AFTD.Prelude
import AFTD.Kb.Tcs.LuDeterminantScreenTransfer
import AFTD.Kb.Tcs.LuGirthOfSieveRemainder
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuLayerGrowth

/-!
# lu_girth_of_determinant_remainder

Topic: graphs   Node: 31fdeec6461e

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. The paper proves the characteristic-two theorem. In odd characteristic the half-word criterion of arXiv:2611.16470 and the AFTD quadratic root method motivate a univariate criterion for all dimensions using Frobenius determinants. Compare https://ems.press/journals/rsmup/articles/13549914 for the determinant technique.

Let F be a finite field of odd order q. Let n,k be natural numbers with n≥5, k≥2 and either k+4=2n or k+5=2n. Take K,z in F with K≠0 and, if n is even, z²=−K. Set m=LUMark.compressedWidth n. If the polynomial X^(q^m)−X does not divide LUDet.certificate K z n in F[X], then the graph lazebnik_ustimenko_lambda_graph F k has girth 2n.
-/

open Polynomial LUCount Finset Classical LUMark LUDet in
theorem lu_girth_of_determinant_remainder {F : Type} [Field F] [Fintype F] (h2 : (2:F)≠0)
    {n k : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n)
    {K z : F} (hK : K≠0) (hz : n%2=0 → z*z= -K)
    (hout : ¬ (X^(Nat.card F^(compressedWidth n))-X) ∣ certificate K z n) :
    (lazebnik_ustimenko_lambda_graph F k).girth=2*n := by
  let m := compressedWidth n
  have hm : 2 ≤ m := by unfold m compressedWidth LUCount.c;omega
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero m := ⟨by omega⟩
  let E := FiniteField.Extension F p m
  let := Fintype.ofFinite E
  have he : Module.finrank F E=m := FiniteField.finrank_extension F p m
  exact lu_girth_of_sieve_remainder h2 hn hk hkn hK (fun e => ⟨z,(hz e).symm⟩)
    (lu_determinant_screen_transfer hn z hz he hout)
