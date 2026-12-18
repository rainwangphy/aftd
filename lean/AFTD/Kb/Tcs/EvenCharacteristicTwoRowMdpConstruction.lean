import AFTD.Prelude
import AFTD.Kb.Tcs.IsTwoRowMdpEncoder
import AFTD.Kb.Tcs.TwoRowMdpOutputPrefix
import AFTD.Kb.Tcs.MdpTwoStackedIndependent
import AFTD.Kb.Tcs.MdpTwoStackedRightInverse
import AFTD.Kb.Tcs.MdpTwoColumnDistances

/-!
# even_characteristic_two_row_mdp_construction

Topic: information   Node: f66df4b0ee76

Provenance: formalization of a published result. Source: arXiv:2612.26570, Theorem V.3 and Section V-B. The code is the polynomial row span of the two-row encoder. Row reduction uses Lemma II.1. The proof checks zeros of the sliding outputs directly in the three minor cases and interpolates a minimizing input instead of invoking the general minor criterion.

Let K be a finite field over ZMod 2 with decidable equality and cardinality 2^h, and take natural n with 5 ≤ n ≤ 2^h / 2. Take c in K with absolute trace one and an injective tuple x indexed by Fin n of elements of absolute trace zero. Form two 2 by n matrices A,B with columns (1,x_j) and (x_j²,x_j³+c x_j²). Then is_two_row_mdp_encoder A B holds. In other words G(D)=A+BD is basic and row-reduced, its polynomial row span has degree two and memory one, and its first two column distances are n−1 and 2n−3, giving the maximum distance profile.
-/

theorem even_characteristic_two_row_mdp_construction
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K]
    (h n : ℕ) (_hQ : Fintype.card K = 2^h) (hn : 5 ≤ n) (_hsize : n ≤ 2^h / 2)
    (c : K) (hc : Algebra.trace (ZMod 2) K c = 1)
    (x : Fin n → K) (hx : ∀ i, Algebra.trace (ZMod 2) K (x i) = 0)
    (inj : Function.Injective x) :
    let A : Matrix (Fin 2) (Fin n) K := Matrix.of fun i j => ![1,x j] i
    let B : Matrix (Fin 2) (Fin n) K := Matrix.of fun i j => ![x j^2,x j^3+c*x j^2] i
    is_two_row_mdp_encoder A B := by
  intro A B
  have stk := mdp_two_stacked_independent hn x inj c
  obtain ⟨r,hν,hB⟩ := mdp_two_stacked_right_inverse A B stk
  have hd := mdp_two_column_distances hn x inj hx c hc
  unfold is_two_row_mdp_encoder
  intro G ν w₀ w₁
  change ∀ i, ν i = 1 at hν
  have independent : LinearIndependent K (fun i : Fin 2 => fun j : Fin n => B i j) := hB
  refine ⟨hn,r,hν,independent,?_,?_,?_⟩
  · simp [hν]
  · rw [show ν = fun _ => 1 from funext hν, Finset.sup_const Finset.univ_nonempty]
  · simpa [w₀,w₁,A,B] using hd
