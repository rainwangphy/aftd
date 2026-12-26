import AFTD.Prelude
import AFTD.Kb.Tcs.SimplexPsdGramMatrixPosSemidef
import AFTD.Kb.Tcs.SimplexPsdGramMatrixSum
import AFTD.Kb.Tcs.SimplexPsdGramMatrixCyclicSum

/-!
# simplex_psd_gram_lift

Topic: combinatorics   Node: c4cea1fa6c31

Provenance: formalization of a published result. Source: arXiv:2612.41028 Theorem 3

Let q ≥ 2 be an integer, and let E_F, H, β, k be real numbers such that 0 ≤ E_F ≤ H + β*k and β*k ≥ 0. The q × q real symmetric matrix M defined by M_{r,s} = E_F / q^2 + (β*k / q)*(δ_{r,s} - 1/q) for r, s ∈ {0, ..., q-1} is positive semidefinite, satisfies ∑_{r,s=0}^{q-1} M_{r,s} = E_F, and satisfies the cyclic correlation bounds ∑_{r=0}^{q-1} M_{r, r+s} ≤ H/q + β*k if s.val = 0, and ≤ H/q otherwise, for all s ∈ Fin q.
-/

/-- Theorem 3: The q × q simplex Gram lift matrix is PSD with total mass E_F and obeys all q cyclic shift caps. -/
theorem simplex_psd_gram_lift (q : ℕ) (hq : 2 ≤ q) (E_F H β k : ℝ)
    (hE : 0 ≤ E_F) (hEH : E_F ≤ H + β * k) (hbk : 0 ≤ β * k) :
    let M : Matrix (Fin q) (Fin q) ℝ := fun r s =>
      E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((if r = s then (1 : ℝ) else 0) - 1 / (q : ℝ))
    M.PosSemidef ∧
    (∑ r : Fin q, ∑ s : Fin q, M r s = E_F) ∧
    ∀ s : Fin q, ∑ r : Fin q, M r (r + s) ≤ H / (q : ℝ) + if s.val = 0 then β * k else 0 := by
  intro M
  refine ⟨simplex_psd_gram_matrix_pos_semidef q hq E_F β k hE hbk, ?_, ?_⟩
  · exact simplex_psd_gram_matrix_sum q hq E_F β k
  · intro s
    have hcs := simplex_psd_gram_matrix_cyclic_sum q hq E_F β k s
    rw [hcs]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    gcongr
    linarith
