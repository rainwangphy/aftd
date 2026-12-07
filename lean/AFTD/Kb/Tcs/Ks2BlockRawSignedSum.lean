import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.Ks2CoordinateAtomsCorrect
import AFTD.Kb.Tcs.Ks2CubeBasisOrthogonal
import AFTD.Kb.Tcs.Ks2CubeRawVector
import AFTD.Kb.Tcs.Ks2EmbedBasisFacts
import AFTD.Kb.Tcs.Ks2HypergraphBlockSoundness
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2InstanceVector
import AFTD.Kb.Tcs.Ks2PaperGapParameters
import AFTD.Kb.Tcs.Ks2PhaseWireCorrect
import AFTD.Kb.Tcs.Ks2RectBlockColumns

/-!
# ks2_block_raw_signed_sum

Topic: np_completeness   Node: de0325eb2cb5

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

The signed sum of native encoded rank-one matrices from the binary-cube and indicator blocks is exactly the assembled matrix: the sum of embedded sign-conjugated orthogonal blocks plus the diagonal of indicator sign totals, all multiplied by 1/(r+2).
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
abbrev ks2_block_index {V D : Type*} (k : V → ℕ) (m : D → ℕ) :=
  (Σ v, Finset (Fin (k v))) ⊕ (Σ i, Fin (m i))

def ks2_indicator_raw {d : ℕ} (r : ℕ) (j : Fin d) : ℚ × List (Option Bool) :=
  (1/((r+2:ℕ):ℚ),List.ofFn (fun i : Fin d => if i=j then some false else none))

def ks2_block_raw {V : Type*} {d : ℕ} (r : ℕ) (k : V → ℕ) (m : Fin d → ℕ)
    (S : V → Finset (Fin d)) (e : ∀ v, S v ≃ BooleanAnalysis.BoolCube (k v)) :
    ks2_block_index k m → ℚ × List (Option Bool) :=
  Sum.elim (fun p => ks2_cube_raw r (S p.1) (e p.1) p.2) (fun p => ks2_indicator_raw r p.1)

theorem ks2_indicator_raw_vector {d : ℕ} (r : ℕ) (j i : Fin d) :
    ks2_instance_vector d (ks2_ternary_entry (ks2_indicator_raw r j)) i =
      ((Real.sqrt (ks2_paper_alpha r : ℝ)*(if i=j then 1 else 0) : ℝ):ℂ) := by
  unfold ks2_indicator_raw
  rw [ks2_ternary_ofFn_vector]
  by_cases h : i=j <;> simp [h,ks2_paper_alpha,ks2_ternary_value]

theorem ks2_paper_sqrt_alpha (r : ℕ) : 0 ≤ (ks2_paper_alpha r : ℝ) := by
  simp [ks2_paper_alpha]; positivity

theorem ks2_block_raw_signed_sum {V : Type*} [Fintype V] {d : ℕ}
    (r : ℕ) (k : V → ℕ) (m : Fin d → ℕ) (S : V → Finset (Fin d))
    (e : ∀ v, S v ≃ BooleanAnalysis.BoolCube (k v)) (f : ks2_block_index k m → ℝ) :
    (∑ x, ((f x : ℝ):ℂ) • ks2_instance_outer d (ks2_ternary_entry (ks2_block_raw r k m S e x))) =
      ks2_blocks_assembled (fun v => ks2_embed_basis (S v) (e v) (ks2_cube_basis (k v)))
        (fun v t => f (.inl ⟨v,t⟩)) (fun i => ∑ t, f (.inr ⟨i,t⟩)) (ks2_paper_alpha r : ℝ) := by
  classical
  let B := fun v => ks2_embed_basis (S v) (e v) (ks2_cube_basis (k v))
  let α := (ks2_paper_alpha r : ℝ)
  have hh : (Real.sqrt α)^2 = α := Real.sq_sqrt (ks2_paper_sqrt_alpha r)
  ext i j
  have h1 (v : V) (t : Finset (Fin (k v))) :
      f (.inl ⟨v,t⟩) * ((Real.sqrt α * B v i t) * (Real.sqrt α * B v j t)) =
        α * ((B v i t * f (.inl ⟨v,t⟩)) * B v j t) := by
    calc
      _ = (Real.sqrt α)^2 * ((B v i t * f (.inl ⟨v,t⟩)) * B v j t) := by ring
      _ = _ := by rw [hh]
  have h2 (u : Fin d) (t : Fin (m u)) :
      f (.inr ⟨u,t⟩) * ((Real.sqrt α * (if i=u then 1 else 0)) * (Real.sqrt α * (if j=u then 1 else 0))) =
        α * (if i=j ∧ j=u then f (.inr ⟨u,t⟩) else 0) := by
    by_cases h : i=u <;> by_cases h' : j=u <;> simp_all <;>
      linear_combination f (.inr ⟨u,t⟩) * hh
  change _ = ((α*((∑ v, ks2_signed_block (B v) (fun t => f (.inl ⟨v,t⟩)) i j) +
    (if i=j then ∑ t, f (.inr ⟨j,t⟩) else 0)) : ℝ):ℂ)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Fintype.sum_sigma,
    ks2_instance_outer, Matrix.vecMulVec_apply, Pi.star_apply, ks2_block_raw, Sum.elim_inl, Sum.elim_inr, ks2_cube_raw_vector,ks2_indicator_raw_vector,
    Complex.star_def,Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add, Complex.ofReal_inj]
  change (∑ v, ∑ t, f (.inl ⟨v,t⟩) * ((Real.sqrt α * B v i t) * (Real.sqrt α * B v j t))) +
    (∑ u, ∑ t, f (.inr ⟨u,t⟩) * ((Real.sqrt α * (if i=u then 1 else 0)) * (Real.sqrt α * (if j=u then 1 else 0)))) = _
  simp only [h1,h2,ks2_signed_block_apply,← mul_sum]
  by_cases h : i=j
  · subst j
    simp [sum_ite, ← mul_add]
  · simp [h]
