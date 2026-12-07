import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.Ks2BlockRawSignedSum
import AFTD.Kb.Tcs.Ks2BlockRawTight
import AFTD.Kb.Tcs.Ks2CubeBasisOrthogonal
import AFTD.Kb.Tcs.Ks2CubeRawVector
import AFTD.Kb.Tcs.Ks2EmbedBasisFacts
import AFTD.Kb.Tcs.Ks2HypergraphBlockCompleteness
import AFTD.Kb.Tcs.Ks2HypergraphBlockSoundness
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2InstanceVector
import AFTD.Kb.Tcs.Ks2PaperGapParameters
import AFTD.Kb.Tcs.Ks2PhaseWireCorrect
import AFTD.Kb.Tcs.Ks2RotationUniformLoss

/-!
# ks2_hypergraph_raw_gap

Topic: np_completeness   Node: f976bbd27a53

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

For every even r at least four and an r-uniform linear hypergraph layout with the stated padded coordinate supports, the actual ternary native matrix family has common squared norm 1/(r+2) and is tight. Almost-balanced signability gives a zero signed sum. Non-three-colorability forces discrepancy at least beta_r for every signing.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_block_raw_energy {V : Type*} {d : ℕ} (r : ℕ) (k : V → ℕ) (m : Fin d → ℕ)
    (S : V → Finset (Fin d)) (e : ∀ v, S v ≃ BooleanAnalysis.BoolCube (k v)) (x : ks2_block_index k m) :
    (∑ i, ‖ks2_instance_vector d (ks2_ternary_entry (ks2_block_raw r k m S e x)) i‖^2) =
      (ks2_paper_alpha r : ℝ) := by
  rcases x with ⟨v,t⟩ | ⟨j,z⟩
  · have hb := (ks2_embed_basis_facts (S v) (e v) (ks2_cube_basis (k v))
      (ks2_cube_basis_orthogonal (k v)).2.1 (ks2_cube_basis_orthogonal (k v)).1).1
    have hh := congrArg (fun M : Matrix (Finset (Fin (k v))) (Finset (Fin (k v))) ℝ => M t t) hb
    simp only [Matrix.mul_apply,Matrix.transpose_apply, ← sq,Matrix.one_apply_eq] at hh
    simp only [ks2_block_raw,Sum.elim_inl,ks2_cube_raw_vector,Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_pow, Real.sq_sqrt (ks2_paper_sqrt_alpha r), ← mul_sum, hh, mul_one]
  · simp only [ks2_block_raw,Sum.elim_inr,ks2_indicator_raw_vector,Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_pow, Real.sq_sqrt (ks2_paper_sqrt_alpha r), ← mul_sum]
    simp [ite_pow]

theorem ks2_hypergraph_raw_gap {V E : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (r : ℕ) (hr : 4 ≤ r) (heven : Even r) (edge : E → Finset V) (j : E → Fin d)
    (hc : ∀ h, (edge h).card = r)
    (S : V → Finset (Fin d)) (k : V → ℕ) (e : ∀ v, S v ≃ BooleanAnalysis.BoolCube (k v))
    (fiber : Fin d → Finset V) (shared : Fin d → Bool)
    (hinc : ∀ i v, i ∈ S v ↔ v ∈ fiber i)
    (hshared : ∀ h, shared (j h) = true) (hcover : ∀ i, shared i = true → ∃ h, j h = i)
    (hprivate : ∀ i, shared i = false → ∃ v, fiber i = {v})
    (hedge : ∀ h, fiber (j h) = edge h)
    (hlin : ∀ h i, i ≠ j h → ∀ u ∈ edge h, ∀ v ∈ edge h, u ≠ v → i ∉ S u ∨ i ∉ S v) :
    let m := fun i => if shared i then 2 else r+1
    let raw := ks2_block_raw r k m S e
    let out := fun x => ks2_ternary_entry (raw x)
    (∀ x, ∑ i, ‖ks2_instance_vector d (out x) i‖^2 = (ks2_paper_alpha r : ℝ)) ∧
    (∑ x, ks2_instance_outer d (out x)) = 1 ∧
    ((∃ f : V → Bool, ∀ h, (∑ v ∈ edge h, ks2_sign (f v)) = 0 ∨
      (∑ v ∈ edge h,ks2_sign (f v)) = 2 ∨ (∑ v ∈ edge h,ks2_sign (f v)) = -2) →
      ∃ f : ks2_block_index k m → Bool, (∑ x, ((ks2_sign (f x) : ℝ):ℂ) • ks2_instance_outer d (out x)) = 0) ∧
    ((∀ f : V → Fin 3, ∃ h a, ∀ v ∈ edge h, f v = a) →
      ∀ f : ks2_block_index k m → Bool, ks2_paper_beta r ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
        (∑ x, ((ks2_sign (f x) : ℝ):ℂ) • ks2_instance_outer d (out x))‖) := by
  classical
  let m := fun i => if shared i then 2 else r+1
  let B := fun v => ks2_embed_basis (S v) (e v) (ks2_cube_basis (k v))
  have H0 (v i) (hi : i ∉ S v) (t) : B v i t = 0 := by simp [B,ks2_embed_basis,hi]
  have Hflat (v i) (hi : i ∈ S v) (t) : (B v i t)^2 = 1/(2:ℝ)^(k v) := by
    simpa [B,ks2_embed_basis,hi] using (ks2_cube_basis_orthogonal (k v)).2.2 (e v ⟨i,hi⟩) t
  have HB v := ks2_embed_basis_facts (S v) (e v) (ks2_cube_basis (k v))
    (ks2_cube_basis_orthogonal (k v)).2.1 (ks2_cube_basis_orthogonal (k v)).1
  refine ⟨ks2_block_raw_energy r k m S e, ks2_block_raw_tight r k m S e ?_, ?_, ?_⟩
  · intro i
    have hf : (univ.filter fun v => i ∈ S v) = fiber i := by ext v; simp [hinc]
    rw [hf]
    cases h : shared i
    · obtain ⟨v,hv⟩ := hprivate i h
      simp [m,h,hv]; omega
    · obtain ⟨z,hz⟩ := hcover i h
      subst i
      simp [m,h,hedge,hc]
  · rintro ⟨f,hf⟩
    have hgood (i) (hi : shared i = true) :
        (∑ v ∈ fiber i,ks2_sign (f v)) = 0 ∨ (∑ v ∈ fiber i,ks2_sign (f v)) = 2 ∨
        (∑ v ∈ fiber i,ks2_sign (f v)) = -2 := by
      obtain ⟨h,rfl⟩ := hcover i hi
      simpa [hedge] using hf h
    obtain ⟨a,ha⟩ := ks2_hypergraph_block_completeness r heven S fiber hinc shared B (fun v => (HB v).2)
      f hgood hprivate (ks2_paper_alpha r : ℝ)
    let g : ks2_block_index k m → Bool := Sum.elim (fun p => f p.1) (fun p => a p.1 p.2)
    refine ⟨g,?_⟩
    rw [ks2_block_raw_signed_sum]
    exact ha
  · intro hbad f
    rw [ks2_block_raw_signed_sum]
    apply ks2_hypergraph_block_soundness r hr edge j hc hbad S (fun z v => by simpa [hedge] using hinc (j z) v)
      hlin B (fun v => 1/(2:ℝ)^(k v)) H0 (fun v => (HB v).1) (fun v => (HB v).2) Hflat
      (fun v t => ks2_sign (f (.inl ⟨v,t⟩))) (fun v t => by cases f (.inl ⟨v,t⟩) <;> norm_num [ks2_sign])
    intro h
    have hh : ∀ t : Fin (m (j h)), |ks2_sign (f (.inr ⟨j h,t⟩))| = 1 := by
      intro t
      cases f (.inr ⟨j h,t⟩) <;> norm_num [ks2_sign]
    exact (abs_sum_le_sum_abs _ _).trans (by simp [hh,m,hshared])
