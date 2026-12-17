import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainTightCentralGaps
import AFTD.Kb.Physics.SpringChainTightTuning
import AFTD.Kb.Physics.SpringChainSpacedReference
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual

/-!
# spring_chain_tight_reference

Topic: classical_mechanics   Node: 9ccb2bb8e1e5

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

For each n≥10²¹ there is a tight central quadratic reference with 1.00005≤B≤1.00015, the tuned scale s in [0.51,0.54], a free-chain profile and increasing raw frequencies from zero with all gaps between 2 and 11/2 and the corresponding spectral data. Use L=n+n/10000 and B=√(L(L+1))/n in spring_chain_tight_central_gaps. Apply CradleSegment.create and the spectral construction in spring_chain_spaced_reference, using CradleSegment.convert_mode with scale one.
-/

theorem spring_chain_tight_reference {n : ℕ} (pn : 10^21 ≤ n) :
    ∃ (B s : ℝ) (b d : ℕ → ℝ) (u : Fin (n+1) → ℝ),
      20001/20000 ≤ B ∧ B ≤ 20003/20000 ∧
      51/100 ≤ s ∧ s ≤ 54/100 ∧
      s*Real.pi = (1+(Real.sqrt 2-1)/8)*(∑ j ∈ Finset.range n, 1/b (2*j+1)) ∧
      CradleSegment.Chain (2*n) b ∧ CradleSegment.Flat n B b ∧ CradleSegment.Profile n b d ∧
      u 0=0 ∧ StrictMono u ∧
      (∀ i : Fin n, 2 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 11/2) ∧
      Nonempty (CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
        (fun i => (CradleSegment.edge b d i.val)^2)) := by
  have hn20k : 20000 ≤ n := by
    have : 20000 ≤ 10^21 := by norm_num
    omega
  have hn10k : 10000 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  let L := n + n / 10000
  have hL_pos : (0 : ℝ) ≤ L := by positivity
  have hnL : n ≤ L := by omega
  have h1000L : 1000 * L ≤ 1001 * n := by
    dsimp [L]
    have : (n / 10000) * 10000 ≤ n := Nat.div_mul_le_self n 10000
    omega
  let B := Real.sqrt ((L : ℝ) * (L + 1)) / (n : ℝ)
  have hdiv : n - 9999 ≤ (n / 10000) * 10000 := by
    have := Nat.div_add_mod n 10000
    have : n % 10000 < 10000 := Nat.mod_lt _ (by norm_num)
    omega
  have hdiv_le : (n / 10000) * 10000 ≤ n := Nat.div_mul_le_self n 10000
  have hL1 : 20001 * n ≤ L * 20000 := by
    dsimp [L]
    calc 20001 * n = 20000 * n + n := by ring
    _ ≤ 20000 * n + (n / 10000) * 20000 := by
      have : n ≤ (n / 10000) * 20000 := by
        calc n ≤ 2 * ((n / 10000) * 10000) := by omega
        _ = (n / 10000) * 20000 := by ring
      linarith
    _ = (n + n / 10000) * 20000 := by ring
  have hL2 : (L + 1) * 20000 ≤ 20003 * n := by
    dsimp [L]
    calc (n + n / 10000 + 1) * 20000 = 20000 * n + 2 * ((n / 10000) * 10000) + 20000 := by ring
    _ ≤ 20000 * n + 2 * n + 20000 := by linarith
    _ ≤ 20003 * n := by omega
  have hB1 : 20001 / 20000 ≤ B := by
    rw [le_div_iff₀ hn_pos]
    have h1 : (20001 / 20000 : ℝ) * n ≤ (L : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      exact_mod_cast hL1
    have h2 : (L : ℝ) ≤ Real.sqrt ((L : ℝ) * (L + 1)) := by
      rw [Real.le_sqrt hL_pos (by positivity)]
      calc (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 + L := by linarith
      _ = (L : ℝ) * (L + 1) := by ring
    exact h1.trans h2
  have hB2 : B ≤ 20003 / 20000 := by
    rw [div_le_iff₀ hn_pos]
    have h1 : Real.sqrt ((L : ℝ) * (L + 1)) ≤ (L : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc (L : ℝ) * (L + 1) = (L : ℝ) ^ 2 + L := by ring
      _ ≤ (L : ℝ) ^ 2 + 2 * (L : ℝ) + 1 := by linarith
      _ = ((L : ℝ) + 1) ^ 2 := by ring
    have h2 : (L : ℝ) + 1 ≤ (20003 / 20000 : ℝ) * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      exact_mod_cast hL2
    exact h1.trans h2
  obtain ⟨b, c, hb, u, u0, w, a⟩ := spring_chain_tight_central_gaps hn10k hnL h1000L
  have h_nB : (↑n * B) ^ 2 = (↑L : ℝ) * (↑L + 1) := by
    dsimp [B]
    rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)]
    exact Real.sq_sqrt (by positivity)
  have g : CradleSegment.Flat n B b := by
    intro i hi1 hi2
    rw [hb i hi1 hi2, h_nB]
  obtain ⟨s, hs1, hs2, hs3⟩ := spring_chain_tight_tuning pn hB1 hB2 c g
  obtain ⟨d, f⟩ := CradleSegment.create c g
  have mono : StrictMono u := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    linarith [(a i).1]
  refine ⟨B, s, b, d, u, hB1, hB2, hs1, hs2, hs3, c, g, f, u0, mono, a, ?_⟩
  have mm (i : Fin (n+1)) : d i.rev.val^2 = d i.val^2 := by
    have : i.rev.val = n - i.val := by simp only [Fin.val_rev]; omega
    rw [this, f.rev _ (by omega)]
  have km (i : Fin n) : (CradleSegment.edge b d i.rev.val)^2 = (CradleSegment.edge b d i.val)^2 := by
    have : i.rev.val = n - 1 - i.val := by simp only [Fin.val_rev]; omega
    rw [this, CradleSegment.rev_edge c g f _ i.isLt]
  have p (i) : 0 ≤ u i := u0 ▸ mono.monotone (Fin.zero_le _)
  have h : StrictMono (fun i => u i^2) := fun i j l => (sq_lt_sq₀ (p i) (p j)).mpr (mono l)
  refine CradleCuts.makeSpectral (by simp [u0]) h.injective ?_ ?_ mm km ?_
  · intro i; exact pow_pos (f.pos _ (by omega)) _
  · intro i
    have y := c.p (2*i.val+1) (by omega) (by omega)
    exact pow_pos (mul_pos (f.pos i.val i.isLt.le) y) _
  · intro j
    obtain ⟨u', e⟩ := w j
    have hm := CradleSegment.convert_mode c f e 1
    simp only [one_mul] at hm
    exact hm
