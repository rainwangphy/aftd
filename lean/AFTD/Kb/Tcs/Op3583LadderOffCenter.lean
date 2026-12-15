import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AllDegreeExpansion
import AFTD.Kb.Tcs.Op3583LadderWeights
import AFTD.Kb.Tcs.Op3583AllDegreeMoments
import AFTD.Kb.Tcs.Op3583PotentialCount
import AFTD.Kb.Tcs.Op3583MomentsAtEqualRadii
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583AngularLadder

/-!
# op3583_ladder_off_center

Topic: combinatorics   Node: bc2d9a5eb717

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

For any nonempty finite family away from the center, an angular ladder for D > 0 and constancy of the order 2p potential give the lower bound D, with distinct points, equal radii and spherical design moments at equality.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_ladder_off_center {ι : Type} [Fintype ι] [Nonempty ι] {d p D : ℕ}
    (hdim : 2 ≤ d) (hp : 2 ≤ p) (hD : 0 < D) (h : op3583_angular_ladder d p D)
    (a : ι → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∀ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ (2*p)) = K) :
    D ≤ Fintype.card ι ∧
    (Fintype.card ι = D → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (Fintype.card ι : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((d:ℝ)+2*(l : ℝ))) else 0) := by
  let ρ := fun i => ‖a i - c‖
  let r := fun i => ρ i/R
  let v := fun i => (ρ i)⁻¹ • (a i-c)
  let t := fun i => (r i + (r i)⁻¹)/2
  have hd i : 0 < ρ i := norm_pos_iff.mpr (sub_ne_zero.mpr (ha i))
  have hr i : 0 < r i := div_pos (hd i) hR
  have hv i : ‖v i‖ = 1 := by
    have hi := hd i
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hi.ne'
  have hnorm (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (i : ι) :
      ‖c + R • u - a i‖^2 = 2*R^2 * (r i * (t i-inner ℝ u (v i))) := by
    rw [show c+R • u-a i = R • u-(a i-c) by abel,norm_sub_sq_real,norm_smul,
      Real.norm_of_nonneg hR.le,hu,real_inner_smul_left]
    change (R*1)^2 - 2*(R*inner ℝ u (a i-c)) + (ρ i)^2 = _
    dsimp only [t,r,v]
    rw [real_inner_smul_right]
    have hi := hd i
    field_simp
    ring
  obtain ⟨K,hK⟩ := hconst
  have hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * (t i - inner ℝ u (v i))^p) = C := by
    refine ⟨K/(2*R^2)^p,fun u hu => ?_⟩
    have hru : ‖c+R • u-c‖ = R := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le,hu,mul_one]
    apply (eq_div_iff (by positivity)).2
    rw [← hK _ hru,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [pow_mul,hnorm u hu]
    simp only [mul_pow]
    ring
  have ht i : 1 ≤ t i := by
    have hi := hr i
    unfold t
    field_simp
    nlinarith [sq_nonneg (r i-1)]
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hdim
  obtain ⟨H,h0,hact,hexp⟩ := op3583_all_degree_expansion d hd' p
  have hex (m) (hm : m ≤ p) := hexp m hm 1 le_rfl
  obtain ⟨b,hb,hb1,hbt⟩ := op3583_ladder_weights hd' h H h0 hact hex
  have hm := op3583_all_degree_moments hdim H h0 hact (hexp p le_rfl) v hv r t ht hc
  obtain ⟨hbound,he⟩ := op3583_potential_count hdim hp hD H h0 b hb hb1 hbt v hv r hr hm
  refine ⟨hbound,fun heq => ?_⟩
  obtain ⟨hreq,hiv⟩ := he heq
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hρ i : ρ i = ρ i₀ := (div_left_inj' hR.ne').mp (hreq i i₀)
  refine ⟨fun i j hij => hiv (by simp only [v,ρ,hij]),ρ i₀,hd i₀,hρ,?_⟩
  have hc' (j) (hj : j < p) (u) (hu : ‖u‖ = 1) :
      (∑ i, H (p-j) (inner ℝ u (v i))) = 0 := by
    have hco := mul_pos (pow_pos (hr i₀) p)
      (op3583_radial_term_pos hd' hj.le (ht i₀))
    apply mul_left_cancel₀ hco.ne'
    rw [mul_zero,mul_sum]
    refine Eq.trans ?_ (hm j hj u hu)
    apply sum_congr rfl
    intro i _
    dsimp only [t]
    rw [hreq i i₀]
  have hdsg := op3583_moments_at_equal_radii hdim H h0 hex v hv hc'
  have hveq : v = fun i => (ρ i₀)⁻¹ • (a i-c) := by
    funext i
    dsimp only [v]
    rw [hρ i]
  rw [hveq] at hdsg
  exact hdsg
