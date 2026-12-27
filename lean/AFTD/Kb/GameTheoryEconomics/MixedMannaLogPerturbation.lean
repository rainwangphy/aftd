import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_manna_log_perturbation

Topic: fair_division   Node: 226dbfac8b40

Provenance: helper lemma. OP-13, arXiv:1807.10684. General position for a grid of log weights.

Every three by m real table can be perturbed by less than a prescribed positive epsilon per entry so that alternating sums around all simple four- and six-cycles of its row-column graph have absolute values bounded below by a single positive δ.
-/

namespace MannaLogPerturb
open Filter Topology

abbrev Matrix3 (m : ℕ) := Fin 3 → Fin m → ℝ
abbrev Cycle (m : ℕ) :=
  {p : (Fin 3 × Fin 3 × Fin 3) × Fin m × Fin m × Fin m //
    p.1.1 ≠ p.1.2.1 ∧ p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2}

variable {m : ℕ}

noncomputable def cost (p : Cycle m) (u : Matrix3 m) : ℝ :=
  let (i,j,k) := p.1.1
  let (x,y,z) := p.1.2
  u i x - u j x + (u j y - u k y) + (u k z - u i z)

theorem positive {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ t, 0 < t ∧ P t := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  refine ⟨t,ht,hs ?_⟩
  rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]

theorem free (p : Cycle m) : Dense {u : Matrix3 m | cost p u ≠ 0} := by
  rcases p with ⟨⟨⟨i,j,k⟩,x,y,z⟩,hij,hxy,hxz⟩
  let p : Cycle m := ⟨((i,j,k),x,y,z),hij,hxy,hxz⟩
  let d : Matrix3 m := fun a b => if a = i ∧ b = x then 1 else 0
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨u,hu⟩
  by_cases c : cost p u = 0
  · have hc : Continuous (fun t : ℝ => u + t • d) := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, u + t • d ∈ U :=
      hc.continuousAt.eventually (hU.eventually_mem (by simpa using hu))
    obtain ⟨t,ht,hm⟩ := positive he
    refine ⟨_,hm,?_⟩
    change cost p (u + t • d) ≠ 0
    have h : cost p (u + t • d) = cost p u + t := by
      simp [cost,p,d,Ne.symm hij,Ne.symm hxy,Ne.symm hxz]
      ring
    rw [h,c,zero_add]
    exact ne_of_gt ht
  exact ⟨u,hu,c⟩

theorem simultaneous (w : Matrix3 m) (ε : ℝ) (he : 0 < ε) :
    ∃ u : Matrix3 m, ∃ δ : ℝ, 0 < δ ∧ dist u w < ε ∧
      ∀ p : Cycle m, δ ≤ |cost p u| := by
  have ho (p : Cycle m) : IsOpen {u : Matrix3 m | cost p u ≠ 0} := by
    have h : Continuous (cost p) := by unfold cost; fun_prop
    exact isOpen_ne.preimage h
  have hd := dense_iInter_of_isOpen ho free
  obtain ⟨u,hu,hu'⟩ := hd.inter_nhds_nonempty (Metric.ball_mem_nhds w he)
  have hgap : ∀ᶠ δ : ℝ in 𝓝 0, ∀ p : Cycle m, δ < |cost p u| := by
    refine eventually_all.mpr fun p => eventually_lt_nhds ?_
    exact abs_pos.mpr (Set.mem_iInter.mp hu p)
  obtain ⟨δ,hδ,h⟩ := positive hgap
  exact ⟨u,δ,hδ,hu',fun p => (h p).le⟩

end MannaLogPerturb
open MannaLogPerturb

theorem mixed_manna_log_perturbation (m : ℕ) (w : Fin 3 → Fin m → ℝ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ u : Fin 3 → Fin m → ℝ, ∃ δ : ℝ, 0 < δ ∧
      (∀ i x, |u i x - w i x| < ε) ∧
      (∀ i j x y, i ≠ j → x ≠ y →
        δ ≤ |u i x - u j x + (u j y - u i y)|) ∧
      (∀ i j k x y z, i ≠ j → j ≠ k → k ≠ i → x ≠ y → y ≠ z → z ≠ x →
        δ ≤ |u i x - u j x + (u j y - u k y) + (u k z - u i z)|) := by
  obtain ⟨u,δ,hδ,hu,h⟩ := simultaneous w ε he
  refine ⟨u,δ,hδ,?_,?_,?_⟩
  · intro i x
    rw [← Real.dist_eq]
    exact (dist_pi_lt_iff he).mp ((dist_pi_lt_iff he).mp hu i) x
  · intro i j x y hij hxy
    simpa [cost] using h ⟨((i,j,i),x,y,y),hij,hxy,hxy⟩
  · intro i j k x y z hij _ _ hxy _ hzx
    exact h ⟨((i,j,k),x,y,z),hij,hxy,hzx.symm⟩
