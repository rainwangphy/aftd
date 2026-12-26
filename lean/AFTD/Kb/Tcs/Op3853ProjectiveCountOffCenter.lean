import AFTD.Prelude
import AFTD.Kb.Tcs.Op3853AngularParity
import AFTD.Kb.Tcs.Op3853EvenFisherTest
import AFTD.Kb.Tcs.Op3853PairedPowerMoments
import AFTD.Kb.Tcs.Op3853DoubledDesign
import AFTD.Kb.Tcs.Op3583AllDegreeExpansion
import AFTD.Kb.Tcs.Op3583VolterraCount
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op3583MomentsAtEqualRadii
import AFTD.Kb.Tcs.IsSphericalMomentDesign
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3853_projective_count_off_center

Topic: combinatorics   Node: 37ae44c244bb

Provenance: helper lemma. Helper for antipodal_distance_potential_projective_rigidity (OP-3853), an antipodal extension of the distance potential bound in arXiv:2612.17520 §4.4. This proof uses the AFTD OP-3583 radial transport technique of 2026-12-17.

For d,p≥2 let q=⌊p/2⌋. If a nonempty list of N nonzero vectors with their antipodes has constant 2p-power distance sum on a centered sphere of positive radius, then N≥binomial(d+q−1,q). Equality forces one positive radius and a spherical (2q+1)-moment design on the doubled list of unit directions.
-/

open Finset
set_option maxHeartbeats 3800000
set_option maxRecDepth 4500

theorem op3853_projective_count_off_center {d p N : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (R : ℝ) (hR : 0 < R)
    (hu : ∃ i, a i ≠ 0) (ha : ∀ i, a i ≠ 0)
    (hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = R →
      (∑ i, (‖x - a i‖ ^ (2*p) + ‖x + a i‖ ^ (2*p))) = K) :
    let D := Nat.choose (d+p/2-1) (p/2)
    D ≤ N ∧ (N = D → ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i‖ = b) ∧
        is_spherical_moment_design (2*(p/2)+1)
          (Fin.append (fun i : Fin N => b⁻¹ • a i) (fun i : Fin N => -(b⁻¹ • a i)))) := by
  intro D
  obtain ⟨i₀,hi₀⟩ := hu
  have : Nonempty (Fin N) := ⟨i₀⟩
  let s := 2*(p/2)+1
  have ps : p ≤ s := by unfold s; omega
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < D := Nat.choose_pos (by omega)
  obtain ⟨H,h0,act,expand⟩ := op3583_all_degree_expansion d hd' s
  have par := op3853_angular_parity d s hd H h0 act expand
  obtain ⟨b,hit,pos,tr,gram⟩ := op3853_even_fisher_test d p s hd hp rfl H h0 act expand par
  let r := fun i => ‖a i‖/R
  let t := fun i => (r i + (r i)⁻¹)/2
  let v := fun i => ‖a i‖⁻¹ • a i
  obtain ⟨pr,ht,hv,mm⟩ := op3853_paired_power_moments (p:=p) hd H h0
    (fun m hm => act m (hm.trans ps)) (expand p ps) a R hR ha hc
  have sweep (w : Fin N → EuclideanSpace ℝ (Fin d))
      (hw : ∀ i, w i = v i ∨ w i = -v i) :
      D ≤ N ∧ (N = D → (∀ i j, r i = r j) ∧ Function.Injective w) := by
    have unit (i) : ‖w i‖ = 1 := by
      rcases hw i with e|e
      · rw [e]; exact hv i
      rw [e,norm_neg]; exact hv i
    have vanish (j : ℕ) (hj : j < p) (u : EuclideanSpace ℝ (Fin d)) (hun : ‖u‖ = 1) :
        (∑ i, (r i)^p * op3583_radial_term d p j (t i) *
          PairSweep.keep H (p-j) (inner ℝ u (w i))) = 0 := by
      by_cases even : Even (p-j)
      · have refl (z : ℝ) : H (p-j) (-z) = H (p-j) z := by
          rw [par _ ((Nat.sub_le p j).trans ps),even.neg_one_pow,one_mul]
        apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
        rw [mul_zero,mul_sum]
        refine Eq.trans ?_ (mm j hj u hun)
        refine sum_congr rfl fun i _ => ?_
        change 2 * (_ * PairSweep.keep H (p-j) (inner ℝ u (w i))) =
          (r i)^p * op3583_radial_term d p j (t i) *
           (H (p-j) (inner ℝ u (v i)) + H (p-j) (inner ℝ u (-v i)))
        rcases hw i with e|e <;> simp only [PairSweep.keep,if_pos even,e,inner_neg_right,refl] <;> ring
      simp [PairSweep.keep,even]
    simpa only [Fintype.card_fin] using
      op3583_volterra_count hd hp hD (PairSweep.keep H) b hit pos tr w unit
        (gram w unit) r pr vanish
  have base := sweep v (fun _ => Or.inl rfl)
  refine ⟨base.1,fun eq => ?_⟩
  have same := (base.2 eq).1
  have ρ i : ‖a i‖ = ‖a i₀‖ := (div_left_inj' hR.ne').mp (same i i₀)
  have vt : (fun i => ‖a i₀‖⁻¹ • a i) = v := by
    funext i
    unfold v
    rw [ρ i]
  refine ⟨‖a i₀‖,norm_pos_iff.mpr hi₀,ρ,?_⟩
  change is_spherical_moment_design _ (Fin.append (fun i => ‖a i₀‖⁻¹ • a i)
    (fun i => -((fun l => ‖a i₀‖⁻¹ • a l) i)))
  rw [vt]
  refine op3853_doubled_design (p:=p) v hv (fun w hw => ((sweep w hw).2 eq).2) ?_
  let V := Fin.append v (fun i => -v i)
  have hV (i) : ‖V i‖ = 1 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [V,Fin.append_left]; exact hv j
    simp only [V,Fin.append_right,norm_neg]; exact hv j
  have zero (j : ℕ) (hj : j < p) (u : EuclideanSpace ℝ (Fin d)) (hun : ‖u‖ = 1) :
      (∑ i, H (p-j) (inner ℝ u (V i))) = 0 := by
    have pc := mul_pos (pow_pos (pr i₀) p) (op3583_radial_term_pos hd' hj.le (ht i₀))
    apply mul_left_cancel₀ pc.ne'
    rw [mul_zero,Fin.sum_univ_add,←sum_add_distrib,mul_sum]
    refine Eq.trans ?_ (mm j hj u hun)
    refine sum_congr rfl fun i _ => ?_
    simp only [V,Fin.append_left,Fin.append_right]
    have st : t i = t i₀ := by unfold t; rw [same i i₀]
    change (r i₀)^p * op3583_radial_term d p j (t i₀) * _ =
      (r i)^p * op3583_radial_term d p j (t i) *
       (H (p-j) (inner ℝ u (v i)) + H (p-j) (inner ℝ u (-v i)))
    rw [st,same i i₀]
  have moments := op3583_moments_at_equal_radii (p:=p) hd H h0
    (fun m hm => expand m (hm.trans ps) 1 le_rfl) V hV zero
  intro k posk lek x y hx hy
  have sameM := (moments k posk lek x hx).trans (moments k posk lek y hy).symm
  simpa only [Fin.sum_univ_add,V,Fin.append_left,Fin.append_right,sum_add_distrib] using sameM
