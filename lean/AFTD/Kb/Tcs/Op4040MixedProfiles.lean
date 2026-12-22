import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040HighProfile
import AFTD.Kb.Tcs.Op4040ProfileLimit
import AFTD.Kb.Tcs.Op4040HighModeOde
import AFTD.Kb.Tcs.Op4040LowModeOde
import AFTD.Kb.Tcs.Op4040HyperbolicPotential
import AFTD.Kb.Tcs.Op4040BoundedModeEnergy
import AFTD.Kb.Tcs.Op4040OdeAngularMidpoint
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.V

/-!
# op4040_mixed_profiles

Topic: combinatorics   Node: 615bc699dd42

Provenance: helper lemma. OP-4040, IN-2560. Mixed radial midpoint route related to arXiv:2612.17520 and arXiv:2612.00830. For background on the continued fraction see https://www.mdpi.com/2227-7390/10/20/3903 Example 2.

Let d,p be at least two. Let ρ be positive convex on the positive ray with h=1/sinh²(ρ) satisfying h′=((1+h)/h)^p h/(h+p). There are positive continuous profiles G_k on the closed nonnegative ray, equal through degree p to the radial term of index p−k evaluated at cosh. Above p, the reciprocal squares evaluated at ρ of arithmetic midpoints give positive semidefinite matrices. For every finite zonal series of constant term one nonnegative on the unit interval from minus one to one, multiplying every coefficient including the constant by G_k(ρ(x))G_k(ρ(y))/G_k(ρ((x+y)/2))² preserves nonnegativity for all x,y positive.
-/

set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace FullProfiles
open Real Filter Topology
noncomputable section

def H (t : ℝ) := ((sinh t)^2)⁻¹
def D (P t : ℝ) := exp (-P*log (sinh t))
def Pot (d P t : ℝ) := ((d-2)/2)^2+P*(P+1)/(sinh t)^2

def Mode (d P : ℝ) (k : ℕ) (G W : ℝ → ℝ) : Prop :=
  let V := fun t => D P t * G t
  (∀ t : ℝ, 0 ≤ t → 0 < G t) ∧ ContinuousOn G (Set.Ici 0) ∧
    ∀ t : ℝ, 0 < t → W t ≤ 0 ∧ HasDerivAt V (W t) t ∧
      HasDerivAt W (((k:ℝ)*(k+d-2)+Pot d P t)*V t) t

def Tail (G : ℝ → ℝ) : Prop :=
  ∀ (p N : ℕ) (ρ : ℝ → ℝ), (∀ x : ℝ, 0 < x → 0 < ρ x) →
    (∀ x : ℝ, 0 < x → HasDerivAt (fun t => H (ρ t))
      (((1+H (ρ x))/H (ρ x))^p*H (ρ x)/(H (ρ x)+p)) x) →
    ∀ a u : Fin N → ℝ, (∀ i, 0 < a i) →
      0 ≤ ∑ i, ∑ j, u i*u j * ((G (ρ ((a i+a j)/2)))^2)⁻¹

lemma extension (L : ℝ → ℝ) (c : ℝ) (hc : Tendsto L atTop (𝓝 c))
    (d : ∀ t : ℝ, 0 < t → ContinuousAt L t) :
    ∃ G : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 < G t) ∧ ContinuousOn G (Set.Ici 0) ∧
      ∀ t : ℝ, 0 < t → G t = exp (L (H t)) := by
  let G := fun t => if 0 < t then exp (L (H t)) else exp c
  have e (t : ℝ) (ht : 0 < t) : G t = exp (L (H t)) := if_pos ht
  refine ⟨G,fun t _ => by unfold G; split <;> exact exp_pos _, ?_, e⟩
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl | pos
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    have a : Tendsto (fun t => sinh t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using! ((Real.continuous_sinh.pow 2).continuousWithinAt (x := 0)
          (s := Set.Ioi 0)).tendsto
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos (sinh_pos_iff.mpr ht) _
    have b : Tendsto H (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp a
    change Tendsto G _ (𝓝 (G 0))
    rw [show G 0 = exp c by simp [G]]
    exact (hc.comp b).rexp.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (e t ht).symm)
  · have hs := sinh_pos_iff.mpr pos
    have hp : 0 < H x := by unfold H; positivity
    have hu : ContinuousAt H x :=
      (Real.continuous_sinh.continuousAt.pow 2).inv₀ (by simp only [Pi.pow_apply]; positivity)
    apply ContinuousAt.continuousWithinAt
    exact ((d _ hp).comp hu).rexp.congr (by
      filter_upwards [lt_mem_nhds pos] with t ht using (e t ht).symm)

lemma build (d : ℝ) (p k : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) :
    ∃ G W : ℝ → ℝ, Mode d ((p:ℝ)+(d-2)/2) k G W ∧
    (k ≤ p → ∀ x, G x = op3583_radial_term d p (p-k) (cosh x)) ∧ (p < k → Tail G) := by
  let P := (p:ℝ)+(d-2)/2
  by_cases h : k ≤ p
  · let G := fun x => op3583_radial_term d p (p-k) (cosh x)
    obtain ⟨pg,cg,W,e⟩ := op4040_low_mode_ode d p (p-k) hd (by omega)
    refine ⟨G,W,⟨fun x _ => pg x,cg.continuousOn,fun x hx => ?_⟩,fun _ _ => rfl,
      fun hk => (not_lt_of_ge h hk).elim⟩
    have t : (k:ℝ)*(k+d-2)+Pot d P x = (P-((p-k:ℕ):ℝ))^2+P*(P+1)/(sinh x)^2 := by
      rw [Nat.cast_sub h]
      unfold Pot P; ring
    rw [t]
    exact e x hx
  have hk := lt_of_not_ge h
  let b := ((k:ℝ)-p)/2
  have hb : 0 < b := half_pos (sub_pos.mpr (by exact_mod_cast hk))
  have pp : 0 < P := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    unfold P; linarith
  obtain ⟨R,L,r,psd⟩ := op4040_high_profile P b pp hb
  obtain ⟨c,lc⟩ := op4040_profile_limit P b pp hb R L r
  obtain ⟨G,pg,cg,eg⟩ := extension L c lc (fun t ht => (r t ht).2.2.2.continuousAt)
  obtain ⟨W,hw⟩ := op4040_high_mode_ode P b pp hb R L r
  refine ⟨G,W,⟨pg,cg,fun x hx => ?_⟩,fun h' => (h h').elim,fun _ => ?_⟩
  · have t : (k:ℝ)*(k+d-2)+Pot d P x = (P+2*b)^2+P*(P+1)/(sinh x)^2 := by
      unfold Pot P b; ring
    rw [t]
    dsimp only
    rw [eg x hx]
    exact ⟨(hw x hx).1, (hw x hx).2.1.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [eg y hy]; rfl), (hw x hx).2.2⟩
  intro n N ρ pρ dh a u ha
  apply le_trans (psd (p:=n) a u ha _ (fun x hx =>
    inv_pos.mpr (pow_pos (sinh_pos_iff.mpr (pρ x hx)) _)) dh)
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [eg _ (pρ _ (half_pos (add_pos (ha i) (ha j)))),neg_mul,exp_neg,two_mul,exp_add,sq (exp _)]
  <;> rfl
end
end FullProfiles

open Real Finset Filter Topology FullProfiles in
theorem op4040_mixed_profiles (d p : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (ρ : ℝ → ℝ) (pρ : ∀ x : ℝ, 0 < x → 0 < ρ x) (cρ : ConvexOn ℝ (Set.Ioi 0) ρ)
    (dh : ∀ x : ℝ, 0 < x → HasDerivAt (fun t => ((sinh (ρ t))^2)⁻¹)
      (((1+((sinh (ρ x))^2)⁻¹)/((sinh (ρ x))^2)⁻¹)^p*
        ((sinh (ρ x))^2)⁻¹/(((sinh (ρ x))^2)⁻¹+p)) x) :
    ∃ G : ℕ → ℝ → ℝ, (∀ k, ∀ x : ℝ, 0 ≤ x → 0 < G k x) ∧
      (∀ k, ContinuousOn (G k) (Set.Ici 0)) ∧
      (∀ k ≤ p, ∀ x, G k x = op3583_radial_term d p (p-k) (cosh x)) ∧
      (∀ k : ℕ, p < k → ∀ {N : ℕ} (a u : Fin N → ℝ), (∀ i, 0 < a i) →
        0 ≤ ∑ i, ∑ j, u i*u j * ((G k (ρ ((a i+a j)/2)))^2)⁻¹) ∧
      ∀ (m : ℕ) (f : ℕ → ℝ), (∀ z : ℝ, |z| ≤ 1 →
        0 ≤ 1 + ∑ k ∈ Icc 1 m, f k*spherical_zonal_term d k z) →
      ∀ x y : ℝ, 0 < x → 0 < y → ∀ z : ℝ, |z| ≤ 1 →
        let B := fun k => G k (ρ x)*G k (ρ y)/(G k (ρ ((x+y)/2)))^2
        0 ≤ B 0 + ∑ k ∈ Icc 1 m, f k*B k*spherical_zonal_term d k z := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  choose G W hm using fun k => build d p k h hp
  have g (k) := (hm k).1
  have pg (k) := (g k).1
  refine ⟨G,pg,fun k => (g k).2.1,fun k => (hm k).2.1,
    fun k hk N => (hm k).2.2 hk p N ρ pρ dh, ?_⟩
  intro m f hf x y hx hy z hz B
  let P := (p:ℝ)+(d-2)/2
  let Q := Pot d P
  let V := fun k t => D P t * G k t
  have pp : 0 < P := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    unfold P; linarith
  have hq := op4040_hyperbolic_potential P (((d:ℝ)-2)/2) pp
  obtain ⟨R,hR⟩ := hq
  have aq : AntitoneOn Q (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun t ht => (hR t ht).2.1.continuousAt.continuousWithinAt
    · exact fun t ht => (hR t (interior_subset ht)).2.1.differentiableAt.differentiableWithinAt
    intro t ht
    have h' := hR t (interior_subset ht)
    exact h'.2.1.deriv.trans_le h'.2.2
  have pv (k) (t : ℝ) (ht : 0 < t) : 0 < V k t := mul_pos (exp_pos _) (pg k t ht.le)
  have dv (k) (t : ℝ) (ht : 0 < t) : HasDerivAt (V k) (W k t) t := ((g k).2.2 t ht).2.1
  have av (k) : AntitoneOn (V k) (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun t ht => (dv k t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dv k t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(dv k t (interior_subset ht)).deriv]
    exact ((g k).2.2 t (interior_subset ht)).1
  have dw (k) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (W k) (((k:ℝ)*(k+d-2)+Q t)*V k t) t := ((g k).2.2 t ht).2.2
  have l (k : ℕ) := (op4040_bounded_mode_energy (fun t => (k:ℝ)*(k+d-2)+Q t)
    (V k) (W k) (fun t ht => add_nonneg (mul_nonneg (Nat.cast_nonneg k)
      (by linarith [Nat.cast_nonneg (α:=ℝ) k])) (hR t ht).1.le)
    (fun _ hu _ hv huv => add_le_add le_rfl (aq hu hv huv)) (pv k) (dv k) (dw k)
    ⟨V k 1, by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      exact av k (Set.mem_Ioi.mpr zero_lt_one) (zero_lt_one.trans_le ht) ht⟩).2
  have arg := op4040_ode_angular_midpoint d m hd V W Q R hR pv
    (fun k _ s t hs st => av k hs (hs.trans_le st) st) (fun k _ => dv k) (fun k _ => dw k)
    (fun k _ => l k) ρ pρ cρ f 1 hf x y hx hy z hz
  have a := pρ x hx
  have b := pρ y hy
  have c := pρ _ (half_pos (add_pos hx hy))
  have pB : 0 < B 0 :=
    div_pos (mul_pos (pg 0 _ a.le) (pg 0 _ b.le)) (pow_pos (pg 0 _ c.le) _)
  apply le_trans (mul_nonneg pB.le arg)
  rw [mul_add,mul_one,mul_sum]
  refine le_of_eq (congrArg (B 0 + ·) (sum_congr rfl fun k _ => ?_))
  have := pg 0 _ a.le
  have py := pg 0 _ b.le
  have pc := pg 0 _ c.le
  have pk := pg k _ c.le
  have d1 : 0 < D P (ρ x) := exp_pos _
  have d2 : 0 < D P (ρ y) := exp_pos _
  have d3 : 0 < D P (ρ ((x+y)/2)) := exp_pos _
  dsimp only [B,V]
  field_simp
