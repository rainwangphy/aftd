import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Angle
import AFTD.Kb.Tcs.Op3583Radial
import AFTD.Kb.Tcs.Op3583SphericalOperator
import AFTD.Kb.Tcs.Op3583DistanceSevenExpansion

/-!
# op3583_seventh_moment_equations

Topic: combinatorics   Node: d6844ebf1b0a

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

For any finite family of unit directions in real Euclidean eight-space and real parameters r and t, constancy on the unit sphere of the sum of r_i^7 times the seventh powers of t_i minus the directional inner product forces all seven indicated weighted angular sums to vanish on the unit sphere.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_seventh_moment_equations {ι : Type} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 8)) (hv : ∀ i, ‖v i‖ = 1)
    (r : ι → ℝ) (t : ι → ℝ)
    (hc : ∃ K : ℝ, ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 →
      (∑ i, (r i)^7 * (t i - inner ℝ u (v i))^7) = K) :
    ∀ l : Fin 7, ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 →
      (∑ i, (r i)^7 * op3583_radial l (t i) * op3583_angle l (inner ℝ u (v i))) = 0 := by
  classical
  let F := fun l : Fin 7 =>
    ∑ i, ((r i)^7 * op3583_radial l (t i)) •
      (fun u => op3583_angle l (inner ℝ u (v i)))
  let L := fun l : Fin 7 => ((l.val : ℝ)+1)*((l.val : ℝ)+7)
  have hL : Function.Injective L := by
    intro i j he
    have hi : 0 ≤ (i.val:ℝ) := by positivity
    have hj : 0 ≤ (j.val:ℝ) := by positivity
    apply Fin.ext
    suffices (i.val:ℝ) = j.val by exact_mod_cast this
    unfold L at he
    rcases lt_trichotomy (i.val:ℝ) j.val with h|h|h
    · nlinarith
    · exact h
    · nlinarith
  have step (s : Finset (Fin 7)) (a : Fin 7 → ℝ) (K : ℝ)
      (h : ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 → ∑ l ∈ s, a l * F l u = K)
      (u : EuclideanSpace ℝ (Fin 8)) (hu : ‖u‖ = 1) :
      ∑ l ∈ s, a l * L l * F l u = 0 := by
    obtain ⟨A,hA,hB⟩ := op3583_spherical_operator u hu
    have hF (l : Fin 7) : A (F l) = L l * F l u := by
      simp only [F,map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.smul_apply,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [hB (v i) (hv i)]
      unfold L
      ring
    have he := hA (∑ l ∈ s, a l • F l) K (by
      intro x hx
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h x hx)
    simpa only [map_sum,map_smul,smul_eq_mul,hF,mul_assoc] using he
  have elim (s : Finset (Fin 7)) (a : Fin 7 → ℝ) (K : ℝ)
      (h : ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 → ∑ l ∈ s, a l * F l u = K) :
      ∀ l ∈ s, ∀ u, ‖u‖ = 1 → a l * F l u = 0 := by
    induction s using Finset.induction_on generalizing a K with
    | empty => simp
    | @insert i s hi ih =>
      have hs (u) (hu : ‖u‖ = 1) :
          ∑ l ∈ s, (a l*(L l-L i))*F l u = -(L i*K) := by
        have ht := step _ _ _ h u hu
        have hm := h u hu
        rw [sum_insert hi] at ht hm
        trans (∑ l ∈ s, a l*L l*F l u) - L i * ∑ l ∈ s, a l*F l u
        · rw [mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        linear_combination ht - L i * hm
      have hg := ih (fun l => a l*(L l-L i)) _ hs
      have ht (l : Fin 7) (hl : l ∈ s) (u) (hu : ‖u‖ = 1) : a l*F l u = 0 := by
        have hn : L l-L i ≠ 0 := sub_ne_zero.mpr (hL.ne (by rintro rfl; contradiction))
        apply mul_left_cancel₀ hn
        rw [mul_zero,← hg l hl u hu]
        ring
      intro l hl u hu
      rcases mem_insert.mp hl with rfl|hl
      · have hn := step _ _ _ h u hu
        rw [sum_insert hi,sum_eq_zero (fun k hk => show a k*L k*F k u = 0 by
          rw [mul_right_comm,ht k hk u hu,zero_mul]),add_zero,mul_right_comm] at hn
        exact (mul_eq_zero.mp hn).resolve_right (by unfold L; positivity)
      · exact ht l hl u hu
  let b : Fin 7 → ℝ := ![-7/448,49/6720,-49/11648,3/128,-189/23040,21/640,-3/640]
  let C := fun y : ℝ => y^7+21*y^5/8+21*y^3/16+7*y/64
  obtain ⟨K,hK⟩ := hc
  have he (u) (hu : ‖u‖ = 1) :
      ∑ l, b l*F l u = K - ∑ i, (r i)^7*C (t i) := by
    rw [eq_sub_iff_add_eq,← hK u hu]
    simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [op3583_distance_seven_expansion,mul_add ((r i)^7) (C (t i)),mul_sum,add_comm ((r i)^7*C (t i))]
    apply congrArg (· + (r i)^7*C (t i))
    apply sum_congr rfl
    intro l _
    unfold b
    ring
  intro l u hu
  have hb : b l ≠ 0 := by fin_cases l <;> norm_num [b]
  have hm := (mul_eq_zero.mp (elim univ b _ he l (mem_univ _) u hu)).resolve_left hb
  simpa only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hm
