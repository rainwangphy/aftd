import AFTD.Prelude
import AFTD.Kb.Tcs.Op3950VolterraCost
import AFTD.Kb.Tcs.Op3583VolterraRadial
import AFTD.Kb.Tcs.Op3583RadialRecOde
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583VolterraNegative
import AFTD.Kb.Tcs.Op3583RadialRec

/-!
# op3950_radial_mode

Topic: combinatorics   Node: 6a61ba86251f

Provenance: helper lemma. For OP-3950, the two-polynomial bound motivated by arXiv:2612.17520 §4.4 and arXiv:2612.00830 §2. Uses the all-order radial transport and quadratic form estimates of OP-3583.

For d≥2 real and natural j<p let G(t) be the OP-3583 radial function of index j at exp(t/p). For a finite Gram matrix M killing the masses wᵢG(uᵢ) at nonnegative times uᵢ, the weighted quadratic form of M multiplied entrywise by f+q times the Volterra increment (that is, f+q·inc) is nonpositive whenever q≥max(0,(1−((p−j)/p)²)f).
-/

open Finset in
theorem op3950_radial_mode {ι : Type} [Fintype ι] (d : ℝ) (hd : 2 ≤ d)
    (p j : ℕ) (hj : j < p) (f q : ℝ)
    (hc : max 0 ((1 - (((p-j:ℕ):ℝ) / p)^2) * f) ≤ q)
    (w u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (M : ι → ι → ℝ)
    (gram : ∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i k, M i k = ∑ l, A l i*A l k)
    (mom : ∀ k, ∑ i, w i*op3583_radial_term d p j (Real.exp (u i/p))*M i k=0) :
    let G := fun t : ℝ => op3583_radial_term d p j (Real.exp (t/p))
    (∑ i, ∑ k, w i*w k*M i k*(f+q*PowerSweep.ker (PowerSweep.inc G) (u i) (u k))) ≤ 0 := by
  intro G
  obtain ⟨a,h⟩ := op3583_volterra_radial d hd p j hj
  refine op3950_volterra_cost _ a _ _ h f q ((le_max_left _ _).trans hc) ?_ w u hu M gram mom
  intro t ht
  rcases le_total f 0 with hf|hf
  · exact Or.inr hf
  left
  let b := 2*(p:ℝ)+d-3
  have jj : (j:ℝ)+1 ≤ p := by exact_mod_cast hj
  have pp : 0 < (p:ℝ) := by linarith
  have hb : 2*(j:ℝ)-1 ≤ b := by unfold b; linarith
  have ode := op3583_radial_rec_ode j b hb (Real.exp (t/p))
    (Real.one_le_exp_iff.mpr (div_nonneg ht pp.le))
  have c := ode.2.2.2.1.comp t ((hasDerivAt_id' t).div_const (p:ℝ)).exp
  have e : a t*G t = (op3583_radial_rec j b (Real.exp (t/p))).2 *
      (Real.exp (t/p)*(1/p)) := (h.dg t ht).unique c
  have slope : a t ≤ j / (p:ℝ) := by
    apply (mul_le_mul_iff_left₀ (show 0 < G t from ode.1)).mp
    rw [e]
    field_simp
    convert ode.2.2.1 using 1 <;> first | rfl | ring
  have lo : (0:ℝ) ≤ ((p-j:ℕ):ℝ) / p := by positivity
  have hi : ((p-j:ℕ):ℝ) / p ≤ 1-a t := by
    rw [Nat.cast_sub hj.le,sub_div,div_self pp.ne']
    exact sub_le_sub_left slope _
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ lo hi 2) _) hf)
    ((le_max_right _ _).trans hc)
