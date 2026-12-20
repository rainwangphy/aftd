import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPacketPoleSpacing
import AFTD.Kb.Tcs.BonsaiTwoPacketSeparation
import AFTD.Kb.Tcs.BonsaiPacketFraction
import AFTD.Kb.Tcs.BonsaiPacketFullTest
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiRationalPacketAffine
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_terminal_packet_separation

Topic: combinatorics   Node: f12b7699fae7

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiments 69735, 69775 and 69792. Conditional exclusion of a terminal swap opposite another packet.

Let W be a nonzero equal-size forest form difference divided by Y−X and R any integer polynomial in X and Y. Assume the numbers of nonzero X terms of all integer linear combinations of the Y coefficients of W have greatest common divisor one. Take two natural sequences x and y tending to infinity with y minus x also tending to infinity and y eventually at most a constant times x. It is impossible for every integer linear combination of rows of R projected at x to agree eventually with the same linear combination of rows of W projected at y. Projection at z sends the jth power of X to 1/(z−j).
-/

open Filter Polynomial

lemma bonsai_terminal_packet_separation_linear {x y : ℕ → ℕ} {C₀ : ℕ}
    (hx : Tendsto x atTop atTop)
    (bound : ∀ᶠ i in atTop, y i ≤ C₀ * x i)
    (p : ℚ[X]) (hp : ∀ᶠ i in atTop, (y i : ℚ) = p.eval (x i : ℚ)) :
    ∃ a b : ℚ, ∀ᶠ i in atTop, (y i : ℚ) = a * (x i : ℚ) + b := by
  have h_deg : p.degree ≤ 1 := by
    by_contra hc
    have h_lt : degree (X : ℚ[X]) < degree p := by
      rw [degree_X]
      exact not_le.mp hc
    have lim := Tendsto.comp
      (abs_div_tendsto_atTop_atTop_of_degree_gt p X h_lt X_ne_zero)
      (BonsaiDirections.castTop hx)
    have ev := lim.eventually (eventually_gt_atTop (C₀ : ℚ))
    have hx_pos := (BonsaiDirections.castTop hx).eventually (eventually_gt_atTop (0 : ℚ))
    obtain ⟨i, h_lim, h_bound, h_eval, h_pos⟩ := (ev.and (bound.and (hp.and hx_pos))).exists
    have : (y i : ℚ) > C₀ * x i := by
      have h1 : |p.eval (x i : ℚ) / (x i : ℚ)| = (y i : ℚ) / (x i : ℚ) := by
        have : (0 : ℚ) ≤ (y i : ℚ) / (x i : ℚ) := by positivity
        rw [← h_eval, abs_of_nonneg this]
      have h2 : (C₀ : ℚ) < (y i : ℚ) / (x i : ℚ) := by
        have h_lim' : (C₀ : ℚ) < |p.eval (x i : ℚ) / (X : ℚ[X]).eval (x i : ℚ)| := h_lim
        rw [eval_X] at h_lim'
        rwa [h1] at h_lim'
      rw [lt_div_iff₀ h_pos] at h2
      exact h2
    exact not_le_of_gt this (by exact_mod_cast h_bound)
  obtain ⟨a, b, hp_eq⟩ := exists_eq_X_add_C_of_natDegree_le_one (natDegree_le_of_degree_le h_deg)
  use a, b
  filter_upwards [hp] with i hi
  rw [hi, hp_eq]
  simp

lemma bonsai_terminal_packet_separation_invert {x y : ℕ → ℕ} (hy : Tendsto y atTop atTop)
    (a b : ℚ) (h : ∀ᶠ i in atTop, (y i : ℚ) = a * (x i : ℚ) + b) :
    ∃ a' b' : ℚ, ∀ᶠ i in atTop, (x i : ℚ) = a' * (y i : ℚ) + b' := by
  have ha : a ≠ 0 := by
    rintro rfl
    have h_const : ∀ᶠ i in atTop, (y i : ℚ) = b := by
      filter_upwards [h] with i hi
      linarith
    have h_gt := (BonsaiDirections.castTop hy).eventually (eventually_gt_atTop b)
    obtain ⟨i, hi1, hi2⟩ := (h_const.and h_gt).exists
    linarith
  use a⁻¹, -b / a
  filter_upwards [h] with i hi
  rw [hi]
  field_simp
  ring

open Filter Polynomial in
theorem bonsai_terminal_packet_separation
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (W : Polynomial (Polynomial ℤ)) (nz : W ≠ 0)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (R : Polynomial (Polynomial ℤ)) (x y : ℕ → ℕ)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (C₀ : ℕ) (bound : ∀ᶠ i in atTop, y i ≤ C₀*x i)
    (sep : Tendsto (fun i => y i - x i) atTop atTop) :
    let test := fun (Z : Polynomial (Polynomial ℤ)) (c : ℕ → ℤ) =>
      ∑ i ∈ Z.support, C (c i) * Z.coeff i
    let proj := fun (P : Polynomial ℤ) (z : ℕ) => ∑ j ∈ P.support, (P.coeff j : ℚ) / ((z:ℚ) - j)
    (∀ d : ℕ, (∀ c, d ∣ (test W c).support.card) → d = 1) →
    (∀ c, ∀ᶠ i in atTop, proj (test R c) (x i) = proj (test W c) (y i)) → False := by
  intro test proj cop_W hproj
  let : Algebra ℚ (RatFunc ℚ) := BonsaiDirections.alg ℚ
  let M := BonsaiDirections.transfer y x hy hx
  have h_mem (c : ℕ → ℤ) : ∃ FW : RatFunc ℚ, FW ∈ M ∧ max FW.num.natDegree FW.denom.natDegree = (test W c).support.card := by
    obtain ⟨FW, PW, QW, hQW, hdegW, _, _, hevalW⟩ := bonsai_packet_fraction (test W c)
    obtain ⟨FR, PR, QR, hQR, hdegR, _, _, hevalR⟩ := bonsai_packet_fraction (test R c)
    refine ⟨FW, ⟨FR, ?_⟩, hdegW⟩
    have heW : ∀ᶠ i in atTop, BonsaiDirections.value FW (y i) = proj (test W c) (y i) := by
      have := hy.eventually hevalW
      filter_upwards [this] with i hi
      change RatFunc.eval (RingHom.id ℚ) (↑(y i)) FW = _
      exact hi.1
    have heR : ∀ᶠ i in atTop, BonsaiDirections.value FR (x i) = proj (test R c) (x i) := by
      have := hx.eventually hevalR
      filter_upwards [this] with i hi
      change RatFunc.eval (RingHom.id ℚ) (↑(x i)) FR = _
      exact hi.1
    filter_upwards [heW, heR, hproj c] with i hiW hiR hip
    rw [hiW, ← hip, hiR]
  have h_div (c : ℕ → ℤ) : Module.finrank M (RatFunc ℚ) ∣ (test W c).support.card := by
    obtain ⟨FW, hFW, hdeg⟩ := h_mem c
    rw [← hdeg]
    exact BonsaiDirections.divisor hFW
  have d := cop_W (Module.finrank M (RatFunc ℚ)) h_div
  have top : M = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp d
  have mem : (RatFunc.X : RatFunc ℚ) ∈ M := by rw [top]; trivial
  obtain ⟨r, hr⟩ := mem
  have heq : ∀ᶠ i in atTop, (y i : ℚ) = eval (x i : ℚ) r.num / eval (x i : ℚ) r.denom := by
    filter_upwards [hr] with i h
    rw [BonsaiDirections.value, RatFunc.eval_X] at h
    exact h
  have heq' := BonsaiDirections.exactPoly hx r.num r.denom (RatFunc.denom_ne_zero r) heq
  obtain ⟨a, b, hab⟩ := bonsai_terminal_packet_separation_linear hx bound (r.num / r.denom) heq'
  obtain ⟨a', b', ha'b'⟩ := bonsai_terminal_packet_separation_invert hy a b hab
  obtain ⟨c, hc_supp⟩ := bonsai_packet_full_test W
  obtain ⟨fR, P, Q, hQ, _, hQ_roots, _, hevalR⟩ := bonsai_packet_fraction (test R c)
  obtain ⟨fW, U, V, hV, _, _, hV_roots, hevalW⟩ := bonsai_packet_fraction (test W c)
  have ints : ∀ z : ℚ, Q.eval z = 0 → ∃ c : ℤ, z = c := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := hQ_roots z hz
    exact ⟨j, by simp⟩
  have gaps : ∀ p : ℕ, p.Prime → ∃ w : ℚ, ∃ d : ℕ, ¬p ∣ d ∧
      V.eval w = 0 ∧ U.eval w ≠ 0 ∧ V.eval (w+d) = 0 ∧ U.eval (w+d) ≠ 0 := by
    intro p hp
    obtain ⟨i, j, k, hj, hk, hmod⟩ := bonsai_packet_pole_spacing ha hb size W nz fac p hp
    have hj' : j ∈ (test W c).support := hc_supp i hj
    have hk' : k ∈ (test W c).support := hc_supp i hk
    rcases le_total j k with hle | hle
    · refine ⟨(j : ℚ), k - j, ?_, ?_, ?_, ?_, ?_⟩
      · intro hd
        have hk_eq : k = j + (k - j) := (Nat.add_sub_cancel' hle).symm
        obtain ⟨m, hm⟩ := hd
        have h_mod_eq : j % p = k % p := by
          rw [hk_eq, hm, Nat.add_mul_mod_self_left]
        exact hmod h_mod_eq
      · exact (hV_roots j hj').1
      · exact (hV_roots j hj').2
      · have : (j : ℚ) + ↑(k - j) = (k : ℚ) := by
          rw [← Nat.cast_add, Nat.add_sub_cancel' hle]
        rw [this]
        exact (hV_roots k hk').1
      · have : (j : ℚ) + ↑(k - j) = (k : ℚ) := by
          rw [← Nat.cast_add, Nat.add_sub_cancel' hle]
        rw [this]
        exact (hV_roots k hk').2
    · refine ⟨(k : ℚ), j - k, ?_, ?_, ?_, ?_, ?_⟩
      · intro hd
        have hj_eq : j = k + (j - k) := (Nat.add_sub_cancel' hle).symm
        obtain ⟨m, hm⟩ := hd
        have h_mod_eq : k % p = j % p := by
          rw [hj_eq, hm, Nat.add_mul_mod_self_left]
        exact hmod h_mod_eq.symm
      · exact (hV_roots k hk').1
      · exact (hV_roots k hk').2
      · have : (k : ℚ) + ↑(j - k) = (j : ℚ) := by
          rw [← Nat.cast_add, Nat.add_sub_cancel' hle]
        rw [this]
        exact (hV_roots j hj').1
      · have : (k : ℚ) + ↑(j - k) = (j : ℚ) := by
          rw [← Nat.cast_add, Nat.add_sub_cancel' hle]
        rw [this]
        exact (hV_roots j hj').2
  have eq : ∀ᶠ i in atTop, P.eval (x i : ℚ) / Q.eval (x i : ℚ) = U.eval (y i : ℚ) / V.eval (y i : ℚ) := by
    have heR := hx.eventually hevalR
    have heW := hy.eventually hevalW
    filter_upwards [heR, heW, hproj c] with i hiR hiW hip
    have h1 : P.eval (x i : ℚ) / Q.eval (x i : ℚ) = proj (test R c) (x i) := hiR.2
    have h2 : U.eval (y i : ℚ) / V.eval (y i : ℚ) = proj (test W c) (y i) := hiW.2
    rw [h1, hip, ← h2]
  exact BonsaiDirections.poleBlock hx hy sep P Q U V hQ hV ints gaps eq a' b' ha'b'
