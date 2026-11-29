import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op2468_blackburn_stability_lower_bound_eventually

Topic: information   Node: a3b90cd2fff0

Provenance: original. Related work: OP-2468 (proposed here, building on the theorem that optimal Blackburn codes attain the maximum size of non-overlapping codes): the lower-bound half of the conjectured stability modulus K_n, via perturbed Blackburn codes. Faithful restatement of the retired op2468_blackburn_stability_lower_bound, whose real-valued liminf also forced an upper bound.

For an integer n >= 2, let lambda = (n - 1) / n, c_n = lambda^(n - 1) / n, and K_n = 2 * sqrt(2 / (n - 1)) * lambda^((n + 1) / 2). With non-overlapping codes, optimal Blackburn codes (I^(n-1) J and J I^(n-1) with |I| = lambda q), code_dist the normalized symmetric-difference distance to the nearest optimal Blackburn code, max_dist q epsilon its supremum over non-overlapping codes of size at least (c_n - epsilon) q^n, and M epsilon the limsup over q = m n of max_dist, the liminf of M epsilon / sqrt epsilon as epsilon tends to 0 from above is at least K_n (in the extended reals): for every eta > 0, eventually as epsilon tends to 0 from above, (K_n - eta) sqrt epsilon <= M epsilon.
-/

lemma in1284_pi_card_le {N q : ℕ} (A : Fin (N+1) → Finset (Fin q)) (a c : ℕ)
    (h1 : ∀ i : Fin N, (A i.castSucc).card ≤ a) (h2 : (A (Fin.last N)).card ≤ c) :
    (Fintype.piFinset A).card ≤ a ^ N * c := by
  rw [Fintype.card_piFinset, Fin.prod_univ_castSucc]
  apply Nat.mul_le_mul _ h2
  calc ∏ i : Fin N, (A i.castSucc).card ≤ ∏ _i : Fin N, a :=
        Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => h1 i)
    _ = a ^ N := by simp

lemma in1284_pi_card_eq {N q : ℕ} (A : Fin (N+1) → Finset (Fin q)) (a c : ℕ)
    (h1 : ∀ i : Fin N, (A i.castSucc).card = a) (h2 : (A (Fin.last N)).card = c) :
    (Fintype.piFinset A).card = a ^ N * c := by
  rw [Fintype.card_piFinset, Fin.prod_univ_castSucc]
  simp [h1, h2]

lemma in1284_pi_card_eq' {N q : ℕ} (A : Fin (N+1) → Finset (Fin q)) (a c : ℕ)
    (h1 : (A 0).card = c) (h2 : ∀ i : Fin N, (A i.succ).card = a) :
    (Fintype.piFinset A).card = c * a ^ N := by
  rw [Fintype.card_piFinset, Fin.prod_univ_succ]
  simp [h1, h2]

lemma in1284_binom (N : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    1 + N * u + (N * (N - 1) / 2) * u ^ 2 ≤ (1 + u) ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + u) k]
    push_cast
    have h0 : 0 ≤ (k:ℝ) := by positivity
    have h1 : 0 ≤ (k * (k - 1) / 2 : ℝ) * u ^ 3 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast hk
        have : 0 ≤ (k * (k - 1) / 2 : ℝ) := by nlinarith
        positivity
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1 + u)]

/-- the perturbed code: first `N` symbols in `S`, the last outside. -/
lemma in1284_code (N m x : ℕ) (hN : 1 ≤ N) (hx : x ≤ m) :
    ∃ C : Finset (Fin (N+1) → Fin (m * (N+1))),
      C.card = (N * m + x) ^ N * (m - x) ∧
      (∀ u ∈ C, ∀ v ∈ C, ∀ k : ℕ, 0 < k → k < N + 1 →
        ∀ hk1 : k - 1 < N + 1, ∀ hk2 : N + 1 - k + (k - 1) < N + 1,
          u ⟨k - 1, hk1⟩ ≠ v ⟨N + 1 - k + (k - 1), hk2⟩) ∧
      ∀ B : Finset (Fin (N+1) → Fin (m * (N+1))),
        (∃ (I : Finset (Fin (m * (N+1)))), (N + 1) * I.card = (N + 1 - 1) * (m * (N+1)) ∧
          (B = Finset.filter (fun w => (∀ (i : Fin (N+1)), i.val < N + 1 - 1 → w i ∈ I) ∧
            w ⟨N + 1 - 1, by omega⟩ ∉ I) Finset.univ ∨
           B = Finset.filter (fun w => w ⟨0, by omega⟩ ∉ I ∧
            (∀ (i : Fin (N+1)), 0 < i.val → w i ∈ I)) Finset.univ)) →
        B.card = (N * m) ^ N * m ∧ (C ∩ B).card ≤ (N * m) ^ N * (m - x) := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (m * (N+1))))) (n := N * m + x)
    (by simp; nlinarith)
  have hSc : Sᶜ.card = m - x := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
    have : m * (N + 1) = N * m + m := by ring
    omega
  have hlast : ∀ h : N + 1 - 1 < N + 1, (⟨N + 1 - 1, h⟩ : Fin (N+1)) = Fin.last N :=
    fun h => Fin.ext (by simp)
  refine ⟨Fintype.piFinset (fun i : Fin (N+1) => if i.val < N then S else Sᶜ), ?_, ?_, ?_⟩
  · apply in1284_pi_card_eq
    · intro i; simp [hS]
    · simp [hSc]
  · intro u hu v hv k hk0 hkn hk1 hk2 he
    rw [Fintype.mem_piFinset] at hu hv
    have h1 := hu ⟨k - 1, hk1⟩
    have h2 := hv ⟨N + 1 - k + (k - 1), hk2⟩
    have e1 : k - 1 < N := by omega
    have e2 : ¬ (N + 1 - k + (k - 1) < N) := by omega
    simp only [e1, e2, if_true, if_false, Finset.mem_compl] at h1 h2
    exact h2 (he ▸ h1)
  · rintro B ⟨I, hI, hB⟩
    have hIc : I.card = N * m := by
      have : (N + 1 - 1) * (m * (N + 1)) = (N + 1) * (N * m) := by
        rw [show N + 1 - 1 = N by omega]; ring
      rw [this] at hI
      exact Nat.eq_of_mul_eq_mul_left (by omega) hI
    have hIcc : Iᶜ.card = m := by
      rw [Finset.card_compl, Fintype.card_fin, hIc]
      have : m * (N + 1) = N * m + m := by ring
      omega
    rcases hB with rfl | rfl
    · constructor
      · rw [show Finset.filter (fun w : Fin (N+1) → Fin (m * (N+1)) =>
            (∀ (i : Fin (N+1)), i.val < N + 1 - 1 → w i ∈ I) ∧
            w ⟨N + 1 - 1, by omega⟩ ∉ I) Finset.univ
            = Fintype.piFinset (fun i : Fin (N+1) => if i.val < N then I else Iᶜ) by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
          constructor
          · rintro ⟨h1, h2⟩ i
            split_ifs with h
            · exact h1 i (by omega)
            · have : i = ⟨N + 1 - 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [this, Finset.mem_compl]; exact h2
          · intro h
            refine ⟨fun i hi => ?_, ?_⟩
            · have := h i
              rwa [if_pos (by omega)] at this
            · have := h ⟨N + 1 - 1, by omega⟩
              rw [if_neg (by simp)] at this
              exact Finset.mem_compl.1 this]
        apply in1284_pi_card_eq
        · intro i; simp [hIc]
        · simp [hIcc]
      · refine (Finset.card_le_card (t := Fintype.piFinset
          (fun i : Fin (N+1) => if i.val < N then I else Sᶜ)) ?_).trans ?_
        · intro w hw
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Fintype.mem_piFinset] at hw ⊢
          intro i
          split_ifs with h
          · exact hw.2.1 i (by omega)
          · have := hw.1 i
            rwa [if_neg h] at this
        · apply in1284_pi_card_le
          · intro i; simp [hIc]
          · simp [hSc]
    · constructor
      · rw [show Finset.filter (fun w : Fin (N+1) → Fin (m * (N+1)) => w ⟨0, by omega⟩ ∉ I ∧
            (∀ (i : Fin (N+1)), 0 < i.val → w i ∈ I)) Finset.univ
            = Fintype.piFinset (fun i : Fin (N+1) => if i.val = 0 then Iᶜ else I) by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
          constructor
          · rintro ⟨h1, h2⟩ i
            split_ifs with h
            · have : i = ⟨0, by omega⟩ := Fin.ext h
              rw [this, Finset.mem_compl]; exact h1
            · exact h2 i (by omega)
          · intro h
            refine ⟨?_, fun i hi => ?_⟩
            · have := h ⟨0, by omega⟩
              rw [if_pos rfl] at this
              exact Finset.mem_compl.1 this
            · have := h i
              rwa [if_neg (by omega)] at this]
        rw [in1284_pi_card_eq' _ (N * m) m]
        · ring
        · simp [hIcc]
        · intro i; simp [hIc]
      · refine (Finset.card_le_card (t := Fintype.piFinset
          (fun i : Fin (N+1) => if i.val = 0 then Iᶜ else if i.val < N then I else Sᶜ)) ?_).trans ?_
        · intro w hw
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Fintype.mem_piFinset] at hw ⊢
          intro i
          split_ifs with h h'
          · have : i = ⟨0, by omega⟩ := Fin.ext h
            rw [this, Finset.mem_compl]; exact hw.2.1
          · exact hw.2.2 i (by omega)
          · have := hw.1 i
            rwa [if_neg h'] at this
        · apply in1284_pi_card_le
          · intro i
            by_cases h : (i.castSucc : Fin (N+1)).val = 0
            · rw [if_pos h, hIcc]
              nlinarith
            · rw [if_neg h, if_pos (by simp)]
              simp [hIc]
          · have h1 : ¬ ((Fin.last N : Fin (N+1)).val = 0) := by simp; omega
            rw [if_neg h1, if_neg (by simp), hSc]

lemma in1284_real (N m x : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) (hxm : x ≤ m) (c ε s θ : ℝ)
    (hc : c * ((m:ℝ) * (N + 1)) ^ (N + 1) = ((N:ℝ) * m) ^ N * m) (hc0 : 0 < c)
    (hs : 0 ≤ s) (hε : ε = s ^ 2) (hθ : 0 ≤ θ)
    (hcond : c * (N * (N + 1) / 2) * θ ^ 2 + c * (N * (N - 1) / 2) * N * θ ^ 3 * s ≤ 1)
    (hxle : (x:ℝ) ≤ θ * s * N * m) (hxge : θ * s * N * m - 1 < x) :
    (c - ε) * ((m:ℝ) * (N + 1)) ^ (N + 1) ≤ ((N:ℝ) * m + x) ^ N * ((m:ℝ) - x) ∧
    ∀ D CB : ℝ, D + 2 * CB = ((N:ℝ) * m + x) ^ N * ((m:ℝ) - x) + ((N:ℝ) * m) ^ N * m →
      CB ≤ ((N:ℝ) * m) ^ N * ((m:ℝ) - x) →
      2 * c * N * θ * s - ε - 2 * c / m ≤ D / ((m:ℝ) * (N + 1)) ^ (N + 1) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hxmR : (x:ℝ) ≤ m := by exact_mod_cast hxm
  have hx0 : (0:ℝ) ≤ x := by positivity
  set Q : ℝ := (N:ℝ) * m with hQ
  have hQ0 : 0 < Q := by positivity
  set T : ℝ := ((m:ℝ) * (N + 1)) ^ (N + 1) with hT
  have hT0 : 0 < T := by positivity
  set u : ℝ := x / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hQu : Q + x = Q * (1 + u) := by rw [hu]; field_simp
  have hmu : (m:ℝ) - x = m * (1 - N * u) := by
    rw [hu, hQ]; field_simp
  have hNu : N * u ≤ 1 := by
    rw [hu, hQ, mul_div_assoc', div_le_one (by positivity)]
    nlinarith
  have huθ : u ≤ θ * s := by
    rw [hu, div_le_iff₀ hQ0, hQ]; nlinarith
  have hbin := in1284_binom N u hu0
  set A : ℝ := (N * (N + 1) / 2)
  set Dd : ℝ := (N * (N - 1) / 2)
  have hDd : 0 ≤ Dd := by
    have : 0 ≤ (N:ℝ) - 1 := by linarith
    positivity
  have hP : Q ^ N * m * (1 - A * u ^ 2 - Dd * N * u ^ 3) ≤ (Q + x) ^ N * ((m:ℝ) - x) := by
    rw [hQu, hmu, mul_pow Q (1 + u) N]
    have h1 : (1 - A * u ^ 2 - Dd * N * u ^ 3) = (1 + N * u + Dd * u ^ 2) * (1 - N * u) := by
      simp only [A, Dd]; ring
    rw [h1]
    have h2 : 0 ≤ 1 - N * u := by linarith
    have h3 : 0 ≤ Q ^ N * m := by positivity
    calc Q ^ N * m * ((1 + N * u + Dd * u ^ 2) * (1 - N * u))
        = Q ^ N * m * (1 - N * u) * (1 + N * u + Dd * u ^ 2) := by ring
      _ ≤ Q ^ N * m * (1 - N * u) * (1 + u) ^ N := by
          apply mul_le_mul_of_nonneg_left hbin; positivity
      _ = Q ^ N * (1 + u) ^ N * (m * (1 - N * u)) := by ring
  have hsmall : c * (A * u ^ 2 + Dd * N * u ^ 3) ≤ ε := by
    have hA0 : 0 ≤ A := by positivity
    have e1 : u ^ 2 ≤ (θ * s) ^ 2 := pow_le_pow_left₀ hu0 huθ 2
    have e2 : u ^ 3 ≤ (θ * s) ^ 3 := pow_le_pow_left₀ hu0 huθ 3
    have e3 : c * (A * u ^ 2 + Dd * N * u ^ 3) ≤ c * (A * (θ * s) ^ 2 + Dd * N * (θ * s) ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ hc0.le
      have : 0 ≤ Dd * N := by positivity
      nlinarith
    have e4 : c * (A * (θ * s) ^ 2 + Dd * N * (θ * s) ^ 3)
        = s ^ 2 * (c * A * θ ^ 2 + c * Dd * N * θ ^ 3 * s) := by ring
    have e5 : s ^ 2 * (c * A * θ ^ 2 + c * Dd * N * θ ^ 3 * s) ≤ s ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hcond (sq_nonneg s)
    rw [hε]
    linarith
  have hPT : Q ^ N * m - ε * T ≤ (Q + x) ^ N * ((m:ℝ) - x) := by
    have : Q ^ N * m * (A * u ^ 2 + Dd * N * u ^ 3) ≤ ε * T := by
      rw [← hc]
      calc c * T * (A * u ^ 2 + Dd * N * u ^ 3) = T * (c * (A * u ^ 2 + Dd * N * u ^ 3)) := by ring
        _ ≤ T * ε := mul_le_mul_of_nonneg_left hsmall hT0.le
        _ = ε * T := by ring
    have e6 : Q ^ N * m * (1 - A * u ^ 2 - Dd * N * u ^ 3)
        = Q ^ N * m - Q ^ N * m * (A * u ^ 2 + Dd * N * u ^ 3) := by ring
    linarith
  have hcT : c * T = Q ^ N * m := hc
  refine ⟨by have e7 : (c - ε) * T = c * T - ε * T := by ring
             linarith, ?_⟩
  intro D CB hD hCB
  rw [le_div_iff₀ hT0]
  have hcm : c * T = Q ^ N * m := hc
  have hQx : 2 * c * N * θ * s * T - 2 * c / m * T ≤ 2 * Q ^ N * x := by
    have : 2 * c / m * T = 2 * Q ^ N := by
      field_simp
      linarith [hcm]
    rw [this]
    have h5 : 2 * c * N * θ * s * T = 2 * Q ^ N * (θ * s * N * m) := by
      have : 2 * c * N * θ * s * T = 2 * (c * T) * (θ * s * N) := by ring
      rw [this, hcm]; ring
    rw [h5]
    have : 0 ≤ 2 * Q ^ N := by positivity
    nlinarith
  have hQm : Q ^ N * ((m:ℝ) - x) = Q ^ N * m - Q ^ N * x := by ring
  have e8 : (2 * c * N * θ * s - ε - 2 * c / m) * T
      = 2 * c * N * θ * s * T - ε * T - 2 * c / m * T := by ring
  linarith

lemma in1284_symm {α : Type*} [DecidableEq α] (C B : Finset α) :
    (symmDiff C B).card + 2 * (C ∩ B).card = C.card + B.card := by
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter C B
  have h2 := Finset.card_sdiff_add_card_inter B C
  rw [Finset.inter_comm] at h2
  omega

lemma in1284_le_two {N q : ℕ} (hq : 0 < q) (C B : Finset (Fin (N+1) → Fin q)) :
    ((symmDiff C B).card : ℝ) / (q : ℝ) ^ (N + 1) ≤ 2 := by
  have h := in1284_symm C B
  have hC : C.card ≤ q ^ (N + 1) := by
    simpa [Fintype.card_fun] using Finset.card_le_univ C
  have hB : B.card ≤ q ^ (N + 1) := by
    simpa [Fintype.card_fun] using Finset.card_le_univ B
  have h3 : (symmDiff C B).card ≤ 2 * q ^ (N + 1) := by omega
  have h4 : ((symmDiff C B).card : ℝ) ≤ 2 * (q : ℝ) ^ (N + 1) := by exact_mod_cast h3
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem op2468_blackburn_stability_lower_bound_eventually (n : ℕ) (hn : 2 ≤ n) :
    let lam : ℝ := (n - 1 : ℝ) / n
    let c_n : ℝ := lam ^ (n - 1) / (n : ℝ)
    let K_n : ℝ := 2 * Real.sqrt (2 / (n - 1 : ℝ)) * lam ^ (((n : ℝ) + 1) / 2)
    let is_nonoverlapping (q : ℕ) (C : Finset (Fin n → Fin q)) : Prop :=
      ∀ u ∈ C, ∀ v ∈ C, ¬ ∃ (k : ℕ) (_ : 0 < k) (_ : k < n),
        ∀ i : Fin k, u ⟨i.val, by omega⟩ = v ⟨n - k + i.val, by omega⟩
    let optimal_blackburn (q : ℕ) : Set (Finset (Fin n → Fin q)) :=
      { B | ∃ (I : Finset (Fin q)), n * I.card = (n - 1) * q ∧
        (B = Finset.filter (fun w => (∀ (i : Fin n), i.val < n - 1 → w i ∈ I) ∧
          w ⟨n - 1, by omega⟩ ∉ I) Finset.univ ∨
         B = Finset.filter (fun w => w ⟨0, by omega⟩ ∉ I ∧
          (∀ (i : Fin n), 0 < i.val → w i ∈ I)) Finset.univ) }
    let code_dist (q : ℕ) (C : Finset (Fin n → Fin q)) : ℝ :=
      sInf { ((symmDiff C B).card : ℝ) / (q : ℝ) ^ n | B ∈ optimal_blackburn q }
    let max_dist (q : ℕ) (ε : ℝ) : ℝ :=
      sSup { d | ∃ C : Finset (Fin n → Fin q),
        is_nonoverlapping q C ∧ (c_n - ε) * (q : ℝ) ^ n ≤ C.card ∧ d = code_dist q C }
    let M (ε : ℝ) : ℝ :=
      Filter.limsup (fun m : ℕ => max_dist (m * n) ε) Filter.atTop
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (K_n - η) * Real.sqrt ε ≤ M ε := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 1 ≤ N := by omega
  intro lam c_n K_n is_nonoverlapping optimal_blackburn code_dist max_dist M η hη
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0:ℝ) < (N:ℝ) + 1 := by positivity
  have hlam : lam = (N:ℝ) / (N + 1) := by
    show (((N + 1 : ℕ) : ℝ) - 1) / ((N + 1 : ℕ) : ℝ) = _
    push_cast; ring
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hc : c_n = lam ^ N / (N + 1) := by
    show lam ^ (N + 1 - 1) / ((N + 1 : ℕ) : ℝ) = _
    rw [Nat.add_sub_cancel]; push_cast; ring
  have hc0 : 0 < c_n := by rw [hc]; positivity
  have hcT : ∀ m : ℕ, c_n * ((m:ℝ) * (N + 1)) ^ (N + 1) = ((N:ℝ) * m) ^ N * m := by
    intro m
    rw [hc, hlam, div_pow, mul_pow, mul_pow, pow_succ ((N:ℝ) + 1)]
    field_simp
    ring
  have hK2 : K_n ^ 2 * (N + 1) = 8 * c_n * N := by
    have hr : (lam ^ ((((N + 1 : ℕ) : ℝ) + 1) / 2)) ^ 2 = lam ^ (N + 2) := by
      rw [← Real.rpow_mul_natCast hlam0.le]
      rw [show (((N + 1 : ℕ) : ℝ) + 1) / 2 * ((2 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) by
        push_cast; ring]
      exact Real.rpow_natCast _ _
    have hs2 : (Real.sqrt (2 / (((N + 1 : ℕ) : ℝ) - 1))) ^ 2 = 2 / N := by
      rw [Real.sq_sqrt (by push_cast; simp only [add_sub_cancel_right]; positivity)]
      push_cast; ring
    show (2 * Real.sqrt (2 / (((N + 1 : ℕ) : ℝ) - 1)) *
      lam ^ ((((N + 1 : ℕ) : ℝ) + 1) / 2)) ^ 2 * (N + 1) = 8 * c_n * N
    rw [mul_pow, mul_pow, hs2, hr, hc, pow_add, hlam]
    have : (N:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hK0' : 0 ≤ K_n := by
    show 0 ≤ 2 * Real.sqrt (2 / (((N + 1 : ℕ) : ℝ) - 1)) * lam ^ ((((N + 1 : ℕ) : ℝ) + 1) / 2)
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hlam0.le _)
  have hK0 : 0 < K_n := by
    rcases hK0'.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hK2
      have : 0 < 8 * c_n * N := by positivity
      linarith [show (0:ℝ) ^ 2 * (N + 1) = 0 by ring]
  have hcN : 0 < 2 * c_n * N := by positivity
  set θ : ℝ := max 0 ((K_n - η / 2) / (2 * c_n * N)) with hθdef
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hθ1 : K_n - η / 2 ≤ 2 * c_n * N * θ := by
    have := le_max_right 0 ((K_n - η / 2) / (2 * c_n * N))
    rw [← hθdef] at this
    rw [div_le_iff₀ hcN] at this
    linarith
  have hθ2 : 2 * c_n * N * θ < K_n := by
    have : θ < K_n / (2 * c_n * N) := by
      rw [hθdef, max_lt_iff]
      exact ⟨by positivity, by apply div_lt_div_of_pos_right _ hcN; linarith⟩
    rw [lt_div_iff₀ hcN] at this
    linarith
  have hA : c_n * (N * (N + 1) / 2) * θ ^ 2 < 1 := by
    have hsq : (2 * c_n * N * θ) ^ 2 < K_n ^ 2 :=
      pow_lt_pow_left₀ hθ2 (by positivity) (by norm_num)
    have h := mul_lt_mul_of_pos_right hsq hN1
    have h8 : 0 < 8 * c_n * N := by positivity
    have e : 8 * c_n * N * (c_n * (N * (N + 1) / 2) * θ ^ 2) = (2 * c_n * N * θ) ^ 2 * (N + 1) := by
      ring
    by_contra hcon
    push_neg at hcon
    have := mul_le_mul_of_nonneg_left hcon h8.le
    linarith
  set γ : ℝ := 1 - c_n * (N * (N + 1) / 2) * θ ^ 2 with hγ
  have hγ0 : 0 < γ := by linarith
  set β : ℝ := c_n * (N * (N - 1) / 2) * N * θ ^ 3 with hβ
  have hβ0 : 0 ≤ β := by
    have : 0 ≤ (N:ℝ) - 1 := by linarith
    positivity
  set r : ℝ := min (η / 2) (min (γ / (β + 1)) (1 / (θ * N + 1))) with hr
  have hr0 : 0 < r := by
    apply lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hlim : Filter.Tendsto (fun ε : ℝ => Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this
  filter_upwards [self_mem_nhdsWithin, hlim (Iio_mem_nhds hr0)] with ε hε hsr
  simp only [Set.mem_Ioi] at hε
  simp only [Set.mem_preimage, Set.mem_Iio] at hsr
  set s := Real.sqrt ε with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg ε
  have hεs : ε = s ^ 2 := (Real.sq_sqrt hε.le).symm
  have hs1 : s ≤ η / 2 := le_trans hsr.le (min_le_left _ _)
  have hs2 : s ≤ γ / (β + 1) := le_trans hsr.le ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : s ≤ 1 / (θ * N + 1) := le_trans hsr.le ((min_le_right _ _).trans (min_le_right _ _))
  have hcond : c_n * (N * (N + 1) / 2) * θ ^ 2 + c_n * (N * (N - 1) / 2) * N * θ ^ 3 * s ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hs2
    have : β * s ≤ γ := by nlinarith
    rw [hβ] at this
    linarith
  have hθs : θ * s * N ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hs3
    nlinarith
  -- per m
  have hmd : ∀ m : ℕ, 1 ≤ m →
      2 * c_n * N * θ * s - ε - 2 * c_n / m ≤ max_dist (m * (N + 1)) ε ∧
      max_dist (m * (N + 1)) ε ≤ 2 := by
    intro m hm
    classical
    have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hq : 0 < m * (N + 1) := by positivity
    set x := ⌊θ * s * N * m⌋₊ with hxdef
    have hxle : (x:ℝ) ≤ θ * s * N * m := Nat.floor_le (by positivity)
    have hxge : θ * s * N * m - 1 < x := Nat.sub_one_lt_floor _
    have hxm : x ≤ m := by
      have : (x:ℝ) ≤ m := by nlinarith
      exact_mod_cast this
    obtain ⟨C, hCc, hCno, hCB⟩ := in1284_code N m x hN hxm
    obtain ⟨h1, h2⟩ := in1284_real N m x hN hm hxm c_n ε s θ (hcT m) hc0 hs0 hεs hθ0
      hcond hxle hxge
    have hC1 : is_nonoverlapping (m * (N + 1)) C := by
      rintro u hu v hv ⟨k, hk0, hk2, hk⟩
      exact hCno u hu v hv k hk0 hk2 (by omega) (by omega) (hk ⟨k - 1, by omega⟩)
    have hC2 : (c_n - ε) * (((m * (N + 1) : ℕ) : ℝ)) ^ (N + 1) ≤ C.card := by
      rw [hCc]
      push_cast [Nat.cast_sub hxm]
      exact h1
    obtain ⟨I0, -, hI0⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (m * (N + 1))))) (n := N * m)
      (by rw [Finset.card_univ, Fintype.card_fin, Nat.mul_comm m, Nat.add_mul, Nat.one_mul]
          exact Nat.le_add_right _ _)
    have hB0 : Finset.filter (fun w : Fin (N + 1) → Fin (m * (N + 1)) =>
        (∀ (i : Fin (N + 1)), i.val < N + 1 - 1 → w i ∈ I0) ∧
          w ⟨N + 1 - 1, by omega⟩ ∉ I0) Finset.univ ∈ optimal_blackburn (m * (N + 1)) :=
      ⟨I0, by rw [hI0, show N + 1 - 1 = N by omega]; ring, Or.inl rfl⟩
    have hcd2 : ∀ C' : Finset (Fin (N + 1) → Fin (m * (N + 1))), code_dist (m * (N + 1)) C' ≤ 2 := by
      intro C'
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨_, hB0, rfl⟩) (in1284_le_two hq C' _)
      rintro _ ⟨B, -, rfl⟩
      exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    have hcdl : 2 * c_n * N * θ * s - ε - 2 * c_n / m ≤ code_dist (m * (N + 1)) C := by
      apply le_csInf
      · exact ⟨_, _, hB0, rfl⟩
      rintro _ ⟨B, hB, rfl⟩
      obtain ⟨hBc, hCBc⟩ := hCB B hB
      have hid := in1284_symm C B
      have hid' : ((symmDiff C B).card : ℝ) + 2 * ((C ∩ B).card : ℝ)
          = ((N:ℝ) * m + x) ^ N * ((m:ℝ) - x) + ((N:ℝ) * m) ^ N * m := by
        have : ((symmDiff C B).card : ℝ) + 2 * ((C ∩ B).card : ℝ) = C.card + B.card := by
          exact_mod_cast hid
        rw [this, hCc, hBc]
        push_cast [Nat.cast_sub hxm]
        ring
      have hCB' : ((C ∩ B).card : ℝ) ≤ ((N:ℝ) * m) ^ N * ((m:ℝ) - x) := by
        have : ((C ∩ B).card : ℝ) ≤ (((N * m) ^ N * (m - x) : ℕ) : ℝ) := by exact_mod_cast hCBc
        push_cast [Nat.cast_sub hxm] at this
        exact this
      have := h2 _ _ hid' hCB'
      push_cast
      exact this
    have hmem : code_dist (m * (N + 1)) C ∈ {d | ∃ C : Finset (Fin (N + 1) → Fin (m * (N + 1))),
        is_nonoverlapping (m * (N + 1)) C ∧
          (c_n - ε) * (((m * (N + 1) : ℕ) : ℝ)) ^ (N + 1) ≤ C.card ∧
            d = code_dist (m * (N + 1)) C} := ⟨C, hC1, hC2, rfl⟩
    have hub : ∀ d ∈ {d | ∃ C : Finset (Fin (N + 1) → Fin (m * (N + 1))),
        is_nonoverlapping (m * (N + 1)) C ∧
          (c_n - ε) * (((m * (N + 1) : ℕ) : ℝ)) ^ (N + 1) ≤ C.card ∧
            d = code_dist (m * (N + 1)) C}, d ≤ 2 := by
      rintro _ ⟨C', -, -, rfl⟩
      exact hcd2 C'
    exact ⟨hcdl.trans (le_csSup ⟨2, hub⟩ hmem), csSup_le ⟨_, hmem⟩ hub⟩
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      2 * c_n * N * θ * s - ε - 2 * c_n / m ≤ max_dist (m * (N + 1)) ε ∧
      max_dist (m * (N + 1)) ε ≤ 2 :=
    Filter.eventually_atTop.2 ⟨1, fun m hm => hmd m hm⟩
  have hbu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun m : ℕ => max_dist (m * (N + 1)) ε) :=
    Filter.isBoundedUnder_of_eventually_le (hev.mono fun m h => h.2)
  have hg : Filter.Tendsto (fun m : ℕ => 2 * c_n * N * θ * s - ε - 2 * c_n / m)
      Filter.atTop (nhds (2 * c_n * N * θ * s - ε)) := by
    have h0 : Filter.Tendsto (fun m : ℕ => (2 * c_n) / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (2 * c_n)
    simpa using h0.const_sub (2 * c_n * N * θ * s - ε)
  have hl := Filter.limsup_le_limsup (hev.mono fun m h => h.1) hg.isCoboundedUnder_le hbu
  rw [hg.limsup_eq] at hl
  have hM : 2 * c_n * N * θ * s - ε ≤ M ε := hl
  have e1 := mul_le_mul_of_nonneg_right hθ1 hs0
  have e2 : ε ≤ η / 2 * s := by
    rw [hεs, pow_two]
    exact mul_le_mul_of_nonneg_right hs1 hs0
  have e3 : (K_n - η) * s = (K_n - η / 2) * s - η / 2 * s := by ring
  linarith
