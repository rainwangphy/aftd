import AFTD.Prelude

/-!
# op2468_blackburn_stability_case_n_two

Topic: information   Node: 88bf9fc68512

Provenance: original. Related work: arXiv:2611.28776, A Proof of Blackburn's Conjecture on Non-Overlapping Codes

For length n = 2, let lambda = 1/2, c_2 = 1/4, and K_2 = 1. A code C in Finset (Fin 2 -> Fin q) is non-overlapping if no nonempty proper prefix of any codeword equals a suffix of any codeword. Let optimal_blackburn q be the set of codes B in Finset (Fin 2 -> Fin q) for which there exists I in Finset (Fin q) with 2 * I.card = q such that B is either the code of pairs with first symbol in I and second outside I, or first outside I and second in I. Let code_dist q C be the real infimum sInf of { ((symmDiff C B).card : ℝ) / (q : ℝ) ^ 2 | B ∈ optimal_blackburn q }, and max_dist q epsilon be the supremum sSup of { d | ∃ C : Finset (Fin 2 → Fin q), is_nonoverlapping q C ∧ (c_2 - epsilon) * (q : ℝ) ^ 2 ≤ C.card ∧ d = code_dist q C }. Let M epsilon be the limsup of max_dist (m * 2) epsilon as m tends to atTop. Then M epsilon / Real.sqrt epsilon tends to nhds K_2 as epsilon tends to 0 from above in nhdsWithin 0 (Set.Ioi 0).
-/

lemma in1283_card_prod {q : ℕ} (X Y : Finset (Fin q)) :
    (Finset.univ.filter (fun w : Fin 2 → Fin q => w 0 ∈ X ∧ w 1 ∈ Y)).card
      = X.card * Y.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun w => (w 0, w 1)) (fun p => ![p.1, p.2]) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hw ⊢
    exact hw
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp ⊢
    simpa using hp
  · intro w _
    funext i
    fin_cases i <;> rfl
  · intro p _
    rfl

lemma in1283_card_B1 {q : ℕ} (I : Finset (Fin q)) :
    (Finset.univ.filter (fun w : Fin 2 → Fin q => w 0 ∈ I ∧ w 1 ∉ I)).card
      = I.card * (q - I.card) := by
  have h := in1283_card_prod I Iᶜ
  rw [Finset.card_compl, Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext w
  simp

lemma in1283_card_B2 {q : ℕ} (I : Finset (Fin q)) :
    (Finset.univ.filter (fun w : Fin 2 → Fin q => w 0 ∉ I ∧ w 1 ∈ I)).card
      = (q - I.card) * I.card := by
  have h := in1283_card_prod Iᶜ I
  rw [Finset.card_compl, Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext w
  simp

lemma in1283_symm {α : Type*} [DecidableEq α] (C B : Finset α) :
    (symmDiff C B).card + 2 * (C ∩ B).card = C.card + B.card := by
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter C B
  have h2 := Finset.card_sdiff_add_card_inter B C
  rw [Finset.inter_comm] at h2
  omega

lemma in1283_dev (m : ℕ) (ε : ℝ) (hε : 0 < ε) (cC x y : ℕ) (hxy : x + y ≤ m * 2)
    (hC : cC ≤ x * y) (hmx : m ≤ x)
    (hcard : (1/4 - ε) * ((m*2 : ℕ) : ℝ)^2 ≤ cC) :
    ((x:ℝ) - m) ≤ 2 * Real.sqrt ε * m := by
  have hsq := Real.sq_sqrt hε.le
  have hxyR : (x:ℝ) + y ≤ m*2 := by exact_mod_cast hxy
  have hCR : (cC:ℝ) ≤ x*y := by exact_mod_cast hC
  have hmxR : (m:ℝ) ≤ x := by exact_mod_cast hmx
  push_cast at hcard
  have hy : (0:ℝ) ≤ y := by positivity
  have hx : (0:ℝ) ≤ x := by positivity
  have h4 : (2 * Real.sqrt ε * m) ^ 2 = 4 * ε * m ^ 2 := by
    calc (2 * Real.sqrt ε * m) ^ 2 = 4 * (Real.sqrt ε ^ 2) * m ^ 2 := by ring
      _ = 4 * ε * m ^ 2 := by rw [hsq]
  have hxy2 : (x:ℝ) * y ≤ x * (m * 2 - x) := by
    apply mul_le_mul_of_nonneg_left _ hx
    linarith
  have hsq' : ((x:ℝ) - m) ^ 2 ≤ (2 * Real.sqrt ε * m) ^ 2 := by
    rw [h4]; nlinarith
  have hpos : 0 ≤ 2 * Real.sqrt ε * m := by positivity
  nlinarith

lemma in1283_upper (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (C : Finset (Fin 2 → Fin (m*2)))
    (hdis : ∀ u ∈ C, ∀ v ∈ C, u 0 ≠ v 1)
    (hcard : (1/4 - ε) * ((m*2 : ℕ) : ℝ)^2 ≤ C.card) :
    ∃ B : Finset (Fin 2 → Fin (m*2)), (∃ I : Finset (Fin (m*2)), 2 * I.card = m*2 ∧
        (B = Finset.univ.filter (fun w => w 0 ∈ I ∧ w 1 ∉ I) ∨
         B = Finset.univ.filter (fun w => w 0 ∉ I ∧ w 1 ∈ I))) ∧
      ((symmDiff C B).card : ℝ) / ((m*2 : ℕ) : ℝ)^2 ≤ ε + Real.sqrt ε := by
  classical
  set S0 := C.image (fun w => w 0) with hS0
  set S1 := C.image (fun w => w 1) with hS1
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [S0, S1, Finset.mem_image] at hx hx'
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, hv'⟩ := hx'
    exact hdis u hu v hv hv'.symm
  have hab : S0.card + S1.card ≤ m*2 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (S0 ∪ S1)
  have hCsub : C ⊆ Finset.univ.filter
      (fun w : Fin 2 → Fin (m*2) => w 0 ∈ S0 ∧ w 1 ∈ S1) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.mem_image_of_mem _ hw, Finset.mem_image_of_mem _ hw⟩
  have hCab : C.card ≤ S0.card * S1.card :=
    (Finset.card_le_card hCsub).trans (in1283_card_prod S0 S1).le
  have hs0 := Real.sqrt_nonneg ε
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have key : ∀ (B : Finset (Fin 2 → Fin (m*2))) (E : ℕ), B.card = m*m →
      (C \ B).card ≤ E → (E : ℝ) ≤ 2 * Real.sqrt ε * m * m →
      ((symmDiff C B).card : ℝ) / ((m*2 : ℕ) : ℝ)^2 ≤ ε + Real.sqrt ε := by
    intro B E hB hE hER
    have h1 := in1283_symm C B
    have h2 := Finset.card_sdiff_add_card_inter C B
    have h3 : (symmDiff C B).card + C.card = m*m + 2 * (C \ B).card := by omega
    have h3' : ((symmDiff C B).card : ℝ) + C.card = m*m + 2 * (C \ B).card := by
      exact_mod_cast h3
    have hE' : ((C \ B).card : ℝ) ≤ E := by exact_mod_cast hE
    rw [div_le_iff₀ (by positivity)]
    push_cast at hcard ⊢
    nlinarith
  by_cases ha : m ≤ S0.card
  · obtain ⟨I, hIS, hIc⟩ := Finset.exists_subset_card_eq ha
    refine ⟨_, ⟨I, by omega, Or.inl rfl⟩, ?_⟩
    apply key _ ((S0.card - m) * S1.card)
    · rw [in1283_card_B1, hIc, show m * 2 - m = m by omega]
    · refine (Finset.card_le_card (t := Finset.univ.filter
          (fun w : Fin 2 → Fin (m*2) => w 0 ∈ S0 \ I ∧ w 1 ∈ S1)) ?_).trans
        (by rw [in1283_card_prod, Finset.card_sdiff_of_subset hIS, hIc])
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        not_not] at hw ⊢
      obtain ⟨hwC, hwB⟩ := hw
      have h0 : w 0 ∈ S0 := Finset.mem_image_of_mem _ hwC
      have h1 : w 1 ∈ S1 := Finset.mem_image_of_mem _ hwC
      have h1' : w 1 ∉ I := fun h => Finset.disjoint_left.1 hdisj (hIS h) h1
      exact ⟨⟨h0, fun h => h1' (hwB h)⟩, h1⟩
    · have hb : S1.card ≤ m := by omega
      have hx := in1283_dev m ε hε C.card S0.card S1.card hab hCab ha hcard
      rw [Nat.cast_mul, Nat.cast_sub ha]
      have hbR : (S1.card : ℝ) ≤ m := by exact_mod_cast hb
      have : (0:ℝ) ≤ S0.card - m := by
        have : (m:ℝ) ≤ S0.card := by exact_mod_cast ha
        linarith
      calc ((S0.card:ℝ) - m) * S1.card ≤ (2 * Real.sqrt ε * m) * m :=
            mul_le_mul hx hbR (by positivity) (by positivity)
        _ = _ := by ring
  by_cases hb : m ≤ S1.card
  · obtain ⟨I, hIS, hIc⟩ := Finset.exists_subset_card_eq hb
    refine ⟨_, ⟨I, by omega, Or.inr rfl⟩, ?_⟩
    apply key _ (S0.card * (S1.card - m))
    · rw [in1283_card_B2, hIc, show m * 2 - m = m by omega]
    · refine (Finset.card_le_card (t := Finset.univ.filter
          (fun w : Fin 2 → Fin (m*2) => w 0 ∈ S0 ∧ w 1 ∈ S1 \ I)) ?_).trans
        (by rw [in1283_card_prod, Finset.card_sdiff_of_subset hIS, hIc])
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and] at hw ⊢
      obtain ⟨hwC, hwB⟩ := hw
      have h0 : w 0 ∈ S0 := Finset.mem_image_of_mem _ hwC
      have h1 : w 1 ∈ S1 := Finset.mem_image_of_mem _ hwC
      have h0' : w 0 ∉ I := fun h => Finset.disjoint_left.1 hdisj h0 (hIS h)
      exact ⟨h0, h1, hwB h0'⟩
    · have hx := in1283_dev m ε hε C.card S1.card S0.card (by omega)
        (by rw [Nat.mul_comm S1.card S0.card]; exact hCab) hb hcard
      rw [Nat.cast_mul, Nat.cast_sub hb]
      have haR : (S0.card : ℝ) ≤ m := by
        have : S0.card ≤ m := by omega
        exact_mod_cast this
      have : (0:ℝ) ≤ S1.card - m := by
        have : (m:ℝ) ≤ S1.card := by exact_mod_cast hb
        linarith
      calc (S0.card:ℝ) * (S1.card - m) ≤ m * (2 * Real.sqrt ε * m) :=
            mul_le_mul haR hx this (by positivity)
        _ = _ := by ring
  · have hsub : S0 ⊆ S1ᶜ := by
      intro x hx
      rw [Finset.mem_compl]
      exact Finset.disjoint_left.1 hdisj hx
    obtain ⟨I, hI0, hI1, hIc⟩ := Finset.exists_subsuperset_card_eq hsub (n := m)
      (by omega) (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    refine ⟨_, ⟨I, by omega, Or.inl rfl⟩, ?_⟩
    apply key _ 0
    · rw [in1283_card_B1, hIc, show m * 2 - m = m by omega]
    · apply le_of_eq
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : w 0 ∈ S0 := Finset.mem_image_of_mem _ hw
      have h1 : w 1 ∈ S1 := Finset.mem_image_of_mem _ hw
      refine ⟨hI0 h0, fun h => ?_⟩
      have := hI1 h
      rw [Finset.mem_compl] at this
      exact this h1
    · push_cast
      positivity

lemma in1283_lower (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1/16) :
    ∃ C : Finset (Fin 2 → Fin (m*2)), (∀ u ∈ C, ∀ v ∈ C, u 0 ≠ v 1) ∧
      (1/4 - ε) * ((m*2 : ℕ) : ℝ)^2 ≤ C.card ∧
      ∀ B : Finset (Fin 2 → Fin (m*2)), (∃ I : Finset (Fin (m*2)), 2 * I.card = m*2 ∧
        (B = Finset.univ.filter (fun w => w 0 ∈ I ∧ w 1 ∉ I) ∨
         B = Finset.univ.filter (fun w => w 0 ∉ I ∧ w 1 ∈ I))) →
      (Real.sqrt ε - 1 / (2 * m)) * (1 - Real.sqrt ε)
        ≤ ((symmDiff C B).card : ℝ) / ((m*2 : ℕ) : ℝ)^2 := by
  classical
  set x := ⌊2 * (m:ℝ) * Real.sqrt ε⌋₊ with hxdef
  have hs0 := Real.sqrt_nonneg ε
  have hsq := Real.sq_sqrt hε.le
  have hs14 : Real.sqrt ε ≤ 1/4 := by
    rw [show (1/4:ℝ) = Real.sqrt (1/16) by
      rw [show (1/16:ℝ) = (1/4)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hε1
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hxle : (x:ℝ) ≤ 2 * m * Real.sqrt ε := Nat.floor_le (by positivity)
  have hxge : 2 * m * Real.sqrt ε - 1 < x := Nat.sub_one_lt_floor _
  have hxm : x ≤ m := by
    have : (x:ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (m*2)))) (n := m + x) (by simp; omega)
  have hCc : (Finset.univ.filter (fun w : Fin 2 → Fin (m*2) => w 0 ∈ S ∧ w 1 ∈ Sᶜ)).card
      = (m + x) * (m - x) := by
    rw [in1283_card_prod, Finset.card_compl, hS, Fintype.card_fin,
      show m * 2 - (m + x) = m - x by omega]
  have h4 : (2 * m * Real.sqrt ε) * (2 * m * Real.sqrt ε) = 4 * m ^ 2 * ε := by
    calc (2 * m * Real.sqrt ε) * (2 * m * Real.sqrt ε) = 4 * m ^ 2 * (Real.sqrt ε ^ 2) := by
          ring
      _ = 4 * m ^ 2 * ε := by rw [hsq]
  have hx0 : (0:ℝ) ≤ x := by positivity
  have hxx := mul_le_mul hxle hxle hx0 (by positivity)
  refine ⟨Finset.univ.filter (fun w => w 0 ∈ S ∧ w 1 ∈ Sᶜ), ?_, ?_, ?_⟩
  · intro u hu v hv he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hu hv
    exact hv.2 (he ▸ hu.1)
  · rw [hCc]
    push_cast [Nat.cast_sub hxm]
    nlinarith
  · rintro B ⟨I, hI, hB⟩
    have hIc : I.card = m := by omega
    set C := Finset.univ.filter (fun w : Fin 2 → Fin (m*2) => w 0 ∈ S ∧ w 1 ∈ Sᶜ)
    have hBc : B.card = m * m := by
      rcases hB with rfl | rfl
      · rw [in1283_card_B1, hIc, show m * 2 - m = m by omega]
      · rw [in1283_card_B2, hIc, show m * 2 - m = m by omega]
    have hCB : (C ∩ B).card ≤ m * (m - x) := by
      rcases hB with rfl | rfl
      · refine (Finset.card_le_card (t := Finset.univ.filter
          (fun w : Fin 2 → Fin (m*2) => w 0 ∈ I ∧ w 1 ∈ Sᶜ)) ?_).trans ?_
        · intro w hw
          simp only [C, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨hw.2.1, hw.1.2⟩
        · rw [in1283_card_prod, Finset.card_compl, hS, hIc, Fintype.card_fin,
            show m * 2 - (m + x) = m - x by omega]
      · refine (Finset.card_le_card (t := Finset.univ.filter
          (fun w : Fin 2 → Fin (m*2) => w 0 ∈ Iᶜ ∧ w 1 ∈ Sᶜ)) ?_).trans ?_
        · intro w hw
          simp only [C, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_compl] at hw ⊢
          exact ⟨hw.2.1, hw.1.2⟩
        · rw [in1283_card_prod, Finset.card_compl, Finset.card_compl, hS, hIc,
            Fintype.card_fin, show m * 2 - (m + x) = m - x by omega,
            show m * 2 - m = m by omega]
    have hid := in1283_symm C B
    have hid' : ((symmDiff C B).card : ℝ) + 2 * (C ∩ B).card = C.card + B.card := by
      exact_mod_cast hid
    rw [hCc, hBc] at hid'
    push_cast [Nat.cast_sub hxm] at hid'
    have hCB' : ((C ∩ B).card : ℝ) ≤ m * (m - x) := by
      have : ((C ∩ B).card : ℝ) ≤ ((m * (m - x) : ℕ) : ℝ) := by exact_mod_cast hCB
      rwa [Nat.cast_mul, Nat.cast_sub hxm] at this
    have hm0 : (0:ℝ) < m := by linarith
    rw [le_div_iff₀ (by positivity)]
    have hL : (Real.sqrt ε - 1 / (2 * m)) * (1 - Real.sqrt ε) * (((m * 2 : ℕ) : ℝ)) ^ 2
        = (2 * m * Real.sqrt ε - 1) * (1 - Real.sqrt ε) * (2 * m) := by
      push_cast
      field_simp
    rw [hL]
    have hD : (x:ℝ) * (2 * m - x) ≤ (symmDiff C B).card := by nlinarith
    have h2mx : 2 * m * (1 - Real.sqrt ε) ≤ 2 * m - x := by nlinarith
    have hxmR : (x:ℝ) ≤ m := by exact_mod_cast hxm
    rcases le_or_gt 0 (2 * m * Real.sqrt ε - 1) with hp | hn
    · have h5 := mul_le_mul hxge.le h2mx (by nlinarith) hx0
      calc (2 * m * Real.sqrt ε - 1) * (1 - Real.sqrt ε) * (2 * m)
          = (2 * m * Real.sqrt ε - 1) * (2 * m * (1 - Real.sqrt ε)) := by ring
        _ ≤ x * (2 * m - x) := h5
        _ ≤ _ := hD
    · have h6 : 0 ≤ (1 - Real.sqrt ε) * (2 * m) := by
        apply mul_nonneg <;> linarith
      have h7 : (2 * m * Real.sqrt ε - 1) * (1 - Real.sqrt ε) * (2 * m) ≤ 0 := by
        rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hn.le h6
      have h8 : 0 ≤ (x:ℝ) * (2 * m - x) := by
        apply mul_nonneg hx0; linarith
      linarith

/-- The sharp stability modulus holds for length-2 non-overlapping codes with constant K_2 = 1. -/
theorem op2468_blackburn_stability_case_n_two :
    let n : ℕ := 2
    let lam : ℝ := (2 - 1 : ℝ) / 2
    let c_2 : ℝ := lam ^ (2 - 1) / (2 : ℝ)
    let K_2 : ℝ := 1
    let is_nonoverlapping (q : ℕ) (C : Finset (Fin 2 → Fin q)) : Prop :=
      ∀ u ∈ C, ∀ v ∈ C, ¬ ∃ (k : ℕ) (_ : 0 < k) (_ : k < 2),
        ∀ i : Fin k, u ⟨i.val, by omega⟩ = v ⟨2 - k + i.val, by omega⟩
    let optimal_blackburn (q : ℕ) : Set (Finset (Fin 2 → Fin q)) :=
      { B | ∃ (I : Finset (Fin q)), 2 * I.card = q ∧
        (B = Finset.filter (fun w => w ⟨0, by omega⟩ ∈ I ∧ w ⟨1, by omega⟩ ∉ I) Finset.univ ∨
         B = Finset.filter (fun w => w ⟨0, by omega⟩ ∉ I ∧ w ⟨1, by omega⟩ ∈ I) Finset.univ) }
    let code_dist (q : ℕ) (C : Finset (Fin 2 → Fin q)) : ℝ :=
      sInf { ((symmDiff C B).card : ℝ) / (q : ℝ) ^ 2 | B ∈ optimal_blackburn q }
    let max_dist (q : ℕ) (ε : ℝ) : ℝ :=
      sSup { d | ∃ C : Finset (Fin 2 → Fin q),
        is_nonoverlapping q C ∧ (c_2 - ε) * (q : ℝ) ^ 2 ≤ C.card ∧ d = code_dist q C }
    let M (ε : ℝ) : ℝ :=
      Filter.limsup (fun m : ℕ => max_dist (m * 2) ε) Filter.atTop
    Filter.Tendsto (fun ε => M ε / Real.sqrt ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds K_2) := by
  intro n lam c_2 K_2 is_nonoverlapping optimal_blackburn code_dist max_dist M
  have hc2 : c_2 = 1/4 := by simp only [c_2, lam]; norm_num
  have hMb : ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
      Real.sqrt ε - ε ≤ M ε ∧ M ε ≤ Real.sqrt ε + ε := by
    intro ε hε hε1
    have hs0 := Real.sqrt_nonneg ε
    have hsq := Real.sq_sqrt hε.le
    have hcd0 : ∀ q (C : Finset (Fin 2 → Fin q)), 0 ≤ code_dist q C := by
      intro q C
      apply Real.sInf_nonneg
      rintro _ ⟨B, -, rfl⟩
      positivity
    have hup : ∀ m : ℕ, 1 ≤ m → ∀ d ∈ {d | ∃ C : Finset (Fin 2 → Fin (m*2)),
        is_nonoverlapping (m*2) C ∧ (c_2 - ε) * ((m*2 : ℕ) : ℝ) ^ 2 ≤ C.card ∧
          d = code_dist (m*2) C}, d ≤ ε + Real.sqrt ε := by
      rintro m hm _ ⟨C, hC, hcard, rfl⟩
      rw [hc2] at hcard
      have hdis : ∀ u ∈ C, ∀ v ∈ C, u 0 ≠ v 1 := by
        intro u hu v hv he
        apply hC u hu v hv
        refine ⟨1, by norm_num, by norm_num, fun i => ?_⟩
        fin_cases i
        simpa using he
      obtain ⟨B, hB, hle⟩ := in1283_upper m hm ε hε C hdis hcard
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨B, hB, rfl⟩) hle
      rintro _ ⟨B, -, rfl⟩
      positivity
    have hmd : ∀ m : ℕ, 1 ≤ m →
        (Real.sqrt ε - 1 / (2 * m)) * (1 - Real.sqrt ε) ≤ max_dist (m*2) ε ∧
        0 ≤ max_dist (m*2) ε ∧ max_dist (m*2) ε ≤ ε + Real.sqrt ε := by
      intro m hm
      obtain ⟨C, hC, hcard, hlb⟩ := in1283_lower m hm ε hε hε1
      have hC' : is_nonoverlapping (m*2) C := by
        rintro u hu v hv ⟨k, hk0, hk2, hk⟩
        obtain rfl : k = 1 := by omega
        exact hC u hu v hv (by simpa using hk ⟨0, by norm_num⟩)
      have hcard' : (c_2 - ε) * ((m*2 : ℕ) : ℝ) ^ 2 ≤ C.card := by rw [hc2]; exact hcard
      have hmem : code_dist (m*2) C ∈ {d | ∃ C : Finset (Fin 2 → Fin (m*2)),
          is_nonoverlapping (m*2) C ∧ (c_2 - ε) * ((m*2 : ℕ) : ℝ) ^ 2 ≤ C.card ∧
            d = code_dist (m*2) C} := ⟨C, hC', hcard', rfl⟩
      have hbdd : BddAbove {d | ∃ C : Finset (Fin 2 → Fin (m*2)),
          is_nonoverlapping (m*2) C ∧ (c_2 - ε) * ((m*2 : ℕ) : ℝ) ^ 2 ≤ C.card ∧
            d = code_dist (m*2) C} := ⟨ε + Real.sqrt ε, hup m hm⟩
      obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (m*2)))) (n := m) (by simp; omega)
      have hcdl : (Real.sqrt ε - 1 / (2 * m)) * (1 - Real.sqrt ε) ≤ code_dist (m*2) C := by
        apply le_csInf
        · exact ⟨_, ⟨Finset.univ.filter (fun w => w 0 ∈ I ∧ w 1 ∉ I),
            ⟨I, by omega, Or.inl rfl⟩, rfl⟩⟩
        · rintro _ ⟨B, hB, rfl⟩
          exact hlb B hB
      refine ⟨hcdl.trans (le_csSup hbdd hmem), (hcd0 _ C).trans (le_csSup hbdd hmem),
        csSup_le ⟨_, hmem⟩ (hup m hm)⟩
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        (Real.sqrt ε - 1 / (2 * m)) * (1 - Real.sqrt ε) ≤ max_dist (m*2) ε ∧
        0 ≤ max_dist (m*2) ε ∧ max_dist (m*2) ε ≤ ε + Real.sqrt ε :=
      Filter.eventually_atTop.2 ⟨1, fun m hm => hmd m hm⟩
    have hbu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun m : ℕ => max_dist (m*2) ε) :=
      Filter.isBoundedUnder_of_eventually_le (hev.mono fun m h => h.2.2)
    have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun m : ℕ => max_dist (m*2) ε) :=
      Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (hev.mono fun m h => h.2.1)
    have hg : Filter.Tendsto (fun m : ℕ => (Real.sqrt ε - 1 / (2 * m)) * (1 - Real.sqrt ε))
        Filter.atTop (nhds (Real.sqrt ε * (1 - Real.sqrt ε))) := by
      have h0 : Filter.Tendsto (fun m : ℕ => (1/2 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (1/2)
      have h1 := (h0.const_sub (Real.sqrt ε)).mul_const (1 - Real.sqrt ε)
      simp only [sub_zero] at h1
      refine h1.congr (fun m => ?_)
      congr 2
      rw [div_div]
    constructor
    · have hl := Filter.limsup_le_limsup (hev.mono fun m h => h.1)
        hg.isCoboundedUnder_le hbu
      rw [hg.limsup_eq] at hl
      have : Real.sqrt ε * (1 - Real.sqrt ε) = Real.sqrt ε - ε := by
        rw [mul_sub, mul_one, Real.mul_self_sqrt hε.le]
      rw [this] at hl
      exact hl
    · have := Filter.limsup_le_of_le hcb (hev.mono fun m h => h.2.2)
      show Filter.limsup (fun m : ℕ => max_dist (m * 2) ε) Filter.atTop ≤ Real.sqrt ε + ε
      linarith
  have hlim : Filter.Tendsto (fun ε : ℝ => Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this
  have hev : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε ∧ ε ≤ 1/16 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with ε h1 h2
    exact ⟨h1, h2⟩
  have h1 : Filter.Tendsto (fun ε : ℝ => 1 - Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by simpa using hlim.const_sub 1
  have h2 : Filter.Tendsto (fun ε : ℝ => 1 + Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by simpa using hlim.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hev] with ε hε
    obtain ⟨hl, -⟩ := hMb ε hε.1 hε.2
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε.1
    have hm := Real.mul_self_sqrt hε.1.le
    rw [le_div_iff₀ hs]
    nlinarith
  · filter_upwards [hev] with ε hε
    obtain ⟨-, hu⟩ := hMb ε hε.1 hε.2
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε.1
    have hm := Real.mul_self_sqrt hε.1.le
    rw [div_le_iff₀ hs]
    nlinarith
