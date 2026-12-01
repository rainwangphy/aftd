import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.G

/-!
# matroid_hidden_balanced_small_excluded_fixed_lower

Topic: algorithms   Node: 8d21539f780a

Provenance: helper lemma. Balanced supplied-anchor hidden-class model for OP-1998 (arXiv:2611.23624).

For k≥2 colors each appearing d≥1 times among n=kd anchored rows, any fixed raw-query list that separates every balanced input from all its one-row deletions and excludes at most r rows per query must have q r(r+1)≥nk. The anchor subset may vary arbitrarily between queries.
-/

private def matroid_hidden_balanced_small_excluded_fixed_lower_good
    (k d q : ℕ) (A : Fin q → Finset (Fin k)) (S : Fin q → Finset (Fin (k*d)))
    (i : Fin q) (p : Fin (k*d) × Fin k) : Prop :=
  ∃ g : Fin (k*d) → Fin k,
    (∀ c, (Finset.univ.filter fun y => g y = c).card = d) ∧
    g p.1 = p.2 ∧
    ((A i).filter fun c => ∀ y, g y = c → y ∉ S i).card ≤ 1 ∧
    2 ≤ ((A i).filter fun c => ∀ y, y ≠ p.1 → g y = c → y ∉ S i).card

private lemma matroid_hidden_balanced_small_excluded_fixed_lower_balanced_exists
    (k d : ℕ) (x : Fin (k*d)) (c : Fin k) :
    ∃ g : Fin (k*d) → Fin k,
      (∀ c, (Finset.univ.filter fun y => g y = c).card = d) ∧ g x = c := by
  classical
  let e : Fin k × Fin d ≃ Fin (k*d) := finProdFinEquiv
  let p0 : Fin k × Fin d := e.symm x
  let p : Fin k × Fin d := (c, p0.2)
  let τ : Equiv.Perm (Fin k × Fin d) := Equiv.swap p0 p
  let g : Fin (k*d) → Fin k := fun y => (τ (e.symm y)).1
  refine ⟨g, ?_, ?_⟩
  · intro c'
    have hset : (Finset.univ.filter fun y : Fin (k*d) => g y = c') =
        Finset.image e (Finset.univ.filter fun q : Fin k × Fin d => (τ q).1 = c') := by
      ext y
      simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hy
        exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨q, hq, rfl⟩
        simpa using hq
    rw [hset]
    rw [Finset.card_image_of_injective _ e.injective]
    have hQ : (Finset.univ.filter fun q : Fin k × Fin d => (τ q).1 = c') =
        Finset.image τ.symm (({c'} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin d))) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Finset.mem_singleton]
      constructor
      · intro hq
        refine ⟨τ q, ?_, ?_⟩
        · exact ⟨hq, by simp⟩
        · simp
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
        simp [hr1]
    rw [hQ]
    rw [Finset.card_image_of_injective _ τ.symm.injective]
    simp
  · simp [g, p, p0, τ, Equiv.swap_apply_left]

private lemma matroid_hidden_balanced_small_excluded_fixed_lower_good_data
    {k d q : ℕ} {A : Fin q → Finset (Fin k)} {S : Fin q → Finset (Fin (k*d))}
    {i : Fin q} {p : Fin (k*d) × Fin k}
    (hp : matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i p) :
    ∃ g : Fin (k*d) → Fin k,
      (∀ c, (Finset.univ.filter fun y => g y = c).card = d) ∧
      g p.1 = p.2 ∧
      p.1 ∈ S i ∧ p.2 ∈ A i ∧
      ∃ a : Fin k, a ∈ A i ∧ a ≠ p.2 ∧
        (∀ y, g y = a → y ∉ S i) ∧
        (∀ b ∈ A i, b ≠ a → ∃ y, y ∈ S i ∧ g y = b) := by
  classical
  rcases hp with ⟨g, hgbal, hgx, hT, hU⟩
  let T : Finset (Fin k) := (A i).filter fun c => ∀ y, g y = c → y ∉ S i
  let U : Finset (Fin k) := (A i).filter fun c => ∀ y, y ≠ p.1 → g y = c → y ∉ S i
  have hT' : T.card ≤ 1 := hT
  have hU' : 2 ≤ U.card := hU
  have hxS : p.1 ∈ S i := by
    by_contra hxnot
    have hTU : T = U := by
      simp only [T, U]
      apply Finset.filter_congr
      intro a ha
      constructor
      · intro h y hyx hgy
        exact h y hgy
      · intro h y hgy
        by_cases hyx : y = p.1
        · subst y
          exact hxnot
        · exact h y hyx hgy
    have hTUle : U.card ≤ 1 := by
      rw [← hTU]
      exact hT'
    omega
  have hU2 : 1 < U.card := by omega
  obtain ⟨a, haU, b, hbU, hab⟩ := Finset.one_lt_card.mp hU2
  let c : Fin k := p.2
  have hac_or_hbc : a ≠ c ∨ b ≠ c := by
    by_contra h
    push_neg at h
    exact hab (h.1.trans h.2.symm)
  let a0 : Fin k := if h : a ≠ c then a else b
  have ha0U : a0 ∈ U := by
    by_cases h : a ≠ c
    · simpa [a0, h] using haU
    · simpa [a0, h] using hbU
  have ha0c : a0 ≠ c := by
    by_cases h : a ≠ c
    · simpa [a0, h] using h
    · have hb : b ≠ c := hac_or_hbc.resolve_left h
      simpa [a0, h] using hb
  have ha0T : a0 ∈ T := by
    simp only [T, U, Finset.mem_filter] at ha0U ⊢
    refine ⟨ha0U.1, ?_⟩
    intro y hgy
    by_cases hyx : y = p.1
    · subst y
      exfalso
      exact ha0c (by simpa [c, hgx] using hgy.symm)
    · exact ha0U.2 y hyx hgy
  have hT_unique : ∀ y ∈ T, y = a0 := by
    intro y hy
    exact (Finset.card_le_one.mp hT') y hy a0 ha0T
  have hcT : c ∉ T := by
    simp only [T, Finset.mem_filter]
    intro hc
    exact hc.2 p.1 hgx hxS
  have hcU : c ∈ U := by
    by_contra hcnot
    have hUsubT : U ⊆ T := by
      intro y hy
      have hyU : y ∈ U := hy
      simp only [T, U, Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      intro z hgz
      by_cases hzx : z = p.1
      · subst z
        exfalso
        have hcy : c = y := by
          calc
            c = g p.1 := hgx.symm
            _ = y := hgz
        exact hcnot (hcy.symm ▸ hyU)
      · exact hy.2 z hzx hgz
    have hcard : U.card ≤ T.card := Finset.card_le_card hUsubT
    omega
  have hcA : c ∈ A i := by
    have hcU' := hcU
    simp only [U, Finset.mem_filter] at hcU'
    exact hcU'.1
  have hnotclean : ∀ b ∈ A i, b ≠ a0 → ∃ y, y ∈ S i ∧ g y = b := by
    intro b hbA hba
    have hbnotT : b ∉ T := by
      intro hbT
      exact hba (hT_unique b hbT)
    have hnotfull : ¬ (∀ y, g y = b → y ∉ S i) := by
      intro hfull
      exact hbnotT (by simp only [T, Finset.mem_filter]; exact ⟨hbA, hfull⟩)
    push_neg at hnotfull
    rcases hnotfull with ⟨y, hgy, hyS⟩
    exact ⟨y, hyS, hgy⟩
  refine ⟨g, hgbal, hgx, hxS, hcA, a0, ?_, ha0c, ?_, hnotclean⟩
  · simp only [T, Finset.mem_filter] at ha0T
    exact ha0T.1
  · simp only [T, Finset.mem_filter] at ha0T
    exact ha0T.2

private lemma matroid_hidden_balanced_small_excluded_fixed_lower_good_mem
    {k d q : ℕ} {A : Fin q → Finset (Fin k)} {S : Fin q → Finset (Fin (k*d))}
    {i : Fin q} {p : Fin (k*d) × Fin k}
    (hp : matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i p) :
    p.1 ∈ S i ∧ p.2 ∈ A i := by
  rcases matroid_hidden_balanced_small_excluded_fixed_lower_good_data hp with
    ⟨g, hgbal, hgx, hxS, hcA, a, haA, hac, hclean, hnotclean⟩
  exact ⟨hxS, hcA⟩

private lemma matroid_hidden_balanced_small_excluded_fixed_lower_good_anchor_card_le
    {k d q : ℕ} {A : Fin q → Finset (Fin k)} {S : Fin q → Finset (Fin (k*d))}
    {i : Fin q} {p : Fin (k*d) × Fin k}
    (hp : matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i p) :
    (A i).card ≤ (S i).card + 1 := by
  classical
  rcases matroid_hidden_balanced_small_excluded_fixed_lower_good_data hp with
    ⟨g, hgbal, hgx, hxS, hcA, a, haA, hac, hclean, hnotclean⟩
  let E : Finset (Fin k) := (A i).erase a
  let f : Fin k → Fin (k*d) := fun b =>
    if hb : b ∈ E then
      if hbc : b = p.2 then p.1
      else Classical.choose (hnotclean b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb))
    else p.1
  have hmap : Set.MapsTo f ↑E ↑(S i) := by
    intro b hbE
    have hbE' : b ∈ E := hbE
    dsimp [f]
    rw [dif_pos hbE']
    by_cases hbc : b = p.2
    · rw [if_pos hbc]
      exact hxS
    · rw [if_neg hbc]
      have hex := Classical.choose_spec
        (hnotclean b (Finset.mem_of_mem_erase hbE') (Finset.ne_of_mem_erase hbE'))
      exact hex.1
  have hinj : Set.InjOn f ↑E := by
    intro b1 hb1 b2 hb2 hf
    have hb1' : b1 ∈ E := hb1
    have hb2' : b2 ∈ E := hb2
    dsimp [f] at hf
    rw [dif_pos hb1', dif_pos hb2'] at hf
    by_cases hb1c : b1 = p.2
    · rw [if_pos hb1c] at hf
      by_cases hb2c : b2 = p.2
      · exact hb1c.trans hb2c.symm
      · rw [if_neg hb2c] at hf
        have hex := Classical.choose_spec
          (hnotclean b2 (Finset.mem_of_mem_erase hb2') (Finset.ne_of_mem_erase hb2'))
        have hne : Classical.choose
            (hnotclean b2 (Finset.mem_of_mem_erase hb2') (Finset.ne_of_mem_erase hb2')) ≠ p.1 := by
          intro hch
          have hb2eqc : b2 = p.2 := by
            calc
              b2 = g (Classical.choose
                  (hnotclean b2 (Finset.mem_of_mem_erase hb2') (Finset.ne_of_mem_erase hb2'))) := hex.2.symm
              _ = g p.1 := by rw [hch]
              _ = p.2 := hgx
          exact hb2c hb2eqc
        exact False.elim (hne hf.symm)
    · rw [if_neg hb1c] at hf
      by_cases hb2c : b2 = p.2
      · rw [if_pos hb2c] at hf
        have hex := Classical.choose_spec
          (hnotclean b1 (Finset.mem_of_mem_erase hb1') (Finset.ne_of_mem_erase hb1'))
        have hne : Classical.choose
            (hnotclean b1 (Finset.mem_of_mem_erase hb1') (Finset.ne_of_mem_erase hb1')) ≠ p.1 := by
          intro hch
          have hb1eqc : b1 = p.2 := by
            calc
              b1 = g (Classical.choose
                  (hnotclean b1 (Finset.mem_of_mem_erase hb1') (Finset.ne_of_mem_erase hb1'))) := hex.2.symm
              _ = g p.1 := by rw [hch]
              _ = p.2 := hgx
          exact hb1c hb1eqc
        exact False.elim (hne hf)
      · rw [if_neg hb2c] at hf
        have hex1 := Classical.choose_spec
          (hnotclean b1 (Finset.mem_of_mem_erase hb1') (Finset.ne_of_mem_erase hb1'))
        have hex2 := Classical.choose_spec
          (hnotclean b2 (Finset.mem_of_mem_erase hb2') (Finset.ne_of_mem_erase hb2'))
        calc
          b1 = g (Classical.choose
              (hnotclean b1 (Finset.mem_of_mem_erase hb1') (Finset.ne_of_mem_erase hb1'))) := hex1.2.symm
          _ = g (Classical.choose
              (hnotclean b2 (Finset.mem_of_mem_erase hb2') (Finset.ne_of_mem_erase hb2'))) := by rw [hf]
          _ = b2 := hex2.2
  have hcardE : E.card ≤ (S i).card := Finset.card_le_card_of_injOn f hmap hinj
  have hEA : E.card + 1 = (A i).card := Finset.card_erase_add_one haA
  omega

private lemma matroid_hidden_balanced_small_excluded_fixed_lower_good_finset_card_le
    {k d q r : ℕ} {A : Fin q → Finset (Fin k)} {S : Fin q → Finset (Fin (k*d))}
    {i : Fin q}
    [DecidablePred (fun p : Fin (k*d) × Fin k =>
      matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i p)]
    (hsize : (S i).card ≤ r) :
    (Finset.univ.filter fun p : Fin (k*d) × Fin k =>
      matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i p).card
      ≤ r * (r + 1) := by
  classical
  let P : Finset (Fin (k*d) × Fin k) :=
    Finset.univ.filter fun p => matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i p
  by_cases hP : P.Nonempty
  · rcases hP with ⟨p, hpP⟩
    have hpGood : matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i p := by
      simpa [P] using hpP
    have hAcard : (A i).card ≤ (S i).card + 1 :=
      matroid_hidden_balanced_small_excluded_fixed_lower_good_anchor_card_le hpGood
    have hPsub : P ⊆ (S i).product (A i) := by
      intro p' hp'
      have hp'Good : matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i p' := by
        simpa [P] using hp'
      rcases matroid_hidden_balanced_small_excluded_fixed_lower_good_mem hp'Good with ⟨hp'S, hp'A⟩
      exact Finset.mem_product.mpr ⟨hp'S, hp'A⟩
    have hPcard : P.card ≤ (S i).card * (A i).card := by
      calc
        P.card ≤ ((S i).product (A i)).card := Finset.card_le_card hPsub
        _ = (S i).card * (A i).card := Finset.card_product _ _
    have hprod : (S i).card * (A i).card ≤ r * (r + 1) := by
      have ha : (A i).card ≤ r + 1 := by omega
      exact Nat.mul_le_mul hsize ha
    exact le_trans hPcard hprod
  · have hPzero : P.card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.mp hP
    show P.card ≤ r * (r + 1)
    rw [hPzero]
    exact Nat.zero_le _

theorem matroid_hidden_balanced_small_excluded_fixed_lower
    (k d q r : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (A : Fin q → Finset (Fin k)) (S : Fin q → Finset (Fin (k*d)))
    (hsize : ∀ i, (S i).card ≤ r)
    (sep : ∀ g : Fin (k*d) → Fin k,
      (∀ c, (Finset.univ.filter fun x => g x=c).card=d) →
      ∀ x, ∃ i : Fin q,
        ((A i).filter fun c => ∀ y, g y=c → y ∉ S i).card ≤ 1 ∧
        2 ≤ ((A i).filter fun c => ∀ y, y ≠ x → g y=c → y ∉ S i).card) :
    (k*d)*k ≤ q*r*(r+1) := by
  classical
  let P : Fin q → Finset (Fin (k*d) × Fin k) :=
    fun i => Finset.univ.filter fun p =>
      matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i p
  have hcover : (Finset.univ : Finset (Fin (k*d) × Fin k)) ⊆ Finset.univ.biUnion P := by
    intro p hp
    rcases p with ⟨x, c⟩
    obtain ⟨g, hgbal, hgx⟩ :=
      matroid_hidden_balanced_small_excluded_fixed_lower_balanced_exists k d x c
    obtain ⟨i, hT, hU⟩ := sep g hgbal x
    have hgood : matroid_hidden_balanced_small_excluded_fixed_lower_good k d q A S i (x, c) :=
      ⟨g, hgbal, hgx, hT, hU⟩
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, by simpa using hgood⟩
  have hcard_univ : (Finset.univ : Finset (Fin (k*d) × Fin k)).card = (k*d)*k := by
    simp [Finset.card_univ, Fintype.card_prod]
  have hsumle : (Finset.univ.biUnion P).card ≤
      Finset.univ.sum (fun i : Fin q => (P i).card) := by
    simpa using (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin q))) (t := P))
  have hterm : ∀ i : Fin q, (P i).card ≤ r * (r + 1) := by
    intro i
    exact matroid_hidden_balanced_small_excluded_fixed_lower_good_finset_card_le (hsize i)
  have hsumterm : Finset.univ.sum (fun i : Fin q => (P i).card) ≤
      Finset.univ.sum (fun _ : Fin q => r * (r + 1)) := by
    exact Finset.sum_le_sum fun i hi => hterm i
  calc
    (k*d)*k = (Finset.univ : Finset (Fin (k*d) × Fin k)).card := hcard_univ.symm
    _ ≤ (Finset.univ.biUnion P).card := Finset.card_le_card hcover
    _ ≤ Finset.univ.sum (fun i : Fin q => (P i).card) := hsumle
    _ ≤ Finset.univ.sum (fun _ : Fin q => r * (r + 1)) := hsumterm
    _ = q * (r * (r + 1)) := by simp
    _ = q * r * (r + 1) := by ring
