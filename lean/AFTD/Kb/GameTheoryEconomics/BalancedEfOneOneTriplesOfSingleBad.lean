import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairSpareLimit
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# balanced_ef_one_one_triples_of_single_bad

Topic: fair_division   Node: 0e9aca93b26f

Provenance: helper lemma. IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. Bottleneck for a matching route on pairs. The stronger zero-unsafe condition failed in experiments 87144, 87155, 87159 and 87161. See the packets campaign note.

For positive n assume every family of n symmetric real pair scores on 3n items admits a placement into n indexed own pairs and n spares in which every pair has at most one unsafe spare and one pair has none. A spare is unsafe at a pair if some observer values every pair in the resulting triple strictly above their own pair. Then arbitrary real set functions on 3n items admit a complete assignment with three items per agent and EF[1,1].
-/

open Finset

def balanced_ef_one_one_triples_of_single_bad_owner {n : ℕ} (f_inv : Fin n → Fin n) :
    (Fin n ⊕ Fin n ⊕ Fin n) → Fin n
  | Sum.inl k => k
  | Sum.inr (Sum.inl k) => k
  | Sum.inr (Sum.inr d) => f_inv d

noncomputable def balanced_ef_one_one_triples_of_single_bad_equiv (n : ℕ) :
    (Fin n ⊕ Fin n ⊕ Fin n) ≃ Fin (3 * n) := by
  have : Fintype.card (Fin n ⊕ Fin n ⊕ Fin n) = 3 * n := by
    simp [Fintype.card_sum]; omega
  exact Fintype.equivFinOfCardEq this

lemma balanced_ef_one_one_triples_of_single_bad_sym_v (n : ℕ)
    (u : Fin n → Finset (Fin (3*n)) → ℝ) (i : Fin n)
    (x y : Fin n ⊕ Fin n ⊕ Fin n) :
    u i {balanced_ef_one_one_triples_of_single_bad_equiv n x,
         balanced_ef_one_one_triples_of_single_bad_equiv n y} =
    u i {balanced_ef_one_one_triples_of_single_bad_equiv n y,
         balanced_ef_one_one_triples_of_single_bad_equiv n x} := by
  rw [Finset.pair_comm]

lemma balanced_ef_one_one_triples_of_single_bad_bundle_eq {n : ℕ}
    (e : (Fin n ⊕ Fin n ⊕ Fin n) ≃ Fin (3 * n))
    (p : Equiv.Perm (Fin n ⊕ Fin n ⊕ Fin n))
    (f : Fin n ≃ Fin n) (i : Fin n) :
    let σ : Fin (3 * n) → Fin n :=
      fun x => balanced_ef_one_one_triples_of_single_bad_owner f.symm (p.symm (e.symm x))
    bundle_of σ i = {e (p (Limit3145.first i)), e (p (Limit3145.second i)), e (p (Limit3145.spare (f i)))} := by
  intro σ
  ext x
  simp only [bundle_of, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  dsimp [σ]
  set y := p.symm (e.symm x) with hy
  have hx : x = e (p y) := by
    rw [hy]
    simp
  constructor
  · intro h
    rcases y with k | (k | d)
    · dsimp [balanced_ef_one_one_triples_of_single_bad_owner] at h
      subst h
      left
      exact hx
    · dsimp [balanced_ef_one_one_triples_of_single_bad_owner] at h
      subst h
      right; left
      exact hx
    · dsimp [balanced_ef_one_one_triples_of_single_bad_owner] at h
      have : d = f i := by
        rw [← h]
        simp
      subst this
      right; right
      exact hx
  · rintro (rfl | rfl | rfl)
    · change balanced_ef_one_one_triples_of_single_bad_owner f.symm (p.symm (e.symm (e (p (Limit3145.first i))))) = i
      simp [balanced_ef_one_one_triples_of_single_bad_owner]
    · change balanced_ef_one_one_triples_of_single_bad_owner f.symm (p.symm (e.symm (e (p (Limit3145.second i))))) = i
      simp [balanced_ef_one_one_triples_of_single_bad_owner]
    · change balanced_ef_one_one_triples_of_single_bad_owner f.symm (p.symm (e.symm (e (p (Limit3145.spare (f i)))))) = i
      simp [balanced_ef_one_one_triples_of_single_bad_owner]

lemma balanced_ef_one_one_triples_of_single_bad_distinct_abc {n : ℕ}
    (e : (Fin n ⊕ Fin n ⊕ Fin n) ≃ Fin (3 * n))
    (p : Equiv.Perm (Fin n ⊕ Fin n ⊕ Fin n))
    (j d : Fin n) :
    let a := e (p (Limit3145.first j))
    let b := e (p (Limit3145.second j))
    let c := e (p (Limit3145.spare d))
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  intro a b c
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : Limit3145.first j = Limit3145.second j := p.injective (e.injective h)
    cases this
  · intro h
    have : Limit3145.first j = Limit3145.spare d := p.injective (e.injective h)
    cases this
  · intro h
    have : Limit3145.second j = Limit3145.spare d := p.injective (e.injective h)
    cases this

lemma balanced_ef_one_one_triples_of_single_bad_sdiff_c {α : Type*} [DecidableEq α] (a b c : α)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α) \ {c} = {a, b} := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · left; rfl
    · right; rfl
    · contradiction
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, hac⟩
    · exact ⟨Or.inr (Or.inl rfl), hbc⟩

lemma balanced_ef_one_one_triples_of_single_bad_sdiff_b {α : Type*} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset α) \ {b} = {a, c} := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · left; rfl
    · contradiction
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, hab⟩
    · exact ⟨Or.inr (Or.inr rfl), hbc.symm⟩

lemma balanced_ef_one_one_triples_of_single_bad_sdiff_a {α : Type*} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset α) \ {a} = {b, c} := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · contradiction
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
    · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩

lemma balanced_ef_one_one_triples_of_single_bad_hall (n : ℕ) (hn : 0 < n) (j₀ : Fin n)
    (D : Fin n → Finset (Fin n))
    (h_j₀ : D j₀ = univ)
    (h_at_most_one : ∀ j, ∀ d e, d ∉ D j → e ∉ D j → d = e) :
    ∀ S : Finset (Fin n), S.card ≤ (S.biUnion D).card := by
  intro S
  by_cases hj₀ : j₀ ∈ S
  · have : S.biUnion D = univ := by
      rw [eq_univ_iff_forall]
      intro x
      rw [mem_biUnion]
      exact ⟨j₀, hj₀, by rw [h_j₀]; exact mem_univ x⟩
    rw [this]
    exact card_le_univ S
  · by_cases hS : S = ∅
    · rw [hS, card_empty]
      exact Nat.zero_le _
    · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hS
      have hS_card : S.card ≤ n - 1 := by
        have : S ⊆ univ.erase j₀ := by
          intro x hx
          rw [mem_erase]
          exact ⟨fun h => hj₀ (h ▸ hx), mem_univ _⟩
        have h1 := card_le_card this
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
        exact h1
      have hD_card : n - 1 ≤ (D j).card := by
        by_cases hDj : ∀ d, d ∈ D j
        · have : D j = univ := eq_univ_iff_forall.mpr hDj
          rw [this, card_univ, Fintype.card_fin]
          omega
        · obtain ⟨bad, hbad⟩ : ∃ bad, bad ∉ D j := not_forall.mp hDj
          have : univ.erase bad ⊆ D j := by
            intro x hx
            rw [mem_erase] at hx
            by_contra hxD
            exact hx.1 (h_at_most_one j x bad hxD hbad)
          have h2 := card_le_card this
          rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
          exact h2
      have h_sub : D j ⊆ S.biUnion D := subset_biUnion_of_mem D hj
      have := card_le_card h_sub
      omega

theorem balanced_ef_one_one_triples_of_single_bad (n : ℕ) (hn : 0 < n)
    (h : (∀ v : Fin n → (Fin n ⊕ Fin n ⊕ Fin n) → (Fin n ⊕ Fin n ⊕ Fin n) → ℝ,
      (∀ i x y, v i x y = v i y x) →
      ∃ p : Equiv.Perm (Fin n ⊕ Fin n ⊕ Fin n),
      (∃ j, ∀ d i, Limit3145.triangle (v i) p j d ≤ Limit3145.pair (v i) p i) ∧
      ∀ j d e, (∃ i, Limit3145.pair (v i) p i < Limit3145.triangle (v i) p j d) →
        (∃ i, Limit3145.pair (v i) p i < Limit3145.triangle (v i) p j e) → d = e))
    (u : Fin n → Finset (Fin (3*n)) → ℝ) :
    ∃ σ : Fin (3*n) → Fin n,
      (∀ i, (bundle_of σ i).card = 3) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        u i (bundle_of σ j \ Y) ≤ u i (bundle_of σ i \ X) := by
  classical
  let e := balanced_ef_one_one_triples_of_single_bad_equiv n
  let v : Fin n → (Fin n ⊕ Fin n ⊕ Fin n) → (Fin n ⊕ Fin n ⊕ Fin n) → ℝ :=
    fun i x y => u i {e x, e y}
  have h_sym : ∀ i x y, v i x y = v i y x :=
    fun i x y => balanced_ef_one_one_triples_of_single_bad_sym_v n u i x y
  obtain ⟨p, ⟨j₀, hj₀⟩, h_bad⟩ := h v h_sym
  let D := fun j => Finset.univ.filter (fun d => ∀ i, Limit3145.triangle (v i) p j d ≤ Limit3145.pair (v i) p i)
  have h_j₀ : D j₀ = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro d
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hj₀ d⟩
  have h_at_most_one : ∀ j d e, d ∉ D j → e ∉ D j → d = e := by
    intro j d e hd he
    have get_bad (x : Fin n) (hx : x ∉ D j) : ∃ i, Limit3145.pair (v i) p i < Limit3145.triangle (v i) p j x := by
      have h_not : ¬ ∀ i, Limit3145.triangle (v i) p j x ≤ Limit3145.pair (v i) p i := by
        intro h_all
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_all⟩)
      obtain ⟨i, hi⟩ := not_forall.mp h_not
      exact ⟨i, lt_of_not_ge hi⟩
    exact h_bad j d e (get_bad d hd) (get_bad e he)
  have hall := balanced_ef_one_one_triples_of_single_bad_hall n hn j₀ D h_j₀ h_at_most_one
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective D).mp hall
  let f_equiv : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have hf_equiv (j : Fin n) : f_equiv j ∈ D j := hf j
  let σ : Fin (3 * n) → Fin n :=
    fun x => balanced_ef_one_one_triples_of_single_bad_owner f_equiv.symm (p.symm (e.symm x))
  refine ⟨σ, ?_, ?_⟩
  · intro i
    have hb := balanced_ef_one_one_triples_of_single_bad_bundle_eq e p f_equiv i
    rw [hb]
    obtain ⟨h1, h2, h3⟩ := balanced_ef_one_one_triples_of_single_bad_distinct_abc e p i (f_equiv i)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Finset.mem_singleton, h3]
    · simp [Finset.mem_insert, Finset.mem_singleton, h1, h2]
  · intro i j
    have hb_i := balanced_ef_one_one_triples_of_single_bad_bundle_eq e p f_equiv i
    have hb_j := balanced_ef_one_one_triples_of_single_bad_bundle_eq e p f_equiv j
    obtain ⟨h1_i, h2_i, h3_i⟩ :=
      balanced_ef_one_one_triples_of_single_bad_distinct_abc e p i (f_equiv i)
    obtain ⟨h1_j, h2_j, h3_j⟩ :=
      balanced_ef_one_one_triples_of_single_bad_distinct_abc e p j (f_equiv j)
    let ai := e (p (Limit3145.first i))
    let bi := e (p (Limit3145.second i))
    let ci := e (p (Limit3145.spare (f_equiv i)))
    let aj := e (p (Limit3145.first j))
    let bj := e (p (Limit3145.second j))
    let cj := e (p (Limit3145.spare (f_equiv j)))
    have h_tri := (Finset.mem_filter.mp (hf_equiv j)).2 i
    dsimp [Limit3145.triangle, Limit3145.pair, v] at h_tri
    rw [min_le_iff, min_le_iff] at h_tri
    let X : Finset (Fin (3 * n)) := {ci}
    have hX_sub : X ⊆ bundle_of σ i := by rw [hb_i]; simp [X, ci]
    have hX_card : X.card ≤ 1 := by simp [X]
    have h_i_diff : bundle_of σ i \ X = {ai, bi} := by
      rw [hb_i]
      exact balanced_ef_one_one_triples_of_single_bad_sdiff_c ai bi ci h2_i h3_i
    rcases h_tri with h_ab | (h_ac | h_bc)
    · let Y : Finset (Fin (3 * n)) := {cj}
      have hY_sub : Y ⊆ bundle_of σ j := by rw [hb_j]; simp [Y, cj]
      have hY_card : Y.card ≤ 1 := by simp [Y]
      have h_j_diff : bundle_of σ j \ Y = {aj, bj} := by
        rw [hb_j]
        exact balanced_ef_one_one_triples_of_single_bad_sdiff_c aj bj cj h2_j h3_j
      refine ⟨X, hX_sub, Y, hY_sub, hX_card, hY_card, ?_⟩
      rw [h_i_diff, h_j_diff]
      exact h_ab
    · let Y : Finset (Fin (3 * n)) := {bj}
      have hY_sub : Y ⊆ bundle_of σ j := by rw [hb_j]; simp [Y, bj]
      have hY_card : Y.card ≤ 1 := by simp [Y]
      have h_j_diff : bundle_of σ j \ Y = {aj, cj} := by
        rw [hb_j]
        exact balanced_ef_one_one_triples_of_single_bad_sdiff_b aj bj cj h1_j h3_j
      refine ⟨X, hX_sub, Y, hY_sub, hX_card, hY_card, ?_⟩
      rw [h_i_diff, h_j_diff]
      exact h_ac
    · let Y : Finset (Fin (3 * n)) := {aj}
      have hY_sub : Y ⊆ bundle_of σ j := by rw [hb_j]; simp [Y, aj]
      have hY_card : Y.card ≤ 1 := by simp [Y]
      have h_j_diff : bundle_of σ j \ Y = {bj, cj} := by
        rw [hb_j]
        exact balanced_ef_one_one_triples_of_single_bad_sdiff_a aj bj cj h1_j h2_j
      refine ⟨X, hX_sub, Y, hY_sub, hX_card, hY_card, ?_⟩
      rw [h_i_diff, h_j_diff]
      exact h_bc
