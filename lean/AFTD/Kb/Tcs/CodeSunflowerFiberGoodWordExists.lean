import AFTD.Prelude
import AFTD.Kb.Tcs.WordGraph
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.SunflowerBound
import AFTD.Kb.Tcs.IsSunflowerImageUnion
import AFTD.Kb.Tcs.WordGraphInjective
import AFTD.Kb.Tcs.WordGraphCard
import AFTD.Kb.Tcs.F

/-!
# code_sunflower_fiber_good_word_exists

Topic: information   Node: d9b4698076c4

Provenance: formalization of a published result. Source: scout/2612-06173-asymptotically-tight-bound-for-traceability-codes-of-genera.md:255

Let n, q, s, m be natural numbers with 1 ≤ s ≤ n and m ≥ 2. If a code C ⊆ (Fin n → Fin q) satisfies |C| > Nat.choose n s * q ^ s * (n - s)! * (m - 1) ^ (n - s), then there exists a codeword x ∈ C such that for every subset S ⊆ Fin n with |S| = s, there is an m-member sunflower F of word graphs from C with kernel K such that the word graph of x belongs to F and {(i, x i) : i ∈ S} is a subset of K.
-/

theorem code_sunflower_fiber_good_word_exists_S_image_subset_word_graph {n q : ℕ}
    (S : Finset (Fin n)) (x : Fin n → Fin q) :
    S.image (fun i => (i, x i)) ⊆ word_graph x := by
  dsimp [word_graph]
  apply Finset.image_subset_image
  exact Finset.subset_univ S

def code_sunflower_fiber_good_word_exists_S_zero {n q : ℕ}
    (S : Finset (Fin n)) (τ : S → Fin q) : Finset (Fin n × Fin q) :=
  S.attach.image (fun i => (i.1, τ i))

theorem code_sunflower_fiber_good_word_exists_S_zero_eq {n q : ℕ}
    (S : Finset (Fin n)) (τ : S → Fin q) (x : Fin n → Fin q)
    (hx : (fun (i : S) => x i.1) = τ) :
    S.image (fun i => (i, x i)) = code_sunflower_fiber_good_word_exists_S_zero S τ := by
  dsimp [code_sunflower_fiber_good_word_exists_S_zero]
  ext ⟨i, a⟩
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨j, hj, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    refine ⟨j, hj, ?_⟩
    have h : τ ⟨j, hj⟩ = x j := by rw [← hx]
    rw [h]
  · rintro ⟨j, hj, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    refine ⟨j, hj, ?_⟩
    have h : τ ⟨j, hj⟩ = x j := by rw [← hx]
    rw [h]

theorem code_sunflower_fiber_good_word_exists_card_image_word_graph_sub {n q : ℕ}
    (S : Finset (Fin n)) (x : Fin n → Fin q) :
    (S.image (fun i => (i, x i))).card = S.card := by
  apply Finset.card_image_of_injective
  intro i j h
  injection h

theorem code_sunflower_fiber_good_word_exists_card_word_graph_diff_S {n q s : ℕ}
    {S : Finset (Fin n)} (hS : S.card = s) (x : Fin n → Fin q) :
    ((word_graph x) \ (S.image (fun i => (i, x i)))).card = n - s := by
  rw [Finset.card_sdiff_of_subset (code_sunflower_fiber_good_word_exists_S_image_subset_word_graph S x),
      word_graph_card, code_sunflower_fiber_good_word_exists_card_image_word_graph_sub, hS]

theorem code_sunflower_fiber_good_word_exists_word_graph_diff_injOn {n q : ℕ}
    (S : Finset (Fin n)) (τ : S → Fin q) :
    Set.InjOn (fun x : Fin n → Fin q =>
      (word_graph x) \ (code_sunflower_fiber_good_word_exists_S_zero S τ))
      {x | (fun (i : S) => x i.1) = τ} := by
  intro x hx y hy hdiff
  dsimp at hdiff
  have hx_sub : code_sunflower_fiber_good_word_exists_S_zero S τ ⊆ word_graph x := by
    rw [← code_sunflower_fiber_good_word_exists_S_zero_eq S τ x hx]
    exact code_sunflower_fiber_good_word_exists_S_image_subset_word_graph S x
  have hy_sub : code_sunflower_fiber_good_word_exists_S_zero S τ ⊆ word_graph y := by
    rw [← code_sunflower_fiber_good_word_exists_S_zero_eq S τ y hy]
    exact code_sunflower_fiber_good_word_exists_S_image_subset_word_graph S y
  have heq : word_graph x = word_graph y := by
    calc word_graph x = (word_graph x \ code_sunflower_fiber_good_word_exists_S_zero S τ) ∪
        code_sunflower_fiber_good_word_exists_S_zero S τ := (Finset.sdiff_union_of_subset hx_sub).symm
    _ = (word_graph y \ code_sunflower_fiber_good_word_exists_S_zero S τ) ∪
        code_sunflower_fiber_good_word_exists_S_zero S τ := by rw [hdiff]
    _ = word_graph y := Finset.sdiff_union_of_subset hy_sub
  exact word_graph_injective heq

theorem code_sunflower_fiber_good_word_exists_bad_fiber_card_le {n q s m : ℕ} (hm : 2 ≤ m)
    {S : Finset (Fin n)} (hS : S.card = s)
    (C : Finset (Fin n → Fin q)) (τ : S → Fin q)
    (B : Finset (Fin n → Fin q)) (hBC : B ⊆ C)
    (hBtau : ∀ x ∈ B, (fun (i : S) => x i.1) = τ)
    (hBbad : ∀ x ∈ B, ¬ ∃ (F : Finset (Finset (Fin n × Fin q))) (K : Finset (Fin n × Fin q)),
      F ⊆ C.image word_graph ∧ F.card = m ∧ word_graph x ∈ F ∧ IsSunflower F K ∧ S.image (fun i => (i, x i)) ⊆ K) :
    B.card ≤ (n - s).factorial * (m - 1) ^ (n - s) := by
  by_contra! hcard
  let S₀ := code_sunflower_fiber_good_word_exists_S_zero S τ
  have hS₀_sub : ∀ x ∈ B, S₀ ⊆ word_graph x := by
    intro x hx
    dsimp [S₀]
    rw [← code_sunflower_fiber_good_word_exists_S_zero_eq S τ x (hBtau x hx)]
    exact code_sunflower_fiber_good_word_exists_S_image_subset_word_graph S x
  let f := fun x : Fin n → Fin q => (word_graph x) \ S₀
  let F_bad := B.image f
  have hinj : Set.InjOn f B := by
    intro x hx y hy heq
    exact code_sunflower_fiber_good_word_exists_word_graph_diff_injOn S τ (hBtau x hx) (hBtau y hy) heq
  have hF_card : F_bad.card = B.card := Finset.card_image_of_injOn hinj
  have hhunif : ∀ A ∈ F_bad, A.card = n - s := by
    intro A hA
    rw [Finset.mem_image] at hA
    obtain ⟨x, hx, rfl⟩ := hA
    dsimp [f, S₀]
    rw [← code_sunflower_fiber_good_word_exists_S_zero_eq S τ x (hBtau x hx)]
    exact code_sunflower_fiber_good_word_exists_card_word_graph_diff_S hS x
  have hF_card_gt : (n - s).factorial * (m - 1) ^ (n - s) < F_bad.card := by
    rwa [hF_card]
  obtain ⟨G, hGF, hGcard, K', hK'⟩ := sunflower_bound hm F_bad hhunif hF_card_gt
  have hdisj : ∀ A ∈ G, Disjoint A S₀ := by
    intro A hA
    have hAF : A ∈ F_bad := hGF hA
    rw [Finset.mem_image] at hAF
    obtain ⟨x, hx, rfl⟩ := hAF
    exact disjoint_sdiff_self_left
  obtain ⟨hF'_sun, hF'_card⟩ := isSunflower_image_union hK' hdisj
  let F' := G.image (fun A => A ∪ S₀)
  have hG_nonempty : G.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨A₀, hA₀⟩ := hG_nonempty
  have hA₀F : A₀ ∈ F_bad := hGF hA₀
  rw [Finset.mem_image] at hA₀F
  obtain ⟨x₀, hx₀, hA₀eq⟩ := hA₀F
  have hA₀_union : A₀ ∪ S₀ = word_graph x₀ := by
    dsimp [f] at hA₀eq
    rw [← hA₀eq, Finset.sdiff_union_of_subset (hS₀_sub x₀ hx₀)]
  have hx₀_in_F' : word_graph x₀ ∈ F' := by
    rw [Finset.mem_image]
    exact ⟨A₀, hA₀, hA₀_union⟩
  have hF'_sub : F' ⊆ C.image word_graph := by
    intro X hX
    rw [Finset.mem_image] at hX
    obtain ⟨A, hA, rfl⟩ := hX
    have hAF : A ∈ F_bad := hGF hA
    rw [Finset.mem_image] at hAF
    obtain ⟨x, hx, rfl⟩ := hAF
    dsimp [f]
    rw [Finset.sdiff_union_of_subset (hS₀_sub x hx)]
    exact Finset.mem_image_of_mem word_graph (hBC hx)
  have hS_sub : S.image (fun i => (i, x₀ i)) ⊆ K' ∪ S₀ := by
    dsimp [S₀]
    rw [code_sunflower_fiber_good_word_exists_S_zero_eq S τ x₀ (hBtau x₀ hx₀)]
    exact Finset.subset_union_right
  have hgood : ∃ (F : Finset (Finset (Fin n × Fin q))) (K : Finset (Fin n × Fin q)),
      F ⊆ C.image word_graph ∧ F.card = m ∧ word_graph x₀ ∈ F ∧ IsSunflower F K ∧ S.image (fun i => (i, x₀ i)) ⊆ K :=
    ⟨F', K' ∪ S₀, hF'_sub, by rw [hF'_card, hGcard], hx₀_in_F', hF'_sun, hS_sub⟩
  exact hBbad x₀ hx₀ hgood

theorem code_sunflower_fiber_good_word_exists_fiber_bound {n q s m : ℕ} (hm : 2 ≤ m)
    {S : Finset (Fin n)} (hS : S.card = s)
    (C : Finset (Fin n → Fin q))
    (good : (Fin n → Fin q) → Finset (Fin n) → Prop)
    [DecidablePred (fun x => ¬ good x S)]
    (h_good : ∀ x, good x S ↔ ∃ (F : Finset (Finset (Fin n × Fin q))) (K : Finset (Fin n × Fin q)),
      F ⊆ C.image word_graph ∧ F.card = m ∧ word_graph x ∈ F ∧ IsSunflower F K ∧ S.image (fun i => (i, x i)) ⊆ K) :
    (C.filter (fun x => ¬ good x S)).card ≤ q ^ s * ((n - s).factorial * (m - 1) ^ (n - s)) := by
  let D := (n - s).factorial * (m - 1) ^ (n - s)
  let Bad_S := C.filter (fun x => ¬ good x S)
  let f := fun x : Fin n → Fin q => (fun (i : S) => x i.1)
  have hmaps : Set.MapsTo f ↑Bad_S ↑(Finset.univ : Finset (S → Fin q)) := fun a _ha => Finset.mem_univ (f a)
  have heq := Finset.card_eq_sum_card_fiberwise hmaps
  rw [heq]
  have hle : ∑ b ∈ (Finset.univ : Finset (S → Fin q)), (Bad_S.filter (fun a => f a = b)).card ≤
      ∑ b ∈ (Finset.univ : Finset (S → Fin q)), D := by
    apply Finset.sum_le_sum
    intro τ _hτ
    let B := Bad_S.filter (fun a => f a = τ)
    have hBC : B ⊆ C := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact (Finset.mem_filter.mp hx.1).1
    have hBtau : ∀ x ∈ B, (fun (i : S) => x i.1) = τ := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact hx.2
    have hBbad : ∀ x ∈ B, ¬ ∃ (F : Finset (Finset (Fin n × Fin q))) (K : Finset (Fin n × Fin q)),
        F ⊆ C.image word_graph ∧ F.card = m ∧ word_graph x ∈ F ∧ IsSunflower F K ∧ S.image (fun i => (i, x i)) ⊆ K := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxBad : x ∈ Bad_S := hx.1
      rw [Finset.mem_filter] at hxBad
      intro hg
      exact hxBad.2 ((h_good x).mpr hg)
    exact code_sunflower_fiber_good_word_exists_bad_fiber_card_le hm hS C τ B hBC hBtau hBbad
  have hcard_univ : (Finset.univ : Finset (S → Fin q)).card = q ^ s := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hS, Fintype.card_fin]
  have hsum_D : ∑ b ∈ (Finset.univ : Finset (S → Fin q)), D = (Finset.univ : Finset (S → Fin q)).card * D := by
    simp
  rw [hcard_univ] at hsum_D
  rw [hsum_D] at hle
  exact hle

theorem code_sunflower_fiber_good_word_exists_bad_union_bound {n q s m : ℕ} (C : Finset (Fin n → Fin q))
    (good : (Fin n → Fin q) → Finset (Fin n) → Prop)
    [∀ x S, Decidable (good x S)]
    (h_fiber_bound : ∀ (S : Finset (Fin n)) (_hS : S.card = s),
      (C.filter (fun x => ¬ good x S)).card ≤ q ^ s * ((n - s).factorial * (m - 1) ^ (n - s)))
    (hC : Nat.choose n s * q ^ s * (n - s).factorial * (m - 1) ^ (n - s) < C.card) :
    ∃ x ∈ C, ∀ S : Finset (Fin n), S.card = s → good x S := by
  let D := (n - s).factorial * (m - 1) ^ (n - s)
  let All_S := (Finset.univ : Finset (Fin n)).powersetCard s
  let Bad_S := fun S : Finset (Fin n) => C.filter (fun x => ¬ good x S)
  let Bad := All_S.biUnion Bad_S
  have hBad_sub : Bad ⊆ C := by
    apply Finset.biUnion_subset.mpr
    intro S _hS
    exact Finset.filter_subset (fun x => ¬ good x S) C
  have hBad_card_le : Bad.card ≤ Nat.choose n s * (q ^ s * D) := by
    calc Bad.card ≤ ∑ S ∈ All_S, (Bad_S S).card := Finset.card_biUnion_le
    _ ≤ ∑ S ∈ All_S, (q ^ s * D) := by
      apply Finset.sum_le_sum
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      exact h_fiber_bound S hS.2
    _ = All_S.card * (q ^ s * D) := by simp
    _ = Nat.choose n s * (q ^ s * D) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h_bound_eq : Nat.choose n s * (q ^ s * D) =
      Nat.choose n s * q ^ s * (n - s).factorial * (m - 1) ^ (n - s) := by
    dsimp [D]
    ring
  have hBad_lt_C : Bad.card < C.card := by
    omega
  have hdiff_pos : 0 < (C \ Bad).card := by
    rw [Finset.card_sdiff_of_subset hBad_sub]
    omega
  have hnonempty : (C \ Bad).Nonempty := Finset.card_pos.mp hdiff_pos
  obtain ⟨x, hx⟩ := hnonempty
  rw [Finset.mem_sdiff] at hx
  obtain ⟨hxC, hxnotBad⟩ := hx
  refine ⟨x, hxC, ?_⟩
  intro S hS
  by_contra hnot_good
  have hxBad_S : x ∈ Bad_S S := Finset.mem_filter.mpr ⟨hxC, hnot_good⟩
  have hS_in_All : S ∈ All_S := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ S, hS⟩
  have hxBad : x ∈ Bad := Finset.mem_biUnion.mpr ⟨S, hS_in_All, hxBad_S⟩
  exact hxnotBad hxBad

/-- In any code exceeding the sunflower bound, there is a codeword whose graph belongs to an m-member sunflower containing any given s coordinate positions in its kernel. -/
theorem code_sunflower_fiber_good_word_exists {n q s m : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) (hm : 2 ≤ m) (C : Finset (Fin n → Fin q)) (hC : Nat.choose n s * q ^ s * (n - s).factorial * (m - 1) ^ (n - s) < C.card) : ∃ x ∈ C, ∀ S : Finset (Fin n), S.card = s → ∃ (F : Finset (Finset (Fin n × Fin q))) (K : Finset (Fin n × Fin q)), F ⊆ C.image word_graph ∧ F.card = m ∧ word_graph x ∈ F ∧ IsSunflower F K ∧ S.image (fun i => (i, x i)) ⊆ K := by
  have _ := hs
  have _ := hsn
  classical
  let good := fun (x : Fin n → Fin q) (S : Finset (Fin n)) =>
    ∃ (F : Finset (Finset (Fin n × Fin q))) (K : Finset (Fin n × Fin q)),
      F ⊆ C.image word_graph ∧ F.card = m ∧ word_graph x ∈ F ∧ IsSunflower F K ∧ S.image (fun i => (i, x i)) ⊆ K
  have h_fiber_bound : ∀ (S : Finset (Fin n)) (hS : S.card = s),
      (C.filter (fun x => ¬ good x S)).card ≤ q ^ s * ((n - s).factorial * (m - 1) ^ (n - s)) := by
    intro S hS
    exact code_sunflower_fiber_good_word_exists_fiber_bound hm hS C good (fun x => Iff.rfl)
  exact code_sunflower_fiber_good_word_exists_bad_union_bound C good h_fiber_bound hC
