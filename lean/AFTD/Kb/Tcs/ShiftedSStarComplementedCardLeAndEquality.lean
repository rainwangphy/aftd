import AFTD.Prelude
import AFTD.Kb.Tcs.IsSStarComplemented
import AFTD.Kb.Tcs.IsShifted
import AFTD.Kb.Tcs.ShiftedSStarComplementedDisjointPrefixIntersecting

/-!
# shifted_s_star_complemented_card_le_and_equality

Topic: combinatorics   Node: f3c0aa9c4f24

Provenance: formalization of a published result. Source: arXiv:2612.24373 Proposition 1.5

Let k >= 3, s >= 1, and n >= 2*k + s be natural numbers, and let F be a family of k-element subsets of Fin n that is s-star-complemented and shifted. Then the cardinality of F is at most Nat.choose n k - Nat.choose (n - s - 1) k, with equality if and only if F equals the family of all k-element subsets of Fin n that contain at least one element i with (i : Nat) < s + 1 (the union of the s+1 full stars centered at 0, ..., s).
-/

open Finset

private theorem shifted_s_star_complemented_card_le_and_equality_prefix_card
    (n t : ℕ) (ht : t ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => (i : ℕ) < t)).card = t := by
  classical
  have hset :
      (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => (i : ℕ) < t)
        = (Finset.univ : Finset (Fin t)).map (Fin.castLEEmb ht) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.isLt
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem shifted_s_star_complemented_card_le_and_equality_compl_prefix_card
    (n t : ℕ) (ht : t ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => ¬ (i : ℕ) < t)).card = n - t := by
  classical
  let P : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => (i : ℕ) < t)
  let Q : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => ¬ (i : ℕ) < t)
  have hsum : P.card + Q.card = (Finset.univ : Finset (Fin n)).card := by
    simpa [P, Q] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n => (i : ℕ) < t)
  have hP : P.card = t := by
    simpa [P] using shifted_s_star_complemented_card_le_and_equality_prefix_card n t ht
  have hU : (Finset.univ : Finset (Fin n)).card = n := by simp
  change Q.card = n - t
  rw [hU] at hsum
  omega

private theorem shifted_s_star_complemented_card_le_and_equality_avoiding_prefix_card
    (n t k : ℕ) (ht : t ≤ n) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun F : Finset (Fin n) => ∀ i : Fin n, (i : ℕ) < t → i ∉ F)).card
    = Nat.choose (n - t) k := by
  classical
  let C : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => ¬ (i : ℕ) < t)
  have hCcard : C.card = n - t := by
    simpa [C] using shifted_s_star_complemented_card_le_and_equality_compl_prefix_card n t ht
  have hCmem : ∀ x : Fin n, x ∈ C ↔ ¬ (x : ℕ) < t := by
    intro x
    simp [C]
  have hset :
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun F : Finset (Fin n) => ∀ i : Fin n, (i : ℕ) < t → i ∉ F)
        = C.powersetCard k := by
    ext F
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    simp only [Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hcard, hav⟩
      refine ⟨?_, hcard⟩
      intro x hx
      rw [hCmem]
      exact not_lt.mpr (le_of_not_gt (fun hlt => hav x hlt hx))
    · rintro ⟨hsub, hcard⟩
      refine ⟨hcard, ?_⟩
      intro i hi hmem
      have hci := hsub hmem
      rw [hCmem] at hci
      exact hci hi
  rw [hset, Finset.card_powersetCard, hCcard]

private theorem shifted_s_star_complemented_card_le_and_equality_meeting_prefix_card
    (n t k : ℕ) (ht : t ≤ n) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun F : Finset (Fin n) => ∃ i : Fin n, (i : ℕ) < t ∧ i ∈ F)).card
    = Nat.choose n k - Nat.choose (n - t) k := by
  classical
  let All := (Finset.univ : Finset (Fin n)).powersetCard k
  let p : Finset (Fin n) → Prop := fun F => ∀ i : Fin n, (i : ℕ) < t → i ∉ F
  have hset :
      All.filter (fun F : Finset (Fin n) => ∃ i : Fin n, (i : ℕ) < t ∧ i ∈ F)
        = All.filter (fun F => ¬ p F) := by
    apply Finset.filter_congr
    intro F hF
    constructor
    · rintro ⟨i, hi, hmem⟩ hp
      exact hp i hi hmem
    · intro hnp
      by_contra h
      apply hnp
      intro i hi hmem
      exact h ⟨i, hi, hmem⟩
  have hsum : (All.filter p).card + (All.filter (fun F => ¬ p F)).card = All.card := by
    simpa using Finset.card_filter_add_card_filter_not (s := All) (p := p)
  have hpcard : (All.filter p).card = Nat.choose (n - t) k := by
    simpa [All, p] using shifted_s_star_complemented_card_le_and_equality_avoiding_prefix_card n t k ht
  have hallcard : All.card = Nat.choose n k := by
    simp [All]
  rw [hset, ← hallcard]
  omega

private theorem shifted_s_star_complemented_card_le_and_equality_choose_pascal_pred
    (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Nat.choose N k = Nat.choose (N - 1) k + Nat.choose (N - 1) (k - 1) := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := Nat.choose_succ_succ' N' k'
  simpa [Nat.add_comm] using h

private theorem shifted_s_star_complemented_card_le_and_equality_choose_sub_pred
    (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Nat.choose N k - Nat.choose (N - 1) k = Nat.choose (N - 1) (k - 1) := by
  have hp := shifted_s_star_complemented_card_le_and_equality_choose_pascal_pred N k hN hk
  omega

private theorem shifted_s_star_complemented_card_le_and_equality_avoiding_prefix_next_card
    (n s k : ℕ) (hsn : s + 1 ≤ n) (hk : 1 ≤ k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun F : Finset (Fin n) => (∀ i : Fin n, (i : ℕ) < s → i ∉ F) ∧
        (⟨s, by omega⟩ : Fin n) ∈ F)).card
    = Nat.choose (n - s - 1) (k - 1) := by
  classical
  let sFin : Fin n := ⟨s, by omega⟩
  let All : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let AP : Finset (Finset (Fin n)) :=
    All.filter (fun F : Finset (Fin n) => ∀ i : Fin n, (i : ℕ) < s → i ∉ F)
  let AQ : Finset (Finset (Fin n)) :=
    All.filter (fun F : Finset (Fin n) => ∀ i : Fin n, (i : ℕ) < s + 1 → i ∉ F)
  let B1 : Finset (Finset (Fin n)) :=
    All.filter (fun F : Finset (Fin n) => (∀ i : Fin n, (i : ℕ) < s → i ∉ F) ∧ sFin ∈ F)
  have hsle : s ≤ n := by omega
  have hAPcard : AP.card = Nat.choose (n - s) k := by
    simpa [AP, All] using
      shifted_s_star_complemented_card_le_and_equality_avoiding_prefix_card n s k hsle
  have hAQcard : AQ.card = Nat.choose (n - s - 1) k := by
    have hsub : n - (s + 1) = n - s - 1 := by omega
    have h := shifted_s_star_complemented_card_le_and_equality_avoiding_prefix_card n (s + 1) k hsn
    simpa [AQ, All, hsub] using h
  have hB1eq : B1 = AP.filter (fun F : Finset (Fin n) => sFin ∈ F) := by
    ext F
    simp only [B1, AP, All, Finset.mem_filter]
    constructor
    · rintro ⟨hAll, hav, hs⟩
      exact ⟨⟨hAll, hav⟩, hs⟩
    · rintro ⟨⟨hAll, hav⟩, hs⟩
      exact ⟨hAll, hav, hs⟩
  have hAQeq : AP.filter (fun F : Finset (Fin n) => ¬ sFin ∈ F) = AQ := by
    ext F
    simp only [AP, AQ, All, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hAll, hav⟩, hsnot⟩
      refine ⟨hAll, ?_⟩
      intro i hi hmem
      by_cases hlt : (i : ℕ) < s
      · exact hav i hlt hmem
      · have hieq : i = sFin := by
          apply Fin.ext
          change (i : ℕ) = s
          omega
        exact hsnot (by rwa [← hieq])
    · rintro ⟨hAll, havQ⟩
      refine ⟨⟨hAll, ?_⟩, ?_⟩
      · intro i hi hmem
        exact havQ i (by omega) hmem
      · intro hmem
        exact havQ sFin (by simp [sFin]) hmem
  have hsum : B1.card + AQ.card = AP.card := by
    rw [hB1eq, ← hAQeq]
    simpa using Finset.card_filter_add_card_filter_not (s := AP) (p := fun F : Finset (Fin n) => sFin ∈ F)
  have hN : 1 ≤ n - s := by omega
  have hchoose :=
    shifted_s_star_complemented_card_le_and_equality_choose_sub_pred (n - s) k hN hk
  change B1.card = Nat.choose (n - s - 1) (k - 1)
  rw [hAPcard, hAQcard] at hsum
  omega

private theorem shifted_s_star_complemented_card_le_and_equality_shift_mem
    {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hshift : is_shifted ℱ)
    (A S : Finset (Fin n)) (hA : A ∈ ℱ) (hcard : A.card = S.card)
    (hlt : ∀ x ∈ S \ A, ∀ y ∈ A \ S, x < y) : S ∈ ℱ := by
  classical
  let m := (A \ S).card
  suffices h : ∀ m : ℕ, ∀ (A S : Finset (Fin n)), A ∈ ℱ → A.card = S.card →
      (A \ S).card = m → (∀ x ∈ S \ A, ∀ y ∈ A \ S, x < y) → S ∈ ℱ by
    exact h m A S hA hcard rfl hlt
  intro m
  induction m with
  | zero =>
      intro A S hA hcard hdm hlt
      have hAS : A ⊆ S := by
        rw [Finset.subset_iff]
        intro x hx
        by_contra hxS
        have hmem : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
        have hempty : A \ S = ∅ := Finset.card_eq_zero.mp hdm
        rw [hempty] at hmem
        simp at hmem
      have hASeq : A = S := Finset.eq_of_subset_of_card_le hAS (le_of_eq hcard.symm)
      simpa [hASeq] using hA
  | succ m ih =>
      intro A S hA hcard hdm hlt
      have hdiffpos : 0 < (A \ S).card := by omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiffpos
      have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
      have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
      have hSAdiff : (S \ A).card = (A \ S).card := Finset.card_sdiff_comm hcard.symm
      have hSpos : 0 < (S \ A).card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hSpos
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
      have hxy : x < y := hlt x hx y hy
      let A' : Finset (Fin n) := insert x (A.erase y)
      have hA'ℱ : A' ∈ ℱ := hshift A hA x y hxy hyA hxA
      have hxnoterase : x ∉ A.erase y := by
        simp [Finset.mem_erase, hxA]
      have hcardA' : A'.card = S.card := by
        have hycard : (A.erase y).card = A.card - 1 := Finset.card_erase_of_mem hyA
        have hcard' := Finset.card_insert_of_notMem hxnoterase
        have hApos : 0 < A.card := Finset.card_pos.mpr ⟨y, hyA⟩
        dsimp [A'] at hcard' ⊢
        rw [hcard', hycard]
        omega
      have hdiffA' : (A' \ S).card = m := by
        have hset : A' \ S = (A \ S).erase y := by
          ext z
          simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hz', hzS⟩
            rcases hz' with rfl | ⟨hzy, hzA⟩
            · exact absurd hxS hzS
            · exact ⟨hzy, hzA, hzS⟩
          · rintro ⟨hzy, hzA, hzS⟩
            exact ⟨Or.inr ⟨hzy, hzA⟩, hzS⟩
        rw [hset]
        rw [Finset.card_erase_of_mem hy]
        omega
      have hlt' : ∀ x' ∈ S \ A', ∀ y' ∈ A' \ S, x' < y' := by
        intro x' hx' y' hy'
        have hx'S : x' ∈ S := (Finset.mem_sdiff.mp hx').1
        have hx'A' : x' ∉ A' := (Finset.mem_sdiff.mp hx').2
        have hy'A' : y' ∈ A' := (Finset.mem_sdiff.mp hy').1
        have hy'S : y' ∉ S := (Finset.mem_sdiff.mp hy').2
        have hx'A : x' ∉ A := by
          intro hx'A
          have hx'y : x' ≠ y := by
            intro h; subst h; exact hyS hx'S
          have : x' ∈ A' := by
            dsimp [A']
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hx'y, hx'A⟩))
          exact hx'A' this
        have hy'A : y' ∈ A := by
          dsimp [A'] at hy'A'
          rcases Finset.mem_insert.mp hy'A' with hxy' | hy'
          · subst hxy'; exact absurd hxS hy'S
          · exact (Finset.mem_erase.mp hy').2
        exact hlt x' (Finset.mem_sdiff.mpr ⟨hx'S, hx'A⟩)
          y' (Finset.mem_sdiff.mpr ⟨hy'A, hy'S⟩)
      exact ih A' S hA'ℱ hcardA' hdiffA' hlt'

private def shifted_s_star_complemented_card_le_and_equality_tail_emb
    (n s : ℕ) (h : s ≤ n) : Fin (n - s) ↪ Fin n where
  toFun t := ⟨t.val + s, by omega⟩
  inj' := by
    intro a b hab
    apply Fin.ext
    simp only [Fin.mk.injEq] at hab
    omega

private theorem shifted_s_star_complemented_card_le_and_equality_tail_range
    (n s : ℕ) (h : s ≤ n) (x : Fin n) :
    x ∈ Set.range (shifted_s_star_complemented_card_le_and_equality_tail_emb n s h)
      ↔ s ≤ (x : ℕ) := by
  let e := shifted_s_star_complemented_card_le_and_equality_tail_emb n s h
  constructor
  · rintro ⟨t, rfl⟩
    change s ≤ t.val + s
    omega
  · intro hx
    refine ⟨⟨x.val - s, by omega⟩, ?_⟩
    apply Fin.ext
    change (x.val - s) + s = x.val
    omega

private theorem shifted_s_star_complemented_card_le_and_equality_ekr_bound
    (k s n : ℕ) (hn : 2 * k + s ≤ n)
    (ℱ1 : Finset (Finset (Fin n)))
    (havoid : ∀ F ∈ ℱ1, ∀ i : Fin n, (i : ℕ) < s → i ∉ F)
    (hcard : ∀ F ∈ ℱ1, F.card = k)
    (hint : (ℱ1 : Set (Finset (Fin n))).Intersecting) :
    ℱ1.card ≤ Nat.choose (n - s - 1) (k - 1) := by
  classical
  have hsle : s ≤ n := by omega
  let e := shifted_s_star_complemented_card_le_and_equality_tail_emb n s hsle
  have hinj_e : Function.Injective (e : Fin (n - s) → Fin n) := e.injective
  let pre : Finset (Fin n) → Finset (Fin (n - s)) :=
    fun F => F.preimage (e : Fin (n - s) → Fin n) (fun x y _ _ hxy => hinj_e hxy)
  have hpre_mem : ∀ (F : Finset (Fin n)) (t : Fin (n - s)), t ∈ pre F ↔ e t ∈ F := by
    intro F t
    exact Finset.mem_preimage
  have hpre_card : ∀ F : Finset (Fin n), (∀ x ∈ F, s ≤ (x : ℕ)) → (pre F).card = F.card := by
    intro F hF
    have hcardpre : (pre F).card = (F.filter (fun x => x ∈ Set.range e)).card := by
      exact Finset.card_preimage (s := F) (f := (e : Fin (n - s) → Fin n))
        (hf := fun x y _ _ hxy => hinj_e hxy)
    rw [hcardpre]
    have hfilt : F.filter (fun x => x ∈ Set.range e) = F := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · intro h; exact h.1
      · intro hx
        refine ⟨hx, ?_⟩
        rw [shifted_s_star_complemented_card_le_and_equality_tail_range]
        exact hF x hx
    rw [hfilt]
  have hpre_map : ∀ F : Finset (Fin n), (∀ x ∈ F, s ≤ (x : ℕ)) →
      Finset.map e (pre F) = F := by
    intro F hF
    ext y
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (hpre_mem F t).mp ht
    · intro hy
      have hyrange : y ∈ Set.range e := by
        rw [shifted_s_star_complemented_card_le_and_equality_tail_range]
        exact hF y hy
      obtain ⟨t, rfl⟩ := hyrange
      exact ⟨t, (hpre_mem F t).mpr hy, rfl⟩
  have hFrange : ∀ F ∈ ℱ1, ∀ x ∈ F, s ≤ (x : ℕ) := by
    intro F hF x hx
    by_contra hlt
    have hxlt : (x : ℕ) < s := Nat.lt_of_not_ge hlt
    exact havoid F hF x hxlt hx
  let 𝒜' : Finset (Finset (Fin (n - s))) := ℱ1.image pre
  have hinj : Set.InjOn pre (ℱ1 : Set (Finset (Fin n))) := by
    intro F hF G hG hFG
    have hF' : (F : Finset (Fin n)) ∈ ℱ1 := hF
    have hG' : (G : Finset (Fin n)) ∈ ℱ1 := hG
    have h1 := hpre_map F (hFrange F hF')
    have h2 := hpre_map G (hFrange G hG')
    rw [← h1, ← h2, hFG]
  have h𝒜'card : 𝒜'.card = ℱ1.card := by
    simpa [𝒜'] using Finset.card_image_of_injOn (s := ℱ1) (f := pre) hinj
  have h𝒜'intersect : (𝒜' : Set (Finset (Fin (n - s)))).Intersecting := by
    intro A hA B hB
    rw [Finset.mem_coe] at hA hB
    rcases Finset.mem_image.mp hA with ⟨F, hF, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨G, hG, rfl⟩
    intro hdisj
    obtain ⟨x, hxF, hxG⟩ := Finset.not_disjoint_iff.mp (hint hF hG)
    have hxrange : x ∈ Set.range e := by
      rw [shifted_s_star_complemented_card_le_and_equality_tail_range]
      exact hFrange F hF x hxF
    obtain ⟨t, rfl⟩ := hxrange
    exact (Finset.disjoint_left.mp hdisj) ((hpre_mem F t).mpr hxF) ((hpre_mem G t).mpr hxG)
  have h𝒜'sized : (𝒜' : Set (Finset (Fin (n - s)))).Sized k := by
    intro A hA
    rw [Finset.mem_coe] at hA
    rcases Finset.mem_image.mp hA with ⟨F, hF, rfl⟩
    rw [hpre_card F (hFrange F hF), hcard F hF]
  have hk2 : k ≤ (n - s) / 2 := by omega
  have h := Finset.erdos_ko_rado h𝒜'intersect h𝒜'sized hk2
  simpa [h𝒜'card] using h

/-- Maximum size and extremal structure of shifted s-star-complemented families: size is at most (n choose k) - (n-s-1 choose k), with equality iff the family is the union of s+1 full stars centered at 0, ..., s. -/
theorem shifted_s_star_complemented_card_le_and_equality
    (k s n : ℕ) (hk : 3 ≤ k) (hs : 1 ≤ s) (hn : 2 * k + s ≤ n)
    (ℱ : Finset (Finset (Fin n)))
    (hℱ : ℱ ⊆ (Finset.univ : Finset (Fin n)).powersetCard k)
    (hsc : is_s_star_complemented s ℱ)
    (hshift : is_shifted ℱ) :
    (ℱ.card ≤ Nat.choose n k - Nat.choose (n - s - 1) k) ∧
    (ℱ.card = Nat.choose n k - Nat.choose (n - s - 1) k ↔
      ℱ = ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun F => ∃ i : Fin n, (i : ℕ) < s + 1 ∧ i ∈ F)) := by
  classical
  let All : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let Avoid : Finset (Fin n) → Prop := fun F => ∀ i : Fin n, (i : ℕ) < s → i ∉ F
  let 𝒜 : Finset (Finset (Fin n)) := ℱ.filter Avoid
  let ℬ : Finset (Finset (Fin n)) := ℱ.filter (fun F => ¬ Avoid F)
  let MeetPAll : Finset (Finset (Fin n)) :=
    All.filter (fun F : Finset (Fin n) => ∃ i : Fin n, (i : ℕ) < s ∧ i ∈ F)
  let G : Finset (Finset (Fin n)) :=
    All.filter (fun F : Finset (Fin n) => ∃ i : Fin n, (i : ℕ) < s + 1 ∧ i ∈ F)
  have hsle : s ≤ n := by omega
  have hsn : s + 1 ≤ n := by omega
  have hsn_lt : s < n := by omega
  have hnpos : 0 < n := by omega
  have hk1 : 1 ≤ k := by omega
  let sFin : Fin n := ⟨s, hsn_lt⟩
  let q0 : Fin n := ⟨0, hnpos⟩
  have hcardsum : 𝒜.card + ℬ.card = ℱ.card := by
    simpa [𝒜, ℬ] using
      Finset.card_filter_add_card_filter_not (s := ℱ) (p := Avoid)
  have hFcard : ∀ F ∈ ℱ, F.card = k := by
    intro F hF
    exact (Finset.mem_powersetCard.mp (hℱ hF)).2
  have hAavoid : ∀ F ∈ 𝒜, Avoid F := fun F hF => (Finset.mem_filter.mp hF).2
  have hAℱ : ∀ F ∈ 𝒜, F ∈ ℱ := fun F hF => (Finset.mem_filter.mp hF).1
  have hAint : (𝒜 : Set (Finset (Fin n))).Intersecting := by
    simpa [𝒜, Avoid] using
      shifted_s_star_complemented_disjoint_prefix_intersecting k s n hk hs hn ℱ hℱ hsc hshift
  have hAbound : 𝒜.card ≤ Nat.choose (n - s - 1) (k - 1) := by
    apply shifted_s_star_complemented_card_le_and_equality_ekr_bound k s n hn 𝒜
    · exact hAavoid
    · intro F hF
      exact hFcard F (hAℱ F hF)
    · exact hAint
  have hBsub : ℬ ⊆ MeetPAll := by
    intro F hF
    have hFℱ : F ∈ ℱ := (Finset.mem_filter.mp hF).1
    have hnotavoid : ¬ Avoid F := (Finset.mem_filter.mp hF).2
    dsimp only [MeetPAll]
    rw [Finset.mem_filter]
    refine ⟨hℱ hFℱ, ?_⟩
    by_contra h
    apply hnotavoid
    intro i hi hmem
    exact h ⟨i, hi, hmem⟩
  have hMeetPcard : MeetPAll.card = Nat.choose n k - Nat.choose (n - s) k := by
    simpa [MeetPAll, All] using
      shifted_s_star_complemented_card_le_and_equality_meeting_prefix_card n s k hsle
  have hBbound : ℬ.card ≤ Nat.choose n k - Nat.choose (n - s) k := by
    calc
      ℬ.card ≤ MeetPAll.card := Finset.card_le_card hBsub
      _ = Nat.choose n k - Nat.choose (n - s) k := hMeetPcard
  have hN1 : 1 ≤ n - s := by omega
  have hsum_bound_eq :
      Nat.choose (n - s - 1) (k - 1) + (Nat.choose n k - Nat.choose (n - s) k)
        = Nat.choose n k - Nat.choose (n - s - 1) k := by
    have hp := shifted_s_star_complemented_card_le_and_equality_choose_pascal_pred (n - s) k hN1 hk1
    have hle : Nat.choose (n - s) k ≤ Nat.choose n k :=
      Nat.choose_le_choose k (by omega : n - s ≤ n)
    omega
  have hbound : ℱ.card ≤ Nat.choose n k - Nat.choose (n - s - 1) k := by
    calc
      ℱ.card = 𝒜.card + ℬ.card := hcardsum.symm
      _ ≤ Nat.choose (n - s - 1) (k - 1) + (Nat.choose n k - Nat.choose (n - s) k) :=
        Nat.add_le_add hAbound hBbound
      _ = Nat.choose n k - Nat.choose (n - s - 1) k := hsum_bound_eq
  refine ⟨hbound, ?_⟩
  constructor
  · intro hEq
    have hAeq : 𝒜.card = Nat.choose (n - s - 1) (k - 1) := by omega
    have hBeq : ℬ.card = Nat.choose n k - Nat.choose (n - s) k := by omega
    have hBeqAll : ℬ = MeetPAll := by
      have hlecard : MeetPAll.card ≤ ℬ.card := le_of_eq (hMeetPcard.trans hBeq.symm)
      exact Finset.eq_of_subset_of_card_le hBsub hlecard
    have hMeetP_mem_ℱ : ∀ F ∈ MeetPAll, F ∈ ℱ := by
      intro F hF
      rw [← hBeqAll] at hF
      exact (Finset.mem_filter.mp hF).1
    have hAcontains : ∀ F ∈ 𝒜, sFin ∈ F := by
      intro A hA
      by_contra hnot
      have hAℱ : A ∈ ℱ := (Finset.mem_filter.mp hA).1
      have hAavoid : Avoid A := (Finset.mem_filter.mp hA).2
      have hAcard : A.card = k := hFcard A hAℱ
      let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < s)
      have hPcard : P.card = s := by
        simpa [P] using shifted_s_star_complemented_card_le_and_equality_prefix_card n s hsle
      have hq0P : q0 ∈ P := by
        simp [P, q0]
        omega
      let Qmin : Finset (Fin n) := (P.erase q0) ∪ {sFin}
      have hsFin_not_erase : sFin ∉ P.erase q0 := by
        simp [P, sFin]
      have hq0_sFin : q0 ≠ sFin := by
        intro h
        have hv := congrArg Fin.val h
        simp [q0, sFin] at hv
        omega
      have hQmincard : Qmin.card = s := by
        have hdisj : Disjoint (P.erase q0) ({sFin} : Finset (Fin n)) := by
          rw [Finset.disjoint_left]
          intro x hx hxs
          rw [Finset.mem_singleton] at hxs
          subst hxs
          exact hsFin_not_erase hx
        dsimp only [Qmin]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hq0P,
          Finset.card_singleton]
        omega
      have hAdisjP : Disjoint A P := by
        rw [Finset.disjoint_left]
        intro x hxA hxP
        have hxlt : (x : ℕ) < s := (Finset.mem_filter.mp hxP).2
        exact hAavoid x hxlt hxA
      have hAdisjQmin : Disjoint A Qmin := by
        dsimp only [Qmin]
        rw [Finset.disjoint_union_right]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hxA hxE
          exact (Finset.disjoint_left.mp hAdisjP) hxA (Finset.mem_erase.mp hxE).2
        · rw [Finset.disjoint_left]
          intro x hxA hxs
          rw [Finset.mem_singleton] at hxs
          subst hxs
          exact hnot hxA
      let U : Finset (Fin n) := A ∪ Qmin
      have hUcard : U.card = k + s := by
        dsimp only [U]
        rw [Finset.card_union_of_disjoint hAdisjQmin, hAcard, hQmincard]
      have hq0_not_U : q0 ∉ U := by
        intro hqU
        dsimp only [U] at hqU
        rw [Finset.mem_union] at hqU
        rcases hqU with hqA | hqQ
        · exact (Finset.disjoint_left.mp hAdisjP) hqA hq0P
        · dsimp only [Qmin] at hqQ
          rw [Finset.mem_union] at hqQ
          rcases hqQ with hqerase | hqsing
          · exact (Finset.mem_erase.mp hqerase).1 rfl
          · rw [Finset.mem_singleton] at hqsing
            exact hq0_sFin hqsing
      let C : Finset (Fin n) := Finset.univ \ U
      have hCcard : C.card = n - (k + s) := by
        have h := Finset.card_sdiff_of_subset (s := U) (t := (Finset.univ : Finset (Fin n)))
          (Finset.subset_univ U)
        dsimp only [C]
        rw [h, Finset.card_univ, Fintype.card_fin, hUcard]
      have hCge : k ≤ C.card := by
        rw [hCcard]
        omega
      have hq0C : q0 ∈ C := by
        dsimp only [C]
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ q0, hq0_not_U⟩
      have hCerasCard : (C.erase q0).card = C.card - 1 := Finset.card_erase_of_mem hq0C
      have hkle : k - 1 ≤ (C.erase q0).card := by
        rw [hCerasCard]
        omega
      obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hkle
      let Bset : Finset (Fin n) := insert q0 D
      have hq0_not_D : q0 ∉ D := by
        intro h
        exact (Finset.mem_erase.mp (hDsub h)).1 rfl
      have hBcard : Bset.card = k := by
        dsimp only [Bset]
        rw [Finset.card_insert_of_notMem hq0_not_D, hDcard]
        omega
      have hBsubC : Bset ⊆ C := by
        intro x hx
        dsimp only [Bset] at hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxD
        · exact hq0C
        · exact (Finset.mem_erase.mp (hDsub hxD)).2
      have hq0B : q0 ∈ Bset := by
        dsimp only [Bset]
        exact Finset.mem_insert_self q0 D
      have hBmem : Bset ∈ ℱ := by
        apply hMeetP_mem_ℱ
        dsimp only [MeetPAll]
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · dsimp only [All]
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ Bset, hBcard⟩
        · refine ⟨q0, ?_, hq0B⟩
          simp [q0]
          omega
      obtain ⟨T, hTle, hTcover⟩ := hsc Bset hBmem
      have hUTcard : (U \ T).card = U.card - (T ∩ U).card := Finset.card_sdiff (s := T) (t := U)
      have hinterle : (T ∩ U).card ≤ s :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) hTle
      have hkleU : k ≤ (U \ T).card := by
        rw [hUTcard, hUcard]
        omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hkleU
      have hScross : ∀ x ∈ S \ A, ∀ y ∈ A \ S, x < y := by
        intro x hx y hy
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
        have hxA_not : x ∉ A := (Finset.mem_sdiff.mp hx).2
        have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
        have hxU : x ∈ U := (Finset.mem_sdiff.mp (hSsub hxS)).1
        have hxU' : x ∈ A ∪ Qmin := by simpa [U] using hxU
        have hxQ : x ∈ Qmin := by
          rcases Finset.mem_union.mp hxU' with hxA | hxQ
          · exact absurd hxA hxA_not
          · exact hxQ
        have hxle : (x : ℕ) ≤ s := by
          rcases Finset.mem_union.mp hxQ with hxerase | hxsing
          · have hxP : x ∈ P := (Finset.mem_erase.mp hxerase).2
            exact Nat.le_of_lt (Finset.mem_filter.mp hxP).2
          · rw [Finset.mem_singleton] at hxsing
            subst hxsing
            simp [sFin]
        have hynotlt : ¬ (y : ℕ) < s := fun hylt => hAavoid y hylt hyA
        have hysne : (y : ℕ) ≠ s := by
          intro hys
          have hyeq : y = sFin := Fin.ext hys
          exact hnot (hyeq ▸ hyA)
        exact Fin.lt_def.mpr (by omega)
      have hAScard : A.card = S.card := by rw [hAcard, hScard]
      have hSℱ : S ∈ ℱ :=
        shifted_s_star_complemented_card_le_and_equality_shift_mem hshift A S hAℱ hAScard hScross
      have hSsubU : S ⊆ U := fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1
      have hSdisjB : Disjoint S Bset := by
        rw [Finset.disjoint_left]
        intro x hxS hxB
        have hxU : x ∈ U := hSsubU hxS
        have hxC : x ∈ C := hBsubC hxB
        exact (Finset.mem_sdiff.mp hxC).2 hxU
      have hSdisjT : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro x hxS hxT
        exact (Finset.mem_sdiff.mp (hSsub hxS)).2 hxT
      exact (hTcover S hSℱ hSdisjB) (disjoint_comm.mp hSdisjT)
    let B1 : Finset (Finset (Fin n)) :=
      All.filter (fun F : Finset (Fin n) => Avoid F ∧ sFin ∈ F)
    have hAsubB1 : 𝒜 ⊆ B1 := by
      intro F hF
      have hFℱ : F ∈ ℱ := (Finset.mem_filter.mp hF).1
      have hFav : Avoid F := (Finset.mem_filter.mp hF).2
      dsimp only [B1]
      rw [Finset.mem_filter]
      exact ⟨hℱ hFℱ, hFav, hAcontains F hF⟩
    have hB1card : B1.card = Nat.choose (n - s - 1) (k - 1) := by
      simpa [B1, All, Avoid, sFin] using
        shifted_s_star_complemented_card_le_and_equality_avoiding_prefix_next_card n s k hsn hk1
    have hAeqB1 : 𝒜 = B1 := by
      have hlecard : B1.card ≤ 𝒜.card := le_of_eq (hB1card.trans hAeq.symm)
      exact Finset.eq_of_subset_of_card_le hAsubB1 hlecard
    have hunionG : B1 ∪ MeetPAll = G := by
      ext F
      simp only [B1, MeetPAll, G, All, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (hF | hF)
        · rcases hF with ⟨hAll, hav, hsin⟩
          exact ⟨hAll, sFin, by simp [sFin], hsin⟩
        · rcases hF with ⟨hAll, i, hi, hmem⟩
          exact ⟨hAll, i, by omega, hmem⟩
      · rintro ⟨hAll, i, hi, hmem⟩
        by_cases hmeet : ∃ j : Fin n, (j : ℕ) < s ∧ j ∈ F
        · exact Or.inr ⟨hAll, hmeet⟩
        · left
          have hav : Avoid F := by
            intro j hj hmemj
            exact hmeet ⟨j, hj, hmemj⟩
          have his : (i : ℕ) = s := by
            have hile : (i : ℕ) ≤ s := by omega
            have hnotlt : ¬ (i : ℕ) < s := by
              intro hilt
              exact hmeet ⟨i, hilt, hmem⟩
            omega
          have hieq : i = sFin := Fin.ext his
          have hsin : sFin ∈ F := by rwa [← hieq]
          exact ⟨hAll, hav, hsin⟩
    have hℱunion : 𝒜 ∪ ℬ = ℱ := by
      simpa [𝒜, ℬ] using Finset.filter_union_filter_not_eq (p := Avoid) ℱ
    have hℱeqG : ℱ = G := by
      calc
        ℱ = 𝒜 ∪ ℬ := hℱunion.symm
        _ = B1 ∪ MeetPAll := by rw [hAeqB1, hBeqAll]
        _ = G := hunionG
    simpa [G, All] using hℱeqG
  · intro hG
    have hGcard : G.card = Nat.choose n k - Nat.choose (n - s - 1) k := by
      have h := shifted_s_star_complemented_card_le_and_equality_meeting_prefix_card n (s + 1) k hsn
      have hsub : n - (s + 1) = n - s - 1 := by omega
      simpa [G, All, hsub] using h
    have hℱeqG : ℱ = G := by simpa [G, All] using hG
    rw [hℱeqG]
    exact hGcard
