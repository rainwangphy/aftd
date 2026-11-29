import AFTD.Prelude
import AFTD.Kb.Tcs.IsSelfOrthogonalMdsCode
import AFTD.Kb.Tcs.IsMdsCode

/-!
# self_orthogonal_mds_card5_nonexistence

Topic: information   Node: e414fc8dc3f8

Provenance: formalization of a published result. Source: arXiv:2611.30048 Proposition 4.9

For any finite field F with decidable equality of cardinality 5, there does not exist any subspace C of (Fin 6 → F) that is a self-orthogonal MDS code of length 6 and dimension 2.
-/

private lemma self_orthogonal_mds_card5_nonexistence_charP (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 5) : CharP F 5 := by
  haveI : Finite F := inferInstance
  have h5 : ((5 : F)) = 0 := by
    have h := FiniteField.cast_card_eq_zero F
    rwa [hF] at h
  have hdvd : ringChar F ∣ 5 := (ringChar.spec F 5).mp h5
  have hne : ringChar F ≠ 1 := CharP.ringChar_ne_one
  have hrc : ringChar F = 5 := by
    rcases (Nat.dvd_prime Nat.prime_five).mp hdvd with h | h
    · exact absurd h hne
    · exact h
  exact ringChar.of_eq hrc

private lemma self_orthogonal_mds_card5_nonexistence_sq (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 5) (x : F) (hx : x ≠ 0) : x ^ 2 = 1 ∨ x ^ 2 = -1 := by
  have h4 : x ^ 4 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one x hx
    rwa [show Fintype.card F - 1 = 4 by omega] at h
  have hfac : (x ^ 2 - 1) * (x ^ 2 + 1) = 0 := by
    have hh : (x ^ 2 - 1) * (x ^ 2 + 1) = x ^ 4 - 1 := by ring
    rw [hh, h4]; ring
  rcases mul_eq_zero.mp hfac with h | h
  · left; linear_combination h
  · right; linear_combination h

private lemma self_orthogonal_mds_card5_nonexistence_sign (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hF : Fintype.card F = 5) [CharP F 5]
    {α : Type*} [DecidableEq α] (s : Finset α) (mu : α → F) (hs : s.card = 5)
    (hmu : ∀ x ∈ s, mu x = 1 ∨ mu x = -1)
    (hsum : ∑ x ∈ s, mu x = 0) :
    (∀ x ∈ s, mu x = 1) ∨ (∀ x ∈ s, mu x = -1) := by
  classical
  set A := s.filter (fun x => mu x = 1) with hAdef
  set Bc := s.filter (fun x => ¬ mu x = 1) with hBdef
  have hAsub : A ⊆ s := by rw [hAdef]; exact Finset.filter_subset _ _
  have hBsub : Bc ⊆ s := by rw [hBdef]; exact Finset.filter_subset _ _
  have hdisj : Disjoint A Bc := by
    rw [hAdef, hBdef]
    exact Finset.disjoint_filter_filter_not s s _
  have hAunion : A ∪ Bc = s := by
    ext x
    rw [hAdef, hBdef, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    tauto
  have hcards : A.card + Bc.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisj, hAunion, hs]
  have hAsum : ∑ x ∈ A, mu x = (A.card : F) := by
    have h1 : ∑ x ∈ A, mu x = ∑ x ∈ A, (1 : F) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hAdef] at hx
      exact (Finset.mem_filter.mp hx).2
    rw [h1, Finset.sum_const]
    simp
  have hBsum : ∑ x ∈ Bc, mu x = -((Bc.card : F)) := by
    have h1 : ∑ x ∈ Bc, mu x = ∑ x ∈ Bc, (-1 : F) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxs : x ∈ s := hBsub hx
      rw [hBdef] at hx
      have hnx : ¬ mu x = 1 := (Finset.mem_filter.mp hx).2
      rcases hmu x hxs with h | h
      · exact absurd h hnx
      · exact h
    rw [h1, Finset.sum_const]
    simp
  have hsplit : ∑ x ∈ A, mu x + ∑ x ∈ Bc, mu x = 0 := by
    have hv := Finset.sum_filter_add_sum_filter_not s (fun x => mu x = 1) mu
    rw [← hAdef, ← hBdef] at hv
    rw [hv, hsum]
  rw [hAsum, hBsum] at hsplit
  have hAB : (A.card : F) = (Bc.card : F) := by
    have h := hsplit; rw [add_neg_eq_zero] at h; exact h
  have h5 : (5 : F) = 0 := by have hh := FiniteField.cast_card_eq_zero F; rwa [hF] at hh
  have h2 : ((2 * A.card : ℕ) : F) = 0 := by
    have hc0 : (A.card : F) + (Bc.card : F) = 0 := by
      rw [← Nat.cast_add, hcards]; exact h5
    rw [hAB] at hc0
    rw [show ((2 * A.card : ℕ) : F) = (Bc.card : F) + (Bc.card : F) by
      push_cast; rw [hAB]; ring]
    exact hc0
  have hdiv : 5 ∣ A.card := by
    have h2d : 5 ∣ 2 * A.card := by
      rw [← CharP.cast_eq_zero_iff F 5 (2 * A.card)]
      exact h2
    rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h2d with h | h
    · exact absurd h (by norm_num)
    · exact h
  have hAle : A.card ≤ 5 := by rw [← hs]; exact Finset.card_le_card hAsub
  rcases (by omega : A.card = 0 ∨ A.card = 5) with h0 | h5c
  · right
    have hAempty : A = ∅ := Finset.card_eq_zero.mp h0
    intro x hx
    rcases hmu x hx with h | h
    · exfalso
      have hxA : x ∈ A := by rw [hAdef, Finset.mem_filter]; exact ⟨hx, h⟩
      rw [hAempty] at hxA; exact absurd hxA (by simp)
    · exact h
  · left
    intro x hx
    have hAs : A = s := by
      apply Finset.eq_of_subset_of_card_le hAsub
      rw [hs, h5c]
    have : x ∈ A := by rw [hAs]; exact hx
    rw [hAdef, Finset.mem_filter] at this
    exact this.2

/-- Nonexistence of 5-ary [6, 2] self-orthogonal MDS codes (Proposition 4.9 of arXiv:2611.30048). -/
theorem self_orthogonal_mds_card5_nonexistence
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 5) :
    ¬ ∃ C : Subspace F (Fin 6 → F),
      is_self_orthogonal_mds_code 6 2 C := by
  rintro ⟨C, hSO, hMDS⟩
  obtain ⟨hdim, hmin⟩ := hMDS
  haveI hCh : CharP F 5 := self_orthogonal_mds_card5_nonexistence_charP F hF
  haveI hFree : Module.Free F C := Module.Free.of_divisionRing F C
  haveI hFin : Module.Finite F C := inferInstance
  let B : Module.Basis (Fin 2) F C := Module.finBasisOfFinrankEq F C hdim
  let U : Fin 6 → F := (B 0 : C).1
  let V : Fin 6 → F := (B 1 : C).1
  let pair : F → F → (Fin 2 → F) := fun c d j => if j = 0 then c else d
  have pair_zero : ∀ c d, pair c d 0 = c := by intro c d; simp [pair]
  have pair_one : ∀ c d, pair c d 1 = d := by intro c d; simp [pair]
  have wcoord : ∀ (c d : F) (i : Fin 6),
      (((c • B 0 + d • B 1 : C)) : Fin 6 → F) i = c * U i + d * V i := by
    intro c d i
    simp only [U, V, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have wzero : ∀ (c d : F), ((c • B 0 + d • B 1 : C)) = 0 ↔ c = 0 ∧ d = 0 := by
    intro c d
    constructor
    · intro h
      have hli := B.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      have hsum : ∑ i : Fin 2, pair c d i • (B i) = 0 := by
        rw [Fin.sum_univ_two, pair_zero, pair_one]; exact h
      have hz := hli (pair c d) hsum
      exact ⟨by rw [← pair_zero c d]; exact hz 0, by rw [← pair_one c d]; exact hz 1⟩
    · rintro ⟨rfl, rfl⟩; simp
  have hmin' : ∀ v ∈ C, v ≠ 0 → 5 ≤ hammingNorm v := by
    intro v hv hv0
    have := hmin v hv hv0
    simpa using this
  have hUmem : U ∈ C := (B 0).2
  have hUne : U ≠ 0 := by
    intro h
    have hB0 : (B 0 : C) ≠ 0 := B.ne_zero 0
    exact hB0 (Subtype.val_injective (by funext k; exact congr_fun h k))
  have hweight4 : ∀ (v : Fin 6 → F) (i l : Fin 6), i ≠ l → v i = 0 → v l = 0 →
      hammingNorm v ≤ 4 := by
    intro v i l hne hi hl
    rw [hammingNorm]
    have hsub : Finset.univ.filter (fun j => v j ≠ 0) ⊆
        Finset.univ \ ({i, l} : Finset (Fin 6)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and]
      rintro (rfl | rfl)
      · exact hj hi
      · exact hj hl
    have hcard : (Finset.univ \ ({i, l} : Finset (Fin 6))).card = 4 := by
      rw [Finset.card_sdiff]; simp [hne]
    calc (Finset.univ.filter (fun j => v j ≠ 0)).card
        ≤ (Finset.univ \ ({i, l} : Finset (Fin 6))).card := Finset.card_le_card hsub
      _ = 4 := hcard
  have no_two_zeros : ∀ (c d : F), ¬ (c = 0 ∧ d = 0) → ∀ i j : Fin 6, i ≠ j →
      c * U i + d * V i = 0 → c * U j + d * V j = 0 → False := by
    intro c d hcd i j hij hi hj
    have hvm : (fun k => c * U k + d * V k) ∈ C := by
      have he : (fun k => c * U k + d * V k) = ((c • B 0 + d • B 1 : C) : Fin 6 → F) := by
        funext k; exact (wcoord c d k).symm
      rw [he]; exact (c • B 0 + d • B 1).2
    have hv0 : (fun k => c * U k + d * V k) ≠ 0 := by
      intro h
      have hc : (c • B 0 + d • B 1 : C) = 0 := by
        apply Subtype.val_injective
        funext k
        have hk := congr_fun h k
        rw [wcoord c d k]
        simpa using hk
      exact hcd ((wzero c d).mp hc)
    have hge := hmin' _ hvm hv0
    have hle := hweight4 (fun k => c * U k + d * V k) i j hij hi hj
    omega
  have hzeroAtMostOne : ∀ i j : Fin 6, U i = 0 → U j = 0 → i = j := by
    intro i j hi hj
    by_contra hij
    have hge := hmin' U hUmem hUne
    have hle := hweight4 U i j hij hi hj
    omega
  let T : Finset (Fin 6) := Finset.univ.filter (fun i => U i ≠ 0)
  have hTmem : ∀ i, i ∈ T ↔ U i ≠ 0 := by intro i; simp [T]
  let g : Fin 6 → F := fun i => V i / U i
  have hgT : ∀ i ∈ T, V i = g i * U i := by
    intro i hi
    have hUi : U i ≠ 0 := (hTmem i).mp hi
    simp only [g]
    exact (div_mul_cancel₀ (V i) hUi).symm
  have hinjOn : Set.InjOn g ↑T := by
    intro i hi j hj hEq
    by_contra hne
    refine no_two_zeros (g j) (-1) (fun h => ?_) i j hne
      (by rw [hgT i hi, hEq]; ring)
      (by rw [hgT j hj]; ring)
    have h2 : (-1 : F) = 0 := h.2
    exact one_ne_zero (neg_eq_zero.mp h2)
  have hcardTle : T.card ≤ 5 := by
    have hinj' : Function.Injective (fun i : T => g i) :=
      fun a b hab => Subtype.ext (hinjOn a.2 b.2 hab)
    have hle := Fintype.card_le_of_injective (fun i : T => g i) hinj'
    rw [hF] at hle
    simpa using hle
  have hcardTge : 5 ≤ T.card := by
    have hcomp : (Finset.univ \ T).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha hb
      rw [hTmem] at ha hb
      push Not at ha hb
      exact hzeroAtMostOne a b ha hb
    have hsplit : (Finset.univ \ T).card = 6 - T.card := by
      rw [Finset.card_sdiff]
      simp
    omega
  have hcardT : T.card = 5 := by omega
  have himage : (Finset.image g T).card = 5 := by
    rw [Finset.card_image_of_injOn hinjOn, hcardT]
  have huniv : Finset.image g T = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [himage, hF]
  have hsumsq : ∑ i ∈ T, (g i) ^ 2 = 0 := by
    rw [← Finset.sum_image (f := fun x : F => x ^ 2) hinjOn]
    rw [huniv]
    simpa using FiniteField.sum_pow_lt_card_sub_one F 2 (by omega)
  have hsumU : ∑ i ∈ T, U i ^ 2 = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ T)]
    · have := hSO U hUmem U hUmem
      simpa [sq] using this
    · intro i _ hi
      have h0 : U i = 0 := by
        by_contra h
        exact hi ((hTmem i).mpr h)
      rw [h0]; ring
  have hsign : (∀ i ∈ T, U i ^ 2 = 1) ∨ (∀ i ∈ T, U i ^ 2 = -1) := by
    apply self_orthogonal_mds_card5_nonexistence_sign F hF T (fun i => U i ^ 2) hcardT
    · intro i hi
      rcases self_orthogonal_mds_card5_nonexistence_sq F hF (U i) ((hTmem i).mp hi) with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact hsumU
  have hVsq : ∑ i ∈ T, V i ^ 2 = 0 := by
    have hstep : ∑ i ∈ T, V i ^ 2 = ∑ i ∈ T, (g i) ^ 2 * U i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hgT i hi]; ring
    rw [hstep]
    rcases hsign with h | h
    · have h1 : ∑ i ∈ T, (g i) ^ 2 * U i ^ 2 = ∑ i ∈ T, (g i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [h i hi]; ring
      rw [h1, hsumsq]
    · have h1 : ∑ i ∈ T, (g i) ^ 2 * U i ^ 2 = -(∑ i ∈ T, (g i) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [h i hi]; ring
      rw [h1, hsumsq]; ring
  have hex : ∃ i0, U i0 = 0 := by
    by_contra h
    have hall : ∀ i, U i ≠ 0 := by
      intro i hi; exact h ⟨i, hi⟩
    have hTuniv : T = Finset.univ :=
      Finset.eq_univ_of_forall (fun i => (hTmem i).mpr (hall i))
    rw [hTuniv] at hcardT
    simp at hcardT
  obtain ⟨i0, hi0⟩ := hex
  have hi0notT : i0 ∉ T := by rw [hTmem]; exact fun h => h hi0
  have hVi0 : V i0 ≠ 0 := by
    intro hV
    obtain ⟨j, hjT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hUj : U j ≠ 0 := (hTmem j).mp hjT
    have hji : i0 ≠ j := by rintro rfl; exact hUj hi0
    exact no_two_zeros (V j) (-U j) (fun h => hUj (neg_eq_zero.mp h.2))
      i0 j hji (by rw [hi0, hV]; ring) (by ring)
  have htot : ∑ i, V i ^ 2 = 0 := by
    have := hSO V (B 1).2 V (B 1).2
    simpa [sq] using this
  have hsumuniv : V i0 ^ 2 + ∑ i ∈ Finset.univ.erase i0, V i ^ 2 = 0 := by
    have h := Finset.sum_insert (Finset.notMem_erase i0 Finset.univ) (f := fun i => V i ^ 2)
    rw [Finset.insert_erase (Finset.mem_univ i0)] at h
    rw [← h]; exact htot
  have heq : T = Finset.univ.erase i0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [Finset.mem_erase]
      exact ⟨fun h => hi0notT (h ▸ hi), Finset.mem_univ i⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, hcardT]
      simp
  have hVsqT : ∑ i ∈ T, V i ^ 2 = -(V i0 ^ 2) := by
    rw [heq]
    linear_combination hsumuniv
  have h1 : -V i0 ^ 2 = 0 := by rw [← hVsqT, hVsq]
  have hfinal : V i0 ^ 2 = 0 := neg_eq_zero.mp h1
  rw [sq] at hfinal
  exact hVi0 (mul_self_eq_zero.mp hfinal)
