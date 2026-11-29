import AFTD.Prelude
import AFTD.Kb.Tcs.MaxBetaFlats
import AFTD.Kb.Tcs.IsHyperplaneSection
import AFTD.Kb.Tcs.IsBetaFlat
import AFTD.Kb.Tcs.BetaCount
import AFTD.Kb.Tcs.BetaFlats
import AFTD.Kb.Tcs.HyperplaneSections
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F

/-!
# op_2281_fifteen_le_max_beta_flats

Topic: combinatorics   Node: e6cdf37b76cc

Provenance: formalization of a published result. Source: arXiv:2611.30333 (Alpha-points of a putative binary q-analog of the Fano plane), Appendix B: the explicit hyperplane section with 15 beta-flats, the lower bound quoted in Problem 8.2.

The maximum number of beta-flats in a hyperplane section on the 6-dimensional vector space (Fin 6 → ZMod 2) over the field with two elements is at least 15. Here a hyperplane section is a set K of 45 three-dimensional subspaces (planes) such that every two-dimensional subspace lies in at most one plane of K and every one-dimensional subspace lies in exactly 5 planes of K; a beta-flat of K is a five-dimensional subspace F that contains exactly 5 planes of K, all of which contain one common one-dimensional subspace; and max_beta_flats is the maximum, over all hyperplane sections K, of the number of beta-flats of K.
-/

namespace Op2281Cert

abbrev V6 := Fin 6 → ZMod 2

def vec (n : ℕ) : V6 := fun i => if n.testBit i then 1 else 0

theorem vec_xor (a b : ℕ) : vec (a ^^^ b) = vec a + vec b := by
  funext i
  simp only [vec, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem vec_zero : vec 0 = 0 := by
  funext i; simp [vec]

theorem vec_inj {a b : ℕ} (ha : a < 64) (hb : b < 64) (h : vec a = vec b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · have := congrFun h ⟨i, hi⟩
    simp only [vec] at this
    cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all
  · have h64 : (64 : ℕ) ≤ 2 ^ i := by
      calc (64 : ℕ) = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem vec_surj (v : V6) : ∃ n, n < 64 ∧ vec n = v := by
  have hinj : Function.Injective (fun n : Fin 64 => vec n.1) :=
    fun a b h => Fin.ext (vec_inj a.2 b.2 h)
  have hbij : Function.Bijective (fun n : Fin 64 => vec n.1) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp
  obtain ⟨n, hn⟩ := hbij.2 v
  exact ⟨n.1, n.2, hn⟩

/-- The subspace whose vectors are the codes in a xor-closed set. -/
def subOf (S : Finset ℕ) (h0 : 0 ∈ S) (hx : ∀ n ∈ S, ∀ m ∈ S, n ^^^ m ∈ S) :
    Submodule (ZMod 2) V6 where
  carrier := {v | ∃ n ∈ S, vec n = v}
  zero_mem' := ⟨0, h0, vec_zero⟩
  add_mem' := by
    rintro _ _ ⟨n, hn, rfl⟩ ⟨m, hm, rfl⟩
    exact ⟨n ^^^ m, hx n hn m hm, vec_xor n m⟩
  smul_mem' := by
    rintro c _ ⟨n, hn, rfl⟩
    fin_cases c
    · exact ⟨0, h0, by rw [vec_zero]; exact (zero_smul (ZMod 2) (vec n)).symm⟩
    · exact ⟨n, hn, (one_smul (ZMod 2) (vec n)).symm⟩

theorem mem_subOf {S : Finset ℕ} {h0 hx} (hS : ∀ n ∈ S, n < 64) {n : ℕ} (hn : n < 64) :
    vec n ∈ subOf S h0 hx ↔ n ∈ S := by
  constructor
  · rintro ⟨m, hm, he⟩
    rwa [← vec_inj (hS m hm) hn he]
  · intro h; exact ⟨n, h, rfl⟩

theorem card_subOf {S : Finset ℕ} {h0 hx} (hS : ∀ n ∈ S, n < 64) :
    Nat.card (subOf S h0 hx) = S.card := by
  have e : (subOf S h0 hx) ≃ S :=
    { toFun := fun v => ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩
      invFun := fun n => ⟨vec n.1, n.1, n.2, rfl⟩
      left_inv := fun v => Subtype.ext (Classical.choose_spec v.2).2
      right_inv := fun n => by
        apply Subtype.ext
        have h := Classical.choose_spec (show vec n.1 ∈ subOf S h0 hx from ⟨n.1, n.2, rfl⟩)
        exact vec_inj (hS _ h.1) (hS _ n.2) h.2 }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem finrank_of_natCard (W : Submodule (ZMod 2) V6) (k : ℕ) (h : Nat.card W = 2 ^ k) :
    Module.finrank (ZMod 2) W = k := by
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
  rw [h, Nat.card_zmod] at this
  exact (Nat.pow_right_injective (le_refl 2) this).symm

theorem le_subOf_iff {S T : Finset ℕ} {h0 hx h0' hx'} (hS : ∀ n ∈ S, n < 64)
    (hT : ∀ n ∈ T, n < 64) : subOf S h0 hx ≤ subOf T h0' hx' ↔ S ⊆ T := by
  constructor
  · intro h n hn
    exact (mem_subOf hT (hS n hn)).mp (h ⟨n, hn, rfl⟩)
  · rintro h _ ⟨n, hn, rfl⟩
    exact ⟨n, h hn, rfl⟩

theorem card_le_inter {S T : Finset ℕ} {h0 hx h0' hx'} (hS : ∀ n ∈ S, n < 64)
    (hT : ∀ n ∈ T, n < 64) (W : Submodule (ZMod 2) V6) (h1 : W ≤ subOf S h0 hx)
    (h2 : W ≤ subOf T h0' hx') : Nat.card W ≤ (S ∩ T).card := by
  have hI0 : 0 ∈ S ∩ T := Finset.mem_inter.mpr ⟨h0, h0'⟩
  have hIx : ∀ n ∈ S ∩ T, ∀ m ∈ S ∩ T, n ^^^ m ∈ S ∩ T := by
    intro n hn m hm
    rw [Finset.mem_inter] at hn hm ⊢
    exact ⟨hx n hn.1 m hm.1, hx' n hn.2 m hm.2⟩
  have hIS : ∀ n ∈ S ∩ T, n < 64 := fun n hn => hS n (Finset.mem_inter.mp hn).1
  have hle : W ≤ subOf (S ∩ T) hI0 hIx := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := h1 hv
    have hn2 : vec n ∈ subOf T h0' hx' := h2 hv
    rw [mem_subOf hT (hS n hn)] at hn2
    exact ⟨n, Finset.mem_inter.mpr ⟨hn, hn2⟩, rfl⟩
  rw [← card_subOf (h0 := hI0) (hx := hIx) hIS]
  exact Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hle)

def tri : Fin 45 → ℕ × ℕ × ℕ := ![(1,2,12), (3,8,37), (5,19,43), (7,24,34), (13,17,37), (1,4,24), (3,9,33), (5,26,42), (7,25,40), (14,20,37), (1,6,18), (3,16,41), (5,27,41), (8,20,36), (14,21,38), (1,8,22), (3,17,32), (6,10,32), (8,21,39), (14,22,36), (1,10,16), (4,18,34), (6,11,51), (9,20,35), (14,23,39), (2,8,49), (4,19,40), (6,24,33), (9,21,32), (15,20,34), (2,9,52), (4,26,32), (6,25,43), (12,16,33), (15,21,33), (2,16,37), (4,27,35), (7,10,35), (12,17,34), (15,22,35), (2,17,45), (5,18,33), (7,11,48), (13,16,38), (15,23,32)]

def blk (j : Fin 45) : Finset ℕ :=
  match tri j with
  | (a, b, c) => {0, a, b, c, a ^^^ b, a ^^^ c, b ^^^ c, a ^^^ b ^^^ c}

def mask : Fin 15 → ℕ := ![2, 8, 10, 20, 22, 28, 30, 32, 34, 40, 42, 52, 54, 60, 62]

def focal : Fin 15 → ℕ := ![28, 18, 26, 9, 21, 15, 6, 1, 29, 19, 27, 8, 20, 14, 7]

def par6 (x : ℕ) : Bool :=
  x.testBit 0 ^^ x.testBit 1 ^^ x.testBit 2 ^^ x.testBit 3 ^^ x.testBit 4 ^^ x.testBit 5

def hyp (m : ℕ) : Finset ℕ := (Finset.range 64).filter (fun v => par6 (v &&& m) = false)

theorem blk_lt : ∀ j, ∀ n ∈ blk j, n < 64 := by decide +kernel
theorem blk_zero : ∀ j, 0 ∈ blk j := by decide +kernel
theorem blk_xor : ∀ j, ∀ n ∈ blk j, ∀ m ∈ blk j, n ^^^ m ∈ blk j := by decide +kernel
theorem blk_card : ∀ j, (blk j).card = 8 := by decide +kernel
theorem blk_inter : ∀ i j, i ≠ j → (blk i ∩ blk j).card ≤ 2 := by decide +kernel
theorem blk_points : ∀ n, n < 64 → n ≠ 0 →
    (Finset.univ.filter (fun j => n ∈ blk j)).card = 5 := by decide +kernel
theorem hyp_lt : ∀ k, ∀ n ∈ hyp (mask k), n < 64 := by decide +kernel
theorem hyp_zero : ∀ k, 0 ∈ hyp (mask k) := by decide +kernel
theorem hyp_xor : ∀ k, ∀ n ∈ hyp (mask k), ∀ m ∈ hyp (mask k), n ^^^ m ∈ hyp (mask k) := by
  decide +kernel
theorem hyp_card : ∀ k, (hyp (mask k)).card = 32 := by decide +kernel
theorem hyp_blocks : ∀ k, (Finset.univ.filter (fun j => blk j ⊆ hyp (mask k))).card = 5 := by
  decide +kernel
theorem hyp_focal : ∀ k j, blk j ⊆ hyp (mask k) → focal k ∈ blk j := by decide +kernel
theorem focal_lt : ∀ k, focal k < 64 ∧ focal k ≠ 0 := by decide +kernel
theorem hyp_inj : ∀ k k', hyp (mask k) = hyp (mask k') → k = k' := by decide +kernel


theorem pair_zero (f : ℕ) : 0 ∈ ({0, f} : Finset ℕ) := by simp

theorem pair_xor (f : ℕ) : ∀ n ∈ ({0, f} : Finset ℕ), ∀ m ∈ ({0, f} : Finset ℕ),
    n ^^^ m ∈ ({0, f} : Finset ℕ) := by
  intro n hn m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn hm ⊢
  rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;> simp

theorem point_gen (P : Submodule (ZMod 2) V6) (hP : Module.finrank (ZMod 2) P = 1) :
    ∃ x : V6, x ≠ 0 ∧ ∀ W : Submodule (ZMod 2) V6, P ≤ W ↔ x ∈ W := by
  obtain ⟨v, hv, hall⟩ := finrank_eq_one_iff'.mp hP
  refine ⟨v.1, fun h => hv (Subtype.ext h), fun W => ⟨fun h => h v.2, ?_⟩⟩
  intro h w hw
  obtain ⟨c, hc⟩ := hall ⟨w, hw⟩
  have h' := congrArg Subtype.val hc
  rw [Submodule.coe_smul] at h'
  rw [show w = c • (v : V6) from h'.symm]
  exact W.smul_mem c h


theorem main : 15 ≤ max_beta_flats := by
  classical
  let B : Fin 45 → Submodule (ZMod 2) V6 := fun j => subOf (blk j) (blk_zero j) (blk_xor j)
  let K := Finset.univ.image B
  have hBinj : Function.Injective B := by
    intro i j h
    by_contra hne
    have h1 := blk_inter i j hne
    have hsub : blk i ⊆ blk j := (le_subOf_iff (blk_lt i) (blk_lt j)).mp h.le
    rw [Finset.inter_eq_left.mpr hsub, blk_card] at h1
    omega
  have hmemK : ∀ b, b ∈ K ↔ ∃ j, B j = b := by
    intro b; simp [K]
  have hK : is_hyperplane_section K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hBinj]; simp
    · intro b hb
      obtain ⟨j, rfl⟩ := (hmemK b).mp hb
      apply finrank_of_natCard
      rw [card_subOf (blk_lt j), blk_card]; norm_num
    · intro L hL
      rw [Finset.card_le_one]
      intro b1 hb1 b2 hb2
      rw [Finset.mem_filter] at hb1 hb2
      obtain ⟨i, rfl⟩ := (hmemK _).mp hb1.1
      obtain ⟨j, rfl⟩ := (hmemK _).mp hb2.1
      by_contra hne
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      have hc := card_le_inter (blk_lt i) (blk_lt j) L hb1.2 hb2.2
      have hL4 : Nat.card L = 4 := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hL, Nat.card_zmod]; norm_num
      have h42 : (4 : ℕ) ≤ 2 := by
        calc (4 : ℕ) = Nat.card L := hL4.symm
          _ ≤ _ := hc
          _ ≤ 2 := blk_inter i j hij
      omega
    · intro P hP
      obtain ⟨x, hx0, hxW⟩ := point_gen P hP
      obtain ⟨n, hn, rfl⟩ := vec_surj x
      have hn0 : n ≠ 0 := by rintro rfl; exact hx0 vec_zero
      have hfil : K.filter (fun b => P ≤ b) =
          (Finset.univ.filter (fun j => n ∈ blk j)).image B := by
        ext b
        simp only [K, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hxW]
        constructor
        · rintro ⟨⟨j, rfl⟩, h⟩
          exact ⟨j, (mem_subOf (blk_lt j) hn).mp h, rfl⟩
        · rintro ⟨j, h, rfl⟩
          exact ⟨⟨j, rfl⟩, (mem_subOf (blk_lt j) hn).mpr h⟩
      rw [hfil, Finset.card_image_of_injective _ hBinj]
      exact blk_points n hn hn0
  let F : Fin 15 → Submodule (ZMod 2) V6 := fun k => subOf (hyp (mask k)) (hyp_zero k) (hyp_xor k)
  have hFinj : Function.Injective F := by
    intro k k' h
    apply hyp_inj
    exact Finset.Subset.antisymm ((le_subOf_iff (hyp_lt k) (hyp_lt k')).mp h.le)
      ((le_subOf_iff (hyp_lt k') (hyp_lt k)).mp h.ge)
  have hflat : ∀ k, is_beta_flat K (F k) := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · apply finrank_of_natCard
      rw [card_subOf (hyp_lt k), hyp_card]; norm_num
    · have hfil : K.filter (fun b => b ≤ F k) =
          (Finset.univ.filter (fun j => blk j ⊆ hyp (mask k))).image B := by
        ext b
        simp only [K, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, rfl⟩, h⟩
          exact ⟨j, (le_subOf_iff (blk_lt j) (hyp_lt k)).mp h, rfl⟩
        · rintro ⟨j, h, rfl⟩
          exact ⟨⟨j, rfl⟩, (le_subOf_iff (blk_lt j) (hyp_lt k)).mpr h⟩
      rw [hfil, Finset.card_image_of_injective _ hBinj]
      exact hyp_blocks k
    · have hpl : ∀ n ∈ ({0, focal k} : Finset ℕ), n < 64 := by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl
        · norm_num
        · exact (focal_lt k).1
      refine ⟨subOf {0, focal k} (pair_zero _) (pair_xor _), ?_, ?_⟩
      · apply finrank_of_natCard
        rw [card_subOf hpl, Finset.card_pair (focal_lt k).2.symm]; norm_num
      · intro b hb hbF
        obtain ⟨j, rfl⟩ := (hmemK b).mp hb
        have hsub := (le_subOf_iff (blk_lt j) (hyp_lt k)).mp hbF
        rw [le_subOf_iff hpl (blk_lt j)]
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl
        · exact blk_zero j
        · exact hyp_focal k j hsub
  have hcount : 15 ≤ beta_count K := by
    have hsub : Finset.univ.image F ⊆ beta_flats K := by
      intro f hf
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflat k⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hFinj] at this
    simpa [beta_count] using this
  have hKmem : K ∈ hyperplane_sections := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩
  exact hcount.trans (Finset.le_sup (f := beta_count) hKmem)

end Op2281Cert

theorem op_2281_fifteen_le_max_beta_flats : 15 ≤ max_beta_flats := by
  exact Op2281Cert.main
