import AFTD.Prelude
import AFTD.Kb.Tcs.PhiMax
import AFTD.Kb.Tcs.PhiFamily
import AFTD.Kb.Tcs.SunflowerBound
import AFTD.Kb.Tcs.IsMinimalPiCover
import AFTD.Kb.Tcs.IsSunflower

/-!
# phi_max_ge_disjoint_pair

Topic: combinatorics   Node: 8d55a358a391

Provenance: formalization of a published result. Source: scout/2612-27071-maximum-number-of-minimal-covers-of-a-family.md:204

For all integers k ≥ p, the supremum in ℕ phi_max k p p of minimal (p, p)-covers of k-uniform hypergraphs is at least (Nat.choose k p)^2.
-/

private theorem phi_max_ge_disjoint_pair_witness_edge {F : Finset (Finset ℕ)} {p : ℕ} {C : Finset ℕ} {x : ℕ}
    (hx : x ∈ C) (hmin : is_minimal_pi_cover F p p C) :
    ∃ e ∈ F, x ∈ e ∧ (C ∩ e).card = p := by
  obtain ⟨hCcard, hcover, hminimal⟩ := hmin
  have hssub : C.erase x ⊂ C := Finset.erase_ssubset hx
  obtain ⟨e, heF, hlt⟩ := hminimal (C.erase x) hssub
  have hcover_e : p ≤ (C ∩ e).card := hcover e heF
  have hxe : x ∈ e := by
    by_contra hxne
    have hinter_eq : C.erase x ∩ e = C ∩ e := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hyC⟩, hye⟩; exact ⟨hyC, hye⟩
      · rintro ⟨hyC, hye⟩
        refine ⟨⟨?_, hyC⟩, hye⟩
        intro hyx
        apply hxne
        rw [← hyx]
        exact hye
    rw [hinter_eq] at hlt
    exact Nat.not_lt.mpr hcover_e hlt
  have hinter_insert : C ∩ e = insert x (C.erase x ∩ e) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hyC, hye⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨⟨hyx, hyC⟩, hye⟩
    · rintro (rfl | ⟨⟨_, hyC⟩, hye⟩)
      · exact ⟨hx, hxe⟩
      · exact ⟨hyC, hye⟩
  have hxnot : x ∉ C.erase x ∩ e := by simp
  have hcard_succ : (C ∩ e).card = (C.erase x ∩ e).card + 1 := by
    rw [hinter_insert, Finset.card_insert_of_notMem hxnot]
  have hsucc : (C.erase x ∩ e).card + 1 ≤ p := Nat.succ_le_of_lt hlt
  have hle : (C ∩ e).card ≤ p := by
    rw [hcard_succ]
    exact hsucc
  exact ⟨e, heF, hxe, le_antisymm hle hcover_e⟩

private theorem phi_max_ge_disjoint_pair_petal_lemma {G : Finset (Finset ℕ)} {K : Finset ℕ}
    (hcard : 2 ≤ G.card) (hsun : IsSunflower G K) :
    ∃ B0 ∈ G, ∃ x ∈ B0, x ∉ K := by
  by_contra h
  simp only [not_exists, not_and] at h
  have hsubsing : G ⊆ {K} := by
    intro B hB
    simp only [Finset.mem_singleton]
    ext x
    constructor
    · intro hx
      by_contra hxK
      exact h B hB x hx hxK
    · intro hxK
      exact hsun.1 B hB hxK
  have hle := Finset.card_le_card hsubsing
  simp at hle
  omega

private theorem phi_max_ge_disjoint_pair_fiber_card_le
    (F : Finset (Finset ℕ)) (p k : ℕ) (hk : 1 ≤ k)
    (hFuni : ∀ e ∈ F, e.card = k)
    (Y A : Finset ℕ) (Cov : Finset (Finset ℕ))
    (hCovMin : ∀ C ∈ Cov, is_minimal_pi_cover F p p C)
    (hAY : ∀ C ∈ Cov, p ≤ (C ∩ Y).card) :
    ((Cov.filter (fun C => C ∩ Y = A)).image (fun C => C \ Y)).card
      ≤ p.factorial * k ^ p := by
  classical
  let Fib : Finset (Finset ℕ) := Cov.filter (fun C => C ∩ Y = A)
  let Bs : Finset (Finset ℕ) := Fib.image (fun C => C \ Y)
  change Bs.card ≤ p.factorial * k ^ p
  by_cases hfib : Fib.Nonempty
  · obtain ⟨Cbase, hCbase⟩ := hfib
    have hCbaseCov : Cbase ∈ Cov := (Finset.mem_filter.mp hCbase).1
    have hCbaseInt : Cbase ∩ Y = A := (Finset.mem_filter.mp hCbase).2
    have hCbaseMin := hCovMin Cbase hCbaseCov
    have hA_low : p ≤ A.card := by
      have := hAY Cbase hCbaseCov
      rwa [hCbaseInt] at this
    have hA_le : A.card ≤ p + p := by
      have hle0 : A.card ≤ Cbase.card := by
        rw [← hCbaseInt]
        exact Finset.card_le_card Finset.inter_subset_left
      rw [hCbaseMin.1] at hle0
      exact hle0
    let s := p + p - A.card
    have hBs_unif : ∀ B ∈ Bs, B.card = s := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨C, hCfib, rfl⟩
      have hCCov : C ∈ Cov := (Finset.mem_filter.mp hCfib).1
      have hCint : C ∩ Y = A := (Finset.mem_filter.mp hCfib).2
      have hCcard : C.card = p + p := (hCovMin C hCCov).1
      have hdisj : Disjoint (C ∩ Y) (C \ Y) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).2
      have hunion : (C ∩ Y) ∪ (C \ Y) = C := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          by_cases hzY : z ∈ Y
          · exact Or.inl ⟨hz, hzY⟩
          · exact Or.inr ⟨hz, hzY⟩
      have hcard_split : C.card = (C ∩ Y).card + (C \ Y).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hCint] at hcard_split
      have hdiff : (C \ Y).card = p + p - A.card := by omega
      simpa [s] using hdiff
    have hBs_free : ¬ ∃ G ⊆ Bs, G.card = k + 1 ∧ ∃ K, IsSunflower G K := by
      rintro ⟨G, hGBs, hGcard, K, hKsun⟩
      have hG2 : 2 ≤ G.card := by omega
      obtain ⟨B0, hB0G, x, hxB0, hxK⟩ := phi_max_ge_disjoint_pair_petal_lemma hG2 hKsun
      have hB0Bs : B0 ∈ Bs := hGBs hB0G
      rcases Finset.mem_image.mp hB0Bs with ⟨C0, hC0fib, hC0diff⟩
      have hC0Cov : C0 ∈ Cov := (Finset.mem_filter.mp hC0fib).1
      have hC0int : C0 ∩ Y = A := (Finset.mem_filter.mp hC0fib).2
      have hC0min := hCovMin C0 hC0Cov
      have hxC0 : x ∈ C0 := by
        have hx' : x ∈ C0 \ Y := by rw [hC0diff]; exact hxB0
        exact (Finset.mem_sdiff.mp hx').1
      obtain ⟨e, heF, hxe, hC0e_card⟩ :=
        phi_max_ge_disjoint_pair_witness_edge hxC0 hC0min
      have he_card : e.card = k := hFuni e heF
      have hC0_eq : C0 = A ∪ (C0 \ Y) := by
        ext y
        constructor
        · intro hy
          by_cases hyY : y ∈ Y
          · refine Finset.mem_union.mpr (Or.inl ?_)
            have hyint : y ∈ C0 ∩ Y := Finset.mem_inter.mpr ⟨hy, hyY⟩
            rwa [hC0int] at hyint
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyY⟩))
        · intro hy
          rcases Finset.mem_union.mp hy with hA | hP
          · have hyint : y ∈ C0 ∩ Y := by rw [hC0int]; exact hA
            exact (Finset.mem_inter.mp hyint).1
          · exact (Finset.mem_sdiff.mp hP).1
      have hC0_eqB0 : C0 = A ∪ B0 := by rw [hC0_eq, hC0diff]
      have hKsubB0 : K ⊆ B0 := hKsun.1 B0 hB0G
      have hCommon_subY : A ⊆ Y := by
        intro y hy
        have : y ∈ C0 ∩ Y := by rw [hC0int]; exact hy
        exact (Finset.mem_inter.mp this).2
      have hB0_noY : ∀ y ∈ B0, y ∉ Y := by
        intro y hy hyY
        have hy' : y ∈ C0 \ Y := by rw [hC0diff]; exact hy
        exact (Finset.mem_sdiff.mp hy').2 hyY
      have hex_petal : ∀ B' ∈ G.erase B0, ∃ y, y ∈ e ∧ y ∈ B' \ K := by
        intro B' hB'erase
        have hB'G : B' ∈ G := Finset.mem_of_mem_erase hB'erase
        have hne : B' ≠ B0 := (Finset.mem_erase.mp hB'erase).1
        have hB'Bs : B' ∈ Bs := hGBs hB'G
        rcases Finset.mem_image.mp hB'Bs with ⟨C', hC'fib, hC'diff⟩
        have hC'Cov : C' ∈ Cov := (Finset.mem_filter.mp hC'fib).1
        have hC'int : C' ∩ Y = A := (Finset.mem_filter.mp hC'fib).2
        have hC'min := hCovMin C' hC'Cov
        have hcover_e : p ≤ (C' ∩ e).card := hC'min.2.1 e heF
        have hKsubB' : K ⊆ B' := hKsun.1 B' hB'G
        have hC'_eq : C' = A ∪ B' := by
          ext y
          constructor
          · intro hy
            by_cases hyY : y ∈ Y
            · refine Finset.mem_union.mpr (Or.inl ?_)
              have hyint : y ∈ C' ∩ Y := Finset.mem_inter.mpr ⟨hy, hyY⟩
              rwa [hC'int] at hyint
            · have hmemdiff : y ∈ C' \ Y := Finset.mem_sdiff.mpr ⟨hy, hyY⟩
              rw [hC'diff] at hmemdiff
              exact Finset.mem_union.mpr (Or.inr hmemdiff)
          · intro hy
            rcases Finset.mem_union.mp hy with hA | hB'
            · have hyint : y ∈ C' ∩ Y := by rw [hC'int]; exact hA
              exact (Finset.mem_inter.mp hyint).1
            · have hB'C' : y ∈ C' \ Y := by rw [hC'diff]; exact hB'
              exact (Finset.mem_sdiff.mp hB'C').1
        have hB'_noY : ∀ y ∈ B', y ∉ Y := by
          intro y hy hyY
          have hy' : y ∈ C' \ Y := by rw [hC'diff]; exact hy
          exact (Finset.mem_sdiff.mp hy').2 hyY
        let Common := A ∪ K
        have hB0'_K : B0 ∩ B' = K :=
          hKsun.2 B0 hB0G B' hB'G (Ne.symm hne)
        have hC0_decomp : C0 = Common ∪ (B0 \ K) := by
          rw [hC0_eqB0]
          ext y
          simp only [Common, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (hA | hB0y)
            · exact Or.inl (Or.inl hA)
            · by_cases hyK : y ∈ K
              · exact Or.inl (Or.inr hyK)
              · exact Or.inr ⟨hB0y, hyK⟩
          · rintro ((hA | hK) | ⟨hB0y, _⟩)
            · exact Or.inl hA
            · exact Or.inr (hKsubB0 hK)
            · exact Or.inr hB0y
        have hC'_decomp : C' = Common ∪ (B' \ K) := by
          rw [hC'_eq]
          ext y
          simp only [Common, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (hA | hB'y)
            · exact Or.inl (Or.inl hA)
            · by_cases hyK : y ∈ K
              · exact Or.inl (Or.inr hyK)
              · exact Or.inr ⟨hB'y, hyK⟩
          · rintro ((hA | hK) | ⟨hB'y, _⟩)
            · exact Or.inl hA
            · exact Or.inr (hKsubB' hK)
            · exact Or.inr hB'y
        have hCommon_disj_P0 : Disjoint Common (B0 \ K) := by
          rw [Finset.disjoint_left]
          intro y hyCommon hyP0
          rcases Finset.mem_union.mp hyCommon with hA | hK
          · exact hB0_noY _ (Finset.mem_sdiff.mp hyP0).1 (hCommon_subY hA)
          · exact (Finset.mem_sdiff.mp hyP0).2 hK
        have hCommon_disj_P' : Disjoint Common (B' \ K) := by
          rw [Finset.disjoint_left]
          intro y hyCommon hyP'
          rcases Finset.mem_union.mp hyCommon with hA | hK
          · exact hB'_noY _ (Finset.mem_sdiff.mp hyP').1 (hCommon_subY hA)
          · exact (Finset.mem_sdiff.mp hyP').2 hK
        have hinter0 : C0 ∩ e = (Common ∩ e) ∪ ((B0 \ K) ∩ e) := by
          rw [hC0_decomp]
          ext y
          simp only [Finset.mem_inter, Finset.mem_union]
          tauto
        have hdisj_inter0 : Disjoint (Common ∩ e) ((B0 \ K) ∩ e) :=
          Disjoint.mono (Finset.inter_subset_left (s₁ := Common) (s₂ := e))
            (Finset.inter_subset_left (s₁ := B0 \ K) (s₂ := e)) hCommon_disj_P0
        have hcard0 : (C0 ∩ e).card = (Common ∩ e).card + ((B0 \ K) ∩ e).card := by
          rw [hinter0, Finset.card_union_of_disjoint hdisj_inter0]
        have hinter' : C' ∩ e = (Common ∩ e) ∪ ((B' \ K) ∩ e) := by
          rw [hC'_decomp]
          ext y
          simp only [Finset.mem_inter, Finset.mem_union]
          tauto
        have hdisj_inter' : Disjoint (Common ∩ e) ((B' \ K) ∩ e) :=
          Disjoint.mono (Finset.inter_subset_left (s₁ := Common) (s₂ := e))
            (Finset.inter_subset_left (s₁ := B' \ K) (s₂ := e)) hCommon_disj_P'
        have hcard' : (C' ∩ e).card = (Common ∩ e).card + ((B' \ K) ∩ e).card := by
          rw [hinter', Finset.card_union_of_disjoint hdisj_inter']
        have hx_petal0 : x ∈ (B0 \ K) ∩ e :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxB0, hxK⟩, hxe⟩
        have hpos0 : 0 < ((B0 \ K) ∩ e).card := Finset.card_pos.mpr ⟨x, hx_petal0⟩
        have hle_petals : ((B0 \ K) ∩ e).card ≤ ((B' \ K) ∩ e).card := by
          omega
        have hpos' : 0 < ((B' \ K) ∩ e).card := lt_of_lt_of_le hpos0 hle_petals
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos'
        exact ⟨y, (Finset.mem_inter.mp hy).2, (Finset.mem_inter.mp hy).1⟩
      let yfun : {B // B ∈ G.erase B0} → ℕ := fun B =>
        Classical.choose (hex_petal B.1 B.2)
      have hyfun_spec : ∀ B : {B // B ∈ G.erase B0},
          yfun B ∈ e ∧ yfun B ∈ B.1 \ K := by
        intro B
        exact Classical.choose_spec (hex_petal B.1 B.2)
      let Ys : Finset ℕ := (G.erase B0).attach.image yfun
      have hYs_card : Ys.card = (G.erase B0).card := by
        have hinj : Function.Injective (fun B : {B // B ∈ G.erase B0} => yfun B) := by
          intro B1 B2 hEq
          dsimp at hEq
          by_contra hne_sub
          have hmem1 : yfun B1 ∈ B1.1 := (Finset.mem_sdiff.mp (hyfun_spec B1).2).1
          have hmem2 : yfun B2 ∈ B2.1 := (Finset.mem_sdiff.mp (hyfun_spec B2).2).1
          have hne_sets : B1.1 ≠ B2.1 := by
            intro heq; apply hne_sub; exact Subtype.ext heq
          have hB1'G : B1.1 ∈ G := Finset.mem_of_mem_erase B1.2
          have hB2'G : B2.1 ∈ G := Finset.mem_of_mem_erase B2.2
          have hinter : B1.1 ∩ B2.1 = K := hKsun.2 _ hB1'G _ hB2'G hne_sets
          have hy_in_B2 : yfun B1 ∈ B2.1 := by
            rw [hEq]
            exact hmem2
          have hyK : yfun B1 ∈ K := by
            rw [← hinter]
            exact Finset.mem_inter.mpr ⟨hmem1, hy_in_B2⟩
          exact (Finset.mem_sdiff.mp (hyfun_spec B1).2).2 hyK
        have hcard_attach : Ys.card = (G.erase B0).attach.card :=
          Finset.card_image_of_injective (G.erase B0).attach hinj
        simpa [Finset.card_attach] using hcard_attach
      have hYs_sub_e : Ys ⊆ e := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨B, hB, rfl⟩
        exact (hyfun_spec B).1
      have hx_not_Ys : x ∉ Ys := by
        intro hxmem
        rcases Finset.mem_image.mp hxmem with ⟨B, hB, hEq⟩
        have hBne : B.1 ≠ B0 := (Finset.mem_erase.mp B.2).1
        have hB1G : B.1 ∈ G := Finset.mem_of_mem_erase B.2
        have hmem_B : yfun B ∈ B.1 \ K := (hyfun_spec B).2
        have hx_in_B : x ∈ B.1 := by
          rw [← hEq]
          exact (Finset.mem_sdiff.mp hmem_B).1
        have hinter : B.1 ∩ B0 = K := hKsun.2 _ hB1G _ hB0G hBne
        have hxK' : x ∈ K := by
          rw [← hinter]
          exact Finset.mem_inter.mpr ⟨hx_in_B, hxB0⟩
        exact hxK hxK'
      have hins_sub_e : insert x Ys ⊆ e := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyYs
        · exact hxe
        · exact hYs_sub_e hyYs
      have hcard_ins : (insert x Ys).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hx_not_Ys, hYs_card,
          Finset.card_erase_add_one hB0G, hGcard]
      have hle_card : (insert x Ys).card ≤ e.card := Finset.card_le_card hins_sub_e
      rw [hcard_ins, he_card] at hle_card
      omega
    have hbs_bound : Bs.card ≤ s.factorial * k ^ s := by
      by_contra h
      have hlt : s.factorial * k ^ s < Bs.card := Nat.lt_of_not_ge h
      have hlt' : s.factorial * (k + 1 - 1) ^ s < Bs.card := by simpa using hlt
      obtain ⟨G, hGBs, hGcard, K, hKsun⟩ :=
        sunflower_bound (r := s) (m := k + 1) (by omega) Bs hBs_unif hlt'
      exact hBs_free ⟨G, hGBs, hGcard, K, hKsun⟩
    have hs_le_p : s ≤ p := by
      dsimp [s]
      omega
    have hfac_le : s.factorial ≤ p.factorial := Nat.factorial_le hs_le_p
    have hpow_le : k ^ s ≤ k ^ p := Nat.pow_le_pow_right (by omega) hs_le_p
    exact le_trans hbs_bound (Nat.mul_le_mul hfac_le hpow_le)
  · have hFib_empty : Fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hfib
    have hBs_empty : Bs = ∅ := by simp [Bs, hFib_empty]
    rw [hBs_empty]
    simp

private theorem phi_max_ge_disjoint_pair_phi_family_le_bound
    (F : Finset (Finset ℕ)) (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k)
    (hFuni : ∀ e ∈ F, e.card = k) :
    phi_family F p p ≤ 2 ^ ((p + p) * k) * (p.factorial * k ^ p) := by
  classical
  let Cov0 : Finset (Finset ℕ) :=
    (F.biUnion id).powerset.filter (fun C => is_minimal_pi_cover F p p C)
  have hphi : phi_family F p p = Cov0.card := rfl
  rw [hphi]
  by_cases hne : Cov0.Nonempty
  · obtain ⟨C0, hC0⟩ := hne
    have hC0min : is_minimal_pi_cover F p p C0 := (Finset.mem_filter.mp hC0).2
    let w : (x : ℕ) → x ∈ C0 → Finset ℕ := fun x hx =>
      Classical.choose (phi_max_ge_disjoint_pair_witness_edge hx hC0min)
    have hw_mem : ∀ x hx, w x hx ∈ F := by
      intro x hx
      exact (Classical.choose_spec (phi_max_ge_disjoint_pair_witness_edge hx hC0min)).1
    have hw_sub_spec : ∀ x hx, x ∈ w x hx ∧ (C0 ∩ w x hx).card = p := by
      intro x hx
      exact (Classical.choose_spec (phi_max_ge_disjoint_pair_witness_edge hx hC0min)).2
    let Y : Finset ℕ := C0.attach.biUnion (fun z => w z.1 z.2)
    have hY_le : Y.card ≤ (p + p) * k := by
      have htmp := Finset.card_biUnion_le_card_mul C0.attach
        (fun z : {x // x ∈ C0} => w z.1 z.2) k (by
          intro z hz
          exact le_of_eq (hFuni _ (hw_mem z.1 z.2)))
      have hC0card : C0.card = p + p := hC0min.1
      simpa [Y, Finset.card_attach, hC0card] using htmp
    have hw_sub_Y : ∀ x hx, w x hx ⊆ Y := by
      intro x hx y hy
      simp only [Y, Finset.mem_biUnion]
      exact ⟨⟨x, hx⟩, Finset.mem_attach C0 ⟨x, hx⟩, hy⟩
    have hAY : ∀ C ∈ Cov0, p ≤ (C ∩ Y).card := by
      intro C hC
      have hCmin : is_minimal_pi_cover F p p C := (Finset.mem_filter.mp hC).2
      have hC0card_pos : 0 < C0.card := by
        rw [hC0min.1]
        omega
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hC0card_pos
      have hcover_w : p ≤ (C ∩ w x0 hx0).card := hCmin.2.1 _ (hw_mem x0 hx0)
      have hsubint : C ∩ w x0 hx0 ⊆ C ∩ Y := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzC, hzw⟩
        exact Finset.mem_inter.mpr ⟨hzC, hw_sub_Y x0 hx0 hzw⟩
      exact le_trans hcover_w (Finset.card_le_card hsubint)
    have hsum_eq : Cov0.card =
        ∑ A ∈ Y.powerset, (Cov0.filter (fun C => C ∩ Y = A)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro C hC
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    have hfiber_bound : ∀ A ∈ Y.powerset,
        (Cov0.filter (fun C => C ∩ Y = A)).card ≤ p.factorial * k ^ p := by
      intro A hA
      let FibA : Finset (Finset ℕ) := Cov0.filter (fun C => C ∩ Y = A)
      have himg_le := phi_max_ge_disjoint_pair_fiber_card_le F p k hk hFuni Y A Cov0
        (fun C hC => (Finset.mem_filter.mp hC).2) hAY
      have hfiber_le_img : FibA.card ≤ (FibA.image (fun C => C \ Y)).card := by
        have hinj : Set.InjOn (fun C : Finset ℕ => C \ Y) ↑FibA := by
          intro C1 hC1 C2 hC2 hEq
          dsimp at hEq
          have hC1int : C1 ∩ Y = A := (Finset.mem_filter.mp hC1).2
          have hC2int : C2 ∩ Y = A := (Finset.mem_filter.mp hC2).2
          have hunion1 : (C1 ∩ Y) ∪ (C1 \ Y) = C1 := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
            · intro hz
              by_cases hzY : z ∈ Y
              · exact Or.inl ⟨hz, hzY⟩
              · exact Or.inr ⟨hz, hzY⟩
          have hunion2 : (C2 ∩ Y) ∪ (C2 \ Y) = C2 := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
            · intro hz
              by_cases hzY : z ∈ Y
              · exact Or.inl ⟨hz, hzY⟩
              · exact Or.inr ⟨hz, hzY⟩
          calc
            C1 = (C1 ∩ Y) ∪ (C1 \ Y) := hunion1.symm
            _ = (C2 ∩ Y) ∪ (C2 \ Y) := by rw [hC1int, hC2int, hEq]
            _ = C2 := hunion2
        have hceq : (FibA.image (fun C => C \ Y)).card = FibA.card :=
          Finset.card_image_iff.mpr hinj
        exact le_of_eq hceq.symm
      exact le_trans hfiber_le_img himg_le
    calc
      Cov0.card = ∑ A ∈ Y.powerset, (Cov0.filter (fun C => C ∩ Y = A)).card := hsum_eq
      _ ≤ ∑ A ∈ Y.powerset, (p.factorial * k ^ p) := by
        exact Finset.sum_le_sum hfiber_bound
      _ = Y.powerset.card * (p.factorial * k ^ p) := by
        simp [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ Y.card * (p.factorial * k ^ p) := by
        rw [Finset.card_powerset]
      _ ≤ 2 ^ ((p + p) * k) * (p.factorial * k ^ p) := by
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hY_le)
  · have hCov0_empty : Cov0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hCov0_empty]
    simp

private theorem phi_max_ge_disjoint_pair_pair_phi_family (p k : ℕ) (A B : Finset ℕ)
    (hA : A.card = k) (hB : B.card = k) (hAB : Disjoint A B) :
    phi_family ({A, B} : Finset (Finset ℕ)) p p = (Nat.choose k p) ^ 2 := by
  classical
  let F : Finset (Finset ℕ) := {A, B}
  have hFmemA : A ∈ F := by simp [F]
  have hFmemB : B ∈ F := by simp [F]
  have hunion_F : F.biUnion id = A ∪ B := by
    ext x
    simp only [F, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id]
    constructor
    · rintro ⟨E, rfl | rfl, hx⟩ <;> simp [hx]
    · intro hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · exact ⟨A, Or.inl rfl, hxA⟩
      · exact ⟨B, Or.inr rfl, hxB⟩
  let Cov : Finset (Finset ℕ) :=
    (F.biUnion id).powerset.filter (fun C => is_minimal_pi_cover F p p C)
  have hphi : phi_family F p p = Cov.card := rfl
  rw [hphi]
  let Pairs : Finset (Finset ℕ × Finset ℕ) := (A.powersetCard p) ×ˢ (B.powersetCard p)
  let U : Finset ℕ × Finset ℕ → Finset ℕ := fun X => X.1 ∪ X.2
  have hCov_eq : Cov = Pairs.image U := by
    ext C
    constructor
    · intro hC
      simp only [Cov, Finset.mem_filter, Finset.mem_powerset] at hC
      obtain ⟨hCsub, hCmin⟩ := hC
      have hCsub_AB : C ⊆ A ∪ B := by rwa [← hunion_F]
      obtain ⟨hCcard, hcover, _⟩ := hCmin
      have hcovA : p ≤ (C ∩ A).card := hcover A hFmemA
      have hcovB : p ≤ (C ∩ B).card := hcover B hFmemB
      have hdisj_int : Disjoint (C ∩ A) (C ∩ B) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB
      have hCeq_union : C = (C ∩ A) ∪ (C ∩ B) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hCsub_AB hx) with hxA | hxB
          · exact Or.inl ⟨hx, hxA⟩
          · exact Or.inr ⟨hx, hxB⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hsum : (C ∩ A).card + (C ∩ B).card = p + p := by
        rw [← Finset.card_union_of_disjoint hdisj_int, ← hCeq_union, hCcard]
      have hAcard : (C ∩ A).card = p := by omega
      have hBcard : (C ∩ B).card = p := by omega
      refine Finset.mem_image.mpr ⟨(C ∩ A, C ∩ B), ?_, ?_⟩
      · simp only [Pairs, Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨⟨Finset.inter_subset_right, hAcard⟩, ⟨Finset.inter_subset_right, hBcard⟩⟩
      · exact hCeq_union.symm
    · intro hC
      rcases Finset.mem_image.mp hC with ⟨X, hX, hXeq⟩
      rcases X with ⟨X1, X2⟩
      simp only [Pairs, Finset.mem_product, Finset.mem_powersetCard] at hX
      obtain ⟨⟨hX1A, hX1card⟩, ⟨hX2B, hX2card⟩⟩ := hX
      subst hXeq
      change X1 ∪ X2 ∈ Cov
      have hdisj12 : Disjoint X1 X2 := Disjoint.mono hX1A hX2B hAB
      have hcard_union : (X1 ∪ X2).card = p + p := by
        rw [Finset.card_union_of_disjoint hdisj12, hX1card, hX2card]
      have hsub : X1 ∪ X2 ⊆ F.biUnion id := by
        rw [hunion_F]
        exact Finset.union_subset_union hX1A hX2B
      have hmin : is_minimal_pi_cover F p p (X1 ∪ X2) := by
        refine ⟨hcard_union, ?_, ?_⟩
        · intro e he
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with heA | heB
          · rw [heA]
            have hsubint : (X1 ∪ X2) ∩ A = X1 := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hx12, hxA⟩
                rcases hx12 with hx1 | hx2
                · exact hx1
                · exact False.elim (Finset.disjoint_left.mp hAB hxA (hX2B hx2))
              · intro hx1
                exact ⟨Or.inl hx1, hX1A hx1⟩
            rw [hsubint, hX1card]
          · rw [heB]
            have hsubint : (X1 ∪ X2) ∩ B = X2 := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hx12, hxB⟩
                rcases hx12 with hx1 | hx2
                · exact False.elim (Finset.disjoint_left.mp hAB (hX1A hx1) hxB)
                · exact hx2
              · intro hx2
                exact ⟨Or.inr hx2, hX2B hx2⟩
            rw [hsubint, hX2card]
        · intro C' hC'
          have hC'sub : C' ⊆ X1 ∪ X2 := hC'.1
          obtain ⟨x, hx, hxnot⟩ := Finset.exists_of_ssubset hC'
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · refine ⟨A, hFmemA, ?_⟩
            have hsub : C' ∩ A ⊆ X1 := by
              intro y hy
              rcases Finset.mem_inter.mp hy with ⟨hyC', hyA⟩
              rcases Finset.mem_union.mp (hC'sub hyC') with hy1 | hy2
              · exact hy1
              · exact False.elim (Finset.disjoint_left.mp hAB hyA (hX2B hy2))
            have hstrict : C' ∩ A ⊂ X1 := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨hsub, ?_⟩
              intro heq
              have hxmem : x ∈ C' ∩ A := by
                rw [heq]
                exact hx1
              exact hxnot (Finset.mem_inter.mp hxmem).1
            have hlt := Finset.card_lt_card hstrict
            rwa [hX1card] at hlt
          · refine ⟨B, hFmemB, ?_⟩
            have hsub : C' ∩ B ⊆ X2 := by
              intro y hy
              rcases Finset.mem_inter.mp hy with ⟨hyC', hyB⟩
              rcases Finset.mem_union.mp (hC'sub hyC') with hy1 | hy2
              · exact False.elim (Finset.disjoint_left.mp hAB (hX1A hy1) hyB)
              · exact hy2
            have hstrict : C' ∩ B ⊂ X2 := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨hsub, ?_⟩
              intro heq
              have hxmem : x ∈ C' ∩ B := by
                rw [heq]
                exact hx2
              exact hxnot (Finset.mem_inter.mp hxmem).1
            have hlt := Finset.card_lt_card hstrict
            rwa [hX2card] at hlt
      simp only [Cov, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hsub, hmin⟩
  rw [hCov_eq]
  have hinjOn : Set.InjOn U ↑Pairs := by
    intro X hX Y hY hXY
    rcases X with ⟨X1, X2⟩
    rcases Y with ⟨Y1, Y2⟩
    simp only [Pairs, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_coe] at hX hY
    obtain ⟨⟨hX1A, _⟩, ⟨hX2B, _⟩⟩ := hX
    obtain ⟨⟨hY1A, _⟩, ⟨hY2B, _⟩⟩ := hY
    change X1 ∪ X2 = Y1 ∪ Y2 at hXY
    have hXeq1 : X1 = Y1 := by
      ext x
      constructor
      · intro hx1
        have hmem_union : x ∈ Y1 ∪ Y2 := by
          rw [← hXY]
          exact Finset.mem_union.mpr (Or.inl hx1)
        rcases Finset.mem_union.mp hmem_union with hy1 | hy2
        · exact hy1
        · exact False.elim (Finset.disjoint_left.mp hAB (hX1A hx1) (hY2B hy2))
      · intro hy1
        have hmem_union : x ∈ X1 ∪ X2 := by
          rw [hXY]
          exact Finset.mem_union.mpr (Or.inl hy1)
        rcases Finset.mem_union.mp hmem_union with hx1 | hx2
        · exact hx1
        · exact False.elim (Finset.disjoint_left.mp hAB (hY1A hy1) (hX2B hx2))
    have hXeq2 : X2 = Y2 := by
      ext x
      constructor
      · intro hx2
        have hmem_union : x ∈ Y1 ∪ Y2 := by
          rw [← hXY]
          exact Finset.mem_union.mpr (Or.inr hx2)
        rcases Finset.mem_union.mp hmem_union with hy1 | hy2
        · exact False.elim (Finset.disjoint_left.mp hAB (hY1A hy1) (hX2B hx2))
        · exact hy2
      · intro hy2
        have hmem_union : x ∈ X1 ∪ X2 := by
          rw [hXY]
          exact Finset.mem_union.mpr (Or.inr hy2)
        rcases Finset.mem_union.mp hmem_union with hx1 | hx2
        · exact False.elim (Finset.disjoint_left.mp hAB (hX1A hx1) (hY2B hy2))
        · exact hx2
    exact Prod.ext hXeq1 hXeq2
  have hcardimg : (Pairs.image U).card = Pairs.card := Finset.card_image_iff.mpr hinjOn
  rw [hcardimg]
  simp only [Pairs, Finset.card_product, Finset.card_powersetCard, hA, hB]
  ring

private theorem phi_max_ge_disjoint_pair_phi_family_zero (F : Finset (Finset ℕ)) :
    phi_family F 0 0 = 1 := by
  classical
  let S : Finset (Finset ℕ) :=
    (F.biUnion id).powerset.filter (fun C => is_minimal_pi_cover F 0 0 C)
  have hphi : phi_family F 0 0 = S.card := rfl
  rw [hphi]
  have hS : S = {∅} := by
    ext C
    constructor
    · intro hC
      have hCmin : is_minimal_pi_cover F 0 0 C := (Finset.mem_filter.mp hC).2
      have hcard : C.card = 0 := by simpa using hCmin.1
      simp [Finset.card_eq_zero.mp hcard]
    · intro hC
      simp only [Finset.mem_singleton] at hC
      subst hC
      have hmin : is_minimal_pi_cover F 0 0 ∅ := by
        refine ⟨by simp, ?_, ?_⟩
        · intro e he
          simp
        · intro C' hC'
          obtain ⟨x, hx, _⟩ := Finset.exists_of_ssubset hC'
          exact (Finset.notMem_empty x hx).elim
      simp only [S, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset _, hmin⟩
  rw [hS]
  simp

/-- A pair of disjoint k-sets yields at least binom(k, p)^2 minimal (p, p)-covers. -/
theorem phi_max_ge_disjoint_pair (p k : ℕ) (hk : p ≤ k) : (Nat.choose k p) ^ 2 ≤ phi_max k p p := by
  classical
  let S : Set ℕ := { n | ∃ F : Finset (Finset ℕ),
    (∀ e ∈ F, e.card = k) ∧ phi_family F p p = n }
  have hbdd : ∃ N : ℕ, ∀ n ∈ S, n ≤ N := by
    by_cases hp0 : p = 0
    · refine ⟨1, ?_⟩
      intro n hn
      obtain ⟨F, hF, rfl⟩ := hn
      subst hp0
      exact le_of_eq (phi_max_ge_disjoint_pair_phi_family_zero F)
    · have hp1 : 1 ≤ p := by omega
      have hk1 : 1 ≤ k := by omega
      refine ⟨2 ^ ((p + p) * k) * (p.factorial * k ^ p), ?_⟩
      intro n hn
      obtain ⟨F, hF, rfl⟩ := hn
      exact phi_max_ge_disjoint_pair_phi_family_le_bound F p k hp1 hk1 hF
  have hmem : (Nat.choose k p) ^ 2 ∈ S := by
    by_cases hp0 : p = 0
    · subst p
      have hch : (Nat.choose k 0) ^ 2 = 1 := by simp
      refine ⟨∅, by simp, ?_⟩
      rw [phi_max_ge_disjoint_pair_phi_family_zero]
      exact hch.symm
    · let A : Finset ℕ := Finset.Ico 0 k
      let B : Finset ℕ := Finset.Ico k (2 * k)
      have hA : A.card = k := by simp [A]
      have hB : B.card = k := by
        simp [B]
        omega
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp [A] at hxA
        simp [B] at hxB
        omega
      refine ⟨{A, B}, ?_, ?_⟩
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hA
        · exact hB
      · exact phi_max_ge_disjoint_pair_pair_phi_family p k A B hA hB hAB
  change (Nat.choose k p) ^ 2 ≤ sSup S
  rw [Nat.sSup_def hbdd]
  exact (Nat.find_spec hbdd) ((Nat.choose k p) ^ 2) hmem
