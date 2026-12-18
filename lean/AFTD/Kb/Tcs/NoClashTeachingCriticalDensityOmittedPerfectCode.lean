import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingOmittedCodeBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# no_clash_teaching_critical_density_omitted_perfect_code

Topic: learning   Node: e104624a346b

Provenance: original. Related work: arXiv:2612.23478

Let p ≥ 1, n = 2p + 1, and H ⊆ (X → Bool) satisfy (n + 1)|H| ≥ n · 2ⁿ where |X| = n. If each h ∈ H can be assigned a set T(h) of at most p coordinates such that distinct g, h ∈ H differ somewhere in T(g) ∪ T(h), then the omitted words form a perfect binary one-error-correcting code, meaning their closed radius-one Hamming balls partition the cube.
-/

/-- No-clash teaching at critical density forces the omitted words to partition the cube with radius-one Hamming balls. -/
theorem no_clash_teaching_critical_density_omitted_perfect_code
    {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2 * p + 1)
    (H : Set (X → Bool))
    (hd : (Fintype.card X + 1) * H.ncard ≥ Fintype.card X * 2 ^ (Fintype.card X))
    (T : (X → Bool) → Finset X)
    (ht : ∀ h ∈ H, (T h).card ≤ p)
    (hnclash : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) :
    ∀ w : X → Bool, ∃! c, c ∉ H ∧ hammingDist c w ≤ 1 := by
  let n := Fintype.card X
  let N := 2 ^ n
  let m := H.ncard
  let q := (Hᶜ).ncard
  obtain ⟨C, hCsub, hCdist, hineq, _hEq⟩ :=
    no_clash_teaching_omitted_code_bound H T p ht hnclash
  have hcard_fun : Fintype.card (X → Bool) = N := by
    dsimp [N, n]
    rw [Fintype.card_fun, Fintype.card_bool]
  have hmq : m + q = N := by
    dsimp [m, q, N, n]
    rw [Set.ncard_add_ncard_compl]
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
  have hn' : n = 2 * p + 1 := by simpa [n] using hn
  have hd' : (n + 1) * m ≥ n * N := by
    simpa [n, N, m] using hd
  have hineq' : n * N + 2 * q ≤ 2 * p * m + 2 * n * q + 2 * C.card := by
    simpa [n, N, m, q] using hineq
  have hsubset : (C : Set (X → Bool)) ⊆ Hᶜ := by
    intro x hx
    exact hCsub x hx
  have hC_le_q : C.card ≤ q := by
    have h := Set.ncard_le_ncard hsubset
    simpa [q, Set.ncard_coe_finset] using h
  have hq_bound : (n + 1) * q ≤ N := by
    nlinarith
  have hN_le : N ≤ 2 * p * q + 2 * C.card := by
    nlinarith
  have hc_eq_q : C.card = q := by
    nlinarith
  have hN_eq : N = (n + 1) * q := by
    nlinarith
  have hC_eq_compl : (C : Set (X → Bool)) = Hᶜ := by
    refine Set.Subset.antisymm hsubset ?_
    intro z hz
    by_contra hzC
    have hproper : (C : Set (X → Bool)) ⊂ Hᶜ :=
      (Set.ssubset_iff_of_subset hsubset).mpr ⟨z, hz, hzC⟩
    have hlt := Set.ncard_lt_ncard hproper
    have hlt' : C.card < q := by
      simpa [q, Set.ncard_coe_finset] using hlt
    omega
  have hflip_dist : ∀ (c : X → Bool) (x : X),
      hammingDist c (Function.update c x (!(c x))) = 1 := by
    intro c x
    simp [hammingDist, Function.update]
    rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    simp
    rintro rfl
    rfl
  have hflip_inj : ∀ c : X → Bool,
      Function.Injective (fun x : X => Function.update c x (!(c x))) := by
    intro c x y hxy
    by_contra hne
    have h := congrFun hxy x
    simp [Function.update, hne] at h
  let B : (X → Bool) → Finset (X → Bool) := fun c =>
    insert c ((Finset.univ : Finset X).image (fun x => Function.update c x (!(c x))))
  have hBcard : ∀ c : X → Bool, (B c).card = n + 1 := by
    intro c
    dsimp only [B]
    have hnin : c ∉ (Finset.univ : Finset X).image
        (fun x => Function.update c x (!(c x))) := by
      rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      have h := congrFun hx x
      simp [Function.update] at h
    rw [Finset.card_insert_of_notMem hnin]
    rw [Finset.card_image_of_injective]
    · simp [n]
    · exact hflip_inj c
  have hBdist : ∀ (c w : X → Bool), w ∈ B c → hammingDist c w ≤ 1 := by
    intro c w hw
    dsimp only [B] at hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · simp
    · rw [Finset.mem_image] at hw
      obtain ⟨x, -, rfl⟩ := hw
      exact le_of_eq (hflip_dist c x)
  have hdisj : (↑C : Set (X → Bool)).PairwiseDisjoint B := by
    intro c hc d hd hne
    change Disjoint (B c) (B d)
    rw [Finset.disjoint_left]
    intro w hwc hwd
    have hcw : hammingDist c w ≤ 1 := hBdist c w hwc
    have hdw : hammingDist d w ≤ 1 := hBdist d w hwd
    have hwd' : hammingDist w d ≤ 1 := by
      simpa [hammingDist_comm] using hdw
    have hcdle : hammingDist c d ≤ 2 := by
      calc hammingDist c d ≤ hammingDist c w + hammingDist w d :=
            hammingDist_triangle c w d
        _ ≤ 1 + 1 := add_le_add hcw hwd'
        _ = 2 := rfl
    have hc' : c ∈ C := by simpa using hc
    have hd'C : d ∈ C := by simpa using hd
    have hcdge : 3 ≤ hammingDist c d := hCdist c hc' d hd'C hne
    omega
  have hunion_card : (C.biUnion B).card = C.card * (n + 1) := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_const_nat (fun c _ => hBcard c)
  have hUnion_univ : C.biUnion B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hunion_card, hc_eq_q, hcard_fun]
    rw [Nat.mul_comm]
    exact hN_eq.symm
  intro w
  have hwUnion : w ∈ C.biUnion B := by
    rw [hUnion_univ]
    exact Finset.mem_univ w
  rw [Finset.mem_biUnion] at hwUnion
  obtain ⟨c, hcC, hwcB⟩ := hwUnion
  have hcNotH : c ∉ H := hCsub c hcC
  have hcw : hammingDist c w ≤ 1 := hBdist c w hwcB
  refine ⟨c, ⟨hcNotH, hcw⟩, ?_⟩
  intro d hd
  rcases hd with ⟨hdNotH, hdw⟩
  have hdC : d ∈ C := by
    have hmem : d ∈ Hᶜ := hdNotH
    rw [← hC_eq_compl] at hmem
    simpa using hmem
  by_contra hne
  have hwd' : hammingDist w d ≤ 1 := by
    simpa [hammingDist_comm] using hdw
  have hcdle : hammingDist c d ≤ 2 := by
    calc hammingDist c d ≤ hammingDist c w + hammingDist w d :=
          hammingDist_triangle c w d
      _ ≤ 1 + 1 := add_le_add hcw hwd'
      _ = 2 := rfl
  have hcdge : 3 ≤ hammingDist c d := hCdist c hcC d hdC (Ne.symm hne)
  omega
