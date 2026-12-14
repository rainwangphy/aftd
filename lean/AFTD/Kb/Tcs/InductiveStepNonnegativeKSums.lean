import AFTD.Prelude
import AFTD.Kb.Tcs.CardStarDisjointEqChoose

/-!
# inductive_step_nonnegative_k_sums

Topic: combinatorics   Node: 923350b3e11d

Provenance: helper lemma. arXiv:2612.08455 Proof of Proposition 6

For any natural numbers k and n such that 1 ≤ k and 5 * k < n, if every sequence x : Fin (n - k) → ℝ with nonnegative sum has at least Nat.choose (n - k - 1) (k - 1) subsets of cardinality k with nonnegative sum, then every sequence x : Fin n → ℝ with nonnegative sum has at least Nat.choose (n - 1) (k - 1) subsets of cardinality k with nonnegative sum.
-/

/-- If every sequence of length n - k with nonnegative sum has at least choose (n - k - 1) (k - 1) nonnegative k-sums, then every sequence of length n with nonnegative sum has at least choose (n - 1) (k - 1) nonnegative k-sums. -/
theorem inductive_step_nonnegative_k_sums
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 5 * k < n)
    (hind : ∀ (x : Fin (n - k) → ℝ), 0 ≤ ∑ i, x i →
      Nat.choose (n - k - 1) (k - 1) ≤
        (((Finset.univ : Finset (Fin (n - k))).powersetCard k).filter (fun A => 0 ≤ ∑ i ∈ A, x i)).card) :
    ∀ (x : Fin n → ℝ), 0 ≤ ∑ i, x i →
      Nat.choose (n - 1) (k - 1) ≤
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => 0 ≤ ∑ i ∈ A, x i)).card := by
  classical
  intro x hx
  have hn_pos : 0 < n := by omega
  let v : Fin n := ⟨0, hn_pos⟩
  let U : Finset (Fin n) := Finset.univ
  let AllK : Finset (Finset (Fin n)) := U.powersetCard k
  let Good : Finset (Finset (Fin n)) := AllK.filter (fun A => 0 ≤ ∑ i ∈ A, x i)
  let GoodStar : Finset (Finset (Fin n)) := Good.filter (fun A => v ∈ A)
  let GoodNotV : Finset (Finset (Fin n)) := Good.filter (fun A => v ∉ A)
  let BadStar : Finset (Finset (Fin n)) := AllK.filter (fun A => v ∈ A ∧ ∑ i ∈ A, x i < 0)
  let AllStar : Finset (Finset (Fin n)) := AllK.filter (fun A => v ∈ A)
  have hallstar : AllStar.card = Nat.choose (n - 1) (k - 1) := by
    let S : Finset (Fin n) := U.erase v
    have hS : S.card = n - 1 := by
      change (Finset.univ.erase v).card = n - 1
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hbij : AllStar.card = (S.powersetCard (k - 1)).card := by
      refine Finset.card_nbij (fun A : Finset (Fin n) => A.erase v) ?_ ?_ ?_
      · intro A hA
        change A ∈ AllStar at hA
        change A ∈ AllK.filter (fun A => v ∈ A) at hA
        rw [Finset.mem_filter] at hA
        obtain ⟨hAall, hvA⟩ := hA
        change A ∈ AllK at hAall
        change A ∈ U.powersetCard k at hAall
        rw [Finset.mem_powersetCard] at hAall
        obtain ⟨hAsub, hAcard⟩ := hAall
        change A.erase v ∈ S.powersetCard (k - 1)
        rw [Finset.mem_powersetCard]
        constructor
        · intro z hz
          rw [Finset.mem_erase] at hz
          obtain ⟨hzv, hzA⟩ := hz
          rw [Finset.mem_erase]
          exact ⟨hzv, hAsub hzA⟩
        · rw [Finset.card_erase_of_mem hvA, hAcard]
      · intro A hA A' hA' heq
        change A ∈ AllStar at hA
        change A' ∈ AllStar at hA'
        change A ∈ AllK.filter (fun A => v ∈ A) at hA
        change A' ∈ AllK.filter (fun A => v ∈ A) at hA'
        rw [Finset.mem_filter] at hA hA'
        have hvA : v ∈ A := hA.2
        have hvA' : v ∈ A' := hA'.2
        change A.erase v = A'.erase v at heq
        calc
          A = insert v (A.erase v) := (Finset.insert_erase hvA).symm
          _ = insert v (A'.erase v) := by rw [heq]
          _ = A' := Finset.insert_erase hvA'
      · intro C hC
        change C ∈ S.powersetCard (k - 1) at hC
        rw [Finset.mem_powersetCard] at hC
        obtain ⟨hCsub, hCcard⟩ := hC
        have hvS : v ∉ S := by
          change v ∉ U.erase v
          simp
        have hvC : v ∉ C := fun h => hvS (hCsub h)
        refine ⟨insert v C, ?_, ?_⟩
        · change insert v C ∈ AllStar
          change insert v C ∈ AllK.filter (fun A => v ∈ A)
          rw [Finset.mem_filter]
          constructor
          · change insert v C ∈ U.powersetCard k
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro z _; exact Finset.mem_univ z
            · rw [Finset.card_insert_of_notMem hvC, hCcard]
              omega
          · exact Finset.mem_insert_self v C
        · exact Finset.erase_insert hvC
    calc
      AllStar.card = (S.powersetCard (k - 1)).card := hbij
      _ = Nat.choose S.card (k - 1) := Finset.card_powersetCard (k - 1) S
      _ = Nat.choose (n - 1) (k - 1) := by rw [hS]
  have hpart_good : GoodStar.card + GoodNotV.card = Good.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Good) (p := fun A => v ∈ A)
    simpa [GoodStar, GoodNotV] using h
  have hpart_star : GoodStar.card + BadStar.card = AllStar.card := by
    have h0 := Finset.card_filter_add_card_filter_not (s := AllStar) (p := fun A => 0 ≤ ∑ i ∈ A, x i)
    have hleft : AllStar.filter (fun A => 0 ≤ ∑ i ∈ A, x i) = GoodStar := by
      simp only [AllStar, GoodStar, Good, AllK, Finset.filter_filter]
      apply Finset.filter_congr
      intro A hA
      constructor
      · intro h; exact ⟨h.2, h.1⟩
      · intro h; exact ⟨h.2, h.1⟩
    have hright : AllStar.filter (fun A => ¬ 0 ≤ ∑ i ∈ A, x i) = BadStar := by
      simp only [AllStar, BadStar, AllK, Finset.filter_filter]
      apply Finset.filter_congr
      intro A hA
      constructor
      · intro h; exact ⟨h.1, lt_of_not_ge h.2⟩
      · intro h; exact ⟨h.1, not_le.mpr h.2⟩
    rw [hleft, hright] at h0
    exact h0
  let c : ℕ := Nat.choose (n - k - 1) (k - 1)
  have hcpos : 0 < c := by
    apply Nat.choose_pos
    omega
  have hbad_le : BadStar.card ≤ GoodNotV.card := by
    have hm : ∀ A ∈ BadStar, c ≤ (GoodNotV.bipartiteAbove (fun A B : Finset (Fin n) => Disjoint A B) A).card := by
      intro A hA
      change A ∈ AllK.filter (fun A => v ∈ A ∧ ∑ i ∈ A, x i < 0) at hA
      rw [Finset.mem_filter] at hA
      obtain ⟨hAall, hvA, hAneg⟩ := hA
      change A ∈ AllK at hAall
      change A ∈ U.powersetCard k at hAall
      rw [Finset.mem_powersetCard] at hAall
      obtain ⟨hAsub, hAcard⟩ := hAall
      let C : Finset (Fin n) := U \ A
      have hCcard : C.card = n - k := by
        have h := Finset.card_sdiff_add_card_eq_card (s := A) (t := U) hAsub
        have hUcard : U.card = n := by simp [U]
        have hC : C.card + k = n := by
          simpa [C, hAcard, hUcard] using h
        exact Nat.eq_sub_of_add_eq hC
      have hsumC : 0 ≤ ∑ i ∈ C, x i := by
        have hs := Finset.sum_sdiff (s₁ := A) (s₂ := U) (f := x) hAsub
        have hUx : ∑ i ∈ U, x i = ∑ i, x i := by simp [U]
        rw [hUx] at hs
        linarith
      let e : ↥C ≃ Fin (n - k) := Finset.equivFinOfCardEq hCcard
      let f : Fin (n - k) ↪ Fin n := ⟨fun j => (e.symm j : Fin n), by
        intro a b hab
        apply e.symm.injective
        exact Subtype.ext hab⟩
      let y : Fin (n - k) → ℝ := fun j => x (f j)
      have hy : 0 ≤ ∑ j, y j := by
        have heq : ∑ j, y j = ∑ i ∈ C, x i := by
          change ∑ j, x ((e.symm j : ↥C) : Fin n) = ∑ i ∈ C, x i
          rw [← Finset.sum_coe_sort C (fun i => x i)]
          exact Equiv.sum_comp e.symm (fun i : ↥C => x (i : Fin n))
        rw [heq]
        exact hsumC
      let F : Finset (Finset (Fin (n - k))) :=
        ((Finset.univ : Finset (Fin (n - k))).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, y i)
      have hF : c ≤ F.card := hind y hy
      let N : Finset (Finset (Fin n)) :=
        GoodNotV.bipartiteAbove (fun A B : Finset (Fin n) => Disjoint A B) A
      have hFN : F.card ≤ N.card := by
        refine Finset.card_le_card_of_injOn (fun S : Finset (Fin (n - k)) => S.map f) ?_ ?_
        · intro S hS
          change S ∈ F at hS
          change S ∈ ((Finset.univ : Finset (Fin (n - k))).powersetCard k).filter
            (fun S => 0 ≤ ∑ i ∈ S, y i) at hS
          rw [Finset.mem_filter] at hS
          obtain ⟨hSpow, hSnonneg⟩ := hS
          rw [Finset.mem_powersetCard] at hSpow
          obtain ⟨hSsub, hScard⟩ := hSpow
          have hBsubsetC : S.map f ⊆ C := by
            intro z hz
            rw [Finset.mem_map] at hz
            obtain ⟨j, hjS, rfl⟩ := hz
            exact (e.symm j).2
          have hBcard : (S.map f).card = k := by
            rw [Finset.card_map, hScard]
          have hBsum : 0 ≤ ∑ i ∈ S.map f, x i := by
            rw [Finset.sum_map]
            simpa [y] using hSnonneg
          have hvnotB : v ∉ S.map f := by
            intro hv
            have hvC : v ∈ C := hBsubsetC hv
            exact (Finset.mem_sdiff.mp hvC).2 hvA
          have hBall : S.map f ∈ AllK := by
            change S.map f ∈ U.powersetCard k
            rw [Finset.mem_powersetCard]
            exact ⟨fun z _ => Finset.mem_univ z, hBcard⟩
          have hBGood : S.map f ∈ Good := by
            change S.map f ∈ AllK.filter (fun B => 0 ≤ ∑ i ∈ B, x i)
            exact Finset.mem_filter.mpr ⟨hBall, hBsum⟩
          have hBNV : S.map f ∈ GoodNotV := by
            change S.map f ∈ Good.filter (fun B => v ∉ B)
            exact Finset.mem_filter.mpr ⟨hBGood, hvnotB⟩
          have hdisj : Disjoint A (S.map f) := by
            rw [Finset.disjoint_left]
            intro z hzA hzB
            exact (Finset.mem_sdiff.mp (hBsubsetC hzB)).2 hzA
          change S.map f ∈ N
          rw [show N = GoodNotV.bipartiteAbove (fun A B : Finset (Fin n) => Disjoint A B) A from rfl]
          rw [Finset.mem_bipartiteAbove]
          exact ⟨hBNV, hdisj⟩
        · intro S1 hS1 S2 hS2 heq
          exact Finset.map_inj.mp heq
      exact le_trans hF hFN
    have hn_bound : ∀ B ∈ GoodNotV, (BadStar.bipartiteBelow (fun A B : Finset (Fin n) => Disjoint A B) B).card ≤ c := by
      intro B hB
      change B ∈ Good.filter (fun B => v ∉ B) at hB
      rw [Finset.mem_filter] at hB
      obtain ⟨hBGood, hvB⟩ := hB
      change B ∈ AllK.filter (fun B => 0 ≤ ∑ i ∈ B, x i) at hBGood
      rw [Finset.mem_filter] at hBGood
      obtain ⟨hBall, hBnonneg⟩ := hBGood
      change B ∈ AllK at hBall
      change B ∈ U.powersetCard k at hBall
      rw [Finset.mem_powersetCard] at hBall
      obtain ⟨hBsub, hBcard⟩ := hBall
      let T : Finset (Finset (Fin n)) :=
        ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun A => v ∈ A ∧ Disjoint A B)
      have hTcard : T.card = c := by
        change (((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun A => v ∈ A ∧ Disjoint A B)).card = Nat.choose (n - k - 1) (k - 1)
        exact card_star_disjoint_eq_choose n k hk v B hBcard hvB
      have hsub : BadStar.bipartiteBelow (fun A B : Finset (Fin n) => Disjoint A B) B ⊆ T := by
        intro A hA
        rw [Finset.mem_bipartiteBelow] at hA
        obtain ⟨hAbad, hdisj⟩ := hA
        change A ∈ AllK.filter (fun A => v ∈ A ∧ ∑ i ∈ A, x i < 0) at hAbad
        rw [Finset.mem_filter] at hAbad
        obtain ⟨hAall, hvA, hAneg⟩ := hAbad
        change A ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun A => v ∈ A ∧ Disjoint A B)
        rw [Finset.mem_filter]
        exact ⟨hAall, hvA, hdisj⟩
      exact le_trans (Finset.card_le_card hsub) hTcard.le
    have hdc := Finset.card_nsmul_le_card_nsmul
      (r := fun A B : Finset (Fin n) => Disjoint A B)
      (s := BadStar) (t := GoodNotV) (m := c) (n := c) hm hn_bound
    have hdc' : BadStar.card * c ≤ GoodNotV.card * c := by
      simpa [nsmul_eq_mul] using hdc
    exact Nat.le_of_mul_le_mul_right hdc' hcpos
  have hfinal : Nat.choose (n - 1) (k - 1) ≤ Good.card := by
    calc
      Nat.choose (n - 1) (k - 1) = AllStar.card := hallstar.symm
      _ = GoodStar.card + BadStar.card := hpart_star.symm
      _ ≤ GoodStar.card + GoodNotV.card := Nat.add_le_add_left hbad_le GoodStar.card
      _ = Good.card := hpart_good
  exact hfinal
