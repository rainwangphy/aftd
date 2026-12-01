import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# matroid_hidden_three_color_bounded_exclusion_lower

Topic: algorithms   Node: ee759f116fa7

Provenance: helper lemma. Balanced supplied-anchor hidden-class restriction of OP-1998 (arXiv:2611.23624), extending the fixed two-row-exclusion obstruction.

For 3d rows colored with each of three colors exactly d times, consider q predetermined sets each of size at most r. Suppose that for every such coloring and every row x, some set contains x and another row of different color. Then r(r−1)q≥3d². With all three anchors and all rows except the chosen set in a raw query, this neighbor condition is necessary to distinguish a balanced positive assignment from every one-row deletion. Hence bounded-size exclusions alone need quadratically many fixed queries when r is constant.
-/

private lemma matroid_hidden_three_color_bounded_exclusion_lower_balanced_coloring_of_small_set
    (d : ℕ) (A : Finset (Fin (3*d))) (hA : A.card ≤ d) :
    ∃ g : Fin (3*d) → Fin 3,
      (∀ y ∈ A, g y = 0) ∧
      (∀ c : Fin 3, (Finset.univ.filter fun x => g x = c).card = d) := by
  classical
  let U := (Finset.univ : Finset (Fin (3*d))) \ A
  have hUcard : U.card = 3*d - A.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simp only [U]
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  have hdA : d - A.card ≤ U.card := by omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdA
  let C := A ∪ B
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have hxU := hBsub hxB
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxU
    exact hxU hxA
  have hCcard : C.card = d := by
    rw [Finset.card_union_of_disjoint hAB, hBcard]
    omega
  let V := (Finset.univ : Finset (Fin (3*d))) \ C
  have hVcard : V.card = 3*d - d := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    simp only [V]
    rw [Finset.card_univ, Fintype.card_fin, hCcard] at h
    omega
  have hdV : d ≤ V.card := by omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hdV
  refine ⟨fun y => if y ∈ C then 0 else if y ∈ D then 1 else 2, ?_, ?_⟩
  · intro y hy
    simp [C, hy]
  · intro c
    fin_cases c
    · change (Finset.univ.filter fun x => (if x ∈ C then (0:Fin 3) else if x ∈ D then 1 else 2) = 0).card = d
      have hres : (Finset.univ.filter fun x => (if x ∈ C then (0:Fin 3) else if x ∈ D then 1 else 2) = 0) = C := by
        ext x
        constructor
        · intro hx
          by_contra hxC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          by_cases hxD : x ∈ D
          · simp [hxC, hxD] at hx
          · simp [hxC, hxD] at hx
        · intro hxC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp [hxC]
      rw [hres, hCcard]
    · change (Finset.univ.filter fun x => (if x ∈ C then (0:Fin 3) else if x ∈ D then 1 else 2) = 1).card = d
      have hres : (Finset.univ.filter fun x => (if x ∈ C then (0:Fin 3) else if x ∈ D then 1 else 2) = 1) = D := by
        ext x
        constructor
        · intro hx
          by_contra hxD
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          by_cases hxC : x ∈ C
          · simp [hxC] at hx
          · simp [hxC, hxD] at hx
        · intro hxD
          have hxV : x ∈ V := hDsub hxD
          have hxC : x ∉ C := by
            simp only [V, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxV
            exact hxV
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp [hxC, hxD]
      rw [hres, hDcard]
    · change (Finset.univ.filter fun x => (if x ∈ C then (0:Fin 3) else if x ∈ D then 1 else 2) = 2).card = d
      have hres : (Finset.univ.filter fun x => (if x ∈ C then (0:Fin 3) else if x ∈ D then 1 else 2) = 2)
          = (Finset.univ : Finset (Fin (3*d))) \ (C ∪ D) := by
        ext x
        constructor
        · intro hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hxCD
          rcases (Finset.mem_union.mp hxCD) with hxC | hxD
          · simp [hxC] at hx
          · by_cases hxC : x ∈ C
            · simp [hxC] at hx
            · simp [hxC, hxD] at hx
        · intro hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
          have hxC : x ∉ C := fun h => hx (Finset.mem_union.mpr (Or.inl h))
          have hxD : x ∉ D := fun h => hx (Finset.mem_union.mpr (Or.inr h))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp [hxC, hxD]
      rw [hres]
      have hCDdisj : Disjoint C D := by
        rw [Finset.disjoint_left]
        intro x hxC hxD
        have hxV := hDsub hxD
        simp only [V, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxV
        exact hxV hxC
      have hCDcard : (C ∪ D).card = 2*d := by
        rw [Finset.card_union_of_disjoint hCDdisj, hCcard, hDcard]
        omega
      have hcompcard : ((Finset.univ : Finset (Fin (3*d))) \ (C ∪ D)).card = 3*d - (C ∪ D).card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C ∪ D))
        rw [Finset.card_univ, Fintype.card_fin] at h
        omega
      rw [hcompcard, hCDcard]
      omega

theorem matroid_hidden_three_color_bounded_exclusion_lower
    (d q r : ℕ) (S : Fin q → Finset (Fin (3*d)))
    (hsize : ∀ i, (S i).card ≤ r)
    (cover : ∀ g : Fin (3*d) → Fin 3,
      (∀ c : Fin 3, (Finset.univ.filter fun x => g x=c).card=d) →
      ∀ x : Fin (3*d), ∃ i : Fin q, x ∈ S i ∧ ∃ y ∈ S i, g y ≠ g x) :
    3*d*d ≤ r*(r-1)*q := by
  classical
  by_cases hd : d = 0
  · subst d
    simp
  obtain ⟨g0, -, hg0⟩ := matroid_hidden_three_color_bounded_exclusion_lower_balanced_coloring_of_small_set d ∅ (by simp)
  have hdeg : ∀ x : Fin (3*d), d ≤ (r-1) * (Finset.univ.filter (fun i : Fin q => x ∈ S i)).card := by
    intro x
    let I := Finset.univ.filter (fun i : Fin q => x ∈ S i)
    let U := I.biUnion S
    have hxI : I.Nonempty := by
      obtain ⟨i, hxi, y, hy, hne⟩ := cover g0 hg0 x
      exact ⟨i, by simp [I, hxi]⟩
    have hUbound : U.card ≤ 1 + (r-1) * I.card := by
      let J := I.biUnion (fun i => S i \ {x})
      have hUeq : U = insert x J := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_biUnion.mp hy with ⟨i, hi, hyS⟩
          by_cases hyx : y = x
          · exact Finset.mem_insert.mpr (Or.inl hyx)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, by simp [hyS, hyx]⟩))
        · intro hy
          rcases Finset.mem_insert.mp hy with rfl | hyJ
          · rcases hxI with ⟨i, hi⟩
            exact Finset.mem_biUnion.mpr ⟨i, hi, by
              simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact hi⟩
          · rcases Finset.mem_biUnion.mp hyJ with ⟨i, hi, hySdiff⟩
            exact Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_sdiff.mp hySdiff).1⟩
      calc
        U.card = (insert x J).card := by rw [hUeq]
        _ ≤ J.card + 1 := Finset.card_insert_le x J
        _ ≤ I.card * (r-1) + 1 := by
          have hJcard : J.card ≤ I.card * (r-1) := by
            calc
              J.card ≤ ∑ i ∈ I, (S i \ {x}).card := Finset.card_biUnion_le
              _ ≤ ∑ i ∈ I, (r-1) := by
                apply Finset.sum_le_sum
                intro i hi
                have hxi : x ∈ S i := by
                  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  exact hi
                have hcard : (S i \ {x}).card = (S i).card - 1 := by
                  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxi]
                rw [hcard]
                have := hsize i
                omega
              _ = I.card * (r-1) := by
                rw [Finset.sum_const]
                simp
          omega
        _ = 1 + (r-1) * I.card := by
          rw [Nat.mul_comm I.card (r-1)]
          omega
    have hdlt : d < U.card := by
      by_contra hnot
      have hUle : U.card ≤ d := Nat.le_of_not_gt hnot
      obtain ⟨g, hgA, hgbal⟩ := matroid_hidden_three_color_bounded_exclusion_lower_balanced_coloring_of_small_set d U hUle
      obtain ⟨i, hxi, y, hy, hne⟩ := cover g hgbal x
      have hiI : i ∈ I := by simp [I, hxi]
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨i, hiI, hxi⟩
      have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨i, hiI, hy⟩
      have hgx : g x = 0 := hgA x hxU
      have hgy : g y = 0 := hgA y hyU
      exact hne (by rw [hgx, hgy])
    have hsucc : d + 1 ≤ U.card := Nat.succ_le_of_lt hdlt
    have : d + 1 ≤ 1 + (r-1) * I.card := le_trans hsucc hUbound
    change d ≤ (r-1) * I.card
    omega
  have hsum1 : (∑ x : Fin (3*d), d) ≤ ∑ x : Fin (3*d), (r-1) * (Finset.univ.filter (fun i : Fin q => x ∈ S i)).card := by
    apply Finset.sum_le_sum
    intro x hx
    exact hdeg x
  have hleft : (∑ x : Fin (3*d), d) = 3*d*d := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  have hright : (∑ x : Fin (3*d), (r-1) * (Finset.univ.filter (fun i : Fin q => x ∈ S i)).card)
      = (r-1) * (∑ x : Fin (3*d), (Finset.univ.filter (fun i : Fin q => x ∈ S i)).card) := by
    rw [Finset.mul_sum]
  have hsumdeg_eq : (∑ x : Fin (3*d), (Finset.univ.filter (fun i : Fin q => x ∈ S i)).card)
      = ∑ i : Fin q, (S i).card := by
    calc
      (∑ x : Fin (3*d), (Finset.univ.filter (fun i : Fin q => x ∈ S i)).card)
          = ∑ x : Fin (3*d), ∑ i : Fin q, (if x ∈ S i then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.card_filter]
      _ = ∑ i : Fin q, ∑ x : Fin (3*d), (if x ∈ S i then 1 else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin q, (S i).card := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.card_filter]
            congr 1
            ext x
            simp
  have hsumdeg_le : (∑ i : Fin q, (S i).card) ≤ ∑ i : Fin q, r := by
    apply Finset.sum_le_sum
    intro i hi
    exact hsize i
  have hsumr : (∑ i : Fin q, r) = q*r := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  calc
    3*d*d = ∑ x : Fin (3*d), d := by rw [hleft]
    _ ≤ ∑ x : Fin (3*d), (r-1) * (Finset.univ.filter (fun i : Fin q => x ∈ S i)).card := hsum1
    _ = (r-1) * (∑ x : Fin (3*d), (Finset.univ.filter (fun i : Fin q => x ∈ S i)).card) := hright
    _ = (r-1) * (∑ i : Fin q, (S i).card) := by rw [hsumdeg_eq]
    _ ≤ (r-1) * (q*r) := by
      exact Nat.mul_le_mul_left (r-1) (le_trans hsumdeg_le hsumr.le)
    _ = r*(r-1)*q := by ring
