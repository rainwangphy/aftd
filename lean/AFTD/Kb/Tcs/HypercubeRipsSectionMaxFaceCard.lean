import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeRipsSection
import AFTD.Kb.Tcs.CubeRipsFaces

/-!
# hypercube_rips_section_max_face_card

Topic: combinatorics   Node: 369267b59b85

Provenance: original. Related work: knowledgebase (OP-4251)

For any natural numbers n and r with 1 ≤ r, if S is a section of the Boolean n-cube at scale r, then any face F in the Vietoris–Rips complex of the hypercube at scale r that is a subset of S has cardinality at most 2^r.
-/

private def hypercube_rips_section_max_face_card_toggle {n : ℕ} (I : Finset (Fin n))
    (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j ∈ I then !(x j) else x j

private lemma hypercube_rips_section_max_face_card_toggle_involutive {n : ℕ}
    (I : Finset (Fin n)) (x : Fin n → Bool) :
    hypercube_rips_section_max_face_card_toggle I
      (hypercube_rips_section_max_face_card_toggle I x) = x := by
  ext j
  by_cases h : j ∈ I <;>
    simp [hypercube_rips_section_max_face_card_toggle, h]

private lemma hypercube_rips_section_max_face_card_toggle_injective {n : ℕ}
    (I : Finset (Fin n)) :
    Function.Injective (hypercube_rips_section_max_face_card_toggle I) := by
  intro x y h
  calc
    x = hypercube_rips_section_max_face_card_toggle I
          (hypercube_rips_section_max_face_card_toggle I x) :=
        (hypercube_rips_section_max_face_card_toggle_involutive I x).symm
    _ = hypercube_rips_section_max_face_card_toggle I
          (hypercube_rips_section_max_face_card_toggle I y) := by rw [h]
    _ = y := hypercube_rips_section_max_face_card_toggle_involutive I y

private lemma hypercube_rips_section_max_face_card_hammingDist_toggle {n : ℕ}
    (I : Finset (Fin n)) (x : Fin n → Bool) :
    hammingDist x (hypercube_rips_section_max_face_card_toggle I x) = I.card := by
  simp only [hammingDist, hypercube_rips_section_max_face_card_toggle]
  congr 1
  ext j
  by_cases h : j ∈ I <;> simp [h]

private lemma hypercube_rips_section_max_face_card_two_mul_card_le {n r : ℕ}
    (I : Finset (Fin n)) (S F : Finset (Fin n → Bool))
    (hIr : r < I.card)
    (hFS : F ⊆ S)
    (hpair : ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r)
    (hmaps : ∀ x ∈ S, hypercube_rips_section_max_face_card_toggle I x ∈ S) :
    2 * F.card ≤ S.card := by
  classical
  let T := hypercube_rips_section_max_face_card_toggle I
  have hinj : Function.Injective T :=
    hypercube_rips_section_max_face_card_toggle_injective I
  have hcard_image : (F.image T).card = F.card :=
    Finset.card_image_of_injective F hinj
  have hdisj : Disjoint F (F.image T) := by
    rw [Finset.disjoint_left]
    intro a haF haImg
    rcases Finset.mem_image.mp haImg with ⟨b, hbF, hba⟩
    have hle : hammingDist b a ≤ r := hpair b hbF a haF
    have hgt : r < hammingDist b a := by
      rw [← hba]
      rw [hypercube_rips_section_max_face_card_hammingDist_toggle]
      exact hIr
    omega
  have hunion_subset : F ∪ F.image T ⊆ S := by
    intro y hy
    rcases Finset.mem_union.mp hy with hyF | hyImg
    · exact hFS hyF
    · rcases Finset.mem_image.mp hyImg with ⟨x, hxF, rfl⟩
      exact hmaps x (hFS hxF)
  have hunion_card : (F ∪ F.image T).card ≤ S.card :=
    Finset.card_le_card hunion_subset
  have hunion_eq : (F ∪ F.image T).card = F.card + (F.image T).card :=
    Finset.card_union_of_disjoint hdisj
  rw [hunion_eq, hcard_image] at hunion_card
  omega

private lemma hypercube_rips_section_max_face_card_subcube_card_le {n : ℕ}
    (I : Finset (Fin n)) (v : Fin n → Bool) (S : Finset (Fin n → Bool))
    (hSdef : S = Finset.univ.filter (fun x => ∀ j, j ∉ I → x j = v j)) :
    S.card ≤ 2 ^ I.card := by
  classical
  have hmem : ∀ x ∈ S, ∀ j, j ∉ I → x j = v j := by
    intro x hx
    rw [hSdef] at hx
    simpa using hx
  let f : (Fin n → Bool) → (I → Bool) := fun x j => x j.1
  have hmaps : Set.MapsTo f ↑S ↑(Finset.univ : Finset (I → Bool)) := by
    intro x hx
    simp
  have hinj : Set.InjOn f ↑S := by
    intro x hx y hy hxy
    change x ∈ S at hx
    change y ∈ S at hy
    ext j
    by_cases hj : j ∈ I
    · have hval := congrFun hxy ⟨j, hj⟩
      simpa [f] using hval
    · rw [hmem x hx j hj, hmem y hy j hj]
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  calc
    S.card ≤ (Finset.univ : Finset (I → Bool)).card := hcard
    _ = Fintype.card (I → Bool) := by simp
    _ = 2 ^ I.card := by simp

private lemma hypercube_rips_section_max_face_card_parity_bit_eq {k : ℕ} {a b : Bool}
    (h : decide (Even (k + (if a then 1 else 0))) =
      decide (Even (k + (if b then 1 else 0)))) : a = b := by
  cases a <;> cases b <;> simp_all
  · rw [Nat.even_add_one] at h
    tauto
  · rw [Nat.even_add_one] at h
    tauto

private lemma hypercube_rips_section_max_face_card_count_erase {n : ℕ}
    (I : Finset (Fin n)) (i0 : Fin n) (hi0 : i0 ∈ I) (x : Fin n → Bool) :
    (I.filter (fun j => x j)).card =
      ((I.erase i0).filter (fun j => x j)).card + (if x i0 then 1 else 0) := by
  rw [← Finset.insert_erase hi0]
  rw [Finset.filter_insert]
  by_cases h : x i0 <;> simp [h, Finset.card_insert_of_notMem]

private lemma hypercube_rips_section_max_face_card_restrict_inj {n : ℕ}
    (I : Finset (Fin n)) (v : Fin n → Bool) (p : Bool)
    (i0 : Fin n) (hi0 : i0 ∈ I) (S : Finset (Fin n → Bool))
    (hSdef : S = Finset.univ.filter (fun x =>
      (∀ j, j ∉ I → x j = v j) ∧
      decide (Even (I.filter (fun j => x j)).card) = p)) :
    Set.InjOn (fun x : Fin n → Bool => fun j : I.erase i0 => x j.1) ↑S := by
  classical
  intro x hx y hy hxy
  change x ∈ S at hx
  change y ∈ S at hy
  rw [hSdef] at hx hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  ext j
  by_cases hjI : j ∈ I
  · by_cases hji : j = i0
    · subst j
      have hval : ∀ k (hk : k ∈ I.erase i0), x k = y k := by
        intro k hk
        exact congrFun hxy ⟨k, hk⟩
      have hfilt : (I.erase i0).filter (fun k => x k) =
          (I.erase i0).filter (fun k => y k) := by
        apply Finset.filter_congr
        intro k hk
        rw [hval k hk]
      have hcountx := hypercube_rips_section_max_face_card_count_erase I i0 hi0 x
      have hcounty := hypercube_rips_section_max_face_card_count_erase I i0 hi0 y
      have hparx : decide (Even (((I.erase i0).filter (fun k => x k)).card +
          (if x i0 then 1 else 0))) = p := by
        rw [← hcountx]
        exact hx.2
      have hparyY : decide (Even (((I.erase i0).filter (fun k => y k)).card +
          (if y i0 then 1 else 0))) = p := by
        rw [← hcounty]
        exact hy.2
      have hcardfilt : ((I.erase i0).filter (fun k => y k)).card =
          ((I.erase i0).filter (fun k => x k)).card := by
        rw [hfilt]
      have hpary : decide (Even (((I.erase i0).filter (fun k => x k)).card +
          (if y i0 then 1 else 0))) = p := by
        rw [hcardfilt] at hparyY
        exact hparyY
      exact hypercube_rips_section_max_face_card_parity_bit_eq (hparx.trans hpary.symm)
    · have hj' : j ∈ I.erase i0 := Finset.mem_erase.mpr ⟨hji, hjI⟩
      exact congrFun hxy ⟨j, hj'⟩
  · rw [hx.1 j hjI, hy.1 j hjI]

private lemma hypercube_rips_section_max_face_card_parity_card_le {n : ℕ}
    (I : Finset (Fin n)) (v : Fin n → Bool) (p : Bool)
    (i0 : Fin n) (hi0 : i0 ∈ I) (S : Finset (Fin n → Bool))
    (hSdef : S = Finset.univ.filter (fun x =>
      (∀ j, j ∉ I → x j = v j) ∧
      decide (Even (I.filter (fun j => x j)).card) = p)) :
    S.card ≤ 2 ^ (I.erase i0).card := by
  classical
  let f : (Fin n → Bool) → (I.erase i0 → Bool) := fun x j => x j.1
  have hmaps : Set.MapsTo f ↑S ↑(Finset.univ : Finset (I.erase i0 → Bool)) := by
    intro x hx
    simp
  have hinj : Set.InjOn f ↑S :=
    hypercube_rips_section_max_face_card_restrict_inj I v p i0 hi0 S hSdef
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  calc
    S.card ≤ (Finset.univ : Finset (I.erase i0 → Bool)).card := hcard
    _ = Fintype.card (I.erase i0 → Bool) := by simp
    _ = 2 ^ (I.erase i0).card := by
      rw [Fintype.card_fun, Fintype.card_coe]
      simp

private lemma hypercube_rips_section_max_face_card_toggle_parity_iff {n : ℕ}
    (I : Finset (Fin n)) (x : Fin n → Bool) (hIeven : Even I.card) :
    Even ((I.filter (fun j => hypercube_rips_section_max_face_card_toggle I x j)).card) ↔
      Even ((I.filter (fun j => x j)).card) := by
  classical
  let k := (I.filter (fun j => x j)).card
  let l := (I.filter (fun j => ¬ (x j))).card
  have hsum : l + k = I.card := by
    have h := Finset.card_filter_add_card_filter_not (s := I) (p := fun j => x j)
    omega
  have htf : I.filter (fun j => hypercube_rips_section_max_face_card_toggle I x j) =
      I.filter (fun j => ¬ (x j)) := by
    apply Finset.filter_congr
    intro j hj
    by_cases hxj : x j <;>
      simp [hypercube_rips_section_max_face_card_toggle, hxj, hj]
  have hm : Even (l + k) := by
    rw [hsum]
    exact hIeven
  have hiff : Even l ↔ Even k := Nat.even_add.mp hm
  rw [htf]
  exact hiff

/-- Every face of the Vietoris-Rips complex supported on a section has size at most 2^r. -/
theorem hypercube_rips_section_max_face_card (n r : ℕ) (hr : 1 ≤ r) (S : Finset (Fin n → Bool))
    (hS : is_hypercube_rips_section n r S) (F : Finset (Fin n → Bool))
    (hF : F ∈ cube_rips_faces n r) (hFS : F ⊆ S) :
    F.card ≤ 2 ^ r := by
  classical
  have hpair : ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r := by
    simpa [cube_rips_faces] using hF
  rcases hS with ⟨I, v, hIcard, hSdef⟩ | ⟨hrEven, I, v, p, hIcard, hSdef⟩
  · have hIr : r < I.card := by rw [hIcard]; omega
    have hmaps : ∀ x ∈ S, hypercube_rips_section_max_face_card_toggle I x ∈ S := by
      intro x hx
      rw [hSdef] at hx ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro j hj
      simp [hypercube_rips_section_max_face_card_toggle, hj, hx j hj]
    have h2 : 2 * F.card ≤ S.card :=
      hypercube_rips_section_max_face_card_two_mul_card_le I S F hIr hFS hpair hmaps
    have hSle : S.card ≤ 2 ^ (r + 1) := by
      have h := hypercube_rips_section_max_face_card_subcube_card_le I v S hSdef
      simpa [hIcard] using h
    have h2le : 2 * F.card ≤ 2 ^ (r + 1) := h2.trans hSle
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2] at h2le
    exact Nat.le_of_mul_le_mul_left h2le (by norm_num)
  · have hIr : r < I.card := by rw [hIcard]; omega
    have hIeven : Even I.card := by
      rw [hIcard]
      exact hrEven.add even_two
    have hmapsparity : ∀ x ∈ S,
        hypercube_rips_section_max_face_card_toggle I x ∈ S := by
      intro x hx
      rw [hSdef] at hx ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      constructor
      · intro j hj
        simpa [hypercube_rips_section_max_face_card_toggle, hj] using hx.1 j hj
      · have hiff :=
          hypercube_rips_section_max_face_card_toggle_parity_iff I x hIeven
        have hdec :
            decide (Even ((I.filter (fun j =>
              hypercube_rips_section_max_face_card_toggle I x j)).card)) =
              decide (Even ((I.filter (fun j => x j)).card)) := by
          by_cases h : Even ((I.filter (fun j => x j)).card)
          · have hn : Even ((I.filter (fun j =>
                hypercube_rips_section_max_face_card_toggle I x j)).card) :=
              hiff.mpr h
            simp [h, hn]
          · have hn : ¬ Even ((I.filter (fun j =>
                hypercube_rips_section_max_face_card_toggle I x j)).card) :=
              fun hn => h (hiff.mp hn)
            simp [h, hn]
        rw [hdec]
        exact hx.2
    have h2 : 2 * F.card ≤ S.card :=
      hypercube_rips_section_max_face_card_two_mul_card_le I S F hIr hFS hpair hmapsparity
    have hpos : 0 < I.card := by omega
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos
    have herasecard : (I.erase i0).card = r + 1 := by
      rw [Finset.card_erase_of_mem hi0, hIcard]
      omega
    have hSle : S.card ≤ 2 ^ (r + 1) := by
      have h := hypercube_rips_section_max_face_card_parity_card_le I v p i0 hi0 S hSdef
      simpa [herasecard] using h
    have h2le : 2 * F.card ≤ 2 ^ (r + 1) := h2.trans hSle
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2] at h2le
    exact Nat.le_of_mul_le_mul_left h2le (by norm_num)
