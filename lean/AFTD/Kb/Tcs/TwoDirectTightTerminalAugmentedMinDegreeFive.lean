import AFTD.Prelude

/-!
# two_direct_tight_terminal_augmented_min_degree_five

Topic: graphs   Node: ad64b6d5189c

Provenance: helper lemma.

In a tight terminal two-direct-edge system with at least three centers, every center has augmented degree at least five after private leaves are removed, counting each direct edge twice.
-/

theorem two_direct_tight_terminal_augmented_min_degree_five {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (many : 3 ≤ C.card) (terminal : ∀ S ⊆ C, 2 ≤ S.card → 3 * (∑ i ∈ S, (N i).card) + 7 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 7 * (if c ∈ S ∧ d ∈ S then 1 else 0) < 3 * (S.biUnion N).card + 15 * (S.card - 1)) (tight : 3 * (∑ i ∈ C, (N i).card) + 14 + 1 = 3 * (C.biUnion N).card + 15 * (C.card - 1)) (v : H) (vc : v ∈ C) : 5 ≤ ((N v).filter (fun l => 2 ≤ (C.filter (fun i => l ∈ N i)).card)).card + 2 * (if v = a ∨ v = b then 1 else 0) + 2 * (if v = c ∨ v = d then 1 else 0) := by
  classical
  let S := C.erase v
  let U := S.biUnion N
  let sS := ∑ i ∈ S, (N i).card
  let sC := ∑ i ∈ C, (N i).card
  let uS := U.card
  let uC := (C.biUnion N).card
  let nv := (N v).card
  let m := ((N v).filter (fun l => 2 ≤ (C.filter (fun i => l ∈ N i)).card)).card
  let t1 : Nat := if v = a ∨ v = b then 1 else 0
  let t2 : Nat := if v = c ∨ v = d then 1 else 0
  let e1 : Nat := if a ∈ S ∧ b ∈ S then 1 else 0
  let e2 : Nat := if c ∈ S ∧ d ∈ S then 1 else 0
  have hSsub : S ⊆ C := Finset.erase_subset v C
  have hvS : v ∉ S := by simp [S]
  have hScard : S.card + 1 = C.card := Finset.card_erase_add_one vc
  have hS2 : 2 ≤ S.card := by omega
  have hterm0 := terminal S hSsub hS2
  have hterm : 3 * sS + 7 * e1 + 7 * e2 < 3 * uS + 15 * (S.card - 1) := by
    simpa [sS, uS, U, e1, e2] using hterm0
  have hCeq : insert v S = C := Finset.insert_erase vc
  have hsumC : sC = nv + sS := by
    dsimp [sC, nv, sS]
    calc
      (∑ i ∈ C, (N i).card) = ∑ i ∈ insert v S, (N i).card := by rw [← hCeq]
      _ = (N v).card + ∑ i ∈ S, (N i).card := Finset.sum_insert hvS
  have hCunion : C.biUnion N = N v ∪ U := by
    calc
      C.biUnion N = (insert v S).biUnion N := by rw [← hCeq]
      _ = N v ∪ S.biUnion N := Finset.biUnion_insert
      _ = N v ∪ U := rfl
  have hfilter : (N v).filter (fun l => l ∈ U) =
      (N v).filter (fun l => 2 ≤ (C.filter (fun i => l ∈ N i)).card) := by
    apply Finset.filter_congr
    intro l hl
    constructor
    · intro hlU
      rcases Finset.mem_biUnion.mp hlU with ⟨i, hiS, hli⟩
      have hiC : i ∈ C := hSsub hiS
      have hneq : i ≠ v := (Finset.mem_erase.mp hiS).1
      have hvF : v ∈ C.filter (fun j => l ∈ N j) := Finset.mem_filter.mpr ⟨vc, hl⟩
      have hiF : i ∈ C.filter (fun j => l ∈ N j) := Finset.mem_filter.mpr ⟨hiC, hli⟩
      have hlt : 1 < (C.filter (fun j => l ∈ N j)).card :=
        Finset.one_lt_card.mpr ⟨v, hvF, i, hiF, Ne.symm hneq⟩
      omega
    · intro hcard
      have hvF : v ∈ C.filter (fun i => l ∈ N i) := Finset.mem_filter.mpr ⟨vc, hl⟩
      have hpos : 0 < ((C.filter (fun i => l ∈ N i)).erase v).card := by
        have h := Finset.card_erase_add_one hvF
        omega
      obtain ⟨i, hiErase⟩ := Finset.card_pos.mp hpos
      have hiNe : i ≠ v := (Finset.mem_erase.mp hiErase).1
      have hiF' : i ∈ C.filter (fun i => l ∈ N i) := (Finset.mem_erase.mp hiErase).2
      have hiC : i ∈ C := (Finset.mem_filter.mp hiF').1
      have hli : l ∈ N i := (Finset.mem_filter.mp hiF').2
      have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hiNe, hiC⟩
      exact Finset.mem_biUnion.mpr ⟨i, hiS, hli⟩
  have hinter : (N v ∩ U).card = m := by
    have h := congrArg Finset.card hfilter
    rw [Finset.filter_mem_eq_inter] at h
    simpa [m] using h
  have huC : uC = nv + uS - m := by
    dsimp [uC, nv, uS]
    calc
      (C.biUnion N).card = (N v ∪ U).card := by rw [hCunion]
      _ = (N v).card + U.card - (N v ∩ U).card := Finset.card_union (N v) U
      _ = (N v).card + U.card - m := by rw [hinter]
  have hmU : m ≤ uS := by
    rw [← hinter]
    exact Finset.card_le_card Finset.inter_subset_right
  have hUs : uS ≤ sS := by
    simpa [uS, sS, U] using (Finset.card_biUnion_le (s := S) (t := N))
  have ht1 : e1 + t1 = 1 := by
    have hmem : (a ∈ S ∧ b ∈ S) ↔ ¬(v = a ∨ v = b) := by
      dsimp [S]
      simp only [Finset.mem_erase, ac, bc]
      tauto
    have hif : e1 = if ¬(v = a ∨ v = b) then (1:Nat) else 0 := by
      dsimp [e1]
      exact if_congr hmem rfl rfl
    rw [hif]
    by_cases h : v = a ∨ v = b <;> simp [t1, h]
  have ht2 : e2 + t2 = 1 := by
    have hmem : (c ∈ S ∧ d ∈ S) ↔ ¬(v = c ∨ v = d) := by
      dsimp [S]
      simp only [Finset.mem_erase, cc, dc]
      tauto
    have hif : e2 = if ¬(v = c ∨ v = d) then (1:Nat) else 0 := by
      dsimp [e2]
      exact if_congr hmem rfl rfl
    rw [hif]
    by_cases h : v = c ∨ v = d <;> simp [t2, h]
  have htight : 3 * sC + 14 + 1 = 3 * uC + 15 * (C.card - 1) := by
    simpa [sC, uC] using tight
  have hlin : 15 ≤ 3 * m + 7 * (t1 + t2) := by
    omega
  have hgoal : 5 ≤ m + 2 * t1 + 2 * t2 := by omega
  simpa [m, t1, t2] using hgoal
