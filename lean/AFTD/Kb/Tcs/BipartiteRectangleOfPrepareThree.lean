import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteRectangleTrueMatching

/-!
# bipartite_rectangle_of_prepare_three

Topic: graphs   Node: 79fa412b9cdd

Provenance: helper lemma. Helper toward OP-3897, arXiv:2612.27174 section 6. Converts the strict descent hypothesis for prepared diagonal matchings into the partner maps of the conjecture.

Fix a positive rectangular Boolean matrix with half of every row and column true. Assume every valid true-diagonal matching leaving an unused false cell has another matching of the same load vector that can be improved by changing at most six endpoints, strictly reducing the number of unused false cells. Then the array has an exact alternating-rectangle decomposition given by commuting row and column partner involutions each reversing the bit and preserving the other partner index.
-/

theorem bipartite_rectangle_of_prepare_three (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (A : Fin m → Fin n → Bool)
    (hr : ∀ i, 2 * (Finset.univ.filter (fun j => A i j = true)).card = n)
    (hc : ∀ j, 2 * (Finset.univ.filter (fun i => A i j = true)).card = m) :
    let T := {x : Fin m × Fin n // A x.1 x.2 = true}
    let valid := fun P : T → T =>
      ∀ a, P (P a) = a ∧ A a.val.1 (P a).val.2 = false
    let load := fun (P : T → T) (z : Fin m × Fin n) =>
      (Finset.univ.filter (fun a : T => (a.val.1, (P a).val.2) = z)).card
    let holes := fun P : T → T =>
      (Finset.univ.filter (fun z : Fin m × Fin n => A z.1 z.2 = false ∧ load P z = 0)).card
    (∀ P : T → T, valid P → 0 < holes P →
    ∃ R Q : T → T, valid R ∧ valid Q ∧ (∀ z, load R z = load P z) ∧
      (Finset.univ.filter (fun a : T => R a ≠ Q a)).card ≤ 6 ∧ holes Q < holes P) →
    ∃ (r : Fin m → Fin n → Fin m) (c : Fin m → Fin n → Fin n), ∀ i j,
      r (r i j) j = i ∧ c i (c i j) = j ∧
      r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
      A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j := by
  classical
  dsimp only
  intro hstep
  let T := {x : Fin m × Fin n // A x.1 x.2 = true}
  let valid := fun P : T → T =>
      ∀ a, P (P a) = a ∧ A a.val.1 (P a).val.2 = false
  let load := fun (P : T → T) (z : Fin m × Fin n) =>
      (Finset.univ.filter (fun a : T => (a.val.1, (P a).val.2) = z)).card
  let holes := fun P : T → T =>
      (Finset.univ.filter (fun z : Fin m × Fin n =>
        A z.1 z.2 = false ∧ load P z = 0)).card
  have hvalid_exists : ∃ P : T → T, valid P := by
    let G : SimpleGraph T :=
    { Adj := fun a b => A a.val.1 b.val.2 = false ∧ A b.val.1 a.val.2 = false
      symm := ⟨fun a b h => ⟨h.2, h.1⟩⟩
      loopless := ⟨fun a h => by
        have htf : true = false := a.2.symm.trans h.1
        nomatch htf⟩ }
    have hadj : ∀ a b, G.Adj a b ↔
        A a.val.1 b.val.2 = false ∧ A b.val.1 a.val.2 = false := by
      intro a b; rfl
    obtain ⟨M, hM⟩ := bipartite_rectangle_true_matching hm A hr hc G hadj
    have hperf : ∀ v, ∃! w, M.Adj v w :=
      SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    let P : T → T := fun v => Classical.choose (hperf v)
    have hP_adj : ∀ v, M.Adj v (P v) := fun v =>
      (Classical.choose_spec (hperf v)).1
    have hP_uniq : ∀ v w, M.Adj v w → w = P v := fun v w h =>
      (Classical.choose_spec (hperf v)).2 w h
    have hP_inv : ∀ v, P (P v) = v := by
      intro v
      have h1 : M.Adj (P v) v := M.adj_symm (hP_adj v)
      exact (hP_uniq (P v) v h1).symm
    refine ⟨P, ?_⟩
    intro a
    refine ⟨hP_inv a, ?_⟩
    exact (M.adj_sub (hP_adj a)).1
  let p : ℕ → Prop := fun k => ∃ P : T → T, valid P ∧ holes P ≤ k
  have hexists_p : ∃ k, p k := by
    obtain ⟨P, hP⟩ := hvalid_exists
    exact ⟨holes P, P, hP, le_rfl⟩
  let k := Nat.find hexists_p
  have hk_spec : p k := Nat.find_spec hexists_p
  obtain ⟨P, hvalidP, hle⟩ := hk_spec
  have hk_le : k ≤ holes P := Nat.find_min' hexists_p ⟨P, hvalidP, le_rfl⟩
  have hholes_eq : holes P = k := le_antisymm hle hk_le
  have hholes0 : holes P = 0 := by
    by_contra hne
    have hpos : 0 < holes P := Nat.pos_of_ne_zero hne
    obtain ⟨R, Q, _hR, hQ, _hload, _hdiff, hlt⟩ := hstep P hvalidP hpos
    have hlt' : holes Q < holes P := hlt
    have hltk : holes Q < k := by rwa [← hholes_eq]
    have hk_le_Q : k ≤ holes Q := Nat.find_min' hexists_p ⟨Q, hQ, le_rfl⟩
    exact (Nat.not_lt_of_le hk_le_Q) hltk
  let F := {z : Fin m × Fin n // A z.1 z.2 = false}
  let φ : T → F := fun a =>
    ⟨(a.val.1, (P a).val.2), (hvalidP a).2⟩
  have hfilter_pos : ∀ z : Fin m × Fin n, A z.1 z.2 = false →
      0 < (Finset.univ.filter (fun a : T =>
        (a.val.1, (P a).val.2) = z)).card := by
    intro z hz
    by_contra hnot
    have hzero : (Finset.univ.filter (fun a : T =>
        (a.val.1, (P a).val.2) = z)).card = 0 :=
      Nat.eq_zero_of_not_pos hnot
    have hloadzero : load P z = 0 := by
      change (Finset.univ.filter (fun a : T =>
        (a.val.1, (P a).val.2) = z)).card = 0
      exact hzero
    have hmem : z ∈ Finset.univ.filter (fun z : Fin m × Fin n =>
        A z.1 z.2 = false ∧ load P z = 0) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨hz, hloadzero⟩⟩
    have hcnt : 0 < holes P := by
      change 0 < (Finset.univ.filter (fun z : Fin m × Fin n =>
        A z.1 z.2 = false ∧ load P z = 0)).card
      exact Finset.card_pos.mpr ⟨z, hmem⟩
    rw [hholes0] at hcnt
    exact Nat.lt_irrefl 0 hcnt
  have hsurjφ : Function.Surjective φ := by
    intro z
    have hzpos := hfilter_pos z.val z.property
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hzpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine ⟨a, ?_⟩
    exact Subtype.ext ha
  let eT : T ≃ Sigma (fun i : Fin m => {j : Fin n // A i j = true}) :=
  { toFun := fun x => ⟨x.val.1, ⟨x.val.2, x.prop⟩⟩
    invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
    left_inv := by intro x; rfl
    right_inv := by intro y; rcases y with ⟨i, j, h⟩; rfl }
  let eF : F ≃ Sigma (fun i : Fin m => {j : Fin n // A i j = false}) :=
  { toFun := fun x => ⟨x.val.1, ⟨x.val.2, x.prop⟩⟩
    invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
    left_inv := by intro x; rfl
    right_inv := by intro y; rcases y with ⟨i, j, h⟩; rfl }
  have hcardT : Fintype.card T =
      ∑ i : Fin m, (Finset.univ.filter (fun j : Fin n => A i j = true)).card := by
    rw [Fintype.card_congr eT, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i hi
    exact Fintype.card_subtype (fun j : Fin n => A i j = true)
  have hcardF : Fintype.card F =
      ∑ i : Fin m, (Finset.univ.filter (fun j : Fin n => A i j = false)).card := by
    rw [Fintype.card_congr eF, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i hi
    exact Fintype.card_subtype (fun j : Fin n => A i j = false)
  have hfalse : ∀ i, 2 * (Finset.univ.filter (fun j : Fin n => A i j = false)).card = n := by
    intro i
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j => A i j = true)
    have hnot : (Finset.univ.filter (fun j : Fin n => ¬ (A i j = true))) =
        (Finset.univ.filter (fun j : Fin n => A i j = false)) := by
      ext j; simp
    have hcarduniv : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hnot, hcarduniv] at hpart
    have hri := hr i
    omega
  have h2T : 2 * Fintype.card T = m * n := by
    rw [hcardT, Finset.mul_sum]
    simp_rw [hr]
    simp
  have h2F : 2 * Fintype.card F = m * n := by
    rw [hcardF, Finset.mul_sum]
    simp_rw [hfalse]
    simp
  have hcard : Fintype.card T = Fintype.card F :=
    Nat.eq_of_mul_eq_mul_left (by norm_num) (h2T.trans h2F.symm)
  have hinjφ : Function.Injective φ := by
    let e : T ≃ F := Fintype.equivOfCardEq hcard
    exact (Finite.injective_iff_surjective_of_equiv e).2 hsurjφ
  let φe : T ≃ F := Equiv.ofBijective φ ⟨hinjφ, hsurjφ⟩
  have hf_of_not_true : ∀ i j, ¬ A i j = true → A i j = false := by
    intro i j hij
    cases hA : A i j
    · rfl
    · exact absurd hA hij
  let r : Fin m → Fin n → Fin m := fun i j =>
    if h : A i j = true then (P ⟨(i, j), h⟩).val.1
    else (P (φe.symm ⟨(i, j), hf_of_not_true i j h⟩)).val.1
  let c : Fin m → Fin n → Fin n := fun i j =>
    if h : A i j = true then (P ⟨(i, j), h⟩).val.2
    else (φe.symm ⟨(i, j), hf_of_not_true i j h⟩).val.2
  have hr_def : ∀ i j, r i j =
      if h : A i j = true then (P ⟨(i, j), h⟩).val.1
      else (P (φe.symm ⟨(i, j), hf_of_not_true i j h⟩)).val.1 := by
    intro i j; rfl
  have hc_def : ∀ i j, c i j =
      if h : A i j = true then (P ⟨(i, j), h⟩).val.2
      else (φe.symm ⟨(i, j), hf_of_not_true i j h⟩).val.2 := by
    intro i j; rfl
  have hφeprop : ∀ a : T,
      φe a = ⟨(a.val.1, (P a).val.2), (hvalidP a).2⟩ := by
    intro a; rfl
  have hcore : ∀ i j, r (r i j) j = i ∧ c i (c i j) = j ∧
      r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
      A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j := by
    intro i j
    by_cases h : A i j = true
    · let a : T := ⟨(i, j), h⟩
      let b : T := P a
      have hbP : P b = a := (hvalidP a).1
      have hAi : A i b.val.2 = false := (hvalidP a).2
      have hBj : A b.val.1 j = false := by
        have hpbcol : (P b).val.2 = j := by
          rw [hbP]
        simpa [hpbcol] using (hvalidP b).2
      have hr_ij : r i j = b.val.1 := by
        rw [hr_def i j]
        simp only [dif_pos h]
        rfl
      have hc_ij : c i j = b.val.2 := by
        rw [hc_def i j]
        simp only [dif_pos h]
        rfl
      have hnot_B : ¬ A b.val.1 j = true := by
        rw [hBj]; decide
      have hnot_A : ¬ A i b.val.2 = true := by
        rw [hAi]; decide
      have hφa : φe a = (⟨(i, b.val.2), hAi⟩ : F) := by
        rw [hφeprop]
      have hφb : φe b = (⟨(b.val.1, j), hBj⟩ : F) := by
        rw [hφeprop]
        apply Subtype.ext
        change ((b.val.1 : Fin m), (P b).val.2) = (b.val.1, j)
        rw [hbP]
      have hsymA : ∀ hf : A i b.val.2 = false,
          φe.symm (⟨(i, b.val.2), hf⟩ : F) = a := by
        intro hf
        have : (⟨(i, b.val.2), hf⟩ : F) = φe a := by simp [hφa]
        rw [this]
        exact φe.symm_apply_apply a
      have hsymB : ∀ hf : A b.val.1 j = false,
          φe.symm (⟨(b.val.1, j), hf⟩ : F) = b := by
        intro hf
        have : (⟨(b.val.1, j), hf⟩ : F) = φe b := by simp [hφb]
        rw [this]
        exact φe.symm_apply_apply b
      have hr_B : r b.val.1 j = i := by
        rw [hr_def b.val.1 j]
        simp only [dif_neg hnot_B]
        rw [hsymB (hf_of_not_true b.val.1 j hnot_B), hbP]
      have hc_A : c i b.val.2 = j := by
        rw [hc_def i b.val.2]
        simp only [dif_neg hnot_A]
        rw [hsymA (hf_of_not_true i b.val.2 hnot_A)]
      have hr_A : r i b.val.2 = b.val.1 := by
        rw [hr_def i b.val.2]
        simp only [dif_neg hnot_A]
        rw [hsymA (hf_of_not_true i b.val.2 hnot_A)]
      have hc_B : c b.val.1 j = b.val.2 := by
        rw [hc_def b.val.1 j]
        simp only [dif_neg hnot_B]
        rw [hsymB (hf_of_not_true b.val.1 j hnot_B)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr_ij, hr_B]
      · rw [hc_ij, hc_A]
      · rw [hc_ij, hr_A, hr_ij]
      · rw [hr_ij, hc_B, hc_ij]
      · rw [hr_ij, hBj, h]
        decide
      · rw [hc_ij, hAi, h]
        decide
    · let hfij : A i j = false := hf_of_not_true i j h
      let a : T := φe.symm (⟨(i, j), hfij⟩ : F)
      let b : T := P a
      have hbP : P b = a := (hvalidP a).1
      have hpair : (a.val.1, b.val.2) = (i, j) := by
        have h1 : φe a = (⟨(i, j), hfij⟩ : F) := φe.apply_symm_apply _
        rw [hφeprop] at h1
        exact congrArg Subtype.val h1
      have ha_row : a.val.1 = i := congrArg Prod.fst hpair
      have hb_col : b.val.2 = j := congrArg Prod.snd hpair
      have hr_ij : r i j = b.val.1 := by
        rw [hr_def i j]
        simp only [dif_neg h]
        rfl
      have hc_ij : c i j = a.val.2 := by
        rw [hc_def i j]
        simp only [dif_neg h]
        rfl
      have hAbj : A b.val.1 j = true := by
        rw [← hb_col]
        exact b.2
      have hAia : A i a.val.2 = true := by
        rw [← ha_row]
        exact a.2
      have hb_eq : (⟨(b.val.1, j), hAbj⟩ : T) = b := by
        apply Subtype.ext
        change (b.val.1, j) = (b.val.1, b.val.2)
        rw [hb_col]
      have ha_eq : (⟨(i, a.val.2), hAia⟩ : T) = a := by
        apply Subtype.ext
        change (i, a.val.2) = (a.val.1, a.val.2)
        rw [ha_row]
      have hr_B : r b.val.1 j = i := by
        rw [hr_def b.val.1 j]
        simp only [dif_pos hAbj]
        rw [hb_eq, hbP, ha_row]
      have hc_A : c i a.val.2 = j := by
        rw [hc_def i a.val.2]
        simp only [dif_pos hAia]
        rw [ha_eq]
        rw [hb_col]
      have hr_A : r i a.val.2 = b.val.1 := by
        rw [hr_def i a.val.2]
        simp only [dif_pos hAia]
        rw [ha_eq]
      have hc_B : c b.val.1 j = a.val.2 := by
        rw [hc_def b.val.1 j]
        simp only [dif_pos hAbj]
        rw [hb_eq, hbP]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr_ij, hr_B]
      · rw [hc_ij, hc_A]
      · rw [hc_ij, hr_A, hr_ij]
      · rw [hr_ij, hc_B, hc_ij]
      · rw [hr_ij, hAbj, hfij]
        decide
      · rw [hc_ij, hAia, hfij]
        decide
  exact ⟨r, c, hcore⟩
