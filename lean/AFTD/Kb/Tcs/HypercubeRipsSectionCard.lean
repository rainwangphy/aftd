import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeRipsSection

/-!
# hypercube_rips_section_card

Topic: combinatorics   Node: 6f14913f3765

Provenance: original. Related work: knowledgebase (OP-4251)

For any natural numbers n and r, every section S of the Boolean n-cube at scale r has cardinality exactly 2^(r+1).
-/

lemma hypercube_rips_section_card_decide_even_add_one (c : ℕ) :
    decide (Even (c + 1)) = !decide (Even c) := by
  by_cases h : Even c
  · have h1 : ¬ Even (c + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr h
    simp [h, h1]
  · have h1 : Even (c + 1) := by
      rw [Nat.even_add_one]
      exact h
    simp [h, h1]

lemma hypercube_rips_section_card_bit_for_spec (c : ℕ) (p : Bool) :
    decide (Even (c + (if (if decide (Even c) = p then false else true) then 1 else 0))) = p := by
  set b : Bool := if decide (Even c) = p then false else true with hb
  by_cases h : decide (Even c) = p
  · have hbf : b = false := by simp [b, h]
    simp [hbf, h]
  · have hbt : b = true := by simp [b, h]
    have hp : p = !decide (Even c) := by
      cases p <;> cases hdc : decide (Even c) <;> simp_all
    simp [hbt, hypercube_rips_section_card_decide_even_add_one, hp]

lemma hypercube_rips_section_card_bit_for_unique (c : ℕ) (p b1 b2 : Bool)
    (h1 : decide (Even (c + (if b1 then 1 else 0))) = p)
    (h2 : decide (Even (c + (if b2 then 1 else 0))) = p) : b1 = b2 := by
  cases b1 <;> cases b2 <;>
    simp only [Bool.false_eq_true, if_false, if_true, add_zero] at h1 h2
  · rfl
  · exfalso
    rw [hypercube_rips_section_card_decide_even_add_one] at h2
    rw [← h1] at h2
    cases decide (Even c) <;> simp at h2
  · exfalso
    rw [hypercube_rips_section_card_decide_even_add_one] at h1
    rw [← h2] at h1
    cases decide (Even c) <;> simp at h1
  · rfl

lemma hypercube_rips_section_card_count_split {α : Type*} [Fintype α] [DecidableEq α]
    (a0 : α) (g : α → Bool) :
    (Finset.univ.filter (fun a : α => g a = true)).card =
    (Finset.univ.filter (fun b : {a : α // a ≠ a0} => g b.1 = true)).card +
      (if g a0 then 1 else 0) := by
  classical
  let β := {a : α // a ≠ a0}
  have herase : ((Finset.univ.erase a0).filter (fun a : α => g a = true)).card =
      (Finset.univ.filter (fun b : β => g b.1 = true)).card := by
    refine Finset.card_bij (fun a ha => (⟨a, ?_⟩ : β)) ?_ ?_ ?_
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
    · intro a ha
      have htrue : g a = true := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact htrue
    · intro a1 ha1 a2 ha2 h
      exact congrArg Subtype.val h
    · intro b hb
      have htrue : g b.1 = true := (Finset.mem_filter.mp hb).2
      refine ⟨b.1, ?_, Subtype.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨b.2, htrue⟩
  rw [← Finset.insert_erase (Finset.mem_univ a0), Finset.filter_insert]
  by_cases h : g a0 = true
  · simp only [h, if_true]
    rw [Finset.card_insert_of_notMem]
    · rw [herase]
    · simp
  · have hf : g a0 = false := by cases hv : g a0 <;> simp_all
    simp only [hf, Bool.false_eq_true, if_false]
    rw [herase, Nat.add_zero]

lemma hypercube_rips_section_card_parity_fun {α : Type*} [Fintype α] [DecidableEq α]
    (a0 : α) (p : Bool) :
    (Finset.univ.filter (fun g : α → Bool =>
      decide (Even (Finset.univ.filter (fun a : α => g a = true)).card) = p)).card
      = 2 ^ (Fintype.card α - 1) := by
  classical
  let β := {a : α // a ≠ a0}
  let c : (β → Bool) → ℕ := fun y =>
    (Finset.univ.filter (fun b : β => y b = true)).card
  let bf : (β → Bool) → Bool := fun y =>
    if decide (Even (c y)) = p then false else true
  let mk : (β → Bool) → (α → Bool) := fun y a =>
    if h : a = a0 then bf y else y ⟨a, h⟩
  have hc_eq : ∀ y : β → Bool, c y =
      (Finset.univ.filter (fun b : β => (mk y) b.1 = true)).card := by
    intro y
    dsimp [c]
    congr 1
    apply Finset.filter_congr
    intro b hb
    have hne : b.1 ≠ a0 := b.2
    simp [mk, hne]
  have parity_mk : ∀ y : β → Bool,
      decide (Even (Finset.univ.filter (fun a : α => mk y a = true)).card) = p := by
    intro y
    rw [hypercube_rips_section_card_count_split a0 (mk y)]
    rw [← hc_eq y]
    have h2 : mk y a0 = bf y := by simp [mk]
    rw [h2]
    dsimp [bf]
    exact hypercube_rips_section_card_bit_for_spec (c y) p
  let P : (α → Bool) → Prop := fun g =>
    decide (Even (Finset.univ.filter (fun a : α => g a = true)).card) = p
  have e : {g : α → Bool // P g} ≃ (β → Bool) :=
    { toFun := fun g => fun b : β => g.1 b.1
      invFun := fun y => ⟨mk y, parity_mk y⟩
      left_inv := fun g => by
        apply Subtype.ext
        let y : β → Bool := fun b => g.1 b.1
        change mk y = g.1
        funext a
        by_cases h : a = a0
        · rw [h]
          have hgpar : decide (Even (c y + (if g.1 a0 then 1 else 0))) = p := by
            have hP : P g := g.2
            dsimp [P] at hP
            rw [hypercube_rips_section_card_count_split a0 g.1] at hP
            exact hP
          have hbfspec : decide (Even (c y + (if bf y then 1 else 0))) = p := by
            dsimp [bf]
            exact hypercube_rips_section_card_bit_for_spec (c y) p
          have hbit : g.1 a0 = bf y :=
            hypercube_rips_section_card_bit_for_unique (c y) p (g.1 a0) (bf y) hgpar hbfspec
          rw [show mk y a0 = bf y by simp [mk]]
          exact hbit.symm
        · simp [mk, h, y]
      right_inv := fun y => by
        funext b
        change (mk y) b.1 = y b
        simp [mk, b.2] }
  calc
    (Finset.univ.filter (fun g : α → Bool =>
      decide (Even (Finset.univ.filter (fun a : α => g a = true)).card) = p)).card
        = Fintype.card {g : α → Bool // P g} := (Fintype.card_subtype P).symm
    _ = Fintype.card (β → Bool) := Fintype.card_congr e
    _ = 2 ^ Fintype.card β := by rw [Fintype.card_fun, Fintype.card_bool]
    _ = 2 ^ (Fintype.card α - 1) := by
      congr 1
      dsimp [β]
      rw [Fintype.card_subtype_compl (fun a : α => a = a0)]
      rw [Fintype.card_subtype_eq]

lemma hypercube_rips_section_card_coord (n : ℕ) (I : Finset (Fin n)) (v : Fin n → Bool) :
    ({x | ∀ j ∉ I, x j = v j} : Finset (Fin n → Bool)).card = 2 ^ I.card := by
  classical
  have hcard : ({x | ∀ j ∉ I, x j = v j} : Finset (Fin n → Bool)).card =
      Fintype.card {x : Fin n → Bool // ∀ j ∉ I, x j = v j} :=
    (Fintype.card_subtype (fun x : Fin n → Bool => ∀ j ∉ I, x j = v j)).symm
  let e : {x : Fin n → Bool // ∀ j ∉ I, x j = v j} ≃ (I → Bool) :=
    { toFun := fun (x : {x : Fin n → Bool // ∀ j ∉ I, x j = v j}) => fun (j : I) => x.1 j.1
      invFun := fun (y : I → Bool) =>
        ⟨fun j => if h : j ∈ I then y ⟨j, h⟩ else v j, by
          intro j hj
          simp [hj]⟩
      left_inv := fun (x : {x : Fin n → Bool // ∀ j ∉ I, x j = v j}) => by
        apply Subtype.ext
        funext j
        by_cases h : j ∈ I
        · simp [h]
        · have hx := x.2 j h
          simp [h, hx]
      right_inv := fun (y : I → Bool) => by
        funext j
        simp [j.2] }
  calc
    ({x | ∀ j ∉ I, x j = v j} : Finset (Fin n → Bool)).card =
        Fintype.card {x : Fin n → Bool // ∀ j ∉ I, x j = v j} := hcard
    _ = Fintype.card (I → Bool) := Fintype.card_congr e
    _ = 2 ^ I.card := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]

lemma hypercube_rips_section_card_filter_restrict {n : ℕ} (I : Finset (Fin n))
    (x : Fin n → Bool) :
    (I.filter (fun j => x j = true)).card =
    (Finset.univ.filter (fun a : I => x a.1 = true)).card := by
  classical
  refine Finset.card_bij (fun j hj => (⟨j, ?_⟩ : I)) ?_ ?_ ?_
  · exact (Finset.mem_filter.mp hj).1
  · intro j hj
    have htrue : x j = true := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact htrue
  · intro j1 hj1 j2 hj2 h
    exact congrArg Subtype.val h
  · intro a ha
    have htrue : x a.1 = true := (Finset.mem_filter.mp ha).2
    refine ⟨a.1, ?_, Subtype.ext rfl⟩
    simp only [Finset.mem_filter]
    exact ⟨a.2, htrue⟩

lemma hypercube_rips_section_card_even_of_card_eq {N M : ℕ} {p : Bool} (h : N = M)
    (hp : decide (Even M) = p) : decide (Even N) = p := by
  cases p
  · rw [decide_eq_false_iff_not] at hp ⊢
    rw [h]
    exact hp
  · rw [decide_eq_true_eq] at hp ⊢
    rw [h]
    exact hp

lemma hypercube_rips_section_card_parity_coord (n : ℕ) (I : Finset (Fin n))
    (v : Fin n → Bool) (p : Bool) (hpos : 0 < I.card) :
    ({x | (∀ j ∉ I, x j = v j) ∧
      decide (Even (I.filter (fun j => x j = true)).card) = p}
      : Finset (Fin n → Bool)).card = 2 ^ (I.card - 1) := by
  classical
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hpos
  let a00 : I := ⟨a0, ha0⟩
  let PX : (Fin n → Bool) → Prop := fun x =>
    (∀ j ∉ I, x j = v j) ∧
      decide (Even (I.filter (fun j => x j = true)).card) = p
  let QG : (I → Bool) → Prop := fun g =>
    decide (Even (Finset.univ.filter (fun a : I => g a = true)).card) = p
  let ext : (I → Bool) → (Fin n → Bool) := fun g j =>
    if h : j ∈ I then g ⟨j, h⟩ else v j
  have hcount_ext : ∀ g : I → Bool,
      (I.filter (fun j : Fin n => ext g j = true)).card =
      (Finset.univ.filter (fun a : I => g a = true)).card := by
    intro g
    rw [hypercube_rips_section_card_filter_restrict I (ext g)]
    congr 1
    apply Finset.filter_congr
    intro a ha
    simp [ext, a.2]
  have e : {x : Fin n → Bool // PX x} ≃ {g : I → Bool // QG g} :=
    { toFun := fun x =>
        ⟨fun a : I => x.1 a.1, by
          dsimp [QG]
          have hEq := hypercube_rips_section_card_filter_restrict I x.1
          exact hypercube_rips_section_card_even_of_card_eq hEq.symm x.2.2⟩
      invFun := fun g =>
        ⟨ext g.1, by
          dsimp [PX]
          constructor
          · intro j hj
            simp [ext, hj]
          · have hEq := hcount_ext g.1
            exact hypercube_rips_section_card_even_of_card_eq hEq g.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext j
        by_cases h : j ∈ I
        · simp [ext, h]
        · simp [ext, h, x.2.1 j h]
      right_inv := fun g => by
        apply Subtype.ext
        funext a
        simp [ext, a.2] }
  change ({x | PX x} : Finset (Fin n → Bool)).card = 2 ^ (I.card - 1)
  calc
    ({x | PX x} : Finset (Fin n → Bool)).card =
        Fintype.card {x : Fin n → Bool // PX x} := (Fintype.card_subtype PX).symm
    _ = Fintype.card {g : I → Bool // QG g} := Fintype.card_congr e
    _ = (Finset.univ.filter QG).card := Fintype.card_subtype QG
    _ = 2 ^ (Fintype.card I - 1) := by
      simpa [QG] using hypercube_rips_section_card_parity_fun a00 p
    _ = 2 ^ (I.card - 1) := by rw [Fintype.card_coe]

/-- Every section at scale r in the n-cube has exactly 2^(r+1) vertices. -/
theorem hypercube_rips_section_card (n r : ℕ) (S : Finset (Fin n → Bool))
    (hS : is_hypercube_rips_section n r S) :
    S.card = 2 ^ (r + 1) := by
  classical
  rcases hS with ⟨I, v, hIcard, rfl⟩ | ⟨_hr_even, I, v, p, hIcard, rfl⟩
  · rw [hypercube_rips_section_card_coord, hIcard]
  · have hpos : 0 < I.card := by
      rw [hIcard]
      omega
    rw [hypercube_rips_section_card_parity_coord n I v p hpos, hIcard]
    have hsub : r + 2 - 1 = r + 1 := by omega
    rw [hsub]
