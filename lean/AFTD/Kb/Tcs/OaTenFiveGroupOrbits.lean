import AFTD.Prelude

/-!
# oa_ten_five_group_orbits

Topic: combinatorics   Node: 9bef481ca87c

Provenance: helper lemma. OP-4505. Explains why an order-25 action leads to two orbits per column as in the computations in experiments 78851 and 79016.

Assume a finite group acts on the rows of an index-one orthogonal array of strength three with five columns and ten symbols, inducing a permutation of the ten symbols separately in each column. If the group is a 5-group acting freely on rows with order at least 25, every symbol orbit in each column has exactly five elements.
-/

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem oa_ten_five_group_orbits {P D : Type} [Group P] [Fintype P] [Fintype D]
    [MulAction P D] (hp : IsPGroup 5 P) (R : D → Fin 5 → Fin 10)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective (fun d => (R d i, R d j, R d k)))
    (u : Fin 5 → P →* Equiv.Perm (Fin 10))
    (eq : ∀ g d i, R (g • d) i = u i g (R d i))
    (free : ∀ g : P, ∀ d : D, g • d = d → g = 1) (large : 25 ≤ Fintype.card P) :
    ∀ i x, Nat.card {y // ∃ g : P, u i g x = y} = 5 := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro i x
  by_contra h
  -- Use the orbit of x as the zero class in each column.
  have classify (l : Fin 5) : ∃ b : Fin 10 → Fin 2, b x = 0 ∧
      (∀ (g : P) (y : Fin 10), b (u l g y) = b y) ∧
      Fintype.card {y // b y = 0} = Nat.card {y // ∃ g : P, u l g x = y} ∧
      (Fintype.card {y // b y = 0} = 1 ∨ Fintype.card {y // b y = 0} = 5) := by
    let _ : MulAction P (Fin 10) := MulAction.compHom (Fin 10) (u l)
    let s := MulAction.orbit P x
    let b (y : Fin 10) : Fin 2 := if y ∈ s then 0 else 1
    have hb (y : Fin 10) : b y = 0 ↔ y ∈ s := by
      by_cases hy : y ∈ s <;> simp [b, hy]
    have hc : Fintype.card {y // b y = 0} = Nat.card (MulAction.orbit P x) := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight hb)
    refine ⟨b, (hb x).mpr (MulAction.mem_orbit_self _), ?_, hc, ?_⟩
    · intro g y
      have iff_mem : u l g y ∈ s ↔ y ∈ s := by
        change g • y ∈ MulAction.orbit P x ↔ y ∈ MulAction.orbit P x
        constructor
        · intro hy
          simpa only [inv_smul_smul] using MulAction.mem_orbit_of_mem_orbit g⁻¹ hy
        · exact MulAction.mem_orbit_of_mem_orbit g
      simp only [b, iff_mem]
    · obtain ⟨m, hm⟩ := hp.card_orbit x
      have hle := Fintype.card_subtype_le (fun y => b y = 0)
      rw [Fintype.card_fin, hc, hm] at hle
      have hm1 : m ≤ 1 := by
        by_contra! hm1
        have h25 : 25 ≤ 5 ^ m := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ m)
        omega
      rw [hc, hm]
      interval_cases m <;> decide
  choose B hB using classify
  have single : Fintype.card {y // B i y = 0} = 1 :=
    (hB i).2.2.2.resolve_right (fun he => h ((hB i).2.2.1.symm.trans he))
  let c : Fin 4 ↪ Fin 5 := i.succAboveEmb
  have triple (j k : Fin 4) (ne : j ≠ k) :=
    hR i (c j) (c k) (Fin.ne_succAbove i j) (Fin.ne_succAbove i k) (c.injective.ne ne)
  let S (d : D) (l : Fin 5) := B l (R d l)
  have invariant (g : P) (d : D) (l : Fin 5) : S (g • d) l = S d l := by
    unfold S
    rw [eq, (hB l).2.1]
  let step (l : Fin 5) (d : D) (g : P) : {y // B l y = S d l} :=
    ⟨R (g • d) l, invariant g d l⟩
  let block (j k : Fin 4) (d : D) (g : P) := (step i d g, step (c j) d g, step (c k) d g)
  let proj (j k : Fin 4) (d : D)
      (t : {y // B i y = S d i} × {y // B (c j) y = S d (c j)} × {y // B (c k) y = S d (c k)}) :=
    (t.1.val, t.2.1.val, t.2.2.val)
  have inj (j k : Fin 4) (ne : j ≠ k) (d : D) : Function.Injective (block j k d) := by
    intro g f hgf
    have hd : g • d = f • d := (triple j k ne).1 (congrArg (proj j k d) hgf)
    apply inv_mul_eq_one.mp
    apply free _ d
    rw [mul_smul, ← hd, inv_smul_smul]
  -- In each remaining column both classes have size five.
  have colors (j : Fin 4) (a : Fin 2) : Fintype.card {y // B (c j) y = a} = 5 := by
    obtain ⟨k, ne⟩ := exists_ne j
    obtain ⟨d, hd⟩ := (triple j k ne.symm).2 (x, x, x)
    change (R d i, R d (c j), R d (c k)) = (x, x, x) at hd
    simp only [Prod.mk.injEq] at hd
    have hi := large.trans (Fintype.card_le_of_injective _ (inj j k ne.symm d))
    rw [Fintype.card_prod, Fintype.card_prod] at hi
    unfold S at hi
    rw [hd.1, hd.2.1, hd.2.2, (hB i).1, (hB (c j)).1, (hB (c k)).1, single, one_mul] at hi
    have hz : Fintype.card {y // B (c j) y = 0} = 5 := by
      apply (hB (c j)).2.2.2.resolve_left
      intro hone
      rw [hone, one_mul] at hi
      rcases (hB (c k)).2.2.2 with hk | hk <;> omega
    fin_cases a
    · exact hz
    · have e (y : Fin 10) : B (c j) y = 1 ↔ ¬ B (c j) y = 0 := by omega
      change Fintype.card {y // B (c j) y = 1} = 5
      rw [Fintype.card_congr (Equiv.subtypeEquivRight e), Fintype.card_subtype_compl,
        Fintype.card_fin, hz]
  -- Among rows with color zero at i, two other colors determine all colors.
  have unique (j k : Fin 4) (ne : j ≠ k) {d e : D} (hd : S d i = 0) (he : S e i = 0)
      (hj : S d (c j) = S e (c j)) (hk : S d (c k) = S e (c k)) : S d = S e := by
    have hinj := inj j k ne d
    have bij : Function.Bijective (block j k d) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
      refine le_antisymm (Fintype.card_le_of_injective _ hinj) ?_
      rw [Fintype.card_prod, Fintype.card_prod, hd, single, colors, colors]
      exact large
    obtain ⟨g, hg⟩ := bij.2 (⟨R e i, he.trans hd.symm⟩, ⟨R e (c j), hj.symm⟩, ⟨R e (c k), hk.symm⟩)
    have hge : g • d = e := (triple j k ne).1 (congrArg (proj j k d) hg)
    rw [← hge]
    exact (funext (invariant g d)).symm
  have pair (a b : Fin 2) : ∃ d, S d i = 0 ∧ S d (c 0) = a ∧ S d (c 1) = b := by
    have rep (j : Fin 4) (t : Fin 2) : ∃ y, B (c j) y = t := by
      have hc : 0 < Fintype.card {y // B (c j) y = t} := by rw [colors]; decide
      obtain ⟨y⟩ := Fintype.card_pos_iff.mp hc
      exact ⟨y.val, y.property⟩
    obtain ⟨y, hy⟩ := rep 0 a
    obtain ⟨z, hz⟩ := rep 1 b
    obtain ⟨d, hd⟩ := (triple 0 1 (by decide)).2 (x,y,z)
    change (R d i, R d (c 0), R d (c 1)) = (x,y,z) at hd
    simp only [Prod.mk.injEq] at hd
    refine ⟨d, ?_⟩
    unfold S
    rw [hd.1, hd.2.1, hd.2.2, (hB i).1, hy, hz]
    exact ⟨rfl,rfl,rfl⟩
  -- The words starting 01 and 10 must both differ from 00 in both final positions.
  obtain ⟨d, hd, d0, d1⟩ := pair 0 0
  obtain ⟨e, he, e0, e1⟩ := pair 0 1
  obtain ⟨f, hf, f0, f1⟩ := pair 1 0
  have same (k : Fin 4) (h0 : 0 ≠ k) (h1 : 1 ≠ k) : S e (c k) = S f (c k) := by
    have de : S d (c k) ≠ S e (c k) := by
      intro hh
      have bad := congrFun (unique 0 k h0 hd he (d0.trans e0.symm) hh) (c 1)
      omega
    have df : S d (c k) ≠ S f (c k) := by
      intro hh
      have bad := congrFun (unique 1 k h1 hd hf (d1.trans f1.symm) hh) (c 0)
      omega
    omega
  have bad := congrFun (unique 2 3 (by decide) he hf
    (same 2 (by decide) (by decide)) (same 3 (by decide) (by decide))) (c 0)
  omega
