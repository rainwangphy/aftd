import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.NotHasIndexOneOaThreeFiveTwo

/-!
# oa_ten_five_group_bound

Topic: combinatorics   Node: 0440401b377a

Provenance: helper lemma. OP-4505, restriction on the 5-part of the group order.

Assume a finite group acts on the rows of an index-one orthogonal array of strength three with five columns and ten symbols, inducing a permutation of the ten symbols separately in each column. If the group is a 5-group acting freely on rows then its order is at most 25.
-/

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem oa_ten_five_group_bound {P D : Type} [Group P] [Fintype P] [Fintype D]
    [MulAction P D] (hp : IsPGroup 5 P) (R : D → Fin 5 → Fin 10)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective (fun d => (R d i, R d j, R d k)))
    (u : Fin 5 → P →* Equiv.Perm (Fin 10))
    (eq : ∀ g d i, R (g • d) i = u i g (R d i))
    (free : ∀ g : P, ∀ d : D, g • d = d → g = 1) : Fintype.card P ≤ 25 := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra h
  have large : 125 ≤ Fintype.card P := by
    obtain ⟨n, hn⟩ := hp.exists_card_eq
    rw [Nat.card_eq_fintype_card] at hn
    rw [hn] at h ⊢
    have hn3 : 3 ≤ n := by
      by_contra! hn3
      exact h (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : n ≤ 2))
    exact Nat.pow_le_pow_right (by decide : 0 < 5) hn3
  -- Mark the orbit of zero separately in each column.
  have classify (i : Fin 5) : ∃ b : Fin 10 → Fin 2, b 0 = 0 ∧
      (∀ (g : P) (x : Fin 10), b (u i g x) = b x) ∧
      Fintype.card {x // b x = 0} ≤ 5 := by
    let _ : MulAction P (Fin 10) := MulAction.compHom (Fin 10) (u i)
    let s := MulAction.orbit P (0 : Fin 10)
    let b (x : Fin 10) : Fin 2 := if x ∈ s then 0 else 1
    have hb (x : Fin 10) : b x = 0 ↔ x ∈ s := by
      by_cases hx : x ∈ s <;> simp [b, hx]
    refine ⟨b, (hb 0).mpr (MulAction.mem_orbit_self _), ?_, ?_⟩
    · intro g x
      have iff_mem : u i g x ∈ s ↔ x ∈ s := by
        change g • x ∈ MulAction.orbit P (0 : Fin 10) ↔ x ∈ MulAction.orbit P (0 : Fin 10)
        constructor
        · intro hx
          simpa only [inv_smul_smul] using MulAction.mem_orbit_of_mem_orbit g⁻¹ hx
        · exact MulAction.mem_orbit_of_mem_orbit g
      simp only [b, iff_mem]
    · obtain ⟨m, hm⟩ := hp.card_orbit (0 : Fin 10)
      have hc : Fintype.card {x // b x = 0} = 5 ^ m := by
        rw [← Nat.card_eq_fintype_card]
        exact (Nat.card_congr (Equiv.subtypeEquivRight hb)).trans hm
      have hle := Fintype.card_subtype_le (fun x => b x = 0)
      rw [Fintype.card_fin, hc] at hle
      have hm1 : m ≤ 1 := by
        by_contra! hm1
        have h25 : 25 ≤ 5 ^ m := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ m)
        omega
      rw [hc]
      exact Nat.pow_le_pow_right (by decide : 0 < 5) hm1
  choose B hB using classify
  let S (d : D) (i : Fin 5) := B i (R d i)
  have invariant (g : P) (d : D) (i : Fin 5) : S (g • d) i = S d i := by
    unfold S
    rw [eq, (hB i).2.1]
  -- A free row orbit injects into the product of the three selected color classes.
  let step (i : Fin 5) (d : D) (g : P) : {x // B i x = S d i} :=
    ⟨R (g • d) i, invariant g d i⟩
  let block (i j k : Fin 5) (d : D) (g : P) := (step i d g, step j d g, step k d g)
  let proj (i j k : Fin 5) (d : D)
      (t : {x // B i x = S d i} × {x // B j x = S d j} × {x // B k x = S d k}) :=
    (t.1.val, t.2.1.val, t.2.2.val)
  have inj (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (d : D) :
      Function.Injective (block i j k d) := by
    intro g f hgf
    have hd : g • d = f • d := (hR i j k hij hik hjk).1
      (congrArg (proj i j k d) hgf)
    apply inv_mul_eq_one.mp
    apply free _ d
    rw [mul_smul, ← hd, inv_smul_smul]
  have zero_card (i : Fin 5) : Fintype.card {x // B i x = 0} = 5 := by
    have extra : ∀ i : Fin 5, ∃ j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    obtain ⟨j, k, hij, hik, hjk⟩ := extra i
    obtain ⟨d, hd⟩ := (hR i j k hij hik hjk).2 (0, 0, 0)
    change (R d i, R d j, R d k) = (0, 0, 0) at hd
    simp only [Prod.mk.injEq] at hd
    have hi := large.trans (Fintype.card_le_of_injective _ (inj i j k hij hik hjk d))
    rw [Fintype.card_prod, Fintype.card_prod] at hi
    unfold S at hi
    rw [hd.1, hd.2.1, hd.2.2, (hB i).1, (hB j).1, (hB k).1] at hi
    refine le_antisymm (hB i).2.2 ?_
    by_contra! hsmall
    have h100 : 125 ≤ 4 * (5 * 5) :=
      hi.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (hB j).2.2 (hB k).2.2))
    exact (by decide : ¬ 125 ≤ 4 * (5 * 5)) h100
  have colors (i : Fin 5) (a : Fin 2) : Fintype.card {x // B i x = a} = 5 := by
    fin_cases a
    · exact zero_card i
    · have e (x : Fin 10) : B i x = 1 ↔ ¬ B i x = 0 := by omega
      change Fintype.card {x // B i x = 1} = 5
      rw [Fintype.card_congr (Equiv.subtypeEquivRight e), Fintype.card_subtype_compl,
        Fintype.card_fin, zero_card]
  have rep (i : Fin 5) (a : Fin 2) : ∃ x, B i x = a := by
    have hc : 0 < Fintype.card {x // B i x = a} := by rw [colors]; decide
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp hc
    exact ⟨x.val, x.property⟩
  -- Every triple of colors therefore specifies precisely one row orbit.
  apply not_has_index_one_oa_three_five_two
  refine ⟨by decide, by decide, Set.range S, ?_⟩
  intro c hc y
  have hij := hc.ne (by decide : (0 : Fin 3) ≠ 1)
  have hik := hc.ne (by decide : (0 : Fin 3) ≠ 2)
  have hjk := hc.ne (by decide : (1 : Fin 3) ≠ 2)
  have hr := hR (c 0) (c 1) (c 2) hij hik hjk
  obtain ⟨a, ha⟩ := rep (c 0) (y 0)
  obtain ⟨b, hb⟩ := rep (c 1) (y 1)
  obtain ⟨z, hz⟩ := rep (c 2) (y 2)
  obtain ⟨d, hd⟩ := hr.2 (a, b, z)
  change (R d (c 0), R d (c 1), R d (c 2)) = (a, b, z) at hd
  simp only [Prod.mk.injEq] at hd
  have hdS : ∀ t, S d (c t) = y t := by
    intro t
    fin_cases t <;> simp [S, hd.1, hd.2.1, hd.2.2, ha, hb, hz]
  refine ⟨S d, ⟨⟨d, rfl⟩, hdS⟩, ?_⟩
  rintro _ ⟨⟨e, rfl⟩, he⟩
  have hinj := inj (c 0) (c 1) (c 2) hij hik hjk d
  have bij : Function.Bijective (block (c 0) (c 1) (c 2) d) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    refine le_antisymm (Fintype.card_le_of_injective _ hinj) ?_
    rw [Fintype.card_prod, Fintype.card_prod, colors, colors, colors]
    exact large
  let target (t : Fin 3) : {x // B (c t) x = S d (c t)} :=
    ⟨R e (c t), (he t).trans (hdS t).symm⟩
  obtain ⟨g, hg⟩ := bij.2 (target 0, target 1, target 2)
  have hge : g • d = e := hr.1
    (congrArg (proj (c 0) (c 1) (c 2) d) hg)
  rw [← hge]
  exact funext (invariant g d)
