import AFTD.Prelude

/-!
# realization_prescribed_differences_step

Topic: combinatorics   Node: 40f4d60a2ec6

Provenance: helper lemma. arXiv:2612.26628 -- A proof of Snevily's rearrangement conjecture, Lemma 2

Let n and j be natural numbers, let a : Fin (j + 1) → ZMod n, and let I be a finite subset of ZMod n. Suppose p : Fin j → ZMod n is an injective map with p i ∈ I for all i : Fin j such that the map (fun i : Fin j => p i + a (Fin.castSucc i)) is injective. If s, t ∈ I satisfy s ≠ t, s ∉ Set.range p, and t ∉ Set.range p, then there exists an injective map p' : Fin (j + 1) → ZMod n with p' i ∈ I for all i : Fin (j + 1) such that the map (fun i : Fin (j + 1) => p' i + a i) is injective.
-/

/-- Inductive extension of an injective difference realization by reflection. -/
theorem realization_prescribed_differences_step (n j : ℕ)
    (a : Fin (j + 1) → ZMod n) (I : Finset (ZMod n))
    (p : Fin j → ZMod n) (hp_inj : Function.Injective p)
    (hp_mem : ∀ i : Fin j, p i ∈ I)
    (hp_out : Function.Injective (fun i : Fin j => p i + a (Fin.castSucc i)))
    (s t : ZMod n) (hs : s ∈ I) (ht : t ∈ I) (hst : s ≠ t)
    (hs_notin : s ∉ Set.range p) (ht_notin : t ∉ Set.range p) :
    ∃ p' : Fin (j + 1) → ZMod n, Function.Injective p' ∧ (∀ i : Fin (j + 1), p' i ∈ I) ∧
      Function.Injective (fun i : Fin (j + 1) => p' i + a i) := by
  classical
  let h : ZMod n := a (Fin.last j) + s + t
  let q : Fin j → ZMod n := fun i => p i + a (Fin.castSucc i)
  let R : Fin j → Fin j → Prop := fun u v => q v = h - p u
  let S : Set (Fin j) := {x | ∃ x0, q x0 = h - s ∧ Relation.ReflTransGen R x0 x}
  have lem1 : ∀ k ∈ S, q k = h - s ∨ ∃ u ∈ S, q k = h - p u := by
    rintro k ⟨x0, hx0, hgen⟩
    rw [Relation.ReflTransGen.cases_tail_iff] at hgen
    rcases hgen with rfl | ⟨u, hu, hr⟩
    · left; exact hx0
    · right; exact ⟨u, ⟨x0, hx0, hu⟩, hr⟩
  have lem2 : ∀ u ∈ S, ∀ v, q v = h - p u → v ∈ S := by
    rintro u ⟨x0, hx0, hu⟩ v hr
    exact ⟨x0, hx0, Relation.ReflTransGen.tail hu hr⟩
  let p_base : Fin j → ZMod n := fun i => if i ∈ S then h - q i else p i
  let p' : Fin (j + 1) → ZMod n := Fin.snoc p_base t
  let q_base : Fin j → ZMod n := fun i => if i ∈ S then h - p i else q i
  use p'
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.snoc_injective_iff]
    refine ⟨?_, ?_⟩
    · intro k1 k2 hk
      dsimp [p_base] at hk
      split_ifs at hk with h1 h2 h2
      · have hq : q k1 = q k2 := by linear_combination -hk
        exact hp_out hq
      · rcases lem1 k1 h1 with hq | ⟨u, hu, hq⟩
        · exfalso
          have : s = p k2 := by linear_combination hk + hq
          exact hs_notin ⟨k2, this.symm⟩
        · exfalso
          have : p u = p k2 := by linear_combination hk + hq
          have : u = k2 := hp_inj this
          subst this
          exact h2 hu
      · rcases lem1 k2 h2 with hq | ⟨u, hu, hq⟩
        · exfalso
          have : s = p k1 := by linear_combination -hk + hq
          exact hs_notin ⟨k1, this.symm⟩
        · exfalso
          have : p u = p k1 := by linear_combination -hk + hq
          have : u = k1 := hp_inj this
          subst this
          exact h1 hu
      · exact hp_inj hk
    · rintro ⟨k, hk⟩
      dsimp [p_base] at hk
      split_ifs at hk with h1
      · rcases lem1 k h1 with hq | ⟨u, hu, hq⟩
        · apply hst
          have : s = t := by linear_combination hk + hq
          exact this
        · apply ht_notin ⟨u, ?_⟩
          have : p u = t := by linear_combination hk + hq
          exact this
      · exact ht_notin ⟨k, hk⟩
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · dsimp [p']
      rw [Fin.snoc_last]
      exact ht
    · dsimp [p']
      rw [Fin.snoc_castSucc]
      dsimp [p_base]
      split_ifs with h1
      · rcases lem1 k h1 with hq | ⟨u, hu, hq⟩
        · have : h - q k = s := by linear_combination -hq
          rw [this]; exact hs
        · have : h - q k = p u := by linear_combination -hq
          rw [this]; exact hp_mem u
      · exact hp_mem k
  · have hq'_eq : (fun i : Fin (j + 1) => p' i + a i) = Fin.snoc q_base (h - s) := by
      ext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · dsimp [p', q_base]
        rw [Fin.snoc_last, Fin.snoc_last]
        dsimp [h]
        ring
      · dsimp [p', q_base]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        dsimp [p_base, q]
        split_ifs <;> ring
    rw [hq'_eq, Fin.snoc_injective_iff]
    refine ⟨?_, ?_⟩
    · intro k1 k2 hk
      dsimp [q_base] at hk
      split_ifs at hk with h1 h2 h2
      · have hp : p k1 = p k2 := by linear_combination -hk
        exact hp_inj hp
      · exfalso
        have hq : q k2 = h - p k1 := hk.symm
        have : k2 ∈ S := lem2 k1 h1 k2 hq
        exact h2 this
      · exfalso
        have hq : q k1 = h - p k2 := hk
        have : k1 ∈ S := lem2 k2 h2 k1 hq
        exact h1 this
      · exact hp_out hk
    · rintro ⟨k, hk⟩
      dsimp [q_base] at hk
      split_ifs at hk with h1
      · exfalso
        have : p k = s := by linear_combination -hk
        exact hs_notin ⟨k, this⟩
      · exfalso
        have hq : q k = h - s := hk
        have : k ∈ S := ⟨k, hq, Relation.ReflTransGen.refl⟩
        exact h1 this
