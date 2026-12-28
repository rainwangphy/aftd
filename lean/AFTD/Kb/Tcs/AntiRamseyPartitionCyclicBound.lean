import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.IsRainbowZeroSumFree

/-!
# anti_ramsey_partition_cyclic_bound

Topic: combinatorics   Node: 69e6c02e1b1a

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates.

For m at least three, a colour sequence indexed by the positive integers below m which is invariant under taking opposites and has no rainbow triple of positive indices summing to m uses at most the rainbow-zero-sum-free number of colours.
-/

namespace ARZero

open Finset

variable {m c : ℕ}

lemma add_choice [NeZero m] (p : ℕ → Fin c)
    (hp : ∀ a b : ℕ, 0 < a → 0 < b → a + b = m → p a = p b)
    (ht : ∀ a b d : ℕ, 0 < a → 0 < b → 0 < d → a + b + d = m →
      p a = p b ∨ p a = p d ∨ p b = p d)
    (x y : ZMod m) (hx : x ≠ 0) (hy : y ≠ 0) (hd : p x.val ≠ p y.val) :
    x + y ≠ 0 ∧ (p (x + y).val = p x.val ∨ p (x + y).val = p y.val) := by
  have h₁ := ZMod.val_pos.mpr hx
  have h₂ := ZMod.val_pos.mpr hy
  have h₃ := ZMod.val_lt x
  have h₄ := ZMod.val_lt y
  rcases lt_trichotomy (x.val + y.val) m with h | h | h
  · have hv := ZMod.val_add_of_lt h
    refine ⟨ZMod.val_pos.mp (by omega), ?_⟩
    have he := hp (x + y).val (m - (x + y).val) (by omega) (by omega) (by omega)
    rcases ht x.val y.val (m - (x + y).val) h₁ h₂ (by omega) (by omega) with t | t | t
    · exact (hd t).elim
    · exact Or.inl (he.trans t.symm)
    · exact Or.inr (he.trans t.symm)
  · exact (hd (hp _ _ h₁ h₂ h)).elim
  · have hv := ZMod.val_add_of_le h.le
    refine ⟨ZMod.val_pos.mp (by omega), ?_⟩
    have e₁ := hp x.val (m - x.val) h₁ (by omega) (by omega)
    have e₂ := hp y.val (m - y.val) h₂ (by omega) (by omega)
    have hh := ht (m - x.val) (m - y.val) (x + y).val (by omega) (by omega)
      (by omega) (by omega)
    rw [← e₁, ← e₂] at hh
    rcases hh with t | t | t
    · exact (hd t).elim
    · exact Or.inl t.symm
    · exact Or.inr t.symm

/-- A nonempty sum of distinct colours inherits a summand's colour and stays nonzero. -/
lemma sum_choice (p : ℕ → Fin c)
    (merge : ∀ x y : ZMod m, x ≠ 0 → y ≠ 0 → p x.val ≠ p y.val →
      x + y ≠ 0 ∧ (p (x + y).val = p x.val ∨ p (x + y).val = p y.val))
    (S : Finset {x : ZMod m // x ≠ 0}) (hne : S.Nonempty)
    (hi : ∀ x ∈ S, ∀ y ∈ S, p x.val.val = p y.val.val → x = y) :
    (∑ x ∈ S, x.val) ≠ 0 ∧ ∃ x ∈ S, p (∑ y ∈ S, y.val).val = p x.val.val := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty hne).elim
  | @insert a S ha ih =>
    rw [sum_insert ha]
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      rw [sum_empty, add_zero]
      exact ⟨a.property, a, mem_insert_self _ _, rfl⟩
    · have hi' : ∀ x ∈ S, ∀ y ∈ S, p x.val.val = p y.val.val → x = y :=
        fun x hx y hy => hi x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
      obtain ⟨hn, b, hb, he⟩ := ih hS hi'
      have hd : p a.val.val ≠ p (∑ y ∈ S, y.val).val := by
        intro eq
        have hab := hi a (mem_insert_self _ _) b (mem_insert_of_mem hb) (eq.trans he)
        exact ha (hab.symm ▸ hb)
      obtain ⟨hz, hh⟩ := merge _ _ a.property hn hd
      refine ⟨hz, ?_⟩
      rcases hh with h | h
      · exact ⟨a, mem_insert_self _ _, h⟩
      · exact ⟨b, mem_insert_of_mem hb, h.trans he⟩

end ARZero

theorem anti_ramsey_partition_cyclic_bound {m c : ℕ} (hm : 3 ≤ m) (p : ℕ → Fin c)
    (hp : ∀ a b : ℕ, 0 < a → 0 < b → a + b = m → p a = p b)
    (ht : ∀ a b d : ℕ, 0 < a → 0 < b → 0 < d → a + b + d = m →
      p a = p b ∨ p a = p d ∨ p b = p d) :
    ((Finset.Ico 1 m).image p).card ≤ rainbow_zero_sum_free_number m := by
  classical
  let : NeZero m := ⟨by omega⟩
  let I := (Finset.Ico 1 m).image p
  let e : ↥I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  let q : {x : ZMod m // x ≠ 0} → ↥I := fun x =>
    ⟨p x.val.val, Finset.mem_image.mpr ⟨x.val.val,
      Finset.mem_Ico.mpr ⟨ZMod.val_pos.mpr x.property, ZMod.val_lt x.val⟩, rfl⟩⟩
  have hq : Function.Surjective q := by
    intro i
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (show i.val ∈ (Finset.Ico 1 m).image p
      from i.property)
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp ha
    have hv := ZMod.val_natCast_of_lt h₂
    have hn : (a : ZMod m) ≠ 0 := ZMod.val_pos.mp (hv.symm ▸ h₁)
    refine ⟨⟨(a : ZMod m), hn⟩, Subtype.ext ?_⟩
    change p (a : ZMod m).val = i.val
    exact (congrArg p hv).trans he
  unfold rainbow_zero_sum_free_number
  apply le_csSup
  · refine ⟨Fintype.card {x : ZMod m // x ≠ 0}, ?_⟩
    rintro n ⟨f, hf, _⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f hf
  · refine ⟨e ∘ q, e.surjective.comp hq, ?_⟩
    rintro ⟨S, hS, hz, hi⟩
    refine (ARZero.sum_choice p (ARZero.add_choice p hp ht) S hS ?_).1 hz
    intro x hx y hy hxy
    exact hi hx hy (congrArg e (show q x = q y from Subtype.ext hxy))
