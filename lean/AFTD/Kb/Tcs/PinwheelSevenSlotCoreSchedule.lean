import AFTD.Prelude

/-!
# pinwheel_seven_slot_core_schedule

Topic: algorithms   Node: 7f9b6d231a19

Provenance: helper lemma. The seven-slot team pattern in arXiv:2612.00099, Section 6, with round-robin agents.

Four agents of periods 3, 5, 5, 5 can cover every time slot except the multiples of seven, respecting all their period constraints.
-/

namespace PinwheelSevenTemplate

def periods : Fin 4 → ℕ := ![3,5,5,5]

def word : Fin 21 → Option (Fin 4) :=
  ![none, some 1, some 0, some 2, some 3, some 0, some 1,
    none, some 2, some 0, some 3, some 1, some 0, some 2,
    none, some 3, some 0, some 1, some 2, some 0, some 3]

def schedule (t : ℕ) : Option (Fin 4) := word ⟨t % 21, Nat.mod_lt _ (by decide)⟩

lemma word_none (r : Fin 21) : word r = none ↔ r.val % 7 = 0 := by
  fin_cases r <;> decide

lemma word_spacing : ∀ (r : Fin 21) (d : Fin 5) (i : Fin 4),
    0 < d.val → word r = some i →
    word ⟨(r.val + d.val) % 21, Nat.mod_lt _ (by decide)⟩ = some i →
      periods i ≤ d.val := by decide

theorem none_iff (t : ℕ) : schedule t = none ↔ ∃ j, 7*j = t := by
  rw [schedule,word_none]
  have hmod : (t % 21) % 7 = t % 7 := by omega
  rw [hmod, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j, by omega⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j, rfl⟩

theorem spacing (t u : ℕ) (i : Fin 4) (htu : t < u)
    (ht : schedule t = some i) (hu : schedule u = some i) :
    periods i ≤ u - t := by
  by_contra h
  have hmax : periods i ≤ 5 := by fin_cases i <;> decide
  have hd : u-t < 5 := by omega
  have hdpos : 0 < u-t := by omega
  have hu_mod : u % 21 = ((t % 21) + (u-t)) % 21 := by omega
  have hc := word_spacing ⟨t%21,Nat.mod_lt _ (by decide)⟩ ⟨u-t,hd⟩ i hdpos
  have h1 : word ⟨t%21,Nat.mod_lt _ (by decide)⟩ = some i := ht
  have h2 : word ⟨((t%21)+(u-t))%21,Nat.mod_lt _ (by decide)⟩ = some i := by
    simpa [schedule,hu_mod] using hu
  exact h (hc h1 h2)

end PinwheelSevenTemplate

theorem pinwheel_seven_slot_core_schedule :
    ∃ s : ℕ → Option (Fin 4),
      (∀ t, s t = none ↔ ∃ j, 7*j = t) ∧
      (∀ t u i, t < u → s t = some i → s u = some i →
        (![3,5,5,5] : Fin 4 → ℕ) i ≤ u-t) := by
  exact ⟨PinwheelSevenTemplate.schedule, PinwheelSevenTemplate.none_iff, PinwheelSevenTemplate.spacing⟩
