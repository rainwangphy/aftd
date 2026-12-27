import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_four_lower_crossing_parity

Topic: fair_division   Node: 6dde503f400d

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . AFTD campaign on four agents, parity method for three common rankings and a two-level observer. Under propagation the indicator is a sum of functions each forgetting one marker.

With four strictly ordered base scores, suppose only the two middle slots can be the unused pivot of a crossing of three moves, and any such crossing forces all moves to cross both middle levels. The mod-two indicator of a crossing has zero pairing with every array summing to zero on each line.
-/

namespace EfLower
open EfBox Finset

abbrev Item := Fin 3

/-- The score in slot s, before and after adding mover i, straddles the pivot score. -/
def across (b : Col → ℝ) (u : Item → Col → ℝ) (i : Item) (s p : Col) : Prop :=
  (b s < b p ∧ b p < u i s) ∨ (u i s < b p ∧ b p < b s)

/-- The three destinations are x,y,z in mover order. -/
def crossing (b : Col → ℝ) (u : Item → Col → ℝ) (x y z p : Col) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ across b u 0 x p ∧ across b u 1 y p ∧ across b u 2 z p

def spread (b : Col → ℝ) (u : Item → Col → ℝ) : Prop :=
  ∀ i, b 2 < u i 0 ∧ b 2 < u i 1 ∧ u i 2 < b 1 ∧ u i 3 < b 1

noncomputable def indicator (b : Col → ℝ) (u : Item → Col → ℝ) (x y z : Col) : Bit := by
  classical
  exact if ∃ p, crossing b u x y z p then 1 else 0

def shape (x y z p : Col) :=
  (p = 1 ∨ p = 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ p ∧ y ≠ p ∧ z ≠ p

def ends (x y : Col) : Bit := if (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) then 1 else 0

lemma minor : ∀ x y z : Col, (∃ p, shape x y z p) ↔
    ends x y + ends x z + ends y z = 1 := by
  unfold shape
  decide +kernel

lemma missing {b : Col → ℝ} {u : Item → Col → ℝ} {i : Item} {s p : Col}
    (h : across b u i s p) : s ≠ p := by
  rintro rfl
  rcases h with h|h
  · exact (lt_irrefl _) h.1
  exact (lt_irrefl _) h.2

lemma all_across {b : Col → ℝ} {u : Item → Col → ℝ}
    (hb : StrictMono b) (hu : spread b u) (i : Item)
    (s p : Col) (h : p = 1 ∨ p = 2) (ne : s ≠ p) : across b u i s p := by
  obtain ⟨a,c,d,e⟩ := hu i
  have h01 := hb (show (0 : Col) < 1 by decide)
  have h12 := hb (show (1 : Col) < 2 by decide)
  have h23 := hb (show (2 : Col) < 3 by decide)
  rcases h with rfl|rfl
  · fin_cases s
    · exact Or.inl ⟨h01,h12.trans a⟩
    · exact (ne rfl).elim
    · exact Or.inr ⟨d,h12⟩
    exact Or.inr ⟨e,h12.trans h23⟩
  fin_cases s
  · exact Or.inl ⟨h01.trans h12,a⟩
  · exact Or.inl ⟨h12,c⟩
  · exact (ne rfl).elim
  exact Or.inr ⟨e.trans h12,h23⟩

lemma indicator_eq {b : Col → ℝ} {u : Item → Col → ℝ}
    (hb : StrictMono b) (hu : spread b u)
    (mid : ∀ x y z p, crossing b u x y z p → p = 1 ∨ p = 2)
    (x y z : Col) : indicator b u x y z = ends x y + ends x z + ends y z := by
  classical
  have eq : (∃ p, crossing b u x y z p) ↔ ends x y + ends x z + ends y z = 1 := by
    rw [← minor]
    constructor
    · rintro ⟨p,h⟩
      have hp := mid _ _ _ _ h
      obtain ⟨xy,xz,yz,hx,hy,hz⟩ := h
      exact ⟨p,hp,xy,xz,yz,missing hx,missing hy,missing hz⟩
    rintro ⟨p,hp,xy,xz,yz,xp,yp,zp⟩
    exact ⟨p,xy,xz,yz,all_across hb hu 0 x p hp xp,
      all_across hb hu 1 y p hp yp,all_across hb hu 2 z p hp zp⟩
  unfold indicator
  split
  · rename_i h
    exact (eq.mp h).symm
  rename_i h
  have two : ∀ a : Bit, a = 1 ∨ a = 0 := by decide +kernel
  exact ((two _).resolve_left (mt eq.mpr h)).symm

lemma sum_minor (C : Triple Col)
    (hx : ∀ y z, ∑ x, C x y z = 0) (hy : ∀ x z, ∑ y, C x y z = 0)
    (hz : ∀ x y, ∑ z, C x y z = 0) :
    ∑ x, ∑ y, ∑ z, C x y z * (ends x y + ends x z + ends y z) = 0 := by
  have a : ∑ x, ∑ y, ∑ z, C x y z * ends x y = 0 := by
    simp only [← sum_mul,hz,zero_mul,sum_const_zero]
  have b : ∑ x, ∑ y, ∑ z, C x y z * ends x z = 0 := by
    apply sum_eq_zero
    intro x _
    rw [sum_comm]
    simp only [← sum_mul,hy,zero_mul,sum_const_zero]
  have c : ∑ x, ∑ y, ∑ z, C x y z * ends y z = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro y _
    rw [sum_comm]
    simp only [← sum_mul,hx,zero_mul,sum_const_zero]
  simp only [mul_add,sum_add_distrib,a,b,c,add_zero]

end EfLower

open EfBox EfLower

theorem ef1_four_lower_crossing_parity (b : Col → ℝ) (u : Fin 3 → Col → ℝ)
    (hb : StrictMono b)
    (mid : ∀ x y z p, crossing b u x y z p → p = 1 ∨ p = 2)
    (propagate : ∀ x y z p, crossing b u x y z p → (p = 1 ∨ p = 2) → spread b u)
    (C : Col → Col → Col → Bit)
    (hx : ∀ y z, ∑ x, C x y z = 0) (hy : ∀ x z, ∑ y, C x y z = 0)
    (hz : ∀ x y, ∑ z, C x y z = 0) :
    ∑ x, ∑ y, ∑ z, C x y z * indicator b u x y z = 0 := by
  classical
  by_cases hu : spread b u
  · simp only [indicator_eq hb hu mid]
    exact sum_minor C hx hy hz
  have none (x y z : Col) : ¬ ∃ p, crossing b u x y z p := by
    rintro ⟨p,h⟩
    exact hu (propagate _ _ _ _ h (mid _ _ _ _ h))
  simp only [indicator,none,if_false,mul_zero,Finset.sum_const_zero]
