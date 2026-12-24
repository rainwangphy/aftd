import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrescribedTwoExtension
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_prescribed_two_obstruction

Topic: fair_division   Node: 9f183cc9d90b

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/pivot.md, experiments 76652,76658. Extends the (4,3,1) case of arXiv:2502.05141 Theorem 3. Compare arXiv:2612.31277 §4.

For every natural q on goods of type Fin q ⊕ Fin 3 there are q+1 pairwise disjoint classes indexed by Option (Fin q) with monotone self-dual rules. For every assignment of a winning finite set to each rule, even allowing overlap between the assigned sets, at most one good is outside all the assigned sets.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsPivot
open Finset
open scoped Classical
noncomputable section
variable {q : ℕ}

def triple (q : ℕ) : Finset (Fin q ⊕ Fin 3) := univ.image Sum.inr
def area : Option (Fin q) → Finset (Fin q ⊕ Fin 3)
  | some i => {Sum.inl i}
  | none => triple q
def ask : Option (Fin q) → Finset (Fin q ⊕ Fin 3) → Prop
  | some i => fun S => Sum.inl i ∈ S
  | none => fun S => 2 ≤ (triple q ∩ S).card

lemma tripcard (q : ℕ) : (triple q).card = 3 := by
  rw [triple,card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]

lemma areas (q : ℕ) : Pairwise fun i j : Option (Fin q) => Disjoint (area i) (area j) := by
  intro i j n
  cases i <;> cases j <;> simp_all [area,triple,disjoint_left]

lemma ask_self (q : ℕ) (i : Option (Fin q)) : mms_self_dual (area i) (ask i) := by
  cases i with
  | some i => exact ⟨fun _ _ a b => a b,fun S => by simp [area,ask]⟩
  | none =>
    constructor
    · intro S T a b
      exact b.trans (card_le_card (inter_subset_inter Subset.rfl a))
    intro S
    simp only [ask,area,inter_eq_right.mpr (show triple q \ S ⊆ triple q from sdiff_subset)]
    have eq := card_sdiff_add_card_inter (triple q) S
    rw [tripcard] at eq
    omega
end
end MmsPivot

theorem mms_prescribed_two_obstruction (q : ℕ) :
    let α := Fin q ⊕ Fin 3
    ∃ (D : Option (Fin q) → Finset α) (R : Option (Fin q) → Finset α → Prop),
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      (∀ i, mms_self_dual (D i) (R i)) ∧
      ∀ (B : Option (Fin q) → Finset α), (∀ i, R i (B i)) →
        (∀ x y : α, (∀ i, x ∉ B i) → (∀ i, y ∉ B i) → x = y) := by
  open MmsPivot Finset in
    refine ⟨area,ask,areas q,ask_self q,?_⟩
    intro B w x y u v
    have inside (z : Fin q ⊕ Fin 3) (f : ∀ i, z ∉ B i) : z ∈ triple q \ B none := by
      refine mem_sdiff.mpr ⟨?_,f none⟩
      cases z with
      | inl i => exact (f (some i) (w (some i))).elim
      | inr i => exact mem_image_of_mem Sum.inr (mem_univ i)
    have a := card_sdiff_add_card_inter (triple q) (B none)
    rw [tripcard] at a
    have h : 2 ≤ (triple q ∩ B none).card := w none
    exact card_le_one.mp (show (triple q \ B none).card ≤ 1 by omega) x (inside x u) y (inside y v)
