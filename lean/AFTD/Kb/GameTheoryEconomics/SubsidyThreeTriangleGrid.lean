import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# subsidy_three_triangle_grid

Topic: fair_division   Node: b9ad1804b796

Provenance: helper lemma. OP-4525, IN-2862. Cut grid proof for three monotone valuations.

Label pairs of integer cuts 0 ≤ a ≤ b ≤ m by 0, 1 or 2, forbidding the label of each zero length segment. Some elementary triangle on the increasing diagonal triangulation has three distinct labels.
-/

namespace SubsidyGrid

def edge (x y : Fin 3) : ℤ :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -1 else 0

def walk (f : ℕ → ℕ → Fin 3) (b : ℕ) : ℕ → ℤ
  | 0 => 0
  | a+1 => walk f b a + edge (f a b) (f (a+1) b)

lemma miss : ∀ x y z : Fin 3,
    ¬ Function.Injective (![x,y,z] : Fin 3 → Fin 3) →
    edge x z = edge x y + edge y z := by
  unfold Function.Injective
  decide

lemma side : ∀ x y : Fin 3, (x ≠ 0 → y ≠ 0 → edge x y = 0) ∧
    (x ≠ 1 → y ≠ 1 → edge x y = 0) := by decide

lemma top : ∀ x y z : Fin 3, x ≠ 2 → y ≠ 2 → z ≠ 2 →
    edge x z = edge x y + edge y z := by decide

lemma ends : ∀ x y : Fin 3, x ≠ 0 → x ≠ 2 → y ≠ 1 → y ≠ 2 → edge x y = -1 := by decide

end SubsidyGrid

theorem subsidy_three_triangle_grid (m : ℕ) (f : ℕ → ℕ → Fin 3)
    (hl : ∀ b ≤ m, f 0 b ≠ 0) (hd : ∀ a ≤ m, f a a ≠ 1) (ht : ∀ a ≤ m, f a m ≠ 2) :
    ∃ a b : ℕ, a ≤ b ∧ b < m ∧
      (Function.Injective (![f a b, f a (b+1), f (a+1) (b+1)] : Fin 3 → Fin 3) ∨
        (a < b ∧ Function.Injective (![f a b, f (a+1) b, f (a+1) (b+1)] : Fin 3 → Fin 3))) := by
  by_contra bad
  have up (a b : ℕ) (ha : a ≤ b) (hb : b < m) :
      SubsidyGrid.edge (f a b) (f (a+1) (b+1)) =
      SubsidyGrid.edge (f a b) (f a (b+1)) + SubsidyGrid.edge (f a (b+1)) (f (a+1) (b+1)) :=
    SubsidyGrid.miss _ _ _ (fun h => bad ⟨a,b,ha,hb,Or.inl h⟩)
  have low (a b : ℕ) (ha : a < b) (hb : b < m) :
      SubsidyGrid.edge (f a b) (f (a+1) (b+1)) =
      SubsidyGrid.edge (f a b) (f (a+1) b) + SubsidyGrid.edge (f (a+1) b) (f (a+1) (b+1)) :=
    SubsidyGrid.miss _ _ _ (fun h => bad ⟨a,b,ha.le,hb,Or.inr ⟨ha,h⟩⟩)
  have shift (b : ℕ) (hb : b < m) (a : ℕ) (ha : a ≤ b) :
      SubsidyGrid.walk f (b+1) a =
        SubsidyGrid.walk f b a + SubsidyGrid.edge (f a b) (f a (b+1)) := by
    induction a with
    | zero =>
      rw [(SubsidyGrid.side _ _).1 (hl b hb.le) (hl (b+1) hb)]
      simp [SubsidyGrid.walk]
    | succ a ih =>
      rw [SubsidyGrid.walk, SubsidyGrid.walk, ih (by omega)]
      linarith only [up a b (by omega) hb, low a b ha hb]
  have flat (b : ℕ) (hb : b ≤ m) : SubsidyGrid.walk f b b = 0 := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [SubsidyGrid.walk, shift b hb b le_rfl, ih (by omega)]
      linarith only [up b b le_rfl hb, (SubsidyGrid.side _ _).2 (hd b (by omega)) (hd (b+1) hb)]
  have last (a : ℕ) (ha : a ≤ m) :
      SubsidyGrid.walk f m a = SubsidyGrid.edge (f 0 m) (f a m) := by
    induction a with
    | zero =>
      rw [(SubsidyGrid.side _ _).1 (hl m le_rfl) (hl m le_rfl)]
      rfl
    | succ a ih =>
      rw [SubsidyGrid.walk, ih (by omega)]
      exact (SubsidyGrid.top _ _ _ (ht 0 (Nat.zero_le _)) (ht a (by omega)) (ht (a+1) ha)).symm
  have h := last m le_rfl
  rw [flat m le_rfl, SubsidyGrid.ends _ _ (hl m le_rfl) (ht 0 (Nat.zero_le _))
    (hd m le_rfl) (ht m le_rfl)] at h
  norm_num at h
