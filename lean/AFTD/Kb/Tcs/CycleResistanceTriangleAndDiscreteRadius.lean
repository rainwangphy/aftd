import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCycleMeanHitQuadratic
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_resistance_triangle_and_discrete_radius

Topic: graphs   Node: 88b1668ad0b4

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

The cyclic effective-resistance formula is symmetric, obeys the triangle inequality and is bounded by floor(g²/4)/g.
-/

namespace CycleMetric

def R (g : ℕ) (v w : Fin g) : ℚ :=
  let d : ℚ := (v-w).val
  d*((g:ℚ)-d)/g

theorem symm (g : ℕ) (hg : 0<g) (v w : Fin g) : R g v w=R g w v := by
  letI : NeZero g := ⟨hg.ne'⟩
  by_cases h : v=w
  · subst w; rfl
  · have he : (w-v).val=g-(v-w).val := by
      have hn : v-w≠0 := sub_ne_zero.mpr h
      have hv : (v-w).val≠0 := fun e => hn (Fin.ext (by simpa using e))
      rw [show w-v= -(v-w) by abel,Fin.val_neg',Nat.mod_eq_of_lt (by omega)]
    have hd := (v-w).isLt
    simp only [R,he,Nat.cast_sub hd.le]
    ring

theorem tri (g : ℕ) (hg : 0<g) (x y z : Fin g) : R g x z ≤ R g x y+R g y z := by
  letI : NeZero g := ⟨hg.ne'⟩
  let d := x-y
  let e := y-z
  have he : x-z=d+e := by dsimp [d,e]; abel
  have hg' : 0<(g:ℚ) := by exact_mod_cast hg
  change ((x-z).val:ℚ)*((g:ℚ)-(x-z).val)/g ≤
    (d.val:ℚ)*((g:ℚ)-d.val)/g+(e.val:ℚ)*((g:ℚ)-e.val)/g
  rw [he,Fin.val_add_eq_ite,←add_div]
  apply (div_le_div_iff_of_pos_right hg').2
  split_ifs with hh
  · rw [Nat.cast_sub hh,Nat.cast_add]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show (d.val:ℚ)≤g by exact_mod_cast d.isLt.le))
      (sub_nonneg.mpr (show (e.val:ℚ)≤g by exact_mod_cast e.isLt.le))]
  · rw [Nat.cast_add]; nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) d.val) (Nat.cast_nonneg (α:=ℚ) e.val)]

theorem radius (g : ℕ) (hg : 0<g) (x y : Fin g) :
    0 ≤ R g x y ∧ R g x y ≤ ((g*g/4:ℕ):ℚ)/g := by
  let d := (x-y).val
  have hd : d≤g := (x-y).isLt.le
  have h : 4*(d*(g-d)) ≤ g*g := by
    have hh : (4:ℤ)*(d*((g:ℤ)-d)) ≤ (g:ℤ)*g := by nlinarith only [sq_nonneg ((g:ℤ)-2*d)]
    exact_mod_cast (by simpa only [←Nat.cast_sub hd] using hh :
      (4:ℤ)*(d*((g-d:ℕ):ℤ)) ≤ (g:ℤ)*g)
  have h' : d*(g-d) ≤ g*g/4 := by omega
  change 0 ≤ (d:ℚ)*((g:ℚ)-d)/g ∧ _ ≤ _
  rw [←Nat.cast_sub hd,←Nat.cast_mul]
  constructor
  · positivity
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h') (by positivity)

end CycleMetric

theorem cycle_resistance_triangle_and_discrete_radius (g : ℕ) (hg : 3≤g) (x y z : Fin g) :
    CycleMetric.R g x y=CycleMetric.R g y x ∧ 0≤CycleMetric.R g x y ∧
      CycleMetric.R g x y≤((g*g/4:ℕ):ℚ)/g ∧ CycleMetric.R g x z≤CycleMetric.R g x y+CycleMetric.R g y z := by
  exact ⟨CycleMetric.symm g (by omega) x y,(CycleMetric.radius g (by omega) x y).1,
    (CycleMetric.radius g (by omega) x y).2,CycleMetric.tri g (by omega) x y z⟩
