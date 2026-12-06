import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSpliceSparseDensityPolynomialMargin
import AFTD.Kb.Tcs.HittingSpliceMixedFiniteLowerBound

/-!
# cycle_two_arm_splice_margin_covers_large_parameters

Topic: graphs   Node: 0ba47e25f551

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For all g≥3 and 1≤a≤b, the common-root lower estimates exceed the two-root radius charge outside the box g≤9 and b≤9.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
namespace CycleMargin

def base (g a b : ℚ) : ℚ := 4*g*a*(a+1)*(a+2-3*b)
def extra (g a : ℚ) : ℚ := 12*g*(g-1)*a*(a+1)-4*a*g*(g^2-1)
def penalty (g a b : ℚ) : ℚ := a*b*(3*g+2*b)*g/4
def gap (g a b c : ℚ) : ℚ := base g a b+12*(g-1)*c-12*penalty g a b
abbrev Good (g a b c : ℚ) := 0<gap g a b c ∨ 0<gap g a b c+extra g a
abbrev Small (g b : ℕ) := g≤9 ∧ b≤9

abbrev Far (x y z : ℕ) := Good x y (x+y+z : ℕ) (SpliceMargin.far x y (x+z : ℕ)/3)
abbrev Mid (x y z : ℕ) := Good (x+y : ℕ) (y+z : ℕ) (x+y+z : ℕ)
    (SpliceMargin.middle (x+y : ℕ) (y+z : ℕ) x/3)
abbrev Near (x y z : ℕ) := Good (x+y+z : ℕ) x (x+y : ℕ)
    ((x:ℚ)*(x+y)*((x:ℚ)+y+z+(x+y)-1))

def floor (g a b : ℕ) : ℚ :=
  if g≤b then SpliceFinite.mixedFloor g a b else (a:ℚ)*b*((g:ℚ)+b-1)
end CycleMargin

open CycleMargin
namespace CycleClosed
theorem farBox : ∀ x y z : Fin 10, 3≤x.val → 1≤y.val → Far x y z ∨ Small (x.val) (x.val+y.val+z.val) := by
  decide +kernel
theorem far (x y z : ℕ) (h0 : 3≤x) (h1 : 1≤y) :
    Far x y z ∨ Small (x) (x+y+z) := by
  by_cases hx : 10 ≤ x
  · left
    right
    obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ x by omega)
    obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y by omega)
    simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
    push_cast
    ring_nf
    positivity
  by_cases hy : 10 ≤ y
  · left
    right
    obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ x by omega)
    obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ y by omega)
    simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
    push_cast
    ring_nf
    positivity
  by_cases hz : 10 ≤ z
  · left
    right
    obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ x by omega)
    obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y by omega)
    obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ z by omega)
    simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
    push_cast
    ring_nf
    positivity
  exact farBox ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ h0 h1

end CycleClosed

open CycleMargin
namespace CycleClosed
theorem midBox : ∀ x y z : Fin 10, 3≤x.val+y.val → 1≤y.val → Mid x y z ∨ Small (x.val+y.val) (x.val+y.val+z.val) := by
  decide +kernel
theorem mid (x y z : ℕ) (h0 : 3≤x+y) (h1 : 1≤y) :
    Mid x y z ∨ Small (x+y) (x+y+z) := by
  by_cases hx : 10 ≤ x
  · left
    right
    obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ x by omega)
    obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y by omega)
    simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
    push_cast
    ring_nf
    positivity
  by_cases hy : 10 ≤ y
  · left
    right
    obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ y by omega)
    simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
    push_cast
    ring_nf
    positivity
  by_cases hz : 10 ≤ z
  · by_cases hxx : 2≤x
    · left
      right
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ x by omega)
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y by omega)
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ z by omega)
      simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
      push_cast
      ring_nf
      positivity
    by_cases hxy : 1≤x
    · left
      right
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ y by omega)
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ z by omega)
      simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
      push_cast
      ring_nf
      positivity
    left
    right
    obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ y by omega)
    obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ z by omega)
    simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
    push_cast
    ring_nf
    positivity
  exact midBox ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ h0 h1

end CycleClosed

open CycleMargin
namespace CycleClosed
theorem nearBox : ∀ x y z : Fin 10, 3≤x.val+y.val+z.val → 1≤x.val → 1≤z.val → Near x y z ∨ Small (x.val+y.val+z.val) (x.val+y.val) := by
  decide +kernel
theorem near (x y z : ℕ) (h0 : 3≤x+y+z) (h1 : 1≤x) (h2 : 1≤z) :
    Near x y z ∨ Small (x+y+z) (x+y) := by
  by_cases hy : 10 ≤ y
  · left
    left
    obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
    obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ y by omega)
    obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ z by omega)
    simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
    push_cast
    ring_nf
    positivity
  by_cases hz : 10 ≤ z
  · left
    left
    obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
    obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ z by omega)
    simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra,SpliceMargin.far,SpliceMargin.middle,SpliceMargin.cubic]
    push_cast
    ring_nf
    positivity
  by_cases hx : 10 ≤ x
  · left; right
    obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ x by omega)
    interval_cases z <;> simp only [CycleMargin.gap,CycleMargin.base,CycleMargin.penalty,CycleMargin.extra] <;> push_cast <;> ring_nf <;> positivity
  exact nearBox ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ h0 h1 h2

end CycleClosed

open CycleMargin

theorem cycle_two_arm_splice_margin_covers_large_parameters (g a b : ℕ) (hg : 3≤g) (ha : 1≤a) (hab : a≤b) :
    Good g a b (CycleMargin.floor g a b) ∨ Small g b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hab
  by_cases hf : g≤x
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hf
    have h := CycleClosed.far g a z hg ha
    have he := SpliceMargin.eval_far g a (g+z) (by omega)
    rw [CycleMargin.floor,if_pos (by omega)]
    have hc : SpliceFinite.mixedFloor g a (a+(g+z))=SpliceMargin.far g a (g+z:ℕ)/3 := by linarith only [he]
    rw [hc]
    simpa only [Far,show a+(g+z)=g+a+z by omega] using h
  · by_cases hm : g≤a+x
    · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show x≤g by omega)
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show y≤a by omega)
      have h := CycleClosed.mid x y z hg (by omega)
      have he := SpliceMargin.eval_middle (x+y) (y+z) x (by omega) hm
      rw [CycleMargin.floor,if_pos hm]
      have hc : SpliceFinite.mixedFloor (x+y) (y+z) (y+z+x)=SpliceMargin.middle (x+y:ℕ) (y+z:ℕ) x/3 := by linarith only [he]
      rw [hc]
      simpa only [Mid,show y+z+x=x+y+z by omega] using h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show a+x≤g by omega)
      have h := CycleClosed.near a x z hg ha (by omega)
      rw [CycleMargin.floor,if_neg hm]; simpa only [Near,Nat.cast_add] using h
