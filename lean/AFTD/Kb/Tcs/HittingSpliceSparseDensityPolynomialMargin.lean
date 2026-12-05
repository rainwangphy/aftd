import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSpliceMixedFiniteLowerBound

/-!
# hitting_splice_sparse_density_polynomial_margin

Topic: graphs   Node: 6161883a146e

Provenance: helper lemma. Finite path-pair and mixed-potential estimates for the rooted hitting-time splice question OP-3055, following the index in arXiv:2611.34295 and AFTD’s rooted splice decomposition.

For integers 1≤a≤b, 1≤m≤min(a+b,4q) and q≥1, the sum of the signed path baseline, the affine switching correction and q times the explicit mixed lower bound is strictly positive.
-/

open SpliceFinite
namespace SpliceMargin

def scaled (m a b : ℚ) : ℚ := 4*a*(a+1)*(4*a+2-3*(a+b)) +
  12*(m-1)*a*(a+1)-4*a*(m^2-1)
def cubic (x : ℚ) : ℚ := x^3-x
def far (m a g : ℚ) : ℚ := 3*a*(a+g)*(2*m-1)+cubic (2*a+g-m)-cubic (g-m)
def middle (m a g : ℚ) : ℚ := 3*a*(a+g)*(2*m-1)+cubic (2*a+g-m)
def near (a g : ℚ) : ℚ := 3*a*(a+g)*(2*(a+g)-1)

theorem eval_far (m a g : ℕ) (h : m ≤ g) : 3*mixedFloor m a (a+g) = far m a g := by
  rw [mixedFloor,if_pos (by omega),show a+g-a-m=g-m by omega]
  unfold w far cubic
  rw [Nat.cast_sub (by omega : m ≤ a+(a+g)),Nat.cast_sub h]; push_cast; ring

theorem eval_middle (m a g : ℕ) (h : g ≤ m) (hb : m ≤ a+g) :
    3*mixedFloor m a (a+g) = middle m a g := by
  rw [mixedFloor,if_pos hb,show a+g-a-m=0 by omega]
  unfold w middle cubic
  rw [Nat.cast_sub (by omega : m ≤ a+(a+g))]; push_cast; ring

theorem eval_near (m a g : ℕ) (hb : a+g < m) : 3*mixedFloor m a (a+g) = near a g := by
  rw [mixedFloor,if_neg (by omega)]; unfold near; push_cast; ring

theorem far_large (m a g : ℕ) (hm : 4 ≤ m) (ha : 1 ≤ a) (hg : m ≤ g) :
    0 < scaled m a (a+g) + far m a g := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold scaled far cubic; push_cast; ring_nf; positivity

theorem far_small (m a g : ℕ) (hm : 0 < m) (hm' : m < 4) (ha : 1 ≤ a) (hg : m ≤ g) :
    0 < (m:ℚ)*scaled m a (a+g) + 4*far m a g := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le ha
  interval_cases m <;> unfold scaled far cubic <;> push_cast <;> ring_nf <;> positivity

theorem middle_large (m a g : ℕ) (hm : 4 ≤ m) (hg : g < m) (hb : m ≤ a+g) :
    0 < scaled m a (a+g) + middle m a g := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hg.le
  have hx : 1 ≤ x := by omega
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show x ≤ a by omega)
  by_cases hl : 4 ≤ x
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hl
    unfold scaled middle cubic; push_cast; ring_nf; positivity
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 4-x ≤ g by omega)
    rw [hz]
    interval_cases x <;> norm_num [scaled,middle,cubic] <;> push_cast <;> ring_nf <;> positivity

theorem middle_small (m a g : ℕ) (hm : 0 < m) (hm' : m < 4) (hg : g < m) (hb : m ≤ a+g) :
    0 < (m:ℚ)*scaled m a (a+g) + 4*middle m a g := by
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show m-g ≤ a by omega)
  rw [hy]
  interval_cases m <;> interval_cases g <;> norm_num [scaled,middle,cubic] <;> push_cast <;> ring_nf <;> positivity

theorem near_all (m a g : ℕ) (hb : a+g < m) (ht : m ≤ a+(a+g)) :
    0 < scaled m a (a+g) + near a g := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb.le
  have hx : 1 ≤ x := by omega
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show x ≤ a by omega)
  by_cases h : x ≤ g
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
    by_cases hz : 2 ≤ z
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hz
      unfold scaled near; push_cast; ring_nf; positivity
    · interval_cases z <;> unfold scaled near <;> push_cast <;> ring_nf <;> positivity
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show g+1 ≤ x by omega)
    by_cases hg : 2 ≤ g
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hg
      unfold scaled near; push_cast; ring_nf; positivity
    · interval_cases g <;> unfold scaled near <;> push_cast <;> ring_nf <;> positivity

end SpliceMargin

open SpliceMargin

theorem hitting_splice_sparse_density_polynomial_margin (m a b q : ℕ) (hm : 0 < m) (hq : 0 < q) (ha : 1 ≤ a) (hab : a ≤ b)
    (ht : m ≤ a+b) (hd : m ≤ 4*q) :
    0 < (m:ℚ)/12*scaled m a b + (q:ℚ)*mixedFloor m a b := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hab
  have hF := (floor_pos m a (a+g) hm ha (by omega)).le
  have liftFrac (d : ℚ) (h : 3*mixedFloor m a (a+g)=d) (hp : 0 < scaled m a (a+g)+d) :
      0 < (m:ℚ)/12*scaled m a (a+g) + (q:ℚ)*mixedFloor m a (a+g) := by
    rw [← h] at hp
    have h₁ := mul_pos (Nat.cast_pos.mpr hm : (0:ℚ) < m) hp
    have h₂ := mul_nonneg (sub_nonneg.mpr (show (m:ℚ) ≤ 4*q by exact_mod_cast hd)) hF
    nlinarith only [h₁,h₂]
  have liftOne (d : ℚ) (h : 3*mixedFloor m a (a+g)=d) (hp : 0 < (m:ℚ)*scaled m a (a+g)+4*d) :
      0 < (m:ℚ)/12*scaled m a (a+g) + (q:ℚ)*mixedFloor m a (a+g) := by
    rw [← h] at hp
    have h₁ := mul_nonneg (sub_nonneg.mpr (show (1:ℚ) ≤ q by exact_mod_cast hq)) hF
    nlinarith only [hp,h₁]
  rw [Nat.cast_add]
  by_cases hf : m ≤ g
  · by_cases h : 4 ≤ m
    · exact liftFrac _ (eval_far m a g hf) (far_large m a g h ha hf)
    · exact liftOne _ (eval_far m a g hf) (far_small m a g hm (by omega) ha hf)
  · by_cases hb : m ≤ a+g
    · have hg : g < m := by omega
      by_cases h : 4 ≤ m
      · exact liftFrac _ (eval_middle m a g hg.le hb) (middle_large m a g h hg hb)
      · exact liftOne _ (eval_middle m a g hg.le hb) (middle_small m a g hm (by omega) hg hb)
    · exact liftFrac _ (eval_near m a g (by omega)) (near_all m a g (by omega) ht)
