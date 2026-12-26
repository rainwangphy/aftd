import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# enum

Topic: fair_division   Node: e2433271576e

Provenance: helper lemma. OP-13 campaign experiments 79511 and 79513. Normalizing a weighted sum of capped utility deficits to have minimum 312 makes minimization of the weight product equivalent to maximizing that minimum for fixed geometric mean weight.

For integer additive rows (22,−21,−12,−9,−7), (28,−25,−1,−6,−8), (20,−27,−1,−12,−1), let the score be the sum of each agent’s positive utility deficit times a positive weight. Among weights making every complete assignment score at least 312, the product is uniquely minimized at (33,88,24). Some assignment achieves 312 there, and every assignment achieving this minimum fails EF1.
-/

namespace MannaWeights

theorem minimize (x y z : ℝ) (hx : 312 ≤ 16*x) (hy : 312 ≤ 12*y)
    (hz : 312 ≤ 13*z) (ha : 312 ≤ 8*x+2*z) (hb : 312 ≤ 3*y+2*z)
    (hc : 312 ≤ 7*x+4*y) :
    33*88*24 ≤ x*y*z ∧ (x*y*z ≤ 33*88*24 → x=33 ∧ y=88 ∧ z=24) := by
  have px : 0 ≤ x := by linarith only [hx]
  have py : 0 ≤ y := by linarith only [hy]
  have pz : 0 ≤ z := by linarith only [hz]
  have yz : 104 - 2*z/3 ≤ y := by linarith only [hb]
  have xmin : 39/2 ≤ x := by linarith only [hx]
  by_cases small : z ≤ 78
  · have xz : 39 - z/4 ≤ x := by linarith only [ha]
    have y0 : 0 ≤ 104 - 2*z/3 := by linarith only [small]
    have bound := mul_le_mul_of_nonneg_right (mul_le_mul xz yz y0 px) pz
    have q := mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 210-z by linarith only [small])
    have lo : 0 ≤ z-24 := by linarith only [hz]
    have extra := mul_nonneg lo q
    have gap : 69696 + 174*(z-24) ≤ x*y*z := by linarith only [bound,extra]
    refine ⟨by linarith only [gap,lo],?_⟩
    intro upper
    have ez : z = 24 := by linarith only [gap,lo,upper]
    have lx : 33 ≤ x := by linarith only [xz,ez]
    have ly : 88 ≤ y := by linarith only [yz,ez]
    rw [ez] at upper
    exact ⟨by linarith only [upper,lx,mul_le_mul_of_nonneg_left ly px],
           by linarith only [upper,ly,mul_le_mul_of_nonneg_right lx py],ez⟩
  have gt : 33*88*24 < x*y*z := by
    by_cases mid : z ≤ 96
    · have y0 : 0 ≤ 104 - 2*z/3 := by linarith only [mid]
      have bound := mul_le_mul_of_nonneg_right (mul_le_mul xmin yz y0 px) pz
      have q := mul_nonneg (show 0 ≤ z-78 by linarith only [small]) (sub_nonneg.mpr mid)
      linarith only [bound,q,mid]
    · have q := mul_nonneg (sub_nonneg.mpr xmin) (show 0 ≤ y-26 by linarith only [hy])
      have xy : 770 ≤ x*y := by linarith only [q,hc,hy]
      linarith only [mid,mul_le_mul_of_nonneg_right xy pz]
  exact ⟨gt.le,fun h => (gt.not_ge h).elim⟩

end MannaWeights

namespace MannaWeights
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
def u : Fin 3 → Fin 5 → ℤ :=
  ![![22,-21,-12,-9,-7],![28,-25,-1,-6,-8],![20,-27,-1,-12,-1]]
def val (a : Fin 5 → Fin 3) (i j : Fin 3) (s : Finset (Fin 5)) : ℤ :=
  ∑ g ∈ s, if a g = j then u i g else 0
def D (a : Fin 5 → Fin 3) (i : Fin 3) : ℤ := max 0 (-val a i i univ)
def tot (a : Fin 5 → Fin 3) : ℤ := 33 * D a 0 + 88 * D a 1 + 24 * D a 2
noncomputable def score (a : Fin 5 → Fin 3) (x y z : ℝ) : ℝ :=
  x * (D a 0 : ℝ) + y * (D a 1 : ℝ) + z * (D a 2 : ℝ)
def fair (a : Fin 5 → Fin 3) : Prop :=
  ∀ i j, val a i j univ ≤ val a i i univ ∨
    ∃ g : Fin 5, (a g = i ∨ a g = j) ∧ val a i j (univ.erase g) ≤ val a i i (univ.erase g)
def cert (a : Fin 5 → Fin 3) : Prop := 312 < tot a ∨ (312 = tot a ∧ ¬ fair a)

theorem enum : ∀ i j k l m : Fin 3, cert ![i,j,k,l,m] := by
  unfold cert fair
  decide +kernel

theorem checks (a : Fin 5 → Fin 3) :
    312 ≤ score a 33 88 24 ∧ (score a 33 88 24 ≤ 312 → ¬ fair a) := by
  have he : ![a 0,a 1,a 2,a 3,a 4] = a := by
    funext i
    fin_cases i <;> rfl
  have hc := enum (a 0) (a 1) (a 2) (a 3) (a 4)
  rw [he] at hc
  have ht : score a 33 88 24 = (tot a : ℝ) := by simp [score,tot]
  rw [ht]
  rcases hc with h | ⟨h,hn⟩
  · have hl : (312 : ℝ) < (tot a : ℝ) := by exact_mod_cast h
    exact ⟨hl.le,fun hu => (hl.not_ge hu).elim⟩
  · exact ⟨by exact_mod_cast h.le,fun _ => hn⟩

def dx (a : Fin 5 → Fin 3) := (D a 0, D a 1, D a 2)
theorem values :
    dx ![1,1,1,0,0] = (16,0,0) ∧ dx ![1,1,1,1,1] = (0,12,0) ∧
    dx ![1,1,1,2,2] = (0,0,13) ∧ dx ![0,0,2,0,2] = (8,0,2) ∧
    dx ![1,1,2,1,2] = (0,3,2) ∧ dx ![1,1,1,1,0] = (7,4,0) := by
  decide +kernel

theorem bound (x y z : ℝ) (h : ∀ a, 312 ≤ score a x y z) :
    33*88*24 ≤ x*y*z ∧ (x*y*z ≤ 33*88*24 → x=33 ∧ y=88 ∧ z=24) := by
  have ev (a) (i j k : ℤ) (he : dx a = (i,j,k)) :
      312 ≤ x * (i : ℝ) + y * (j : ℝ) + z * (k : ℝ) := by
    simp only [dx,Prod.mk.injEq] at he
    rw [← he.1,← he.2.1,← he.2.2]
    exact h a
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := values
  have e1 := ev _ _ _ _ h1
  have e2 := ev _ _ _ _ h2
  have e3 := ev _ _ _ _ h3
  have e4 := ev _ _ _ _ h4
  have e5 := ev _ _ _ _ h5
  have e6 := ev _ _ _ _ h6
  norm_num at e1 e2 e3 e4 e5 e6
  exact minimize x y z (by linarith only [e1]) (by linarith only [e2]) (by linarith only [e3])
    (by linarith only [e4]) (by linarith only [e5]) (by linarith only [e6])
end MannaWeights
open MannaWeights

theorem mixed_manna_deficit_product_obstruction :
    (∀ a, 312 ≤ score a 33 88 24) ∧
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → (∀ a, 312 ≤ score a x y z) →
      33*88*24 ≤ x*y*z ∧ (x*y*z ≤ 33*88*24 → x=33 ∧ y=88 ∧ z=24)) ∧
    (∃ a, score a 33 88 24 = 312) ∧
    (∀ a, score a 33 88 24 ≤ 312 → ¬ fair a) := by
  refine ⟨fun a => (checks a).1,fun x y z _ _ _ => bound x y z,?_,fun a => (checks a).2⟩
  refine ⟨![1,1,1,2,2],?_⟩
  have hv := values.2.2.1
  simp only [dx,Prod.mk.injEq] at hv
  rw [score,hv.1,hv.2.1,hv.2.2]
  norm_num
