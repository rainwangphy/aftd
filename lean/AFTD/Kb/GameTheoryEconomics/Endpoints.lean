import AFTD.Prelude

/-!
# endpoints

Topic: fair_division   Node: f3a25d73d3ad

Provenance: helper lemma. OP-13 campaign, experiment 79452. This tests a sufficient price condition using positive weights on deficits.

For the two additive rows (4,−10,−3,−9,−1) and (7,−3,−11,−4,−4), there are no positive agent weights and complete allocation simultaneously minimizing the weighted sum of deficits and making each weighted deficit after the best single own chore deletion at most each other agent’s original weighted deficit. A deficit is the positive part of minus utility.
-/

namespace MannaDeficitPrice
open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def u : Fin 2 → Fin 5 → ℤ := ![![4,-10,-3,-9,-1],![7,-3,-11,-4,-4]]
def D (a : Fin 5 → Fin 2) (i : Fin 2) : ℤ :=
  max 0 (-(∑ g : Fin 5, if a g = i then u i g else 0))
def R (a : Fin 5 → Fin 2) (i : Fin 2) : ℤ :=
  let c : ℕ := univ.sup fun g => if a g = i then (-u i g).toNat else 0
  max 0 (D a i - (c : ℤ))
def left : Fin 5 → Fin 2 := ![0,1,0,1,0]
def right : Fin 5 → Fin 2 := ![1,1,0,1,0]

theorem endpoints : D left 0 = 0 ∧ D left 1 = 7 ∧ D right 0 = 4 ∧ D right 1 = 0 := by
  decide +kernel

theorem check : ∀ i j k l m : Fin 2, let a := ![i,j,k,l,m];
    28 < 7 * D a 0 + 4 * D a 1 ∨ (D a 0 = 0 ∧ 0 < R a 1) ∨ (D a 1 = 0 ∧ 0 < R a 0) := by
  decide +kernel

theorem impossible (a : Fin 5 → Fin 2) (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i)
    (opt : ∀ b, (∑ i, w i * (D a i : ℝ)) ≤ ∑ i, w i * (D b i : ℝ))
    (cap : ∀ i j, w i * (R a i : ℝ) ≤ w j * (D a j : ℝ)) : False := by
  have he : ![a 0, a 1, a 2, a 3, a 4] = a := by
    funext i
    fin_cases i <;> rfl
  have hc := check (a 0) (a 1) (a 2) (a 3) (a 4)
  dsimp only at hc
  rw [he] at hc
  have blocked (i j : Fin 2) (hz : D a j = 0) (hr : 0 < R a i) : False := by
    have hp : 0 < (R a i : ℝ) := by exact_mod_cast hr
    have h := cap i j
    rw [hz, Int.cast_zero, mul_zero] at h
    exact (mul_pos (hw i) hp).not_ge h
  rcases hc with gt | ⟨hz,hr⟩ | ⟨hz,hr⟩
  · have g : (28 : ℝ) < 7 * (D a 0 : ℝ) + 4 * (D a 1 : ℝ) := by exact_mod_cast gt
    have nn (i : Fin 2) : 0 ≤ (D a i : ℝ) := by
      have hn : 0 ≤ D a i := by unfold D; exact le_max_left _ _
      exact_mod_cast hn
    obtain ⟨l0,l1,r0,r1⟩ := endpoints
    rcases le_total (7 * w 1) (4 * w 0) with h | h
    · have hL := opt left
      rw [Fin.sum_univ_two,Fin.sum_univ_two,l0,l1] at hL
      norm_num at hL
      linarith only [hL,mul_lt_mul_of_pos_left g (hw 1),mul_le_mul_of_nonneg_right h (nn 0)]
    · have hR := opt right
      rw [Fin.sum_univ_two,Fin.sum_univ_two,r0,r1] at hR
      norm_num at hR
      linarith only [hR,mul_lt_mul_of_pos_left g (hw 0),mul_le_mul_of_nonneg_right h (nn 1)]
  · exact blocked 1 0 hz hr
  · exact blocked 0 1 hz hr

end MannaDeficitPrice
open MannaDeficitPrice

theorem mixed_manna_weighted_deficit_price_obstruction :
    ¬ ∃ (a : Fin 5 → Fin 2) (w : Fin 2 → ℝ), (∀ i, 0 < w i) ∧
      (∀ b, (∑ i, w i * (D a i : ℝ)) ≤ ∑ i, w i * (D b i : ℝ)) ∧
      (∀ i j, w i * (R a i : ℝ) ≤ w j * (D a j : ℝ)) := by
  rintro ⟨a,w,hw,opt,cap⟩
  exact MannaDeficitPrice.impossible a w hw opt cap
