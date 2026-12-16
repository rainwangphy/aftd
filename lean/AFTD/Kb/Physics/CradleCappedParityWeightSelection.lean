import AFTD.Prelude
import AFTD.Kb.Physics.CradleClippedResponseRowMetric
import AFTD.Kb.Physics.CradleParityWeightSelectionTotal
import AFTD.Kb.Physics.CradleParityWeightSelection
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_capped_parity_weight_selection

Topic: classical_mechanics   Node: 55d6b611f52e

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Clip the rows at index n and restrict to J for the metric. Sum the cap 10¹²/(nt) directly and apply the total row version of parity weight selection. The constants are uniform in length.

Let n≥1, n+1≤2^L≤2(n+1), G≥3200 and t>0 with 10³⁶tG≥1. For J⊆P assume u is increasing and nonnegative with separation ≥G within S, within J, and between P and S, with consecutive gaps in S ≤10⁸G. Suppose the n+1 rows Aᵢ start at zero. On J each adjacent increment has size ≤10¹²/n and each entry has size ≤10¹²/(j+nt). On P minus J the absolute row sums are ≤10⁶. Then one can round u into prescribed cosets modulo 2 on S, leaving the rest fixed, with displacements ≤4. The parity adjustment h on P then has magnitude ≤96/G and each signed sum against Aᵢ has magnitude ≤10⁵⁸/G.
-/

open Finset CradleSelect
set_option maxHeartbeats 1700000

theorem cradle_capped_parity_weight_selection {n L : ℕ} (pn : 1 ≤ n)
    (lo : n+1 ≤ 2^L) (hi : 2^L ≤ 2*(n+1))
    {P S J : Finset (Fin (n+1))} {u : Fin (n+1) → ℝ} {t G : ℝ}
    (p : Fin (n+1) → ℝ) (A : Fin (n+1) → Fin (n+1) → ℝ)
    (start : ∀ j, A 0 j=0)
    (step : ∀ i : Fin n, ∀ j ∈ J, (n:ℝ)*|A i.succ j-A i.castSucc j| ≤ 10^12)
    (cap : ∀ i, ∀ j ∈ J, ((j.val:ℝ)+n*t)*|A i j| ≤ 10^12)
    (rest : ∀ i, ∑ j ∈ P \ J, |A i j| ≤ 10^6)
    (sub : J ⊆ P) (pg : 3200 ≤ G) (pt : 0 < t) (tg : 1 ≤ 10^36*t*G)
    (positive : ∀ i, 0 ≤ u i) (mono : StrictMono u)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G ≤ |u i-u j|)
    (dist : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → G ≤ |u i-u j|)
    (far : ∀ i ∈ P, ∀ j ∈ S, G ≤ |u i-u j|)
    (consec : ∀ i ∈ S, ∀ j ∈ S, i < j → (∀ l ∈ S, i < l → j ≤ l) →
      u j-u i ≤ 10^8*G) :
    ∃ v : Fin (n+1) → ℝ, (∀ i ∉ S, v i=u i) ∧ (∀ i ∈ S, ∃ r : ℤ, v i=p i+2*(r:ℝ)) ∧
      (∀ i, |v i-u i| ≤ 4) ∧ (∀ i, |CradleSelect.adjust P S u v i| ≤ 96/G) ∧
      ∀ i, |∑ j, A i j*CradleSelect.adjust P S u v j| ≤ 10^58/G := by
  let a : ℕ → Fin (n+1) := fun i => ⟨min i n,by omega⟩
  let B := fun i j => if j ∈ J then A (a i) j else 0
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast pn
  have mp : 0 < (n:ℝ) := by linarith
  have ht (i : ℕ) (h : i < n) (j) : (n:ℝ)*|B (i+1) j-B i j| ≤ 10^12 := by
    let l : Fin n := ⟨i,h⟩
    have eq : a (i+1)=l.succ := Fin.ext (min_eq_left h)
    have eq' : a i=l.castSucc := Fin.ext (min_eq_left h.le)
    unfold B
    split
    · rename_i hj
      rw [eq,eq']
      exact step l j hj
    simp
  have ca (i : ℕ) (j) : (j.val:ℝ)*|B i j| ≤ 10^12 := by
    unfold B
    split
    · rename_i hj
      exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg mp.le pt.le)) (abs_nonneg _)) (cap (a i) j hj)
    norm_num
  have distB := cradle_clipped_response_row_metric pn lo hi (A:=B) (M:=10^12)
    (by norm_num) (by intro j; simp [B,show a 0=0 by simp [a],start])
    (fun i h => by simp [B,a,min_eq_right h]) ht ca
  have distance (i l : ℕ) (il : i ≤ l) (ul : l < 2^L) :
      ∑ j ∈ J, (A (a l) j-A (a i) j)^2 ≤ (10^50:ℝ)^2*(((l:ℝ)-i)/2^L) := by
    have q : ∑ j ∈ J, (A (a l) j-A (a i) j)^2 = ∑ j, (B l j-B i j)^2 := by
      calc
        _ = ∑ j ∈ J, (B l j-B i j)^2 := sum_congr rfl (by intro j hj;simp [B,hj])
        _ = _ := sum_subset (subset_univ _) (by intro j _ hj;simp [B,hj])
    rw [q]
    exact (distB i l il ul).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast il)) (by positivity)))
  have tot (i : ℕ) (_hi : i < 2^L) : ∑ j ∈ J, |A (a i) j| ≤ (10^50:ℝ)*G := by
    apply le_of_mul_le_mul_left _ (mul_pos mp pt)
    rw [mul_sum]
    have hj : (J.card:ℝ) ≤ (n:ℝ)+1 := by
      exact_mod_cast (show J.card ≤ n+1 by simpa using card_le_univ J)
    calc
      _ ≤ ∑ _j ∈ J, (10^12:ℝ) := sum_le_sum fun j h =>
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg j.val))
          (abs_nonneg _)).trans (cap _ j h)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        linarith only [hj,np,mul_le_mul_of_nonneg_left tg mp.le]
  have a0 : a 0=0 := by simp [a]
  obtain ⟨v,fix,rnd,sz,hq,u⟩ := cradle_parity_weight_selection_total p (fun i => A (a i))
    (by simp [a0,start]) distance tot (fun i _ => (rest _).trans (by norm_num)) sub pg
    (by norm_num) positive mono sep dist far consec
  refine ⟨v,fix,rnd,sz,hq,fun i => ?_⟩
  have z := u i.val (by omega)
  rw [show a i.val=i from Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))] at z
  exact z.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))
