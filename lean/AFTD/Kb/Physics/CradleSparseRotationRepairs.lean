import AFTD.Prelude
import AFTD.Kb.Physics.CradleNearRotationDiscrepancy
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# cradle_sparse_rotation_repairs

Topic: classical_mechanics   Node: 058748302819

Provenance: helper lemma. OP-3551. AFTD rounding route for arXiv:2008.01685, Sections III–V. Restore the carry between consecutive blocks along a parity with sparse corrections so as to allow both the interval discrepancy bound and the reflected-wave approximation.

Let H be a positive integer, |z|≤1/2 and w real. Suppose −1/2≤dⱼ<1/2 and dⱼ−w−j(√2−1) is within 1/√H of an integer for 0≤j<H. Then each dⱼ can be changed by zero or ±1 to vⱼ so that |z+∑vⱼ|≤1/2. On every nonempty consecutive subinterval of length L the absolute sum of vⱼ is at most 5000√L, and at most 2+2000L/√H entries change.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleRepair

theorem subblock {H : ℕ} (d : Fin H → ℝ) (w : ℝ)
    (ran : ∀ j, -1/2 ≤ d j ∧ d j < 1/2)
    (rot : ∀ j, ∃ l : ℤ,
      |d j-w-(j.val:ℝ)*(Real.sqrt 2-1)-(l:ℝ)| ≤ 1/Real.sqrt (H:ℝ))
    (i j : Fin H) (hij : i ≤ j) :
    |∑ k ∈ Icc i j, d k| ≤ 1000*Real.sqrt ((Icc i j).card:ℝ) := by
  let L := (Icc i j).card
  have le : L = j.val+1-i.val := Fin.card_Icc i j
  have hl : 1 ≤ L := by omega
  have hh : L ≤ H := by omega
  let f : Fin L → Fin H := fun k => ⟨i.val+k.val,by omega⟩
  have he : ∑ k : Fin L, d (f k) = ∑ k ∈ Icc i j, d k := by
    apply Finset.sum_bij (fun k _ => f k)
    · intro k _
      simp only [mem_Icc,f,Fin.le_def]
      omega
    · intro k _ r _ he
      simp [f] at he
      exact Fin.ext he
    · intro k hk
      rw [mem_Icc] at hk
      refine ⟨⟨k.val-i.val,by omega⟩,mem_univ _,?_⟩
      apply Fin.ext
      simp [f]
      omega
    · intros; rfl
  rw [← he]
  have sub (k : Fin L) : ∃ l : ℤ,
      |d (f k)-(w+i.val*(Real.sqrt 2-1))-(k.val:ℝ)*(Real.sqrt 2-1)-(l:ℝ)| ≤ 1/Real.sqrt (L:ℝ) := by
    obtain ⟨l,h⟩ := rot (f k)
    refine ⟨l,?_⟩
    rw [show d (f k)-(w+i.val*(Real.sqrt 2-1))-(k.val:ℝ)*(Real.sqrt 2-1)-(l:ℝ) =
      d (f k)-w-((f k).val:ℝ)*(Real.sqrt 2-1)-(l:ℝ) by simp only [f,Nat.cast_add]; ring]
    exact h.trans (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (by exact_mod_cast hh)))
  exact (cradle_near_rotation_discrepancy hl _ _ (fun k => ran (f k)) sub).1

theorem jumps (a : ℝ) (ha : |a| ≤ 1) :
    ∃ r : ℕ → ℝ, (∀ k : ℕ, r k = 0 ∨ r k = 1 ∨ r k = -1) ∧
      (∀ H : ℕ, |H*a-∑ k : Fin H, r k.val| ≤ 1/2) ∧
      ∀ H : ℕ, ∀ i j : Fin H, i ≤ j →
        ∑ k ∈ Icc i j, |r k.val| ≤ 1+(Icc i j).card*|a| := by
  let F (k : ℕ) := (⌊(k:ℝ)*a+1/2⌋:ℝ)
  let r (k : ℕ) := F (k+1)-F k
  have low (k : ℕ) : (k:ℝ)*a - 1/2 ≤ F k := by
    dsimp only [F]
    linarith [Int.lt_floor_add_one ((k:ℝ)*a+1/2)]
  have high (k) : F k ≤ (k:ℝ)*a + 1/2 := Int.floor_le _
  have ie (k : ℕ) : ∃ z : ℤ, r k = z := by
    exact ⟨⌊((k+1:ℕ):ℝ)*a+1/2⌋-⌊(k:ℝ)*a+1/2⌋,by simp [r,F]⟩
  have pos (k : ℕ) (h : 0 ≤ a) : 0 ≤ r k := by
    apply sub_nonneg.mpr
    unfold F
    apply Int.cast_le.mpr
    apply Int.floor_mono
    push_cast
    linarith
  have neg (k : ℕ) (h : a ≤ 0) : r k ≤ 0 := by
    apply sub_nonpos.mpr
    unfold F
    apply Int.cast_le.mpr
    apply Int.floor_mono
    push_cast
    linarith
  refine ⟨r,?_,?_,?_⟩
  · intro k
    obtain ⟨z,hz⟩ := ie k
    have h1 := Int.lt_floor_add_one ((k:ℝ)*a+1/2)
    have h2 := Int.lt_floor_add_one (((k+1:ℕ):ℝ)*a+1/2)
    change _ < F k+1 at h1
    change _ < F (k+1)+1 at h2
    have h3 := high (k+1)
    have h4 := high k
    unfold r at hz
    push_cast at h2 h3
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    have zz : (-2:ℤ) < z ∧ z < 2 := by
      have : (-2:ℝ) < z ∧ (z:ℝ) < 2 := by constructor <;> linarith
      exact_mod_cast this
    unfold r
    rw [hz]
    rcases show z=0 ∨ z=1 ∨ z= -1 by omega with h|h|h <;> simp [h]
  · intro H
    have he : F 0 = 0 := by norm_num [F]
    rw [Fin.sum_univ_eq_sum_range r]
    unfold r
    rw [Finset.sum_range_sub,he,sub_zero]
    exact abs_le.mpr ⟨by linarith [high H],by linarith [low H]⟩
  intro H i j hij
  have he : ∑ k ∈ Icc i j, r k.val = F (j.val+1)-F i.val := by
    have eq : ∑ k ∈ Icc i j, r k.val = ∑ k ∈ Ico i.val (j.val+1), r k := by
      apply Finset.sum_bij (fun k : Fin H => fun _ => k.val)
      · intro k hk
        rw [mem_Icc] at hk
        rw [mem_Ico]
        omega
      · exact fun _ _ _ _ h => Fin.ext h
      · intro k hk
        rw [mem_Ico] at hk
        exact ⟨⟨k,by omega⟩,by simp [Fin.le_def]; omega,rfl⟩
      · intros; rfl
    rw [eq,sum_Ico_eq_sub _ (by omega)]
    unfold r
    rw [sum_range_sub,sum_range_sub]
    ring
  rw [Fin.card_Icc,Nat.cast_sub (by omega)]
  have l := low (j.val+1)
  have u := high (j.val+1)
  push_cast at l u ⊢
  rcases le_total 0 a with h|h
  · simp_rw [abs_of_nonneg (pos _ h)]
    rw [he,abs_of_nonneg h]
    linarith [low i.val]
  simp_rw [abs_of_nonpos (neg _ h)]
  rw [sum_neg_distrib,he,abs_of_nonpos h]
  linarith [high i.val]

end CradleRepair

theorem cradle_sparse_rotation_repairs {H : ℕ} (pH : 1 ≤ H)
    (d : Fin H → ℝ) (w z : ℝ) (sz : |z| ≤ 1/2)
    (ran : ∀ j, -1/2 ≤ d j ∧ d j < 1/2)
    (rot : ∀ j, ∃ l : ℤ,
      |d j-w-(j.val:ℝ)*(Real.sqrt 2-1)-(l:ℝ)| ≤ 1/Real.sqrt (H:ℝ)) :
    ∃ v : Fin H → ℝ,
      (∀ j, v j=d j ∨ v j=d j+1 ∨ v j=d j-1) ∧
      |z+∑ j, v j| ≤ 1/2 ∧
      ∀ i j : Fin H, i ≤ j →
        let U := Finset.Icc i j
        |∑ k ∈ U, v k| ≤ 5000*Real.sqrt (U.card:ℝ) ∧
        (((U.filter (fun k => v k≠d k)).card):ℝ) ≤ 2+2000*U.card/Real.sqrt (H:ℝ) := by
  let S := z+∑ j, d j
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast pH
  have hR : 1 ≤ Real.sqrt (H:ℝ) := by simpa using Real.sqrt_le_sqrt hH
  have hS : |S| ≤ H := by
    have h0 : |∑ j, d j| ≤ H*(1/2:ℝ) := by
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      simpa using (Finset.sum_le_sum (s:=univ)
        (fun k _ => show |d k| ≤ 1/2 from abs_le.mpr
          ⟨by linarith [(ran k).1],(ran k).2.le⟩))
    exact (abs_add_le z _).trans (by linarith)
  let a := S/H
  have ha : |a| ≤ 1 := by
    rw [show a = S/H by rfl,abs_div,Nat.abs_cast]
    apply (div_le_iff₀ (by positivity : 0 < (H:ℝ))).mpr
    simpa using hS
  have ha' : |a| ≤ 2000/Real.sqrt H := by
    have h0 := (cradle_near_rotation_discrepancy pH d w ran rot).1
    have hh : |S| ≤ 2000 * Real.sqrt H := (abs_add_le z _).trans (by linarith)
    unfold a
    rw [abs_div,Nat.abs_cast,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)).trans
      (by rw [mul_assoc,Real.mul_self_sqrt (by positivity)])
  obtain ⟨r,hr,hs,hc⟩ := CradleRepair.jumps a ha
  let v := fun j : Fin H => d j-r j.val
  refine ⟨v,?_,?_,?_⟩
  · intro j
    rcases hr j.val with e|e|e <;> simp [v,e]
  · simp only [v,Finset.sum_sub_distrib,← add_sub_assoc]
    have he : H*a = S := by unfold a; field_simp
    have e := hs H
    rw [he] at e
    exact e
  intro i j hij
  dsimp only
  let U := Icc i j
  have hL : 1 ≤ (U.card:ℝ) := by
    exact_mod_cast (show 1 ≤ U.card by unfold U; rw [Fin.card_Icc]; omega)
  have hR' : 1 ≤ Real.sqrt (U.card:ℝ) := by simpa using Real.sqrt_le_sqrt hL
  have hU : Real.sqrt (U.card:ℝ) ≤ Real.sqrt H :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show U.card ≤ H by unfold U; rw [Fin.card_Icc]; omega))
  have hcnt : ∑ k ∈ U, |r k.val| ≤ 1+2000*U.card/Real.sqrt H := by
    refine (hc _ _ _ hij).trans (add_le_add_right ?_ _)
    exact (mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℝ) U.card)).trans (by apply le_of_eq; ring)
  constructor
  · have hh : (U.card:ℝ)/Real.sqrt H ≤ Real.sqrt U.card := by
      rw [div_le_iff₀ (by positivity)]
      exact le_trans (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm.le
        (mul_le_mul_of_nonneg_left hU (by positivity))
    have hh' : ∑ k ∈ U, |r k.val| ≤ 1+2000*Real.sqrt U.card :=
      hcnt.trans (by rw [mul_div_assoc]; linarith)
    simp only [v,Finset.sum_sub_distrib]
    exact (abs_sub _ _).trans (by
      have hw := (Finset.abs_sum_le_sum_abs (fun k : Fin H => r k.val) U).trans hh'
      have hl := CradleRepair.subblock d w ran rot i j hij
      unfold U at hw hR'
      linarith)
  · rw [← Finset.sum_boole]
    refine le_trans (Finset.sum_le_sum ?_) (hcnt.trans (by linarith))
    intro k _
    rcases hr k.val with e|e|e <;> simp [v,e]
