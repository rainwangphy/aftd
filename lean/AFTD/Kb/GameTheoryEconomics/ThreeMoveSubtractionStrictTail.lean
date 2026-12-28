import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionBoundaryGapExclusion
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionPhaseSuccessor
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionLongGapSeed
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionBoundaryOrientation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# three_move_subtraction_strict_tail

Topic: combinatorial_games   Node: 700e8aabb3f5

Provenance: helper lemma. OP-4360, strict excess preperiod question following arXiv:2612.36820, Section 9

For any positive outcome period p valid from μ onward, the Grundy sequence agrees one period apart from μ+y+(M-2)x-1 onward, where M=(y+z)/gcd(x,y+z).
-/

namespace TriGame.Rules
variable {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
include R

lemma recover {p μ : ℕ} (hp : 0 < p)
    (per : ∀ i : ℤ, μ ≤ i → (f (i+p) = 0 ↔ f i = 0))
    {t n : ℤ} (ht : f t = 0) (tn : t ≤ n) (d : (x:ℤ) ∣ n-t)
    (gap : Gap x f t n) (low : (μ:ℤ)+y ≤ t+x+1)
    (lim : t+x+1 = μ+(y:ℤ) → (x:ℤ) ∣ (y:ℤ)+z ∧ t+(y+z)-x ≤ n) :
    f (n+p) = f n := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  have g (i : ℤ) (l : t < i) (u : i ≤ n) (di : (x:ℤ) ∣ i-t) :
      f i ≠ 0 ∧ f (i+p) ≠ 0 :=
    ⟨gap i l u di, mt (per i (by omega)).mp (gap i l u di)⟩
  have start (l : t+2*x ≤ n) : f (t+2*x+p) = f (t+2*x) := by
    let a := t+x-y
    have e : t = a+y-x := by dsimp [a]; omega
    have h : t+2*x = a+x+y := by dsimp [a]; omega
    have w := g (a+x+y) (by omega) (by omega) ⟨2,by omega⟩
    have v := g (a+x+y-x) (by omega) (by omega) ⟨1,by omega⟩
    have q := R.pair (a+x+y)
    have q' := R.pair (a+x+y+p)
    rw [show a+(x:ℤ)+y-x+p = a+x+y+p-x by omega] at v
    have c := R.bound (a+x+y) (by omega)
    have c' := R.bound (a+x+y+p) (by omega)
    have t1 : f (a+x+y-x) = 1 := by
      rw [R.pair,show a+(x:ℤ)+y-x-x = t by omega]
      exact ht
    have t1' : f (a+x+y+p-x) = 1 := by
      rw [R.pair,show a+(x:ℤ)+y+p-x-x = t+p by omega]
      exact (per _ (by omega)).mpr ht
    rw [h]
    by_contra ne
    obtain ⟨m,az,i,j,k⟩ := three_move_subtraction_boundary_orientation R hp per a (by omega) (by omega) (by omega) t1 t1' ne
    obtain ⟨dv,b⟩ := lim (by omega)
    apply three_move_subtraction_boundary_gap_exclusion R hp per a m az i j k (by rwa [← e]) dv
    rw [← e]
    exact fun i h₁ h₂ => gap i h₁ (by omega)
  have same (k : ℕ) (m : ℤ) (hm : m = t+(k:ℤ)*x) (b : m ≤ n) :
      f (m+p) = f m := by
    induction k generalizing m with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero] at hm
      subst m
      exact ((per _ (by omega)).mpr ht).trans ht.symm
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hm
      by_cases l : k = 0
      · subst k
        simp only [Nat.cast_zero,zero_mul,zero_add] at hm
        have u := R.pair m
        have v := R.pair (m+p)
        rw [show m-(x:ℤ) = t by omega] at u
        rw [show m+(p:ℤ)-x = t+p by omega,per t (by omega)] at v
        omega
      by_cases j : k = 1
      · subst k
        simp only [Nat.cast_one,one_mul] at hm
        rw [show m = t+2*x by omega]
        exact start (by omega)
      have l3 := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ k by omega) (show 0 ≤ (x:ℤ) by omega)
      have u := ih (m-x) (by omega) (by omega)
      have w := g m (by omega) b ⟨k+1,by rw [mul_add,mul_one,mul_comm (x:ℤ)]; omega⟩
      have v := g (m-x) (by omega) (by omega) ⟨k,by rw [mul_comm]; omega⟩
      have r := g (m-x-x) (by omega) (by omega) ⟨(k:ℤ)-1,by rw [mul_sub,mul_one,mul_comm (x:ℤ)]; omega⟩
      have c := R.bound m (by omega)
      have c' := R.bound (m+p) (by omega)
      have q := R.pair m
      have q' := R.pair (m+p)
      have q₁ := R.pair (m-x)
      have av := (R.avoid m (by omega)).1
      have av' := (R.avoid (m+p) (by omega)).1
      have bm := R.bound (m-x) (by omega)
      rw [show m+(p:ℤ)-x = m-x+p by omega] at q' av'
      omega
  obtain ⟨k,hk⟩ := d
  have kn : 0 ≤ k := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (show 0 < (x:ℤ) by omega) h
    omega
  exact same k.toNat n (by rw [Int.toNat_of_nonneg kn,mul_comm]; omega) le_rfl

end TriGame.Rules

open TriGame TriGame.Rules in
theorem three_move_subtraction_strict_tail {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
    {p μ : ℕ} (hp : 0 < p)
    (per : ∀ i : ℤ, μ ≤ i → (f (i+p) = 0 ↔ f i = 0))
    (n : ℤ) (hn : 0 ≤ n) (h :
      (μ:ℤ)+y+↑((y+z)/Nat.gcd x (y+z))*(x:ℤ) ≤ n+1+2*x) :
    f (n+p) = f n := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  let k := x / Nat.gcd x (y+z)
  have e : (k:ℤ)*(y+z) = ↑((y+z)/Nat.gcd x (y+z))*(x:ℤ) := by
    have en : k*(y+z) = (y+z)/Nat.gcd x (y+z) * x := by
      calc
        _ = k * ((y+z)/Nat.gcd x (y+z) * Nat.gcd x (y+z)) := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_right x (y+z))]
        _ = (y+z)/Nat.gcd x (y+z) * (k * Nat.gcd x (y+z)) := by ring
        _ = _ := by dsimp [k]; rw [Nat.div_mul_cancel (Nat.gcd_dvd_left x (y+z))]
    exact_mod_cast en
  rw [← e] at h
  have dv : (x:ℤ) ∣ (k:ℤ)*(y+z) := by rw [e]; exact dvd_mul_left _ _
  have hk : 1 ≤ k :=
    Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hx)
  obtain ⟨t,ht,tn,d,g⟩ := R.lastLoss n hn
  apply R.recover hp per ht tn d g
  · by_contra! bad
    have lt := (R.gapLimit ht g k hk dv (by omega)).2
    have := Int.le_of_dvd (show 0 < (k:ℤ)*(y+z)-(n-t) by omega) (dvd_sub dv d)
    omega
  · intro eq
    obtain ⟨k1,_⟩ := R.gapLimit ht g k hk dv (by omega)
    rw [k1,Nat.cast_one,one_mul] at dv h
    exact ⟨dv,by omega⟩
