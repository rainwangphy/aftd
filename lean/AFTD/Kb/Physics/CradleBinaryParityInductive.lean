import AFTD.Prelude
import AFTD.Kb.Physics.CradleBinaryParityBlock
import AFTD.Kb.Physics.CradleBinaryLyapunovStep
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_binary_parity_inductive

Topic: classical_mechanics   Node: b5b01f3a9306

Provenance: helper lemma. step towards cradle_binary_parity_rounding

For any natural t, there is an integer sequence starting at z with increments in {0, 1} and pointwise error at most 2 through 2(t·10⁷) steps, such that the terminal parity error sums c, d satisfy c² + d² ≤ (10¹²)² and all prefix parity sums up to t·10⁷ are at most 10¹³.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 3600

/-- Inductive block construction for binary parity rounding: for any natural t, produces a path v of length 2*(t*10^7) starting at z with increments in {0,1}, pointwise error bounded by 2, terminal error sum of squares bounded by (10^12)^2, and all intermediate parity sums bounded by 10^13. -/
theorem cradle_binary_parity_inductive (x : ℕ → ℝ) (z : ℤ)
    (z0 : |(z:ℝ)-x 0| ≤ 2)
    (diff : ∀ i, 1/100 ≤ x (i+1)-x i ∧ x (i+1)-x i ≤ 99/100) (t : ℕ) :
    ∃ v : ℕ → ℤ, v 0 = z ∧
      (∀ i, i < 2 * (t * 10^7) → v i ≤ v (i+1) ∧ v (i+1) ≤ v i + 1) ∧
      (∀ i, i ≤ 2 * (t * 10^7) → |(v i:ℝ)-x i| ≤ 2) ∧
      (∑ j ∈ Finset.range (t * 10^7), ((v (2*j+1):ℝ)-x (2*j+1)))^2 +
      (∑ j ∈ Finset.range (t * 10^7), ((v (2*j+2):ℝ)-x (2*j+2)))^2 ≤ (10^12 : ℝ)^2 ∧
      ∀ i, i ≤ t * 10^7 → ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
        |∑ j ∈ Finset.range i, ((v (2*j+s):ℝ)-x (2*j+s))| ≤ 10^13 := by
  induction t with
  | zero =>
    refine ⟨fun _ => z,rfl,by simp,?_,by norm_num,?_⟩
    · intro i hi
      have : i=0 := by omega
      subst i
      exact z0
    intro i hi s _ _
    have : i=0 := by omega
    subst i
    norm_num
  | succ t ih =>
    obtain ⟨v,v0,inc,err,bound,pref⟩ := ih
    let L := t*10^7
    let F (y : ℕ → ℝ) (r : ℕ → ℤ) (l s : ℕ) :=
      ∑ j ∈ range l, ((r (2*j+s):ℝ)-y (2*j+s))
    let y (j : ℕ) := x (2*L+j)
    let c := F x v L 1
    let d := F x v L 2
    change c^2+d^2 ≤ (10^12:ℝ)^2 at bound
    have init : |(v (2*L):ℝ)-y 0| ≤ 2 := by simpa only [y,add_zero] using err (2*L) le_rfl
    obtain ⟨w,w0,step,dist,dot⟩ := cradle_binary_parity_block (N:=10^7) le_rfl init
      (fun i _ => by simpa only [y,←Nat.add_assoc] using diff (2*L+i)) c d
    let r (i : ℕ) := if i ≤ 2*L then v i else w (i-2*L)
    have before (i) (hi : i ≤ 2*L) : r i=v i := if_pos hi
    have after (i) : r (2*L+i)=w i := by
      by_cases h : i=0
      · rw [h,add_zero,before _ le_rfl,w0]
      unfold r
      rw [if_neg (by omega),Nat.add_sub_cancel_left]
    have past (i) (hi : i ≤ L) (s : ℕ) (hs : s ≤ 2) : F x r i s=F x v i s := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [before _ (by omega)]
    have splice (i s : ℕ) (hs : s ≤ 2) : F x r (L+i) s=F x v L s + F y w i s := by
      rw [←past L le_rfl s hs]
      unfold F
      rw [sum_range_add]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show 2*(L+j)+s=2*L+(2*j+s) by omega,after]
    have short (i s : ℕ) (hi : i ≤ 10^7) (hs : s ≤ 2) : |F y w i s| ≤ 2*10^7 := by
      unfold F
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
        (g:=fun _ => (2:ℝ)) (fun j hj => dist _ (by have := mem_range.mp hj;omega))).trans ?_)
      rw [sum_const,card_range,nsmul_eq_mul]
      have hi' : (i:ℝ) ≤ 10^7 := by exact_mod_cast hi
      linarith only [hi']
    rw [Nat.succ_mul t (10^7)]
    refine ⟨r,(before 0 (by omega)).trans v0,?_,?_,?_,?_⟩
    · intro i hi
      by_cases h : i < 2*L
      · rw [before i h.le,before _ (by omega)]
        exact inc _ h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [after,Nat.add_assoc,after]
      exact step j (by unfold L at *;omega)
    · intro i hi
      by_cases h : i ≤ 2*L
      · rw [before i h]
        exact err i h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
      rw [after]
      exact dist j (by unfold L at *;omega)
    · rw [Nat.cast_pow,Nat.cast_ofNat] at dot
      change F x r (L+10^7) 1 ^ 2 + F x r (L+10^7) 2 ^ 2 ≤ _
      rw [splice _ _ (by omega),splice _ 2 le_rfl]
      exact cradle_binary_lyapunov_step c d _ _ (short _ 1 le_rfl (by omega))
        (short _ 2 le_rfl le_rfl) dot bound
    intro i hi s ps hs
    change |F x r i s| ≤ _
    by_cases h : i ≤ L
    · rw [past _ h _ hs]
      exact pref i h s ps hs
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [splice _ _ hs]
    have left : |F x v L s| ≤ 10^12 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      rcases (show s=1 ∨ s=2 by omega) with rfl|rfl
      · exact (le_add_of_nonneg_right (sq_nonneg d)).trans bound
      exact (le_add_of_nonneg_left (sq_nonneg c)).trans bound
    apply (abs_add_le _ _).trans
    have right := short j s (by unfold L at *;omega) hs
    linarith only [left,right]
