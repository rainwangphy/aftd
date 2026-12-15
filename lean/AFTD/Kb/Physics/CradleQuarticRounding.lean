import AFTD.Prelude
import AFTD.Kb.Tcs.Potential
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# cradle_quartic_rounding

Topic: classical_mechanics   Node: 8bf41c515ff0

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For any real matrix with d columns and 2^L ordered rows indexed from zero, suppose the first squared Euclidean norm is at most one and the squared norm of a row difference is bounded by the distance in indices divided by 2^L. Round any vector in the d-dimensional unit cube to zero or one in each coordinate, keeping the absolute error against every row at most 27. This is a sufficient criterion for choosing cumulative frequency roundings if the signed response matrix has this regularity.
-/

namespace CradleRound
open Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [DecidableEq κ]
def potential (x v : ℝ) := x^4+6*x^2*v+3*v^2
def tangent (x v y : ℝ) := 4*x^3*y+12*v*x*y+4*x*y^3

theorem shift {t v : ℝ} (ht : |t| ≤ 1) (pv : 0 ≤ v) (x y : ℝ) :
    potential (x+t*y) v ≤ potential x (v+y^2) + t*tangent x v y := by
  have h1 : 0 ≤ 1-t^2 := by nlinarith [sq_abs t,pow_le_pow_left₀ (abs_nonneg _) ht 2]
  have h2 : 0 ≤ (2*x*y+t*y^2)^2+2*x^2*y^2+6*v*y^2+y^4 := by positivity
  unfold potential tangent
  linarith only [mul_nonneg h1 h2,show 0 ≤ y^4 by positivity]

theorem round (A : ι → κ → ℝ) (I : Finset ι) (u : κ → ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (S : Finset κ) (w : ι → ℝ) :
    ∃ y : κ → ℝ, (∀ j, y j = 0 ∨ y j = 1) ∧
      ∑ i ∈ I, (w i+∑ j ∈ S, (y j-u j)*A i j)^4 ≤
        ∑ i ∈ I, potential (w i) (∑ j ∈ S, A i j^2) := by
  induction S using Finset.induction_on generalizing w with
  | empty => exact ⟨fun _ => 0,fun _ => .inl rfl,by simp [potential]⟩
  | @insert j S hj ih =>
    let v := fun i => ∑ k ∈ S, A i k^2
    let h := ∑ i ∈ I, tangent (w i) (v i) (A i j)
    obtain ⟨b,hb,hh⟩ : ∃ b : ℝ, (b=0 ∨ b=1) ∧ (b-u j)*h ≤ 0 := by
      rcases le_total h 0 with p|p
      · exact ⟨1,.inr rfl,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hu j).2) p⟩
      exact ⟨0,.inl rfl,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu j).1) p⟩
    let t := b-u j
    have ht : |t| ≤ 1 := by
      rw [abs_le];unfold t;rcases hb with rfl|rfl <;> constructor <;> linarith [(hu j).1,(hu j).2]
    obtain ⟨y,hy,bound⟩ := ih (fun i => w i + t*A i j)
    let z := Function.update y j b
    refine ⟨z,fun k => ?_,?_⟩
    · by_cases q : k=j
      · simpa [z,q] using hb
      simpa [z,q] using hy k
    have x (i) : w i + ∑ k ∈ insert j S, (z k-u k)*A i k =
        w i + t*A i j + ∑ k ∈ S, (y k-u k)*A i k := by
      rw [sum_insert hj,←add_assoc,show z j = b from Function.update_self ..]
      congr 1
      exact sum_congr rfl fun k hk => by simp [z,show k≠j from fun q => hj (q ▸ hk)]
    simp_rw [x]
    refine bound.trans ?_
    calc
      _ ≤ ∑ i ∈ I, (potential (w i) (v i+A i j^2) + t*tangent (w i) (v i) (A i j)) :=
        sum_le_sum fun i _ => shift ht (sum_nonneg (fun _ _ => sq_nonneg _)) _ _
      _ ≤ _ := by
        rw [sum_add_distrib,←mul_sum]
        simpa only [v,sum_insert hj,add_comm (A _ j ^ 2)] using
          add_le_of_nonpos_right (a:=∑ i ∈ I, potential (w i) (v i+A i j^2)) (show t*h ≤ 0 from hh)

theorem fourth (A : ι → κ → ℝ) (I : Finset ι) (u : κ → ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (S : Finset κ) :
    ∃ y : κ → ℝ, (∀ j, y j = 0 ∨ y j = 1) ∧
      ∑ i ∈ I, (∑ j ∈ S, (y j-u j)*A i j)^4 ≤
        3*∑ i ∈ I, (∑ j ∈ S, A i j^2)^2 := by
  obtain ⟨y,hy,g⟩ := CradleRound.round A I u hu S (fun _ => 0)
  exact ⟨y,hy,by simpa [potential,mul_sum] using g⟩
end
end CradleRound

namespace CradleRound
open Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {d L : ℕ}

def diff (A : ℕ → Fin d → ℝ) (L r j : ℕ) (k : Fin d) :=
  if r=0 then A 0 k else A (j*2^(L-r)) k - A (2*(j/2)*2^(L-r)) k

theorem diff_bound (A : ℕ → Fin d → ℝ) (h0 : ∑ k, (A 0 k)^2 ≤ 1)
    (step : ∀ i j, i ≤ j → j < 2^L →
      ∑ k, (A j k-A i k)^2 ≤ ((j:ℝ)-i)/2^L)
    (r j : ℕ) (hr : r ≤ L) (hj : j < 2^r) :
    ∑ k, (diff A L r j k)^2 ≤ 1/(2:ℝ)^r := by
  by_cases p : r=0
  · simpa [diff,p] using h0
  let h := 2^(L-r)
  have ph : 0 < h := by unfold h;positivity
  have eq : 2^r*h=2^L := by unfold h;rw [←pow_add,Nat.add_sub_of_le hr]
  have l : 2*(j/2)*h ≤ j*h := Nat.mul_le_mul_right _ (by omega)
  have u : j*h < 2^L := (Nat.mul_lt_mul_of_pos_right hj ph).trans_eq eq
  have v : ((j*h:ℕ):ℝ)-((2*(j/2)*h:ℕ):ℝ) ≤ h := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show j*h ≤ h+2*(j/2)*h by
      rw [←one_add_mul];exact Nat.mul_le_mul_right _ (by omega))
  simp only [diff,if_neg p]
  refine (step _ _ l u).trans ((div_le_div_of_nonneg_right v (by positivity)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul,mul_comm];exact_mod_cast eq.le

theorem weighted_sum {L : ℕ} (A : ℕ → Fin d → ℝ)
    (est : ∀ r j, r ≤ L → j < 2^r → ∑ k, (diff A L r j k)^2 ≤ 1/(2:ℝ)^r) :
    ∑ r : Fin (L+1), ∑ j : Fin (2^r.val),
      (∑ k, ((9/8:ℝ)^r.val*diff A L r.val j.val k)^2)^2 ≤ 8 := by
  calc
    _ ≤ ∑ r : Fin (L+1), (7/8:ℝ)^r.val := by
      apply sum_le_sum
      intro r _
      calc
        _ ≤ ∑ _j : Fin (2^r.val), (((9/8:ℝ)^r.val)^2 * (1/(2:ℝ)^r.val))^2 := by
          refine sum_le_sum fun j _ => ?_
          simp only [mul_pow,←mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (est _ _ (Nat.le_of_lt_succ r.isLt) j.isLt) 2
        _ = (2*((9/8:ℝ)^2*(1/2))^2)^r.val := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          push_cast
          have eq : ((9/8:ℝ)^r.val)^2 * (1/(2:ℝ)^r.val) = ((9/8:ℝ)^2*(1/2))^r.val := by
            rw [mul_pow,one_div_pow,←pow_mul,←pow_mul,mul_comm r.val 2]
          rw [eq,mul_pow 2,←pow_mul,←pow_mul,mul_comm r.val 2]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range]
      have h := geom_sum_mul (7/8:ℝ) (L+1)
      linarith only [h,show 0 ≤ (7/8:ℝ)^(L+1) by positivity]

theorem telescope (A : ℕ → Fin d → ℝ) (v : Fin d → ℝ)
    (b : ∀ r j, r ≤ L → j < 2^r →
      |∑ k, v k*diff A L r j k| ≤ 3*(8/9:ℝ)^r)
    (i) (hi : i < 2^L) : |∑ k, v k*A i k| ≤ 27 := by
  have c (r j : ℕ) (hr : r ≤ L) (hj : j < 2^r) :
      |∑ k, v k*A (j*2^(L-r)) k| ≤ 27-24*(8/9:ℝ)^r := by
    induction r generalizing j with
    | zero =>
      have h : j=0 := by simp at hj;omega
      subst j
      have t := b 0 0 (by omega) (by simp)
      norm_num [diff] at t ⊢
      exact t
    | succ r ih =>
      have g : j/2 < 2^r := by rw [pow_succ] at hj;omega
      have m := ih (j/2) (by omega) g
      have h := b (r+1) j hr hj
      have u : 2*(j/2)*2^(L-(r+1)) = j/2*2^(L-r) := by
        rw [show L-r = L-(r+1)+1 by omega,pow_succ];ring
      simp only [diff,Nat.succ_ne_zero,if_false,u,mul_sub,sum_sub_distrib] at h
      rw [pow_succ] at h ⊢
      have z := (abs_sub_abs_le_abs_sub _ _).trans h
      linarith
  have f := c L i le_rfl hi
  simp only [tsub_self,pow_zero,mul_one] at f
  linarith [show 0 ≤ (8/9:ℝ)^L by positivity]

end
end CradleRound

theorem cradle_quartic_rounding {d L : ℕ} (A : ℕ → Fin d → ℝ) (u : Fin d → ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1)
    (h0 : ∑ k, (A 0 k)^2 ≤ 1)
    (step : ∀ i j, i ≤ j → j < 2^L →
      ∑ k, (A j k-A i k)^2 ≤ ((j:ℝ)-i)/2^L) :
    ∃ y : Fin d → ℝ, (∀ j, y j = 0 ∨ y j = 1) ∧
      ∀ i, i < 2^L → |∑ k, (y k-u k)*A i k| ≤ 27 := by
  let T := (r : Fin (L+1)) × Fin (2^r.val)
  let M := fun t : T => fun k =>
    (9/8:ℝ)^t.1.val*CradleRound.diff A L t.1.val t.2.val k
  obtain ⟨y,hy,est⟩ := CradleRound.fourth M Finset.univ u hu Finset.univ
  refine ⟨y,hy,CradleRound.telescope A (fun k => y k-u k) ?_⟩
  have g : ∑ t : T, (∑ k, M t k^2)^2 ≤ 8 := by
    rw [Fintype.sum_sigma]
    exact CradleRound.weighted_sum A (CradleRound.diff_bound A h0 step)
  intro r j hr hj
  let t : T := ⟨⟨r,Nat.lt_succ_of_le hr⟩,⟨j,hj⟩⟩
  have a : (∑ k, (y k-u k)*M t k)^4 ≤ 24 := by
    have p := Finset.single_le_sum (f:=fun m : T => (∑ k, (y k-u k)*M m k)^4)
      (fun _ _ => by positivity) (Finset.mem_univ t)
    linarith only [p,est,g]
  let w := ∑ k, (y k-u k)*CradleRound.diff A L r j k
  have h : ((9/8:ℝ)^r * w)^4 ≤ 24 := by
    unfold w
    rw [Finset.mul_sum]
    rw [show (∑ k, (9/8:ℝ)^r*((y k-u k)*CradleRound.diff A L r j k)) = ∑ k, (y k-u k)*M t k by
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _]
    exact a
  have z : |(9/8:ℝ)^r*w| ≤ 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [←pow_mul]
    linarith
  rw [abs_mul,abs_of_pos (show 0 < (9/8:ℝ)^r by positivity)] at z
  apply le_of_mul_le_mul_left _ (show 0 < (9/8:ℝ)^r by positivity)
  rw [mul_left_comm _ 3,←mul_pow,show (9/8:ℝ)*(8/9)=1 by norm_num,one_pow,mul_one]
  exact z
