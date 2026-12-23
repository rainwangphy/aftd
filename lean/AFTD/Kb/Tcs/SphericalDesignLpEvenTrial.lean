import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.SphericalDesignLpBounded
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTerm

/-!
# spherical_design_lp_even_trial

Topic: combinatorics   Node: 7fbb6a10cd20

Provenance: original. Related work: OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Take d ≥ 5, n ≥ 3 and real w ≥ 0. Let A(k)=(k+d−2)/(2k+d−2), b(k)=k A(k−1)/(2k+d−2), R(k)=k(k−1)/(2(2k+d−4)), D=R(2n+4)−2R(n+1)+2w and V=(d−1)(d+2n−2)/((d+n−2)(d+2n−1)). When D ≥ 1 the unrestricted spherical design LP supremum at strength 2n divided by the even Fisher number is at least (D−1) A(n)² V / (D (b(n+1)+w²/b(n))).
-/

namespace EvenZonal
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
noncomputable section
def D (d n : ℕ) (w : ℝ) := R d (2*n+4) - 2*R d (n+1) + 2*w

lemma trial {d n : ℕ} (hd : 5 ≤ d) (hn : 3 ≤ n) (w : ℝ) :
    ∃ g : ℕ → ℝ, g 0 ≤ D d n w * (mass d (n+1) + w^2*mass d (n-1)) ∧
      (∀ k, 2*n < k → k ≤ 2*n+4 → g k ≤ 0) ∧
      ∀ x, (∑ k ∈ Finset.range (2*n+4+1), g k * P d k x) =
        (D d n w - x^2)*(P d (n+1) x + w*P d (n-1) x)^2 := by
  obtain ⟨u,U⟩ := expand hd (n+1) (n+1) le_rfl
  obtain ⟨v,V⟩ := expand hd (n-1) (n+1) (by omega)
  obtain ⟨r,W⟩ := expand hd (n-1) (n-1) le_rfl
  obtain ⟨t,T⟩ := expand hd (n+2) (n+2) le_rfl
  obtain ⟨l,L⟩ := expand hd n (n+2) (by omega)
  obtain ⟨j,J⟩ := expand hd (n-2) (n+2) (by omega)
  obtain ⟨i,I⟩ := expand hd n n le_rfl
  obtain ⟨k',K⟩ := expand hd (n-2) n (by omega)
  obtain ⟨s,S⟩ := expand hd (n-2) (n-2) le_rfl
  let a := b d (n+1) + w
  let c := w*b d (n-1)
  let g (k : ℕ) := D d n w*(u k + 2*w*v k + w^2*r k) -
    (t k + 2*a*l k + 2*c*j k + a^2*i k + 2*a*c*k' k + c^2*s k)
  refine ⟨g,?_,?_,?_⟩
  · unfold g
    rw [U.const,V.const,W.const,T.const,L.const,J.const,I.const,K.const,S.const]
    simp only [if_neg (show n-1 ≠ n+1 by omega),if_neg (show n ≠ n+2 by omega),
      if_neg (show n-2 ≠ n+2 by omega),if_neg (show n-2 ≠ n by omega),
      if_true,mul_zero,add_zero]
    apply sub_le_self
    have mp1 := mpos hd (n+2)
    have mp2 := mpos hd n
    have := mpos hd (n-2)
    positivity
  · intro k hk hk'
    unfold g
    simp only [V.high k (by omega),W.high k (by omega),J.high k (by omega),
      I.high k (by omega),K.high k (by omega),S.high k (by omega),mul_zero,add_zero]
    by_cases he : k%2 = 0
    · by_cases h : k = 2*n+4
      · rw [U.high k (by omega),L.high k (by omega),show k=n+2+(n+2) by omega,T.top]
        norm_num
      · rw [T.penult k (by omega),show u k = 1 by rw [show k = n+1+(n+1) by omega,U.top],
          show l k = 1 by rw [show k = n+(n+2) by omega,L.top],
          show n+2+(n+2)=2*n+4 by omega,rstep hd (n+1)]
        unfold a D
        linarith
    · rw [U.odd k (by omega),L.odd k (by omega),T.odd k (by omega)]
      simp
  · intro x
    have X : x*(P d (n+1) x + w*P d (n-1) x) =
        P d (n+2) x + a*P d n x + c*P d (n-2) x := by
      have lm := step hd (n-1) x
      rw [show n-1+1=n by omega,show n-1-1=n-2 by omega] at lm
      unfold a c
      have st := step hd (n+1) x
      rw [Nat.add_sub_cancel] at st
      linear_combination st + w * lm
    simp only [g,sub_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [U.eval (2*n+4) (by omega),V.eval (2*n+4) (by omega),W.eval (2*n+4) (by omega),
      T.eval (2*n+4) (by omega),L.eval (2*n+4) (by omega),J.eval (2*n+4) (by omega),I.eval (2*n+4) (by omega),
      K.eval (2*n+4) (by omega),S.eval (2*n+4) (by omega)]
    rw [← mul_pow x,X]
    ring
end
end EvenZonal

namespace EvenZonal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
def V (d n : ℕ) : ℝ :=
  ((d:ℝ)-1)*(d+2*n-2)/((d+n-2)*(d+2*n-1))

variable {d n : ℕ} (hd : 5 ≤ d)
include hd
lemma dim (n : ℕ) :
    h d n ^ 2 / mass d n =
    ((d+n-2).choose n : ℝ) * (d+2*(n:ℝ)-2) / (d+n-2) := by
  have h5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  induction n with
  | zero =>
    have hp : (d:ℝ)-2 ≠ 0 := by linarith
    simp [h,mass,hp]
  | succ n ih =>
    have eq : ((d+n-2:ℕ)+1:ℕ) = d+n.succ-2 := by omega
    have ch := Nat.add_one_mul_choose_eq (d+n-2) n
    rw [eq] at ch
    have ct : ((d+n.succ-2).choose n.succ : ℝ) =
        ((d:ℝ)+n-1) * ((d+n-2).choose n : ℝ) / (n+1) := by
      apply (eq_div_iff (by positivity)).mpr
      have u : ((d+n.succ-2:ℕ):ℝ) = d+(n:ℝ)-1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← u]
      exact_mod_cast ch.symm
    have bp := bpos hd (Nat.succ_pos n)
    have mp := mpos hd n
    have p : 0 < (d:ℝ)+n-2 := by linarith
    have p' : 0 < (d:ℝ)+n-1 := by linarith
    have q : 0 < 2*(n:ℝ)+d-2 := by linarith
    have q' : 0 < 2*(n:ℝ)+d := by linarith
    have step' : h d n.succ^2 / mass d n.succ =
        A d n ^ 2 / b d n.succ * (h d n^2 / mass d n) := by
      rw [h,mass,mul_pow,div_mul_div_comm]
    rw [step',ih,ct]
    simp only [b,B,A,Nat.succ_sub_one,Nat.cast_succ]
    rw [show 2*((n:ℝ)+1)+d-2 = 2*n+d by ring,add_comm (n:ℝ) (d:ℝ)]
    rw [show (d:ℝ)+(n+1)-2 = d+n-1 by ring]
    field_simp (disch := (first | positivity | linarith))
    ring

lemma fisher (hn : 3 ≤ n) :
    0 < (spherical_design_fisher_number d (2*n):ℝ) ∧
    h d n ^ 2 / mass d n / (spherical_design_fisher_number d (2*n):ℝ) = V d n := by
  have h5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have p : 0 < (d:ℝ)+n-2 := by linarith
  have p' : 0 < (d:ℝ)-1 := by linarith
  have q : 0 < (d:ℝ)+2*n-1 := by linarith
  have e : d+n-2+1 = d+n-1 := by omega
  have r1 := Nat.choose_mul_succ_eq (d+n-2) n
  rw [e,show d+n-1-n=d-1 by omega] at r1
  have r2 := Nat.choose_succ_right_eq (d+n-2) (n-1)
  rw [show n-1+1=n by omega,show d+n-2-(n-1)=d-1 by omega] at r2
  have fp : ((spherical_design_fisher_number d (2*n)):ℝ) =
      ((d+n-2).choose n : ℝ) * (d+2*(n:ℝ)-1) / (d-1) := by
    unfold spherical_design_fisher_number
    dsimp only
    rw [if_pos (even_two_mul n),Nat.mul_div_cancel_left n (by decide : 0 < 2)]
    apply (eq_div_iff p'.ne').mpr
    have s : ((d:ℝ)+2*n-1) = ((d+n-1:ℕ):ℝ) + n := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [s,show (d:ℝ)-1 = ((d-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega),Nat.cast_one]]
    exact_mod_cast (by rw [add_mul,mul_add,r1,r2] :
      ((d+n-1).choose n + (d+n-2).choose (n-1))*(d-1) = (d+n-2).choose n*(d+n-1+n))
  have cp : 0 < ((d+n-2).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ d+n-2)
  rw [fp,dim hd]
  exact ⟨by positivity,by unfold V; field_simp⟩
end
end EvenZonal

namespace EvenZonal
set_option maxHeartbeats 2600000
noncomputable section
lemma raw {d n : ℕ} (hd : 5 ≤ d) (hn : 3 ≤ n) {w : ℝ} (hw : 0 ≤ w)
    (hD : 1 ≤ D d n w) :
    ((D d n w-1)*h d (n+1)^2)/(D d n w*(mass d (n+1)+w^2*mass d (n-1)))
      ≤ sSup (spherical_design_lp_values d (2*n)) := by
  obtain ⟨g,hg0,hgt,hgev⟩ := trial hd hn w
  let M := D d n w * (mass d (n+1) + w^2*mass d (n-1))
  have hm : 0 < M := by
    have dp : 0 < D d n w := by linarith
    have mp := mpos hd (n+1)
    have mq := mpos hd (n-1)
    unfold M
    positivity
  let C := 1-g 0/M
  have hc : 0 ≤ C := sub_nonneg.mpr ((div_le_iff₀ hm).mpr (by rw [one_mul]; exact hg0))
  let f := fun k => g k*h d k/M + if k=0 then C else 0
  have ev (x : ℝ) : spherical_zonal_series d (2*n+4) f x =
      (D d n w-x^2)*(P d (n+1) x + w*P d (n-1) x)^2/M + C := by
    rw [spherical_zonal_series_eq_sum_term,← hgev x]
    simp only [f,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,if_true,
      (spherical_zonal_term_one d 0 (by omega)).2,mul_one,Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    unfold P
    ring
  have mem : spherical_zonal_series d (2*n+4) f 1 ∈ spherical_design_lp_values d (2*n) := by
    refine ⟨2*n+4,f,?_,?_,?_,rfl⟩
    · simp [f,C,h]
    · intro k hk hk'
      simp only [f,if_neg (show k≠0 by omega),add_zero]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hgt k hk hk') (hpos hd k).le) hm.le
    · intro x hx
      rw [ev]
      have xs : x^2 ≤ 1 := by simpa using (pow_le_pow_left₀ (abs_nonneg x) hx 2)
      exact add_nonneg (div_nonneg
        (mul_nonneg (sub_nonneg.mpr (xs.trans hD)) (sq_nonneg _)) hm.le) hc
  apply le_trans _ (le_csSup (spherical_design_lp_bounded d _ (by omega)).2 mem)
  rw [ev,one_pow,pone hd,pone hd]
  apply le_add_of_le_of_nonneg _ hc
  apply div_le_div_of_nonneg_right _ hm.le
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hD)
  exact pow_le_pow_left₀ (hpos hd _).le
    (le_add_of_nonneg_right (mul_nonneg hw (hpos hd _).le)) 2

lemma bound {d n : ℕ} (hd : 5 ≤ d) (hn : 3 ≤ n) {w : ℝ} (hw : 0 ≤ w)
    (hD : 1 ≤ D d n w) :
    (D d n w - 1) * A d n ^ 2 * V d n / (D d n w * (b d (n+1) + w^2 / b d n))
      ≤ sSup (spherical_design_lp_values d (2*n)) /
          (spherical_design_fisher_number d (2*n) : ℝ) := by
  obtain ⟨fp,fe⟩ := fisher hd hn
  apply le_trans _ (div_le_div_of_nonneg_right (raw hd hn hw hD) fp.le)
  apply le_of_eq
  have bn := bpos hd (by omega : 0 < n)
  have bp := bpos hd (by omega : 0 < n+1)
  have mp := mpos hd n
  have dp : 0 < D d n w := by linarith
  have m : mass d (n-1) = mass d n / b d n := by
    apply (eq_div_iff bn.ne').mpr
    rw [mul_comm]
    conv => rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),mass,Nat.sub_add_cancel (by omega)]
  rw [← fe,h,mass,m,
      show b d (n+1)*mass d n+w^2*(mass d n/b d n) =
        (b d (n+1)+w^2/b d n)*mass d n by ring]
  have qp : 0 < b d (n+1)+w^2/b d n := by positivity
  field_simp
end
end EvenZonal

theorem spherical_design_lp_even_trial (d n : ℕ) (hd : 5 ≤ d) (hn : 3 ≤ n)
    (w : ℝ) (hw : 0 ≤ w) :
    let A (k : ℕ) := ((k:ℝ)+d-2)/(2*k+d-2)
    let b (k : ℕ) := (k:ℝ)/(2*k+d-2) * A (k-1)
    let R (k : ℕ) := (k:ℝ)*(k-1)/(2*(2*k+d-4))
    let D := R (2*n+4)-2*R (n+1)+2*w
    let V := ((d:ℝ)-1)*(d+2*n-2)/((d+n-2)*(d+2*n-1))
    1 ≤ D → (D-1)*A n^2*V / (D*(b (n+1)+w^2/b n)) ≤
      sSup (spherical_design_lp_values d (2*n)) /
        (spherical_design_fisher_number d (2*n) : ℝ) := by
  intro A b R D V hD
  exact EvenZonal.bound hd hn hw hD
