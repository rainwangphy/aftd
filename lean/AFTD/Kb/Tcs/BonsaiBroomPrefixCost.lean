import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiBroomFactor
import AFTD.Kb.Tcs.F

/-!
# bonsai_broom_prefix_cost

Topic: combinatorics   Node: 93592e65be01

Provenance: helper lemma. OP-3598, growth obstruction for the side exchange in the normalized cut polynomial. Complements the finite prefix construction of experiments 65697 and 65702. The path lengths were tested in experiment 65716.

Fix any natural n and a list of triples (j,i,h). Suppose that for every commutative ring and every x with x^(n+2)=0, the product of the factors at (x,0,i,j) times 1+x−x² equals the product of the factors at (x,0,h,j). Then the larger of the two sums of path lengths i+1 and h+1 over entries with j=0 is at least the sum of Fibonacci numbers of indices n and n+2.
-/

namespace BonsaiCost
open PowerSeries

private abbrev P := PowerSeries ℤ
private abbrev Row := ℕ × ℕ × ℕ
private noncomputable def slope (f : P) := X * derivative ℤ f * invOfUnit f 1

variable {f g : P} {k : ℕ}

private theorem realize (hf : constantCoeff f = 1) :
    slope f * f = X * derivative ℤ f := by
  unfold slope
  rw [mul_assoc,invOfUnit_mul _ 1 hf,mul_one]

private theorem mul (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    slope (f*g) = slope f + slope g := by
  have h : constantCoeff (f*g) = 1 := by simp [hf,hg]
  have ne : f*g ≠ 0 := by intro e; rw [e,map_zero] at h; omega
  apply mul_right_cancel₀ ne
  rw [realize h,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination -g * realize hf - f * realize hg

private theorem agree (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (h : (X:P)^(k+1) ∣ f-g) : coeff k (slope f) = coeff k (slope g) := by
  have hd : (X:P)^(k+1) ∣ X * derivative ℤ (f-g) := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul,coeff_derivative,(X_pow_dvd_iff.mp h) (m+1) hm,zero_mul]
  have hd' : (X:P)^(k+1) ∣ (slope f - slope g)*f := by
    have eq : (slope f - slope g)*f = X * derivative ℤ (f-g) - slope g * (f-g) := by
      rw [map_sub]
      linear_combination realize hf - realize hg
    rw [eq]
    exact dvd_sub hd (dvd_mul_of_dvd_right h _)
  have hd'' := dvd_mul_of_dvd_left hd' (invOfUnit f 1)
  rw [mul_assoc,mul_invOfUnit _ 1 hf,mul_one] at hd''
  exact sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp hd'' k (by omega))

private noncomputable def line (r : ℕ) : P := 1 - X^(r+1)
private theorem line_one (r : ℕ) : constantCoeff (line r) = 1 := by simp [line]

private theorem line_coeff (r m : ℕ) :
    -(r+1:ℤ) ≤ coeff m (slope (line r)) ∧ coeff m (slope (line r)) ≤ 0 := by
  have h := realize (line_one r)
  have h1 : X * derivative ℤ (line r) = -((r+1:P)*X^(r+1)) := by
    simp only [line,map_sub,derivative_one,derivative_pow,derivative_X,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel,mul_one]
    ring
  rw [h1] at h
  generalize hs : slope (line r) = F at *
  have step (d : ℕ) : coeff d F -
      (if r+1 ≤ d then coeff (d-(r+1)) F else 0) =
      -((r+1:ℤ)*(if d = r+1 then 1 else 0)) := by
    have he := congrArg (coeff d) h
    rw [line,mul_sub,mul_one,map_sub,coeff_mul_X_pow',map_neg,add_mul,one_mul,map_add,
      ← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,coeff_X_pow] at he
    rw [add_mul,one_mul]
    exact he
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have e := step m
    rcases lt_trichotomy m (r+1) with hlt|he|hgt
    · rw [if_neg (by omega),if_neg (by omega)] at e
      omega
    · subst m
      have e0 := step 0
      simp at e0
      simp [e0] at e
      omega
    · rw [if_pos (by omega),if_neg (by omega)] at e
      have := ih (m-(r+1)) (by omega)
      omega

private noncomputable def S : P := 1 + X - X^2
private theorem S_one : constantCoeff S = 1 := by simp [S]

private theorem S_coeff (n : ℕ) :
    coeff (n+1) (slope S) = (-1:ℤ)^n * ((Nat.fib n:ℤ) + Nat.fib (n+2)) := by
  have h := realize S_one
  have hh : X * derivative ℤ S = X - (X^2 + X^2) := by
    simp only [S,map_sub,map_add,derivative_one,derivative_pow,derivative_X]
    norm_num
    ring
  rw [hh,S,mul_sub,mul_add,mul_one] at h
  generalize hs : slope (1 + X - X^2) = F at h
  unfold S
  rw [hs]
  have f0 : coeff 0 F = 0 := by
    have := congrArg (coeff 0) h
    simpa using this
  have f1 : coeff 1 F = 1 := by
    have := congrArg (coeff 1) h
    simpa [coeff_mul_X_pow',coeff_succ_mul_X,f0,coeff_X_pow] using this
  have f2 : coeff 2 F = -3 := by
    have he := congrArg (coeff 2) h
    simp [coeff_mul_X_pow',coeff_succ_mul_X,f0,f1,coeff_X_pow,coeff_X] at he
    omega
  have rule (d : ℕ) : coeff (d+3) F = coeff (d+1) F - coeff (d+2) F := by
    have he := congrArg (coeff (d+3)) h
    simp [coeff_mul_X_pow',coeff_succ_mul_X,coeff_X_pow,coeff_X,show d+3 ≠ 2 by omega,
      show 2 ≤ d+3 by omega] at he
    omega
  induction n using Nat.twoStepInduction with
  | zero => norm_num [f1,Nat.fib_add_two]
  | one => norm_num [f2,Nat.fib_add_two]
  | more n h0 h1 =>
    rw [rule,h0,h1,Nat.fib_add_two (n:=n+2),Nat.fib_add_two (n:=n),pow_succ,pow_succ]
    push_cast
    ring

private noncomputable def broom (i j : ℕ) : P := bonsai_broom_factor X 0 i j
private theorem broom_one (i j : ℕ) : constantCoeff (broom i j) = 1 := by
  simp [broom,bonsai_broom_factor]

private theorem path (i : ℕ) : broom i 0 * line 0 = line i := by
  simp only [broom,bonsai_broom_factor,sub_zero,pow_zero,mul_one,line,pow_one]
  have h := geom_sum_mul (X:P) i
  linear_combination -X * h

private theorem diff (a b j n : ℕ) :
    let v := coeff n (slope (broom a j)) - coeff n (slope (broom b j))
    (-(if j=0 then (a+1:ℤ) else 0)) ≤ v ∧ v ≤ (if j=0 then (b+1:ℤ) else 0) := by
  intro v
  by_cases hj : j = 0
  · subst j
    have h (i : ℕ) := mul (broom_one i 0) (line_one 0)
    have eq (i : ℕ) : coeff n (slope (line i)) =
        coeff n (slope (broom i 0)) + coeff n (slope (line 0)) := by
      rw [← map_add,← h,path]
    have u := line_coeff a n
    have w := line_coeff b n
    rw [eq] at u w
    unfold v
    simp only [if_true]
    omega
  · have same : broom a j = broom b j := by
      simp [broom,bonsai_broom_factor,zero_pow hj]
    simp [v,hj,same]

private noncomputable def pro (ps : List Row) (s : Row → ℕ) : P :=
  (ps.map (fun p => broom (s p) p.1)).prod

private theorem pro_one (ps : List Row) (s : Row → ℕ) : constantCoeff (pro ps s) = 1 := by
  induction ps with
  | nil => simp [pro]
  | cons p ps ih =>
    change constantCoeff (broom (s p) p.1 * pro ps s) = 1
    rw [map_mul,broom_one,ih,one_mul]

private def mass (ps : List Row) (s : Row → ℕ) : ℕ :=
  (ps.map (fun p => if p.1=0 then s p+1 else 0)).sum

private theorem bound (ps : List Row) (s t : Row → ℕ) (m : ℕ) :
    let v := coeff m (slope (pro ps s)) - coeff m (slope (pro ps t))
    (-(mass ps s:ℤ)) ≤ v ∧ v ≤ (mass ps t:ℤ) := by
  induction ps with
  | nil => simp [mass,pro]
  | cons p ps ih =>
    have h := diff (s p) (t p) p.1 m
    have hh (u : Row → ℕ) : coeff m (slope (pro (p::ps) u)) =
        coeff m (slope (broom (u p) p.1)) + coeff m (slope (pro ps u)) := by
      change coeff m (slope (broom (u p) p.1 * pro ps u)) = _
      rw [mul (broom_one _ _) (pro_one _ _),map_add]
    have ma (u : Row → ℕ) : mass (p::ps) u = (if p.1=0 then u p+1 else 0) + mass ps u := rfl
    dsimp only at h ih ⊢
    rw [ma,ma,hh,hh]
    by_cases hj : p.1=0 <;> simp only [hj,if_false,if_true] at h ⊢ <;> omega

private theorem quo (n : ℕ) (ps : List Row) (s t : Row → ℕ)
    (h : ∀ (R : Type) [CommRing R] (x : R), x^(n+2) = 0 →
       (1+x-x^2) * (ps.map (fun p => bonsai_broom_factor x 0 (s p) p.1)).prod =
       (ps.map (fun p => bonsai_broom_factor x 0 (t p) p.1)).prod) :
    (X:P)^(n+2) ∣ S * pro ps s - pro ps t := by
  let I : Ideal P := Ideal.span {(X:P)^(n+2)}
  let f := Ideal.Quotient.mk I
  have h0 : (f X)^(n+2) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have eval (u : Row → ℕ) : f (pro ps u) =
      (ps.map (fun p => bonsai_broom_factor (f X) 0 (u p) p.1)).prod := by
    simp [pro,broom,bonsai_broom_factor,map_list_prod,List.map_map,Function.comp_def,map_sum]
  have e : f (S * pro ps s - pro ps t) = 0 := by
    rw [map_sub,map_mul,eval,eval,sub_eq_zero]
    simpa [S] using h (P ⧸ I) (f X) h0
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)

end BonsaiCost

theorem bonsai_broom_prefix_cost (n : ℕ) (ps : List (ℕ × ℕ × ℕ))
    (h : ∀ (R : Type) [CommRing R] (x : R), x^(n+2) = 0 →
       (1+x-x^2) * (ps.map (fun p => bonsai_broom_factor x 0 p.2.1 p.1)).prod =
       (ps.map (fun p => bonsai_broom_factor x 0 p.2.2 p.1)).prod) :
    Nat.fib n + Nat.fib (n+2) ≤
      max (ps.map (fun p => if p.1=0 then p.2.1+1 else 0)).sum
          (ps.map (fun p => if p.1=0 then p.2.2+1 else 0)).sum := by
  let s := fun p : ℕ × ℕ × ℕ => p.2.1
  let t := fun p : ℕ × ℕ × ℕ => p.2.2
  have e := BonsaiCost.agree (k:=n+1)
    (show PowerSeries.constantCoeff (BonsaiCost.S * BonsaiCost.pro ps s) = 1 by
      rw [map_mul,BonsaiCost.S_one,BonsaiCost.pro_one,one_mul])
    (BonsaiCost.pro_one ps t) (BonsaiCost.quo n ps s t h)
  rw [BonsaiCost.mul BonsaiCost.S_one (BonsaiCost.pro_one _ _),map_add,BonsaiCost.S_coeff] at e
  have hb := BonsaiCost.bound ps s t (n+1)
  change Nat.fib n + Nat.fib (n+2) ≤ max (BonsaiCost.mass ps s) (BonsaiCost.mass ps t)
  have hs : (-1:ℤ)^n = 1 ∨ (-1:ℤ)^n = -1 := by
    clear e hb h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; rcases ih with u|u <;> simp [u]
  rcases hs with hs|hs <;> rw [hs] at e <;> omega
