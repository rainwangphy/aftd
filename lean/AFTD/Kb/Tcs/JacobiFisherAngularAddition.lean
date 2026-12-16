import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherAngularSquareSeries
import AFTD.Kb.Tcs.JacobiFisherAngularLinearProjection
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# jacobi_fisher_angular_addition

Topic: combinatorics   Node: 311fe181a752

Provenance: helper lemma. OP-3727. Auxiliary calculation for the all-orders ultraspherical case suggested by arXiv:2612.17520, Section 4. Successively remove model sequences supported from each index onward. The finite binomial ratio identity makes later projections vanish, and the contribution of each model is a nonnegative factor times the square series.

For μ≥1, 0≤y≤1 and natural n, any real sequence z with nonnegative projections D(μ,z,m) through m=n gives a nonnegative value of F(μ,z,n,y). The projections use the normalized degree-m symmetric Jacobi modes. F substitutes y to the j times z at j for the j-th monomial in the normalized degree-n ultraspherical series.
-/

open Finset Polynomial
namespace JFAng
noncomputable section
set_option maxHeartbeats 1400000

def mode (μ : ℝ) (l j : ℕ) :=
    (j.choose l:ℝ)*((-1:ℝ)^l*r (μ+l) (j-l)/r (2*(μ+l)) (j-l))

lemma cut (μ : ℝ) (l n : ℕ) (f : ℕ → ℝ) :
    B (l+n) (fun j _ => f j * mode μ l j) =
    ((l+n).choose l:ℝ) * B n (fun j _ =>
      f (l+j)*((-1:ℝ)^l*r (μ+l) j/r (2*(μ+l)) j)) := by
  unfold B mode
  rw [Nat.add_assoc,sum_range_add]
  have z : (∑ i ∈ range l, ((l+n).choose i:ℝ)*
      (f i*((i.choose l:ℝ)*((-1:ℝ)^l*r (μ+l) (i-l)/r (2*(μ+l)) (i-l)))))=0 := by
    apply sum_eq_zero
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [z,zero_add,mul_sum]
  apply sum_congr rfl
  intro j _
  have t : ((l+n).choose (l+j):ℝ)*((l+j).choose l:ℝ) =
      ((l+n).choose l:ℝ)*(n.choose j:ℝ) := by
    have e := Nat.choose_mul (n:=l+n) (Nat.le_add_right l j)
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at e
    exact_mod_cast e
  dsimp only
  rw [Nat.add_sub_cancel_left]
  linear_combination (f (l+j)*((-1:ℝ)^l*r (μ+l) j/r (2*(μ+l)) j))*t

lemma dmode {μ : ℝ} (hm : 0<μ) (l m : ℕ) (hl : l < m) :
    D μ (mode μ l) m = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m=l+(n+1) := ⟨m-l-1,by omega⟩
  let a : ℝ := ↑(l+(n+1))+2*μ-1
  have p : 0<2*(μ+l) := by positivity
  rw [D,cut]
  change ((l+(n+1)).choose l:ℝ)*B (n+1) (fun j _ =>
    (-1:ℝ)^(l+j)*r a (l+j)/r μ (l+j)*((-1:ℝ)^l*r (μ+l) j/r (2*(μ+l)) j))=0
  have v := ratio (a+l) (2*(μ+l)) p (n+1)
  rw [show 2*(μ+l)-(a+l)=-(n:ℝ) by unfold a;push_cast;ring,rl (-(n:ℝ))] at v
  simp only [neg_add_cancel,mul_zero,zero_div] at v
  let c := (-1:ℝ)^l*r a l/r μ l*(-1:ℝ)^l
  refine mul_eq_zero_of_right _ ?_
  refine Eq.trans (b:=c*B (n+1) (fun j _ =>
    (-1:ℝ)^j*r (a+l) j/r (2*(μ+l)) j)) ?_ (by rw [v,mul_zero])
  rw [bm]
  apply bc
  intro j _ _
  unfold c
  rw [pow_add,ra a,ra μ]
  have u := rp hm l
  have w' := rp (show 0<μ+l by positivity) j
  have t' := rp p j
  field_simp

lemma fmode {μ y : ℝ} (hm : 1≤μ) (hy : 0≤y) (hy' : y≤1) (l m : ℕ) (hl : l ≤ m) :
    0 ≤ F μ (mode μ l) m y := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m=l+n := ⟨m-l,by omega⟩
  let a := (↑(l+n):ℝ)+2*μ
  let c := ((l+n).choose l:ℝ)*(r a l/r (μ+1/2) l*y^l)
  have h : 0<μ := by linarith
  have p := rp (show 0<μ+1/2 by positivity) l
  have q := rp (show 0<a by unfold a; positivity) l
  have pc : 0≤c := by unfold c;positivity
  refine le_trans (mul_nonneg pc (jacobi_fisher_angular_square_series (show 1≤μ+l by linarith [Nat.cast_nonneg (α:=ℝ) l]) n y hy'))
    (le_of_eq ?_)
  unfold F
  simp_rw [mul_right_comm _ (mode μ l _) (y^_)]
  rw [cut]
  unfold c B
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold G
  dsimp only
  rw [ra _ l j,ra (μ+1/2),pow_add,pow_add]
  have eq : a+l = n+2*(μ+l) := by unfold a;push_cast;ring
  have eq' : μ+1/2+l = μ+l+1/2 := by ring
  rw [←eq,eq',show (-1:ℝ)^l * (-1:ℝ)^j=(-1:ℝ)^j*(-1:ℝ)^l by ring]
  unfold a
  have u := rp (show 0<μ+l+1/2 by positivity) j
  have v := rp (show 0<2*(μ+l) by positivity) j
  field_simp
  ring_nf
  simp
end
end JFAng
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

open Finset JFAng in
theorem jacobi_fisher_angular_addition {μ y : ℝ} (hm : 1≤μ) (hy : 0≤y) (hy' : y≤1) (n : ℕ)
    (z : ℕ → ℝ) (hd : ∀ m ≤ n, 0 ≤ D μ z m) : 0 ≤ F μ z n y := by
  have hl : 0<μ := by linarith
  suffices aux : ∀ t l : ℕ, l+t=n+1 → ∀ u : ℕ → ℝ,
      (∀ i < l, u i = 0) → (∀ i, l ≤ i → i≤n → 0 ≤ D μ u i) → 0 ≤ JFAng.F μ u n y by
    exact aux (n+1) 0 (by omega) z (by intros;omega) (fun m _ => hd m)
  intro t
  induction t with
  | zero =>
    intro l e u hu _
    unfold JFAng.F B
    apply sum_nonneg
    intro i hi
    dsimp only
    rw [hu i (by have := mem_range.mp hi;omega)]
    simp
  | succ t ih =>
    intro l e u hu hd'
    have ln : l ≤ n := by omega
    let c := (-1:ℝ)^l*u l
    have cl : 0 ≤ c := by
      have h := hd' l le_rfl ln
      unfold D B at h
      rw [sum_eq_single l] at h
      · rw [Nat.choose_self,Nat.cast_one,one_mul] at h
        apply nonneg_of_mul_nonneg_right _ (div_pos
          (rp (show 0<l+2*μ-1 by linarith [Nat.cast_nonneg (α:=ℝ) l]) l) (rp hl l))
        unfold c
        dsimp only at h
        exact le_trans h (le_of_eq (by ring))
      · intro i hi hi'
        dsimp only
        rw [hu i (by have := mem_range.mp hi;omega)]
        simp
      · simp
    let v := fun j => u j - c*mode μ l j
    have vl (i : ℕ) (hi : i < l+1) : v i=0 := by
      rcases (show i≤l by omega).eq_or_lt with h|h
      · subst i
        have sw : (-1:ℝ)^l*(-1:ℝ)^l=1 := by rw [←pow_add,←two_mul,pow_mul];norm_num
        simp [v,c,mode,mul_right_comm ((-1:ℝ)^l) (u l),sw]
      simp [v,hu i h,mode,Nat.choose_eq_zero_of_lt h]
    have dp (i : ℕ) (hi : l+1 ≤ i) (hn : i≤n) : 0 ≤ D μ v i := by
      have q := dmode hl l i hi
      have e' : D μ v i = D μ u i-c*D μ (mode μ l) i := by
        simp only [D,v,B,mul_sum,←sum_sub_distrib]
        apply sum_congr rfl;intros;ring
      rw [e',q,mul_zero,sub_zero]
      exact hd' i (by omega) hn
    refine le_trans (add_nonneg (ih (l+1) (by omega) v vl dp) (mul_nonneg cl (fmode hm hy hy' l n ln)))
      (le_of_eq ?_)
    simp only [JFAng.F,v,B,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intros;ring
