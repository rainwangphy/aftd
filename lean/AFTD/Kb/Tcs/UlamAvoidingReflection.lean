import AFTD.Prelude
import AFTD.Kb.Tcs.UlamStoppedTransport
import AFTD.Kb.Tcs.UlamExteriorExpansion
import AFTD.Kb.Tcs.UlamUniformPairing
import AFTD.Kb.Tcs.UlamMarkedCoupling

/-!
# ulam_avoiding_reflection

Topic: combinatorics   Node: a2c0e27109b4

Provenance: helper lemma. IN-3879, OP-4544. Dimension-free priority comparison for ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

Let X and Y be sets of strings of length n over N prime cyclic cells and take an expansion factor L from one to the reciprocal density of X. Suppose fewer than L times half the size of X strings are missing from Y. For B at most N and at least 2^25 times (log L + 2), some x in X and y in Y use at most 10B distinct coordinate sums modulo N and their integer cell indices differ by more than floor(N/B) in every coordinate.
-/

namespace UMaskRotate
open Finset UPath UStop UWideMix ULong
open scoped Classical
variable {n N B : ℕ} [Fact N.Prime]

def roll (g : Equiv.Perm (ZMod N)) (σ : ZMod N) (u : Row n N) : Row n N :=
  fun i => g (u i) + σ

lemma roll_sum (g : Equiv.Perm (ZMod N)) (σ : ZMod N) (f : Row n N → ℝ) :
    (∑ u, f (roll g σ u)) = ∑ u, f u := by
  let e : Equiv.Perm (Row n N) :=
    { toFun := roll g σ
      invFun := fun y i => g.symm (y i - σ)
      left_inv := fun x => by funext i; simp [roll]
      right_inv := fun x => by funext i; simp [roll] }
  exact Equiv.sum_comp e f

def Separate (B : ℕ) (x y : Row n N) :=
  ∃ C : Finset (ZMod N), C.card ≤ 10*B ∧
    ∀ i, x i + y i ∈ C ∧ ((x i).val+N/B < (y i).val ∨ (y i).val+N/B < (x i).val)

lemma mask (bp : 4096 ≤ B) (bn : B ≤ N)
    (g : Equiv.Perm (ZMod N)) (C : Finset (ZMod N)) (cc : C.card ≤ 2*B)
    (cg : ∀ x, x + g x ∈ C ∧ (g x).val ≤ x.val + N/B ∧ x.val ≤ (g x).val + N/B)
    (s : Pair N) (x u : Row n N) (low : 128*(exceptions s x u).card ≤ B)
    (Y : Finset (Row n N)) (no : ∀ y ∈ Y, ¬Separate B x y) :
    8*(univ.filter (fun σ => roll g σ u ∈ Y)).card ≤ N := by
  let F : Finset (ZMod N) := {0,1,s.1,s.2}
  have fc : F.card ≤ 4 := by
    have a := card_insert_le (0 : ZMod N) {1,s.1,s.2}
    have b := card_insert_le (1 : ZMod N) {s.1,s.2}
    have c := card_insert_le s.1 {s.2}
    rw [card_singleton] at c
    unfold F
    omega
  let E := exceptions s x u
  have valid (i : Fin n) (hi : i ∉ E) : u i - x i ∈ F := by
    have h : u i=x i ∨ u i=x i+1 ∨ u i=x i+s.1 ∨ u i=x i+s.2 := by
      by_contra bad
      exact hi (mem_filter.mpr ⟨mem_univ _,bad⟩)
    rcases h with h|h|h|h <;> simp [F,h]
  let S := F ∪ E.image (fun i => u i - x i)
  have sc : S.card ≤ 4+E.card :=
    (card_union_le _ _).trans (Nat.add_le_add fc card_image_le)
  have all (i) : u i - x i ∈ S := by
    by_cases hi : i ∈ E
    · exact mem_union_right _ (mem_image_of_mem _ hi)
    exact mem_union_left _ (valid i hi)
  obtain ⟨T,tc,clear⟩ := bad_shifts_bound g (fun z => (cg z).2) S sc
  have cover : (univ.filter fun σ => roll g σ u ∈ Y) ⊆ T := by
    intro σ hσ
    by_contra st
    apply no _ (mem_filter.mp hσ).2
    let R := (C ×ˢ F).image (fun p => p.1 + σ - p.2)
    let H := E.image (fun i => x i + roll g σ u i)
    refine ⟨R ∪ H,?_,?_⟩
    · have rc : R.card ≤ 2*B*4 :=
        card_image_le.trans ((card_product C F).le.trans (Nat.mul_le_mul cc fc))
      have hc : H.card ≤ E.card := card_image_le
      change 128*E.card ≤ B at low
      exact (card_union_le _ _).trans (by omega)
    intro i
    constructor
    · by_cases hi : i ∈ E
      · exact mem_union_right _ (mem_image_of_mem _ hi)
      refine mem_union_left _ (mem_image.mpr ⟨(u i + g (u i),u i - x i),
        mem_product.mpr ⟨(cg (u i)).1,valid i hi⟩,?_⟩)
      change u i + g (u i) + σ - (u i-x i) = x i + (g (u i)+σ)
      abel
    have ok := clear σ st (x i) (roll g σ u i) (u i) (by
      rw [show roll g σ u i - x i - (g (u i)+σ - u i) = u i-x i by unfold roll; abel]
      exact all i)
    omega
  refine (Nat.mul_le_mul_left 8 ((card_le_card cover).trans tc)).trans ?_
  have mp : 1 ≤ N/B := Nat.div_pos bn (by omega)
  change 128*E.card ≤ B at low
  have le : 8*(4+E.card)*9 ≤ B := by omega
  calc
    _ ≤ 8*((4+E.card)*(9*(N/B))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 8*(4+E.card)*9*(N/B) := by ring
    _ ≤ B*(N/B) := Nat.mul_le_mul_right _ le
    _ ≤ _ := Nat.mul_div_le _ _

lemma missing (C : Finset (Row n N)) (u : Row n N) (g : Equiv.Perm (ZMod N))
    (q : ℝ) (qn : 0 ≤ q) (cheap : q < 1 →
      8*(univ.filter (fun c : ZMod N => roll g c u ∈ C)).card ≤ N) :
    (N:ℝ) * (3/4-q) ≤ ∑ c : ZMod N, absent C (roll g c u) := by
  have recover (c : ZMod N) :
      absent C (roll g c u) = 1 - (if roll g c u ∈ C then 1 else 0) := by
    unfold absent
    split <;> norm_num
  simp_rw [recover]
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one,sum_boole]
  by_cases h : q < 1
  · have le : 8*((univ.filter (fun c : ZMod N => roll g c u ∈ C)).card:ℝ) ≤ (N:ℝ) := by
      exact_mod_cast cheap h
    nlinarith only [le, mul_nonneg ((Nat.cast_nonneg (α:=ℝ) N)) qn,
      (Nat.cast_nonneg (α:=ℝ) N)]
  have le : ((univ.filter (fun c : ZMod N => roll g c u ∈ C)).card:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show (univ.filter (fun c : ZMod N => roll g c u ∈ C)).card ≤ N
      by simpa [ZMod.card] using card_filter_le univ (fun c : ZMod N => roll g c u ∈ C))
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [h])).trans
    (sub_nonneg.mpr le)

lemma holes (bp : 4096 ≤ B) (bn : B ≤ N) (A C : Finset (Row n N)) (an : A.Nonempty)
    (no : ∀ x ∈ A, ∀ y ∈ C, ¬Separate B x y)
    (s : Pair N) (W : Row n N → Row n N → ℝ) (wn : ∀ x u, 0 ≤ W x u)
    (row : ∀ x, (∑ u, W x u) = uniformOn A x)
    (R : ℝ) (rp : 0 < R) (col : ∀ u, R*(∑ x, W x u) ≤ 1)
    (fee : 4 * 128 * (∑ x, ∑ u, W x u * ((exceptions s x u).card:ℝ)) ≤ (B:ℝ)) :
    R ≤ 2 * ((N:ℝ)^n - C.card) := by
  have np : 0 < N := (Fact.out (p:=N.Prime)).pos
  have bpos : 0 < B := by omega
  obtain ⟨g,H,hh,hg⟩ := reverse_blocks bpos bn
  let cost (x u : Row n N) := 128 / (B:ℝ) * (exceptions s x u).card
  let score (x u : Row n N) (c : ZMod N) := W x u * absent C (roll g c u)
  have inner (x u : Row n N) :
      (N:ℝ) * (3/4*W x u - 128/(B:ℝ)*(W x u * (exceptions s x u).card)) ≤
        ∑ c : ZMod N, score x u c := by
    unfold score
    rw [←mul_sum]
    by_cases h : x ∈ A
    · have haveit (low : cost x u < 1) :
          8*(univ.filter (fun c : ZMod N => roll g c u ∈ C)).card ≤ N := by
        refine mask bp bn g H hh hg s x u ?_ C (no x h)
        unfold cost at low
        rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < (B:ℝ)),one_mul] at low
        exact_mod_cast low.le
      have h0 : 0 ≤ cost x u := by unfold cost; positivity
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (UMaskRotate.missing C u g _ h0 haveit) (wn x u))
      unfold cost
      ring
    have le := single_le_sum (f:=W x) (fun j _ => wn x j) (mem_univ u)
    rw [row,uniformOn,if_neg h] at le
    rw [le_antisymm le (wn x u)]
    simp
  have total : (∑ x, ∑ u, W x u) = 1 := by simp_rw [row]; exact UPath.unit A an
  have low : (N:ℝ) * (1/2) ≤ ∑ x, ∑ u, ∑ c : ZMod N, score x u c := by
    refine le_trans ?_ (sum_le_sum fun x _ => sum_le_sum fun u _ => inner x u)
    simp only [←mul_sum,sum_sub_distrib,total]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_mul_eq_mul_div 128]
    have fe := (div_le_iff₀ (by positivity : 0 < (B:ℝ))).mpr
      (by linarith only [fee] :
        128*(∑ x, ∑ u, W x u * ((exceptions s x u).card:ℝ)) ≤ 1/4 * (B:ℝ))
    linarith only [fe]
  have upper (c : ZMod N) :
      R * (∑ u, ∑ x, score x u c) ≤ (N:ℝ)^n - C.card := by
    have count : (∑ v, absent C v) = (N:ℝ)^n - C.card := by
      have eq (v) : absent C v = 1 - (if v ∈ C then 1 else 0) := by
        unfold absent
        split <;> norm_num
      simp only [eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
        ZMod.card,nsmul_eq_mul,mul_one,Nat.cast_pow,sum_boole,filter_mem_eq_inter,univ_inter]
    rw [←count,←roll_sum g c (absent C),mul_sum]
    refine sum_le_sum fun u _ => ?_
    unfold score
    rw [←sum_mul,←mul_assoc]
    have nn : 0 ≤ absent C (roll g c u) := by unfold absent; split <;> norm_num
    exact mul_le_of_le_one_left nn (col u)
  have all : R * ((N:ℝ) * (1/2)) ≤ (N:ℝ) * ((N:ℝ)^n - C.card) := by
    refine (mul_le_mul_of_nonneg_left low rp.le).trans ?_
    have swap :
        (∑ x, ∑ u, ∑ c : ZMod N, score x u c) =
          ∑ c : ZMod N, ∑ u, ∑ x, score x u c := by
      rw [sum_comm]
      simp_rw [sum_comm (f:=fun x c => score x _ c)]
      exact sum_comm
    rw [swap,mul_sum]
    exact (sum_le_sum fun c _ => upper c).trans_eq (by
      rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card])
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  linarith only [all]


end UMaskRotate

open Finset

theorem ulam_avoiding_reflection {n N B : ℕ} [Fact N.Prime] (L : ℝ) (lp : 1 ≤ L)
    (pay : 2^25 * (Real.log L + 2) ≤ B) (bn : B ≤ N)
    (X Y : Finset (Fin n → ZMod N)) (big : L * X.card ≤ (N:ℝ)^n)
    (loss : 2 * ((N:ℝ)^n - Y.card) < L * X.card) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ C : Finset (ZMod N), C.card ≤ 10*B ∧
      ∀ i, x i + y i ∈ C ∧
        ((x i).val + N/B < (y i).val ∨ (y i).val + N/B < (x i).val) := by
  classical
  have yb : (Y.card:ℝ) ≤ (N:ℝ)^n := by
    exact_mod_cast (show Y.card ≤ N^n by simpa [UPath.Row,Fintype.card_fun,ZMod.card] using card_le_univ Y)
  have pos : 0 < L * X.card := by linarith only [loss,yb]
  have xp : 0 < (X.card:ℝ) := pos_of_mul_pos_right pos (by linarith only [lp])
  have xn : X.Nonempty := card_pos.mp (by exact_mod_cast xp)
  have log := Real.log_nonneg lp
  have bp : 4096 ≤ B := by
    exact_mod_cast (show (4096:ℝ) ≤ B by linarith only [log,pay])
  by_contra bad
  have no : ∀ x ∈ X, ∀ y ∈ Y, ¬ UMaskRotate.Separate B x y := by
    rintro x hx y hy ⟨C,cc,h⟩
    exact bad ⟨x,hx,y,hy,C,cc,h⟩
  obtain ⟨W,nn,row,col,fee⟩ := ulam_stopped_transport X xn L lp big
  let toll (s : UStop.Pair N) :=
    ∑ x, ∑ u, W s x u * ((ULong.exceptions s x u).card:ℝ)
  have total : (∑ s, toll s) ≤ (N:ℝ)^2 * (1024*(Real.log L+2)) := by
    unfold toll
    simp_rw [← ULong.misses]
    rw [←mul_assoc]
    exact fee
  obtain ⟨a,_,lo⟩ := exists_min_image univ toll univ_nonempty
  have price : toll a ≤ 1024*(Real.log L+2) := by
    have all := (sum_le_sum lo).trans total
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul,←sq] at all
    have np : 0 < N := (Fact.out (p:=N.Prime)).pos
    exact le_of_mul_le_mul_left all (by positivity)
  apply loss.not_ge
  refine UMaskRotate.holes bp bn X Y xn no a (W a) (nn a) (row a) _ pos (col a) ?_
  change 4 * 128 * toll a ≤ (B:ℝ)
  linarith only [price,pay,log]
