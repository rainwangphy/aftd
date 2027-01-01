import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAverageShiftCut
import AFTD.Kb.Tcs.UlamResidualCoupling

/-!
# ulam_average_transport

Topic: combinatorics   Node: de918dc69d31

Provenance: helper lemma. IN-3879, OP-4544. Dimension-free priority comparison for ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

On a prime cyclic grid of N cells, for any nonnegative density z of mean one there are nonnegative transports with row sums z and column sums one indexed by two uniform offsets. Averaged over both offsets the mass not translated by zero, one or either offset is at most 1024 times the sum of z times its log clipped above at two.
-/

namespace UCapped
open Finset

-- The clipped entropy still dominates squared Hellinger distance.
private lemma root_cost {z : ℝ} (hz : 0 ≤ z) :
    (Real.sqrt z - 1)^2 ≤ z * min (Real.log z) 2 - z + 1 := by
  have sq := Real.sq_sqrt hz
  have nn := Real.sqrt_nonneg z
  rcases le_total (Real.log z) 2 with h | h
  · rw [min_eq_left h]
    rcases hz.eq_or_lt with h0 | hp
    · rw [← h0]
      norm_num
    have bound := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.2 hp) hp)
    rw [Real.log_div (Real.sqrt_pos.2 hp).ne' hp.ne', Real.log_sqrt hz,
      le_sub_iff_add_le, le_div_iff₀ hp] at bound
    linarith only [bound, sq]
  · rw [min_eq_right h]
    linarith only [sq, nn]

private lemma scalar {z : ℝ} (hz : 0 ≤ z) :
    64 * (min z 2 - 1)^2 + (z - min z 2) ≤
      1024 * (z * min (Real.log z) 2 - z + 1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (root_cost hz) (by norm_num : (0:ℝ) ≤ 1024))
  have sq := Real.sq_sqrt hz
  have nn := Real.sqrt_nonneg z
  rcases le_total z 2 with low | high
  · rw [min_eq_left low]
    have small : (Real.sqrt z + 1)^2 ≤ 16 := by
      linarith only [sq, low, sq_nonneg (Real.sqrt z - 1)]
    have eq : z - 1 = (Real.sqrt z - 1) * (Real.sqrt z + 1) := by
      linarith only [sq]
    rw [eq, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left small (sq_nonneg (Real.sqrt z - 1))]
  · rw [min_eq_right high]
    have lo : (7:ℝ)/5 ≤ Real.sqrt z := by
      by_contra! bad
      linarith only [sq, high, pow_le_pow_left₀ nn bad.le 2]
    linarith only [sq, lo, sq_nonneg (Real.sqrt z - 7/5)]

private lemma center {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    let m := (∑ i, f i) / (Fintype.card α : ℝ)
    (∑ i, (f i - m)^2) ≤ ∑ i, (f i - 1)^2 := by
  intro m
  have hn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have zero : ∑ i, (f i - m) = 0 := by
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, m]
    field_simp
    ring
  calc
    _ = ∑ i, ((f i - m)^2 + 2 * (m - 1) * (f i - m)) := by
      rw [sum_add_distrib, ← mul_sum, zero, mul_zero, add_zero]
    _ ≤ _ := sum_le_sum fun i _ => by linarith only [sq_nonneg (m - 1)]

end UCapped

open Finset

theorem ulam_capped_deviation {α : Type} [Fintype α] [Nonempty α] (z : α → ℝ)
    (hn : ∀ x, 0 ≤ z x) (ht : ∑ x, z x = (Fintype.card α : ℝ)) :
    let f := fun x => min (z x) 2
    let g := fun x => f x - (∑ i, f i) / (Fintype.card α : ℝ)
    64 * (∑ x, (g x)^2) + (∑ x, (z x - f x)) ≤
      1024 * (∑ x, z x * min (Real.log (z x)) 2) := by
  intro f g
  calc
    _ ≤ 64 * (∑ x, (f x - 1)^2) + (∑ x, (z x - f x)) :=
      add_le_add (mul_le_mul_of_nonneg_left (UCapped.center f) (by norm_num : (0:ℝ) ≤ 64)) le_rfl
    _ ≤ ∑ x, 1024 * (z x * min (Real.log (z x)) 2 - z x + 1) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun x _ => UCapped.scalar (hn x)
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ht, sum_const, card_univ, nsmul_eq_mul]
      ring

open Finset
open scoped Classical

theorem ulam_cut_repair {α β : Type} [Fintype α] [Fintype β]
    (E : Finset (α × β)) (p : α → ℝ) (q : β → ℝ) (δ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (eq : (∑ i, p i) = ∑ j, q j) (hd : 0 ≤ δ)
    (cut : ∀ A : Finset α, ∀ B : Finset β,
      (∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ E) →
      (∑ i ∈ A, p i) + (∑ j ∈ B, q j) ≤ (∑ i, p i) + δ) :
    ∃ L : α → β → ℝ, (∀ i j, 0 ≤ L i j) ∧
      (∀ i, (∑ j, L i j) = p i) ∧ (∀ j, (∑ i, L i j) = q j) ∧
      (∑ i, ∑ j, if (i,j) ∈ E then 0 else L i j) ≤ δ := by
  classical
  -- Both extra vertices see all opposite vertices, including each other.
  let P : Option α → ℝ := fun i => i.elim δ p
  let Q : Option β → ℝ := fun j => j.elim δ q
  let D := (univ : Finset (Option α × Option β)).filter fun z =>
    ∀ i, z.1 = some i → ∀ j, z.2 = some j → (i,j) ∈ E
  have pn (i) : 0 ≤ P i := by
    cases i with
    | none => exact hd
    | some i => exact hp i
  have qn (j) : 0 ≤ Q j := by
    cases j with
    | none => exact hd
    | some j => exact hq j
  have tot : (∑ i, P i) = ∑ j, Q j := by
    rw [Fintype.sum_option, Fintype.sum_option]
    exact congrArg (δ + ·) eq
  have cuts : ∀ A : Finset (Option α), ∀ B : Finset (Option β),
      (∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ D) →
      (∑ i ∈ A, P i) + (∑ j ∈ B, Q j) ≤ ∑ i, P i := by
    intro A B empty
    by_cases ha : none ∈ A
    · have hb : B = ∅ := eq_empty_of_forall_notMem fun j hj =>
        empty none ha j hj (by simp [D])
      rw [hb, sum_empty, add_zero]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => pn i
    by_cases hb : none ∈ B
    · have ha' : A = ∅ := eq_empty_of_forall_notMem fun i hi =>
        empty i hi none hb (by simp [D])
      rw [ha', sum_empty, zero_add, tot]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun j _ _ => qn j
    let X := univ.filter (fun i : α => some i ∈ A)
    let Y := univ.filter (fun j : β => some j ∈ B)
    have free : ∀ i ∈ X, ∀ j ∈ Y, (i,j) ∉ E := by
      intro i hi j hj edge
      exact empty _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (by simp [D, edge])
    have left : (∑ i ∈ A, P i) = ∑ i ∈ X, p i := by
      rw [← Fintype.sum_ite_mem A P, Fintype.sum_option, if_neg ha, zero_add]
      exact (sum_filter (fun i : α => some i ∈ A) p).symm
    have right : (∑ j ∈ B, Q j) = ∑ j ∈ Y, q j := by
      rw [← Fintype.sum_ite_mem B Q, Fintype.sum_option, if_neg hb, zero_add]
      exact (sum_filter (fun j : β => some j ∈ B) q).symm
    rw [left, right, Fintype.sum_option, add_comm (P none)]
    exact cut X Y free
  obtain ⟨F, fnn, support, row, col⟩ := UTransport.flow D P Q pn qn tot cuts
  let x := fun i : α => F (some i) none
  let y := fun j : β => F none (some j)
  let s := ∑ j, y j
  have xn (i) : 0 ≤ x i := fnn _ _
  have yn (j) : 0 ≤ y j := fnn _ _
  have sn : 0 ≤ s := sum_nonneg fun j _ => yn j
  have a : F none none + s = δ := by
    have h := row none
    rw [Fintype.sum_option] at h
    exact h
  have b : F none none + (∑ i, x i) = δ := by
    have h := col none
    rw [Fintype.sum_option] at h
    exact h
  have sx : (∑ i, x i) = s := add_left_cancel (b.trans a.symm)
  -- Redistribute precisely the mass that went through the extra vertices.
  let R := fun i j => x i * (y j / s)
  have rn (i j) : 0 ≤ R i j := mul_nonneg (xn i) (div_nonneg (yn j) sn)
  have rr (i) : (∑ j, R i j) = x i := by
    change (∑ j, x i * (y j / s)) = x i
    rw [← mul_sum, ← sum_div]
    by_cases h : s = 0
    · have hi : x i ≤ ∑ k, x k := single_le_sum (f := x) (fun k _ => xn k) (mem_univ i)
      rw [sx, h] at hi
      rw [le_antisymm hi (xn i), zero_mul]
    · exact (congrArg (x i * ·) (div_self h)).trans (mul_one _)
  have rc (j) : (∑ i, R i j) = y j := by
    change (∑ i, x i * (y j / s)) = y j
    rw [← sum_mul, sx]
    by_cases h : s = 0
    · have hj : y j ≤ s := single_le_sum (f := y) (fun k _ => yn k) (mem_univ j)
      rw [h] at hj
      rw [h, zero_mul, le_antisymm hj (yn j)]
    · exact mul_div_cancel₀ _ h
  refine ⟨fun i j => F (some i) (some j) + R i j,
    fun i j => add_nonneg (fnn _ _) (rn i j), ?_, ?_, ?_⟩
  · intro i
    have h := row (some i)
    rw [Fintype.sum_option] at h
    rw [sum_add_distrib, rr, add_comm]
    exact h
  · intro j
    have h := col (some j)
    rw [Fintype.sum_option] at h
    rw [sum_add_distrib, rc, add_comm]
    exact h
  calc
    _ ≤ ∑ i, ∑ j, R i j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : (i,j) ∈ E
      · rw [if_pos h]
        exact rn i j
      · have off : (some i, some j) ∉ D := by simp [D, h]
        simp only [if_neg h, support _ _ off, zero_add, le_refl]
    _ = s := by simp only [rr, sx]
    _ ≤ δ := (le_add_of_nonneg_left (fnn none none)).trans_eq a

namespace UAverage
open Finset
variable {N : ℕ} [Fact N.Prime]

def reach (s : ZMod N × ZMod N) (A : Finset (ZMod N)) :=
  A ∪ A.image (· + 1) ∪ A.image (· + s.1) ∪ A.image (· + s.2)

lemma covers (s : ZMod N × ZMod N) (A : Finset (ZMod N)) (x : ZMod N) (hx : x ∈ A) :
    x ∈ reach s A ∧ x+1 ∈ reach s A ∧ x+s.1 ∈ reach s A ∧ x+s.2 ∈ reach s A := by
  simp [reach,hx]

lemma repair (z : ZMod N → ℝ) (zn : ∀ x, 0 ≤ z x) (zt : ∑ x, z x = N)
    (s : ZMod N × ZMod N) (δ : ℝ)
    (hi : ∀ A, (∑ x ∈ A, z x) - (reach s A).card ≤ δ) :
    ∃ L : ZMod N → ZMod N → ℝ, (∀ i j, 0 ≤ L i j) ∧
      (∀ i, (∑ j, L i j) = z i) ∧ (∀ j, (∑ i, L i j) = 1) ∧
      (∑ i, ∑ j, if j=i ∨ j=i+1 ∨ j=i+s.1 ∨ j=i+s.2 then 0 else L i j) ≤ δ := by
  let E := (univ : Finset (ZMod N × ZMod N)).filter fun p =>
    p.2=p.1 ∨ p.2=p.1+1 ∨ p.2=p.1+s.1 ∨ p.2=p.1+s.2
  have nn : 0 ≤ δ := by simpa [reach] using hi ∅
  have mass : (∑ i, z i) = ∑ _ : ZMod N, (1:ℝ) := by simp [zt,ZMod.card]
  have cut (A B : Finset (ZMod N)) (out : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ E) :
      (∑ i ∈ A, z i) + (∑ _ ∈ B, (1:ℝ)) ≤ (∑ i, z i) + δ := by
    have dis : Disjoint (reach s A) B := by
      refine disjoint_left.mpr fun j hj bj => ?_
      simp only [reach,mem_union,mem_image] at hj
      rcases hj with ((ha|⟨i,ia,rfl⟩)|⟨i,ia,rfl⟩)|⟨i,ia,rfl⟩
      · exact out _ ha _ bj (by simp [E])
      all_goals exact out _ ia _ bj (by simp [E])
    have total : ((reach s A).card:ℝ) + B.card ≤ N := by
      exact_mod_cast (show (reach s A).card + B.card ≤ N by
        rw [← card_union_of_disjoint dis]
        simpa [ZMod.card] using card_le_univ (reach s A ∪ B))
    rw [sum_const,nsmul_eq_mul,mul_one,zt]
    linarith only [total,hi A]
  obtain ⟨L,lp,lr,lc,loss⟩ := ulam_cut_repair E z (fun _ => 1) δ zn (fun _ => zero_le_one)
    mass nn cut
  exact ⟨L,lp,lr,lc,by simpa [E] using loss⟩
end UAverage

open Finset UAverage

theorem ulam_average_transport {N : ℕ} [Fact N.Prime]
    (z : ZMod N → ℝ) (zn : ∀ x, 0 ≤ z x) (zt : ∑ x, z x = N) :
    ∃ L : (ZMod N × ZMod N) → ZMod N → ZMod N → ℝ,
      (∀ s i j, 0 ≤ L s i j) ∧ (∀ s i, (∑ j, L s i j) = z i) ∧
      (∀ s j, (∑ i, L s i j) = 1) ∧
      (∑ s, ∑ i, ∑ j, if j=i ∨ j=i+1 ∨ j=i+s.1 ∨ j=i+s.2 then 0 else L s i j) ≤
        (N:ℝ)^2 * (1024 * ∑ x, z x * min (Real.log (z x)) 2) := by
  classical
  let F (s : ZMod N × ZMod N) (A : Finset (ZMod N)) :=
    (∑ x ∈ A, z x) - (reach s A).card
  have pick (s) : ∃ A, ∀ T, F s T ≤ F s A := by
    obtain ⟨A,_,h⟩ := exists_max_image univ (F s) univ_nonempty
    exact ⟨A,fun T => h T (mem_univ _)⟩
  choose A hi using pick
  choose L nn row col loss using fun s => UAverage.repair z zn zt s _ (hi s)
  refine ⟨L,nn,row,col,(sum_le_sum fun s _ => loss s).trans ?_⟩
  let f := fun x => min (z x) 2
  let m := (∑ x, f x) / (N:ℝ)
  let g := fun x => f x - m
  have np : 0 < (N:ℝ) := by exact_mod_cast (Fact.out (p:=N.Prime)).pos
  have mz : ∑ x, g x = 0 := by
    simp only [g,m,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    field_simp
    ring
  have small : m ≤ 1 := by
    unfold m
    rw [div_le_iff₀ np,one_mul]
    exact (sum_le_sum fun x _ => min_le_left _ _).trans zt.le
  let B := fun s => reach s (A s)
  have cut := ulam_average_shift_cut g mz A B (fun s => covers s (A s))
  let T := ∑ x, (z x - f x)
  have step (s) : F s (A s) ≤ (∑ x ∈ A s, g x) - ((B s).card - ((A s).card:ℝ)) + T := by
    have le : (∑ x ∈ A s, (z x - f x)) ≤ T :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sub_nonneg.mpr (min_le_left _ _))
    rw [sum_sub_distrib] at le
    have b := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) (A s).card)
    simp only [F,g,B,sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith only [le,b]
  have bound : 64 * (∑ x, g x ^2) + T ≤ 1024 * ∑ x, z x * min (Real.log (z x)) 2 := by
    simpa only [ZMod.card] using ulam_capped_deviation z zn (by rwa [ZMod.card])
  refine (sum_le_sum fun s _ => step s).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
  refine (add_le_add cut le_rfl).trans ?_
  linarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg (N:ℝ))]
