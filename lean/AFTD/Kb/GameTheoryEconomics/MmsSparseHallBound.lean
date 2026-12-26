import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MmsSparseHallTail

/-!
# mms_sparse_hall_bound

Topic: fair_division   Node: 438a11bd1c32

Provenance: helper lemma. OP-4106, IN-2760. Helper for mms_sparse_permutation, the shared-good step of the half-MMS campaign. See state/campaigns/subadditive_half_mms/permutation.md. The parameters are from experiments 78997 and 79711.

For n positive consider a nonnegative weighted finite space. Each of n vertices has 160 lists of 200 endpoints at each position from 0 through n, with endpoints among n vertices. For every subset of vertices, choose one position and list per vertex. For each target set and subset of individual endpoint tests, the weight of outcomes sending all those tests into the target is assumed at most the target density to the number of tests. Then the weight of outcomes with the following obstruction is at most 1/15. There are h vertices and h targets, with h positive and at most 51 percent of n, and one list per chosen vertex with total position sum at most n, such that at least 180 of the 200 endpoints in each chosen list land among the targets.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
namespace MmsHallCount
open Finset MmsBids
open scoped Classical
noncomputable section

variable {Z : Type} [Fintype Z] {n h : ℕ}

def q (x : ℝ) := 9^200 / 8^180 * x^180

lemma power (x : ℝ) (hx : 0 < x) (eq : (n:ℝ)*x = h) :
    (1+x)^n ≤ (3:ℝ)^h := by
  have a : 1+x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  calc
    _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity) a _
    _ = (Real.exp 1)^h := by rw [← Real.exp_nat_mul,eq,← Real.exp_nat_mul, mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _

lemma choose (x : ℝ) (hx : 0 < x) (eq : (n:ℝ)*x = h) (le : h ≤ n) :
    (n.choose h : ℝ) ≤ (3/x)^h := by
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (power x hx eq)
  rw [add_comm,add_pow]
  simpa only [one_pow,mul_one] using
    (single_le_sum (f:=fun i => x^i * 1^(n-i) * (n.choose i:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le le)))

lemma discount (x : ℝ) (hx : 0 < x) (hu : x ≤ 51/100) (k : ℕ) :
    (∑ i : Fin k, ((1+x)⁻¹)^(i:ℕ)) ≤ 2/x := by
  suffices (∑ i : Fin k, ((1+x)⁻¹)^(i:ℕ)) ≤ (1+x)/x by
    exact this.trans (div_le_div_of_nonneg_right (by linarith) hx.le)
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,← sum_mul]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ih (by positivity))) ?_
    exact le_of_eq (by field_simp; ring)

lemma localBound (x : ℝ) (hx : 0 < x) (hu : x ≤ 51/100) :
    (3/x) * (3/x) * (3 * ((320/x) * q x)) ≤ 1/16 := by
  calc
    _ = 8640 * (9^200 / 8^180) * x^177 := by
      unfold q
      field_simp
      ring
    _ ≤ 8640 * (9^200 / 8^180) * (51/100:ℝ)^177 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hu _) (by positivity)
    _ ≤ _ := by norm_num

abbrev Tag (n : ℕ) := Fin (n+1) × Fin 160

def defect (B : Fin n → Tag n → Finset (Fin n) → Z → Prop)
    (S Y : Finset (Fin n)) (z : Z) : Prop :=
    ∃ u : S → Tag n, (∑ i, ((u i).1:ℕ)) ≤ n ∧ ∀ i : S, B i (u i) Y z

lemma one (w : Z → ℝ) (pos : ∀ z, 0 ≤ w z) (B : Fin n → Tag n → Finset (Fin n) → Z → Prop)
    (S Y : Finset (Fin n)) (s : S.card = h) (x : ℝ) (hx : 0 < x) (hu : x ≤ 51/100)
    (eq : (n:ℝ)*x = h)
    (bad : ∀ u : S → Tag n, (∑ z, w z * ind (∀ i : S, B i (u i) Y z)) ≤ (q x)^h) :
    (∑ z, w z * ind (defect B S Y z)) ≤ (3 * ((320/x) * q x))^h := by
  let r : Tag n → ℝ := fun a => (1+x)⁻¹ ^ (a.1:ℕ)
  let f (u : S → Tag n) := (3:ℝ)^h * ∏ i, r (u i)
  have f0 (u) : 0 ≤ f u := by unfold f r; positivity
  have rr : ∑ a, r a ≤ 320/x := by
    rw [Fintype.sum_prod_type]
    simp only [r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (discount x hx hu (n+1)) (by norm_num : (0:ℝ) ≤ 160)).trans
      (le_of_eq (by ring))
  have cover (z : Z) : ind (defect B S Y z) ≤
      ∑ u : S → Tag n, f u * ind (∀ i : S, B i (u i) Y z) := by
    have a (u : S → Tag n) (_ : u ∈ univ) : 0 ≤ f u * ind (∀ i : S, B i (u i) Y z) :=
      mul_nonneg (f0 u) (ind_nonneg _)
    by_cases he : defect B S Y z
    · rw [ind_true he]
      obtain ⟨u,low,t⟩ := he
      refine le_trans ?_ (single_le_sum a (mem_univ u))
      rw [ind_true t,mul_one]
      unfold f r
      rw [prod_pow_eq_pow_sum,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
      exact (pow_le_pow_right₀ (by linarith) low).trans (power x hx eq)
    · simpa only [ind,if_neg he] using (sum_nonneg a)
  calc
    _ ≤ ∑ z, w z * ∑ u : S → Tag n, f u * ind (∀ i : S, B i (u i) Y z) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cover z) (pos z)
    _ = ∑ u : S → Tag n, f u * ∑ z, w z * ind (∀ i : S, B i (u i) Y z) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => mul_left_comm _ _ _
    _ ≤ ∑ u : S → Tag n, f u * (q x)^h :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (bad u) (f0 u)
    _ = (3 * ((∑ a, r a) * q x))^h := by
      unfold f
      rw [← sum_mul,← mul_sum,← Fintype.prod_sum (fun _ : S => r)]
      simp [s,mul_pow,mul_assoc]
    _ ≤ _ := pow_le_pow_left₀ (by unfold q r; positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rr (by unfold q; positivity))
        (by norm_num)) _
end
end MmsHallCount

namespace MmsHallCount
open Finset MmsBids
open scoped Classical
noncomputable section
variable {Z : Type} [Fintype Z] {n : ℕ}

def hits (a : Z → Fin n → Tag n → Fin 200 → Fin n)
    (i : Fin n) (u : Tag n) (Y : Finset (Fin n)) (z : Z) : Prop :=
  180 ≤ (@Finset.filter (Fin 200) (fun j => a z i u j ∈ Y) (fun _ => Classical.propDecidable _) univ).card

def crowd (a : Z → Fin n → Tag n → Fin 200 → Fin n) (h : ℕ) (z : Z) : Prop :=
  ∃ S Y : Finset (Fin n), S.card = h ∧ Y.card = h ∧ defect (hits a) S Y z

lemma geom (n : ℕ) : ∑ i : Fin n, (1/16:ℝ)^(i:ℕ) ≤ 16/15 := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,← sum_mul]
    linarith

end
end MmsHallCount

set_option maxHeartbeats 1600000 in
open Finset MmsBids MmsHallCount in
theorem mms_sparse_hall_bound {Z : Type} [Fintype Z] {n : ℕ} (hn : 0 < n)
    (w : Z → ℝ) (pos : ∀ z, 0 ≤ w z)
    (a : Z → Fin n → Tag n → Fin 200 → Fin n)
    (hprob : ∀ S Y : Finset (Fin n), ∀ u : S → Tag n, ∀ U : Finset (S × Fin 200),
      (∑ z, w z * ind (∀ e ∈ U, a z e.1 (u e.1) e.2 ∈ Y)) ≤ ((Y.card:ℝ)/n)^U.card) :
    (∑ z, w z * ind (∃ h : ℕ, 0 < h ∧ 100*h ≤ 51*n ∧ crowd a h z)) ≤ 1/15 := by
  classical
  let bad (h : ℕ) (z : Z) := 100*h ≤ 51*n ∧ crowd a h z
  have step (h : ℕ) (hh : 0 < h) :
      ∑ z, w z * ind (bad h z) ≤ (1/16:ℝ)^h := by
    by_cases ok : 100*h ≤ 51*n
    swap
    · simp [ind,bad,ok]
    let x := (h:ℝ)/n
    have hx : 0 < x := by unfold x; positivity
    have eq : (n:ℝ)*x = h := by unfold x; field_simp
    have hu : x ≤ 51/100 := by
      have t : (100:ℝ)*h ≤ 51*n := by exact_mod_cast ok
      unfold x
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    let L := powersetCard h (univ : Finset (Fin n))
    let R := 3 * (320/x * q x)
    have part (S : Finset (Fin n)) (hs : S ∈ L) (Y : Finset (Fin n)) (hy : Y ∈ L) :
        ∑ z, w z * ind (defect (hits a) S Y z) ≤ R^h := by
      have sh := (mem_powersetCard.mp hs).2
      have yh := (mem_powersetCard.mp hy).2
      apply one w pos (hits a) S Y sh x hx hu eq
      intro u
      have m := mms_sparse_hall_tail w pos (fun z (i : S) j => a z i (u i) j ∈ Y) hx hu
        (fun U => by simpa only [yh,x] using hprob S Y u U)
      rw [Fintype.card_coe,sh] at m
      exact m
    have cover (z : Z) : ind (bad h z) ≤ ∑ S ∈ L, ∑ Y ∈ L, ind (defect (hits a) S Y z) := by
      by_cases e : bad h z
      · obtain ⟨S,Y,hs,hy,t⟩ := e.2
        have s : S ∈ L := mem_powersetCard.mpr ⟨subset_univ _,hs⟩
        have y : Y ∈ L := mem_powersetCard.mpr ⟨subset_univ _,hy⟩
        rw [ind_true e,← ind_true t]
        exact (single_le_sum (f:=fun Y => ind (defect (hits a) S Y z))
          (fun _ _ => ind_nonneg _) y).trans (single_le_sum
            (f:=fun S => ∑ Y ∈ L, ind (defect (hits a) S Y z))
            (fun _ _ => sum_nonneg fun _ _ => ind_nonneg _) s)
      · rw [show ind (bad h z) = 0 by simp [ind,e]]
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
    have lc : (L.card:ℝ) ≤ (3/x)^h := by
      rw [show L.card = n.choose h by simp [L]]
      exact MmsHallCount.choose x hx eq (by omega)
    have rp : 0 ≤ R := by unfold R q; positivity
    calc
      _ ≤ ∑ z, w z * ∑ S ∈ L, ∑ Y ∈ L, ind (defect (hits a) S Y z) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cover z) (pos z)
      _ = ∑ S ∈ L, ∑ Y ∈ L, ∑ z, w z * ind (defect (hits a) S Y z) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _S ∈ L, ∑ _Y ∈ L, R^h := sum_le_sum fun S hs => sum_le_sum (part S hs)
      _ = L.card * (L.card:ℝ) * R^h := by simp [nsmul_eq_mul,mul_assoc]
      _ ≤ (3/x)^h * (3/x)^h * R^h := mul_le_mul_of_nonneg_right
        (mul_le_mul lc lc (by positivity) (by positivity)) (by positivity)
      _ = (3/x * (3/x) * R)^h := by unfold R; simp only [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (localBound x hx hu) _
  have cover (z : Z) : ind (∃ h : ℕ, 0 < h ∧ 100*h ≤ 51*n ∧ crowd a h z) ≤
      ∑ i : Fin n, ind (bad (i.val+1) z) := by
    by_cases e : ∃ h : ℕ, 0 < h ∧ 100*h ≤ 51*n ∧ crowd a h z
    · rw [ind_true e]
      obtain ⟨h,hp,t,u⟩ := e
      let i : Fin n := ⟨h-1,by omega⟩
      have hi : i.val+1 = h := Nat.sub_add_cancel hp
      have hb : bad (i.val+1) z := by rw [hi]; exact ⟨t,u⟩
      exact (ind_true hb).symm.le.trans (single_le_sum (f:=fun i : Fin n =>
        ind (bad (i.val+1) z)) (fun _ _ => ind_nonneg _) (mem_univ i))
    · simp only [ind,if_neg e]
      exact sum_nonneg fun _ _ => by split <;> norm_num
  calc
    _ ≤ ∑ z, w z * ∑ i : Fin n, ind (bad (i.val+1) z) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cover z) (pos z)
    _ = ∑ i : Fin n, ∑ z, w z * ind (bad (i.val+1) z) := by simp only [mul_sum]; rw [sum_comm]
    _ ≤ ∑ i : Fin n, (1/16:ℝ)^(i.val+1) := sum_le_sum fun i _ => step _ (by omega)
    _ ≤ _ := by
      simp only [pow_succ,← sum_mul]
      linarith [geom n]
