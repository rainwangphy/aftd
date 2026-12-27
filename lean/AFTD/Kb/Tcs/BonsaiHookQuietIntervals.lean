import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalLeafWidth
import AFTD.Kb.Tcs.BonsaiLeafChainWindow
import AFTD.Kb.Tcs.BonsaiDelayFiniteBlock
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BonsaiLeafHiddenFringe

/-!
# bonsai_hook_quiet_intervals

Topic: combinatorics   Node: 4ed3178c3c8e

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Applies bonsai_delay_finite_block to rotated hook rows with arbitrary order cutoff.

For every leaf bound L and positive integer G there exists D≥G+2 as follows. Consider two rooted ancestor orders on Fin n each with at most L leaves, having equal hook moments for all positive orders from m through n. In their formDiff polynomial every row y from m+D through n+1 has coefficients of absolute value at most D, and there are G consecutive zero rows between max(m+2,y−D) and y inclusive.
-/

namespace BonsaiQuiet

open Finset
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

def diff : ℕ → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ
  | 0 => fun a => a
  | k+1 => fun a r h => diff k a r h - if r = 0 then 0 else diff k a (r-1) h

lemma sum_diff (a : ℕ → ℕ → ℤ) (k r h : ℕ) :
    ∑ i ∈ range (r+1), diff (k+1) a i h = diff k a r h := by
  induction r with
  | zero => simp [diff]
  | succ r ih =>
    rw [sum_range_succ, ih]
    rw [show diff (k+1) a (r+1) h = diff k a (r+1) h - diff k a r h by simp [diff]]
    ring

def rise (k r i : ℕ) : ℚ := ∏ j ∈ range k, ((r:ℚ)-i+j+1)

lemma rise_step (k r i : ℕ) :
    rise (k+1) r i - rise (k+1) r (i+1) = ((k:ℚ)+1) * rise k r i := by
  have e : rise (k+1) r (i+1) = rise k r i * ((r:ℚ)-i) := by
    unfold rise
    rw [prod_range_succ']
    congr 1
    · apply prod_congr rfl
      intro j _
      push_cast
      ring
    · push_cast
      ring
  rw [e]
  unfold rise
  rw [prod_range_succ]
  ring

lemma rise_end (k r : ℕ) : rise (k+1) r (r+1) = 0 := by
  unfold rise
  apply prod_eq_zero (mem_range.mpr (Nat.succ_pos k))
  push_cast
  ring

lemma parts (a : ℕ → ℕ → ℤ) (k r h : ℕ) (f : ℕ → ℚ) (stop : f (r+1) = 0) :
    ∑ i ∈ range (r+1), (diff (k+1) a i h : ℚ) * f i =
    ∑ i ∈ range (r+1), (diff k a i h : ℚ) * (f i - f (i+1)) := by
  have e : (∑ i ∈ range (r+1),
      ((if i = 0 then 0 else diff k a (i-1) h : ℤ) : ℚ) * f i) =
      ∑ i ∈ range (r+1), (diff k a i h : ℚ) * f (i+1) := by
    rw [sum_range_succ', sum_range_succ _ r]
    simp [stop]
  simp only [diff, Int.cast_sub, sub_mul, mul_sub, sum_sub_distrib]
  rw [e]

lemma inversion (a : ℕ → ℕ → ℤ) (L r h : ℕ) :
    ∑ i ∈ range (r+1), (diff (L+1) a i h : ℚ) * rise L r i =
      (L.factorial : ℚ) * a r h := by
  induction L with
  | zero =>
    have e := congrArg (fun z : ℤ => (z : ℚ)) (sum_diff a 0 r h)
    simpa [rise, diff] using e
  | succ k ih =>
    rw [parts a (k+1) r h (rise (k+1) r) (rise_end k r)]
    simp only [rise_step]
    trans ((k:ℚ)+1) * ∑ i ∈ range (r+1), (diff (k+1) a i h : ℚ) * rise k r i
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    · rw [ih, Nat.factorial_succ]
      push_cast
      ring

lemma bounded (a : ℕ → ℕ → ℤ) (d B k : ℕ) :
    ∀ p : ℕ, (∀ i h, i ≤ d → |diff (p+k) a i h| ≤ (B:ℤ)) →
    ∀ r h, r ≤ d → |diff p a r h| ≤ (((d+1)^k * B : ℕ) : ℤ) := by
  induction k with
  | zero =>
    intro p hb r h hr
    simpa using hb r h hr
  | succ k ih =>
    intro p hb r h hr
    have z := ih (p+1) (by rw [show p+1+k = p+(k+1) by omega]; exact hb)
    rw [← sum_diff a p r h]
    calc
      _ ≤ ∑ i ∈ range (r+1), |diff (p+1) a i h| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range (r+1), (((d+1)^k * B : ℕ) : ℤ) := by
        apply sum_le_sum
        intro i hi
        exact z i h (le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hr)
      _ = (((r+1) * ((d+1)^k * B) : ℕ) : ℤ) := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ (((d+1)^(k+1) * B : ℕ) : ℤ) := by
        rw [pow_succ', mul_assoc (d+1)]
        exact_mod_cast Nat.mul_le_mul_right ((d+1)^k*B) (Nat.add_le_add_right hr 1)

lemma local_zero (a : ℕ → ℕ → ℤ) (k i h : ℕ) (lo : k ≤ i)
    (z : ∀ j, i ≤ j+k → j ≤ i → a j h = 0) : diff k a i h = 0 := by
  induction k generalizing i with
  | zero => exact z i (by omega) le_rfl
  | succ k ih =>
    simp only [diff, if_neg (by omega : i ≠ 0)]
    rw [ih i (by omega) (fun j h₁ h₂ => z j (by omega) h₂),
        ih (i-1) (by omega) (fun j h₁ h₂ => z j (by omega) (by omega)), sub_zero]

lemma shift (a : ℕ → ℕ → ℤ) (k u h : ℕ) (hu : k ≤ u)
    (z : ∀ j, u ≤ j+k → j < u → a j h = 0) (r : ℕ) :
    diff k (fun i => a (u+i)) r h = diff k a (u+r) h := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have e := ih (by omega) (fun j h₁ h₂ => z j (by omega) h₂)
    simp only [diff]
    rw [e r]
    cases r with
    | zero =>
      rw [add_zero, if_pos rfl, if_neg (by omega : u ≠ 0)]
      rw [local_zero a k (u-1) h (by omega) (fun j h₁ h₂ => z j (by omega) (by omega))]
    | succ r =>
      rw [if_neg (by omega : r.succ ≠ 0), if_neg (by omega : u+r.succ ≠ 0),
          e (r.succ-1), show u+(r.succ-1) = u+r.succ-1 by omega]

lemma first_gap (L S B G : ℕ) :
    let w := L+S+G+1
    let d := (S+1)*w
    ∃ M : ℕ, ∀ (n ℓ : ℕ), M < n → d+2 ≤ ℓ →
      ∀ (I H : Finset ℕ) (a : ℕ → ℕ → ℤ), I.card ≤ S → H.card ≤ S →
      (∀ r h, r+2 ≤ ℓ → diff (L+1) a r h ≠ 0 → r ∈ I ∧ h ∈ H) →
      (∀ r h, r+2 ≤ ℓ → |diff (L+1) a r h| ≤ (B:ℤ)) →
      (∀ r, r+2 ≤ ℓ → ∑ h ∈ H, (a r h:ℚ)/((n:ℚ)+h-r) = 0) →
      ∃ b : ℕ, 0 < b ∧ b+w ≤ d+1 ∧ ∀ i, b ≤ i → i < b+w → ∀ h, a i h = 0 := by
  intro w d
  obtain ⟨M, ok⟩ := bonsai_delay_finite_block L S B G
  refine ⟨M, ?_⟩
  intro n ℓ hn hℓ I H a hI hH supp hb scalar
  let c := fun i h => if i+2 ≤ ℓ then diff (L+1) a i h else 0
  have cb : ∀ i h, |c i h| ≤ (B:ℤ) := by
    intro i h
    by_cases hi : i+2 ≤ ℓ
    · simpa only [c, if_pos hi] using hb i h hi
    · simp [c, hi]
  have conv (r : ℕ) (hr : r ≤ d) (h : ℕ) :
      (∑ i ∈ I.filter (· ≤ r), (c i h:ℚ) * ∏ j ∈ range L, ((r:ℚ)-i+j+1)) =
      (L.factorial:ℚ) * a r h := by
    rw [← inversion a L r h]
    trans ∑ i ∈ I.filter (· ≤ r), (diff (L+1) a i h:ℚ) * rise L r i
    · apply sum_congr rfl
      intro i hi
      have hir := (mem_filter.mp hi).2
      simp only [c, if_pos (by omega : i+2 ≤ ℓ), rise]
    · apply sum_subset
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
      intro i hi no
      have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
      have z : diff (L+1) a i h = 0 := by
        by_contra e
        exact no (mem_filter.mpr ⟨(supp i h (by omega) e).1, hir⟩)
      simp [z]
  have tested (r : ℕ) (hr : r ≤ d) :
      ∑ h ∈ H, (∑ i ∈ I.filter (· ≤ r), (c i h:ℚ) *
        ∏ j ∈ range L, ((r:ℚ)-i+j+1)) / ((n:ℚ)+h-r) = 0 := by
    trans (L.factorial:ℚ) * ∑ h ∈ H, (a r h:ℚ)/((n:ℚ)+h-r)
    · rw [mul_sum]
      apply sum_congr rfl
      intro h _
      rw [conv r hr h, mul_div_assoc]
    · rw [scalar r (by omega), mul_zero]
  obtain ⟨b, pos, bd, gap, zero⟩ := ok n hn I H hI hH c cb tested
  change b+w ≤ d+1 at bd
  change ∀ j ∈ I, j < b ∨ b+w ≤ j at gap
  refine ⟨b, pos, bd, ?_⟩
  intro i lo hi h
  have fi : I.filter (· ≤ i) = I.filter (· < b) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hj, lt⟩
      have := gap j hj
      exact ⟨hj, by omega⟩
    · rintro ⟨hj, lt⟩
      exact ⟨hj, by omega⟩
  have vanish : (L.factorial:ℚ) * a i h = 0 := by
    rw [← conv i (by omega) h, fi]
    by_cases hh : h ∈ H
    · exact zero h hh i
    · apply sum_eq_zero
      intro j hj
      have hjb := (mem_filter.mp hj).2
      have z : diff (L+1) a j h = 0 := by
        by_contra ne
        exact hh (supp j h (by omega) ne).2
      simp [c, z]
  have ne : (L.factorial:ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos L).ne'
  exact_mod_cast (mul_eq_zero.mp vanish).resolve_left ne

theorem quiet (L S B G : ℕ) :
    ∃ D : ℕ, ∀ (n ℓ : ℕ), ℓ ≤ n →
      ∀ (I H : Finset ℕ) (a : ℕ → ℕ → ℤ), I.card ≤ S → H.card ≤ S →
      (∀ r h, r+2 ≤ ℓ → diff (L+1) a r h ≠ 0 → r ∈ I ∧ h ∈ H) →
      (∀ r h, r+2 ≤ ℓ → |diff (L+1) a r h| ≤ (B:ℤ)) →
      (∀ r, r+2 ≤ ℓ → ∑ h ∈ H, (a r h:ℚ)/((n:ℚ)+h-r) = 0) →
      ∀ r, r+D ≤ ℓ → (∀ h ∈ H, |a r h| ≤ (D:ℤ)) ∧
        ∃ b, r ≤ b ∧ b+G ≤ r+D ∧ ∀ i, b ≤ i → i < b+G → ∀ h ∈ H, a i h = 0 := by
  let w := L+S+G+1
  let d := (S+1)*w
  obtain ⟨M, ok⟩ := first_gap L S B G
  let D := M + d + 2 + (d+1)^(L+1)*B
  have dm : M < D := by unfold D; omega
  have dd : d+2 ≤ D := by unfold D; omega
  have db : (d+1)^(L+1)*B ≤ D := by unfold D; omega
  refine ⟨D, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ℓ hℓ I H a hI hH supp hb scalar r hr
    have hd : d+2 ≤ ℓ := by omega
    obtain ⟨b, pos, bd, z⟩ := ok n ℓ (by omega) hd I H a hI hH supp hb scalar
    change b+w ≤ d+1 at bd
    change ∀ i, b ≤ i → i < b+w → ∀ h, a i h = 0 at z
    let p := b+(L+1)
    have hp : L+1 ≤ p := by unfold p; omega
    have pg : p+G ≤ b+w := by unfold p w; omega
    by_cases small : r < p
    · constructor
      · intro h _
        have hb' : ∀ i h, i ≤ d → |diff (0+(L+1)) a i h| ≤ (B:ℤ) := by
          intro i h hi
          rw [zero_add]
          exact hb i h (by omega)
        have u := bounded a d B (L+1) 0 hb' r h (by omega)
        exact u.trans (by exact_mod_cast db)
      · refine ⟨max b r, by omega, by omega, ?_⟩
        intro i lo hi h _
        exact z i (by omega) (by omega) h
    · let a' := fun i => a (p+i)
      let I' := I.image (fun i => i-p)
      have ep (i h : ℕ) : diff (L+1) a' i h = diff (L+1) a (p+i) h := by
        refine shift a (L+1) p h hp ?_ i
        intro j lo hi
        exact z j (by unfold p at lo; omega) (by omega) h
      have supp' : ∀ i h, i+2 ≤ ℓ-p → diff (L+1) a' i h ≠ 0 → i ∈ I' ∧ h ∈ H := by
        intro i h hi ne
        rw [ep] at ne
        obtain ⟨hi', hh⟩ := supp (p+i) h (by omega) ne
        exact ⟨mem_image.mpr ⟨p+i, hi', by omega⟩, hh⟩
      have hb' : ∀ i h, i+2 ≤ ℓ-p → |diff (L+1) a' i h| ≤ (B:ℤ) := by
        intro i h hi
        rw [ep]
        exact hb (p+i) h (by omega)
      have scalar' : ∀ i, i+2 ≤ ℓ-p →
          ∑ h ∈ H, (a' i h:ℚ)/(((n-p:ℕ):ℚ)+h-i) = 0 := by
        intro i hi
        trans ∑ h ∈ H, (a (p+i) h:ℚ)/((n:ℚ)+h-(p+i:ℕ))
        · apply sum_congr rfl
          intro h _
          have e : ((n-p:ℕ):ℚ)+h-i = (n:ℚ)+h-(p+i:ℕ) := by
            rw [Nat.cast_sub (by omega : p ≤ n), Nat.cast_add p i]
            ring
          exact congrArg (fun t : ℚ => (a (p+i) h:ℚ)/t) e
        · exact scalar (p+i) (by omega)
      obtain ⟨bound, c, lo, hi, zz⟩ := ih (n-p) (by omega) (ℓ-p) (by omega) I' H a'
        (card_image_le.trans hI) hH supp' hb' scalar' (r-p) (by omega)
      constructor
      · intro h hh
        have u := bound h hh
        unfold a' at u
        rwa [show p+(r-p) = r by omega] at u
      · refine ⟨p+c, by omega, by omega, ?_⟩
        intro i lo' hi' h hh
        have u := zz (i-p) (by omega) (by omega) h hh
        unfold a' at u
        rwa [show p+(i-p) = i by omega] at u

end
end BonsaiQuiet

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiDeep
open Polynomial Finset BonsaiLeaf
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {n : ℕ} {A B : Fin n → Fin n → Prop}

lemma formDegree (A : Fin n → Fin n → Prop) :
    (form A univ).natDegree ≤ n := by
  rw [read_form,card_univ,Fintype.card_fin]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have d : (X - 1 : Plane).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : Base)
  apply natDegree_mul_le.trans
  rw [natDegree_pow,d,mul_one,natDegree_C,add_zero]
  exact Nat.le_of_lt_succ (mem_range.mp hk)

lemma centeredRead (p : Plane) {N : ℕ} (hp : p.natDegree < N) (M j : ℕ) :
    (∑ i ∈ range N, ((i : ℤ) - (M : ℤ)) * (p.coeff i).coeff j) =
      ((derivative p).eval 1).coeff j - (M : ℤ) * (p.eval 1).coeff j := by
  have da : (derivative p).eval 1 = ∑ i ∈ range N, p.coeff i * (i : Base) := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' p hp,map_sum,eval_finsetSum]
    simp only [derivative_C_mul_X_pow,eval_mul,eval_pow,eval_X,one_pow,eval_C,mul_one]
  have pa : p.eval 1 = ∑ i ∈ range N, p.coeff i := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' p hp,eval_finsetSum]
    simp only [eval_mul,eval_pow,eval_X,one_pow,eval_C,mul_one]
  rw [da,pa,finsetSum_coeff,finsetSum_coeff,Finset.mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_mul_natCast,sub_mul,mul_comm (i : ℤ)]

lemma formDerivative (A : Fin n → Fin n → Prop) :
    (derivative (form A univ)).eval 1 = bonsai_forest_row A univ 1 := by
  rw [read_form,map_sum,eval_finsetSum,sum_eq_single 1]
  · simp [derivative_mul,derivative_sub]
  · intro k _ ne
    rw [derivative_mul,derivative_C,mul_zero,add_zero,eval_mul]
    by_cases z : k = 0
    · simp [z]
    rw [derivative_pow,eval_mul,eval_mul,eval_pow,eval_sub,eval_X,eval_one,sub_self,
      zero_pow (show k - 1 ≠ 0 by omega),mul_zero,zero_mul,zero_mul]
  · intro h
    have e : (univ : Finset (Fin n)).powersetCard 1 = ∅ := by
      apply powersetCard_eq_empty.mpr
      rw [mem_range] at h
      omega
    simp [bonsai_forest_row,e]

lemma singleRow (A : Fin n → Fin n → Prop) {j : ℕ} (hj : j ≤ n) :
    (bonsai_forest_row A univ 1).coeff j =
      ((univ.filter fun z => (univ.filter fun u => A u z).card = n-j).card : ℤ) := by
  have rhs : ((univ.filter fun z => (univ.filter fun u => A u z).card = n-j).card : ℤ) =
      ∑ z ∈ univ, if (univ.filter fun u => A u z).card = n-j then (1 : ℤ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [rhs,bonsai_forest_row,powersetCard_one,Finset.sum_map,finsetSum_coeff]
  refine sum_congr rfl fun z _ => ?_
  let D := univ.filter (fun u => A u z)
  have e : univ.filter (fun u => ∀ y ∈ ({z} : Finset (Fin n)), ¬ A u y) = Dᶜ := by
    ext u
    simp [D]
  have d : D.card ≤ n := by simpa using card_le_univ D
  change (X ^ (univ.filter (fun u => ∀ y ∈ ({z} : Finset (Fin n)), ¬ A u y)).card :
    Base).coeff j = if D.card = n-j then 1 else 0
  simp only [e,card_compl,Fintype.card_fin,coeff_X_pow,show (j = n-D.card) ↔ (D.card = n-j) by omega]

/-- Differentiating at one counts singleton samples by their inclusive depth.
Both unweighted forms take the same value at one, so any center works. -/
lemma depthRead (A B : Fin n → Fin n → Prop) (M : ℕ) {j : ℕ} (hj : j ≤ n) :
    (∑ i ∈ range (n+2), ((i : ℤ) - (M : ℤ)) *
      (((X * (form A univ - form B univ)).coeff i).coeff j)) =
      ((univ.filter fun z => (univ.filter fun u => A u z).card = n-j).card : ℤ) -
      ((univ.filter fun z => (univ.filter fun u => B u z).card = n-j).card : ℤ) := by
  have deg : (X * (form A univ - form B univ)).natDegree < n+2 :=
    lt_of_le_of_lt (natDegree_mul_le_of_le natDegree_X.le
      (natDegree_sub_le_of_le (formDegree A) (formDegree B))) (by omega)
  have e : (form A univ - form B univ).eval 1 = 0 := by
    rw [eval_sub,BonsaiCentroid.unit_form,BonsaiCentroid.unit_form,sub_self]
  rw [centeredRead _ deg,derivative_mul,derivative_X,one_mul,eval_add,e,
      eval_mul,eval_X,one_mul,zero_add,eval_mul,e,mul_zero,coeff_zero,mul_zero,sub_zero,
      derivative_sub,eval_sub,formDerivative,formDerivative,coeff_sub,singleRow _ hj,singleRow _ hj]

lemma hookLine (A : Fin n → Fin n → Prop) (i : ℕ) :
    ((X-1) * H A univ).coeff i =
      ∑ k ∈ range (n+1), ((X-1 : Base)^(k+1)).coeff i •
        (if k=0 then 0 else bonsai_hook_row A k) := by
  rw [readH,Finset.mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [←mul_assoc (X-1),←pow_succ',coeff_mul_C]
  have e : (X-1 : Plane)^(k+1) = ((X-1 : Base)^(k+1)).map (C : ℤ →+* Base) := by
    simp
  rw [e,coeff_map,BonsaiWindow.cInt,zsmul_eq_mul]

lemma lineVanish {i k : ℕ} (h : k + 1 < i) :
    ((X-1 : Base)^(k+1)).coeff i = 0 := by
  have d : (X-1 : Base).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℤ)
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_pow,d,mul_one]
  exact h

lemma hookOutsideOne (ha : is_bonsai_ancestor_order A) {i j : ℕ}
    (h : n ≤ j ∨ n+1 < i+j) : (((X-1) * H A univ).coeff i).coeff j = 0 := by
  rw [hookLine,finsetSum_coeff]
  refine sum_eq_zero fun k _ => ?_
  rw [coeff_smul]
  by_cases z : k = 0
  · simp [z]
  rw [if_neg z]
  by_cases b : n < k+j
  · rw [BonsaiWindow.hookZero ha b,smul_zero]
  rw [lineVanish (by omega : k+1 < i),zero_smul]

lemma hookOutside (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    {i j : ℕ} (h : n ≤ j ∨ n+1 < i+j) :
    ((BonsaiWindow.formDiff A B).coeff i).coeff j = 0 := by
  rw [BonsaiWindow.formDiff,mul_sub,coeff_sub,coeff_sub,
      hookOutsideOne ha h,hookOutsideOne hb h,sub_zero]

lemma hookBound (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    {i j : ℕ} (h : ((BonsaiWindow.formDiff A B).coeff i).coeff j ≠ 0) :
    i+j ≤ n+1 :=
  le_of_not_gt fun b => h (hookOutside ha hb (.inr b))

lemma tiedOne (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B) (i : ℕ)
    (eq : ∀ k, k+1 ≥ i → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) :
    BonsaiChain.weights n 1 ((BonsaiWindow.formDiff A B).coeff i) = 0 := by
  rw [BonsaiWindow.formDiff,mul_sub,coeff_sub,hookLine,hookLine,
    map_sub,map_sum,map_sum,sub_eq_zero]
  refine sum_congr rfl fun k hk => ?_
  by_cases z : k = 0
  · simp [z]
  by_cases b : k+1 < i
  · rw [lineVanish b,zero_smul,zero_smul]
  have kp : 1 ≤ k := by omega
  simp only [if_neg z]
  rw [map_zsmul,map_zsmul,BonsaiWindow.readAt ha kp,
    BonsaiWindow.readAt hb kp,eq k (le_of_not_gt b) kp (Nat.le_of_lt_succ (mem_range.mp hk))]

lemma hookWeight (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B) (i : ℕ)
    (eq : ∀ k, k+1 ≥ i → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) :
    ∑ j ∈ range (n+1), (((BonsaiWindow.formDiff A B).coeff i).coeff j : ℚ) /
      ((n : ℚ) - j) = 0 := by
  let f := (BonsaiWindow.formDiff A B).coeff i
  have fn : f.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
    hookOutside ha hb (.inl hj.le)
  have w := tiedOne ha hb i eq
  change BonsaiChain.weights n 1 f = 0 at w
  rw [as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le fn),map_sum] at w
  refine Eq.trans (sum_congr rfl ?_) w
  intro j hj
  change (f.coeff j : ℚ) / ((n : ℚ) - j) = BonsaiChain.weights n 1 (C (f.coeff j)*X^j)
  have c : C (f.coeff j) * X^j = f.coeff j • (X^j : Base) := by
    rw [zsmul_eq_mul,BonsaiWindow.cInt]
  rw [c,map_zsmul,zsmul_eq_mul,BonsaiChain.weighs]
  by_cases e : n ≤ j
  · have z : f.coeff j = 0 := hookOutside ha hb (.inl e)
    simp [z]
  have p : 1 ≤ n-j := by omega
  rw [max_eq_right p,Nat.cast_sub (by omega : j ≤ n)]
  simp only [Nat.cast_one,one_pow,div_eq_mul_inv,one_mul]

end
end BonsaiDeep

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiArray
open Finset Polynomial BonsaiLeaf BonsaiWindow BonsaiQuiet
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n L l r h a D k s : ℕ} {p q : Plane} {A B : Fin n → Fin n → Prop}

def bounded (p : Plane) (s : ℕ) : Prop :=
    ∃ S : Finset (ℕ × ℕ), S.card ≤ s ∧ ∀ i j, (p.coeff i).coeff j ≠ 0 → (i,j) ∈ S

lemma bounded.up (h : bounded p a) (u : a ≤ s) : bounded p s := by
  obtain ⟨W,c,g⟩ := h
  exact ⟨W,c.trans u,g⟩

lemma bounded.join {f : Plane} (hp : bounded p a) (hq : bounded q s)
    (h : ∀ i j, (p.coeff i).coeff j = 0 → (q.coeff i).coeff j = 0 →
      (f.coeff i).coeff j = 0) : bounded f (a+s) := by
  obtain ⟨S,c,g⟩ := hp
  obtain ⟨T,d,u⟩ := hq
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add c d),fun i j ne => ?_⟩
  by_cases e : (p.coeff i).coeff j = 0
  · exact mem_union_right _ (u i j (fun z => ne (h i j e z)))
  exact mem_union_left _ (g i j e)

lemma sparse (h : Sparse a L D p) : bounded p (2^a) := by
  induction h with
  | atom i j _ _ =>
    refine ⟨{(i,j)},by simp,fun u v hv => ?_⟩
    by_cases hu : u=i
    · subst u
      by_cases he : v=j
      · simp [he]
      simp only [coeff_C_mul_X_pow,if_true,coeff_X_pow,if_neg he,ne_eq,not_true_eq_false] at hv
    simp only [coeff_C_mul_X_pow,if_neg hu,if_neg (Ne.symm hu),coeff_zero,ne_eq,not_true_eq_false] at hv
  | add _ _ x y =>
    rw [pow_succ,mul_two]
    exact x.join y (by intro i j b c; rw [coeff_add,coeff_add,b,c,add_zero])
  | sub _ _ x y =>
    rw [pow_succ,mul_two]
    exact x.join y (by intro i j b c; rw [coeff_sub,coeff_sub,b,c,sub_self])
  | relax _ ab ih => exact ih.up (Nat.pow_le_pow_right (by decide) ab)

lemma sparseBands (h : Bands a L k p) : bounded p (k*2^a) := by
  induction h with
  | zero => exact ⟨∅,by simp,by simp⟩
  | single t => rw [one_mul]; exact sparse t
  | add _ _ x y =>
    rw [add_mul]
    exact x.join y (by intro i j b c; rw [coeff_add,coeff_add,b,c,add_zero])
  | sub _ _ x y =>
    rw [add_mul]
    exact x.join y (by intro i j b c; rw [coeff_sub,coeff_sub,b,c,sub_self])
  | extra _ e z => exact z.up (Nat.mul_le_mul_right _ e)

def raw (n : ℕ) (p : Plane) (r h : ℕ) : ℤ :=
  if h ≤ r then (p.coeff (n+1-r)).coeff (r-h) else 0

lemma step (p : Plane) (r h : ℕ) (hr : r ≤ n) :
    raw (n+1) (BonsaiLeaf.delta * p) r h =
      raw n p r h - if r = 0 then 0 else raw n p (r-1) h := by
  by_cases he : h ≤ r
  · rw [raw,if_pos he,BonsaiLeaf.delta,sub_mul,coeff_sub,coeff_sub,
      show n+1+1-r=n+1-r+1 by omega,coeff_X_mul,coeff_C_mul,raw,if_pos he]
    by_cases t : h=r
    · subst h
      rw [Nat.sub_self,coeff_X_mul_zero]
      split
      · rfl
      rename_i e
      rw [raw,if_neg (by omega : ¬r ≤ r-1)]
    rw [if_neg (by omega : r ≠ 0),raw,if_pos (by omega : h ≤ r-1),
      show r-h=r-1-h+1 by omega,coeff_X_mul,show n+1-(r-1)=n+1-r+1 by omega]
  have u : ¬ h ≤ r-1 := by omega
  simp [raw,he,u]

lemma cleared (p : Plane) (l r h : ℕ) (hr : r ≤ n) :
    diff l (raw n p) r h = raw (n+l) (BonsaiLeaf.delta^l * p) r h := by
  induction l generalizing r with
  | zero => simp [diff]
  | succ l ih =>
    simp only [diff]
    rw [Nat.add_succ,pow_succ',mul_assoc,step _ _ _ (by omega),ih _ hr,ih _ (by omega)]

lemma vanish {f : ℕ → ℕ → ℤ} (l : ℕ) (r h : ℕ)
    (z : ∀ i ≤ r, diff l f i h = 0) : f r h = 0 := by
  induction l with
  | zero => exact z r le_rfl
  | succ l ih =>
    apply ih
    intro i
    induction i with
    | zero => intro hi; simpa [diff] using z 0 hi
    | succ i g =>
      intro hi
      have := z (i+1) hi
      simpa only [diff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, g (by omega),
        sub_zero] using this

def cost (L : ℕ) := (L+1+(L+1))*2^(4*(L+1))

lemma data (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : (tips A univ).card ≤ L) (hr : (tips B univ).card ≤ L) :
    ∃ I H : Finset ℕ, I.card ≤ cost L ∧ H.card ≤ cost L ∧
      (∀ r h, r+2 ≤ n → diff (L+1) (raw n (formDiff A B)) r h ≠ 0 →
        r ∈ I ∧ h ∈ H) ∧
      (∀ r h, r+2 ≤ n → |diff (L+1) (raw n (formDiff A B)) r h| ≤ (cost L:ℤ)) := by
  obtain ⟨x,g⟩ := whole ha (show (tips A univ).card ≤ L+1 by omega)
  obtain ⟨y,b⟩ := whole hb (show (tips B univ).card ≤ L+1 by omega)
  let l := L+1
  let N := n+l+1
  let p := BonsaiLeaf.delta^l * ((X-1)*BonsaiLeaf.H A univ + (X-1)*C x) -
    BonsaiLeaf.delta^l * ((X-1)*BonsaiLeaf.H B univ + (X-1)*C y)
  have bands : Bands (4*l) l (l+l) p := g.sub b
  obtain ⟨S,c,u⟩ := sparseBands bands
  have e (r h : ℕ) (z : r+2 ≤ n) (he : h ≤ r) :
      diff l (raw n (formDiff A B)) r h = (p.coeff (N-r)).coeff (r-h) := by
    rw [cleared _ _ _ _ (by omega),raw,if_pos he]
    change (((BonsaiLeaf.delta^l * formDiff A B).coeff (N-r)).coeff (r-h)) = _
    rw [show N-r=l+(n-r+1) by unfold N; omega]
    simp only [p,coeff_sub,project _ _ l (by omega : 0 < n-r),formDiff,mul_sub]
  refine ⟨S.image (fun ij => N-ij.1), S.image (fun ij => N-ij.1-ij.2),
    card_image_le.trans c,card_image_le.trans c,?_,?_⟩
  · intro r h zr ne
    have he : h ≤ r := by
      by_contra bad
      rw [cleared _ _ _ _ (by omega),raw,if_neg bad] at ne
      exact ne rfl
    rw [e _ _ zr he] at ne
    have m := u _ _ ne
    have z : r ≤ N := by unfold N; omega
    exact ⟨mem_image.mpr ⟨_,m,by dsimp; omega⟩,mem_image.mpr ⟨_,m,by dsimp; omega⟩⟩
  · intro r h zr
    by_cases he : h ≤ r
    · rw [e _ _ zr he]
      simpa only [cost,l,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
        bands.valBound (N-r) (r-h)
    rw [cleared _ _ _ _ (by omega),raw,if_neg he,abs_zero]
    positivity


lemma reflect (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    {T : Finset ℕ} (hr : r+2 ≤ n)
    (out : ∀ h, h ∉ T → raw n (formDiff A B) r h = 0)
    (eq : ∀ k, k+1 ≥ n+1-r → 1 ≤ k → k ≤ n →
      bonsai_hook_moment A k = bonsai_hook_moment B k) :
    ∑ h ∈ T, (raw n (formDiff A B) r h:ℚ)/((n:ℚ)+h-r) = 0 := by
  let f := fun h : ℕ => (raw n (formDiff A B) r h:ℚ)/((n:ℚ)+h-r)
  let g := fun j : ℕ => (((formDiff A B).coeff (n+1-r)).coeff j:ℚ)/((n:ℚ)-j)
  calc
    _ = ∑ h ∈ T ∪ range (r+1), f h := by
      refine sum_subset subset_union_left (fun h _ ht => ?_)
      simp [f,out h ht]
    _ = ∑ h ∈ range (r+1), f h := by
      symm
      refine sum_subset subset_union_right (fun h _ ht => ?_)
      rw [mem_range] at ht
      simp [f,raw,show ¬h ≤ r by omega]
    _ = ∑ h ∈ range (r+1), g (r+1-1-h) := by
      refine sum_congr rfl fun h hh => ?_
      have le : h ≤ r := Nat.le_of_lt_succ (mem_range.mp hh)
      have den : (n:ℚ)+h-r = (n:ℚ)-((r-h:ℕ):ℚ) := by
        rw [Nat.cast_sub le]; ring
      simp only [f,g,raw,if_pos le,den,Nat.add_sub_cancel]
    _ = ∑ j ∈ range (r+1), g j := sum_range_reflect g (r+1)
    _ = ∑ j ∈ range (n+1), g j := by
      refine sum_subset (range_mono (by omega)) (fun j _ hj => ?_)
      rw [mem_range] at hj
      simp [g,BonsaiDeep.hookOutside ha hb
        (Or.inr (by omega : n+1 < n+1-r+j))]
    _ = 0 := BonsaiDeep.hookWeight ha hb _ eq


theorem blocks (L G : ℕ) (hg : 0 < G) :
    ∃ D : ℕ, G+2 ≤ D ∧
      ∀ {n m : ℕ} {A B : Fin n → Fin n → Prop},
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      (tips A univ).card ≤ L → (tips B univ).card ≤ L →
      (∀ k, m ≤ k → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) →
      ∀ y, m+D ≤ y → y ≤ n+1 →
      (∀ j, |((formDiff A B).coeff y).coeff j| ≤ (D:ℤ)) ∧
      ∃ a, m+2 ≤ a ∧ a+G ≤ y+1 ∧ y ≤ a+D ∧
        ∀ i, a ≤ i → i < a+G → ∀ j, ((formDiff A B).coeff i).coeff j = 0 := by
  obtain ⟨C,hC⟩ := quiet L (cost L) (cost L) G
  refine ⟨C+G+5,by omega,?_⟩
  intro n m A B ha hb hl hr eq y ylo yhi
  obtain ⟨I,T,ci,ct,supp,bd⟩ := data ha hb hl hr
  let f := raw n (formDiff A B)
  have out (r : ℕ) (z : r+2 ≤ n) (h : ℕ) (ht : h ∉ T) : f r h = 0 := by
    apply vanish (L+1)
    intro i hi
    by_contra ne
    exact ht (supp i h (by omega) ne).2
  have scalar (r : ℕ) (z : r+2 ≤ n-m) :
      ∑ h ∈ T, (f r h:ℚ)/((n:ℚ)+h-r) = 0 :=
    reflect ha hb (by omega) (out r (by omega)) fun k e => eq k (by omega)
  have translate (i j : ℕ) (hi : i ≤ n+1) (nz : ((formDiff A B).coeff i).coeff j ≠ 0) :
      f (n+1-i) (n+1-i-j) = ((formDiff A B).coeff i).coeff j := by
    have b := BonsaiDeep.hookBound ha hb nz
    unfold f
    rw [raw,if_pos (by omega : n+1-i-j ≤ n+1-i),
      Nat.sub_sub_self hi,Nat.sub_sub_self (by omega : j ≤ n+1-i)]
  have member (i j : ℕ) (hi : i ≤ n+1) (lo : 3 ≤ i)
      (nz : ((formDiff A B).coeff i).coeff j ≠ 0) : n+1-i-j ∈ T := by
    by_contra no
    exact nz ((translate i j hi nz).symm.trans (out (n+1-i) (by omega) _ no))
  obtain ⟨lim,b,blo,bhi,zero⟩ := hC n (n-m) (by omega) I T f ci ct
    (fun i h hi => supp i h (by omega)) (fun i h hi => bd i h (by omega))
    scalar (n+1-y) (by omega)
  constructor
  · intro j
    by_cases z : ((formDiff A B).coeff y).coeff j = 0
    · rw [z,abs_zero]; positivity
    rw [←translate y j yhi z]
    exact (lim _ (member _ _ yhi (by omega) z)).trans (by omega)
  refine ⟨n+2-(b+G),by omega,by omega,by omega,?_⟩
  intro i lo hi j
  by_contra nz
  exact nz ((translate i j (by omega) nz).symm.trans (zero (n+1-i) (by omega)
    (by omega) _ (member i j (by omega) (by omega) nz)))

end
end BonsaiArray

open Finset BonsaiLeaf BonsaiWindow in
theorem bonsai_hook_quiet_intervals (L G : ℕ) (hg : 0 < G) :
    ∃ D : ℕ, G+2 ≤ D ∧
      ∀ {n m : ℕ} {A B : Fin n → Fin n → Prop},
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      (tips A univ).card ≤ L → (tips B univ).card ≤ L →
      (∀ k, m ≤ k → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) →
      ∀ y, m+D ≤ y → y ≤ n+1 →
      (∀ j, |((formDiff A B).coeff y).coeff j| ≤ (D:ℤ)) ∧
      ∃ a, m+2 ≤ a ∧ a+G ≤ y+1 ∧ y ≤ a+D ∧
        ∀ i, a ≤ i → i < a+G → ∀ j, ((formDiff A B).coeff i).coeff j = 0 := by
  exact BonsaiArray.blocks L G hg
