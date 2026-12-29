import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergMarkRigidity
import AFTD.Kb.Tcs.AlternatingTverbergStep
import AFTD.Kb.Tcs.AlternatingTverbergMarkedBlock

/-!
# alternating_tverberg_transfer

Topic: combinatorics   Node: c2257a174150

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Testing equality in the cyclic variation argument by transferring a separating test.

Under equality in the cyclic mark count with s dividing r−1, transferring one test to another gives a first contact on an assigned row of the receiving color. At that step the new receiving test is negative on rows passing the preceding run of s labels ending just before that color.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- Under equality in the cyclic mark count with s dividing r−1, transferring one test to another gives a first contact on an assigned row of the receiving color. At that step the new receiving test is negative on rows passing the preceding run of s labels ending just before that color. -/
theorem alternating_tverberg_transfer {d n r s : ℕ} [NeZero n] [NeZero r]
    (heven : Even d) (hd : d+1 ≤ n) (hdv : r ∣ n)
    (hs : 0 < s) (hsr : s < r) (div : s ∣ r-1) (hn : n = s*(r*(d/2)))
    (ht : alternating_tverberg_tolerant d r 0 (n+s+1))
    (p : Fin n → Fin d → ℝ) (hp : is_order_type_homogeneous d n p)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (hsum : ∀ x, ∑ i, (L i x - b i) < 0)
    (hg : ∀ j : Fin n, b (j.val : Fin r) < L (j.val : Fin r) (p j))
    (i c : Fin r) (ne : i ≠ c) :
    ∃ (t : ℝ) (j : Fin n), 0 < t ∧ (j.val:Fin r) = c ∧ L i (p j) < b i ∧
      (L c (p j)-b c) + t*(L i (p j)-b i) = 0 ∧
      ∀ l : Fin n, (l.val:Fin r)+1 = c →
        (∀ a : ℕ, a < s → ∀ z : Fin r, z + a = (l.val:Fin r) → b z ≤ L z (p l)) →
        (L c (p l)-b c) + t*(L i (p l)-b i) < 0 := by
  classical
  let v (z) (x) := L z x - b z
  let A : Finset (Fin n) := Finset.univ.filter fun j => (j.val:Fin r) = c
  have inc (j) : j ∈ A ↔ (j.val:Fin r) = c := by simp [A]
  have hv (j) (h : j ∈ A) : 0 < v c (p j) := by
    unfold v
    rw [← (inc j).mp h]
    exact sub_pos.mpr (hg j)
  let D (z : Fin r) := (if z = c then (1:ℝ) else 0) - (if z = i then (1:ℝ) else 0)
  let F (t : ℝ) z := L z + (t*D z) • L i
  let B (t : ℝ) z := b z + t*D z*b i
  have ev (t : ℝ) (z x) :
      F t z x - B t z = v z x + D z * (t*v i x) := by
    simp [v,F,B]
    ring
  have sum (t x) : ∑ z, (F t z x - B t z) < 0 := by
    simp_rw [ev]
    rw [Finset.sum_add_distrib,← Finset.sum_mul]
    have hh : ∑ z, D z = 0 := by simp [D,Finset.sum_sub_distrib]
    rw [hh,zero_mul,add_zero]
    exact hsum _
  have dc : D c = 1 := by simp [D,ne.symm]
  have di : D i = -1 := by simp [D,ne]
  have safe (t : ℝ) (ht : t ≤ 1) (x) (z : Fin r) (hne : z ≠ c) (h : b z ≤ L z x) :
      B t z ≤ F t z x := by
    rw [← sub_nonneg,ev]
    by_cases e : z = i
    · subst z
      rw [di,neg_one_mul,← sub_eq_add_neg,← one_sub_mul]
      exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)
    simpa [D,hne,e,v] using sub_nonneg.mpr h
  have ex : ∃ j ∈ A, v c (p j) + v i (p j) ≤ 0 := by
    by_contra! h
    let U (z) := if z = i then (0 : (Fin d → ℝ) →L[ℝ] ℝ) else F 1 z
    let a (z) := if z = i then (-1:ℝ) else B 1 z
    have emp (x) : ∃ z, U z x ≤ a z := by
      by_contra! h'
      apply (sum 1 x).not_ge
      apply Finset.sum_nonneg
      intro z _
      by_cases e : z = i
      · subst z
        simp [ev,di]
      apply sub_nonneg.mpr
      simpa [U,a,e] using (h' z).le
    have fine (j : Fin n) : a (j.val:Fin r) < U (j.val:Fin r) (p j) := by
      by_cases e : (j.val:Fin r) = i
      · simp [U,a,e]
      simp only [a,U,if_neg e]
      rw [← sub_pos,ev]
      by_cases ec : (j.val:Fin r) = c
      · rw [ec,dc,one_mul,one_mul]
        exact h j ((inc j).mpr ec)
      simpa [D,e,ec,v] using sub_pos.mpr (hg j)
    obtain ⟨S,mem,_,all⟩ := alternating_tverberg_mark_rigidity heven hd hdv hs hsr div
      hn ht p hp U a emp fine
    obtain ⟨j,hj,e⟩ := all i
    obtain ⟨l,_,_,no⟩ := (mem j).mp hj
    simp [e,a,U] at no
  obtain ⟨j,hj,h⟩ := ex
  obtain ⟨t,pt,keep,l,hl,hv',hz⟩ := alternating_tverberg_step A
    (fun j => v c (p j)) (fun j => v i (p j)) (fun j ha => (hv j ha).le)
    (fun j ha eq => ((hv j ha).ne' eq).elim)
    ⟨j,hj,by linarith [hv j hj]⟩
  have t1 : t ≤ 1 := by
    by_contra! gt
    have neg : v i (p j) < 0 := by linarith [hv j hj]
    linarith [keep j hj,mul_lt_mul_of_neg_right gt neg]
  have hi : v i (p l) < 0 := by
    by_contra! h
    linarith [mul_nonneg pt.le h]
  refine ⟨t,l,pt,(inc l).mp hl,sub_neg.mp hi,hz,?_⟩
  have good (u : Fin n) : B t u.val ≤ F t u.val (p u) := by
    by_cases e : (u.val:Fin r) = c
    · rw [e,← sub_nonneg,ev,dc,one_mul]
      exact keep u ((inc u).mpr e)
    exact safe t t1 _ _ e (hg u).le
  intro k hk prec
  have pre (a : ℕ) (ha : a < s) (z : Fin r) (he : z+a = (k.val:Fin r)) :
      B t z ≤ F t z (p k) := by
    apply safe _ t1 _ _ _ (prec a ha z he)
    intro e
    have eq : z + ((a+1:ℕ):Fin r) = z + 0 := by rw [Nat.cast_add,Nat.cast_one,← add_assoc,
      he,hk,e,add_zero]
    have dd := Fin.natCast_eq_zero.mp (add_left_cancel eq)
    have := Nat.le_of_dvd (show 0 < a+1 by omega) dd
    omega
  have bound := alternating_tverberg_marked_block heven hd hdv hs ht p hp (F t) (B t)
    (sum t) good k pre
  rw [hk,← sub_neg,ev,dc,one_mul] at bound
  exact bound
