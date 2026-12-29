import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.AlternatingTverbergRandomTests
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_linear_bound

Topic: combinatorics   Node: 6a01ea06ac57

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1 and Question 3. Finite averaging variant of https://itsdavis.com/solved-conjectures/results/interleaving-convex-curves/proof/ Corollary 5. The online argument gives the stronger constant 13.

There is an absolute constant B bounding the zero-tolerance alternating threshold minus one by Br(d+1) for every dimension d and every r ≥ 2.
-/

set_option maxHeartbeats 1600000

private theorem alternating_tverberg_no_mixed_blocks {d n : ℕ}
    (p : Fin n → Fin d → ℝ) (hp : is_order_type_homogeneous d n p)
    (A : (Fin d → ℝ) →L[ℝ] ℝ) (b : ℝ)
    (u v : Fin (d+1) → Fin n) (hle : ∀ j, u j ≤ v j)
    (hsep : ∀ i j, i < j → v i < u j)
    (hmix : ∀ j, (A (p (u j)) - b) * (A (p (v j)) - b) < 0) : False := by
  obtain ⟨L,a,hfirst,hcross⟩ : ∃ (L : (Fin d → ℝ) →L[ℝ] ℝ) (a : ℝ),
      L (p (u 0)) < a ∧ ∀ j, (L (p (u j)) - a) * (L (p (v j)) - a) < 0 := by
    rcases mul_neg_iff.mp (hmix 0) with h|h
    · refine ⟨-A,-b,neg_lt_neg (sub_pos.mp h.1),fun j => ?_⟩
      have e (x : Fin d → ℝ) : (-A) x - -b = -(A x - b) := by
        change -(A x) - -b = -(A x - b)
        ring
      rw [e,e,neg_mul_neg]
      exact hmix j
    · exact ⟨A,b,sub_neg.mp h.1,hmix⟩
  have pick (j : Fin (d+1)) :
      ∃ w, u j ≤ w ∧ w ≤ v j ∧ (a < L (p w) ↔ (j.val+1)%2 = 1) := by
    rcases mul_neg_iff.mp (hcross j) with h|h
    · by_cases q : (j.val+1)%2 = 1
      · exact ⟨u j,le_rfl,hle j,iff_of_true (sub_pos.mp h.1) q⟩
      · exact ⟨v j,hle j,le_rfl,iff_of_false (not_lt.mpr (sub_neg.mp h.2).le) q⟩
    · by_cases q : (j.val+1)%2 = 1
      · exact ⟨v j,hle j,le_rfl,iff_of_true (sub_pos.mp h.2) q⟩
      · exact ⟨u j,le_rfl,hle j,iff_of_false (not_lt.mpr (sub_neg.mp h.1).le) q⟩
  choose f hf₁ hf₂ hf₃ using pick
  have hf : StrictMono f := fun i j hij =>
    lt_of_le_of_lt (hf₂ i) (lt_of_lt_of_le (hsep i j hij) (hf₁ j))
  have hzero : u 0 < f 0 := by
    refine lt_of_le_of_ne (hf₁ 0) fun heq => ?_
    have hpos := (hf₃ 0).mpr rfl
    rw [← heq] at hpos
    exact (not_lt.mpr hfirst.le) hpos
  let g : Fin (d+2) → Fin n := Fin.cons (u 0) f
  have hg : StrictMono g := Fin.strictMono_cons.mpr
    ⟨fun j => hzero.trans_le (hf.monotone (Fin.zero_le j)),hf⟩
  apply order_type_homogeneous_no_alternation p hp L a
  refine ⟨OrderEmbedding.ofStrictMono g hg,fun j => ?_⟩
  change a < L (p (g j)) ↔ j.val % 2 = 1
  cases j using Fin.cases with
  | zero => simpa only [g,Fin.cons_zero,Fin.val_zero] using
      (iff_of_false (not_lt.mpr hfirst.le) (show ¬ (0:ℕ)%2 = 1 by decide))
  | succ j => simpa only [g,Fin.cons_succ,Fin.val_succ] using hf₃ j

open Classical

/-- There is an absolute constant B bounding the zero-tolerance alternating threshold minus one by Br(d+1) for every dimension d and every r ≥ 2. -/
theorem alternating_tverberg_linear_bound :
    ∃ B : ℝ, ∀ d r : ℕ, 2 ≤ r →
      (alternating_tverberg_number d r 0 : ℝ) - 1 ≤ B*r*((d:ℝ)+1) := by
  refine ⟨512,fun d r hr => ?_⟩
  let m := 512*d+1
  have hc : alternating_tverberg_tolerant d r 0 (m*r) := by
    by_contra bad
    obtain ⟨p,Y,D,e,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
    have hempty : Y = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)
    let P (k : Fin (m*r)) (i : Fin r) := k.val % r = i.val
    obtain ⟨F,a,hf,ha⟩ := alternating_tverberg_weak_tests hr p P D e he
      (fun k i h => hg k i h (by simp [hempty]))
    have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    let A (i) := F i - (r : ℝ)⁻¹ • ∑ j, F j
    let b (i) := a i - (r : ℝ)⁻¹ * ∑ j, a j
    have ev (i) (z : Fin d → ℝ) : A i z - b i =
        F i z - a i - (r : ℝ)⁻¹ * ∑ j, (F j z - a j) := by
      simp only [A,b,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply,smul_eq_mul,Finset.sum_sub_distrib]
      ring
    have hz (z : Fin d → ℝ) : ∑ i, (A i z - b i) = 0 := by
      simp_rw [ev]
      rw [Finset.sum_sub_distrib (f := fun i => F i z - a i),Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
        mul_inv_cancel₀ hr'.ne',one_mul,sub_self]
    let pos (s : Fin m) (i : Fin r) : Fin (m*r) := ⟨i.val + r * s.val,by
      have h := Nat.mul_le_mul_left r (show s.val + 1 ≤ m from s.isLt)
      rw [Nat.mul_succ,Nat.mul_comm r m] at h
      omega⟩
    let i₀ : Fin r := ⟨0,by omega⟩
    let X (s : Fin m) (i j : Fin r) := A j (p (pos s i)) - b j
    have hpX (s i) : 0 < X s i i := by
      have hi : P (pos s i) i := by
        dsimp [P,pos]
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
      unfold X
      rw [ev]
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg (inv_pos.mpr hr') (hf _)).trans_le
        (sub_nonneg.mpr (ha _ _ hi)))
    obtain ⟨c,hc⟩ := alternating_tverberg_random_tests X hpX
      (fun s i => hz (p (pos s i))) i₀
    let Z := Finset.univ.filter fun s : Fin m =>
      ∃ i, (∑ j, c j * X s i₀ j) * (∑ j, c j * X s i j) < 0
    have hZ : d+1 ≤ Z.card := by
      have hreal : (m:ℝ) ≤ 512 * (Z.card:ℝ) := hc
      have hnat : m ≤ 512 * Z.card := by exact_mod_cast hreal
      unfold m at hnat
      omega
    let B := Z.orderEmbOfCardLe hZ
    have pair (k : Fin (d+1)) :
        ∃ i, (∑ j, c j * X (B k) i₀ j) * (∑ j, c j * X (B k) i j) < 0 :=
      (Finset.mem_filter.mp (show B k ∈ Z from Z.orderEmbOfCardLe_mem hZ k)).2
    choose i hi using pair
    let L := ∑ j, c j • A j
    let t := ∑ j, c j * b j
    have eval (s l) : (∑ j, c j * X s l j) = L (p (pos s l)) - t := by
      simp only [X,L,t,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    refine alternating_tverberg_no_mixed_blocks p hp L t (fun k => pos (B k) i₀)
      (fun k => pos (B k) (i k)) ?_ ?_ ?_
    · intro k
      change 0 + r * (B k).val ≤ (i k).val + r * (B k).val
      omega
    · intro k l hkl
      have h := Nat.mul_le_mul_left r
        (show (B k).val + 1 ≤ (B l).val from B.strictMono hkl)
      rw [Nat.mul_succ] at h
      change (i k).val + r * (B k).val < 0 + r * (B l).val
      omega
    · intro k
      simpa only [eval] using hi k
  have hn : alternating_tverberg_number d r 0 ≤ m*r :=
    Nat.sInf_le (s := {n | alternating_tverberg_tolerant d r 0 n}) hc
  have h : (alternating_tverberg_number d r 0 : ℝ) ≤ (512*(d:ℝ)+1)*r := by
    unfold m at hn
    exact_mod_cast hn
  have hr' : (0 : ℝ) ≤ r := by positivity
  linarith only [h,hr']
