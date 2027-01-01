import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDisjointEdgeExpectation
import AFTD.Kb.Tcs.UlamMatchingCoverage
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_absolute_fluctuations

Topic: combinatorics   Node: 7fb99265a329

Provenance: helper lemma. IN-3898, OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. Toward the uniform case at common length three in ulam_anticode_conjecture. See state/campaigns/ulam_anticode_conjecture/matching.md.

For an arbitrary real matrix on n rows and columns, n at least eight, let S be its assignment sum on a uniform permutation. For any nonnesting matching of positions the variance of the sum of the absolute score changes from its individual swaps is at most 68 times the second moment of S.
-/

set_option maxHeartbeats 1800000
namespace UWeak
open UBound Finset
open scoped BigOperators

variable {n : ℕ}
lemma Good.sub {M H : Finset (Edge n)} (m : Good M) (s : H ⊆ M) : Good H :=
  ⟨fun e h => m.1 e (s h), fun e h f k => m.2.1 e (s h) f (s k),
    fun e h f k => m.2.2 e (s h) f (s k)⟩

lemma Good.count {M : Finset (Edge n)} (m : Good M) : M.card ≤ n := by
  have h : Set.InjOn (fun e : Edge n => e.1) ↑M := by
    intro i hi j hj e
    by_contra ne
    exact (m.2.2 i hi j hj ne).1 e
  rw [← card_image_of_injOn h]
  simpa using card_le_univ (M.image (fun e => e.1))

lemma change_one (A : Fin n → Fin n → ℝ) (p : Word n) (e : Edge n) :
    score A ((Equiv.swap e.1 e.2).trans p) = score A p - gap A p e := by
  classical
  by_cases h : e.1 = e.2
  · simp [h,score,gap]
  let D := ({e.1,e.2} : Pool n)
  have eq : ∑ i ∈ univ \ D, A i (((Equiv.swap e.1 e.2).trans p) i) =
      ∑ i ∈ univ \ D, A i (p i) := by
    refine sum_congr rfl fun i hi => ?_
    have he : i ≠ e.1 ∧ i ≠ e.2 := by simpa [D] using hi
    rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne he.1 he.2]
  unfold score
  rw [← sum_sdiff (subset_univ D),← sum_sdiff (subset_univ D) (f:=fun i => A i (p i)),eq]
  simp [D,h,gap]
  ring

lemma flip_set (A : Fin n → Fin n → ℝ) {H : Finset (Edge n)} (m : Good H) :
    ∃ τ : Word n, (∀ e ∈ H, τ e.1 = e.2 ∧ τ e.2 = e.1) ∧
      (∀ i, (∀ e ∈ H, i ≠ e.1 ∧ i ≠ e.2) → τ i = i) ∧
      ∀ p : Word n, score A (τ.trans p) = score A p - ∑ e ∈ H, gap A p e := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp,by simp,by simp⟩
  | @insert e H he ih =>
    obtain ⟨τ,sw,fix,eq⟩ := ih (m.sub (subset_insert _ _))
    have far (f : Edge n) (hf : f ∈ H) :=
      m.2.2 e (mem_insert_self _ _) f (mem_insert_of_mem hf) (fun w => he (w.symm ▸ hf))
    have u : τ e.1 = e.1 := fix _ fun f hf => ⟨(far f hf).1,(far f hf).2.1⟩
    have v : τ e.2 = e.2 := fix _ fun f hf => (far f hf).2.2
    refine ⟨(Equiv.swap e.1 e.2).trans τ,?_,?_,?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|mem
      · simp [u,v]
      obtain ⟨a,b,c,d⟩ := far f mem
      simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a.symm c.symm,
        Equiv.swap_apply_of_ne_of_ne b.symm d.symm] using sw f mem
    · intro i out
      obtain ⟨a,b⟩ := out _ (mem_insert_self _ _)
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a b]
      exact fix _ fun f hf => out _ (mem_insert_of_mem hf)
    · intro p
      change score A ((Equiv.swap e.1 e.2).trans (τ.trans p)) = _
      rw [change_one,eq,sum_insert he]
      simp only [gap,Equiv.trans_apply,u,v]
      ring

lemma reindex (σ : Word n) (f : Word n → ℝ) :
    (𝔼 p : Word n, f (σ.trans p)) = 𝔼 p : Word n, f p := by
  let e : Word n ≃ Word n :=
    ⟨fun p => σ.trans p,fun p => σ.symm.trans p,
      fun p => by ext i; simp,fun p => by ext i; simp⟩
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

lemma moment_one (A : Fin n → Fin n → ℝ) (e : Edge n) :
    (𝔼 p : Word n, gap A p e ^ 2) =
      𝔼 p : Word n, 2 * score A p * gap A p e := by
  have h := reindex (Equiv.swap e.1 e.2) (fun p => score A p ^ 2)
  simp only [change_one] at h
  have a (p : Word n) : gap A p e ^ 2 =
      2 * score A p * gap A p e + (score A p - gap A p e)^2 - score A p ^ 2 := by ring
  conv_lhs => arg 2; ext p; rw [a]
  rw [expect_sub_distrib,expect_add_distrib,h,add_sub_cancel_right]

lemma moment_match (A : Fin n → Fin n → ℝ) {M : Finset (Edge n)} (m : Good M) :
    (∑ e ∈ M, 𝔼 p : Word n, gap A p e ^ 2) ≤ 4 * 𝔼 p : Word n, score A p ^ 2 := by
  obtain ⟨τ,_,_,eq⟩ := flip_set A m
  simp_rw [moment_one,← expect_sum_comm,← mul_sum]
  calc
    _ ≤ 𝔼 p : Word n, (3 * score A p ^ 2 + score A (τ.trans p) ^ 2) := by
      refine expect_le_expect fun p _ => ?_
      rw [eq]
      nlinarith only [sq_nonneg (2*score A p - ∑ e ∈ M, gap A p e)]
    _ = _ := by
      rw [expect_add_distrib,← mul_expect,reindex τ (fun p => score A p ^ 2)]
      ring

lemma moment_total (A : Fin n → Fin n → ℝ) (center : ∑ i, ∑ j, A i j = 0) :
    (∑ i : Fin n, ∑ j : Fin n, 𝔼 p : Word n, gap A p (i,j) ^ 2) =
      4 * (n:ℝ) * 𝔼 p : Word n, score A p ^ 2 := by
  have tot (p : Word n) : (∑ i, ∑ j, gap A p (i,j)) = 2 * (n:ℝ) * score A p := by
    have cent : (∑ i, ∑ j, A i (p j)) = 0 := by
      simp_rw [Equiv.sum_comp p (A _)]
      exact center
    have cent' : (∑ i, ∑ j, A j (p i)) = 0 := by rw [sum_comm]; exact cent
    simp only [gap,sum_sub_distrib,sum_add_distrib,cent,cent',sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← mul_sum,score]
    ring
  simp_rw [moment_one,← expect_sum_comm,← mul_sum,tot]
  rw [mul_expect]
  exact expect_congr rfl fun p _ => by ring
noncomputable def zsum (A : Fin n → Fin n → ℝ) (M : Finset (Edge n)) (p : Word n) : ℝ :=
  ∑ e ∈ M, |gap A p e|

lemma sqexpect (f : Word n → ℝ) : (𝔼 p, f p)^2 ≤ 𝔼 p, f p^2 := by
  have h : 0 ≤ 𝔼 p, (f p ^ 2 - 2*(𝔼 q, f q)*f p + (𝔼 q, f q)^2) :=
    expect_nonneg fun p _ => by nlinarith only [sq_nonneg (f p - (𝔼 q, f q))]
  rw [expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const] at h
  linarith

end UWeak
open UWeak UBound Finset
open scoped BigOperators

theorem ulam_absolute_fluctuations {n : ℕ} (A : Fin n → Fin n → ℝ) {M : Finset (Edge n)} (m : Good M) (hn : 8 ≤ n) :
    (𝔼 p, (zsum A M p - (𝔼 q, zsum A M q))^2) ≤ 68 * 𝔼 p, score A p^2 := by
  classical
  let V := 𝔼 p, score A p^2
  let μ := 𝔼 p, zsum A M p
  let w (e : Edge n) := 𝔼 p, |gap A p e|
  let c := 1 + 16/(n:ℝ)
  have mass : μ = ∑ e ∈ M, w e := expect_sum_comm _ _ _
  have total := moment_match A m
  have nn : 0 ≤ V := expect_nonneg fun _ _ => sq_nonneg _
  have cheap : μ^2 ≤ n*(4*V) := by
    rw [mass]
    have s : (∑ e ∈ M, w e ^ 2) ≤ 4*V := by
      refine le_trans (b:=∑ e ∈ M, 𝔼 p, gap A p e ^ 2) ?_ total
      refine sum_le_sum fun e _ => ?_
      simpa only [w,sq_abs] using sqexpect (fun p => |gap A p e|)
    exact le_trans (show (∑ e ∈ M, w e)^2 ≤ (M.card:ℝ)*(∑ e ∈ M, w e^2)
      from sq_sum_le_card_mul_sum_sq)
      (mul_le_mul (by exact_mod_cast m.count) s (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have pair (e : Edge n) (he : e ∈ M) (d : Edge n) (hd : d ∈ M) :
      (𝔼 p, |gap A p e| * |gap A p d|) ≤
        (if d=e then (𝔼 p, gap A p e ^ 2) else 0) + c*w e*w d := by
    by_cases de : d=e
    · subst d
      rw [if_pos rfl]
      simp_rw [← sq,sq_abs]
      apply le_add_of_nonneg_right
      rw [mul_assoc,← sq]
      unfold c
      positivity
    rw [if_neg de,zero_add]
    obtain ⟨ac,ad,bc,bd⟩ := m.2.2 e he d hd (Ne.symm de)
    let g (u : Edge n) (i j : Fin n) := |A u.1 i + A u.2 j - A u.1 j - A u.2 i|
    exact ulam_disjoint_edge_expectation hn _ _ _ _ (m.1 _ he).ne (m.1 _ hd).ne ac ad bc bd
      (g e) (g d) (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
  have large : (𝔼 p, zsum A M p ^ 2) ≤ 4*V + c*μ^2 := by
    have dec (p) : zsum A M p ^ 2 = ∑ e ∈ M, ∑ d ∈ M, |gap A p e| * |gap A p d| := by
      simp only [zsum,sq,sum_mul,mul_sum]
      rw [sum_comm]
    simp_rw [dec,expect_sum_comm]
    refine (sum_le_sum fun e he => sum_le_sum (pair e he)).trans ?_
    simp only [sum_add_distrib,sum_ite_eq',← mul_sum]
    have eq : (∑ e ∈ M, if e ∈ M then (𝔼 p, gap A p e ^ 2) else 0) =
        ∑ e ∈ M, 𝔼 p, gap A p e ^ 2 := sum_congr rfl fun e he => if_pos he
    rw [eq,← mass,← sum_mul,← mul_sum,← mass, mul_assoc,← sq]
    exact add_le_add total le_rfl
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have small : 16/(n:ℝ)*μ^2 ≤ 64*V := by
    rw [div_mul_eq_mul_div,div_le_iff₀ np]
    nlinarith only [cheap]
  have sqv : (𝔼 p, (zsum A M p - μ)^2) = (𝔼 p, zsum A M p ^ 2) - μ^2 := by
    simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
      Fintype.expect_const]
    change _ - 2*μ*μ + μ^2 = _
    ring
  rw [sqv]
  change _ ≤ 68*V
  unfold c at large
  linarith only [large,small]
