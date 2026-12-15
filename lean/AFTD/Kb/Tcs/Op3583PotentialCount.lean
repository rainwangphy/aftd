import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PotentialRowPair
import AFTD.Kb.Tcs.Op3583PotentialRowDiag
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583PotentialRow

/-!
# op3583_potential_count

Topic: combinatorics   Node: ce3597a68211

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

For a positive integer D and angular values meeting the tests with sum D at one, vanishing of every nonconstant weighted mode forces at least D directions counted with multiplicity. At D the radii agree and the directions are pairwise distinct.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_potential_count {ι : Type} [Fintype ι] [Nonempty ι] {d p D : ℕ}
    (hd : 2 ≤ d) (hp : 2 ≤ p) (hD : 0 < D)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1) (b : ℕ → ℝ) (hb : b p = 1)
    (he : (∑ j ∈ range (p+1), b j * H (p-j) 1) = (D:ℝ))
    (h : ∀ z : ℝ, |z| ≤ 1 → ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), b j * H (p-j) z *
        ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+(d:ℝ)-2-j-l)))
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hm : ∀ j < p, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * op3583_radial_term d p j ((r i+(r i)⁻¹)/2) * H (p-j) (inner ℝ u (v i))) = 0) :
    D ≤ Fintype.card ι ∧
      (Fintype.card ι = D → (∀ i j, r i = r j) ∧ Function.Injective v) := by
  classical
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  let w := fun z j => b j * H (p-j) z
  have hw (z : ℝ) : w z p = 1 := by simp [w,hb,h0]
  let F := fun i j => op3583_potential_row d p (w (inner ℝ (v j) (v i))) (r i) (r j)
  have hs (j : ι) : ∑ i, F i j = (Fintype.card ι : ℝ)*((r j)^p)^2 := by
    unfold F op3583_potential_row
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    rw [add_eq_left]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro l hl
    let g := op3583_radial_term d p l ((r j+(r j)⁻¹)/2)
    trans ((r j)^p*b l/g) * (∑ i, (r i)^p * op3583_radial_term d p l ((r i+(r i)⁻¹)/2) *
        H (p-l) (inner ℝ (v j) (v i)))
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp only [g,w]
      rw [mul_pow]
      ring
    rw [hm l (mem_range.mp hl) _ (hv j),mul_zero]
  let P := fun i j => F i j + F j i
  have hpp (i j : ι) : 0 ≤ P i j ∧ (P i j = 0 → r i = r j) := by
    have hu := abs_real_inner_le_norm (v j) (v i)
    rw [hv,hv,one_mul] at hu
    unfold P F
    rw [real_inner_comm (v j) (v i)]
    exact op3583_potential_row_pair hp hd' _ (hw _) (h _ hu) (hr i) (hr j)
  have hdg (i : ι) : P i i = 2*(D:ℝ)*((r i)^p)^2 := by
    unfold P F
    rw [real_inner_self_eq_norm_sq,hv,one_pow,op3583_potential_row_diag hd' p (hw _) (hr i)]
    unfold w
    rw [he]
    ring
  let M := ∑ i, ((r i)^p)^2
  have hM : 0 < M := sum_pos (fun i _ => pow_pos (pow_pos (hr i) p) 2) univ_nonempty
  have he : ∑ i, (∑ j ∈ univ.erase i, P i j) =
      (2*(Fintype.card ι : ℝ)-2*(D:ℝ))*M := by
    have h : ∑ i, ∑ j, F i j = (Fintype.card ι : ℝ)*M := by
      rw [sum_comm]
      simp_rw [hs]
      rw [← mul_sum]
    have h' : ∑ i, ∑ j, F j i = (Fintype.card ι : ℝ)*M := by
      rw [sum_comm]; exact h
    have hsum : ∑ i, ∑ j, P i j = 2*(Fintype.card ι : ℝ)*M := by
      simp only [P,sum_add_distrib,h,h']
      ring
    simp_rw [sum_erase_eq_sub (mem_univ _),hdg]
    rw [sum_sub_distrib,hsum,← mul_sum]
    unfold M
    ring
  have hnn (i : ι) (_ : i ∈ univ) : 0 ≤ ∑ j ∈ univ.erase i, P i j :=
    sum_nonneg (fun j _ => (hpp i j).1)
  constructor
  · have hh := sum_nonneg hnn
    rw [he] at hh
    have hl : (D : ℝ) ≤ Fintype.card ι := by
      linarith [nonneg_of_mul_nonneg_left hh hM]
    exact_mod_cast hl
  · intro hcard
    rw [hcard] at he
    rw [sub_self,zero_mul] at he
    have hoff (i j : ι) (hne : j ≠ i) : P i j = 0 := by
      have hi := (sum_eq_zero_iff_of_nonneg hnn).mp he i (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg (fun k _ => (hpp i k).1)).mp hi j
        (mem_erase.mpr ⟨hne,mem_univ _⟩)
    have heq (i j : ι) : r i = r j := by
      by_cases hij : j = i
      · rw [hij]
      exact (hpp i j).2 (hoff i j hij)
    refine ⟨heq,?_⟩
    intro i j hij
    by_contra hn
    have hz := hoff i j (Ne.symm hn)
    have hsame : P i j = P i i := by simp only [P,F,← hij,← heq i j]
    rw [hsame,hdg] at hz
    have hi := hr i
    exact (by positivity : (0:ℝ) < 2*(D:ℝ)*((r i)^p)^2).ne' hz
