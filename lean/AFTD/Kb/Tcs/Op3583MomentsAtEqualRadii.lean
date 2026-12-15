import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AllDegreeSphere
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_moments_at_equal_radii

Topic: combinatorics   Node: f55ab8dd1053

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

Unit directions with zero sums of all positive modes through p in an expansion of the shifted powers have the stated spherical moments through degree p.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_moments_at_equal_radii {ι : Type} [Fintype ι] {d p : ℕ} (hd : 2 ≤ d)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hexp : ∀ m ≤ p, ∀ u : ℝ, (1-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j 1 * H (m-j) u)
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (hm : ∀ j < p, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, H (p-j) (inner ℝ u (v i))) = 0) :
    ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (inner ℝ u (v i)) ^ j) =
        if Even j then (Fintype.card ι : ℝ) * ∏ l ∈ Finset.range (j/2),
          ((2*(l : ℝ)+1) / ((d:ℝ)+2*(l : ℝ))) else 0 := by
  let C := fun n => op3583_expansion_coefficient d n n 1 * (Fintype.card ι:ℝ)
  have shift (m : ℕ) (h : m ≤ p) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
      (∑ i, (1-inner ℝ x (v i))^m) = C m := by
    simp_rw [hexp m h]
    rw [sum_comm,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
    · simp [C,h0,mul_comm]
    intro j hj hne
    have hj' := mem_range.mp hj
    rw [← mul_sum,← Nat.sub_sub_self (show m-j ≤ p by omega),hm _ (by omega) x hx,mul_zero]
  let M := fun n (x : EuclideanSpace ℝ (Fin d)) => ∑ i, (inner ℝ x (v i)) ^ (n:ℕ)
  have const (m : ℕ) (h : m ≤ p) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
      M m x = ∑ j ∈ range (m+1), C j * (-1)^j * (m.choose j:ℝ) := by
    have e (z : ℝ) : z^m = ∑ j ∈ range (m+1), (1-z)^j * (-1)^j * (m.choose j:ℝ) := by
      conv_lhs => rw [show z = (1-z)*(-1)+1 by ring]
      rw [add_pow]
      simp only [mul_pow,one_pow,mul_one]
    unfold M
    simp_rw [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul,← sum_mul,shift j (by have := mem_range.mp hj; omega) x hx]
  intro j _ hj u hu
  have hrec (k : ℕ) (hk : k+1 ≤ p) :
      M (k+1) u = (k:ℝ) / (k+d-1) * M (k-1) u := by
    obtain ⟨A,hA,hB⟩ := op3583_all_degree_sphere u hu
    have h := hA (∑ i, (fun x => (inner ℝ x (v i))^(k+1))) _ (by
      intro x hx
      rw [Finset.sum_apply]
      exact const _ hk x hx)
    have ha (i : ι) : A (fun x => (inner ℝ x (v i))^(k+1)) =
        ((k:ℝ)+1)*((k+d-1)*(inner ℝ u (v i))^(k+1) - k*(inner ℝ u (v i))^(k-1)) := by
      obtain ⟨B,hb,he⟩ := hB (v i) (hv i)
      exact (he (fun z => z^(k+1))).trans (hb.2.2 k)
    rw [map_sum] at h
    simp_rw [ha] at h
    rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum] at h
    have he : ((k:ℝ)+d-1)*M (k+1) u - k*M (k-1) u = 0 :=
      (mul_eq_zero.mp h).resolve_left (by positivity)
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    rw [div_mul_eq_mul_div,eq_div_iff (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      (k:ℝ)+d-1 ≠ 0),mul_comm]
    exact sub_eq_zero.mp he
  have ev (l : ℕ) (hl : 2*l ≤ p) : M (2*l) u = (Fintype.card ι:ℝ) *
      ∏ i ∈ range l, ((2*(i:ℝ)+1)/((d:ℝ)+2*i)) := by
    induction l with
    | zero => simp [M]
    | succ l ih =>
      rw [show 2*(l+1) = 2*l+1+1 by omega,hrec _ (by omega),Nat.add_sub_cancel,ih (by omega),
        prod_range_succ]
      push_cast
      rw [show 2*(l:ℝ)+1+d-1 = d+2*(l:ℝ) by ring]
      ring
  have od (l : ℕ) (hl : 2*l+1 ≤ p) : M (2*l+1) u = 0 := by
    induction l with
    | zero => simpa using hrec 0 (by omega)
    | succ l ih =>
      rw [hrec _ hl,show 2*(l+1)-1 = 2*l+1 by omega,ih (by omega),mul_zero]
  split
  next h =>
    obtain ⟨l,hl⟩ := h
    rw [show j = 2*l by omega,show 2*l/2 = l by omega]
    exact ev l (by omega)
  next h =>
    have hh : j = 2*(j/2)+1 := by
      by_contra! hh
      exact h ⟨j/2,by omega⟩
    rw [hh]
    exact od _ (by omega)
