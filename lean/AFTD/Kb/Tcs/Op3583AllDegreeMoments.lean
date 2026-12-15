import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AllDegreeSphere
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583RadialRec

/-!
# op3583_all_degree_moments

Topic: combinatorics   Node: 0eb3df7db90c

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

A potential constant on the unit sphere has vanishing weighted sums of all nonconstant modes of the given angular expansion.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem op3583_all_degree_moments {ι : Type} [Fintype ι] {d p : ℕ} (hd : 2 ≤ d)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+d-2)*H m z)
    (hexp : ∀ t ≥ 1, ∀ u : ℝ, (t-u)^p =
      ∑ j ∈ range (p+1), op3583_expansion_coefficient d p j t * H (p-j) u)
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : ι → ℝ) (t : ι → ℝ) (ht : ∀ i, 1 ≤ t i)
    (hc : ∃ K : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * (t i - inner ℝ u (v i))^p) = K) :
    ∀ j < p, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * op3583_radial_term d p j (t i) * H (p-j) (inner ℝ u (v i))) = 0 := by
  classical
  let F := fun l : Fin p =>
    ∑ i, ((r i)^p * op3583_radial_term d p l (t i)) •
      (fun u => H (p-l.val) (inner ℝ u (v i)))
  let L := fun l : Fin p => ((p-l.val:ℕ):ℝ)*(((p-l.val:ℕ):ℝ)+d-2)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hlt₀ (i : Fin p) : 0 < ((p-i.val:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
  have hL : Function.Injective L := by
    intro i j he
    have hi := hlt₀ i
    have hj := hlt₀ j
    apply Fin.ext
    suffices ((p-i.val:ℕ):ℝ) = ((p-j.val:ℕ):ℝ) by
      have hh : p-i.val = p-j.val := by exact_mod_cast this
      omega
    unfold L at he
    rcases lt_trichotomy ((p-i.val:ℕ):ℝ) ((p-j.val:ℕ):ℝ) with h|h|h
    · nlinarith
    · exact h
    · nlinarith
  have step (s : Finset (Fin p)) (a : Fin p → ℝ) (K : ℝ)
      (h : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∑ l ∈ s, a l * F l u = K)
      (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
      ∑ l ∈ s, a l * L l * F l u = 0 := by
    obtain ⟨A,hA,hB⟩ := op3583_all_degree_sphere u hu
    have hF (l : Fin p) : A (F l) = L l * F l u := by
      simp only [F,map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.smul_apply,mul_sum]
      apply sum_congr rfl
      intro i _
      obtain ⟨B,ha,he⟩ := hB (v i) (hv i)
      rw [he (H (p-l.val)),hact _ (by omega) _ _ ha]
      unfold L
      ring
    have he := hA (∑ l ∈ s, a l • F l) K (by
      intro x hx
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h x hx)
    simpa only [map_sum,map_smul,smul_eq_mul,hF,mul_assoc] using he
  have elim (s : Finset (Fin p)) (a : Fin p → ℝ) (K : ℝ)
      (h : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∑ l ∈ s, a l * F l u = K) :
      ∀ l ∈ s, ∀ u, ‖u‖ = 1 → a l * F l u = 0 := by
    induction s using Finset.induction_on generalizing a K with
    | empty => simp
    | @insert i s hi ih =>
      have hs (u) (hu : ‖u‖ = 1) :
          ∑ l ∈ s, (a l*(L l-L i))*F l u = -(L i*K) := by
        have ht := step _ _ _ h u hu
        have hm := h u hu
        rw [sum_insert hi] at ht hm
        trans (∑ l ∈ s, a l*L l*F l u) - L i * ∑ l ∈ s, a l*F l u
        · rw [mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        linear_combination ht - L i * hm
      have hg := ih (fun l => a l*(L l-L i)) _ hs
      have ht (l : Fin p) (hl : l ∈ s) (u) (hu : ‖u‖ = 1) : a l*F l u = 0 := by
        have hn : L l-L i ≠ 0 := sub_ne_zero.mpr (hL.ne (by rintro rfl; contradiction))
        apply mul_left_cancel₀ hn
        rw [mul_zero,← hg l hl u hu]
        ring
      intro l hl u hu
      rcases mem_insert.mp hl with rfl|hl
      · have hn := step _ _ _ h u hu
        rw [sum_insert hi,sum_eq_zero (fun k hk => show a k*L k*F k u = 0 by
          rw [mul_right_comm,ht k hk u hu,zero_mul]),add_zero,mul_right_comm] at hn
        exact (mul_eq_zero.mp hn).resolve_right (by exact (mul_pos (hlt₀ l) (by linarith [hlt₀ l] : 0 < ((p-l.val:ℕ):ℝ)+d-2)).ne')
      · exact ht l hl u hu
  let b := fun j : Fin p => (p.choose j.val:ℝ)
  obtain ⟨K,hK⟩ := hc
  have he (u) (hu : ‖u‖ = 1) :
      ∑ l, b l*F l u = K - ∑ i, (r i)^p * op3583_expansion_coefficient d p p (t i) := by
    rw [eq_sub_iff_add_eq,← hK u hu]
    simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hexp _ (ht i),sum_range_succ,Nat.sub_self,h0,mul_one,mul_add,mul_sum,← Fin.sum_univ_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro j _
    unfold b op3583_expansion_coefficient op3583_radial_term
    ring
  intro j hj u hu
  let l : Fin p := ⟨j,hj⟩
  have hb : b l ≠ 0 := by unfold b l; exact_mod_cast (Nat.choose_pos hj.le).ne'
  have hm := (mul_eq_zero.mp (elim univ b _ he l (mem_univ _) u hu)).resolve_left hb
  simpa only [F,l,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hm
