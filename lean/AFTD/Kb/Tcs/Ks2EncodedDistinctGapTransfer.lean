import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2DistinctLanguage
import AFTD.Kb.Tcs.Ks2DistinctOuterLanguage
import AFTD.Kb.Tcs.Ks2InstanceCode
import AFTD.Kb.Tcs.Ks2InstanceCodeInjective
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2InstanceVector
import AFTD.Kb.Tcs.Ks2LiftDistinctOuters
import AFTD.Kb.Tcs.Ks2RotationArbitrarySigns
import AFTD.Kb.Tcs.Ks2RotationFamilyNodup
import AFTD.Kb.Tcs.Ks2RotationMatchedSigns
import AFTD.Kb.Tcs.Ks2RotationUniformLoss
import AFTD.Kb.Tcs.Ks2TightDiagonalContraction
import AFTD.Kb.Tcs.Ks2YesInstance
import AFTD.Kb.Tcs.G

/-!
# ks2_encoded_distinct_gap_transfer

Topic: np_completeness   Node: bdcd24281f07

Provenance: original. Related work: Original two-copy rotation reduction for OP-2182, arXiv:2611.27740, Section 4. The proof uses the precise scaled-rational frame encoding.

For any n, d, integer K at least 3, positive rational alpha, and n scaled Gaussian-rational entries with coordinate lists of length d, suppose their vectors are nonzero, their squared norms are at most alpha, and their outer products sum to the identity. For every real c, let w be the binary code, with the same alpha and dimension d+d, of the list produced by ks2_rotation_family K. Then w belongs to the distinct-vector language at c if and only if it belongs to the distinct-outer-product language at c. An original signing of discrepancy at most c times sqrt(alpha) implies w belongs to the distinct-outer-product language. Conversely, membership in that language yields an original signing of discrepancy at most c times sqrt(alpha) plus 8/K².
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_distinct_code_mem_iff (c : ℝ) (a : ℚ) (d : ℕ) (v : List (ℚ × List (ℚ × ℚ))) :
    ks2_instance_code a d v ∈ ks2_distinct_language c ↔
      (v.map (ks2_instance_vector d)).Nodup ∧ ks2_yes_instance c a d v := by
  constructor
  · rintro ⟨b,e,u,h,hn,hy⟩
    obtain ⟨rfl,rfl,rfl⟩ := ks2_instance_code_injective _ _ _ _ _ _ h
    exact ⟨hn,hy⟩
  · rintro ⟨hn,hy⟩
    exact ⟨a,d,v,rfl,hn,hy⟩

theorem ks2_distinct_outer_code_mem_iff (c : ℝ) (a : ℚ) (d : ℕ) (v : List (ℚ × List (ℚ × ℚ))) :
    ks2_instance_code a d v ∈ ks2_distinct_outer_language c ↔
      (v.map (ks2_instance_outer d)).Nodup ∧ ks2_yes_instance c a d v := by
  constructor
  · rintro ⟨b,e,u,h,hn,hy⟩
    obtain ⟨rfl,rfl,rfl⟩ := ks2_instance_code_injective _ _ _ _ _ _ h
    exact ⟨hn,hy⟩
  · rintro ⟨hn,hy⟩
    exact ⟨a,d,v,rfl,hn,hy⟩

theorem ks2_signing_ofFn_iff {n d : ℕ} (v : Fin n → ℚ × List (ℚ × ℚ)) (t : ℝ) :
    (∃ s : List Bool, s.length = (List.ofFn v).length ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
        ((List.zipWith (fun b p => (if b then (1:ℂ) else -1) • ks2_instance_outer d p) s
          (List.ofFn v)).sum)‖ ≤ t) ↔
    ∃ s : Fin n → Bool, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
      (∑ i, ((ks2_sign (s i) : ℝ) : ℂ) • ks2_instance_outer d (v i))‖ ≤ t := by
  let f := fun (b : Bool) p => (if b then (1:ℂ) else -1) • ks2_instance_outer d p
  have hz (s : Fin n → Bool) :
      (List.zipWith f (List.ofFn s) (List.ofFn v)).sum =
        ∑ i, ((ks2_sign (s i) : ℝ) : ℂ) • ks2_instance_outer d (v i) := by
    have hh : List.zipWith f (List.ofFn s) (List.ofFn v) =
        List.ofFn (fun i => f (s i) (v i)) := by
      apply List.ext_getElem <;> simp
    rw [hh, List.sum_ofFn]
    apply sum_congr rfl
    intro i _
    cases h : s i <;> simp [ks2_sign, f, h]
  constructor
  · rintro ⟨s,hs,h⟩
    have hn : s.length = n := by simpa using hs
    let g : Fin n → Bool := fun i => s[i.val]'(by omega)
    have hg : List.ofFn g = s := by apply List.ext_getElem <;> simp [g,hn]
    refine ⟨g, ?_⟩
    rw [← hz, hg]
    exact h
  · rintro ⟨s,hs⟩
    refine ⟨List.ofFn s, by simp, ?_⟩
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) (List.zipWith f (List.ofFn s) (List.ofFn v)).sum‖ ≤ t
    rw [hz]
    exact hs

theorem ks2_ofFn_yes_iff {n d : ℕ} (a : ℚ) (c : ℝ) (p : Fin n → ℚ × List (ℚ × ℚ)) :
    ks2_yes_instance c a d (List.ofFn p) ↔ 0 < a ∧
      (∀ i, (∑ j, ‖ks2_instance_vector d (p i) j‖^2) ≤ (a:ℝ)) ∧
      (∑ i, ks2_instance_outer d (p i)) = 1 ∧
      ∃ s, ks2_indexed_discrepancy d p s ≤ c * Real.sqrt (a:ℝ) := by
  unfold ks2_yes_instance ks2_indexed_discrepancy
  rw [ks2_signing_ofFn_iff]
  simp [List.map_ofFn, List.sum_ofFn, Function.comp_def, List.mem_ofFn]

theorem ks2_lift_energy {D : Type*} [Fintype D] (k : ℕ) (e : Bool) (v : D → ℂ) :
    (∑ j, ‖ks2_rotated k e v j‖^2) = ∑ j, ‖v j‖^2 := by
  have hu : (ks2_rotation_x k e : ℝ)^2 + (ks2_rotation_y k e : ℝ)^2 = 1 := by
    exact_mod_cast ks2_rotation_xy_unit k e
  rw [Fintype.sum_sum_type]
  simp only [ks2_rotated, ks2_lift_coords, Sum.elim_inl, Sum.elim_inr, norm_mul, mul_pow,
    ← Finset.mul_sum, ← add_mul]
  have hn (r : ℚ) : ‖(r:ℂ)‖^2 = (r:ℝ)^2 := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hn, hn, hu, one_mul]

theorem ks2_rotation_family_energy {n d : ℕ} (K : ℕ) (p : Fin n → ℚ × List (ℚ × ℚ))
    (hp : ∀ i, (p i).2.length = d) (i : Fin (n+n)) :
    (∑ j, ‖ks2_instance_vector (d+d) (ks2_rotation_family K p i) j‖^2) =
      ∑ j, ‖ks2_instance_vector d (p (ks2_rotation_key i).1) j‖^2 := by
  rw [← (finSumFinEquiv (m := d) (n := d)).sum_comp
    (fun j => ‖ks2_instance_vector (d+d) (ks2_rotation_family K p i) j‖^2)]
  simp_rw [ks2_rotation_family_correct K p hp]
  exact ks2_lift_energy _ _ _

theorem ks2_rotation_family_tight {n d : ℕ} (K : ℕ) (p : Fin n → ℚ × List (ℚ × ℚ))
    (hp : ∀ i, (p i).2.length = d) (ht : ∑ i, ks2_instance_outer d (p i) = 1) :
    ∑ i, ks2_instance_outer (d+d) (ks2_rotation_family K p i) = 1 := by
  have hh := ks2_rotation_family_signed_matrix K p hp (fun _ => 1)
  have hd := ks2_signed_pair_sum (fun i : Fin n => K+i.val) (fun i => ks2_instance_vector d (p i)) (fun _ => 1)
  simp only [one_smul] at hh hd
  change (∑ i, ks2_vouter (ks2_instance_vector d (p i))) = 1 at ht
  rw [hd, ht, Matrix.fromBlocks_one] at hh
  ext a b
  obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := d) (n := d)).surjective a
  obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := d) (n := d)).surjective b
  have h := congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ => M a b) hh
  simpa [Matrix.submatrix_apply, Matrix.one_apply] using h

theorem ks2_encoded_distinct_gap_transfer {n d : ℕ} (K : ℕ) (hK : 3 ≤ K)
    (a : ℚ) (ha : 0 < a) (p : Fin n → ℚ × List (ℚ × ℚ))
    (hp : ∀ i, (p i).2.length = d) (hn : ∀ i, ks2_instance_vector d (p i) ≠ 0)
    (hv : ∀ i, (∑ j, ‖ks2_instance_vector d (p i) j‖^2) ≤ (a:ℝ))
    (ht : ∑ i, ks2_instance_outer d (p i) = 1) (c : ℝ) :
    let q := ks2_rotation_family K p
    let w := ks2_instance_code a (d+d) (List.ofFn q)
    (w ∈ ks2_distinct_language c ↔ w ∈ ks2_distinct_outer_language c) ∧
    ((∃ s, ks2_indexed_discrepancy d p s ≤ c * Real.sqrt (a:ℝ)) →
      w ∈ ks2_distinct_outer_language c) ∧
    (w ∈ ks2_distinct_outer_language c →
      ∃ s, ks2_indexed_discrepancy d p s ≤ c * Real.sqrt (a:ℝ) + 8/(K:ℝ)^2) := by
  dsimp only
  rw [ks2_distinct_code_mem_iff, ks2_distinct_outer_code_mem_iff, ks2_ofFn_yes_iff]
  obtain ⟨ho, hvec⟩ := ks2_rotation_family_nodup K hK p hp hn
  have ht' := ks2_rotation_family_tight K p hp ht
  have hv' (i : Fin (n+n)) : (∑ j, ‖ks2_instance_vector (d+d) (ks2_rotation_family K p i) j‖^2) ≤ (a:ℝ) := by
    rw [ks2_rotation_family_energy K p hp]
    exact hv _
  simp only [ho, hvec, ha, ht', hv', implies_true, true_and, iff_self]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, (ks2_rotation_matched_signs K p hp s).le.trans hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, (ks2_rotation_arbitrary_signs K hK p hp ht s).trans (add_le_add hs le_rfl)⟩
