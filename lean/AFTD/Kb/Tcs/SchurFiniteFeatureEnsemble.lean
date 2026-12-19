import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# schur_finite_feature_ensemble

Topic: quantum   Node: 8db1ec51410f

Provenance: helper lemma. Helper for OP-3980, proposed here. Compare arXiv:2003.14405, §5 on toroidal correlation matrices.

For any finite family of complex feature vectors spanning dimension d > 0, one can select d vectors spanning the space and strictly positive weights summing to one whose weighted sum belongs to no complex span of fewer than d of the original vectors.
-/

open Module Submodule Finset Filter
open scoped Topology
set_option maxHeartbeats 1800000
namespace SC2303

theorem positive_avoid {J : Type} [Fintype J] {d : ℕ} (v : Fin d → J → ℂ)
    (hv : span ℂ (Set.range v) = ⊤)
    (s : Finset (Submodule ℂ (J → ℂ))) (hs : ∀ W ∈ s, W ≠ ⊤) :
    ∃ a : Fin d → ℝ, (∀ i, 0 < a i) ∧
      ∀ W ∈ s, ∑ i, (a i:ℂ) • v i ∉ W := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => zero_lt_one,by simp⟩
  | @insert W s hw ih =>
    obtain ⟨a,ha,pa⟩ := ih (fun U hU => hs U (mem_insert_of_mem hU))
    let z := ∑ i, (a i:ℂ) • v i
    by_cases h : z ∈ W
    · obtain ⟨j,hj⟩ : ∃ j, v j ∉ W := by
        by_contra! hh
        have le : span ℂ (Set.range v) ≤ W := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hh i)
        rw [hv,top_le_iff] at le
        exact hs W (mem_insert_self _ _) le
      have event (U : s) : ∀ᶠ t : ℝ in 𝓝[>] 0, z+(t:ℂ) • v j ∉ U.val := by
        have c : Continuous (fun t : ℝ => z+(t:ℂ) • v j) := by fun_prop
        exact (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
          (U.val.closed_of_finiteDimensional.isOpen_compl.eventually_mem
            (by simpa [z] using pa U.val U.property))
      obtain ⟨t,ht,hp⟩ := ((eventually_all.mpr event).and self_mem_nhdsWithin).exists
      change 0 < t at hp
      refine ⟨fun i => a i + if j = i then t else 0, fun i => add_pos_of_pos_of_nonneg (ha i) (by split <;> positivity),?_⟩
      have eq : (∑ i, ((a i + if j = i then t else 0 : ℝ):ℂ) • v i) = z + (t:ℂ) • v j := by
        simp [Complex.ofReal_add,add_smul,sum_add_distrib,ite_smul,z]
      rw [eq]
      intro U hU
      rcases mem_insert.mp hU with rfl|u
      · intro hz
        have m := U.sub_mem hz h
        rw [add_sub_cancel_left] at m
        exact hj ((U.smul_mem_iff (Complex.ofReal_ne_zero.mpr hp.ne')).mp m)
      · exact ht ⟨U,u⟩
    · refine ⟨a,ha,?_⟩
      intro U hU
      rcases mem_insert.mp hU with rfl|u
      · exact h
      · exact pa _ u
end SC2303

theorem schur_finite_feature_ensemble {J S : Type} [Fintype J] [Finite S]
    (d : ℕ) (hd : 0 < d) (hj : Fintype.card J = d)
    (f : S → J → ℂ) (hf : span ℂ (Set.range f) = ⊤) :
    ∃ (u : Fin d → S) (p : Fin d → ℝ),
      span ℂ (Set.range (f ∘ u)) = ⊤ ∧ (∀ i,0 < p i) ∧ ∑ i,p i = 1 ∧
      ∀ (n : ℕ) (y : Fin n → S), n < d →
        (∑ i, (p i:ℂ) • f (u i)) ∉ span ℂ (Set.range (f ∘ y)) := by
  classical
  obtain ⟨κ,e,_,sp,li⟩ := exists_linearIndependent' ℂ f
  rw [hf] at sp
  letI : Finite κ := li.finite
  letI := Fintype.ofFinite κ
  have card : Fintype.card κ = d := by
    have h := finrank_span_eq_card li
    rw [sp,finrank_top,finrank_pi,hj] at h
    exact h.symm
  let E := (Fintype.equivFinOfCardEq card).symm
  let u := e ∘ E
  have top : span ℂ (Set.range (f ∘ u)) = ⊤ := by
    change span ℂ (Set.range ((f ∘ e) ∘ E)) = ⊤
    rw [E.surjective.range_comp,sp]
  let K := Σ n : Fin d, Fin n.val → S
  letI := Fintype.ofFinite K
  let T (k : K) := span ℂ (Set.range (f ∘ k.2))
  have lt (k : K) : T k ≠ ⊤ := by
    have le : finrank ℂ (T k) ≤ k.1.val := by
      simpa [Set.finrank,T] using (finrank_range_le_card (R := ℂ) (f ∘ k.2))
    intro h
    rw [h,finrank_top,finrank_pi,hj] at le
    exact (not_lt.mpr le) k.1.isLt
  obtain ⟨a,ha,avoid⟩ := SC2303.positive_avoid (f ∘ u) top (univ.image T)
    (by intro V h; obtain ⟨k,_,rfl⟩ := mem_image.mp h; exact lt k)
  let c := ∑ i, a i
  have cp : 0 < c := sum_pos (fun i _ => ha i) ⟨⟨0,hd⟩,mem_univ _⟩
  refine ⟨u,fun i => a i/c,top,fun i => div_pos (ha i) cp,?_,?_⟩
  · rw [← sum_div]; exact div_self cp.ne'
  intro n y nh h
  let k : K := ⟨⟨n,nh⟩,y⟩
  apply avoid (T k) (mem_image_of_mem T (mem_univ k))
  have m := (T k).smul_mem (c:ℂ) h
  simpa only [smul_sum,smul_smul,Complex.ofReal_div,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr cp.ne'),Function.comp_apply] using m
