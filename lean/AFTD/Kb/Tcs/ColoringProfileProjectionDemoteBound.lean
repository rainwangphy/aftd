import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionScaleObstruction
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileProjectionLocal

/-!
# coloring_profile_projection_demote_bound

Topic: information   Node: 1e6b9ffa6557

Provenance: helper lemma. OP-4256, IN-3559. Toward coloring_profile_nested_shared_optimum. A comparison for a row after a general prefix in the nominal signed relaxation. See state/campaigns/color3559/Demote.md. Motivation from arXiv:2612.27023 IV.13 and arXiv:2612.29650 Theorem 11.

Let q,V be a regular matching system, P a prefix avoiding i, and F positive on subsets of P. Assume that at R contained in P and x in R, F(R) plus the charges q(A) F(R minus A) for every nonsingleton A containing x, avoiding i and meeting P only within R is at most the x monomer times F(R minus x). Suppose V(U) is at most M for U containing P and avoiding i. Also suppose the sum of q(A) F(P minus A) over nonsingletons containing i is at most L F(P). Then V(U) F(P) is at most M F(U intersect P) for every U avoiding i. The i monomer times V on the complement of i minus the full matching value is at most M L.
-/

namespace ColoringDemote
noncomputable section
open Finset ColoringDiff ColoringKernel ColoringRatio ColoringScale
variable {m : ℕ} {q V F : SetFn m} {P S T : Finset (Fin m)} {i x : Fin m}
    {M L k : ℝ}

def charge (q F : SetFn m) (P : Finset (Fin m)) (i x : Fin m)
    (R : Finset (Fin m)) (A : Finset (Fin m)) :=
  if x ∈ A ∧ 2 ≤ A.card ∧ i ∉ A ∧ A ∩ P ⊆ R then q A * F (R \ A) else 0

lemma compare (r : Regular q V)
    (pos : ∀ R ⊆ P, 0 < F R) (ns : i ∉ S)
    (kp : 0 ≤ k) (bd : ∀ U : Finset (Fin m), i ∉ U → V U ≤ k * F (U ∩ P))
    (x : Fin m) (A : Finset (Fin m)) :
    (if x ∈ A then loss q V S A else 0) ≤ k * charge q F P i x (S ∩ P) A := by
  have nn : 0 ≤ k * charge q F P i x (S ∩ P) A := by
    refine mul_nonneg kp ?_
    unfold charge
    split
    next h =>
      have e : A ≠ {x} := by rintro rfl; simp at h
      exact mul_nonneg (r.nonneg A x h.1 e)
        (pos _ (sdiff_subset.trans inter_subset_right)).le
    exact le_rfl
  split
  next xa =>
    unfold loss
    split
    next h =>
      have e : A ≠ {x} := by rintro rfl; simp at h
      have ca : i ∉ A := fun ia => ns (h.1 ia)
      have sub : A ∩ P ⊆ S ∩ P := inter_subset_inter h.1 Subset.rfl
      rw [charge,if_pos ⟨xa,h.2,ca,sub⟩,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (r.nonneg A x xa e)
      have t := bd (S \ A) fun ht => ns (mem_sdiff.mp ht).1
      rw [show (S \ A) ∩ P = ((S ∩ P) \ A) by ext j; simp; tauto] at t
      exact t
    exact nn
  exact nn

lemma peak (F : SetFn m) (P : Finset (Fin m)) (i : Fin m)
    (r : Regular q V) (pos : ∀ R ⊆ P, 0 < F R) :
    ∃ (T : Finset (Fin m)) (k : ℝ), i ∉ T ∧ 0 ≤ k ∧ V T = k * F (T ∩ P) ∧
      (∀ U : Finset (Fin m), i ∉ U → V U ≤ k * F (U ∩ P)) ∧
      (∀ U : Finset (Fin m), i ∉ U → T ⊂ U → V U < k * F (U ∩ P)) := by
  let E := (univ.erase i).powerset
  let f (U : Finset (Fin m)) := V U / F (U ∩ P)
  have mem (U : Finset (Fin m)) : U ∈ E ↔ i ∉ U := by
    unfold E
    rw [mem_powerset]
    exact ⟨fun h a => notMem_erase i univ (h a),fun h j hj =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hj h,mem_univ _⟩⟩
  obtain ⟨B,b,top⟩ := exists_max_image E f ⟨∅,(mem _).mpr (notMem_empty _)⟩
  obtain ⟨T,t,big⟩ := exists_max_image (E.filter fun U => f U = f B) Finset.card
    ⟨B,mem_filter.mpr ⟨b,rfl⟩⟩
  obtain ⟨t,eq⟩ := mem_filter.mp t
  refine ⟨T,f B,(mem T).mp t,div_nonneg (r.pos _ (missing ((mem B).mp b))).le
    (pos _ inter_subset_right).le,(div_eq_iff (pos _ inter_subset_right).ne').mp eq,?_,?_⟩
  · exact fun U u => (div_le_iff₀ (pos _ inter_subset_right)).mp (top U ((mem U).mpr u))
  intro U u lt
  have ue := (mem U).mpr u
  apply (div_lt_iff₀ (pos _ inter_subset_right)).mp
  exact lt_of_le_of_ne (top U ue) fun hu =>
    not_le.mpr (card_lt_card lt) (big U (mem_filter.mpr ⟨ue,hu⟩))

lemma bound (r : Regular q V) (ip : i ∉ P)
    (pos : ∀ R ⊆ P, 0 < F R)
    (sup : ∀ R ⊆ P, ∀ x ∈ R,
      F R + ∑ A, charge q F P i x R A ≤ V {x} * F (R.erase x))
    (cap : ∀ U, P ⊆ U → i ∉ U → V U ≤ M) :
    ∀ U : Finset (Fin m), i ∉ U → V U * F P ≤ M * F (U ∩ P) := by
  obtain ⟨T,k,nt,kp,eq,bd,strict⟩ := peak F P i r pos
  have sub : P ⊆ T := by
    by_contra bad
    obtain ⟨x,xp,xt⟩ := not_subset.mp bad
    let S := insert x T
    have xs : x ∈ S := mem_insert_self _ _
    have ns : i ∉ S := fun g => (mem_insert.mp g).elim
      (fun e => ip (e.symm ▸ xp)) nt
    have h := sup (S ∩ P) inter_subset_right x (mem_inter.mpr ⟨xs,xp⟩)
    have e : (S ∩ P).erase x = T ∩ P := by
      ext j
      by_cases hj : j = x
      · subst j; simp [xt]
      simp [S,hj]
    rw [e] at h
    have l : V {x} * V (S.erase x) - V S ≤
        k * ∑ A, charge q F P i x (S ∩ P) A := by
      rw [← loss_sum r xs,mul_sum]
      exact sum_le_sum fun A _ => compare r pos ns kp bd x A
    rw [show S.erase x = T from erase_insert xt,eq] at l
    have g := strict S ns (ssubset_insert xt)
    linarith only [l,g,mul_le_mul_of_nonneg_left h kp]
  have le : k * F P ≤ M := by
    rw [inter_eq_right.mpr sub] at eq
    exact eq.symm.trans_le (cap T sub nt)
  intro U u
  calc
    _ ≤ k * F (U ∩ P) * F P := mul_le_mul_of_nonneg_right (bd _ u) (pos P Subset.rfl).le
    _ = k * F P * F (U ∩ P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right le (pos _ inter_subset_right).le

end
end ColoringDemote

open Finset ColoringDiff ColoringKernel ColoringRatio ColoringScale in
theorem coloring_profile_projection_demote_bound {m : ℕ} {q V F : SetFn m}
    {P : Finset (Fin m)} {i : Fin m} {M L : ℝ}
    (r : Regular q V) (ip : i ∉ P)
    (pos : ∀ R ⊆ P, 0 < F R)
    (sup : ∀ R ⊆ P, ∀ x ∈ R,
      F R + (∑ A : Finset (Fin m), if x ∈ A ∧ 2 ≤ A.card ∧ i ∉ A ∧ A ∩ P ⊆ R then
        q A * F (R \ A) else 0) ≤ V {x} * F (R.erase x))
    (cap : ∀ U, P ⊆ U → i ∉ U → V U ≤ M)
    (anchor : (∑ A : Finset (Fin m), if i ∈ A ∧ 2 ≤ A.card then q A * F (P \ A) else 0)
      ≤ L * F P) :
    (∀ U : Finset (Fin m), i ∉ U → V U * F P ≤ M * F (U ∩ P)) ∧
    V {i} * V (univ.erase i) - V univ ≤ M * L := by
  have all := ColoringDemote.bound r ip pos sup cap
  refine ⟨all,?_⟩
  have mp := (r.pos P (missing ip)).le.trans (cap P Subset.rfl ip)
  apply le_of_mul_le_mul_right _ (pos P Subset.rfl)
  rw [← loss_sum r (mem_univ i), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left anchor mp)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun A _ => ?_
  by_cases ia : i ∈ A
  · by_cases h : 2 ≤ A.card
    · have ne : A ≠ {i} := by rintro rfl; simp at h
      rw [if_pos ia,loss,if_pos ⟨subset_univ _,h⟩,if_pos ⟨ia,h⟩,mul_assoc,mul_left_comm M]
      apply mul_le_mul_of_nonneg_left _ (r.nonneg A i ia ne)
      have e := all (univ \ A) fun t => (mem_sdiff.mp t).2 ia
      rw [show (univ \ A) ∩ P = (P \ A) by ext j; simp; tauto] at e
      exact e
    simp [loss,h]
  simp [ia]
