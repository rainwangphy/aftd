import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfGainOrder
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstThresholdObstruction

/-!
# mixed_manna_first_peak_bound

Topic: fair_division   Node: c6943a1a370d

Provenance: helper lemma. IN-3657, OP-13. First-test condition for mixed_manna_gain_selection after sign reduction. Compare arXiv:1807.10684 Theorem 2, arXiv:2607.17811 Theorem 4.3, and the unrestricted obstruction in mixed_manna_unrestricted_gain_obstruction. Experiments 96286, 96296, 96316, 96317, 96319.

Suppose three additive real agents have weakly common signs, no simultaneous nonnegative allocation, and a nonempty family of unfair efficient assignments blocking every first utility threshold. For each agent there exists an efficient assignment attaining that agent’s absolute maximum utility and giving each of the three agents strictly more than half the sum of all negative signed item values in its own row.
-/

namespace MannaFirst
open MannaBoundary MannaSplit MannaGain MixedManna Finset
variable {m : ℕ} {v : Fin 3 → Fin m → ℝ} {S : Finset (Assignment m)}
  {i j k : Fin 3} {A B : Assignment m} {L : Fin 3 → ℝ}

lemma rank (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (f : fails v A i j) (a : L i ≤ Utility v A i) (g : fails v B k i)
    (stop : ∀ C, Utility v B k < Utility v C k → Utility v B j ≤ Utility v C j →
      Utility v C i ≤ L i) : value v A j k < Utility v B j := by
  let W := Equiv.swap j k ∘ A
  have wi : allocation_bundle W i = allocation_bundle A i := by
    simpa only [Equiv.swap_apply_of_ne_of_ne ij ki.symm] using
      bundle_relabel (Equiv.swap j k) A i
  have wk : allocation_bundle W k = allocation_bundle A j := by
    simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap j k) A j
  have wj : allocation_bundle W j = allocation_bundle A k := by
    simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap j k) A k
  have w : fails v W i k := by simpa only [fails,value,wi,wk] using f
  obtain ⟨C,hk,hi,hj⟩ := MannaCycle.crossing v hs k i j ki ij jk B W g w
  by_contra! no
  have u : own v j B ≤ own v j W := by simpa only [own,value,wj,Utility] using no
  rw [min_eq_left u] at hj
  have e : own v i W = Utility v A i := by simp only [own,Utility,value,wi]
  rw [e] at hi
  exact (a.trans_lt hi).not_ge (stop C hk hj)

lemma two_low (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (f : fails v A i j) (n : L j < 0)
    (stop : ∀ C, Utility v A i < Utility v C i → Utility v A k ≤ Utility v C k →
      Utility v C j ≤ L j) :
    value v A j i + Utility v A j ≤ 2 * L j := by
  have neg : Utility v A i < 0 :=
    lt_of_lt_of_le f.1 (le_of_not_gt fun h => n.not_ge (merge ij jk ki h stop))
  obtain ⟨x,hx,dx⟩ : ∃ x ∈ allocation_bundle A i, v i x < 0 := by
    by_contra! no
    exact neg.not_ge (sum_nonneg no)
  have xi : A x = i := (mem_filter.mp hx).2
  have b := f.2 x (mem_union_left _ hx)
  rw [erase_value,erase_value,xi,if_pos rfl,if_neg ij,sub_zero] at b
  have d : {x} ⊆ allocation_bundle A i := singleton_subset_iff.mpr hx
  obtain ⟨C,cj,ci,ck⟩ := transfer v A j i ij.symm {x} d
  rw [sum_singleton] at cj ci
  have le₁ : value v A j j + v j x ≤ L j := by
    rw [← cj]
    exact stop C (by change value v A i i < value v C i i; rw [ci]; linarith) (ck k jk.symm ki).ge
  let D : Assignment m := fun t => if t = x then i else Equiv.swap i j (A t)
  have di : allocation_bundle D i = insert x (allocation_bundle A j) := by
    ext t
    by_cases z : t = x <;> simp [D,allocation_bundle,z,Equiv.swap_apply_eq_iff]
  have dj : allocation_bundle D j = (allocation_bundle A i).erase x := by
    ext t
    by_cases z : t = x <;> simp [D,allocation_bundle,z,ij,Equiv.swap_apply_eq_iff]
  have dk : allocation_bundle D k = allocation_bundle A k := by
    ext t
    by_cases z : t = x <;>
      simp [D,allocation_bundle,z,xi,ki.symm,Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_of_ne_of_ne ki jk.symm]
  have le₂ : Utility v D j ≤ L j := by
    apply stop D
    · have xj : x ∉ allocation_bundle A j := by simp [allocation_bundle,xi,ij]
      change value v A i i < ∑ t ∈ allocation_bundle D i, v i t
      rw [di,sum_insert xj]
      change value v A i i < v i x + value v A i j
      linarith only [b]
    · simp only [Utility,value,dk,le_refl]
  change (∑ t ∈ allocation_bundle D j, v j t) ≤ L j at le₂
  rw [dj,erase_value,xi,if_pos rfl] at le₂
  change value v A j i + value v A j j ≤ 2 * L j
  linarith only [le₁,le₂]

lemma total (v : Fin 3 → Fin m → ℝ) (A : Assignment m)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∑ t, v j t = value v A j i + Utility v A j + value v A j k := by
  simp only [Utility,value,allocation_bundle,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have h : A t = i ∨ A t = j ∨ A t = k := by omega
  rcases h with e|e|e <;> simp [e,ij,jk,ki,ij.symm,jk.symm,ki.symm]

lemma cost_floor (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : low v S L i j k) (z : low v S L k i j) (n : L j < 0) :
    (∑ t, min (v j t) 0) < 2 * L j := by
  obtain ⟨A,_,_,f,_,a,h⟩ := x
  obtain ⟨B,_,_,g,_,_,u⟩ := z
  have p := rank hs ij jk ki f (a i) g u
  have q := two_low ij jk ki f n h
  have w : ∑ t, min (v j t) 0 ≤ (∑ t, v j t) - Utility v B j := by
    simp only [Utility,value,allocation_bundle,sum_filter,← sum_sub_distrib]
    refine sum_le_sum fun t _ => ?_
    split
    · simpa only [sub_self] using min_le_right (v j t) (0 : ℝ)
    simpa only [sub_zero] using min_le_left (v j t) (0 : ℝ)
  rw [total v A ij jk ki] at w
  linarith only [p,q,w]
end MannaFirst
open MannaFirst MannaGain MannaSplit MixedManna Finset

theorem mixed_manna_first_peak_bound {m : ℕ} (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (nn : ¬ ∃ D, ∀ r, 0 ≤ Utility v D r)
    (S : Finset (Assignment m)) (ne : S.Nonempty) (s : ∀ A ∈ S, bad v A)
    (closed : ¬ opening v S) (r : Fin 3) :
    ∃ D, efficient v D ∧ (∀ B, Utility v B r ≤ Utility v D r) ∧
      ∀ q, (∑ t, min (v q t) 0) < 2 * Utility v D q := by
  obtain ⟨L,i,j,k,ij,jk,ki,_,x,y,z,n,h⟩ :=
    mixed_manna_first_threshold_obstruction v hs nn S ne s closed
  obtain ⟨D,e,d,b⟩ := h r
  refine ⟨D,e,b,fun q => ?_⟩
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (d q) (by norm_num : (0 : ℝ) ≤ 2))
  rcases show q = i ∨ q = j ∨ q = k by omega with rfl|rfl|rfl
  · exact cost_floor hs ki ij jk z y (n _)
  · exact cost_floor hs ij jk ki x z (n _)
  exact cost_floor hs jk ki ij y x (n _)
