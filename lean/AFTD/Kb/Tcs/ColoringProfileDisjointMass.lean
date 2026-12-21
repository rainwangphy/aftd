import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileWeightedDerivative
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace

/-!
# coloring_profile_disjoint_mass

Topic: information   Node: ad7a25ab182f

Provenance: helper lemma. Disjoint signatures and the independence polynomial toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

On a finite subset L of Fin q with symmetric reflexive neighborhoods N and nonnegative weights p on L, suppose V(∅,s)=1 and V(T ∪ {x},s)=V(T,s)−s p(x) V(T outside N(x),s) for T ⊆ L and x ∈ L outside T, at all real s. Write D(x) for the sum of p on L outside N(x), and φ(d)=(1−exp(−d))/d for d ≠ 0 with φ(0)=1. If the sum of p(x)φ(D(x)) over L is strictly less than 1 then V(L,1)>0.
-/

namespace ColoringMass
open Finset

variable {q : ℕ} {L : Finset (Fin q)} {N : Fin q → Finset (Fin q)}
    {p : Fin q → ℝ} {V : Finset (Fin q) → ℝ → ℝ}

lemma shrinking
    (hp : ∀ x ∈ L, 0 ≤ p x)
    (recV : ∀ T ⊆ L, ∀ x ∈ L, x ∉ T → ∀ s : ℝ,
        V (insert x T) s = V T s - s * p x * V (T \ N x) s)
    {s : ℝ} (hs : 0 ≤ s) (hn : ∀ T ⊆ L, 0 ≤ V T s)
    {A B : Finset (Fin q)} (hA : A ⊆ L) (hB : B ⊆ A) :
    V A s ≤ V B s := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases (A \ B).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) hB]
    obtain ⟨hxa,hxb⟩ := mem_sdiff.mp hx
    have hlt := erase_ssubset hxa
    have hu := recV _ (hlt.1.trans hA) x (hA hxa) (notMem_erase _ _) s
    rw [insert_erase hxa] at hu
    rw [hu]
    refine le_trans (sub_le_self _ (mul_nonneg (mul_nonneg hs (hp _ (hA hxa)))
      (hn _ (sdiff_subset.trans (hlt.1.trans hA))))) (ih _ hlt (hlt.1.trans hA) ?_)
    exact fun y hy => mem_erase.mpr ⟨by rintro rfl; contradiction,hB hy⟩

lemma upper
    (hp : ∀ x ∈ L, 0 ≤ p x) (hem : ∀ s, V ∅ s = 1)
    (recV : ∀ T ⊆ L, ∀ x ∈ L, x ∉ T → ∀ s : ℝ,
        V (insert x T) s = V T s - s * p x * V (T \ N x) s)
    {s : ℝ} (hs : 0 ≤ s) (hn : ∀ T ⊆ L, 0 ≤ V T s)
    (A : Finset (Fin q)) (ha : A ⊆ L) :
    V A s ≤ Real.exp (-(∑ x ∈ A, p x)*s) := by
  induction A using Finset.induction_on with
  | empty => simp [hem]
  | @insert x A hx ih =>
    have hA := (subset_insert x A).trans ha
    have hxL := ha (mem_insert_self x A)
    rw [recV A hA x hxL hx,sum_insert hx,neg_add,add_mul,Real.exp_add]
    have h1 := shrinking hp recV hs hn hA (show A \ N x ⊆ A from sdiff_subset)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hs (hp x hxL))
    have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-p x*s)) (hn A hA)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hA) (Real.exp_pos _).le)
    linarith only [h2,h3]

lemma first_zero
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hr : ∀ x, x ∈ N x)
    (hp : ∀ x ∈ L, 0 ≤ p x) (hem : ∀ s, V ∅ s = 1)
    (recV : ∀ T ⊆ L, ∀ x ∈ L, x ∉ T → ∀ s : ℝ,
        V (insert x T) s = V T s - s * p x * V (T \ N x) s)
    (hbad : V L 1 ≤ 0) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, V L a = 0 ∧ ∀ s ∈ Set.Icc (0 : ℝ) a, ∀ T ⊆ L, 0 ≤ V T s := by
  have hv0 (T) (ht : T ⊆ L) : V T 0 = 1 := by
    induction T using Finset.induction_on with
    | empty => exact hem _
    | @insert x T hx ih =>
      have hu := (subset_insert x T).trans ht
      rw [recV T hu x (ht (mem_insert_self ..)) hx,ih hu]; ring
  have hne : L.powerset.Nonempty := ⟨L,mem_powerset.mpr (Subset.refl _)⟩
  let f := fun s : ℝ => L.powerset.inf' hne (fun T => V T s)
  have hc : Continuous f := Continuous.finset_inf'_apply (f := V) hne
    (fun T ht => continuous_iff_continuousAt.mpr (fun s =>
      (coloring_profile_weighted_derivative hs hr hem recV T (mem_powerset.mp ht) s).continuousAt))
  have h0 : f 0 = 1 := by
    obtain ⟨T,ht,he⟩ := exists_mem_eq_inf' hne (fun T => V T 0)
    exact he.trans (hv0 T (mem_powerset.mp ht))
  have h1 : f 1 ≤ 0 := (inf'_le (fun T => V T 1)
    (mem_powerset.mpr (Subset.refl L))).trans hbad
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h1,by linarith⟩)
  have hcp : IsCompact (Set.Icc (0 : ℝ) 1 ∩ {s | f s = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨b,hb,hmin⟩ := hcp.exists_isLeast ⟨a,ha,he⟩
  have hbn : f b = 0 := hb.2
  have hn (s) (hs' : s ∈ Set.Icc (0 : ℝ) b) (T) (ht : T ⊆ L) : 0 ≤ V T s := by
    refine le_trans ?_ (inf'_le (fun U => V U s) (mem_powerset.mpr ht))
    change 0 ≤ f s
    by_contra! hh
    obtain ⟨d,hd,hed⟩ := intermediate_value_Icc' hs'.1 hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f s) (f 0) from ⟨hh.le,by linarith⟩)
    have hbd : b ≤ d := hmin ⟨⟨hd.1,hd.2.trans (hs'.2.trans hb.1.2)⟩,hed⟩
    exact hh.ne (by rw [le_antisymm (hs'.2.trans hbd) hd.2,hed])
  have hn' := hn b ⟨hb.1.1,le_rfl⟩
  obtain ⟨T,ht,heq⟩ := exists_mem_eq_inf' hne (fun T => V T b)
  have hTb : V T b = 0 := heq.symm.trans hbn
  exact ⟨b,hb.1,le_antisymm ((shrinking hp recV hb.1.1 hn' (Subset.refl L)
    (mem_powerset.mp ht)).trans_eq hTb) (hn' L (Subset.refl _)),hn⟩

end ColoringMass

namespace ColoringMass
noncomputable def phi (d s : ℝ) := if d = 0 then s else (1-Real.exp (-d*s))/d

lemma dphi (d s : ℝ) : HasDerivAt (phi d) (Real.exp (-d*s)) s := by
  by_cases hd : d = 0
  · subst d
    rw [show phi 0 = fun x => x by ext; simp [phi]]
    simpa using hasDerivAt_id' s
  have he : phi d = fun t => (1-Real.exp (-d*t))/d := by ext; simp [phi,hd]
  rw [he]
  have h := (((hasDerivAt_id' s).const_mul (-d)).exp.const_sub (1 : ℝ)).div_const d
  convert! h using 1
  field_simp

lemma phi_mono (d : ℝ) : Monotone (phi d) :=
  monotone_of_deriv_nonneg (fun s => (dphi d s).differentiableAt)
    (fun s => by rw [(dphi d s).deriv]; exact (Real.exp_pos _).le)

end ColoringMass

open Finset in
theorem coloring_profile_disjoint_mass {q : ℕ}
    {L : Finset (Fin q)} {N : Fin q → Finset (Fin q)} {p : Fin q → ℝ}
    {V : Finset (Fin q) → ℝ → ℝ}
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hr : ∀ x, x ∈ N x)
    (hp : ∀ x ∈ L, 0 ≤ p x) (hem : ∀ s, V ∅ s = 1)
    (recV : ∀ T ⊆ L, ∀ x ∈ L, x ∉ T → ∀ s : ℝ,
        V (insert x T) s = V T s - s * p x * V (T \ N x) s)
    (hcost : (∑ x ∈ L, p x *
      (let d := ∑ y ∈ L \ N x, p y
       if d = 0 then 1 else (1-Real.exp (-d))/d)) < 1) :
    0 < V L 1 := by
  by_contra! hbad
  obtain ⟨a,ha,hzero,hpos⟩ := ColoringMass.first_zero hs hr hp hem recV hbad
  let D (x) := ∑ y ∈ L \ N x, p y
  let f (s : ℝ) := V L s + ∑ x ∈ L, p x * ColoringMass.phi (D x) s
  have hf (s : ℝ) : HasDerivAt f
      ((-(∑ x ∈ L, p x * V (L \ N x) s)) + ∑ x ∈ L, p x * Real.exp (-(D x)*s)) s := by
    exact (coloring_profile_weighted_derivative hs hr hem recV L (Subset.refl _) s).add
      (HasDerivAt.fun_sum (A := fun x s => p x * ColoringMass.phi (D x) s)
        (fun x _ => (ColoringMass.dphi (D x) s).const_mul (p x)))
  have hdiff : Differentiable ℝ f := fun s => (hf s).differentiableAt
  have hm : MonotoneOn f (Set.Icc (0 : ℝ) a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro s hs'
    have hsa : s ∈ Set.Icc (0 : ℝ) a := interior_subset hs'
    rw [(hf s).deriv,neg_add_eq_sub,sub_nonneg]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (ColoringMass.upper hp hem recV hsa.1 (hpos s hsa) _ sdiff_subset) (hp x hx)
  have hv0 (T) (ht : T ⊆ L) : V T 0 = 1 := by
    induction T using Finset.induction_on with
    | empty => exact hem _
    | @insert x T hx ih =>
      have hu := (subset_insert x T).trans ht
      rw [recV T hu x (ht (mem_insert_self ..)) hx,ih hu]; ring
  have hstart : f 0 = 1 := by
    have he (d : ℝ) : ColoringMass.phi d 0 = 0 := by simp [ColoringMass.phi]
    simp [f,hv0 L (Subset.refl _),he]
  have hend : f a < 1 := by
    unfold f
    rw [hzero,zero_add]
    refine lt_of_le_of_lt (sum_le_sum (g := fun x => p x * ColoringMass.phi (D x) 1)
      (fun x hx => mul_le_mul_of_nonneg_left (ColoringMass.phi_mono _ ha.2) (hp _ hx))) ?_
    simpa only [D,ColoringMass.phi,mul_one] using hcost
  exact hend.not_ge (hstart ▸ hm ⟨le_rfl,ha.1⟩ ⟨ha.1,le_rfl⟩ ha.1)
