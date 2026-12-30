import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionProductCut
import AFTD.Kb.Tcs.ColoringProfileProjectionQuadraticPrices
import AFTD.Kb.Tcs.ColoringProfileProjectionTest
import AFTD.Kb.Tcs.ColoringProfileProjectionMatching
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences

/-!
# coloring_profile_projection_local

Topic: information   Node: 41894048568b

Provenance: helper lemma. OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and ordered blocks. See the recurrence in arXiv:2612.27023 and the bounded-size Theorem 11 in arXiv:2612.29650. New argument recorded in state/campaigns/color3473/Pivot.md.

For m≥3 assume ColoringRatio.Regular q V, ColoringPivot.Contact y z, total product of y greater than z, every y_i<1, and E>0. Let f obey ColoringKernel.cuts z E k f. Require through q i ≤ 1−y_i+∏y at every position. Suppose both ColoringLocal.pairMin q V y and ColoringLocal.budgetMin q V y f E hold. These are one-sided local comparisons of the full matching value under reciprocal rescaling of two contact factors in both orders, and under decreasing all corrections by a small fraction t while decreasing one monomer by tE divided by the product of the other factors. Then V on the full set is nonnegative.
-/

namespace ColoringPivot
noncomputable section
open Finset ColoringKernel
variable {m : ℕ} {y y' : Fin m → ℝ} {z E a b : ℝ}
    {f : Family m → ℝ} {k : Finset (Fin m) → ℕ}

def value (f : Family m → ℝ) (P : Finset (Fin m) → ℝ) :=
  ∑ C : Family m, if C.Nonempty then f C * P (C.biUnion id) else 0

def minor (y : Fin m → ℝ) (U : Finset (Fin m)) := prodY y (univ \ U)

lemma strict_price (hm : 0 < m) (h : Contact y z) (strong : z < prodY y univ)
    (lt : ∀ i, y i < 1) (ep : 0 < E) (c : cuts z E k f)
    (eq : E ≤ value f (minor y)) :
    ∃ C, C.Nonempty ∧ 0 < f C ∧ C.biUnion id = univ := by
  obtain ⟨w,pos,one,p⟩ := coloring_profile_projection_pivot hm h
  have pp (i) : 0 < w i := by
    have d := p _ (singleton_nonempty i)
    rw [sum_singleton] at d
    have lo := strong.trans_le (prod_anti h (subset_univ (univ \ {i})))
    by_contra! bad
    linarith only [d,lo,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.small.le) bad]
  by_contra none
  have little (C) (ne : C.Nonempty) (v : 0 < f C) : (univ \ C.biUnion id).Nonempty := by
    by_contra e
    have g : univ \ C.biUnion id = ∅ := not_nonempty_iff_eq_empty.mp e
    exact none ⟨C,ne,v,Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp g)⟩
  have aux (C : Family m) (ne : C.Nonempty) (v : 0 < f C) :
      (∑ i ∈ C.biUnion id, w i) < 1 := by
    obtain ⟨i,hi⟩ := little C ne v
    have hsum : 0 < ∑ i ∈ univ \ C.biUnion id, w i :=
      sum_pos (fun t _ => pp t) ⟨i,hi⟩
    rw [← one,← sum_sdiff (subset_univ (C.biUnion id))]
    exact lt_add_of_pos_left _ hsum
  have few : ∀ C : Family m, C.Nonempty → 0 < f C → C.card = 1 := by
    intro D ne v
    let F (C : Family m) := if C.Nonempty then f C * minor y (C.biUnion id) else 0
    let G (C : Family m) := f C * ((∑ i ∈ C.biUnion id, w i) +
        (C.card:ℝ)*z*(1-∑ i ∈ C.biUnion id, w i))
    have step (C : Family m) (u : C.Nonempty) (a : 0 < f C) :
        F C ≤ G C ∧ (1 < C.card → F C < G C) := by
      let d := ∑ i ∈ C.biUnion id, w i
      have x : d < 1 := aux C u a
      have b : minor y (C.biUnion id) ≤ z+(1-z)*d := p _ (union_ne (c.2.1 _ a.ne') u)
      have t : 1 ≤ (C.card:ℝ) := by exact_mod_cast card_pos.mpr u
      dsimp only [F,G]
      rw [if_pos u]
      constructor
      · apply mul_le_mul_of_nonneg_left _ a.le
        have e := mul_nonneg (mul_nonneg (sub_nonneg.mpr t) h.pos.le) (sub_nonneg.mpr x.le)
        unfold d at *
        linarith only [b,e]
      intro cl
      have tt : 1 < (C.card:ℝ) := by exact_mod_cast cl
      apply mul_lt_mul_of_pos_left _ a
      have e := mul_pos (mul_pos (sub_pos.mpr tt) h.pos) (sub_pos.mpr x)
      unfold d at *
      linarith only [b,e]
    by_contra bad
    have st : ∑ C, F C < ∑ C, G C := by
      refine sum_lt_sum ?_ ⟨D,mem_univ _,(step D ne v).2 (by have := card_pos.mpr ne; omega)⟩
      intro C _
      by_cases cf : f C = 0
      · simp [F,G,cf]
      by_cases u : C.Nonempty
      · exact (step C u (lt_of_le_of_ne (c.1 C) (Ne.symm cf))).1
      simp [not_nonempty_iff_eq_empty.mp u,F,G]
    exact (not_lt_of_ge eq) (st.trans_le (wm h c pos one))
  have strict (C : Family m) (ne : C.Nonempty) (v : 0 < f C) : minor y (C.biUnion id) < 1 := by
    obtain ⟨i,hi⟩ := little C ne v
    have d := prod_anti h (singleton_subset_iff.mpr hi)
    apply lt_of_le_of_lt d
    simpa [prodY] using lt i
  have bound : (∑ C : Family m, if C.Nonempty then f C else 0) ≤ E := by
    apply le_trans _ (c.2.2 univ)
    refine sum_le_sum fun C _ => ?_
    by_cases cf : f C = 0
    · simp [cf]
    by_cases ne : C.Nonempty
    · simp [ne,few C ne (lt_of_le_of_ne (c.1 C) (Ne.symm cf))]
    simp [not_nonempty_iff_eq_empty.mp ne]
  have ex : ∃ C, C.Nonempty ∧ 0 < f C := by
    by_contra no
    have ev : value f (minor y) = 0 := by
      apply sum_eq_zero
      intro C _
      split
      next ne =>
        have zc : f C = 0 := le_antisymm (le_of_not_gt fun d => no ⟨C,ne,d⟩) (c.1 _)
        rw [zc,zero_mul]
      rfl
    exact (not_lt_of_ge eq) (ev.symm ▸ ep)
  obtain ⟨C,ne,v⟩ := ex
  have st : value f (minor y) < ∑ D : Family m, if D.Nonempty then f D else 0 := by
    apply sum_lt_sum
    · intro D _
      by_cases e : f D = 0
      · simp [e]
      split
      next n => exact mul_le_of_le_one_right (c.1 _) (strict D n
        (lt_of_le_of_ne (c.1 D) (Ne.symm e))).le
      exact le_rfl
    · exact ⟨C,mem_univ _,by simpa [ne] using mul_lt_of_lt_one_right v (strict C ne v)⟩
  exact (not_lt_of_ge eq) (st.trans_le bound)

lemma weighted {P : Finset (Fin m) → ℝ} (c : cuts z E k f)
    (upper : ∀ U : Finset (Fin m), U.Nonempty → P U ≤ a * minor y U + b * minor y' U) :
    value f P ≤ a * value f (minor y) + b * value f (minor y') ∧
    (value f P = a * value f (minor y) + b * value f (minor y') →
      ∀ U : Family m, U.Nonempty → 0 < f U → P (U.biUnion id) =
        a * minor y (U.biUnion id) + b * minor y' (U.biUnion id)) := by
  have hl : value f P ≤ ∑ C : Family m, if C.Nonempty then
      f C * (a * minor y (C.biUnion id) + b * minor y' (C.biUnion id)) else 0 := by
    refine sum_le_sum fun C _ => ?_
    by_cases e : f C = 0
    · simp [e]
    split
    next u => exact mul_le_mul_of_nonneg_left (upper _ (union_ne (c.2.1 _ e) u)) (c.1 _)
    exact le_rfl
  have eq : a * value f (minor y) + b * value f (minor y') = ∑ C : Family m,
      if C.Nonempty then f C * (a * minor y (C.biUnion id) + b * minor y' (C.biUnion id))
        else 0 := by
    simp only [value,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun C _ => ?_
    split <;> ring
  rw [eq]
  refine ⟨hl,fun h U ne a => ?_⟩
  by_contra bad
  have t := lt_of_le_of_ne (upper _ (union_ne (c.2.1 _ a.ne') ne)) bad
  apply (ne_of_lt _ h)
  apply sum_lt_sum
  · intro C _
    by_cases e : f C = 0
    · simp [e]
    split
    next u => exact mul_le_mul_of_nonneg_left (upper _ (union_ne (c.2.1 _ e) u)) (c.1 _)
    exact le_rfl
  exact ⟨U,mem_univ _,by simpa [ne] using mul_lt_mul_of_pos_left t a⟩

end
end ColoringPivot

open Finset ColoringKernel ColoringPivot in
theorem coloring_profile_projection_mixture {m : ℕ} {y u : Fin m → ℝ} {z E a b : ℝ}
    {f : Family m → ℝ} {k : Finset (Fin m) → ℕ}
    (hm : 0 < m) (h : ColoringPivot.Contact y z) (h' : ColoringPivot.Contact u z)
    (s : z < prodY y univ) (s' : z < prodY u univ)
    (l : ∀ i, y i < 1) (l' : ∀ i, u i < 1)
    (ep : 0 < E) (c : ColoringKernel.cuts z E k f)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (P : Finset (Fin m) → ℝ)
    (one : P univ = 1)
    (upper : ∀ A : Finset (Fin m), A.Nonempty →
      P A ≤ a * minor y A + b * minor u A)
    (stationary : (a+b)*E ≤ ColoringPivot.value f P) :
    a+b = 1 := by
  have cy : ColoringPivot.value f (minor y) ≤ E :=
    coloring_profile_projection_product_cut hm h c
  have cu : ColoringPivot.value f (minor u) ≤ E :=
    coloring_profile_projection_product_cut hm h' c
  obtain ⟨le,e⟩ := ColoringPivot.weighted c upper
  have low : 1 ≤ a + b := by
    have t := upper univ ⟨⟨0,hm⟩,mem_univ _⟩
    simpa [one,minor,prodY] using t
  have n1 := mul_le_mul_of_nonneg_left cy pa
  have n2 := mul_le_mul_of_nonneg_left cu pb
  have eq := e (le_antisymm le (by linarith only [stationary,n1,n2]))
  have active : ∃ C, C.Nonempty ∧ 0 < f C ∧ C.biUnion id = univ := by
    rcases pa.eq_or_lt with p|p
    · have g : 0 < b := by linarith only [p,low]
      apply ColoringPivot.strict_price hm h' s' l' ep c
      apply le_of_mul_le_mul_left _ g
      linarith only [stationary,le,n1]
    apply ColoringPivot.strict_price hm h s l ep c
    apply le_of_mul_le_mul_left _ p
    linarith only [stationary,le,n2]
  obtain ⟨C,ne,v,full⟩ := active
  have q := eq C ne v
  simpa [full,one,minor,prodY] using q.symm




namespace ColoringRatio
noncomputable section
open Finset ColoringDiff ColoringKernel
variable {m : ℕ} {q V : SetFn m} {S T A U : Finset (Fin m)} {i : Fin m}

structure Regular (q V : SetFn m) : Prop where
  rule : matching q V
  pos : ∀ T, T ⊂ univ → 0 < V T
  nonneg : ∀ U, ∀ i ∈ U, U ≠ {i} → 0 ≤ q U

lemma proper (s : S ⊆ T) (t : T ⊂ univ) : S ⊂ univ :=
  ⟨subset_univ _,fun b => t.2 (b.trans s)⟩

lemma missing (hi : i ∉ T) : T ⊂ univ :=
  ⟨subset_univ _,fun e => hi (e (mem_univ _))⟩

lemma chain_mul {a b c d e f : ℝ} (h : a * b ≤ c * d) (g : d * e ≤ b * f)
    (bp : 0 < b) (cp : 0 ≤ c) (ep : 0 ≤ e) : a * e ≤ c * f := by
  apply le_of_mul_le_mul_left _ bp
  linarith only [mul_le_mul_of_nonneg_right h ep, mul_le_mul_of_nonneg_left g cp]

lemma eraseminus (u : i ∈ U) (T : Finset (Fin m)) :
    T.erase i \ U.erase i = T \ U := by
  ext j
  by_cases e : j = i
  · subst j; simp [u]
  simp [e]

lemma erase_one (h : Regular q V) (st : S ⊆ T) (p : T ⊂ univ) (hi : i ∈ S)
    (ih : ∀ R ⊆ T.erase i, ∀ B ⊆ R,
      V (T.erase i) * V (R \ B) ≤ V R * V (T.erase i \ B)) :
    V T * V (S.erase i) ≤ V S * V (T.erase i) := by
  have it := st hi
  have small : S.powerset ⊆ T.powerset := fun _ a =>
    mem_powerset.mpr ((mem_powerset.mp a).trans st)
  have expand : (∑ U ∈ S.powerset, if i ∈ U then q U * V (S \ U) else 0) * V (T.erase i) ≤
      (∑ U ∈ T.powerset, if i ∈ U then q U * V (T \ U) else 0) * V (S.erase i) := by
    rw [sum_mul,sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg small ?_)
    · refine sum_le_sum fun U us => ?_
      by_cases u : i ∈ U
      · rw [if_pos u,if_pos u,mul_assoc,mul_assoc]
        by_cases e : U = {i}
        · subst U
          rw [sdiff_singleton_eq_erase,sdiff_singleton_eq_erase,mul_comm (V (S.erase i))]
        apply mul_le_mul_of_nonneg_left _ (h.nonneg _ i u e)
        have hh := ih _ (erase_subset_erase i st) _ (erase_subset_erase i (mem_powerset.mp us))
        rw [eraseminus u,eraseminus u] at hh
        simpa only [mul_comm] using hh
      simp [u]
    intro U _ us
    split
    next u =>
      have e : U ≠ {i} := by
        rintro rfl
        exact us (mem_powerset.mpr (singleton_subset_iff.mpr hi))
      exact mul_nonneg (mul_nonneg (h.nonneg _ i u e) (h.pos _ (proper sdiff_subset p)).le)
        (h.pos _ (proper ((erase_subset ..).trans st) p)).le
    simp
  rw [h.rule.2 T i it,h.rule.2 S i hi]
  linarith only [expand]

lemma erase_many (h : Regular q V) (p : T ⊂ univ) (st : S ⊆ T) (u : A ⊆ S) :
    V T * V (S \ A) ≤ V S * V (T \ A) := by
  induction T using Finset.strongInductionOn generalizing S A with
  | _ T ih =>
    rcases A.eq_empty_or_nonempty with e|⟨i,ia⟩
    · simp [e,mul_comm]
    have it := st (u ia)
    have pr := proper (erase_subset i T) p
    have ind {R B : Finset (Fin m)} (a : R ⊆ T.erase i) (b : B ⊆ R) := ih _ (erase_ssubset it) pr a b
    have first := erase_one h st p (u ia) (fun _ a _ b => ind a b)
    have last := ind (erase_subset_erase i st) (erase_subset_erase i u)
    rw [eraseminus ia,eraseminus ia] at last
    exact chain_mul first last (h.pos _ (proper ((erase_subset ..).trans st) p))
      (h.pos _ (proper st p)).le (h.pos _ (proper (sdiff_subset.trans st) p)).le

lemma first_ratio (h : Regular q V) (st : S ⊆ T) (p : T ⊂ univ) (hi : i ∈ S) :
    V T * V (S.erase i) ≤ V S * V (T.erase i) := by
  simpa only [sdiff_singleton_eq_erase] using
    erase_many h p st (singleton_subset_iff.mpr hi)

lemma mono1 (h : Regular q V) (i : Fin m) : V {i} = 1 - q {i} := by
  rw [h.rule.2 _ i (mem_singleton_self i)]
  rw [show ({i} : Finset (Fin m)).powerset = {∅,{i}} by
    ext S; simp [subset_singleton_iff]]
  simp [h.rule.1]

lemma mono2 (h : Regular q V) {i j : Fin m} (d : i ≠ j) (p : ({i,j} : Finset (Fin m)) ⊂ univ) :
    V {i,j} ≤ V {i} * V {j} := by
  have hi := first_ratio h (singleton_subset_iff.mpr (mem_insert_self i {j})) p
    (mem_singleton_self i)
  simpa [d,d.symm,h.rule.1] using hi

lemma lower (h : Regular q V) (i : Fin m)
    (bd : ∀ U : Finset (Fin m), U ⊂ univ → V U ≤ 1) :
    V {i} * V (univ.erase i) - (through q i - q {i}) ≤ V univ := by
  have c : ∑ U : Finset (Fin m), (if i ∈ U then q U * V (univ \ U) else 0) ≤
      through q i + q {i} * (V (univ.erase i) - 1) := by
    unfold through
    rw [← sum_erase_add _ _ (mem_univ ({i} : Finset (Fin m))),
        ← sum_erase_add univ (fun U => if i ∈ U then q U else 0) (mem_univ {i})]
    simp only [mem_singleton, if_true,sdiff_singleton_eq_erase]
    have sm : ∑ U ∈ univ.erase {i}, (if i ∈ U then q U * V (univ \ U) else 0) ≤
        ∑ U ∈ univ.erase {i}, if i ∈ U then q U else 0 := by
      refine sum_le_sum fun U u => ?_
      split
      next k =>
        exact mul_le_of_le_one_right (h.nonneg _ i k (mem_erase.mp u).1)
          (bd _ (missing fun e => (mem_sdiff.mp e).2 k))
      exact le_rfl
    linarith only [sm]
  rw [h.rule.2 univ i (mem_univ _),mono1 h i]
  rw [show (univ : Finset (Fin m)).powerset = univ by ext A; simp]
  linarith only [c]

end
end ColoringRatio







namespace ColoringPivot
noncomputable section
open ColoringDiff Finset ColoringKernel ColoringRatio
variable {m : ℕ} {q V : SetFn m} {S T A U : Finset (Fin m)} {i j : Fin m}
    {a b z : ℝ} {y u : Fin m → ℝ}

def mix (a b : ℝ) (y u : Fin m → ℝ) (T : Finset (Fin m)) := a * prodY y T + b * prodY u T

structure Test (q V : SetFn m) (a b z : ℝ) (y u : Fin m → ℝ) : Prop where
  reg : Regular q V
  lo : ColoringPivot.Contact y z
  hi : ColoringPivot.Contact u z
  asc : ∀ i, y i ≤ u i
  pa : 0 ≤ a
  pb : 0 ≤ b
  grad : ∀ j, V (univ.erase j) = mix a b y u (univ.erase j)
  second : ∀ j i, i ≠ j →
    V ((univ.erase j).erase i) ≤ mix a b y u ((univ.erase j).erase i)

lemma prod_pos (h : ColoringPivot.Contact y z) (S : Finset (Fin m)) : 0 < prodY y S :=
  Finset.prod_pos fun i _ => h.pos.trans_le (h.low i)

lemma factor (h : S ⊆ T) (y : Fin m → ℝ) :
    prodY y T = prodY y S * prodY y (T \ S) := by
  have d : Disjoint S (T \ S) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  rw [prodY,prodY,prodY,← prod_union d,union_sdiff_of_subset h]

lemma mix_comp (r : Test q V a b z y u) (st : S ⊆ T) (hi : i ∈ S) :
    mix a b y u S * mix a b y u (T.erase i) ≤
      mix a b y u T * mix a b y u (S.erase i) := by
  have s := erase_subset_erase i st
  let C := T.erase i \ S.erase i
  have larger : prodY y C ≤ prodY u C :=
    prod_le_prod (fun l _ => (r.lo.pos.trans_le (r.lo.low l)).le) (fun l _ => r.asc l)
  have g := mul_nonneg (mul_nonneg (mul_nonneg r.pa r.pb)
    (mul_nonneg (prod_nn r.lo (S.erase i)) (prod_nn r.hi (S.erase i))))
    (mul_nonneg (sub_nonneg.mpr (r.asc i)) (sub_nonneg.mpr larger))
  have e (x : Fin m → ℝ) (A : Finset (Fin m)) (p : i ∈ A) :
      prodY x A = x i * prodY x (A.erase i) := by
    rw [← prod_ins (notMem_erase i A),insert_erase p]
  unfold mix
  rw [e y S hi,e u S hi,e y T (st hi),e u T (st hi),factor s y,factor s u]
  unfold C at g
  linarith only [g]

lemma ratio_step (r : Test q V a b z y u) (p : S ⊂ univ) (hi : i ∈ S) :
    V (S.erase i) * mix a b y u S ≤ V S * mix a b y u (S.erase i) := by
  obtain ⟨j,_,jS⟩ := exists_of_ssubset p
  let T : Finset (Fin m) := univ.erase j
  have st : S ⊆ T := fun i hi => mem_erase.mpr ⟨ne_of_mem_of_not_mem hi jS,mem_univ _⟩
  have pr : T ⊂ univ := missing (notMem_erase j univ)
  have pos := r.reg.pos T pr
  have n : 0 ≤ mix a b y u S := add_nonneg (mul_nonneg r.pa (prod_nn r.lo _))
    (mul_nonneg r.pb (prod_nn r.hi _))
  have c := first_ratio r.reg st pr hi
  have d : V (T.erase i) ≤ mix a b y u (T.erase i) :=
    r.second j i (ne_of_mem_of_not_mem hi jS)
  have e : mix a b y u S * V (T.erase i) ≤ V T * mix a b y u (S.erase i) :=
    calc
      _ ≤ mix a b y u S * mix a b y u (T.erase i) := mul_le_mul_of_nonneg_left d n
      _ ≤ _ := by rw [show V T = _ from r.grad j]; exact mix_comp r st hi
  apply le_of_mul_le_mul_left _ pos
  linarith only [mul_le_mul_of_nonneg_right c n,mul_le_mul_of_nonneg_left e (r.reg.pos S p).le]

lemma compare_mix (r : Test q V a b z y u) (p : T ⊂ univ) (st : S ⊆ T) :
    V S * mix a b y u T ≤ V T * mix a b y u S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T ⊆ S
    · rw [Subset.antisymm st e]
    obtain ⟨i,it,ii⟩ := exists_of_ssubset (show S ⊂ T from ⟨st,e⟩)
    have sub : S ⊆ T.erase i := fun j hj => mem_erase.mpr ⟨ne_of_mem_of_not_mem hj ii,st hj⟩
    have pr := proper (erase_subset i T) p
    have c := ih _ (erase_ssubset it) pr sub
    have d := ratio_step r p it
    apply le_of_mul_le_mul_left _ (r.reg.pos _ pr)
    linarith only [mul_le_mul_of_nonneg_left d (r.reg.pos S (proper st p)).le,
      mul_le_mul_of_nonneg_left c (r.reg.pos T p).le]

lemma below_mix (r : Test q V a b z y u) (p : S ⊂ univ) : V S ≤ mix a b y u S := by
  obtain ⟨j,_,jS⟩ := exists_of_ssubset p
  have s : S ⊆ univ.erase j := fun i h => mem_erase.mpr ⟨ne_of_mem_of_not_mem h jS,mem_univ _⟩
  have pr : univ.erase j ⊂ univ := missing (notMem_erase j univ)
  have c := compare_mix r pr s
  rw [← r.grad j,mul_comm (V S)] at c
  exact le_of_mul_le_mul_left c (r.reg.pos _ pr)

lemma eq_mix (r : Test q V a b z y u) (one : a+b = 1) (p : S ⊂ univ) :
    V S = mix a b y u S := by
  refine le_antisymm (below_mix r p) ?_
  have b := compare_mix r p (empty_subset S)
  simpa [r.reg.rule.1,mix,prodY,one] using b

lemma singleton_mix (c : Test q V a b z y u) (one : a+b = 1) (p : ({i} : Finset (Fin m)) ⊂ univ) :
    V {i} = a * y i + b * u i := by
  rw [eq_mix c one p]
  simp [mix,prodY]

lemma single_side (r : Test q V a b z y u) (hm : 3 ≤ m)
    (one : a+b = 1) (strict : ∀ i, y i < u i) : a = 0 ∨ b = 0 := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let l : Fin m := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j,Fin.ext_iff]
  have li : l ≠ i := by simp [l,i,Fin.ext_iff]
  have lj : l ≠ j := by simp [l,j,Fin.ext_iff]
  have p : ({i,j} : Finset (Fin m)) ⊂ univ := missing (i := l) (by simp [li,lj])
  have e := mono2 r.reg ij p
  rw [eq_mix r one p,singleton_mix r one (missing (i := l) (by simp [li])),
      singleton_mix r one (missing (i := l) (by simp [lj]))] at e
  simp only [mix,prodY,prod_insert (show i ∉ ({j} : Finset (Fin m)) by simp [ij]),
    prod_singleton] at e
  by_contra! bad
  have g := mul_pos (mul_pos (lt_of_le_of_ne r.pa (Ne.symm bad.1))
    (lt_of_le_of_ne r.pb (Ne.symm bad.2)))
    (mul_pos (sub_pos.mpr (strict i)) (sub_pos.mpr (strict j)))
  linarith only [e,g,congrArg (fun t => t * (a*y i*y j + b*u i*u j)) one]

lemma pure_bound {x : Fin m → ℝ} (h : Regular q V) (c : ColoringPivot.Contact x z)
    (p : ∀ S, S ⊂ univ → V S = prodY x S)
    (g : ∀ i, through q i ≤ 1 - x i + prodY x univ) (hm : 3 ≤ m) : 0 ≤ V univ := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ji : j ≠ i := by simp [i,j,Fin.ext_iff]
  have l := lower h i (fun S e => (p S e).le.trans (prod_le c _))
  have e : V {i} = x i := by
    rw [p _ (missing (i := j) (by simp [ji]))]
    simp [prodY]
  have f := mono1 h i
  have d : prodY x univ = x i * prodY x (univ.erase i) := by
    rw [← prod_ins (notMem_erase i univ),insert_erase (mem_univ _)]
  rw [e,p _ (missing (notMem_erase i univ)),← d] at l
  linarith only [e,f,l,g i]

end
end ColoringPivot

open ColoringDiff ColoringPivot ColoringRatio ColoringKernel Finset in
theorem coloring_profile_projection_interior {m : ℕ} {q V : SetFn m}
    {y u : Fin m → ℝ} {a b z E : ℝ}
    {k : Finset (Fin m) → ℕ} {f : Family m → ℝ}
    (hm : 3 ≤ m) (r : ColoringPivot.Test q V a b z y u)
    (alt : y = u ∨ ∀ i, y i < u i)
    (cy : z < prodY y univ) (cu : z < prodY u univ)
    (lt : ∀ i, u i < 1) (ep : 0 < E) (cut : ColoringKernel.cuts z E k f)
    (stationary : (a+b)*E ≤ ColoringPivot.value f (fun A => V (univ \ A)))
    (gy : ∀ i, through q i ≤ 1 - y i + prodY y univ)
    (gu : ∀ i, through q i ≤ 1 - u i + prodY u univ) :
    0 ≤ V univ := by
  have upper : ∀ A : Finset (Fin m), A.Nonempty →
      V (univ \ A) ≤ a * minor y A + b * minor u A := by
    rintro A ⟨i,hi⟩
    exact below_mix r (missing (i := i) fun e => (mem_sdiff.mp e).2 hi)
  have one := coloring_profile_projection_mixture (by omega) r.lo r.hi cy cu
    (fun i => (r.asc i).trans_lt (lt i)) lt ep cut r.pa r.pb (fun A => V (univ \ A))
    (by simp [r.reg.rule.1]) upper stationary
  rcases alt with e|e
  · subst u
    apply pure_bound r.reg r.lo _ gy hm
    intro T p
    rw [eq_mix r one p,mix,← add_mul,one,one_mul]
  rcases single_side r hm one e with d|d
  · apply pure_bound r.reg r.hi _ gu hm
    intro T p
    have g : b = 1 := by linarith
    simp [eq_mix r one p,mix,d,g]
  apply pure_bound r.reg r.lo _ gy hm
  intro T p
  have g : a = 1 := by linarith
  simp [eq_mix r one p,mix,d,g]







namespace ColoringLocal
noncomputable section
open ColoringDiff Finset ColoringKernel ColoringPivot ColoringRatio
variable {m : ℕ} {q V P : SetFn m} {E z : ℝ} {k : Finset (Fin m) → ℕ}
  {y : Fin m → ℝ} {f : Family m → ℝ} {i j : Fin m}

def step (q : SetFn m) (i : Fin m) (x : ℝ) : SetFn m :=
  fun U => q U + if U = {i} then -x else 0

def keep (q : SetFn m) (M : ℝ) : Prop := ∀ W, matching q W → M ≤ W univ

def pairMin (q V : SetFn m) (y : Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    keep (step (step q i (t*y i)) j (-(t*y j/(1+t)))) (V univ)

def less (q : SetFn m) (f : Family m → ℝ) (t : ℝ) : SetFn m :=
  fun A => q A - t * markExtra f A

def budgetMin (q V : SetFn m) (y : Fin m → ℝ) (f : Family m → ℝ) (E : ℝ) : Prop :=
  ∃ i : Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    keep (step (less q f t) i (-(t*E/prodY y (univ.erase i)))) (V univ)

lemma step_value {i : Fin m} {x : ℝ} (v : matching q V) (h : keep (step q i x) E) :
    E ≤ V univ + x * V (univ.erase i) := by
  have c := h _ (match_shift v {i} (singleton_nonempty _) (-x))
  simpa only [remVal,subset_univ,↓reduceIte,sdiff_singleton_eq_erase,neg_neg] using c

lemma small {ε a b : ℝ} (p : 0 < ε) (h : ∀ t, 0 < t → t < ε → 0 ≤ a+t*b) : 0 ≤ a := by
  by_contra! v
  have g : 0 < -a/(|b|+1) := div_pos (neg_pos.mpr v) (by positivity)
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min p g)
  have m := (lt_div_iff₀ (by positivity : 0 < |b|+1)).mp (lt_min_iff.mp lt).2
  linarith only [ht,h t ht (lt_min_iff.mp lt).1,m,mul_le_mul_of_nonneg_left (le_abs_self b) ht.le]

lemma pair_slope (v : matching q V) (p : pairMin q V y) (ne : i ≠ j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      0 ≤ (y i*V (univ.erase i)-y j*V (univ.erase j)) +
        t*(y i*V (univ.erase i)-y i*y j*V ((univ.erase j).erase i)) := by
  obtain ⟨ε,ep,r⟩ := p i j ne
  refine ⟨ε,ep,fun t g h => ?_⟩
  have l := step_value (match_shift v {i} (singleton_nonempty _) (-(t*y i))) (r t g h)
  have e : ({i} : Finset (Fin m)) ⊆ univ.erase j := by simp [ne]
  simp only [neg_neg,remVal,subset_univ,↓reduceIte,e,sdiff_singleton_eq_erase] at l
  have gt : 0 < 1+t := by positivity
  field_simp at l
  apply le_of_mul_le_mul_left _ g
  linarith only [l]

lemma equal (v : matching q V) (p : pairMin q V y) (i j : Fin m) :
    y i*V (univ.erase i) = y j*V (univ.erase j) := by
  have b (i j : Fin m) : y j*V (univ.erase j) ≤ y i*V (univ.erase i) := by
    by_cases e : i = j
    · rw [e]
    obtain ⟨_,ep,h⟩ := pair_slope v p e
    exact sub_nonneg.mp (small ep h)
  exact le_antisymm (b j i) (b i j)

lemma pair_bound (v : matching q V) (p : pairMin q V y) (h : Contact y z)
    (ne : i ≠ j) : y i * V ((univ.erase j).erase i) ≤ V (univ.erase j) := by
  obtain ⟨ε,ep,d⟩ := pair_slope v p ne
  obtain ⟨t,g,l⟩ := exists_between ep
  have b := d t g l
  rw [equal v p i j,sub_self,zero_add] at b
  have h' := sub_nonneg.mp (nonneg_of_mul_nonneg_right b g)
  apply le_of_mul_le_mul_left _ (h.pos.trans_le (h.low j))
  linarith only [h']

def chargeUp (f : Family m → ℝ) (P : SetFn m) (T : Finset (Fin m)) :=
  ∑ U ∈ univ.erase (∅ : Finset (Fin m)), markExtra f U * remVal U P T

lemma readout (c : cuts z E k f) (P : SetFn m) :
    chargeUp f P univ = ColoringPivot.value f (fun A => P (univ \ A)) := by
  rw [chargeUp,sum_reward,ColoringPivot.value]
  refine sum_congr rfl fun C _ => ?_
  by_cases n : C.Nonempty
  · by_cases a : f C = 0
    · simp [a]
    by_cases u : (C.biUnion id).Nonempty
    · simp [reward,n,u,remVal]
    exact False.elim (u (union_ne (c.2.1 C a) n))
  simp [reward,not_nonempty_iff_eq_empty.mp n]

lemma uniq {R : SetFn m} (v : matching q V) (r : matching q R) : R = V := by
  funext T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|⟨i,it⟩
    · rw [e,v.1,r.1]
    rw [v.2 T i it,r.2 T i it, ih _ (erase_ssubset it)]
    congr 1
    refine sum_congr rfl fun A _ => ?_
    split
    next a =>
      rw [ih _ ⟨sdiff_subset,fun g => (mem_sdiff.mp (g it)).2 a⟩]
    exact rfl

lemma up (h : Regular q V) (p : ∀ U, 0 ≤ markExtra f U)
    {t : ℝ} (g : 0 < t) (l : t < 1)
    (nom : matching (less q f 1) P) :
    ∃ W, matching (less q f t) W ∧
      (∀ A, A ⊂ univ → V A ≤ W A) ∧
      W univ - V univ ≤ t * chargeUp f W univ ∧
      (∀ A, W A - V A ≤ t * chargeUp f P A) := by
  let S : Family m := univ.erase ∅
  have ne : ∀ U ∈ S, U.Nonempty := fun U h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
  obtain ⟨W,r,c⟩ := undo h.rule (fun U => t * markExtra f U)
    (fun U => mul_nonneg g.le (p U)) S ne
  have rule : matching (less q f t) W := match_congr r fun U hu => by
    simp [less,balance,S,hu.ne_empty]
  have good (A) (a : A ⊂ univ) : V A ≤ W A :=
    (c A fun B b => (h.pos B (b.trans a)).le).1
  refine ⟨W,rule,good,?_,?_⟩
  · have u := (c univ fun B b => (h.pos B b).le).2
    simpa only [S,chargeUp,mul_sum,mul_assoc] using u
  obtain ⟨R,r',c'⟩ := undo rule (fun U => (1-t)*markExtra f U)
    (fun U => mul_nonneg (sub_nonneg.mpr l.le) (p U)) S ne
  have same : R = P := uniq nom (match_congr r' fun U hu => by
    simp [less,balance,S,hu.ne_empty]
    <;> ring)
  rw [same] at c'
  have pr {A B : Finset (Fin m)} (s : B ⊂ A) : B ⊂ univ :=
    ⟨subset_univ _,fun e => s.2 ((subset_univ A).trans e)⟩
  have inc (A) : W A ≤ P A :=
    (c' A fun B b => (h.pos B (pr b)).le.trans (good _ (pr b))).1
  intro A
  refine (c A fun B b => (h.pos B (pr b)).le).2.trans ?_
  rw [chargeUp,mul_sum]
  refine sum_le_sum fun U _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ g.le
  apply mul_le_mul_of_nonneg_left _ (p _)
  simp only [remVal]
  split
  · exact inc _
  exact le_rfl

lemma limit (h : Regular q V) (c : cuts z E k f) (ep : 0 < E)
    (ct : Contact y z) (v : budgetMin q V y f E)
    (a : ℝ) (grad : ∀ i, V (univ.erase i) = a * prodY y (univ.erase i)) :
    a*E ≤ ColoringPivot.value f (fun A => V (univ \ A)) := by
  rw [← readout c]
  obtain ⟨i,ε,pe,b⟩ := v
  have p (U) : 0 ≤ markExtra f U := by
    exact sum_nonneg fun C _ => by split <;> first | exact c.1 _ | exact le_rfl
  let S : Family m := univ.erase ∅
  obtain ⟨P,r,_⟩ := undo h.rule (markExtra f) p S
    (fun U u => nonempty_iff_ne_empty.mpr (mem_erase.mp u).1)
  have gp : matching (less q f 1) P := match_congr r fun U hu => by
    simp [balance,less,S,hu.ne_empty]
  apply sub_nonneg.mp
  apply small (b := chargeUp f (chargeUp f P) univ) (lt_min pe zero_lt_one)
  intro t tg tl
  have both := lt_min_iff.mp tl
  obtain ⟨W,rw',good,d,w⟩ := up h p tg both.2 gp
  have be := step_value rw' (b t tg both.1)
  have pr := prod_pos ct (univ.erase i)
  have low : a*E ≤ chargeUp f W univ := by
    have u : a * prodY y (univ.erase i) ≤ W (univ.erase i) :=
      (grad i).symm.le.trans (good _ (missing (notMem_erase i univ)))
    have j := mul_le_mul_of_nonneg_left u (div_pos (mul_pos tg ep) pr).le
    rw [show t * E / prodY y (univ.erase i) * (a * prodY y (univ.erase i)) = t * (a*E)
       by field_simp] at j
    apply le_of_mul_le_mul_left _ tg
    linarith only [be,d,j]
  have add : chargeUp f W univ ≤ chargeUp f V univ + t * chargeUp f (chargeUp f P) univ := by
    rw [chargeUp,chargeUp,chargeUp,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    simp only [remVal,subset_univ,↓reduceIte]
    linarith only [mul_le_mul_of_nonneg_left (w (univ \ A)) (p A)]
  linarith only [low,add]

end
end ColoringLocal

open ColoringDiff ColoringPivot ColoringKernel ColoringRatio ColoringLocal Finset in
theorem coloring_profile_projection_local {m : ℕ} {q V : SetFn m}
    {y : Fin m → ℝ} {z E : ℝ} {k : Finset (Fin m) → ℕ} {f : Family m → ℝ}
    (hm : 3 ≤ m) (v : ColoringRatio.Regular q V) (ct : ColoringPivot.Contact y z)
    (strict : z < prodY y univ) (lt : ∀ i, y i < 1) (ep : 0 < E)
    (c : ColoringKernel.cuts z E k f)
    (cap : ∀ i, through q i ≤ 1 - y i + prodY y univ)
    (pair : ColoringLocal.pairMin q V y) (budget : ColoringLocal.budgetMin q V y f E) :
    0 ≤ V univ := by
  let o : Fin m := ⟨0,by omega⟩
  let a := y o * V (univ.erase o) / prodY y univ
  have pa : 0 < a := div_pos (mul_pos (ct.pos.trans_le (ct.low o))
    (v.pos _ (missing (notMem_erase o univ)))) (ColoringPivot.prod_pos ct _)
  have gr (i : Fin m) : V (univ.erase i) = a * prodY y (univ.erase i) := by
    have yi := ct.pos.trans_le (ct.low i)
    have u := ColoringPivot.prod_pos ct (univ.erase i)
    unfold a
    rw [ColoringLocal.equal v.rule pair o i,
        show prodY y univ = y i * prodY y (univ.erase i) from by
          rw [← prod_ins (notMem_erase i univ), insert_erase (mem_univ i)]]
    field_simp
  have r : ColoringPivot.Test q V a 0 z y y := by
    refine ⟨v,ct,ct,fun i => le_rfl,pa.le,le_rfl,?_,?_⟩
    · intro i; simpa [mix] using gr i
    intro j i ne
    have h := ColoringLocal.pair_bound v.rule pair ct ne
    rw [gr j] at h
    have p : i ∈ (univ : Finset (Fin m)).erase j := mem_erase.mpr ⟨ne,mem_univ _⟩
    have d : prodY y (univ.erase j) = y i * prodY y ((univ.erase j).erase i) := by
      rw [← prod_ins (notMem_erase i _),insert_erase p]
    rw [d] at h
    simp only [mix,zero_mul,add_zero]
    apply le_of_mul_le_mul_left _ (ct.pos.trans_le (ct.low i))
    linarith only [h]
  exact coloring_profile_projection_interior hm r (Or.inl rfl) strict strict lt ep c
    (by simpa using ColoringLocal.limit v c ep ct budget a gr) cap cap
