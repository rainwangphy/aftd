import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreAllFiniteNestedTerminalTests
import AFTD.Kb.Tcs.TerminalFlagAlternatingTightExtensionsFilterClosedPrefixes
import AFTD.Kb.Tcs.FixedCoreUniqueLightestPeripheralGroupReconstruction
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.C

/-!
# fixed_core_flat_extension_prefix_tests

Topic: graphs   Node: e9b7d43f0254

Provenance: helper lemma. Fixed-core reconstruction, arXiv:2612.02091v1, Conjecture 4.4 (OP-2803). Auxiliary result for identifying peripheral sibling groups.

Suppose the alternating sum over supersets with hull growth equal to the increase in terminal count singles out L among sets with its size and hull size. Two terminal-covering placements with equal full record counts then agree on the sums of all additive tests of terminal count, hull size and hull mass over nonempty subsets of L.
-/

open Finset SimpleGraph RecognizedSeed SaturatedSide TerminalAllFlags
namespace ClosedExterior

variable {v n q m : ℕ}


abbrev Sub (q : ℕ) := Finset (Fin q)

def triple (q : ℕ) : (Sub q × Sub q × Sub q) ≃ (Fin 3 → Sub q) where
  toFun z := ![z.2.1,z.1,z.2.2]
  invFun w := (w 1,w 0,w 2)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

variable {D : Type} [AddCommGroup D]

theorem triples (O : Sub q → ℕ × ℕ) (F : (Fin 3 → ℕ) → (Fin 3 → ℕ × ℕ) → D) :
    (∑ w ∈ family 3 q, if sizes w 0 ≤ sizes w 1 ∧ sizes w 1 ≤ sizes w 2 then
      F (sizes w) (fun i => O (w i)) else 0) =
    ∑ T : Sub q, ∑ S ∈ subs T, ∑ U ∈ univ.filter (fun U : Sub q => T ⊆ U),
      F (sizes (triple q (T,S,U))) (fun i => O (triple q (T,S,U) i)) := by
  classical
  unfold family
  rw [sum_filter, ← Equiv.sum_comp (triple q)]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro T _
  have subeq : subs T = univ.filter (fun S => S.Nonempty ∧ S ⊆ T) := by
    ext; simp [mem_subs]
  rw [subeq, sum_filter]
  apply sum_congr rfl
  intro S _
  let w (U : Sub q) := triple q (T,S,U)
  have cond (U : Sub q) :
      ((∀ i, (w U i).Nonempty) ∧ (∀ i j, w U i ⊆ w U j ∨ w U j ⊆ w U i)) ∧
      (sizes (w U) 0 ≤ sizes (w U) 1 ∧ sizes (w U) 1 ≤ sizes (w U) 2) ↔
      (S.Nonempty ∧ S ⊆ T) ∧ T ⊆ U := by
    have ord (X Y : Sub q) (a : X ⊆ Y ∨ Y ⊆ X) (b : X.card ≤ Y.card) : X ⊆ Y :=
      a.elim id fun h => (eq_of_subset_of_card_le h b).symm.subset
    constructor
    · rintro ⟨⟨ne,comp⟩,st,tu⟩
      exact ⟨⟨ne 0, ord S T (comp 0 1) st⟩,ord T U (comp 1 2) tu⟩
    · rintro ⟨⟨sn,st⟩,tu⟩
      refine ⟨⟨?_,?_⟩,card_le_card st,card_le_card tu⟩
      · intro i; fin_cases i
        exact sn
        exact sn.mono st
        exact sn.mono (st.trans tu)
      · intro i j
        fin_cases i <;> fin_cases j <;>
          first | exact Or.inl (Subset.refl _) | exact Or.inl st | exact Or.inl tu |
            exact Or.inl (st.trans tu) | exact Or.inr st | exact Or.inr tu | exact Or.inr (st.trans tu)
  simp only [← ite_and]
  by_cases h : S.Nonempty ∧ S ⊆ T
  · rw [if_pos h,sum_filter]
    apply sum_congr rfl
    intro U _
    have c := cond U
    simp only [h,true_and] at c
    simp only [show triple q (T,S,U) = w U by rfl,c]
  · rw [if_neg h]
    apply sum_eq_zero
    intro U _
    exact if_neg (fun z => h ((cond U).mp z).1)

noncomputable def sel (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (T : Sub q) :=
  ∑ U ∈ univ.filter (fun U : Sub q => T ⊆ U),
    if (tree_metric_hull G (U.image t)).card + T.card =
       (tree_metric_hull G (T.image t)).card + U.card then (-1 : ℤ)^(U.card-T.card) else 0

theorem evaluate (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (H : SimpleGraph (Fin n)) (tree : H.IsTree) (f : Fin q → Fin n)
    (sz : ∀ T : Sub q, 2 ≤ T.card →
      (tree_metric_hull G (T.image t)).card = PeripheralCompletion.size H f T)
    (T : Sub q) (ht : 2 ≤ T.card) :
    sel G t T = if TerminalHullClosure.close H f T = T then 1 else 0 := by
  classical
  have sn := card_pos.mp (show 0 < T.card by omega)
  have hx := terminal_hull_flat_extension_mobius_selector H tree f T sn univ (subset_univ _)
  rw [univ_inter] at hx
  refine Eq.trans ?_ hx
  unfold sel
  symm
  apply sum_bij (fun B _ => T ∪ B)
  · intro B _
    exact mem_filter.mpr ⟨mem_univ _,subset_union_left⟩
  · intro B hB C hC e
    have diff (W : Sub q) (hw : W ∈ (univ \ T).powerset) : (T ∪ W) \ T = W := by
      ext i
      have hh : i ∈ W → i ∉ T := fun h => (mem_sdiff.mp (mem_powerset.mp hw h)).2
      simp only [mem_sdiff,mem_union]; tauto
    rw [← diff B hB,← diff C hC,e]
  · intro U hU
    exact ⟨U \ T,mem_powerset.mpr (sdiff_subset_sdiff (subset_univ U) (Subset.refl T)),
      union_sdiff_of_subset (mem_filter.mp hU).2⟩
  · intro B hB
    have hd : Disjoint T B := disjoint_left.mpr fun _ hi hb =>
      (mem_sdiff.mp (mem_powerset.mp hB hb)).2 hi
    rw [sz _ (ht.trans (card_le_card subset_union_left)),sz T ht]
    unfold PeripheralCompletion.size
    rw [card_union_of_disjoint hd,Nat.add_sub_cancel_left]
    simp only [show ∀ x y : ℕ, x + (T.card + B.card) + T.card = y + T.card + (T.card + B.card) ↔
      x=y from fun _ _ => by omega]


theorem selected (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v)
    (L : Sub q) (test : ℕ → ℕ × ℕ → D)
    (cert : ∀ T : Sub q, T.card = L.card →
      (tree_metric_hull G (T.image t)).card = (tree_metric_hull G (L.image t)).card →
      sel G t T = if T = L then 1 else 0)
    (self : sel G t L = 1) :
    let F := fun (r : Fin 3 → ℕ) (y : Fin 3 → ℕ × ℕ) =>
      (if r 1 = L.card ∧ (y 1).1 = (tree_metric_hull G (L.image t)).card then
        (if (y 2).1 + r 1 = (y 1).1 + r 2 then (-1 : ℤ)^(r 2-r 1) else 0) else 0)
        • test (r 0) (y 0)
    (∑ w ∈ family 3 q, if sizes w 0 ≤ sizes w 1 ∧ sizes w 1 ≤ sizes w 2 then
      F (sizes w) (fun i => obs G t a (w i)) else 0) =
      ∑ S ∈ subs L, test S.card (obs G t a S) := by
  classical
  intro F
  rw [triples, sum_eq_single L]
  · apply sum_congr rfl
    intro S _
    change (∑ U ∈ univ.filter (fun U : Sub q => L ⊆ U),
      (if L.card = L.card ∧ (tree_metric_hull G (L.image t)).card =
          (tree_metric_hull G (L.image t)).card then
        (if (tree_metric_hull G (U.image t)).card + L.card =
          (tree_metric_hull G (L.image t)).card + U.card then (-1 : ℤ)^(U.card-L.card) else 0)
         else 0) • test S.card (obs G t a S)) = _
    simp only [← sum_smul]
    exact (congrArg (fun z : ℤ => z • test S.card (obs G t a S)) self).trans (one_smul _ _)
  · intro T _ ne
    apply sum_eq_zero
    intro S _
    change (∑ U ∈ univ.filter (fun U : Sub q => T ⊆ U),
      (if T.card = L.card ∧ (tree_metric_hull G (T.image t)).card =
          (tree_metric_hull G (L.image t)).card then
        (if (tree_metric_hull G (U.image t)).card + T.card =
          (tree_metric_hull G (T.image t)).card + U.card then (-1 : ℤ)^(U.card-T.card) else 0)
         else 0) • test S.card (obs G t a S)) = 0
    by_cases h : T.card = L.card ∧ (tree_metric_hull G (T.image t)).card =
          (tree_metric_hull G (L.image t)).card
    · simp only [if_pos h, ← sum_smul]
      change sel G t T • _ = _
      rw [cert T h.1 h.2, if_neg ne, zero_smul]
    · simp [h]
  · simp

end ClosedExterior

open Finset SimpleGraph RecognizedSeed SaturatedSide TerminalAllFlags ClosedExterior in
theorem fixed_core_flat_extension_prefix_tests {v m q : ℕ} (hv : 2 ≤ v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (L : Finset (Fin q))
    (cert : ∀ T : Finset (Fin q), T.card = L.card →
      (tree_metric_hull G (T.image t)).card = (tree_metric_hull G (L.image t)).card →
      sel G t T = if T = L then 1 else 0)
    {D : Type} [AddCommGroup D] (test : ℕ → ℕ × ℕ → D) :
    (∑ S ∈ subs L, test S.card (obs G t a S)) =
      ∑ S ∈ subs L, test S.card (obs G t b S) := by
  classical
  have self : sel G t L = 1 := by simpa using cert L rfl rfl
  rw [← selected G t a L test cert self, ← selected G t b L test cert self]
  exact fixed_core_all_finite_nested_terminal_tests (d:=3) hv G ht t hd a b ha hb law
    (fun r y => if r 0 ≤ r 1 ∧ r 1 ≤ r 2 then
      (if r 1 = L.card ∧ (y 1).1 = (tree_metric_hull G (L.image t)).card then
        (if (y 2).1 + r 1 = (y 1).1 + r 2 then (-1 : ℤ)^(r 2-r 1) else 0) else 0)
        • test (r 0) (y 0) else 0)
