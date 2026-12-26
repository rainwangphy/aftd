import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetEchoBound

/-!
# condorcet_echo_layer_product

Topic: social_choice   Node: c16ec260f010

Provenance: helper lemma. OP-4157, IN-2837. One rank after fixing all higher labels in the planned echo diagram. Extends the conditioning argument of condorcet_rank_layer_square to an arbitrary child graph and row weights.

Take a finite acyclic diagram of rank kernels with nonnegative entries. Restrict each vertex v to an allowed set D(v) of ranks. On every assignment of allowed child ranks, suppose the total weight of the allowed outputs at v is Z(v) and the weight below the positive cutoff j is Z(v) times a(v) plus Z(v) times b(v) if all children are below j. Here Z, a and b are nonnegative. Assign numbers p(v) in [0,1] satisfying p(v) ≤ a(v) + b(v) times the product of the child numbers. For any test set S the mass of allowed assignments with S below j is at least the total allowed mass times the product of p on S.
-/

set_option maxHeartbeats 2000000
open Finset
noncomputable section
namespace EchoSlice

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

lemma resample (v : V) (g : (V → Fin (n+1)) → ℝ) :
    ((n:ℝ)+1) * (∑ s, g s) =
      ∑ s, ∑ z, g (Function.update s v z) := by
  let X := (V → Fin (n+1)) × Fin (n+1)
  let f : X → X := fun x => (Function.update x.1 v x.2, x.1 v)
  have hf : Function.Involutive f := by
    rintro ⟨s,z⟩
    simp [f, Function.update_idem]
  have hh : (∑ x : X, g x.1) = ∑ x : X, g (Function.update x.1 v x.2) := by
    refine Fintype.sum_equiv (Equiv.mk f f hf hf)
      (fun x => g x.1) (fun x => g (Function.update x.1 v x.2)) ?_
    rintro ⟨s,z⟩
    exact (congrArg (fun x : X => g x.1) (hf (s,z))).symm
  unfold X at hh
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  simpa [mul_sum] using hh

variable (C : V → Finset V) (κ : V → ℕ → ℕ → ℝ) (D : V → Finset ℕ) (j : ℕ)

def row (v : V) (m : ℕ) (y : Fin (n+1)) : ℝ :=
  if y.val ∈ D v then κ v m y.val else 0

def wt (U : Finset V) (s : V → Fin (n+1)) : ℝ :=
  ∏ i ∈ U, row κ D i (EchoRank.top (C i) s) (s i)

def entry (U S : Finset V) (s : V → Fin (n+1)) : ℝ :=
  if EchoRank.top S s < j then wt C κ D U s else 0

def av (n : ℕ) (U S : Finset V) : ℝ :=
  ∑ s : V → Fin (n+1), entry C κ D j U S s

lemma topU (S : Finset V) (v : V) (s : V → Fin (n+1)) (y : Fin (n+1)) (h : v ∉ S) :
    EchoRank.top S (Function.update s v y) = EchoRank.top S s := by
  refine Finset.sup_congr rfl ?_
  intro i hi
  rw [Function.update_of_ne (show i ≠ v from fun e => h (e ▸ hi))]

lemma wtU (U : Finset V) (v : V) (s : V → Fin (n+1)) (y : Fin (n+1))
    (hv : v ∉ U) (h : ∀ i ∈ U, v ∉ C i) (hself : v ∉ C v) :
    wt C κ D (insert v U) (Function.update s v y) =
      row κ D v (EchoRank.top (C v) s) y * wt C κ D U s := by
  unfold wt
  rw [prod_insert hv, Function.update_self, topU _ _ _ _ hself]
  congr 1
  refine prod_congr rfl ?_
  intro i hi
  rw [topU _ _ _ _ (h i hi), Function.update_of_ne (show i ≠ v from fun e => hv (e ▸ hi))]

lemma support (U : Finset V) (s : V → Fin (n+1)) (hw : wt C κ D U s ≠ 0) :
    ∀ i ∈ U, (s i).val ∈ D i := by
  intro i hi
  by_contra hb
  apply hw
  exact prod_eq_zero hi (by simp [row, hb])

variable {C κ D j} {Z a b p : V → ℝ}
variable {U : Finset V} {v : V}

lemma omitGate (hv : v ∉ U) (h : ∀ i ∈ U, v ∉ C i)
    (hc : C v ⊆ U) (S : Finset V) (hs : S ⊆ U)
    (ht : ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      ∑ y : Fin (n+1), row κ D v (EchoRank.top (C v) s) y = Z v) :
    ((n:ℝ)+1) * av C κ D j n (insert v U) S = Z v * av C κ D j n U S := by
  unfold av
  rw [resample v, mul_sum]
  refine sum_congr rfl ?_
  intro s _
  have hvS : v ∉ S := fun e => hv (hs e)
  have hvC : v ∉ C v := fun e => hv (hc e)
  simp only [entry, topU S v s _ hvS, wtU C κ D U v s _ hv h hvC]
  by_cases he : EchoRank.top S s < j
  · simp only [if_pos he, ← sum_mul]
    by_cases hw : wt C κ D U s = 0
    · simp [hw]
    rw [ht s (fun i hi => support C κ D U s hw i (hc hi))]
  · simp [he]

lemma keepGate (hv : v ∉ U) (h : ∀ i ∈ U, v ∉ C i)
    (hc : C v ⊆ U) (S : Finset V) (hs : S ⊆ U)
    (ht : ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      (∑ y : Fin (n+1), if y.val < j then row κ D v (EchoRank.top (C v) s) y else 0) =
        Z v * (a v + if EchoRank.top (C v) s < j then b v else 0)) :
    ((n:ℝ)+1) * av C κ D j n (insert v U) (insert v S) =
      Z v * (a v * av C κ D j n U S + b v * av C κ D j n U (S ∪ C v)) := by
  unfold av
  rw [resample v, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro s _
  have hvS : v ∉ S := fun e => hv (hs e)
  have hvC : v ∉ C v := fun e => hv (hc e)
  have ins (y : Fin (n+1)) : EchoRank.top (insert v S) (Function.update s v y) < j ↔
      y.val < j ∧ EchoRank.top S s < j := by
    change (insert v S).sup (fun i => (Function.update s v y i).val) < j ↔ _
    rw [sup_insert, Function.update_self]
    change max y.val (EchoRank.top S (Function.update s v y)) < j ↔ _
    rw [topU S v s _ hvS, max_lt_iff]
  have uni : EchoRank.top (S ∪ C v) s < j ↔
      EchoRank.top S s < j ∧ EchoRank.top (C v) s < j := by
    unfold EchoRank.top
    rw [sup_union]
    exact max_lt_iff
  simp only [entry, ins, uni, wtU C κ D U v s _ hv h hvC]
  by_cases he : EchoRank.top S s < j
  · have mulz (c : Prop) [Decidable c] (x y : ℝ) : (if c then x*y else 0) = (if c then x else 0)*y := by split <;> simp
    simp only [he, and_true, true_and, if_true, mulz, ← sum_mul]
    by_cases hw : wt C κ D U s = 0
    · simp [hw]
    rw [ht s (fun i hi => support C κ D U s hw i (hc hi))]
    split <;> ring
  · simp [he]

lemma overlap (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (S T : Finset V) :
    (∏ i ∈ S, p i) * (∏ i ∈ T, p i) ≤ ∏ i ∈ S ∪ T, p i := by
  rw [← prod_union_inter]
  exact mul_le_of_le_one_right (prod_nonneg fun i _ => (hp i).1)
    (prod_le_one (fun i _ => (hp i).1) (fun i _ => (hp i).2))

lemma lower (r : V → ℕ) (hdag : ∀ v, ∀ i ∈ C v, r i < r v)
    (hk : ∀ v m y, 0 ≤ κ v m y)
    (hz : ∀ v, 0 ≤ Z v) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (ht : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      ∑ y : Fin (n+1), row κ D v (EchoRank.top (C v) s) y = Z v)
    (hl : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      (∑ y : Fin (n+1), if y.val < j then row κ D v (EchoRank.top (C v) s) y else 0) =
        Z v * (a v + if EchoRank.top (C v) s < j then b v else 0))
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (hstep : ∀ v, p v ≤ a v + b v * ∏ i ∈ C v, p i)
    (U : Finset V) (hc : ∀ v ∈ U, C v ⊆ U) (S : Finset V) (hs : S ⊆ U) :
    av C κ D j n U ∅ * (∏ i ∈ S, p i) ≤ av C κ D j n U S := by
  revert hc S
  refine Finset.strongInductionOn U ?_
  · intro U ih hc S hs
    rcases U.eq_empty_or_nonempty with h0 | h0
    · have : S = ∅ := subset_empty.mp (h0 ▸ hs)
      simp [this]
    obtain ⟨v,hv,hmax⟩ := U.exists_max_image r h0
    let W := U.erase v
    have hvw : v ∉ W := notMem_erase _ _
    have heq : U = insert v W := (insert_erase hv).symm
    have hsub (i) (hi : i ∈ U) : C i ⊆ W := by
      intro x hx
      apply mem_erase.mpr
      refine ⟨?_,hc i hi hx⟩
      intro e
      exact (ne_of_lt ((hdag i x hx).trans_le (hmax i hi))) (congrArg r e)
    have hw : ∀ i ∈ W, C i ⊆ W := fun i hi => hsub i (mem_of_mem_erase hi)
    have hstop : ∀ i ∈ W, v ∉ C i := fun i hi h => hvw (hw i hi h)
    have hind := ih W (erase_ssubset hv) hw
    have hvc := hsub v hv
    have pos : 0 < (n:ℝ) + 1 := by positivity
    have h0' := omitGate (j := j) hvw hstop hvc ∅ (empty_subset W) (ht v)
    rw [heq]
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [← mul_assoc, h0', mul_assoc]
    by_cases hvs : v ∈ S
    · let T := S.erase v
      have hts : T ⊆ W := erase_subset_erase v hs
      have hvt : v ∉ T := notMem_erase _ _
      have hts' : S = insert v T := (insert_erase hvs).symm
      rw [hts', prod_insert hvt, keepGate hvw hstop hvc T hts (hl v)]
      apply mul_le_mul_of_nonneg_left _ (hz v)
      have hn : 0 ≤ av C κ D j n W ∅ := by
        apply sum_nonneg
        intro s _
        unfold entry
        split
        · apply prod_nonneg
          intro i _
          unfold row
          split
          · apply hk
          · exact le_rfl
        · exact le_rfl
      have hnp : 0 ≤ ∏ i ∈ T, p i := prod_nonneg fun i _ => (hp i).1
      have hbt := (mul_le_mul_of_nonneg_left (overlap hp T (C v)) hn).trans
        (hind (T ∪ C v) (union_subset hts hvc))
      calc
        _ ≤ av C κ D j n W ∅ * ((a v + b v * ∏ i ∈ C v, p i) * ∏ i ∈ T, p i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hstep v) hnp) hn
        _ = a v * (av C κ D j n W ∅ * ∏ i ∈ T, p i) +
            b v * (av C κ D j n W ∅ * ((∏ i ∈ T, p i) * ∏ i ∈ C v, p i)) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hind T hts) (ha v))
          (mul_le_mul_of_nonneg_left hbt (hb v))
    · have hsw : S ⊆ W := by
        intro i hi
        exact mem_erase.mpr ⟨fun e => hvs (e ▸ hi), hs hi⟩
      rw [omitGate hvw hstop hvc S hsw (ht v)]
      exact mul_le_mul_of_nonneg_left (hind S hsw) (hz v)
end EchoSlice
end

theorem condorcet_echo_layer_product
    {V : Type} [Fintype V] [DecidableEq V]
    (n j : ℕ) (hj : 0 < j) (C : V → Finset V) (r : V → ℕ)
    (κ : V → ℕ → ℕ → ℝ) (D : V → Finset ℕ) (Z a b p : V → ℝ)
    (hdag : ∀ v, ∀ i ∈ C v, r i < r v)
    (hk : ∀ v m y, 0 ≤ κ v m y)
    (hz : ∀ v, 0 ≤ Z v) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (ht : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      (∑ y : Fin (n+1), if y.val ∈ D v then κ v (EchoRank.top (C v) s) y.val else 0) = Z v)
    (hl : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      (∑ y : Fin (n+1), if y.val < j then
        (if y.val ∈ D v then κ v (EchoRank.top (C v) s) y.val else 0) else 0) =
        Z v * (a v + if EchoRank.top (C v) s < j then b v else 0))
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (hstep : ∀ v, p v ≤ a v + b v * ∏ i ∈ C v, p i) (S : Finset V) :
    (∑ s : V → Fin (n+1), if ∀ i, (s i).val ∈ D i then EchoRank.mass C κ s else 0) *
      (∏ i ∈ S, p i) ≤
    ∑ s : V → Fin (n+1), if (∀ i, (s i).val ∈ D i) ∧ EchoRank.top S s < j
      then EchoRank.mass C κ s else 0 := by
  classical
  have hw (s : V → Fin (n+1)) : EchoSlice.wt C κ D Finset.univ s =
      if ∀ i, (s i).val ∈ D i then EchoRank.mass C κ s else 0 := by
    by_cases h : ∀ i, (s i).val ∈ D i
    · rw [if_pos h]
      simp only [EchoSlice.wt, EchoSlice.row, EchoRank.mass, h, if_true]
    · rw [if_neg h]
      by_contra hw
      exact h (fun i => EchoSlice.support C κ D _ s hw i (Finset.mem_univ i))
  have h (T : Finset V) : EchoSlice.av C κ D j n Finset.univ T =
      ∑ s : V → Fin (n+1), if (∀ i, (s i).val ∈ D i) ∧ EchoRank.top T s < j
        then EchoRank.mass C κ s else 0 := by
    refine Finset.sum_congr rfl ?_
    intro s _
    unfold EchoSlice.entry
    rw [hw]
    by_cases he : EchoRank.top T s < j <;> simp [he]
  have ht' : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      ∑ y : Fin (n+1), EchoSlice.row κ D v (EchoRank.top (C v) s) y = Z v := ht
  have hle := EchoSlice.lower r hdag hk hz ha hb ht' (j := j) hl hp hstep
    Finset.univ (fun _ _ => Finset.subset_univ _) S (Finset.subset_univ S)
  rw [h, h] at hle
  have he (s : V → Fin (n+1)) : EchoRank.top ∅ s < j := by
    simpa [EchoRank.top] using hj
  simpa only [he, and_true] using hle
