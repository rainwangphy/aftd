import AFTD.Prelude
import AFTD.Kb.Optimization.SignSweepGridStability
import AFTD.Kb.Optimization.SubmodularPermPrefix
import AFTD.Kb.Optimization.SubmodularSignSweep
import AFTD.Kb.Optimization.SubmodularPrefixMarginal
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# sign_sweep_prefix_process

Topic: submodular   Node: db49019fd2c1

Provenance: helper lemma. OP-4635, IN-3594. Step towards refuting tightness for Algorithm 2 in arXiv:2612.43047, the question after Lemma 3.8. Finite argument in state/campaigns/op_4635_sign_sweep_sqrt_two_sub_one_tight/grid.md.

For a nonnegative submodular function normalized to have maximum one at O, use uniform independent element tags in M slots. Let g be random modular coefficients giving a lower bound with intercept f(∅) on every set, exact on the tag prefixes. Then the mean prefix value, positive and negative marginal rates at cuts, and total positive mass with intercept satisfy the finite grid constraints for some slot rates.
-/

namespace SSTags

open Finset
open scoped BigOperators

variable {n gridSize : ℕ}

-- Slot z has right endpoint (z.val + 1) / gridSize, so cut k includes z exactly
-- when z.val < k.
def sample (D : Fin n → Finset (Fin gridSize)) (τ : Fin n → Fin gridSize) : Finset (Fin n) :=
  univ.filter fun j => τ j ∈ D j

def cut (k : ℕ) (τ : Fin n → Fin gridSize) : Finset (Fin n) :=
  univ.filter fun j => (τ j).val < k

@[simp] theorem mem_sample {D : Fin n → Finset (Fin gridSize)} {τ : Fin n → Fin gridSize} {j : Fin n} :
    j ∈ sample D τ ↔ τ j ∈ D j := by
  simp [sample]

@[simp] theorem mem_cut {k : ℕ} {τ : Fin n → Fin gridSize} {j : Fin n} :
    j ∈ cut k τ ↔ (τ j).val < k := by
  simp [cut]

private theorem slot_perm (D E : Finset (Fin gridSize)) (he : D.card = E.card) :
    ∃ e : Equiv.Perm (Fin gridSize), ∀ a, a ∈ D ↔ e a ∈ E := by
  let u : {a : Fin gridSize // a ∈ D} ≃ {a : Fin gridSize // a ∈ E} := Finset.equivOfCardEq he
  refine ⟨u.extendSubtype, ?_⟩
  intro a
  constructor
  · exact u.extendSubtype_mem a
  · intro h
    by_contra hn
    exact u.extendSubtype_not_mem a hn h

theorem recode (D E : Fin n → Finset (Fin gridSize)) (hc : ∀ j, (D j).card = (E j).card)
    (f : Finset (Fin n) → ℝ) :
    (𝔼 τ : Fin n → Fin gridSize, f (sample D τ)) = 𝔼 τ : Fin n → Fin gridSize, f (sample E τ) := by
  choose π hπ using fun j => slot_perm (D j) (E j) (hc j)
  let e : Equiv.Perm (Fin n → Fin gridSize) :=
    Equiv.piCongrRight (β₁ := fun _ : Fin n => Fin gridSize) (β₂ := fun _ : Fin n => Fin gridSize) π
  refine Fintype.expect_equiv e _ _ ?_
  intro τ
  apply congrArg f
  ext j
  rw [mem_sample, mem_sample]
  exact hπ j (τ j)

theorem rule1 (D : Fin n → Finset (Fin gridSize)) {k : ℕ} (hk : k ≤ gridSize)
    (hd : ∀ j, (D j).card = k) (f : Finset (Fin n) → ℝ) :
    (𝔼 τ : Fin n → Fin gridSize, f (sample D τ)) = 𝔼 τ : Fin n → Fin gridSize, f (cut k τ) := by
  let E : Fin n → Finset (Fin gridSize) := fun _ => univ.filter fun a : Fin gridSize => a.val < k
  have hc (j : Fin n) : (D j).card = (E j).card := by
    unfold E
    rw [hd, Fin.card_filter_val_lt, min_eq_right hk]
  have eq (τ : Fin n → Fin gridSize) : sample E τ = cut k τ := by
    ext j
    rw [mem_sample, mem_cut]
    simp [E]
  exact (recode D E hc f).trans (expect_congr rfl fun τ _ => congrArg f (eq τ))

-- Exchange one coordinate of the tag vector with a new independent slot.
private def swapOne (j : Fin n) :
    Equiv.Perm ((Fin n → Fin gridSize) × Fin gridSize) where
  toFun p := (Function.update p.1 j p.2, p.1 j)
  invFun p := (Function.update p.1 j p.2, p.1 j)
  left_inv p := by simp
  right_inv p := by simp

private theorem slot_mean (D : Finset (Fin gridSize)) (r : ℝ) :
    (𝔼 a : Fin gridSize, if a ∈ D then r else 0) = (D.card : ℝ) / gridSize * r := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  ring

theorem rule2 (hM : 0 < gridSize) (j : Fin n) (D : Finset (Fin gridSize))
    (w : (Fin n → Fin gridSize) → ℝ)
    (hw : ∀ τ σ : Fin n → Fin gridSize, (∀ i, i ≠ j → τ i = σ i) → w τ = w σ) :
    (𝔼 τ : Fin n → Fin gridSize, if τ j ∈ D then w τ else 0) =
      (D.card : ℝ) / gridSize * (𝔼 τ : Fin n → Fin gridSize, w τ) := by
  letI : Nonempty (Fin gridSize) := ⟨⟨0, hM⟩⟩
  calc
    _ = 𝔼 p : (Fin n → Fin gridSize) × Fin gridSize, if p.1 j ∈ D then w p.1 else 0 := by
      rw [← univ_product_univ, expect_product]
      simp only [Fintype.expect_const]
    _ = 𝔼 p : (Fin n → Fin gridSize) × Fin gridSize, if p.2 ∈ D then w p.1 else 0 := by
      refine Fintype.expect_equiv (swapOne (gridSize := gridSize) j) _ _ ?_
      intro p
      change (if p.1 j ∈ D then w p.1 else 0) =
        if p.1 j ∈ D then w (Function.update p.1 j p.2) else 0
      have same : w p.1 = w (Function.update p.1 j p.2) := by
        apply hw
        intro i hi
        rw [Function.update_of_ne hi]
      rw [same]
    _ = _ := by
      rw [← univ_product_univ, expect_product, Finset.mul_expect]
      apply expect_congr rfl
      intro τ _
      exact slot_mean D (w τ)

-- The same rules on any coupled space, including after reversal.
def Uniform {Ω : Type*} [Fintype Ω] (T : Ω → Fin n → Fin gridSize) : Prop :=
  ∀ w : (Fin n → Fin gridSize) → ℝ, (𝔼 ω : Ω, w (T ω)) = 𝔼 τ : Fin n → Fin gridSize, w τ

section Coupled

variable {Ω : Type*} [Fintype Ω] {T : Ω → Fin n → Fin gridSize}

theorem Uniform.rule1 (h : Uniform T) (D : Fin n → Finset (Fin gridSize)) {k : ℕ} (hk : k ≤ gridSize)
    (hd : ∀ j, (D j).card = k) (f : Finset (Fin n) → ℝ) :
    (𝔼 ω : Ω, f (sample D (T ω))) = 𝔼 ω : Ω, f (cut k (T ω)) := by
  exact (h (fun τ => f (sample D τ))).trans
    ((SSTags.rule1 D hk hd f).trans (h (fun τ => f (cut k τ))).symm)

theorem Uniform.rule2 (h : Uniform T) (hM : 0 < gridSize) (j : Fin n) (D : Finset (Fin gridSize))
    (w : (Fin n → Fin gridSize) → ℝ)
    (hw : ∀ τ σ : Fin n → Fin gridSize, (∀ i, i ≠ j → τ i = σ i) → w τ = w σ) :
    (𝔼 ω : Ω, if T ω j ∈ D then w (T ω) else 0) =
      (D.card : ℝ) / gridSize * (𝔼 ω : Ω, w (T ω)) := by
  rw [h (fun τ => if τ j ∈ D then w τ else 0), h w]
  exact SSTags.rule2 hM j D w hw

theorem Uniform.prob (h : Uniform T) (hM : 0 < gridSize) (j : Fin n) (D : Finset (Fin gridSize)) :
    (𝔼 ω : Ω, if T ω j ∈ D then (1 : ℝ) else 0) = (D.card : ℝ) / gridSize := by
  letI : Nonempty (Fin n → Fin gridSize) := ⟨fun _ => ⟨0, hM⟩⟩
  rw [h (fun τ => if τ j ∈ D then (1 : ℝ) else 0)]
  simpa only [Fintype.expect_const, mul_one] using
    (SSTags.rule2 hM j D (fun _ => 1) (fun _ _ _ => rfl))

def reverseTags (τ : Fin n → Fin gridSize) : Fin n → Fin gridSize := fun j => (τ j).rev

def reverseOrder (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := π * Fin.revPerm

theorem Uniform.reverse (h : Uniform T) : Uniform (fun ω => reverseTags (T ω)) := by
  intro w
  refine (h (fun τ => w (reverseTags τ))).trans ?_
  exact Fintype.expect_equiv ((Equiv.refl (Fin n)).arrowCongr (@Fin.revPerm gridSize))
    _ _ (fun _ => rfl)

theorem reverse_ordered {τ : Fin n → Fin gridSize} {π : Equiv.Perm (Fin n)}
    (h : Monotone (τ ∘ π)) : Monotone (reverseTags τ ∘ reverseOrder π) := by
  intro i j hij
  exact Fin.rev_anti (h (Fin.rev_anti hij))

theorem reverse_cut (τ : Fin n → Fin gridSize) (k : ℕ) :
    cut k (reverseTags τ) = univ \ cut (gridSize-k) τ := by
  ext j
  rw [mem_cut, mem_sdiff, mem_cut]
  simp only [reverseTags, Fin.val_rev, mem_univ, true_and]
  have h := (τ j).isLt
  omega

end Coupled

-- A uniform permutation labels the positions.  Sorting position tags gives
-- an order respecting the element tags, with no condition on tie breaking.
abbrev Outcome (n gridSize : ℕ) := Equiv.Perm (Fin n) × (Fin n → Fin gridSize)

def tags (ω : Outcome n gridSize) : Fin n → Fin gridSize := ω.2 ∘ ω.1.symm

noncomputable def order (ω : Outcome n gridSize) : Equiv.Perm (Fin n) :=
  ω.1 * Tuple.sort ω.2

theorem ordered (ω : Outcome n gridSize) : Monotone (tags ω ∘ order ω) := by
  have eq : tags ω ∘ order ω = ω.2 ∘ Tuple.sort ω.2 := by
    funext i
    simp [tags, order, Equiv.Perm.mul_apply]
  rw [eq]
  exact Tuple.monotone_sort ω.2

theorem uniform_tags : Uniform (tags (n := n) (gridSize := gridSize)) := by
  intro w
  rw [← univ_product_univ, expect_product]
  calc
    _ = 𝔼 _π : Equiv.Perm (Fin n), 𝔼 τ : Fin n → Fin gridSize, w τ := by
      apply expect_congr rfl
      intro π _
      exact Fintype.expect_equiv (π.arrowCongr (Equiv.refl (Fin gridSize))) _ _ (fun _ => rfl)
    _ = _ := Fintype.expect_const _

theorem uniform_order (hM : 0 < gridSize) (g : Equiv.Perm (Fin n) → ℝ) :
    (𝔼 ω : Outcome n gridSize, g (order ω)) = 𝔼 π : Equiv.Perm (Fin n), g π := by
  letI : Nonempty (Fin n → Fin gridSize) := ⟨fun _ => ⟨0, hM⟩⟩
  rw [← univ_product_univ, expect_product, expect_comm]
  calc
    _ = 𝔼 _s : Fin n → Fin gridSize, 𝔼 π : Equiv.Perm (Fin n), g π := by
      apply expect_congr rfl
      intro s _
      exact Fintype.expect_equiv (Equiv.mulRight (Tuple.sort s)) _ _ (fun _ => rfl)
    _ = _ := Fintype.expect_const _

theorem uniform_order_factorial (hM : 0 < gridSize) (g : Equiv.Perm (Fin n) → ℝ) :
    (𝔼 ω : Outcome n gridSize, g (order ω)) =
      (∑ π : Equiv.Perm (Fin n), g π) / (Nat.factorial n : ℝ) := by
  rw [uniform_order hM, Fintype.expect_eq_sum_div_card, Fintype.card_perm, Fintype.card_fin]

end SSTags
namespace SSD

open Finset

variable {n : ℕ}

noncomputable def marg (f : Finset (Fin n) → ℝ) (j : Fin n) (S : Finset (Fin n)) : ℝ :=
  f (insert j S) - f (S.erase j)

variable {f : Finset (Fin n) → ℝ}
variable {S T Q D C P Y D' : Finset (Fin n)}

lemma marg_of_notMem (f : Finset (Fin n) → ℝ) {j : Fin n} (hj : j ∉ S) :
    marg f j S = f (insert j S) - f S := by
  rw [marg, erase_eq_of_notMem hj]

lemma marg_of_mem (f : Finset (Fin n) → ℝ) {j : Fin n} (hj : j ∈ S) :
    marg f j S = f S - f (S.erase j) := by
  rw [marg, insert_eq_of_mem hj]

lemma marg_insert (f : Finset (Fin n) → ℝ) (j : Fin n) (S : Finset (Fin n)) :
    marg f j (insert j S) = marg f j S := by
  rw [marg_of_mem f (mem_insert_self _ _), erase_insert_eq_erase, marg]

lemma marg_erase (f : Finset (Fin n) → ℝ) (j : Fin n) (S : Finset (Fin n)) :
    marg f j (S.erase j) = marg f j S := by
  by_cases hj : j ∈ S
  · rw [marg_of_notMem f (notMem_erase _ _), insert_erase hj, marg_of_mem f hj]
  rw [erase_eq_of_notMem hj]

lemma marg_anti (hf : is_submodular f) (j : Fin n) (st : S ⊆ T) :
    marg f j T ≤ marg f j S := by
  rw [← marg_erase f j T, ← marg_erase f j S,
    marg_of_notMem f (notMem_erase j T), marg_of_notMem f (notMem_erase j S)]
  exact hf _ _ j (erase_subset_erase j st) (notMem_erase _ _)

lemma block (hf : is_submodular f) (st : S ⊆ T) (dis : Disjoint T P) :
    f (T ∪ P) - f T ≤ f (S ∪ P) - f S := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert j P hj ih =>
    have hi := ih (disjoint_of_subset_right (subset_insert j P) dis)
    have jt : j ∉ T := fun h => disjoint_left.mp dis h (mem_insert_self _ _)
    have out : j ∉ T ∪ P := by simp [jt, hj]
    have step := hf (S ∪ P) (T ∪ P) j (union_subset_union st (Subset.refl _)) out
    rw [union_insert, union_insert]
    linarith only [hi, step]

lemma lattice (hf : is_submodular f) (S T : Finset (Fin n)) :
    f (S ∪ T) + f (S ∩ T) ≤ f S + f T := by
  have h := block hf (inter_subset_left : S ∩ T ⊆ S)
    (Finset.disjoint_sdiff : Disjoint S (T \ S))
  have e : S ∩ T ∪ (T \ S) = T := by
    rw [union_comm, inter_comm, sdiff_union_inter]
  rw [Finset.union_sdiff_self_eq_union, e] at h
  linarith only [h]

lemma add_bound (hf : is_submodular f) (dis : Disjoint S D) :
    f (S ∪ D) - f S ≤ ∑ j ∈ D, max (marg f j S) 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    have hi := ih (disjoint_of_subset_right (subset_insert j D) dis)
    have js : j ∉ S := fun h => disjoint_left.mp dis h (mem_insert_self _ _)
    have ju : j ∉ S ∪ D := by simp [js, hj]
    have step : f (insert j (S ∪ D)) - f (S ∪ D) ≤ max (marg f j S) 0 := by
      rw [marg_of_notMem f js]
      exact (hf S (S ∪ D) j subset_union_left ju).trans (le_max_left _ _)
    rw [union_insert, sum_insert hj]
    linarith only [hi, step]

lemma delete_bound (hf : is_submodular f) (ds : D ⊆ S) :
    f (S \ D) - f S ≤ ∑ j ∈ D, max (-marg f j S) 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    have hi := ih ((subset_insert j D).trans ds)
    have ji : j ∈ S \ D := mem_sdiff.mpr ⟨ds (mem_insert_self _ _), hj⟩
    have step : f ((S \ D).erase j) - f (S \ D) ≤ max (-marg f j S) 0 := by
      calc
        _ = -marg f j (S \ D) := by rw [marg_of_mem f ji, neg_sub]
        _ ≤ -marg f j S := neg_le_neg (marg_anti hf j sdiff_subset)
        _ ≤ _ := le_max_left _ _
    rw [sdiff_insert, sum_insert hj]
    linarith only [hi, step]

lemma union_bound (hf : is_submodular f) (S T : Finset (Fin n)) :
    f (S ∪ T) - f S ≤ ∑ j ∈ Sᶜ, max (marg f j S) 0 := by
  have h := add_bound hf (Finset.disjoint_sdiff : Disjoint S (T \ S))
  rw [Finset.union_sdiff_self_eq_union] at h
  have sub : T \ S ⊆ Sᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  exact h.trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_right _ _)

lemma inter_bound (hf : is_submodular f) (S T : Finset (Fin n)) :
    f (S ∩ T) - f S ≤ ∑ j ∈ S, max (-marg f j S) 0 := by
  have h := delete_bound hf (sdiff_subset : S \ T ⊆ S)
  rw [Finset.sdiff_sdiff_self_left] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => le_max_right _ _)

noncomputable def cost (f : Finset (Fin n) → ℝ) (Q D Y : Finset (Fin n)) : ℝ :=
  ∑ j ∈ Y, max (-marg f j (Q ∪ D)) 0

noncomputable def err (f : Finset (Fin n) → ℝ) (Q D : Finset (Fin n)) : ℝ :=
  f (Q ∪ D) + cost f Q D D - f Q

noncomputable def removal (f : Finset (Fin n) → ℝ) (Q C P : Finset (Fin n)) : ℝ :=
  f (Q ∪ (C \ P)) - f (Q ∪ C)

noncomputable def splitGap (f : Finset (Fin n) → ℝ) (Q C P : Finset (Fin n)) : ℝ :=
  f (Q ∪ P) + f (Q ∪ (C \ P)) - f Q - f (Q ∪ C)

lemma cost_nonneg (f : Finset (Fin n) → ℝ) (Q D Y : Finset (Fin n)) :
    0 ≤ cost f Q D Y :=
  sum_nonneg fun _ _ => le_max_right _ _

lemma cost_mono (f : Finset (Fin n) → ℝ) (Q D : Finset (Fin n)) (st : S ⊆ T) :
    cost f Q D S ≤ cost f Q D T :=
  sum_le_sum_of_subset_of_nonneg st fun _ _ _ => le_max_right _ _

lemma cost_sdiff (f : Finset (Fin n) → ℝ) (Q : Finset (Fin n)) (yd : Y ⊆ D) :
    cost f Q D (D \ Y) + cost f Q D Y = cost f Q D D :=
  sum_sdiff yd

lemma removal_le (hf : is_submodular f) (dis : Disjoint Q D)
    (pc : P ⊆ C) (cd : C ⊆ D) :
    removal f Q C P ≤ cost f Q D P := by
  have dp : Disjoint Q P := disjoint_of_subset_right (pc.trans cd) dis
  have h := delete_bound hf (pc.trans (subset_union_right : C ⊆ Q ∪ C))
  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint dp] at h
  refine h.trans (sum_le_sum fun j _ => ?_)
  exact max_le_max (neg_le_neg (marg_anti hf j (union_subset_union (Subset.refl Q) cd))) le_rfl

lemma sandwich (hf : is_submodular f) (dis : Disjoint Q D) (yd : Y ⊆ D) :
    f Q - cost f Q D Y ≤ f (Q ∪ Y) ∧
    f (Q ∪ Y) ≤ f Q - cost f Q D Y + err f Q D := by
  have lo := removal_le hf dis (Subset.refl Y) yd
  have hi := removal_le hf dis (sdiff_subset : D \ Y ⊆ D) (Subset.refl D)
  unfold removal at lo hi
  rw [Finset.sdiff_self, union_empty] at lo
  rw [Finset.sdiff_sdiff_eq_self yd] at hi
  unfold err
  constructor
  · linarith only [lo]
  · linarith only [hi, cost_sdiff f Q yd]

lemma err_nonneg (hf : is_submodular f) (dis : Disjoint Q D) :
    0 ≤ err f Q D := by
  have h := removal_le hf dis (Subset.refl D) (Subset.refl D)
  unfold removal at h
  rw [Finset.sdiff_self, union_empty] at h
  unfold err
  linarith only [h]

lemma removal_lower (hf : is_submodular f) (dis : Disjoint Q D)
    (pc : P ⊆ C) (cd : C ⊆ D) :
    cost f Q D P - err f Q D ≤ removal f Q C P := by
  have lo := (sandwich hf dis ((sdiff_subset : C \ P ⊆ C).trans cd)).1
  have hi := (sandwich hf dis cd).2
  have decomp : cost f Q D (C \ P) + cost f Q D P = cost f Q D C := sum_sdiff pc
  unfold removal
  linarith only [lo, hi, decomp]

lemma removal_bounds (hf : is_submodular f) (dis : Disjoint Q D)
    (pc : P ⊆ C) (cd : C ⊆ D) :
    -err f Q D ≤ removal f Q C P ∧ removal f Q C P ≤ cost f Q D D + err f Q D := by
  constructor
  · linarith only [removal_lower hf dis pc cd, cost_nonneg f Q D P]
  · linarith only [removal_le hf dis pc cd, cost_mono f Q D (pc.trans cd), err_nonneg hf dis]

lemma split_bounds (hf : is_submodular f) (dis : Disjoint Q D)
    (pc : P ⊆ C) (cd : C ⊆ D) :
    0 ≤ splitGap f Q C P ∧ splitGap f Q C P ≤ err f Q D := by
  have dp : Disjoint Q P := disjoint_of_subset_right (pc.trans cd) dis
  have dj : Disjoint (Q ∪ (C \ P)) P :=
    Finset.disjoint_union_left.mpr ⟨dp, Finset.sdiff_disjoint⟩
  have b := block hf (subset_union_left : Q ⊆ Q ∪ (C \ P)) dj
  rw [Finset.union_assoc, sdiff_union_of_subset pc] at b
  have le := removal_le hf dis pc cd
  unfold removal at le
  unfold splitGap
  constructor
  · linarith only [b]
  · linarith only [le, (sandwich hf dis (pc.trans cd)).2]

lemma removal_extend (hf : is_submodular f) (dis : Disjoint Q D)
    (pc : P ⊆ C) (cc : C ⊆ D') (dd : D' ⊆ D) :
    removal f Q D' P ≤ removal f Q C P + err f Q D := by
  linarith only [removal_le hf dis (pc.trans cc) dd, removal_lower hf dis pc (cc.trans dd)]

end SSD
namespace SSCore
open scoped BigOperators
open Finset SSTags SSGrid SSD
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

def W (f : Finset (Fin n) → ℝ) (g : Ω → Fin n → ℝ) : ℝ :=
  f ∅ + 𝔼 ω, ∑ j, max (g ω j) 0
def p (f : Finset (Fin n) → ℝ) (T : Ω → Fin n → Fin gridSize) (i : ℕ) : ℝ :=
  𝔼 ω, f (cut i (T ω))
def u (f : Finset (Fin n) → ℝ) (T : Ω → Fin n → Fin gridSize) (i : ℕ) : ℝ :=
  𝔼 ω, ∑ j, max (marg f j (cut i (T ω))) 0
def v (f : Finset (Fin n) → ℝ) (T : Ω → Fin n → Fin gridSize) (i : ℕ) : ℝ :=
  𝔼 ω, ∑ j, max (-marg f j (cut i (T ω))) 0

structure Run (f : Finset (Fin n) → ℝ) (O : Finset (Fin n)) (T : Ω → Fin n → Fin gridSize)
    (g : Ω → Fin n → ℝ) : Prop where
  hf : is_submodular f
  lo : ∀ S, 0 ≤ f S
  hi : ∀ S, f S ≤ 1
  opt : f O = 1
  uni : Uniform T
  low : ∀ ω S, f ∅ + (∑ j ∈ S, g ω j) ≤ f S
  tight : ∀ ω i, f ∅ + (∑ j ∈ cut i (T ω), g ω j) = f (cut i (T ω))

end
end SSCore
namespace SSCore
open scoped BigOperators
open Finset SSTags SSGrid SSD
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}
def prior (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  univ.filter (fun i => π.symm i < π.symm j)
@[simp] lemma mem_prior {π : Equiv.Perm (Fin n)} {i j : Fin n} :
    i ∈ prior π j ↔ π.symm i < π.symm j := by simp [prior]

def arrivalWeight (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (j : Fin n) : ℝ :=
  marg f j (prior π j)

lemma greedy (hf : is_submodular f) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    f ∅ + (∑ j ∈ S, arrivalWeight f π j) ≤ f S ∧
      ((∀ j ∈ S, prior π j ⊆ S) → f ∅ + (∑ j ∈ S, arrivalWeight f π j) = f S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · simp [he]
    obtain ⟨j,hj,hm⟩ := S.exists_max_image π.symm hn
    have sub : S.erase j ⊆ prior π j := by
      intro i hi
      obtain ⟨e,m⟩ := mem_erase.mp hi
      exact mem_prior.mpr (lt_of_le_of_ne (hm i m) (fun eq => e (π.symm.injective eq)))
    obtain ⟨lo,tg⟩ := ih (S.erase j) (erase_ssubset hj)
    rw [← add_sum_erase S _ hj]
    have step : arrivalWeight f π j ≤ f S - f (S.erase j) := by
      have z := marg_anti hf j sub
      rw [marg_erase, marg_of_mem f hj] at z
      exact z
    refine ⟨by linarith only [lo,step],?_⟩
    intro down
    have eq : S.erase j = prior π j := by
      refine Subset.antisymm sub ?_
      intro i hi
      refine mem_erase.mpr ⟨?_,down j hj hi⟩
      rintro rfl
      simp at hi
    have tt := tg (by
      rw [eq]
      intro i hi k hk
      exact mem_prior.mpr ((mem_prior.mp hk).trans (mem_prior.mp hi)))
    have we : arrivalWeight f π j = f S - f (S.erase j) := by
      unfold arrivalWeight
      rw [← eq, marg_erase, marg_of_mem f hj]
    linarith only [tt,we]

lemma cut_down {m : ℕ} {s : Fin n → Fin m} {π : Equiv.Perm (Fin n)}
    (h : Monotone (s ∘ π)) (i : ℕ) : ∀ j ∈ cut i s, prior π j ⊆ cut i s := by
  intro j hj k hk
  have z := h (mem_prior.mp hk).le
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at z
  exact mem_cut.mpr (lt_of_le_of_lt (Fin.le_def.mp z) (mem_cut.mp hj))

lemma wt_sel (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ submodular_sign_sweep f π ↔ 0 < arrivalWeight f π j := by
  have e1 : submodular_perm_prefix π (π.symm j).val = prior π j := by
    ext i
    simp only [submodular_perm_prefix, mem_map_equiv, mem_filter, mem_univ, true_and, mem_prior]
    <;> try rfl
  have e2 : submodular_perm_prefix π ((π.symm j).val + 1) = insert j (prior π j) := by
    ext i
    simp only [submodular_perm_prefix, mem_map_equiv, mem_filter, mem_univ, true_and,
      mem_insert, mem_prior, Nat.lt_succ_iff]
    have ei : i = j ↔ π.symm i = π.symm j := π.symm.injective.eq_iff.symm
    rw [ei]
    exact (le_iff_eq_or_lt : π.symm i ≤ π.symm j ↔ π.symm i = π.symm j ∨ π.symm i < π.symm j)
  simp only [submodular_sign_sweep, mem_map_equiv, mem_filter, mem_univ, true_and]
  rw [submodular_prefix_marginal, e1, e2, arrivalWeight, marg_of_notMem f (show j ∉ prior π j by simp)]

lemma from_order (hf : is_submodular f) (lo : ∀ S, 0 ≤ f S) (hi : ∀ S, f S ≤ 1)
    (opt : f O = 1) :
    Run f O (tags (gridSize := gridSize)) (fun ω => arrivalWeight f (order ω)) where
  hf := hf
  lo := lo
  hi := hi
  opt := opt
  uni := uniform_tags
  low ω S := (greedy hf _ S).1
  tight ω i := (greedy hf _ _).2 (cut_down (ordered ω) i)

lemma refl_sub (hf : is_submodular f) :
    is_submodular (fun S => f Sᶜ) := by
  intro S T j h ht
  have hs : j ∉ S := fun hj => ht (h hj)
  have e (A : Finset (Fin n)) : (insert j A)ᶜ = Aᶜ.erase j := by
    ext i
    simp
  have z := marg_anti hf j (show Tᶜ ⊆ Sᶜ from compl_le_compl h)
  rw [marg_of_mem f (mem_compl.mpr hs), marg_of_mem f (mem_compl.mpr ht)] at z
  dsimp
  rw [e,e]
  linarith only [z]

lemma all_cut (s : Fin n → Fin gridSize) : cut gridSize s = univ := by
  ext i
  simp [show (s i).val < gridSize from (s i).isLt]

lemma Run.full (h : Run f O T g) (ω : Ω) : f ∅ + (∑ j, g ω j) = f univ := by
  simpa only [all_cut] using h.tight ω gridSize

lemma Run.reverse (h : Run f O T g) :
    Run (fun S => f Sᶜ) Oᶜ (fun ω => reverseTags (T ω)) (fun ω j => -g ω j) := by
  refine ⟨refl_sub h.hf, fun S => h.lo _, fun S => h.hi _, by simpa using h.opt,
    h.uni.reverse, ?_, ?_⟩
  · intro ω S
    simp only [compl_empty, sum_neg_distrib]
    linarith only [h.low ω Sᶜ, h.full ω, sum_add_sum_compl S (g ω)]
  · intro ω i
    let S := cut (gridSize-i) (T ω)
    have e : cut i (reverseTags (T ω)) = Sᶜ := by
      rw [reverse_cut]
      ext j
      simp [S]
    rw [e]
    simp only [compl_empty, compl_compl, sum_neg_distrib]
    have tg : f ∅ + ∑ j ∈ S, g ω j = f S := h.tight _ _
    linarith only [tg,h.full ω,sum_add_sum_compl S (g ω)]

lemma Run.wrev (h : Run f O T g) :
    W (fun S => f Sᶜ) (fun ω j => -g ω j) = W f g := by
  have id (ω : Ω) : f univ + (∑ j, max (-g ω j) 0) = f ∅ + (∑ j, max (g ω j) 0) := by
    have z : (∑ j, max (g ω j) 0) - (∑ j, max (-g ω j) 0) = ∑ j, g ω j := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      rcases le_total (g ω j) 0 with le|le
      · rw [max_eq_right le, max_eq_left (neg_nonneg.mpr le)]; ring
      · rw [max_eq_left le, max_eq_right (neg_nonpos.mpr le)]; ring
    linarith only [h.full ω,z]
  have z := expect_congr (s := univ) rfl (fun ω _ => id ω)
  simp only [expect_add_distrib, Fintype.expect_const] at z
  simpa only [W,compl_empty] using z

lemma Run.chord (h : Run f O T g) {i : ℕ} (hi : i ≤ gridSize) :
    x i ≤ 𝔼 ω, f (cut i (T ω) ∩ O) := by
  let t : Fin n → Fin 2 := fun j => if j ∈ O then 0 else 1
  let π := Tuple.sort t
  have opt : cut 1 t = O := by
    ext j
    rw [mem_cut]
    unfold t
    split_ifs with hj <;> simp [hj]
  have tg : f ∅ + (∑ j ∈ O, arrivalWeight f π j) = 1 := by
    rw [← h.opt]
    exact (greedy h.hf π O).2 (by rw [← opt]; exact cut_down (Tuple.monotone_sort t) 1)
  have z := expect_le_expect (s := univ) (fun ω _ => (greedy h.hf π (cut i (T ω) ∩ O)).1)
  rw [expect_add_distrib, Fintype.expect_const] at z
  have e : (𝔼 ω, ∑ j ∈ cut i (T ω) ∩ O, arrivalWeight f π j) = x i * ∑ j ∈ O, arrivalWeight f π j := by
    have one (ω : Ω) : (∑ j ∈ cut i (T ω) ∩ O, arrivalWeight f π j) =
        ∑ j ∈ O, if (T ω j).val < i then arrivalWeight f π j else 0 := by
      rw [← sum_filter]
      congr 1
      ext j
      simp [and_comm]
    simp_rw [one]
    rw [expect_sum_comm, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    let D := univ.filter fun q : Fin gridSize => q.val < i
    have prob := h.uni.rule2 (by norm_num [gridSize]) j D (fun _ => arrivalWeight f π j) (by intros; rfl)
    have size : D.card = i := by unfold D; rw [Fin.card_filter_val_lt,min_eq_right hi]
    have ratio : (i:ℝ) / (gridSize:ℝ) = x i := by rw [div_eq_mul_one_div,x]; norm_num [gridSize,d]
    rw [size,ratio,Fintype.expect_const] at prob
    simpa only [D, mem_filter, mem_univ, true_and] using prob
  rw [e] at z
  have le : x i ≤ 1 := (xmono.monotone hi).trans (by norm_num [x,gridSize,d])
  linarith only [z, mul_nonneg (sub_nonneg.mpr le) (h.lo ∅), congrArg (fun a => x i*a) tg]

lemma Run.coChord (h : Run f O T g) {i : ℕ} (hi : i ≤ gridSize) :
    1 - x i ≤ 𝔼 ω, f (cut i (T ω) ∪ O) := by
  have eq : x (gridSize-i) = 1-x i := by
    rw [x, Nat.cast_sub hi, x]; norm_num [gridSize,d]; ring
  have z := h.reverse.chord (i := gridSize-i) (Nat.sub_le _ _)
  rw [eq] at z
  refine z.trans_eq (expect_congr rfl (fun ω _ => ?_))
  rw [reverse_cut,Nat.sub_sub_self hi]
  congr 1
  ext j
  simp

end
end SSCore

namespace SSCore
open Finset SSTags SSGrid SSD
open scoped BigOperators
noncomputable section

variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}

private def bucket (i : ℕ) (s : Fin n → Fin gridSize) : Finset (Fin n) :=
  univ.filter fun j => (s j).val = i

private def slotRate (T : Ω → Fin n → Fin gridSize) (g : Ω → Fin n → ℝ) (q : ℝ → ℝ)
    (i : ℕ) : ℝ :=
  (𝔼 ω : Ω, ∑ j ∈ bucket i (T ω), q (g ω j)) / d

-- Removing j from a cut makes that cut independent of j's tag.
private lemma same_marginal (f : Finset (Fin n) → ℝ) (k : ℕ) (j : Fin n)
    (s t : Fin n → Fin gridSize) (hs : ∀ l, l ≠ j → s l = t l) :
    marg f j (cut k s) = marg f j (cut k t) := by
  have eq : (cut k s).erase j = (cut k t).erase j := by
    ext l
    by_cases hl : l = j
    · subst l
      simp
    · simp only [mem_erase, mem_cut, hs l hl]
  rw [← marg_erase f j (cut k s), eq, marg_erase]

private lemma grid_fraction (k : ℕ) : (k : ℝ) / (gridSize : ℝ) = x k := by
  rw [div_eq_mul_one_div, x]
  norm_num [gridSize, d]

private lemma mask_mean (h : Run f O T g) (D : Finset (Fin gridSize)) (k : ℕ) (q : ℝ → ℝ) :
    (𝔼 ω : Ω, ∑ j ∈ univ.filter (fun j => T ω j ∈ D), q (marg f j (cut k (T ω)))) =
      x D.card * (𝔼 ω : Ω, ∑ j, q (marg f j (cut k (T ω)))) := by
  simp only [sum_filter, expect_sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← grid_fraction]
  refine h.uni.rule2 (by norm_num [gridSize]) j D (fun s => q (marg f j (cut k s))) ?_
  intro s t st
  exact congrArg q (same_marginal f k j s t st)

private lemma bucket_mean (h : Run f O T g) {i : ℕ} (hi : i < gridSize) (k : ℕ) (q : ℝ → ℝ) :
    (𝔼 ω : Ω, ∑ j ∈ bucket i (T ω), q (marg f j (cut k (T ω)))) =
      d * (𝔼 ω : Ω, ∑ j, q (marg f j (cut k (T ω)))) := by
  let z : Fin gridSize := ⟨i, hi⟩
  have eq (s : Fin n → Fin gridSize) :
      univ.filter (fun j => s j ∈ ({z} : Finset (Fin gridSize))) = bucket i s := by
    ext j
    simp only [bucket, mem_filter, mem_univ, true_and, mem_singleton]
    exact Fin.ext_iff
  have xd : x 1 = d := by simp [x]
  simpa only [eq, card_singleton, xd] using mask_mean h {z} k q

private lemma cut_mean (h : Run f O T g) {i : ℕ} (hi : i ≤ gridSize) (q : ℝ → ℝ) :
    (𝔼 ω : Ω, ∑ j ∈ cut i (T ω), q (marg f j (cut i (T ω)))) =
      x i * (𝔼 ω : Ω, ∑ j, q (marg f j (cut i (T ω)))) := by
  let D := univ.filter fun a : Fin gridSize => a.val < i
  have eq (s : Fin n → Fin gridSize) : univ.filter (fun j => s j ∈ D) = cut i s := by
    ext j
    simp [D]
  have hd : D.card = i := by
    unfold D
    rw [Fin.card_filter_val_lt, min_eq_right hi]
  simpa only [eq, hd] using mask_mean h D i q

private lemma outside_mean (h : Run f O T g) {i : ℕ} (hi : i ≤ gridSize) (q : ℝ → ℝ) :
    (𝔼 ω : Ω, ∑ j ∈ (cut i (T ω))ᶜ, q (marg f j (cut i (T ω)))) =
      (1 - x i) * (𝔼 ω : Ω, ∑ j, q (marg f j (cut i (T ω)))) := by
  rw [sub_mul, one_mul, ← cut_mean h hi q, eq_sub_iff_add_eq, ← expect_add_distrib]
  apply expect_congr rfl
  intro ω _
  exact sum_compl_add_sum _ _

private lemma at_arrival (h : Run f O T g) (ω : Ω) {i : ℕ} (j : Fin n)
    (hj : j ∈ bucket i (T ω)) :
    marg f j (cut (i+1) (T ω)) ≤ g ω j ∧ g ω j ≤ marg f j (cut i (T ω)) := by
  have eq : (T ω j).val = i := (mem_filter.mp hj).2
  have yes : j ∈ cut (i+1) (T ω) := mem_cut.mpr (by rw [eq]; exact Nat.lt_succ_self i)
  have no : j ∉ cut i (T ω) := fun hm => (ne_of_lt (mem_cut.mp hm)) eq
  constructor
  · rw [marg_of_mem f yes]
    have tight := h.tight ω (i+1)
    rw [← sum_erase_add _ _ yes] at tight
    linarith only [tight, h.low ω ((cut (i+1) (T ω)).erase j)]
  · rw [marg_of_notMem f no]
    have lb := h.low ω (insert j (cut i (T ω)))
    rw [sum_insert no] at lb
    linarith only [lb, h.tight ω i]

private lemma below_rate (h : Run f O T g) {i : ℕ} (hi : i < gridSize) (k : ℕ) (q : ℝ → ℝ)
    (le : ∀ ω j, j ∈ bucket i (T ω) → q (marg f j (cut k (T ω))) ≤ q (g ω j)) :
    (𝔼 ω : Ω, ∑ j, q (marg f j (cut k (T ω)))) ≤ slotRate T g q i := by
  unfold slotRate
  apply (le_div_iff₀ dpos).mpr
  rw [mul_comm, ← bucket_mean h hi k q]
  exact expect_le_expect fun ω _ => sum_le_sum (le ω)

private lemma above_rate (h : Run f O T g) {i : ℕ} (hi : i < gridSize) (k : ℕ) (q : ℝ → ℝ)
    (le : ∀ ω j, j ∈ bucket i (T ω) → q (g ω j) ≤ q (marg f j (cut k (T ω)))) :
    slotRate T g q i ≤ (𝔼 ω : Ω, ∑ j, q (marg f j (cut k (T ω)))) := by
  unfold slotRate
  apply (div_le_iff₀ dpos).mpr
  rw [mul_comm, ← bucket_mean h hi k q]
  exact expect_le_expect fun ω _ => sum_le_sum (le ω)

private lemma slot_diff (h : Run f O T g) (i : ℕ) (ω : Ω) :
    f (cut (i+1) (T ω)) - f (cut i (T ω)) =
      (∑ j ∈ bucket i (T ω), max (g ω j) 0) -
      (∑ j ∈ bucket i (T ω), max (-g ω j) 0) := by
  have sub : cut i (T ω) ⊆ cut (i+1) (T ω) := by
    intro j hj
    exact mem_cut.mpr ((mem_cut.mp hj).trans (Nat.lt_succ_self _))
  have eq : cut (i+1) (T ω) \ cut i (T ω) = bucket i (T ω) := by
    ext j
    simp only [bucket, mem_filter, mem_univ, true_and, mem_sdiff, mem_cut]
    omega
  have split : (∑ j ∈ bucket i (T ω), g ω j) + (∑ j ∈ cut i (T ω), g ω j) =
      ∑ j ∈ cut (i+1) (T ω), g ω j := by
    rw [← eq]
    exact sum_sdiff sub
  have part (y : ℝ) : max y 0 - max (-y) 0 = y := by
    rcases le_total y 0 with h₁ | h₁
    · rw [max_eq_right h₁, max_eq_left (neg_nonneg.mpr h₁), zero_sub, neg_neg]
    · rw [max_eq_left h₁, max_eq_right (neg_nonpos.mpr h₁), sub_zero]
  rw [← sum_sub_distrib]
  simp only [part]
  linarith only [split, h.tight ω i, h.tight ω (i+1)]

private lemma drift_rate (h : Run f O T g) (i : ℕ) :
    p f T (i+1) - p f T i =
      d * (slotRate T g (fun y => max y 0) i - slotRate T g (fun y => max (-y) 0) i) := by
  unfold slotRate p
  rw [mul_sub, mul_div_cancel₀ _ dpos.ne', mul_div_cancel₀ _ dpos.ne',
    ← expect_sub_distrib, ← expect_sub_distrib]
  exact expect_congr rfl fun ω _ => slot_diff h i ω

private lemma all_buckets (s : Fin n → Fin gridSize) (w : Fin n → ℝ) :
    (∑ i ∈ range gridSize, ∑ j ∈ bucket i s, w j) = ∑ j, w j := by
  simp only [bucket, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_eq, if_pos (mem_range.mpr (s j).isLt)]

private lemma rate_total (f : Finset (Fin n) → ℝ) (T : Ω → Fin n → Fin gridSize) (g : Ω → Fin n → ℝ) :
    W f g = p f T 0 + d * ∑ i ∈ range gridSize, slotRate T g (fun y => max y 0) i := by
  have init : p f T 0 = f ∅ := by
    have hz (s : Fin n → Fin gridSize) : cut 0 s = ∅ := by ext j; simp
    simp only [p, hz, Fintype.expect_const]
  unfold W
  rw [init]
  apply congrArg (fun z => f ∅ + z)
  unfold slotRate
  rw [mul_sum]
  simp only [mul_div_cancel₀ _ dpos.ne']
  rw [← expect_sum_comm]
  exact expect_congr rfl fun ω _ => (all_buckets (T ω) (fun j => max (g ω j) 0)).symm

private lemma addition (h : Run f O T g) {i : ℕ} (hi : i ≤ gridSize) :
    1 - x i ≤ p f T i + (1 - x i) * u f T i := by
  refine (h.coChord hi).trans ?_
  unfold p u
  rw [← outside_mean h hi (fun y => max y 0), ← expect_add_distrib]
  apply expect_le_expect
  intro ω _
  exact sub_le_iff_le_add'.mp (union_bound h.hf (cut i (T ω)) O)

private lemma deletion (h : Run f O T g) {i : ℕ} (hi : i ≤ gridSize) :
    x i ≤ p f T i + x i * v f T i := by
  refine (h.chord hi).trans ?_
  unfold p v
  rw [← cut_mean h hi (fun y => max (-y) 0), ← expect_add_distrib]
  apply expect_le_expect
  intro ω _
  exact sub_le_iff_le_add'.mp (inter_bound h.hf (cut i (T ω)) O)

theorem Run.input (h : Run f O T g) :
    ∃ U V, SSGrid.Input (p f T) (u f T) (v f T) U V (W f g) := by
  refine ⟨slotRate T g (fun y => max y 0), slotRate T g (fun y => max (-y) 0), ?_⟩
  constructor
  · intro i _
    unfold p
    exact expect_nonneg fun ω _ => h.lo _
  · intro i _
    unfold p
    exact expect_le univ_nonempty fun ω _ => h.hi _
  · intro i _
    unfold slotRate
    exact div_nonneg (expect_nonneg fun ω _ => sum_nonneg fun j _ => le_max_right _ _) dpos.le
  · intro i _
    unfold slotRate
    exact div_nonneg (expect_nonneg fun ω _ => sum_nonneg fun j _ => le_max_right _ _) dpos.le
  · intro i _
    unfold v
    exact expect_nonneg fun ω _ => sum_nonneg fun j _ => le_max_right _ _
  · intro i _
    exact drift_rate h i
  · intro i hi
    exact below_rate h hi (i+1) (fun y => max y 0) fun ω j hj =>
      max_le_max (at_arrival h ω j hj).1 le_rfl
  · intro i hi
    exact below_rate h hi i (fun y => max (-y) 0) fun ω j hj =>
      max_le_max (neg_le_neg (at_arrival h ω j hj).2) le_rfl
  · intro i hi
    exact above_rate h hi (i+1) (fun y => max (-y) 0) fun ω j hj =>
      max_le_max (neg_le_neg (at_arrival h ω j hj).1) le_rfl
  · intro i hi
    exact addition h hi
  · intro i hi
    exact deletion h hi
  · exact rate_total f T g

end
end SSCore

open Finset SSTags SSGrid SSD SSCore
open scoped BigOperators

theorem sign_sweep_prefix_process {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}
    (h : Run f O T g) :
    ∃ U V, SSGrid.Input (p f T) (u f T) (v f T) U V (W f g) := by
  exact h.input
