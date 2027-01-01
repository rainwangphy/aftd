import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTracePhases
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamTraceTruncation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_trace_bias

Topic: combinatorics   Node: 7671d5b214ce

Provenance: helper lemma. IN-3904, OP-4544. For the t=3 two-list support approach to Conjecture 1 in arXiv:2403.02276 and the second question in arXiv:2612.40620 §6. See state/campaigns/ulam_three_anticode/riffle.md and the finite proof notes. Related global estimates in arXiv:2307.01356.

For each e>0 and positive integer P choose a density threshold and a mesh divisor. Sample independent uniform priority cells at a multiple M of the divisor, and independently assign each label a binary color with both probabilities at least 1/P. If H has density h among permutations and h+n²/M is at most the threshold, the probability of distinct priorities with every interleaving of the two induced color orders in H is at most 8e(h+n²/M).
-/

open Finset UBound
open scoped BigOperators Classical
namespace UFans
noncomputable section
variable {n M D P : ℕ} {B : Type} [Fintype B] [Nonempty B]
def mark (p : Prop) : ℝ := if p then 1 else 0
def Forced (H : Fam n) (x c : Fin n → ℕ) : Prop :=
  Function.Injective x ∧ ∀ w : Word n,
    (∀ i j, c i = c j → (pos w i < pos w j ↔ x i < x j)) → w ∈ H
def Cover (H : Fam n) (x : Fin n → ℕ) : ℝ :=
  mark (Function.Injective x → ∃ w ∈ H, ∀ i j, pos w i < pos w j ↔ x i < x j)
def gate (M : ℕ) (H : Fam n) (x : Fin n → Fin M) : ℝ := Cover H (fun i => (x i).val)
def prob (M : ℕ) (H : Fam n) (c : B → ℕ) (x : Fin n → Fin M) : ℝ :=
  𝔼 b : Fin n → B, mark (Forced H (fun i => (x i).val) (fun i => c (b i)))
def trial (H : Fam n) (b : Fin D) (x : Fin n → Fin M) (a : Fin n → Fin D) : ℝ :=
  mark (Forced H (fun i => (x i).val) (fun i => if a i < b then 0 else 1))
def Good (H : Fam n) (T : Finset (Pool n × Word n)) : Prop :=
  ∀ u ∈ T, UCutRank.Lead u.2 u.1 ∧
        ∀ w : Word n, Same w u.2 u.1 →
          Same w u.2 (univ \ u.1) → w ∈ H

end
end UFans

open Finset UBound
open scoped BigOperators Classical
namespace UFans
noncomputable section

private lemma iid_nn (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> norm_num

private lemma iid_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · simp [mark, hp, h hp]
  rw [show mark p = 0 by simp [mark, hp]]
  exact iid_nn q

private lemma iid_once {A : Type} [Fintype A] (p : A → Prop)
    (h : ∀ a b, p a → p b → a = b) :
    (𝔼 a, mark (p a)) ≤ 1 / (Fintype.card A : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  by_cases e : ∃ a, p a
  · obtain ⟨a, ha⟩ := e
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [mark, ha]
    intro b _ ne
    have hb : ¬ p b := fun hb => ne (h b a hb ha)
    simp [mark, hb]
  have no (a : A) : ¬ p a := fun ha => e ⟨a, ha⟩
  simp [mark, no]

-- The coordinate maps need only be separately injective. Holding all
-- other coordinates fixed, a given pair can collide at most once.
private lemma iid_loss {ι A C : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    (Y : ι → A → C) (hy : ∀ i, Function.Injective (Y i)) :
    (𝔼 x : ι → A, (1 - mark (Function.Injective fun i => Y i (x i)))) ≤
      (Fintype.card ι : ℝ)^2 / Fintype.card A := by
  let pair (i j : ι) (x : ι → A) := mark (i ≠ j ∧ Y i (x i) = Y j (x j))
  have nn (i j : ι) (x : ι → A) : 0 ≤ pair i j x := iid_nn _
  have each (i j : ι) : (𝔼 x, pair i j x) ≤ 1 / (Fintype.card A : ℝ) := by
    rw [← avupd i (pair i j)]
    refine expect_le univ_nonempty fun x _ => ?_
    refine iid_once (fun a : A => i ≠ j ∧
      Y i (Function.update x i a i) = Y j (Function.update x i a j)) ?_
    intro a b ha hb
    have ji := ha.1.symm
    simp only [Function.update_self, Function.update_of_ne ji] at ha hb
    exact hy i (ha.2.trans hb.2.symm)
  have point (x : ι → A) :
      1 - mark (Function.Injective fun i => Y i (x i)) ≤ ∑ i, ∑ j, pair i j x := by
    by_cases h : Function.Injective fun i => Y i (x i)
    · rw [show mark (Function.Injective fun i => Y i (x i)) = 1 by simp [mark, h], sub_self]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j x
    have bad : ∃ i j, i ≠ j ∧ Y i (x i) = Y j (x j) := by
      by_contra no
      apply h
      intro i j hij
      by_contra ne
      exact no ⟨i, j, ne, hij⟩
    obtain ⟨i, j, ne, eq⟩ := bad
    calc
      _ = pair i j x := by simp [pair, mark, h, ne, eq]
      _ ≤ ∑ k, pair i k x := single_le_sum (fun k _ => nn i k x) (mem_univ j)
      _ ≤ _ := single_le_sum (fun l _ => sum_nonneg fun k _ => nn l k x) (mem_univ i)
  calc
    _ ≤ 𝔼 x, ∑ i, ∑ j, pair i j x := expect_le_expect fun x _ => point x
    _ = ∑ i, ∑ j, 𝔼 x, pair i j x := by simp only [expect_sum_comm]
    _ ≤ ∑ _i : ι, ∑ _j : ι, 1 / (Fintype.card A : ℝ) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => each i j
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, div_eq_mul_inv]; ring

lemma iid_inj {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] :
    1 - (Fintype.card ι:ℝ)^2 / Fintype.card A ≤
      𝔼 x : ι → A, mark (Function.Injective x) := by
  have h := iid_loss (fun (_ : ι) (a : A) => a) (fun _ => Function.injective_id)
  rw [expect_sub_distrib, Fintype.expect_const] at h
  change 1 - (𝔼 x : ι → A, mark (Function.Injective x)) ≤ _ at h
  linarith only [h]

variable {n M : ℕ} {B : Type} [Fintype B] [Nonempty B]

private lemma iid_density (H : Fam n) (w : Word n) :
    (𝔼 σ : Word n, mark (w.trans σ ∈ H)) = H.card / (n.factorial : ℝ) := by
  let act : Word n ≃ Word n :=
    { toFun := fun σ => w.trans σ
      invFun := fun σ => w.symm.trans σ
      left_inv := fun σ => by apply Equiv.ext; intro i; simp
      right_inv := fun σ => by apply Equiv.ext; intro i; simp }
  have count : (∑ v : Word n, mark (v ∈ H)) = (H.card : ℝ) := by
    calc
      _ = ∑ v ∈ H, mark (v ∈ H) := by
        symm
        exact sum_subset (subset_univ H) fun v _ hv => by simp [mark, hv]
      _ = ∑ _v ∈ H, (1 : ℝ) := sum_congr rfl fun v hv => by simp [mark, hv]
      _ = _ := by simp
  calc
    _ = 𝔼 v : Word n, mark (v ∈ H) := Fintype.expect_equiv act _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, count]
      simp only [Word, Fintype.card_perm, Fintype.card_fin]

-- For a tuple with distinct scores the ordering word after relabeling by
-- σ is the original word followed by σ. On ties pay the full unit cost.
private lemma iid_orbit (H : Fam n) (z : Fin n → ℕ) :
    (𝔼 σ : Word n, Cover H (fun i => z (σ.symm i))) ≤
      H.card / (n.factorial : ℝ) + (1 - mark (Function.Injective z)) := by
  by_cases hz : Function.Injective z
  · obtain ⟨w, hw⟩ := UChart.order_of_positions z hz
    rw [show mark (Function.Injective z) = 1 by simp [mark, hz], sub_self, add_zero,
      ← iid_density H w]
    refine expect_le_expect fun σ _ => ?_
    unfold Cover
    refine iid_mono fun hit => ?_
    have inj : Function.Injective (fun i => z (σ.symm i)) :=
      fun _ _ e => σ.symm.injective (hz e)
    obtain ⟨v, hv, order⟩ := hit inj
    have eq : w.trans σ = v := by
      refine UBound.fill _ _ ∅ ?_ (by simp)
      intro i _ j _
      exact (hw (σ.symm i) (σ.symm j)).trans (order i j).symm
    rwa [eq]
  rw [show mark (Function.Injective z) = 0 by simp [mark, hz], sub_zero]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine expect_le univ_nonempty fun σ _ => ?_
  unfold Cover mark
  split <;> norm_num

lemma iid_cover [NeZero M] (H : Fam n) (Y : Fin M → B → ℕ)
    (mono : ∀ b : B, StrictMono fun i => Y i b) :
    (𝔼 x : Fin n → Fin M, 𝔼 b : Fin n → B, Cover H (fun i => Y (x i) (b i))) ≤
    H.card / (n.factorial:ℝ) + (n:ℝ)^2 / M := by
  let z (x : Fin n → Fin M) (b : Fin n → B) (i : Fin n) := Y (x i) (b i)
  let val (σ : Word n) (x : Fin n → Fin M) (b : Fin n → B) :=
    Cover H (fun i => z x b (σ.symm i))
  have same (σ : Word n) :
      (𝔼 x, 𝔼 b, val σ x b) = 𝔼 x, 𝔼 b, Cover H (z x b) := by
    refine Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin M))) _ _ ?_
    intro x
    exact Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl B)) _ _ fun _ => rfl
  have ties (b : Fin n → B) :
      (𝔼 x, (1 - mark (Function.Injective (z x b)))) ≤ (n : ℝ)^2 / M := by
    simpa only [z, Fintype.card_fin] using iid_loss
      (fun i : Fin n => fun a : Fin M => Y a (b i)) (fun i => (mono (b i)).injective)
  calc
    _ = 𝔼 σ : Word n, 𝔼 x, 𝔼 b, val σ x b := by
      simp only [same, Fintype.expect_const, z]
    _ = 𝔼 x, 𝔼 b, 𝔼 σ, val σ x b := by
      rw [expect_comm]
      exact expect_congr rfl fun x _ => expect_comm _ _ _
    _ ≤ 𝔼 x, 𝔼 b, (H.card / (n.factorial : ℝ) + (1 - mark (Function.Injective (z x b)))) :=
      expect_le_expect fun x _ => expect_le_expect fun b _ => iid_orbit H (z x b)
    _ = H.card / (n.factorial : ℝ) + (𝔼 b, 𝔼 x, (1 - mark (Function.Injective (z x b)))) := by
      simp only [expect_add_distrib, Fintype.expect_const]
      rw [expect_comm]
    _ ≤ _ := add_le_add le_rfl (expect_le univ_nonempty fun b _ => ties b)

end
end UFans

open Finset
open scoped BigOperators Classical

namespace UFans
noncomputable section
variable {M P : ℕ} {B : Type} [Fintype B]

-- Sort all the subslots, breaking ties as in the finite enumeration in
-- Op3013FiniteProgressModel. The first coordinate forgets the subslot.
private lemma cell_sort (d : ℕ) (rank : Fin d × B → ℕ) :
    ∃ p : Equiv.Perm (Fin d × B), ∀ x y, rank x < rank y → (p x).1 ≤ (p y).1 := by
  let u : Fin d × B ≃ Fin (d * Fintype.card B) :=
    (Equiv.prodCongr (Equiv.refl (Fin d)) (Fintype.equivFin B)).trans finProdFinEquiv
  let key : Fin d × B → ℕ ×ₗ Fin (d * Fintype.card B) := fun z => toLex (rank z, u z)
  have inj : Function.Injective key := by
    intro x y h
    apply u.injective
    exact congrArg (fun z : ℕ ×ₗ Fin (d * Fintype.card B) => (ofLex z).2) h
  have card : Fintype.card (Fin d × B) = d * Fintype.card B := by
    rw [Fintype.card_prod, Fintype.card_fin]
  letI : LinearOrder (Fin d × B) := LinearOrder.lift' key inj
  let e := (Fintype.orderIsoFinOfCardEq (Fin d × B) card).symm
  refine ⟨e.toEquiv.trans u.symm, ?_⟩
  intro x y h
  have lt : e x < e y := by
    apply e.strictMono
    change key x < key y
    exact Prod.Lex.left (u x) (u y) h
  change (e x).val / Fintype.card B ≤ (e y).val / Fintype.card B
  exact Nat.div_le_div_right (show (e x).val ≤ (e y).val from lt.le)

variable [Nonempty B]

-- Extend the local permutation by the identity off the chosen interval.
private lemma cell_shift (a : Fin M) (d : ℕ) (right : a.val+d ≤ M)
    (rank : Fin M → B → ℕ) :
    ∃ Y : Fin M → B → Fin M,
      (∀ f : Fin M → ℝ, (𝔼 x, 𝔼 b, f (Y x b)) = 𝔼 x, f x) ∧
      (∀ (x : Fin M) b, x.val < a.val ∨ a.val+d ≤ x.val → Y x b = x) ∧
      (∀ (x : Fin M) b, a.val ≤ x.val → x.val < a.val+d →
        a.val ≤ (Y x b).val ∧ (Y x b).val < a.val+d) ∧
      (∀ (x y : Fin M) b u, a.val ≤ x.val → x.val < a.val+d → a.val ≤ y.val → y.val < a.val+d →
        rank x b < rank y u → Y x b ≤ Y y u) := by
  let ins (i : Fin d) : Fin M := ⟨a.val+i.val, by omega⟩
  have inj : Function.Injective ins := by
    intro i j e
    have eq := congrArg Fin.val e
    change a.val+i.val = a.val+j.val at eq
    exact Fin.ext (Nat.add_left_cancel eq)
  have hit (x : Fin M) (lo : a.val ≤ x.val) (hi : x.val < a.val+d) :
      ∃ i, ins i = x := by
    refine ⟨⟨x.val-a.val, by omega⟩, Fin.ext ?_⟩
    change a.val+(x.val-a.val) = x.val
    omega
  let emb : (Fin d × B) ↪ (Fin M × B) :=
    ⟨fun z => (ins z.1, z.2), by
      intro x y h
      exact Prod.ext (inj (congrArg Prod.fst h)) (congrArg (fun z : Fin M × B => z.2) h)⟩
  obtain ⟨p, hp⟩ := cell_sort d (fun z : Fin d × B => rank (ins z.1) z.2)
  let Y (x : Fin M) (b : B) := (p.viaEmbedding emb (x,b)).1
  have inside (i : Fin d) (b : B) : (Y (ins i) b).val = a.val + (p (i,b)).1.val :=
    congrArg (fun z : Fin M × B => z.1.val) (p.viaEmbedding_apply emb (i,b))
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro f
    calc
      _ = 𝔼 z : Fin M × B, f (Y z.1 z.2) :=
        (eprod (fun z : Fin M × B => f (Y z.1 z.2))).symm
      _ = 𝔼 z : Fin M × B, f z.1 :=
        Fintype.expect_equiv (p.viaEmbedding emb) _ _ (fun _ => rfl)
      _ = _ := by
        rw [eprod]
        simp only [Fintype.expect_const]
  · intro x b h
    have hn : (x,b) ∉ Set.range emb := by
      rintro ⟨z,hz⟩
      have t := congrArg (fun v : Fin M × B => v.1.val) hz
      change a.val+z.1.val = x.val at t
      have lt := z.1.isLt
      omega
    exact congrArg Prod.fst (p.viaEmbedding_apply_of_notMem emb (x,b) hn)
  · intro x b lo hi
    obtain ⟨i, rfl⟩ := hit x lo hi
    rw [inside]
    have lt := (p (i,b)).1.isLt
    omega
  · intro x y b u lx hx ly hy h
    obtain ⟨i,rfl⟩ := hit x lx hx
    obtain ⟨j,rfl⟩ := hit y ly hy
    have le := hp (i,b) (j,u) h
    change (Y (ins i) b).val ≤ (Y (ins j) u).val
    rw [inside, inside]
    omega

-- Enumerate the subslots of one colour in the interval. Richness gives the
-- cardinality needed for comparison with a uniform sample from the full grid.
private lemma cell_slots (c : B → ℕ) (rich : Rich P c) (a : Fin M)
    (d : ℕ) (hd : 0 < d) (right : a.val + d ≤ M) (t : ℕ) (ht : t ≤ 1) :
    ∃ (l : ℕ) (U : Fin l → Fin M × B), 0 < l ∧ Function.Injective U ∧
      d * Fintype.card (Fin M × B) ≤ M*P*l ∧
      ∀ j, a.val ≤ (U j).1.val ∧ (U j).1.val < a.val+d ∧ c (U j).2 = t := by
  have count : Fintype.card B ≤ P * Fintype.card {b : B // c b = t} := by
    have eq : (∑ b, if c b = t then (1 : ℝ) else 0) =
        (Fintype.card {b : B // c b = t} : ℝ) := by
      rw [Fintype.card_subtype, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h := mul_le_mul_of_nonneg_left (rich.2 t ht)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card B))
    rw [mul_one, mul_left_comm, Fintype.card_mul_expect, eq] at h
    exact_mod_cast h
  have cp : 0 < Fintype.card {b : B // c b = t} := by
    by_contra! h
    have zero : Fintype.card {b : B // c b = t} = 0 := by omega
    rw [zero, mul_zero] at count
    exact (Nat.not_lt_of_ge count) (Fintype.card_pos (α := B))
  let l := Fintype.card (Fin d × {b : B // c b = t})
  let e : Fin l ≃ Fin d × {b : B // c b = t} := (Fintype.equivFin _).symm
  let U (j : Fin l) : Fin M × B :=
    (⟨a.val + (e j).1.val, by have := (e j).1.isLt; omega⟩, (e j).2.val)
  have size : l = d * Fintype.card {b : B // c b = t} := by
    unfold l
    rw [Fintype.card_prod, Fintype.card_fin]
  refine ⟨l, U, ?_, ?_, ?_, ?_⟩
  · rw [size]
    exact Nat.mul_pos hd cp
  · intro i j eq
    apply e.injective
    have first := congrArg (fun z : Fin M × B => z.1.val) eq
    change a.val+(e i).1.val = a.val+(e j).1.val at first
    exact Prod.ext (Fin.ext (Nat.add_left_cancel first)) (Subtype.ext (congrArg Prod.snd eq))
  · rw [size, Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ d * (M * (P * Fintype.card {b : B // c b = t})) :=
        Nat.mul_le_mul_left d (Nat.mul_le_mul_left M count)
      _ = _ := by ring
  · intro j
    have lt := (e j).1.isLt
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left lt _, (e j).2.property⟩

private lemma cell_density {l d : ℕ} (hd : 0 < d) (hl : 0 < l)
    (Y : Fin M → B → Fin M) (unif : ∀ f : Fin M → ℝ, (𝔼 x, 𝔼 b, f (Y x b)) = 𝔼 x, f x)
    (U : Fin l → Fin M × B) (inj : Function.Injective U)
    (vol : d * Fintype.card (Fin M × B) ≤ M*P*l) (f : Fin M → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 j, f (Y (U j).1 (U j).2)) ≤ ((M : ℝ)*P/d)*(𝔼 x, f x) := by
  let F (z : Fin M × B) := f (Y z.1 z.2)
  have eq : (𝔼 z, F z) = 𝔼 x, f x := (eprod F).trans (unif f)
  have s : (∑ j, F (U j)) ≤ ∑ z, F z := by
    calc
      _ = ∑ z ∈ univ.image U, F z := by rw [sum_image inj.injOn]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hf _)
  rw [← Fintype.card_mul_expect (fun j => F (U j)), Fintype.card_fin,
    ← Fintype.card_mul_expect F, eq] at s
  have v : (d : ℝ) * Fintype.card (Fin M × B) ≤ (M : ℝ)*P*l := by exact_mod_cast vol
  have fn : 0 ≤ 𝔼 x, f x := expect_nonneg fun x _ => hf x
  refine le_of_mul_le_mul_left ?_ (show 0 < (l : ℝ) by positivity)
  refine s.trans ?_
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (show 0 < (d : ℝ) by positivity)]
  linarith only [mul_le_mul_of_nonneg_right v fn]

lemma move_cell [NeZero M] [NeZero P] (c : B → ℕ) (rich : Rich P c) (a : Fin M)
    (d : ℕ) (hd : 0 < d) (right : a.val + d ≤ M) (flag : ℕ) (flagle : flag ≤ 1) :
    ∃ (Y : Fin M → B → Fin M) (l : ℕ) (_ : NeZero l) (Z : Fin l → Fin M),
     (∀ (f : Fin M → ℝ), (𝔼 x, 𝔼 b, f (Y x b)) = 𝔼 x, f x) ∧
     (∀ (f : Fin M → ℝ), (∀ x, 0 ≤ f x) →
       (𝔼 b, f (Z b)) ≤ ((M:ℝ)*P/d)*(𝔼 x, f x)) ∧
     (∀ (x : Fin M) b, x.val < a.val ∨ a.val+d ≤ x.val → Y x b = x) ∧
     (∀ x y b u, x < y → c b = c u → Y x b ≤ Y y u) ∧
     (∀ x b u, c b = flag → a < x → Z u ≤ Y x b) ∧
     (∀ x b u, x < a → Y x b < Z u) := by
  let t := 1-flag
  have ne : t ≠ flag := by unfold t; omega
  let rank (x : Fin M) (b : B) := x.val + (if c b = flag then d else 0)
  obtain ⟨Y, unif, idle, stay, sorted⟩ := cell_shift a d right rank
  obtain ⟨l, U, hl, inj, vol, slots⟩ := cell_slots c rich a d hd right t (by unfold t; omega)
  let Z (j : Fin l) := Y (U j).1 (U j).2
  have rangeZ (j : Fin l) : a.val ≤ (Z j).val ∧ (Z j).val < a.val+d :=
    stay _ _ (slots j).1 (slots j).2.1
  have bounds (x : Fin M) (b : B) :
      ((x.val < a.val ∨ a.val+d ≤ x.val) ∧ (Y x b).val = x.val) ∨
      (a.val ≤ x.val ∧ x.val < a.val+d ∧ a.val ≤ (Y x b).val ∧ (Y x b).val < a.val+d) := by
    by_cases h : x.val < a.val ∨ a.val+d ≤ x.val
    · exact Or.inl ⟨h, congrArg Fin.val (idle x b h)⟩
    · exact Or.inr ⟨by omega, by omega, stay x b (by omega) (by omega)⟩
  refine ⟨Y, l, ⟨hl.ne'⟩, Z, unif, cell_density hd hl Y unif U inj vol, idle, ?_, ?_, ?_⟩
  · intro x y b u xy same
    by_cases both : a.val ≤ x.val ∧ y.val < a.val+d
    · apply sorted x y b u both.1 (by omega) (by omega) both.2
      simp only [rank, same]
      omega
    have lx := bounds x b
    have ly := bounds y u
    omega
  · intro x b j hb ax
    by_cases late : a.val+d ≤ x.val
    · rw [idle x b (Or.inr late)]
      have h := rangeZ j
      omega
    obtain ⟨lo, hi, col⟩ := slots j
    apply sorted (U j).1 x (U j).2 b lo hi (by omega) (by omega)
    simp only [rank, col, if_neg ne, if_pos hb]
    omega
  · intro x b j xa
    rw [idle x b (Or.inl xa)]
    have h := rangeZ j
    omega

end
end UFans

open Finset UBound
open scoped BigOperators Classical
namespace UFans
noncomputable section
variable {n M D P : ℕ} {B : Type} [Fintype B] [Nonempty B]

lemma full (H : Fam n) (x y c : Fin n → ℕ)
    (same : ∀ i j, c i = c j → x i < x j → y i ≤ y j) :
    mark (Forced H x c) ≤ Cover H y := by
  unfold Cover mark
  split_ifs with h k
  · exact le_rfl
  · exfalso
    apply k
    intro inj
    obtain ⟨w,hw⟩ := UChart.order_of_positions y inj
    refine ⟨w,h.2 w ?_,hw⟩
    intro i j ij
    rw [hw]
    constructor
    · intro lt
      rcases lt_trichotomy (x j) (x i) with l|l|l
      · exact (lt.not_ge (same j i ij.symm l)).elim
      · exact (lt.ne (congrArg y (h.1 l).symm)).elim
      exact l
    intro lt
    exact lt_of_le_of_ne (same i j ij lt) fun e => lt.ne (congrArg x (inj e))
  all_goals norm_num

lemma mark_nn (p : Prop) : 0 ≤ mark p := by unfold mark; split_ifs <;> norm_num
lemma gate_nn (H : Fam n) (x : Fin n → Fin M) : 0 ≤ gate M H x := mark_nn _

lemma gated (H : Fam n) (c : B → ℕ) (x : Fin n → Fin M) :
    0 ≤ prob M H c x ∧ prob M H c x ≤ gate M H x ∧ gate M H x ≤ 1 := by
  refine ⟨expect_nonneg fun _ _ => mark_nn _,?_,by unfold gate Cover mark; split_ifs <;> norm_num⟩
  rw [← Fintype.expect_const (ι := Fin n → B) (gate M H x)]
  exact expect_le_expect fun b _ => full _ _ _ _ (fun i j _ lt => lt.le)

lemma gate_unit (H : Fam n) (c : B → ℕ) (x : Fin n → Fin M) :
    gate M H x * prob M H c x = prob M H c x := by
  have z := gated H c x
  by_cases h : gate M H x = 0
  · rw [h,zero_mul]
    exact le_antisymm z.1 (z.2.1.trans h.le)
  have t : gate M H x = 1 := by
    unfold gate Cover mark at *
    split_ifs at h ⊢ <;> simp_all
  rw [t, one_mul]

lemma product_preserve {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    (Y : A → B → A) (law : ∀ f : A → ℝ, (𝔼 x, 𝔼 b, f (Y x b)) = 𝔼 x, f x)
    (f : (ι → A) → ℝ) :
    (𝔼 x : ι → A, 𝔼 b : ι → B, f (fun i => Y (x i) (b i))) = 𝔼 x, f x := by
  let R (S : Finset ι) (x : ι → A) (b : ι → B) := mix S (fun i => Y (x i) (b i)) x
  have main (S : Finset ι) : (𝔼 x, 𝔼 b, f (R S x b)) = 𝔼 x, f x := by
    induction S using Finset.induction_on with
    | empty =>
      have emp (x b) : R ∅ x b = x := by funext i; simp [R,mix]
      simp only [emp,Fintype.expect_const]
    | @insert i S hi ih =>
      rw [← ih, ← avupd i (fun x => 𝔼 b, f (R (insert i S) x b)),
        ← avupd i (fun x => 𝔼 b, f (R S x b))]
      refine expect_congr rfl fun x _ => ?_
      rw [expect_comm,expect_comm _ _ (fun a b => f (R S (Function.update x i a) b))]
      rw [← avupd i (fun b => 𝔼 a, f (R (insert i S) (Function.update x i a) b)),
        ← avupd i (fun b => 𝔼 a, f (R S (Function.update x i a) b))]
      refine expect_congr rfl fun b _ => ?_
      let g (a : A) := f (Function.update (R S x b) i a)
      have lhs (a : A) (j : B) :
          R (insert i S) (Function.update x i a) (Function.update b i j) =
          Function.update (R S x b) i (Y a j) := by
        funext l
        by_cases hl : l = i
        · subst l; simp [R,mix]
        simp [R,mix,hl]
      have rhs (a : A) (j : B) : R S (Function.update x i a) (Function.update b i j) =
          Function.update (R S x b) i a := by
        funext l
        by_cases hl : l = i
        · subst l; simp [R,mix,hi]
        simp [R,mix,hl]
      simp only [lhs,rhs,Fintype.expect_const]
      rw [expect_comm]
      exact law g
  have all (x b) : R univ x b = (fun i => Y (x i) (b i)) := by funext i; simp [R,mix]
  simpa only [all] using main univ


-- There is a free interval adjacent to some specified cell, possibly after reversal.
lemma vacant {r d : ℕ} (hd : 0 < d) (fit : (r+1)*d ≤ M)
    {S : Pool n} (ps : 0 < S.card) (sz : S.card ≤ r) (x : Fin n → Fin M)
    (inj : ∀ i ∈ S, ∀ j ∈ S, x i = x j → i = j) :
    ∃ i ∈ S, ∃ R : Equiv.Perm (Fin M), (R = 1 ∨ R = Fin.revPerm) ∧
      (R (x i)).val + d ≤ M ∧ ∀ j ∈ S.erase i, (R (x j)).val < (R (x i)).val ∨
        (R (x i)).val + d ≤ (R (x j)).val := by
  obtain ⟨t,ht,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image (fun j => (x j).val / d)).card < (range (r+1)).card by
      rw [card_range]; exact card_image_le.trans_lt (by omega))
  let a := t*d
  have endpt : a+d ≤ M := by
    unfold a
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ (mem_range.mp ht)).trans fit
  have avoid (i) (h : i ∈ S) : (x i).val < a ∨ a+d ≤ (x i).val := by
    by_cases lt : (x i).val < a
    · exact Or.inl lt
    right
    by_contra! low
    apply miss
    refine mem_image.mpr ⟨i,h,?_⟩
    exact Nat.div_eq_of_lt_le (le_of_not_gt lt) (by simpa only [Nat.succ_mul] using low)
  let T := S.filter (fun i => (x i).val < a)
  by_cases some : T.Nonempty
  · obtain ⟨i,hi,best⟩ := T.exists_max_image x some
    obtain ⟨is,ia⟩ := mem_filter.mp hi
    refine ⟨i,is,1,Or.inl rfl,by change (x i).val + d ≤ M; omega,?_⟩
    intro j hj
    obtain ⟨ji,js⟩ := mem_erase.mp hj
    change (x j).val < (x i).val ∨ (x i).val+d ≤ (x j).val
    rcases avoid j js with ja|ja
    · exact Or.inl (lt_of_le_of_ne (best j (mem_filter.mpr ⟨js,ja⟩)) (fun h => ji (inj j js i is (Fin.ext h))))
    right; omega
  obtain ⟨i,is,best⟩ := S.exists_min_image x (card_pos.mp ps)
  have ia := (avoid i is).resolve_left (fun lt => some ⟨i,mem_filter.mpr ⟨is,lt⟩⟩)
  refine ⟨i,is,Fin.revPerm,Or.inr rfl,?_,?_⟩
  · change M - ((x i).val+1) + d ≤ M
    omega
  intro j hj
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  have strict : (x i).val < (x j).val :=
    lt_of_le_of_ne (best j js) fun e => ji (inj j js i is (Fin.ext e.symm))
  left
  change M - ((x j).val+1) < M - ((x i).val+1)
  omega

lemma output_map {l : ℕ} [NeZero l] (c : B → ℕ) (Y : Fin M → B → Fin M)
    (Z : Fin l → Fin M) (a : Fin M) (flag : ℕ)
    (mono : ∀ x y b u, x < y → c b = c u → Y x b ≤ Y y u)
    (after : ∀ x b u, c b = flag → a < x → Z u ≤ Y x b)
    (before : ∀ x b u, x < a → Y x b < Z u)
    (R : Equiv.Perm (Fin M)) (rev : R = 1 ∨ R = Fin.revPerm)
    (i : Fin n) (x : Fin n → Fin M) (b : Fin n → B) (u : Fin l)
    (xi : R (x i) = a) (bi : c (b i) = flag) :
    ∀ j k, c (b j) = c (b k) → x j < x k →
      let z := Function.update (fun j => R.symm (Y (R (x j)) (b j))) i (R.symm (Z u))
      z j ≤ z k := by
  let z := Function.update (fun j => Y (R (x j)) (b j)) i (Z u)
  have base (j k) (h : c (b j) = c (b k)) (jk : R (x j) < R (x k)) : z j ≤ z k := by
    by_cases ji : j = i
    · subst j
      have ki : k ≠ i := by rintro rfl; exact jk.ne rfl
      simp only [z, Function.update_self, Function.update_of_ne ki]
      exact after _ _ _ (h.symm.trans bi) (xi ▸ jk)
    by_cases ki : k = i
    · subst k
      simp only [z, Function.update_self, Function.update_of_ne ji]
      exact (before _ _ _ (xi ▸ jk)).le
    simp only [z, Function.update_of_ne ji, Function.update_of_ne ki]
    exact mono _ _ _ _ jk h
  intro j k h jk
  have eq : Function.update (fun j => R.symm (Y (R (x j)) (b j))) i (R.symm (Z u)) =
      fun j => R.symm (z j) := by
    funext j
    by_cases ji : j = i
    · subst j; simp [z]
    simp [z,ji]
  dsimp only
  rw [eq]
  rcases rev with rfl|rfl
  · exact base j k h jk
  exact Fin.rev_le_rev.mpr (base k j h.symm (Fin.rev_lt_rev.mpr jk))

end
end UFans

open Finset UBound
open scoped BigOperators Classical
namespace UFans
noncomputable section
variable {n M D P : ℕ} {B : Type} [Fintype B] [Nonempty B]
  [NeZero M] [NeZero P]

def fixed (H : Fam n) (c : B → ℕ) (i : Fin n) (flag : ℕ)
    (x : Fin n → Fin M) (b : Fin n → B) : ℝ :=
  if c (b i) = flag then mark (Forced H (fun j => (x j).val) (fun j => c (b j))) else 0

lemma prod_rev (Y : Fin M → B → Fin M) (R : Equiv.Perm (Fin M))
    (law : ∀ f : Fin M → ℝ, (𝔼 x, 𝔼 b, f (Y x b)) = 𝔼 x, f x)
    (f : Fin M → ℝ) :
    (𝔼 x, 𝔼 b, f (R.symm (Y (R x) b))) = 𝔼 x, f x := by
  calc
    _ = 𝔼 x, 𝔼 b, f (R.symm (Y x b)) := Fintype.expect_equiv R _ _ (fun _ => rfl)
    _ = _ := (law (fun x => f (R.symm x))).trans (Fintype.expect_equiv R.symm _ _ (fun _ => rfl))

lemma gate_update (H : Fam n) (T : Pool n) (i : Fin n) (hi : i ∉ T) (x : Fin n → Fin M) :
    (𝔼 y, 𝔼 z, gate M H (Function.update (mix T x y) i z)) = pin T (gate M H) x := by
  have eq (y z) : Function.update (mix T x y) i z = mix T x (Function.update y i z) := by
    funext j
    by_cases e : j = i
    · subst j; simp [mix,hi]
    simp [mix,e]
  simp only [eq]
  exact avupd i (fun y => gate M H (mix T x y))

lemma move_one (H : Fam n) (c : B → ℕ) (rich : Rich P c) (S : Pool n)
    (i : Fin n) (hi : i ∈ S) (x : Fin n → Fin M) (d : ℕ) (hd : 0 < d)
    (R : Equiv.Perm (Fin M)) (rev : R = 1 ∨ R = Fin.revPerm)
    (right : (R (x i)).val+d ≤ M) (avoid : ∀ j ∈ S.erase i,
      (R (x j)).val < (R (x i)).val ∨ (R (x i)).val + d ≤ (R (x j)).val)
    (flag : ℕ) (flagle : flag ≤ 1) :
    (𝔼 y, 𝔼 b, fixed H c i flag (mix S x y) b) ≤
      ((M:ℝ)*P/d)*pin (S.erase i) (gate M H) x := by
  obtain ⟨Y,l,hl,Z,law,dens,stay,mono,after,before⟩ :=
    move_cell c rich (R (x i)) d hd right flag flagle
  let V (a : Fin M) (j : B) := R.symm (Y (R a) j)
  let T := S.erase i
  let f (v : Fin n → Fin M) (z : Fin M) := gate M H (Function.update (mix T x v) i z)
  let u (y : Fin n → Fin M) (b : Fin n → B) := fun j => V (y j) (b j)
  have each (y : Fin n → Fin M) (b : Fin n → B) (p : Fin l) :
      fixed H c i flag (mix S x y) b ≤ f (u y b) (R.symm (Z p)) := by
    unfold fixed
    split_ifs with bi
    · let t := mix S x y
      have xi : R (t i) = R (x i) := by simp [t,mix,hi]
      have lift := output_map c Y Z (R (x i)) flag mono after before R rev i t b p xi bi
      have eq : Function.update (fun j => V (t j) (b j)) i (R.symm (Z p)) =
          Function.update (mix T x (u y b)) i (R.symm (Z p)) := by
        funext j
        by_cases ji : j = i
        · subst j; simp
        by_cases js : j ∈ S
        · have jt : j ∈ T := mem_erase.mpr ⟨ji,js⟩
          simp [ji,t,mix,jt,js,V,stay _ _ (avoid j jt)]
        have jt : j ∉ T := fun h => js (mem_erase.mp h).2
        simp [ji,t,mix,js,jt,u]
      unfold f gate
      rw [← eq]
      exact full _ _ _ _ lift
    exact gate_nn _ _
  have estimate (y b) : fixed H c i flag (mix S x y) b ≤
      ((M:ℝ)*P/d)*(𝔼 z, f (u y b) z) := by
    have q := dens (fun z => f (u y b) (R.symm z)) (fun _ => gate_nn _ _)
    rw [Fintype.expect_equiv R.symm _ (f (u y b)) (fun _ => rfl)] at q
    exact le_trans (le_expect univ_nonempty (fun p _ => each y b p)) q
  refine (expect_le_expect (fun y _ => expect_le_expect fun b _ => estimate y b)).trans ?_
  have law' := product_preserve V (prod_rev Y R law) (fun v => 𝔼 z, f v z)
  change (𝔼 y, 𝔼 b, 𝔼 z, f (u y b) z) = _ at law'
  simp only [← mul_expect, law']
  rw [show (𝔼 v, 𝔼 z, f v z) = pin T (gate M H) x from
    gate_update H T i (notMem_erase _ _) x]

lemma move_bound {r d : ℕ} (hd : 0 < d) (size : M = (r+1)*d) {a : ℝ} (ha : 0 ≤ a)
    (H : Fam n) {c : B → ℕ} (rich : Rich P c) :
    Move r (2*((r:ℝ)+1)*P) a (gate M H) (prob M H c) := by
  intro S ps sz x
  by_cases inj : ∀ i ∈ S, ∀ j ∈ S, x i = x j → i = j
  · obtain ⟨i,hi,R,rev,right,avoid⟩ := vacant hd size.ge ps sz x inj
    refine ⟨S.erase i, erase_subset _ _, card_erase_lt_of_mem hi,?_⟩
    have decomp (y : Fin n → Fin M) (b : Fin n → B) :
        mark (Forced H (fun j => (y j).val) (fun j => c (b j))) =
        fixed H c i 0 y b + fixed H c i 1 y b := by
      rcases (show c (b i) = 0 ∨ c (b i) = 1 by have := rich.1 (b i); omega) with t|t <;>
        simp [fixed,t]
    have h := move_one H c rich S i hi x d hd R rev right avoid
    have rat : (M:ℝ)*P/d = ((r:ℝ)+1)*P := by rw [size]; push_cast; field_simp
    unfold pin prob
    simp only [decomp,expect_add_distrib]
    have both := add_le_add (h 0 (by decide)) (h 1 le_rfl)
    rw [rat] at both
    unfold pin at both
    linarith only [both,ha]
  refine ⟨∅, empty_subset _, by simpa using ps,?_⟩
  have miss (y : Fin n → Fin M) (b : Fin n → B) :
      ¬ Forced H (fun j => (mix S x y j).val) (fun j => c (b j)) := by
    intro h
    apply inj
    intro i hi j hj e
    exact h.1 (by simp [mix,hi,hj,e])
  have nn : 0 ≤ pin ∅ (gate M H) x := expect_nonneg fun _ _ => gate_nn _ _
  unfold prob
  rw [show pin S (fun y => 𝔼 b : Fin n → B, mark (Forced H (fun j => (y j).val)
      (fun j => c (b j)))) x = 0 by
    simp only [pin, mark, if_neg (miss _ _), Fintype.expect_const]]
  positivity

end
end UFans

open Finset UBound
open scoped BigOperators Classical
namespace UFans
noncomputable section
variable {n M P W : ℕ} {B : Type} [Fintype B] [Nonempty B]
    [NeZero M] [NeZero P] [NeZero W]

lemma gate_mean (H : Fam n) :
    (𝔼 x, gate M H x) ≤ H.card / (n.factorial:ℝ) + (n:ℝ)^2 / M := by
  simpa only [Fintype.expect_const,gate] using iid_cover H (fun i : Fin M => fun _ : Unit => i.val)
    (fun _ _ _ h => h)

lemma carry (H : Fam n) (c : B → ℕ) (x : Fin n → Fin M)
    (Y : Fin M → Fin W → ℕ) (mono : ∀ i j, i < j → ∀ a b, Y i a < Y j b) :
    prob M H c x ≤ 𝔼 b : Fin n → Fin W × B, Cover H (fun i => score Y c (x i) (b i)) := by
  let p := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin W) (fun _ => B)
  let f (b : Fin n → Fin W × B) := Cover H (fun i => score Y c (x i) (b i))
  calc
    _ = 𝔼 _ : Fin n → Fin W, prob M H c x := (Fintype.expect_const _).symm
    _ ≤ 𝔼 a : Fin n → Fin W, 𝔼 b : Fin n → B, f (fun i => (a i,b i)) := by
      refine expect_le_expect fun a _ => expect_le_expect fun b _ => full _ _ _ _ ?_
      intro i j eq lt
      change Y (x i) (a i) + c (b i) * W ≤ Y (x j) (a j) + c (b j) * W
      rw [eq]
      exact Nat.add_le_add_right (mono _ _ lt _ _).le _
    _ = 𝔼 a : (Fin n → Fin W) × (Fin n → B), f (fun i => (a.1 i,a.2 i)) :=
      (eprod (fun a : (Fin n → Fin W) × (Fin n → B) => f (fun i => (a.1 i,a.2 i)))).symm
    _ = _ := Fintype.expect_equiv p.symm _ _ fun _ => rfl

lemma output_mean (H : Fam n) (c : B → ℕ)
    (Y : Fin M → Fin W → ℕ) (mono : ∀ i j, i < j → ∀ a b, Y i a < Y j b) :
    (𝔼 x : Fin n → Fin M, 𝔼 b : Fin n → Fin W × B, (Cover H (fun i => score Y c (x i) (b i)))^2) ≤
      H.card / (n.factorial:ℝ) + (n:ℝ)^2 / M := by
  have eq (t) : (Cover H t)^2 = Cover H t := by unfold Cover mark; split <;> norm_num
  simp only [eq]
  exact iid_cover H (score Y c) (fun b i j lt => Nat.add_lt_add_right (mono i j lt _ _) _)

end
end UFans

open UFans

theorem ulam_trace_bias {e : ℝ} (he : 0 < e) (P : ℕ) [NeZero P] :
    ∃ a : ℝ, 0 < a ∧ ∃ m : ℕ, 0 < m ∧
      ∀ (M : ℕ) [NeZero M], m ∣ M →
      ∀ {n : ℕ} (H : Fam n),
      H.card / (n.factorial:ℝ) + (n:ℝ)^2 / M ≤ a →
      ∀ {B : Type} [Fintype B] [Nonempty B] (c : B → ℕ), Rich P c →
      (𝔼 x, prob M H c x) ≤ 8*e*(H.card / (n.factorial:ℝ) + (n:ℝ)^2 / M) := by
  obtain ⟨k,kp,L,Ln,build⟩ := ulam_trace_phases he P
  obtain ⟨r,hr⟩ := exists_nat_gt (L/e)
  have large : L ≤ e*r := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hr).le
  have pp := NeZero.pos P
  obtain ⟨a,ap,reduce⟩ := ulam_trace_truncation he Ln large
    (show 0 < 2*((r:ℝ)+1)*P by positivity)
  refine ⟨a,ap,k*((k+3)*(r+1)),by positivity,?_⟩
  intro M nz hM n H small B _ _ c rich
  obtain ⟨l,ml⟩ := hM
  have mp := Nat.pos_of_ne_zero (NeZero.ne M)
  have lp : 0 < l := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at ml; omega
  let N := (r+1)*l
  haveI : NeZero N := ⟨by unfold N; positivity⟩
  have sz : M = k*((k+3)*N) := by rw [ml]; unfold N; ring
  have size : M = (r+1)*(k*((k+3)*l)) := by rw [ml]; ring
  clear ml
  subst M
  obtain ⟨W,w,Y,mono,cost⟩ := build N
  let m := k*((k+3)*N)
  have h := reduce (fun s => score (Y s) c) (cost c rich)
    (gate m H) (prob m H c) (fun _ => Cover H)
    (gated H c) (gate_unit H c) ((gate_mean H).trans small)
    (move_bound (by positivity) size ap.le H rich)
    (fun x => le_expect univ_nonempty (fun s _ => carry H c x (Y s) (mono s)))
  refine h.trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (gate_mean H) (by positivity))
    (mul_le_mul_of_nonneg_left
      (expect_le univ_nonempty (fun s _ => output_mean H c (Y s) (mono s))) (by positivity))) ?_
  exact le_of_eq (by ring)
