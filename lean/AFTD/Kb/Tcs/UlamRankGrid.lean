import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_rank_grid

Topic: combinatorics   Node: af4d606fe512

Provenance: helper lemma. IN-3847, OP-4544. Rank grid variant of Sections 3–6 of state/campaigns/ulam_anticode_conjecture/coupling.md. Partial resolution of arXiv:2403.02276 Conjecture 1 in the direction of arXiv:2612.40620 Section 6 Problem 2.

Consider two random sets of at most K marked labels with B colors assigned to the labels on each side. Assume the joint law satisfies the given additive correlation bound for events, and any two fixed distinct labels have probability at most p of being both marked with equal colors on either side. Under the displayed inequalities the event of a common set of 2k marks with comparable color pairs has mass at most 1/16.
-/

set_option maxHeartbeats 1200000
namespace UGrid
open Finset
open scoped Classical

-- Each level contributes the square of its size, including the diagonal.
private lemma equal_pairs {n d : ℕ} (L : Finset (Fin n)) (f : Fin n → ℕ)
    (small : ∀ i ∈ L, f i < d) :
    L.card^2 ≤ d*((L ×ˢ L).filter fun z => f z.1 = f z.2).card := by
  let F (r : ℕ) := L.filter fun i => f i = r
  let C := (L ×ˢ L).filter fun z => f z.1 = f z.2
  have total : ∑ r ∈ range d, (F r).card = L.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter L (range d) f,
      filter_true_of_mem (fun i hi => mem_range.mpr (small i hi))]
  have pairs : ∑ r ∈ range d, (F r).card^2 ≤ C.card := by
    calc
      _ = ∑ r ∈ range d, (C.filter fun z => f z.1 = r).card := by
        refine sum_congr rfl fun r _ => ?_
        rw [sq, ← card_product]
        apply congrArg card
        apply Finset.ext
        rintro ⟨i,j⟩
        simp only [F,C,mem_product,mem_filter]
        constructor
        · rintro ⟨⟨hi,ei⟩,hj,ej⟩
          exact ⟨⟨⟨hi,hj⟩,ei.trans ej.symm⟩,ei⟩
        · rintro ⟨⟨⟨hi,hj⟩,e⟩,ei⟩
          exact ⟨⟨hi,ei⟩,hj,e.symm.trans ei⟩
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter C (range d) (fun z => f z.1)]
        exact card_filter_le _ _
  have cs := sq_sum_le_card_mul_sum_sq (s := range d) (f := fun r => (F r).card)
  rw [total,card_range,Nat.cast_id] at cs
  exact cs.trans (Nat.mul_le_mul_left d pairs)

lemma path {n B k : ℕ} (bp : 0 < B) (kp : 0 < k) (L : Finset (Fin n))
    (a b : Fin n → Fin B)
    (mono : ∀ i ∈ L, ∀ j ∈ L,
      (a i ≤ a j ∧ b i ≤ b j) ∨ (a j ≤ a i ∧ b j ≤ b i))
    (sz : 4*B ≤ k) (big : k ≤ L.card) :
    k^2 ≤ 4*B*((L ×ˢ L).filter fun z =>
      z.1 ≠ z.2 ∧ a z.1 = a z.2 ∧ b z.1 = b z.2).card := by
  let f (i : Fin n) := (a i).val + (b i).val
  let C := (L ×ˢ L).filter fun z => f z.1 = f z.2
  let D := (L ×ˢ L).filter fun z => z.1 ≠ z.2 ∧ a z.1 = a z.2 ∧ b z.1 = b z.2
  have small (i) (_ : i ∈ L) : f i < 2*B-1 := by
    have ha := (a i).isLt
    have hb := (b i).isLt
    unfold f
    omega
  have cover : C ⊆ L.image (fun i => (i,i)) ∪ D := by
    rintro ⟨i,j⟩ h
    obtain ⟨mem,eq⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp mem
    by_cases same : i = j
    · subst j
      exact mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩)
    have agree : a i = a j ∧ b i = b j := by
      change (a i).val + (b i).val = (a j).val + (b j).val at eq
      rcases mono i hi j hj with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        constructor <;> apply Fin.ext <;> omega
    exact mem_union_right _ (mem_filter.mpr ⟨mem,same,agree⟩)
  have count : C.card ≤ L.card + D.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl))
  have upper : L.card^2 < 2*B*(L.card + D.card) := by
    have fewer : 2*B-1 < 2*B := Nat.sub_lt (by positivity) (by decide)
    have pos : 0 < L.card + D.card := (kp.trans_le big).trans_le (Nat.le_add_right _ _)
    exact ((equal_pairs L f small).trans (Nat.mul_le_mul_left _ count)).trans_lt
      (Nat.mul_lt_mul_of_pos_right fewer pos)
  have lower := Nat.mul_le_mul_right L.card (sz.trans big)
  refine (Nat.pow_le_pow_left big 2).trans ?_
  change L.card^2 ≤ 4*B*D.card
  nlinarith only [upper,lower]

end UGrid

namespace UGrid
open Finset
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n B K k : ℕ}

noncomputable def pr (P : α → ℝ) (E : α → Prop) : ℝ :=
  ∑ x, if E x then P x else 0

noncomputable def joint (W : α → β → ℝ) (E : α → β → Prop) : ℝ :=
  ∑ x, ∑ y, if E x y then W x y else 0

def Mix (P : α → ℝ) (Q : β → ℝ) (W : α → β → ℝ) (ρ : ℝ) : Prop :=
  ∀ (E : α → Prop) (D : β → Prop),
    joint W (fun x y => E x ∧ D y) ≤ pr P E * pr Q D + ρ * (pr P E + pr Q D)

private lemma pr_nn {P : α → ℝ} (pn : ∀ x, 0 ≤ P x) (E : α → Prop) : 0 ≤ pr P E := by
  exact sum_nonneg fun x _ => by split <;> simp [pn]

private lemma weight {P : α → ℝ} (pn : ∀ x, 0 ≤ P x) (unit : ∑ x, P x = 1)
    (S : α → Finset (Fin n)) (cap : ∀ x, (S x).card ≤ K) (I : Finset (Fin n)) :
    ∑ i ∈ I, pr P (fun x => i ∈ S x) ≤ K := by
  unfold pr
  rw [sum_comm]
  calc
    _ ≤ ∑ x, K * P x := by
      refine sum_le_sum fun x _ => ?_
      refine le_trans (le_of_eq (b := ∑ _i ∈ I.filter (fun i => i ∈ S x), P x) ?_) ?_
      · rw [sum_filter]
        exact sum_congr rfl fun i _ => by by_cases h : i ∈ S x <;> simp [h]
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pn _)
      exact_mod_cast (card_le_card (show I.filter (fun i => i ∈ S x) ⊆ S x from
        fun i hi => (mem_filter.mp hi).2)).trans (cap x)
    _ = _ := by rw [← mul_sum,unit,mul_one]

private lemma count {ι : Type} (I : Finset ι) (W : α → β → ℝ)
    (E : ι → α → Prop) (D : ι → β → Prop) :
    (∑ x, ∑ y, ((I.filter (fun i => E i x ∧ D i y)).card:ℝ) * W x y) =
      ∑ i ∈ I, joint W (fun x y => E i x ∧ D i y) := by
  unfold joint
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun y _ => ?_
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : E i x ∧ D i y <;> simp [h]

def Collide (S : α → Finset (Fin n)) (a : α → Fin n → Fin B)
    (i j : Fin n) (x : α) : Prop := i ∈ S x ∧ j ∈ S x ∧ a x i = a x j

def Path (S : α → Finset (Fin n)) (T : β → Finset (Fin n))
    (a : α → Fin n → Fin B) (b : β → Fin n → Fin B) (k : ℕ) (x : α) (y : β) : Prop :=
  ∃ L ⊆ S x ∩ T y, 2*k ≤ L.card ∧
  ∀ i ∈ L, ∀ j ∈ L, (a x i ≤ a x j ∧ b y i ≤ b y j) ∨ (a x j ≤ a x i ∧ b y j ≤ b y i)

private lemma cover (S T I : Finset (Fin n)) (a b : Fin n → Fin B)
    (bp : 0 < B) (kp : 0 < k) (sz : 4*B ≤ k)
    (L : Finset (Fin n)) (sub : L ⊆ S ∩ T) (big : 2*k ≤ L.card)
    (mono : ∀ i ∈ L, ∀ j ∈ L, (a i ≤ a j ∧ b i ≤ b j) ∨ (a j ≤ a i ∧ b j ≤ b i)) :
    k^2 ≤ k * ((univ \ I).filter fun i => i ∈ S ∧ i ∈ T).card +
      4*B*(((I ×ˢ I).filter fun z => z.1 ≠ z.2).filter fun z =>
        (z.1 ∈ S ∧ z.2 ∈ S ∧ a z.1 = a z.2) ∧ (z.1 ∈ T ∧ z.2 ∈ T ∧ b z.1 = b z.2)).card := by
  by_cases light : k ≤ (L \ I).card
  · have sb : L \ I ⊆ (univ \ I).filter fun i => i ∈ S ∧ i ∈ T := by
      intro i hi
      obtain ⟨il,ni⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ni⟩,mem_inter.mp (sub il)⟩
    rw [sq]
    exact (Nat.mul_le_mul_left k (light.trans (card_le_card sb))).trans (Nat.le_add_right _ _)
  have lg : k ≤ (L ∩ I).card := by
    have := card_sdiff_add_card_inter L I
    omega
  refine (path bp kp (L ∩ I) a b
    (fun i hi j hj => mono i (mem_inter.mp hi).1 j (mem_inter.mp hj).1) sz lg).trans
    (le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (Nat.le_add_left _ _))
  intro z hz
  obtain ⟨zin,diff,ax,by'⟩ := mem_filter.mp hz
  obtain ⟨lh,rh⟩ := mem_product.mp zin
  obtain ⟨ll,li⟩ := mem_inter.mp lh
  obtain ⟨rl,ri⟩ := mem_inter.mp rh
  obtain ⟨ls,lt⟩ := mem_inter.mp (sub ll)
  obtain ⟨rs,rt⟩ := mem_inter.mp (sub rl)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨li,ri⟩,diff⟩,
    ⟨ls,rs,ax⟩,⟨lt,rt,by'⟩⟩

variable {P : α → ℝ} {Q : β → ℝ} {W : α → β → ℝ} {ρ p δ : ℝ}
private lemma mass {ι : Type} (pn : ∀ x, 0 ≤ P x) (qn : ∀ y, 0 ≤ Q y)
    (rn : 0 ≤ ρ) (mix : Mix P Q W ρ) (I : Finset ι)
    (E : ι → α → Prop) (D : ι → β → Prop)
    {v : ℝ} (pp : 0 ≤ p) (rare : ∀ i ∈ I, pr P (E i) ≤ p)
    (le : ∑ i ∈ I, pr P (E i) ≤ v) (ld : ∑ i ∈ I, pr Q (D i) ≤ v) :
    ∑ x, ∑ y, ((I.filter fun i => E i x ∧ D i y).card:ℝ)*W x y ≤
       (p+2*ρ)*v := by
  rw [count I W E D]
  calc
    _ ≤ ∑ i ∈ I, (p*pr Q (D i) + ρ*(pr P (E i)+pr Q (D i))) := by
      refine sum_le_sum fun i hi => (mix (E i) (D i)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_right (rare i hi) (pr_nn qn _)) le_rfl
    _ ≤ p*v + ρ*(v+v) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
      exact add_le_add (mul_le_mul_of_nonneg_left ld pp)
        (mul_le_mul_of_nonneg_left (add_le_add le ld) rn)
    _ = _ := by ring

private lemma bycount {ι : Type} {H : ℕ} (I : Finset ι)
    (E : ι → α → Prop) (np : 0 ≤ p) (size : I.card ≤ H^2)
    (rare : ∀ i ∈ I, pr P (E i) ≤ p) :
    ∑ i ∈ I, pr P (E i) ≤ (H:ℝ)^2*p := by
  refine (sum_le_sum rare).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) np

private lemma pay (kp : 0 < k) (bp : 0 < B) {E A C R D : ℝ}
    (h : (k:ℝ)^2 * E ≤ k*A + 4*B*C)
    (la : A ≤ R) (lc : C ≤ D)
    (lr : 32*R ≤ k) (ld : 128*B*D ≤ (k:ℝ)^2) :
    E ≤ 1/16 := by
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^2 by positivity)
  have x := mul_le_mul_of_nonneg_left la (show 0 ≤ (k:ℝ) by positivity)
  have y := mul_le_mul_of_nonneg_left lc (show 0 ≤ 4*(B:ℝ) by positivity)
  have z := mul_le_mul_of_nonneg_left lr (show 0 ≤ (k:ℝ) by positivity)
  linarith only [h,x,y,z,ld]

end UGrid

open UGrid Finset

theorem ulam_rank_grid {α β : Type} [Fintype α] [Fintype β] {n B K k H : ℕ} {ρ p δ : ℝ}
    (P : α → ℝ) (Q : β → ℝ) (W : α → β → ℝ)
    (pn : ∀ x, 0 ≤ P x) (qn : ∀ y, 0 ≤ Q y) (wn : ∀ x y, 0 ≤ W x y)
    (pu : ∑ x, P x = 1) (qu : ∑ y, Q y = 1)
    (rn : 0 ≤ ρ) (mix : Mix P Q W ρ)
    (S : α → Finset (Fin n)) (T : β → Finset (Fin n))
    (sk : ∀ x, (S x).card ≤ K) (tk : ∀ y, (T y).card ≤ K)
    (a : α → Fin n → Fin B) (b : β → Fin n → Fin B)
    (left : ∀ i j, i ≠ j → pr P (Collide S a i j) ≤ p)
    (right : ∀ i j, i ≠ j → pr Q (Collide T b i j) ≤ p)
    (bp : 0 < B) (kp : 0 < k) (sz : 4*B ≤ k) (dp : 0 < δ) (np : 0 ≤ p)
    (hs : (K:ℝ) ≤ δ*H) (lr : 32*((δ+2*ρ)*K) ≤ k)
    (ld : 128*B*((p+2*ρ)*((H:ℝ)^2*p)) ≤ (k:ℝ)^2) :
    joint W (Path S T a b k) ≤ 1/16 := by
  classical
  let I := univ.filter fun i => δ ≤ pr P (fun x => i ∈ S x)
  have hi : I.card ≤ H := by
    have e : δ * I.card ≤ δ*(H:ℝ) := calc
      _ = ∑ _i ∈ I, δ := by rw [sum_const, nsmul_eq_mul,mul_comm]
      _ ≤ ∑ i ∈ I, pr P (fun x => i ∈ S x) := sum_le_sum fun i h => (mem_filter.mp h).2
      _ ≤ _ := (weight pn pu S sk I).trans hs
    exact_mod_cast (le_of_mul_le_mul_left e dp)
  have low : ∀ i ∈ univ \ I, pr P (fun x => i ∈ S x) ≤ δ := by
    intro i hi'
    exact le_of_not_ge fun h => (mem_sdiff.mp hi').2 (mem_filter.mpr ⟨mem_univ i,h⟩)
  let U := (I ×ˢ I).filter fun z => z.1 ≠ z.2
  have u : U.card ≤ H^2 := by
    unfold U
    refine (card_filter_le _ _).trans ?_
    rw [card_product,sq]
    exact Nat.mul_le_mul hi hi
  let E (z : Fin n × Fin n) := Collide S a z.1 z.2
  let D (z : Fin n × Fin n) := Collide T b z.1 z.2
  have ra : ∀ z ∈ U, pr P (E z) ≤ p := fun z hz => left _ _ (mem_filter.mp hz).2
  have rb : ∀ z ∈ U, pr Q (D z) ≤ p := fun z hz => right _ _ (mem_filter.mp hz).2

  have light := mass pn qn rn mix (univ \ I) (fun i x => i ∈ S x) (fun i y => i ∈ T y)
    dp.le low (weight pn pu S sk _) (weight qn qu T tk _)
  have heavy := mass pn qn rn mix U E D np ra (bycount U E np u ra) (bycount U D np u rb)
  refine pay kp bp ?_ light heavy lr ld
  unfold joint
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split
  · rename_i h
    obtain ⟨L,sub,big,mono⟩ := h
    have e := cover (S x) (T y) I (a x) (b y) bp kp sz L sub big mono
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (wn x y)
    norm_cast
    convert e using 1
    congr! 12
  · rw [mul_zero]
    have := wn x y
    positivity
