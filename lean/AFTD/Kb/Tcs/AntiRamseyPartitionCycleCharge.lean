import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPartitionJointLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# anti_ramsey_partition_cycle_charge

Topic: combinatorics   Node: bc8b37c1fb23

Provenance: helper lemma. For OP-4114, arXiv:2612.30376, Question 6.1. Uses the representative and collision ideas of Sections 2 and 4.1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Replace the two end segments by a matching on a cycle and use one balanced factorial inequality.

Let r be positive and k its floor half. Index nonempty subsets of [r] of sizes at most k by a finite set I and give each a weight between zero and one. The sum of the weights divided by their respective layer sizes, multiplied by r, is at most k plus r times a sum over pairs. For a proper indexed nesting count the weight product divided by the number of ordered nestings of those sizes. This includes distinct indices of equal sets. For each unordered disjoint pair use twice the product divided by the number of ordered disjoint pairs of the specified sizes.
-/

namespace ARDel
open Finset
variable {α : Type} [DecidableEq α] (C : α → α → Prop) [DecidableRel C] (w : α → ℚ)

def fee (i j : α) : ℚ := if C i j then w i * w j else 0

def cost (I : Finset α) : ℚ := ∑ i ∈ I, ∑ j ∈ I, fee C w i j

omit [DecidableEq α] in
lemma cost_mono {T S : Finset α} (sub : T ⊆ S) (pos : ∀ i ∈ S, 0 ≤ w i) :
    cost C w T ≤ cost C w S := by
  have nn (i) (hi : i ∈ S) (j) (hj : j ∈ S) : 0 ≤ fee C w i j := by
    unfold fee
    split
    · exact mul_nonneg (pos i hi) (pos j hj)
    exact le_rfl
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ S, fee C w i j :=
      sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg sub
        fun j hj _ => nn i (sub hi) j hj
    _ ≤ cost C w S := sum_le_sum_of_subset_of_nonneg sub
        fun i hi _ => sum_nonneg (nn i hi)

/-- Each neighbour pays once, regardless of the direction of its conflict. -/
lemma charge {x : α} {S : Finset α} (hx : x ∉ S) (nl : ¬ C x x)
    (px : 0 ≤ w x) (ps : ∀ i ∈ S, 0 ≤ w i) :
    cost C w S + w x * (∑ i ∈ S with C x i ∨ C i x, w i) ≤ cost C w (insert x S) := by
  have e : cost C w (insert x S) =
      cost C w S + ∑ i ∈ S, (fee C w x i + fee C w i x) := by
    have z : fee C w x x = 0 := if_neg nl
    simp only [cost,sum_insert hx,z,sum_add_distrib]
    ring
  rw [e,sum_filter,mul_sum]
  refine add_le_add (le_refl _) ?_
  apply sum_le_sum
  intro i hi
  have p := mul_nonneg px (ps i hi)
  by_cases a : C x i <;> by_cases b : C i x <;>
    simp [fee,a,b,mul_comm (w i) (w x)]
  all_goals linarith only [p]

/-- Extract a conflict-free subfamily. At a vertex whose neighbours
weigh at least one, simply discard the vertex. Otherwise keep the
vertex and discard its neighbours. -/
lemma extract (no_loop : ∀ i, ¬ C i i) (I : Finset α)
    (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, ¬ C i j) ∧
      (∑ i ∈ I, w i) ≤ (J.card : ℚ) + cost C w I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,by simp [cost]⟩
    let S := I.erase x
    have sh : S ⊂ I := erase_ssubset hx
    have nx : x ∉ S := by simp [S]
    have eq : insert x S = I := insert_erase hx
    have ws (i) (hi : i ∈ S) := hw i (sh.1 hi)
    have pos (i) (hi : i ∈ S) := (ws i hi).1
    let u := ∑ i ∈ S with C x i ∨ C i x, w i
    have edge : cost C w S + w x * u ≤ cost C w I := by
      have t := charge C w nx (no_loop x) (hw x hx).1 pos
      rw [eq] at t
      exact t
    have total : (∑ i ∈ I, w i) = w x + ∑ i ∈ S, w i := by
      rw [← eq,sum_insert nx]
    by_cases big : 1 ≤ u
    · obtain ⟨J,sub,good,bound⟩ := ih S sh ws
      refine ⟨J,sub.trans sh.1,good,?_⟩
      linarith only [total,edge,bound,mul_le_mul_of_nonneg_left big (hw x hx).1]
    let T := S.filter fun i => ¬ (C x i ∨ C i x)
    have ts : T ⊆ S := filter_subset _ _
    obtain ⟨J,sub,good,bound⟩ := ih T (Finset.ssubset_of_subset_of_ssubset ts sh)
      (fun i hi => ws i (ts hi))
    have far (i) (hi : i ∈ J) : ¬ (C x i ∨ C i x) := (mem_filter.mp (sub hi)).2
    have xj : x ∉ J := fun t => nx (ts (sub t))
    refine ⟨insert x J,insert_subset hx (sub.trans (ts.trans sh.1)),?_,?_⟩
    · intro i hi j hj
      rcases mem_insert.mp hi with rfl|hi₁ <;> rcases mem_insert.mp hj with rfl|hj₁
      · exact no_loop _
      · exact fun d => far _ hj₁ (.inl d)
      · exact fun d => far _ hi₁ (.inr d)
      · exact good _ hi₁ _ hj₁
    have split_sum : u + (∑ i ∈ T, w i) = ∑ i ∈ S, w i :=
      sum_filter_add_sum_filter_not S (fun i => C x i ∨ C i x) w
    have save := mul_nonneg (sub_nonneg.mpr (hw x hx).2) (sub_nonneg.mpr (lt_of_not_ge big).le)
    rw [card_insert_of_notMem xj,Nat.cast_add,Nat.cast_one]
    linarith only [total,split_sum,edge,bound,save,cost_mono C w ts pos]

end ARDel

open Finset in
theorem anti_ramsey_partition_weighted_deletion {α : Type} [DecidableEq α]
    (I : Finset α) (k : ℕ) (C : α → α → Prop) [DecidableRel C] (no_loop : ∀ i, ¬ C i i)
    (h : ∀ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, ¬ C i j) → J.card ≤ k)
    (w : α → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) :
    (∑ i ∈ I, w i) ≤ (k : ℚ) + ∑ i ∈ I, ∑ j ∈ I, if C i j then w i * w j else 0

:= by
  obtain ⟨J,sub,good,bound⟩ := ARDel.extract C w no_loop I hw
  have le : (J.card : ℚ) ≤ k := by exact_mod_cast h J sub good
  exact bound.trans (add_le_add le (le_refl (ARDel.cost C w I)))

namespace ARHits
open Finset RainbowLayer
variable {r : ℕ}

lemma mean_over {α : Type} (L : Finset α) (f : α → Equiv.Perm (Fin r) → ℚ) :
    (∑ a ∈ L, mean (f a)) = mean (fun σ => ∑ a ∈ L, f a σ) := by
  unfold mean
  rw [← Finset.sum_div,Finset.sum_comm]

/-- For each permutation exactly one disjoint pair of the prescribed sizes
is mapped to the target pair. -/
lemma inverse_pair {X Y : Patch r} {a b : ℕ} (xy : Disjoint X Y)
    (ax : a = X.card) (by' : b = Y.card) (σ : Equiv.Perm (Fin r)) :
    (∑ C ∈ powersetCard a (univ : Patch r), ∑ D ∈ powersetCard b Cᶜ,
      if C.image σ = X ∧ D.image σ = Y then (1:ℚ) else 0) = 1 := by
  let U := X.image σ.symm
  let V := Y.image σ.symm
  have back (Z : Patch r) : (Z.image σ.symm).image σ = Z := by
    rw [Finset.image_image,show (σ ∘ σ.symm) = id from funext σ.apply_symm_apply,
      Finset.image_id]
  have u : U ∈ powersetCard a (univ : Patch r) :=
    mem_powersetCard.mpr ⟨subset_univ _,(card_image_of_injective _ σ.symm.injective).trans ax.symm⟩
  have v : V ∈ powersetCard b Uᶜ := by
    have dis : Disjoint U V := (Finset.disjoint_image σ.symm.injective).mpr xy
    refine mem_powersetCard.mpr ⟨?_,(card_image_of_injective _ σ.symm.injective).trans by'.symm⟩
    exact fun _ h => mem_compl.mpr (disjoint_right.mp dis h)
  have ux : U.image σ = X := back X
  have vy : V.image σ = Y := back Y
  have inj := Finset.image_injective σ.injective
  rw [sum_eq_single_of_mem U u]
  · rw [sum_eq_single_of_mem V v]
    · exact if_pos ⟨ux,vy⟩
    intro D _ ne
    exact if_neg (fun h => ne (inj (h.2.trans vy.symm)))
  intro C _ ne
  apply sum_eq_zero
  intro D _
  exact if_neg (fun h => ne (inj (h.1.trans ux.symm)))

end ARHits

open Finset RainbowLayer in
theorem anti_ramsey_partition_joint_hits {r : ℕ} (A B X Y : Finset (Fin r))
    (ab : Disjoint A B) (xy : Disjoint X Y) (ax : A.card = X.card) (by' : B.card = Y.card) :
    mean (fun σ => if A.image σ = X ∧ B.image σ = Y then (1:ℚ) else 0) *
      (r.choose A.card * ((r-A.card).choose B.card : ℚ)) = 1

:= by
  let L := powersetCard A.card (univ : Patch r)
  let K (C : Patch r) := powersetCard B.card Cᶜ
  let F (C D : Patch r) : ℚ := if C = X ∧ D = Y then 1 else 0
  let P := mean (fun σ => F (A.image σ) (B.image σ))
  have size : L.card = r.choose A.card := by simp [L]
  have size' (C : Patch r) (hC : C ∈ L) : (K C).card = (r-A.card).choose B.card := by
    unfold K
    rw [card_powersetCard,card_compl,Fintype.card_fin,(mem_powersetCard.mp hC).2]
  have equal (C : Patch r) (hC : C ∈ L) (D : Patch r) (hD : D ∈ K C) :
      P = mean (fun σ => F (C.image σ) (D.image σ)) := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hD
    have cd : Disjoint C D := disjoint_right.mpr (fun _ h => mem_compl.mp (sub h))
    exact transport_pair F ab cd (mem_powersetCard.mp hC).2.symm card.symm
  calc
    _ = ∑ C ∈ L, ∑ _D ∈ K C, P := by
      have inner (C : Patch r) (hC : C ∈ L) :
          (∑ _D ∈ K C, P) = ((r-A.card).choose B.card : ℚ) * P := by
        rw [sum_const,nsmul_eq_mul,size' C hC]
      rw [sum_congr rfl inner,sum_const,nsmul_eq_mul,size]
      change P * _ = _
      ring
    _ = ∑ C ∈ L, ∑ D ∈ K C, mean (fun σ => F (C.image σ) (D.image σ)) :=
      sum_congr rfl fun C hC => sum_congr rfl (equal C hC)
    _ = mean (fun σ => ∑ C ∈ L, ∑ D ∈ K C, F (C.image σ) (D.image σ)) := by
      have inner_mean (C : Patch r) :
          (∑ D ∈ K C, mean (fun σ => F (C.image σ) (D.image σ))) =
          mean (fun σ => ∑ D ∈ K C, F (C.image σ) (D.image σ)) :=
        ARHits.mean_over (K C) (fun D σ => F (C.image σ) (D.image σ))
      simp_rw [inner_mean]
      exact ARHits.mean_over L (fun C σ => ∑ D ∈ K C, F (C.image σ) (D.image σ))
    _ = 1 := by
      have exact_count (σ : Equiv.Perm (Fin r)) :
          (∑ C ∈ L, ∑ D ∈ K C, F (C.image σ) (D.image σ)) = 1 :=
        ARHits.inverse_pair xy ax by' σ
      simp_rw [exact_count]
      exact RainbowLayer.mean_const _

namespace ARArc
open Finset RainbowLayer
open scoped Classical
noncomputable section
variable {r c k : ℕ}

structure Track (r k : ℕ) where
  U : Fin r → ℕ → Patch r
  p : Equiv.Perm (Fin r)
  size : ∀ t a, a ≤ k → (U t a).card = a
  nest : ∀ t a b, a ≤ b → U t a ⊆ U t b
  apart : ∀ t a b, a ≤ k → b ≤ k → Disjoint (U t a) (U (p t) b)

lemma tracks (h : 0 < r) (e : 2*k ≤ r) : Nonempty (Track r k) := by
  let : NeZero r := ⟨h.ne'⟩
  let d : Fin r := ⟨k,by omega⟩
  let B (a : ℕ) := (univ : Finset (Fin r)).filter fun x => x.val < a
  let U (t : Fin r) (a : ℕ) := (B a).image (t + ·)
  have de : d.val = k := rfl
  refine ⟨⟨U,Equiv.addRight d,?_,?_,?_⟩⟩
  · intro t a ha
    let z : Fin r := ⟨a,by omega⟩
    have hb : B a = Iio z := by
      ext x
      simp [B,z,Fin.lt_def]
    unfold U
    rw [card_image_of_injective _ (fun _ _ h => add_left_cancel h),hb,Fin.card_Iio]
  · intro t a b ab
    apply image_mono
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 ab⟩
  intro t a b ha hb
  refine disjoint_left.mpr ?_
  intro z hz ez
  obtain ⟨x,hx,q⟩ := mem_image.mp hz
  obtain ⟨y,hy,w⟩ := mem_image.mp ez
  have u := (mem_filter.mp hx).2
  have v := (mem_filter.mp hy).2
  have eq : t + x = t + d + y := q.trans w.symm
  rw [add_assoc] at eq
  have j := congrArg Fin.val (add_left_cancel eq)
  rw [Fin.val_add_eq_of_add_lt (show d.val + y.val < r by omega)] at j
  omega

abbrev Slot (r c : ℕ) := Fin c × Fin r
variable (g : Track r k) (R : Fin c → Patch r)

def hit (σ : Equiv.Perm (Fin r)) (x : Slot r c) : Prop :=
  (g.U x.2 (R x.1).card).image σ = R x.1

def edge (x y : Slot r c) : Prop :=
  (x.1 ≠ y.1 ∧ R x.1 ⊆ R y.1 ∧ x.2 = y.2) ∨
  (x.1 < y.1 ∧ Disjoint (R x.1) (R y.1) ∧ (g.p x.2 = y.2 ∨ x.2 = g.p y.2))

lemma bound (I : Finset (Fin c)) (lim : ∀ i ∈ I, 0 < (R i).card ∧ (R i).card ≤ k)
    (hr : r ≤ 2*k+1) (σ : Equiv.Perm (Fin r)) (J : Finset (Slot r c))
    (sub : J ⊆ (I ×ˢ univ).filter (hit g R σ))
    (h : ∀ x ∈ J, ∀ y ∈ J, ¬edge g R x y) : J.card ≤ k := by
  have facts (x) (hx : x ∈ J) : 0 < (R x.1).card ∧ (R x.1).card ≤ k ∧
      (g.U x.2 (R x.1).card).image σ = R x.1 := by
    obtain ⟨m,q⟩ := mem_filter.mp (sub hx)
    exact ⟨(lim _ (mem_product.mp m).1).1,(lim _ (mem_product.mp m).1).2,q⟩
  have inj : Set.InjOn Prod.snd (J : Set (Slot r c)) := by
    have nest (x y) (hx : x ∈ J) (hy : y ∈ J) (e : x.2 = y.2)
        (d : (R x.1).card ≤ (R y.1).card) : x.1 = y.1 := by
      by_contra ne
      apply h x hx y hy
      refine Or.inl ⟨ne,?_,e⟩
      have a := image_mono σ (g.nest x.2 _ _ d)
      rw [(facts _ hx).2.2,e,(facts _ hy).2.2] at a
      exact a
    intro x hx y hy e
    refine Prod.ext ?_ e
    rcases le_total (R x.1).card (R y.1).card with d | d
    · exact nest x y hx hy e d
    exact (nest y x hy hx e.symm d).symm
  let S := J.image Prod.snd
  have dj : Disjoint (S.image g.p) S := by
    refine disjoint_left.mpr ?_
    intro t ht qt
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,e⟩ := mem_image.mp qt
    have di := (disjoint_image σ.injective).mpr
      (g.apart x.2 _ _ (facts _ hx).2.1 (facts _ hy).2.1)
    rw [(facts _ hx).2.2,← e,(facts _ hy).2.2] at di
    rcases lt_trichotomy x.1 y.1 with lt|eq|gt
    · exact h x hx y hy (Or.inr ⟨lt,di,Or.inl e.symm⟩)
    · obtain ⟨a,ha⟩ := card_pos.mp (facts _ hx).1
      rw [← eq] at di
      exact disjoint_left.mp di ha ha
    exact h y hy x hx (Or.inr ⟨gt,di.symm,Or.inr e⟩)
  have a := card_le_univ (S.image g.p ∪ S)
  rw [card_union_of_disjoint dj,card_image_of_injective _ g.p.injective,
    Fintype.card_fin,show S.card = J.card from card_image_of_injOn inj] at a
  omega

end
end ARArc

namespace ARArc
open Finset RainbowLayer
open scoped Classical
noncomputable section
variable {r c k : ℕ} (g : Track r k) (R : Fin c → Patch r) (w : Fin c → ℚ)

def credit (x : Slot r c) (σ : Equiv.Perm (Fin r)) : ℚ :=
  if hit g R σ x then w x.1 else 0

def loss (x y : Slot r c) (σ : Equiv.Perm (Fin r)) : ℚ :=
  if edge g R x y ∧ hit g R σ x ∧ hit g R σ y then w x.1*w y.1 else 0

lemma fixed_order (I : Finset (Fin c)) (lim : ∀ i ∈ I, 0 < (R i).card ∧ (R i).card ≤ k)
    (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) (hr : r ≤ 2*k+1) (σ : Equiv.Perm (Fin r)) :
    (∑ x ∈ I ×ˢ univ, credit g R w x σ) ≤ (k:ℚ) +
      ∑ x ∈ I ×ˢ univ, ∑ y ∈ I ×ˢ univ, loss g R w x y σ := by
  have n (x) : ¬ edge g R x x := by simp [edge]
  have a := anti_ramsey_partition_weighted_deletion
    ((I ×ˢ univ).filter (hit g R σ)) k (edge g R) n (bound g R I lim hr σ)
    (fun x => w x.1) (fun x h => hw _ (mem_product.mp (mem_filter.mp h).1).1)
  simp only [sum_filter] at a
  apply a.trans
  apply le_of_eq
  congr 1
  refine sum_congr rfl (fun x _ => ?_)
  by_cases b : hit g R σ x
  · rw [if_pos b]
    refine sum_congr rfl (fun y _ => ?_)
    by_cases h : hit g R σ y <;> simp [loss,b,h]
  simp [loss,b]

lemma average_on {α : Type} (S : Finset α) (F : α → Equiv.Perm (Fin r) → ℚ) :
    mean (fun σ => ∑ x ∈ S, F x σ) = ∑ x ∈ S, mean (F x) := by
  unfold mean
  rw [sum_comm,sum_div]

lemma average (I : Finset (Fin c)) (lim : ∀ i ∈ I, 0 < (R i).card ∧ (R i).card ≤ k)
    (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) (hr : r ≤ 2*k+1) :
    (∑ x ∈ I ×ˢ univ, mean (credit g R w x)) ≤ (k:ℚ) +
      ∑ x ∈ I ×ˢ univ, ∑ y ∈ I ×ˢ univ, mean (loss g R w x y) := by
  have a := mean_le (fixed_order g R w I lim hw hr)
  rw [average_on,mean_plus,mean_const,average_on] at a
  simpa only [average_on] using a

lemma single_mean (i : Fin c) (t : Fin r) (h : (R i).card ≤ k) :
    mean (credit g R w (i,t)) = w i / r.choose (R i).card := by
  let H : Finset (Patch r) := {R i}
  let A := g.U t (R i).card
  have e : credit g R w (i,t) = fun σ : Equiv.Perm (Fin r) => w i * patchBit H (A.image σ) := by
    funext σ
    by_cases b : (g.U t (R i).card).image σ = R i <;> simp [credit,hit,A,patchBit,H,b]
  rw [e,mean_scale,single,show A.card = (R i).card from g.size _ _ h]
  have s : H.filter (fun X => X.card = (R i).card) = H := by
    ext X
    simp [H]
    grind
  unfold density
  rw [s,← mul_div_assoc]
  simp [H]

def frequency (r a b : ℕ) : ℚ :=
  1 / ((r.choose a : ℚ)*((r-a).choose b : ℚ))

lemma joint_upper {A B X Y : Patch r} (ab : Disjoint A B) (xy : Disjoint X Y)
    (a : A.card = X.card) (b : B.card = Y.card)
    (E : Equiv.Perm (Fin r) → Prop) [DecidablePred E] (imp : ∀ σ, E σ → A.image σ = X ∧ B.image σ = Y)
    (z : ℚ) (hz : 0 ≤ z) :
    mean (fun σ => if E σ then z else 0) ≤ z * frequency r X.card Y.card := by
  have p := anti_ramsey_partition_joint_hits A B X Y ab xy a b
  have cap := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint ab,Fintype.card_fin] at cap
  have pn : 0 < (r.choose A.card : ℚ)*((r-A.card).choose B.card : ℚ) :=
    mul_pos (by exact_mod_cast Nat.choose_pos (by omega : A.card ≤ r))
      (by exact_mod_cast Nat.choose_pos (by omega : B.card ≤ r-A.card))
  rw [← a,← b]
  unfold frequency
  rw [← (eq_div_iff pn.ne').mpr p,← mean_scale]
  apply mean_le
  intro σ
  by_cases h : E σ
  · simp [h,imp _ h]
  simp only [if_neg h]
  split <;> simp [hz]

end
end ARArc

namespace ARArc
open Finset RainbowLayer
open scoped Classical
noncomputable section
variable {r c k : ℕ} (g : Track r k) (R : Fin c → Patch r) (w : Fin c → ℚ)

def cost (i j : Fin c) : ℚ :=
  if i ≠ j ∧ R i ⊆ R j then frequency r (R i).card ((R j).card-(R i).card)
  else if i < j ∧ Disjoint (R i) (R j) then 2*frequency r (R i).card (R j).card
    else 0

lemma absent (i j : Fin c) (t u : Fin r) (h : ¬edge g R (i,t) (j,u)) :
    mean (loss g R w (i,t) (j,u)) = 0 := by
  have e : loss g R w (i,t) (j,u) = fun _ => 0 := by funext σ; simp [loss,h]
  rw [e,mean_const]

lemma nested (i j : Fin c) (t : Fin r) (hi : (R i).card ≤ k) (hj : (R j).card ≤ k)
    (hw : 0 ≤ w i * w j) (a : R i ⊆ R j) :
    mean (loss g R w (i,t) (j,t)) ≤
      w i*w j*frequency r (R i).card ((R j).card - (R i).card) := by
  let A := g.U t (R i).card
  let B := g.U t (R j).card
  have sub : A ⊆ B := g.nest _ _ _ (card_le_card a)
  have sz : (B \ A).card = (R j \ R i).card := by
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset a,g.size _ _ hj,g.size _ _ hi]
  rw [← card_sdiff_of_subset a]
  let E := fun σ => edge g R (i,t) (j,t) ∧ hit g R σ (i,t) ∧ hit g R σ (j,t)
  exact joint_upper (A := A) (B := B \ A) (X := R i) (Y := R j \ R i)
    disjoint_sdiff_self_right disjoint_sdiff_self_right (g.size _ _ hi) sz E
    (fun σ h => ⟨h.2.1,by
      rw [image_sdiff _ _ σ.injective,show B.image σ = R j from h.2.2,
        show A.image σ = R i from h.2.1]⟩) (w i*w j) hw

lemma separate (i j : Fin c) (t u : Fin r) (hi : (R i).card ≤ k) (hj : (R j).card ≤ k)
    (hw : 0 ≤ w i * w j) (a : Disjoint (R i) (R j)) (d : g.p t = u ∨ t = g.p u) :
    mean (loss g R w (i,t) (j,u)) ≤ w i*w j*frequency r (R i).card (R j).card := by
  have dis : Disjoint (g.U t (R i).card) (g.U u (R j).card) := by
    rcases d with h|h
    · rw [← h]; exact g.apart _ _ _ hi hj
    rw [h]; exact (g.apart _ _ _ hj hi).symm
  let E := fun σ => edge g R (i,t) (j,u) ∧ hit g R σ (i,t) ∧ hit g R σ (j,u)
  exact joint_upper dis a (g.size _ _ hi) (g.size _ _ hj) E (fun _ h => h.2) _ hw

lemma at_start (i j : Fin c) (t : Fin r) (hpos : 0 < (R i).card)
    (hi : (R i).card ≤ k) (hj : (R j).card ≤ k) (hw : 0 ≤ w i * w j) :
    (∑ u : Fin r, mean (loss g R w (i,t) (j,u))) ≤ w i*w j*cost R i j := by
  unfold cost
  split
  next h =>
    have nd : ¬Disjoint (R i) (R j) := by
      obtain ⟨x,hx⟩ := card_pos.mp hpos
      exact fun e => disjoint_left.mp e hx (h.2 hx)
    rw [sum_eq_single_of_mem t (mem_univ t) (fun u _ n =>
      absent g R w i j t u (by simp [edge,nd,Ne.symm n]))]
    exact nested g R w i j t hi hj hw h.2
  next h =>
    split
    next b =>
      let z := w i*w j*frequency r (R i).card (R j).card
      have hz : 0 ≤ z := mul_nonneg hw (by unfold frequency; positivity)
      have one (u : Fin r) : mean (loss g R w (i,t) (j,u)) ≤
          (if g.p t = u then z else 0) + (if g.p.symm t = u then z else 0) := by
        by_cases d : g.p t = u ∨ t = g.p u
        · refine (separate g R w i j t u hi hj hw b.2 d).trans ?_
          change z ≤ _
          simp only [Equiv.symm_apply_eq]
          split_ifs <;> first | linarith only [hz] | tauto
        have q : ¬edge g R (i,t) (j,u) := by
          rintro (⟨a,c,_⟩|⟨_,_,e⟩)
          · exact h ⟨a,c⟩
          exact d e
        rw [absent g R w i j t u q]
        split_ifs <;> linarith only [hz]
      refine (sum_le_sum (s := univ) (fun u _ => one u)).trans ?_
      rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,if_pos (mem_univ _),if_pos (mem_univ _)]
      unfold z
      exact le_of_eq (by ring)
    next b =>
      have q (u : Fin r) : ¬edge g R (i,t) (j,u) := by
        rintro (⟨a,c,_⟩|⟨a,c,_⟩)
        · exact h ⟨a,c⟩
        exact b ⟨a,c⟩
      simp [fun u => absent g R w i j t u (q u)]

end
end ARArc

open Finset ARArc in
theorem anti_ramsey_partition_cycle_charge {r c k : ℕ} (hr : 0 < r)
    (hk : 2*k ≤ r ∧ r ≤ 2*k+1) (R : Fin c → Finset (Fin r)) (I : Finset (Fin c))
    (lim : ∀ i ∈ I, 0 < (R i).card ∧ (R i).card ≤ k)
    (w : Fin c → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) :
    (r:ℚ) * (∑ i ∈ I, w i / r.choose (R i).card) ≤ k +
      (r:ℚ) * (∑ i ∈ I, ∑ j ∈ I, w i*w j*cost R i j) := by
  classical
  obtain ⟨g⟩ := tracks hr hk.1
  have a := average g R w I lim hw hk.2
  simp only [sum_product] at a
  have one (i : Fin c) (h : i ∈ I) :
      (∑ t : Fin r, RainbowLayer.mean (credit g R w (i,t))) =
        r * (w i / r.choose (R i).card) := by
    simp only [single_mean g R w i _ (lim _ h).2,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
  rw [sum_congr rfl one,← mul_sum] at a
  refine a.trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  refine sum_le_sum (fun i hi => ?_)
  refine le_trans (sum_le_sum (fun t _ => sum_le_sum (fun j hj =>
    at_start g R w i j t (lim _ hi).1 (lim _ hi).2 (lim _ hj).2
      (mul_nonneg (hw _ hi).1 (hw _ hj).1)))) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
