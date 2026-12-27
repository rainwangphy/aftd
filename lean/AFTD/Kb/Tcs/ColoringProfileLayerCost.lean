import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileHittingToNested
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius

/-!
# coloring_profile_layer_cost

Topic: information   Node: 6009e7ec5707

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Form the layers of the incidence counts on the seen letters. Insert each new support by passing its intersection with each layer down to the next layer. Row-set supermodularity pays for this operation at every deletion. Always choose a row of maximum old count. Its size bound offsets the loss on the remaining positions. This differs from keeping the real incidence pattern until all rows have been deleted.

For a finite family A of rows indexed by Fin t on Fin n, let h be a largest row. Suppose z is positive and every row size times z is at most one. Suppose a real set function F on the row indices obeys ColoringLayer.Law A F z and ColoringLayer.convexAbove h F. Thus it increases from zero to one, obeys the whole-row deletion recurrence and is supermodular on sets containing h. Then some natural-valued loads k satisfy ColoringAnchor.valid for the sizes of A and anchor h, and ColoringAnchor.cost for those sizes, k, h and z is nonpositive.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringLayer
open Finset
noncomputable section

variable {n t : ℕ} {A : Fin t → Finset (Fin n)}
  {F : Finset (Fin t) → ℝ} {P : Finset (Fin t)} {a : ℕ}

def mark (A : Fin t → Finset (Fin n)) (x : Fin n) :=
  univ.filter (fun i => x ∈ A i)

def level (A : Fin t → Finset (Fin n)) (Q : Finset (Fin n)) (j : ℕ) :=
  univ.filter (fun i => j < (Q ∩ A i).card)

def rising (G : Finset (Fin t) → ℝ) : Prop :=
  ∀ X Y, G X + G Y ≤ G (X ∪ Y) + G (X ∩ Y)

lemma one (top : ∀ i, (A i).card ≤ a) (inc : rising F)
    {Q : Finset (Fin n)} {x : Fin n} (new : x ∉ Q) :
    F (mark A x) - F ∅ ≤
    ∑ j ∈ range a, (F (level A (insert x Q) j) - F (level A Q j)) := by
  let C (j : ℕ) := (mark A x).filter (fun i => j ≤ (Q ∩ A i).card)
  have bound (m : ℕ) : F (mark A x) - F (C m) ≤
      ∑ j ∈ range m, (F (level A (insert x Q) j) - F (level A Q j)) := by
    induction m with
    | zero => simp [C]
    | succ j ih =>
      have e : level A Q j ∪ C j = level A (insert x Q) j := by
        ext i
        simp only [C,level,mark,mem_union,mem_filter,mem_univ,true_and]
        by_cases hx : x ∈ A i
        · have ins : insert x Q ∩ A i = insert x (Q ∩ A i) := by ext; simp; grind
          rw [ins,card_insert_of_notMem (fun h => new (mem_inter.mp h).1)]
          simp only [hx,true_and]
          omega
        have ins : insert x Q ∩ A i = Q ∩ A i := by ext; simp; grind
        rw [ins]
        simp [hx]
      have f : level A Q j ∩ C j = C (j+1) := by
        ext i
        simp only [C,level,mem_inter,mem_filter,mem_univ,true_and]
        by_cases hh : i ∈ mark A x <;> simp [hh] <;> omega
      have s := inc (level A Q j) (C j)
      rw [e,f] at s
      rw [sum_range_succ]
      linarith only [ih,s]
  have emp : C a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hxi,hle⟩ := mem_filter.mp hi
    have lt := card_lt_card (show Q ∩ A i ⊂ A i from ⟨inter_subset_right,
      fun h => new (mem_inter.mp (h (mem_filter.mp hxi).2)).1⟩)
    exact (not_lt_of_ge hle) (lt.trans_le (top i))
  simpa only [emp] using bound a

lemma add (top : ∀ i, (A i).card ≤ a) (inc : rising F)
    (Q D : Finset (Fin n)) (dis : Disjoint Q D) :
    (∑ x ∈ D, (F (mark A x) - F ∅)) ≤
      ∑ j ∈ range a, (F (level A (Q ∪ D) j) - F (level A Q j)) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    rw [disjoint_insert_right] at dis
    have h := one top inc (Q := Q ∪ D) (x := x) (by simp [hx,dis.1])
    rw [sum_insert hx,union_insert]
    apply (add_le_add h (ih dis.2)).trans
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => le_of_eq (by ring)

def seen (A : Fin t → Finset (Fin n)) (P : Finset (Fin t)) := P.biUnion A

def slot (A : Fin t → Finset (Fin n)) (P : Finset (Fin t)) (j : ℕ) :=
  P ∪ level A (seen A P) j

def convexAbove (h : Fin t) (F : Finset (Fin t) → ℝ) :=
  ∀ X Y, h ∈ X → h ∈ Y → F X + F Y ≤ F (X ∪ Y) + F (X ∩ Y)

lemma up {h : Fin t} (sup : convexAbove h F) (hp : h ∈ P) :
    rising (fun S => F (P ∪ S)) := by
  intro X Y
  have e : (P ∪ X) ∪ (P ∪ Y) = P ∪ (X ∪ Y) := by ext; simp; tauto
  have f : (P ∪ X) ∩ (P ∪ Y) = P ∪ (X ∩ Y) := by ext; simp; tauto
  simpa only [e,f] using sup (P ∪ X) (P ∪ Y) (mem_union_left _ hp) (mem_union_left _ hp)

lemma seen_ins (A : Fin t → Finset (Fin n)) (P : Finset (Fin t)) (i : Fin t) :
    seen A (insert i P) = seen A P ∪ (A i \ seen A P) := by
  unfold seen
  rw [biUnion_insert]
  ext; simp [or_comm]

lemma slot_le (i : Fin t) (j : ℕ) :
    insert i (slot A P j) ⊆ slot A (insert i P) j := by
  rw [slot,slot,seen_ins]
  intro k hk
  rcases mem_insert.mp hk with rfl|hh
  · simp
  rcases mem_union.mp hh with hh|hh
  · exact mem_union_left _ (mem_insert_of_mem hh)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2.trans_le ?_⟩)
  exact card_le_card (inter_subset_inter (subset_union_left) (Subset.refl _))

lemma gain {h i : Fin t} (top : ∀ j, (A j).card ≤ a) (sup : convexAbove h F) (hp : h ∈ P) :
    (∑ x ∈ A i \ seen A P, (F (P ∪ mark A x) - F (insert i P))) ≤
      ∑ j ∈ range a, (F (slot A (insert i P) j) - F (insert i (slot A P j))) := by
  have s := add top (up sup (mem_insert_of_mem (b := i) hp)) (seen A P)
    (A i \ seen A P) (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  have e (x) (hx : x ∈ A i \ seen A P) :
      F (P ∪ mark A x) - F (insert i P) =
      F (insert i P ∪ mark A x) - F (insert i P ∪ ∅) := by
    have im : i ∈ mark A x := mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hx).1⟩
    rw [union_empty,insert_union,insert_eq_of_mem (mem_union_right P im)]
  rw [sum_congr rfl e]
  simp only [slot,seen_ins,insert_union] at s ⊢
  exact s
end
end ColoringLayer
namespace ColoringLayer
open Finset
noncomputable section
variable {n t : ℕ} {A : Fin t → Finset (Fin n)} {z : ℝ}
    {W : Finset (Fin n) → ℝ}
    {h : Fin t} {F : Finset (Fin t) → ℝ} {P : Finset (Fin t)}

def residual (A : Fin t → Finset (Fin n)) (W : Finset (Fin n) → ℝ) (P : Finset (Fin t)) :=
  W (univ \ seen A P)

structure Law (A : Fin t → Finset (Fin n)) (F : Finset (Fin t) → ℝ) (z : ℝ) : Prop where
  zero : F ∅ = 0
  one : F univ = 1
  mono : Monotone F
  row : ∀ P i, F P = F (insert i P) - z * ∑ x ∈ A i \ seen A P, F (P ∪ mark A x)

lemma law (cover : univ.biUnion A = univ) (m : ColoringScan.Model (univ.image A) z W) :
    Law A (residual A W) z := by
  refine ⟨by simp [residual,seen,m.zero],by simp [residual,seen,cover,m.empty],?_,?_⟩
  · intro X Y sub
    apply m.anti
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hx).2 ?_⟩
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨j,sub hj,hxj⟩
  intro P i
  have e : (univ \ seen A P) \ A i = univ \ seen A (insert i P) := by
    rw [seen_ins]
    ext; simp
  have f : (univ \ seen A P) ∩ A i = A i \ seen A P := by ext; simp [and_comm]
  have g (x) : (univ \ seen A P) \ ColoringScan.N (univ.image A) x =
      univ \ seen A (P ∪ mark A x) := by
    have rep : ColoringScan.N (univ.image A) x = seen A (mark A x) := by
      ext y
      simp [ColoringScan.N,seen,mark,mem_biUnion]
    rw [rep]
    unfold seen
    rw [union_biUnion]
    ext; simp
  unfold residual
  rw [m.row _ (A i) (mem_image_of_mem _ (mem_univ _)),e,f]
  simp only [g]

def costAt (A : Fin t → Finset (Fin n)) (z : ℝ) (k : Fin t → ℕ) (i : Fin t) :=
  1 - (((A i).card - k i : ℕ):ℝ) * z

def base (A : Fin t → Finset (Fin n)) (z : ℝ) (k : Fin t → ℕ) :=
  ∏ i, costAt A z k i

def price (A : Fin t → Finset (Fin n)) (z : ℝ) (k : Fin t → ℕ) (j : ℕ) :=
  ∏ i, if j < k i then 1 else costAt A z k i

lemma unit (hz : 0 < z) (lim : ∀ i, ((A i).card:ℝ) * z ≤ 1)
    (k : Fin t → ℕ) (i) : 0 ≤ costAt A z k i ∧ costAt A z k i ≤ 1 := by
  have h := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.sub_le (A i).card (k i))) hz.le).trans (lim i)
  exact ⟨sub_nonneg.mpr h,sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hz.le)⟩

lemma bounds (hz : 0 < z) (lim : ∀ i, ((A i).card:ℝ) * z ≤ 1)
    (k : Fin t → ℕ) : 0 ≤ base A z k ∧ ∀ j, base A z k ≤ price A z k j := by
  refine ⟨prod_nonneg fun i _ => (unit hz lim k i).1, fun j => ?_⟩
  apply prod_le_prod (fun i _ => (unit hz lim k i).1)
  intro i _
  split
  · exact (unit hz lim k i).2
  · exact le_rfl

lemma change {k : Fin t → ℕ} {i : Fin t} (s : k i = (A i).card) (v : ℕ) (z : ℝ) :
    let k' := Function.update k i v
    let d := 1 - (((A i).card - v : ℕ):ℝ) * z
    base A z k' = d * base A z k ∧
    ∀ j, price A z k' j = (if j < v then 1 else d) * price A z k j := by
  let k' := Function.update k i v
  have b : costAt A z k i = 1 := by simp [costAt,s]
  have g {f g : Fin t → ℝ} (a1 : f i = 1) (a2 : ∀ j, j ≠ i → g j = f j) :
      ∏ j, g j = g i * ∏ j, f j := by
    have ee : ∏ j ∈ univ.erase i, g j = ∏ j ∈ univ.erase i, f j :=
      prod_congr rfl (fun j hj => a2 j (mem_erase.mp hj).1)
    rw [← mul_prod_erase _ g (mem_univ i),← mul_prod_erase _ f (mem_univ i),ee,a1,one_mul]
  dsimp only
  constructor
  · have e := g (g := costAt A z k') b (by intro j hj; simp [costAt,k',hj])
    unfold base
    rw [e]
    simp [costAt,k']
  intro j
  unfold price
  have e := g (f := fun r => if j < k r then 1 else costAt A z k r)
    (g := fun r => if j < k' r then 1 else costAt A z k' r)
    (by simp [b]) (by intro r hr; simp [costAt,k',hr])
  rw [e]
  simp [k',costAt]

def order (A : Fin t → Finset (Fin n)) (P : Finset (Fin t)) (i : Fin t) : Prop :=
  ∀ l, l ∉ P → (seen A P ∩ A l).card ≤ (seen A P ∩ A i).card

lemma tail_eq {i : Fin t} (ord : order A P i) {j : ℕ} (late : (seen A P ∩ A i).card ≤ j) :
    slot A P j = P := by
  apply union_eq_left.mpr
  intro k hk
  by_contra h
  exact (not_lt_of_ge ((ord k h).trans late)) (mem_filter.mp hk).2

def potential (A : Fin t → Finset (Fin n)) (F : Finset (Fin t) → ℝ)
    (a : ℕ) (z : ℝ) (P : Finset (Fin t)) (k : Fin t → ℕ) :=
  z * (∑ j ∈ range a, price A z k j * F (slot A P j)) - base A z k * F P

lemma start (l : Law A F z) (top : ∀ i, (A i).card ≤ (A h).card)
    (sup : convexAbove h F) (hz : 0 < z) :
    0 ≤ potential A F (A h).card z {h} (fun i => (A i).card) := by
  have cmp := add top (up sup (mem_singleton_self h)) ∅ (A h) (by simp)
  have e (x) (hx : x ∈ A h) : {h} ∪ mark A x = mark A x :=
    union_eq_right.mpr (singleton_subset_iff.mpr (by simp [mark,hx]))
  have r := l.row ∅ h
  simp [seen,l.zero] at r
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,empty_union,union_empty,
    show ∀ j, level A ∅ j = ∅ from by intro j; simp [level]] at cmp
  rw [sum_congr rfl (fun x hx => congrArg F (e x hx))] at cmp
  have q : F {h} ≤ z * ∑ j ∈ range (A h).card, F ({h} ∪ level A (A h) j) := by
    linarith only [r,mul_le_mul_of_nonneg_left cmp hz.le]
  simpa [potential,slot,seen,price,base,costAt,sub_nonneg] using q

end
end ColoringLayer
namespace ColoringLayer
open Finset
noncomputable section
variable {n t : ℕ} {A : Fin t → Finset (Fin n)} {z : ℝ}
    {h i : Fin t} {F : Finset (Fin t) → ℝ} {P : Finset (Fin t)}

lemma tail_sum {a v : ℕ} (le : v ≤ a) (C : ℝ) :
    (∑ j ∈ range a, if j < v then 0 else C) = ((a:ℝ)-v)*C := by
  have e : (range a).filter (fun j => ¬ j < v) = range a \ range v := by
    ext j; simp
  have f : (∑ j ∈ range a, if j < v then 0 else C) =
      ∑ _j ∈ (range a).filter (fun j => ¬ j < v), C := by
    rw [sum_filter]
    exact sum_congr rfl fun j _ => by split <;> simp_all
  rw [f,e,sum_const,card_sdiff_of_subset (range_mono le),card_range,card_range,
    nsmul_eq_mul,Nat.cast_sub le]

lemma cash {B d z U a v D T X Y S R : ℝ}
    (pos : 0 ≤ z) (nn : 0 ≤ B) (dp : 0 ≤ d) (up : 0 ≤ U)
    (sz : 1 ≤ d + z*(a-v)) (old : X = d*Y-z*U)
    (gain : U ≤ D) (sum : d*B*D + (a-v)*(z*U*B) ≤ T-S) (base : R = d*B) :
    z * S - B * X ≤ z * T - R * Y := by
  have e : B*U ≤ T-S := calc
    B*U ≤ (d+z*(a-v))*(B*U) := le_mul_of_one_le_left (mul_nonneg nn up) sz
    _ = d*B*U+(a-v)*(z*U*B) := by ring
    _ ≤ d*B*D+(a-v)*(z*U*B) := add_le_add (mul_le_mul_of_nonneg_left gain (mul_nonneg dp nn)) le_rfl
    _ ≤ T-S := sum
  rw [old,base]
  linarith only [mul_le_mul_of_nonneg_left e pos]

set_option maxHeartbeats 800000 in
lemma step {k : Fin t → ℕ} (l : Law A F z) (top : ∀ j, (A j).card ≤ (A h).card)
    (sup : convexAbove h F) (hz : 0 < z) (lim : ∀ j, ((A j).card:ℝ) * z ≤ 1)
    (hp : h ∈ P) (ord : order A P i) (s : k i = (A i).card) :
    potential A F (A h).card z P k ≤ potential A F (A h).card z (insert i P)
        (Function.update k i (seen A P ∩ A i).card) := by
  let a := (A h).card
  let v := (seen A P ∩ A i).card
  let D := A i \ seen A P
  let d := 1 - (D.card:ℝ)*z
  let U := ∑ x ∈ D, (F (P ∪ mark A x) - F (insert i P))
  let k' := Function.update k i v
  let B := base A z k
  let delta (j) := F (slot A (insert i P) j) - F (insert i (slot A P j))
  have cv : D.card + v = (A i).card := by
    unfold D v
    rw [inter_comm,card_sdiff_add_card_inter]
  have vv : v ≤ a := by have := top i; unfold a; omega
  have sz : 1 ≤ d + z*((a:ℝ)-v) := by
    have le : (D.card:ℝ)+(v:ℝ) ≤ a := by exact_mod_cast cv.le.trans (top i)
    unfold d
    linarith only [mul_le_mul_of_nonneg_left le hz.le]
  have low : 0 ≤ d := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (show D ⊆ A i from sdiff_subset)))
      hz.le).trans (lim i))
  have up : 0 ≤ U := by
    refine sum_nonneg fun x hx => sub_nonneg.mpr (l.mono ?_)
    exact insert_subset (by simp [mark,(mem_sdiff.mp hx).1]) subset_union_left
  have old : F P = d * F (insert i P) - z * U := by
    unfold U d D
    rw [l.row P i,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have ch := change s v z
  dsimp only at ch
  rw [show (A i).card - v = D.card by omega] at ch
  have bn : 0 ≤ B := (bounds hz lim k).1
  have ch₁ : base A z k' = d * B := ch.1
  have ch₂ (j) : price A z k' j = (if j < v then 1 else d) * price A z k j := ch.2 j
  have gt (j) : 0 ≤ delta j := sub_nonneg.mpr (l.mono (slot_le i j))
  have charge (j) (_ : j ∈ range a) :
      d*B*delta j + (if j < v then 0 else z*U*B) ≤
        price A z k' j * F (slot A (insert i P) j) - price A z k j * F (slot A P j) := by
    have bp : B ≤ price A z k j := (bounds hz lim k).2 j
    have cp : d*B ≤ price A z k' j := ch₁ ▸ (bounds hz lim k').2 j
    have q := mul_le_mul_of_nonneg_right cp (gt j)
    apply (add_le_add q (le_refl (if j < v then 0 else z*U*B))).trans
    unfold delta
    by_cases e : j < v
    · have hi : i ∈ slot A P j := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [if_pos e,insert_eq_of_mem hi,ch₂,if_pos e]
      exact le_of_eq (by ring)
    · rw [tail_eq ord (le_of_not_gt e),if_neg e,ch₂,if_neg e,old]
      linarith only [mul_le_mul_of_nonneg_left bp (mul_nonneg hz.le up)]
  unfold potential
  apply cash hz.le bn low up sz old (gain (i := i) top sup hp) _ ch₁
  have comp := sum_le_sum charge
  rw [sum_add_distrib,← mul_sum,tail_sum vv] at comp
  rw [← sum_sub_distrib]
  exact comp

end
end ColoringLayer
namespace ColoringLayer
open Finset
noncomputable section
variable {n t : ℕ} {A : Fin t → Finset (Fin n)} {z : ℝ}
    {h : Fin t} {F : Finset (Fin t) → ℝ}

lemma finish (l : Law A F z) (top : ∀ i, (A i).card ≤ (A h).card)
    (sup : convexAbove h F) (hz : 0 < z) (lim : ∀ i, ((A i).card:ℝ) * z ≤ 1)
    (m : ℕ) (P : Finset (Fin t)) (hp : h ∈ P) (left : Pᶜ.card ≤ m)
    (k : Fin t → ℕ) (same : ∀ i, i ∉ P → k i = (A i).card)
    (fixh : k h = (A h).card) (le : ∀ i, k i ≤ (A i).card)
    (nn : 0 ≤ potential A F (A h).card z P k) :
    ∃ f, ColoringAnchor.valid (fun i => (A i).card) f h ∧
      ColoringAnchor.cost (fun i => (A i).card) f h z ≤ 0 := by
  induction m using Nat.strong_induction_on generalizing P k with
  | h m ih =>
    rcases Pᶜ.eq_empty_or_nonempty with e|ne
    · have eq : P = univ := by simpa using e
      subst P
      refine ⟨k,⟨fixh,fun i => (le i).trans (top i),le⟩,?_⟩
      have f (j) : slot A univ j = univ := by simp [slot]
      simp only [potential,f,l.one,mul_one] at nn
      rw [← Fin.sum_univ_eq_sum_range (price A z k)] at nn
      exact sub_nonpos.mpr (sub_nonneg.mp nn)
    obtain ⟨i,hi,best⟩ := exists_max_image Pᶜ (fun i => (seen A P ∩ A i).card) ne
    have nin : i ∉ P := mem_compl.mp hi
    have ord : order A P i := fun j hj => best j (mem_compl.mpr hj)
    have ss : (insert i P)ᶜ ⊂ Pᶜ := by
      refine ⟨fun j hj => mem_compl.mpr (fun h1 => mem_compl.mp hj (mem_insert_of_mem h1)),?_⟩
      exact fun sub => mem_compl.mp (sub hi) (mem_insert_self _ _)
    refine ih _ ((card_lt_card ss).trans_le left) _ (mem_insert_of_mem hp) le_rfl
      _ ?_ ?_ ?_ (nn.trans (step l top sup hz lim hp ord (same i nin)))
    · intro j hj
      have diff : j ≠ i := by intro e; subst j; exact hj (mem_insert_self _ _)
      rw [Function.update_of_ne diff,same j (fun hx => hj (mem_insert_of_mem hx))]
    · have diff : h ≠ i := fun e => nin (e ▸ hp)
      rwa [Function.update_of_ne diff]
    · intro j
      by_cases eq : j = i
      · subst j
        rw [Function.update_self]
        exact card_le_card inter_subset_right
      rw [Function.update_of_ne eq]
      exact le j

end
end ColoringLayer

open Finset ColoringLayer in
theorem coloring_profile_layer_cost {t n : ℕ} (A : Fin t → Finset (Fin n))
    (h : Fin t) (top : ∀ i, (A i).card ≤ (A h).card)
    {z : ℝ} (hz : 0 < z) (lim : ∀ i, ((A i).card:ℝ) * z ≤ 1)
    (F : Finset (Fin t) → ℝ) (l : Law A F z) (sup : convexAbove h F) :
    ∃ k, ColoringAnchor.valid (fun i => (A i).card) k h ∧
      ColoringAnchor.cost (fun i => (A i).card) k h z ≤ 0 := by
  exact finish l top sup hz lim _ {h} (mem_singleton_self _) le_rfl _ (fun _ _ => rfl)
    rfl (fun _ => le_rfl) (start l top sup hz)
