import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveProtectedConcentration
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_five_protected_loss_collision

Topic: fair_division   Node: 241f9ce4c09f

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Extension of the cyclic offer argument in subadditive_half_mms_three_occurrences to selected classes and a protected successor. Compare arXiv:2612.31277 §4 and arXiv:2506.20317 Theorem 11.

A tuple is a function from Fin 5 to Fin 5. It is allowed when the values at positions 0 and 1 are less than 4. Successors are taken cyclically modulo five. For every map f from all tuples to Fin 5 there exist allowed tuples x,y and an index i such that f(x)=f(y)=i, x and y agree at i and they differ at every position other than i and its successor. There is no condition at the successor.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

namespace MmsWeak
open Finset
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

lemma heads (P : X → Y → Z → Prop)
    (hit : ∀ x y z a b c, P x y z → P a b c → x = a ∨ y = b ∨ z = c)
    (ny : ¬∃ b, ∀ x y z, P x y z → y = b)
    (nz : ¬∃ c, ∀ x y z, P x y z → z = c) [Nonempty Y] :
    ∃ a b c d e, P a b c ∧ P a d e ∧ b ≠ d ∧ c ≠ e := by
  push Not at ny nz
  obtain ⟨x,y,z,r,_⟩ := ny (Classical.choice inferInstance)
  obtain ⟨u,v,w,s,vy⟩ := ny y
  have one (x y z u v w) (h : P x y z) (g : P u v w) (hv : y ≠ v) (hw : z ≠ w) :
      ∃ a b c d e, P a b c ∧ P a d e ∧ b ≠ d ∧ c ≠ e := by
    have e := (hit _ _ _ _ _ _ h g).resolve_right (fun e => e.elim hv hw)
    subst u
    exact ⟨_,_,_,_,_,h,g,hv,hw⟩
  by_cases wz : w = z
  · obtain ⟨i,j,k,t,kz⟩ := nz z
    by_cases jy : j = y
    · exact one _ _ _ _ _ _ t s (by rw [jy]; exact vy.symm) (by rw [wz]; exact kz)
    exact one _ _ _ _ _ _ t r jy kz
  exact one _ _ _ _ _ _ s r vy wz

lemma size (P : X → Y → Z → Prop) [DecidablePred (fun t : X × Y × Z => P t.1 t.2.1 t.2.2)]
    [Nonempty Y] (hx : 3 ≤ Fintype.card X)
    (hit : ∀ x y z a b c, P x y z → P a b c → x = a ∨ y = b ∨ z = c)
    (nx : ¬∃ a, ∀ x y z, P x y z → x = a)
    (ny : ¬∃ b, ∀ x y z, P x y z → y = b)
    (nz : ¬∃ c, ∀ x y z, P x y z → z = c) :
    (univ.filter (fun t : X × Y × Z => P t.1 t.2.1 t.2.2)).card + 2 ≤
      Fintype.card X + Fintype.card Y + Fintype.card Z := by
  classical
  obtain ⟨a,b,c,d,e,h,g,bd,ce⟩ := heads P hit ny nz
  push Not at nx
  obtain ⟨u,v,w,t,ua⟩ := nx a
  let S := univ.filter (fun t : X × Y × Z => P t.1 t.2.1 t.2.2)
  let I := S.filter (fun p => p.1 = a)
  let J := S.filter (fun p => ¬p.1 = a)
  have ins : I.card + 1 ≤ Fintype.card Y + Fintype.card Z := by
    let r := univ.image (fun z : Z => (a,v,z))
    let l := (univ.erase v).image (fun y : Y => (a,y,w))
    have sub : I ⊆ r ∪ l := by
      rintro ⟨x,y,z⟩ hp
      obtain ⟨hm,rfl⟩ := mem_filter.mp hp
      have eq := (hit _ _ _ _ _ _ t (show P x y z from (mem_filter.mp hm).2)).resolve_left ua
      by_cases vy : v = y
      · exact mem_union_left _ (mem_image.mpr ⟨z,mem_univ _,by simp [vy]⟩)
      have wz := eq.resolve_left vy
      exact mem_union_right _ (mem_image.mpr ⟨y,mem_erase.mpr ⟨Ne.symm vy,mem_univ _⟩,by simp [wz]⟩)
    have p := (card_le_card sub).trans (card_union_le _ _)
    have rc : r.card ≤ Fintype.card Z := card_image_le.trans (le_of_eq card_univ)
    have lc : l.card ≤ (univ.erase v).card := card_image_le
    have s := card_erase_add_one (mem_univ v)
    rw [card_univ] at s
    omega
  have desc (x y z) (hp : (x,y,z) ∈ J) : x ≠ a ∧ ((y = b ∧ z = e) ∨ (y = d ∧ z = c)) := by
    obtain ⟨hp,ne⟩ := mem_filter.mp hp
    have hh : P x y z := (mem_filter.mp hp).2
    refine ⟨ne,?_⟩
    rcases (hit _ _ _ _ _ _ hh h).resolve_left ne with yb|zc <;>
      rcases (hit _ _ _ _ _ _ hh g).resolve_left ne with yd|ze
    · exact (bd (yb.symm.trans yd)).elim
    · exact Or.inl ⟨yb,ze⟩
    · exact Or.inr ⟨yd,zc⟩
    · exact (ce (zc.symm.trans ze)).elim
  have out : J.card + 1 ≤ Fintype.card X := by
    by_cases one : ∃ x, (x,b,e) ∈ J ∧ (x,d,c) ∈ J
    · obtain ⟨x,hx1,hx2⟩ := one
      have sub : J ⊆ {(x,b,e),(x,d,c)} := by
        rintro ⟨i,j,k⟩ hi
        have hp : P i j k := (mem_filter.mp (mem_filter.mp hi).1).2
        rcases (desc _ _ _ hi).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · have p := (hit _ _ _ _ _ _ hp (mem_filter.mp (mem_filter.mp hx2).1).2).resolve_right
            (fun h => h.elim bd ce.symm)
          simp [p]
        · have p := (hit _ _ _ _ _ _ hp (mem_filter.mp (mem_filter.mp hx1).1).2).resolve_right
            (fun h => h.elim bd.symm ce)
          simp [p]
      have e₁ := card_le_card sub
      have e₂ := card_insert_le (x,b,e) ({(x,d,c)} : Finset (X × Y × Z))
      rw [card_singleton] at e₂
      omega
    have inj : Set.InjOn Prod.fst (J : Set (X × Y × Z)) := by
      rintro ⟨i,j,k⟩ hp ⟨i',j',k'⟩ hq he
      change i = i' at he
      subst i'
      rcases (desc _ _ _ hp).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases (desc _ _ _ hq).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact (one ⟨_,hp,hq⟩).elim
      · exact (one ⟨_,hq,hp⟩).elim
      · rfl
    have sub : J.image Prod.fst ⊆ univ.erase a := by
      intro x hx
      obtain ⟨⟨i,j,k⟩,hi,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨(desc _ _ _ hi).1,mem_univ _⟩
    have e₁ := card_le_card sub
    rw [card_image_of_injOn inj] at e₁
    have e₂ := card_erase_add_one (mem_univ a)
    rw [card_univ] at e₂
    omega
  have eq : I.card + J.card = S.card := card_filter_add_card_filter_not _
  change S.card + 2 ≤ _
  omega
end MmsWeak

namespace MmsBox
open Finset
noncomputable section
open Classical

variable {X Y Z U V W Ω : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] [Fintype Ω]

def mark (p : Prop) : ℕ := if p then 1 else 0
def qty (P : X → Prop) : ℕ := ∑ x, mark (P x)

lemma mk (P : X → Prop) : qty P = (univ.filter P).card := by simp [qty,mark]

lemma mono {P Q : X → Prop} (le : ∀ x, P x → Q x) : qty P ≤ qty Q := by
  rw [mk,mk]
  exact card_le_card fun x h => mem_filter.mpr ⟨mem_univ _,le x (mem_filter.mp h).2⟩

lemma qual {P Q : X → Prop} (eq : ∀ x, P x ↔ Q x) : qty P = qty Q :=
  congrArg qty (funext fun x => propext (eq x))

lemma bound (P : X → Prop) : qty P ≤ Fintype.card X := by
  rw [mk]
  exact card_le_univ _

lemma reorder (e : X ≃ Y) (P : X → Prop) (Q : Y → Prop) (eq : ∀ x, P x ↔ Q (e x)) :
    qty P = qty Q :=
  Fintype.sum_equiv e _ _ (fun x => congrArg mark (propext (eq x)))

lemma split (P : X × Y → Prop) : qty P = ∑ x, qty (fun y => P (x,y)) := by
  simp only [qty,Fintype.sum_prod_type]

lemma independent (P : X → Prop) (Q : Y → Prop) :
    qty (fun z : X × Y => P z.1 ∧ Q z.2) = qty P * qty Q := by
  simp only [qty,Fintype.sum_prod_type,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : P x <;> simp [mark,h]

lemma cylinder (P : X → Prop) (Y : Type) [Fintype Y] :
    qty (fun z : X × Y => P z.1) = qty P * Fintype.card Y := by
  simp [qty,Fintype.sum_prod_type,mul_comm,Finset.mul_sum]

lemma total (P : X → Prop) :
    qty P + qty (fun x => ¬ P x) = Fintype.card X := by
  rw [mk,mk,card_filter_add_card_filter_not,card_univ]

lemma add {P Q R : X → Prop} (sub : ∀ x, R x → P x ∨ Q x) :
    qty R ≤ qty P + qty Q := by
  rw [mk,mk,mk]
  exact (card_le_card (show univ.filter R ⊆ univ.filter P ∪ univ.filter Q from by
    intro x h
    rcases sub x (mem_filter.mp h).2 with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩))).trans (card_union_le _ _)

lemma both {P Q R : X → Prop} (sub : ∀ x, P x → R x) (sub' : ∀ x, Q x → R x)
    (dis : ∀ x, P x → Q x → False) : qty P + qty Q ≤ qty R := by
  rw [mk,mk,mk,←card_union_of_disjoint]
  · apply card_le_card
    apply union_subset
    · exact fun x h => mem_filter.mpr ⟨mem_univ _,sub x (mem_filter.mp h).2⟩
    · exact fun x h => mem_filter.mpr ⟨mem_univ _,sub' x (mem_filter.mp h).2⟩
  exact disjoint_left.mpr fun {x} a b => dis _ (mem_filter.mp a).2 (mem_filter.mp b).2

lemma graph (P : X → Prop) (f : X → Y) :
    qty (fun z : X × Y => P z.1 ∧ z.2 = f z.1) = qty P := by
  rw [split]
  unfold qty
  apply sum_congr rfl
  intro x _
  by_cases e : P x <;> simp [mark,e]

-- A row chooses at each own value a star on one of three coordinates or a small projection.
structure Row (X Y Z W : Type) [Fintype Y] [Fintype Z] [Fintype W] where
  P : X → Y → Z → W → Prop
  tag : X → Fin 4
  left : X → Y
  mid : X → Z
  right : X → W
  pl : ∀ x y z w, P x y z w → tag x = 0 → y = left x
  pm : ∀ x y z w, P x y z w → tag x = 1 → z = mid x
  pr : ∀ x y z w, P x y z w → tag x = 2 → w = right x
  weak : ∀ x, tag x = 3 →
    qty (fun t : Y × Z × W => P x t.1 t.2.1 t.2.2) + 2 ≤
      Fintype.card Y + Fintype.card Z + Fintype.card W

namespace Row
variable (R : Row X Y Z W)

def n (j : Fin 4) : ℕ := qty (fun x => R.tag x = j)

lemma count : R.n 0 + R.n 1 + R.n 2 + R.n 3 = Fintype.card X := by
  simp only [n,qty,←sum_add_distrib]
  have h (i : Fin 4) : mark (i = 0) + mark (i = 1) + mark (i = 2) + mark (i = 3) = 1 := by
    fin_cases i <;> simp [mark]
  simp [h]

def low (p : X × Y × Z × W) : Prop := R.tag p.1 = 3 ∧ R.P p.1 p.2.1 p.2.2.1 p.2.2.2

lemma small :
    qty R.low ≤ R.n 3 * (Fintype.card Y + Fintype.card Z + Fintype.card W - 2) := by
  rw [split,n,qty,sum_mul]
  apply sum_le_sum
  intro x _
  by_cases h : R.tag x = 3
  · simp only [low,h,true_and,show mark True = 1 by simp [mark],one_mul]
    have := R.weak x h
    omega
  simp [qty,mark,low,h]

lemma build [Nonempty Y] [Nonempty Z] [Nonempty W] (size : 3 ≤ Fintype.card Y)
    (P : X → Y → Z → W → Prop)
    (hit : ∀ x y z w a b c, P x y z w → P x a b c → y = a ∨ z = b ∨ w = c) :
    ∃ r : Row X Y Z W, r.P = P := by
  have one (x : X) : ∃ (i : Fin 4) (a : Y) (b : Z) (c : W),
      (∀ y z w, P x y z w → i = 0 → y = a) ∧
      (∀ y z w, P x y z w → i = 1 → z = b) ∧
      (∀ y z w, P x y z w → i = 2 → w = c) ∧
      (i = 3 → qty (fun t : Y × Z × W => P x t.1 t.2.1 t.2.2) + 2 ≤
        Fintype.card Y + Fintype.card Z + Fintype.card W) := by
    let a := Classical.choice (inferInstance : Nonempty Y)
    let b := Classical.choice (inferInstance : Nonempty Z)
    let c := Classical.choice (inferInstance : Nonempty W)
    by_cases hy : ∃ m, ∀ y z w, P x y z w → y = m
    · obtain ⟨m,h⟩ := hy
      exact ⟨0,m,b,c,fun y z w hp _ => h y z w hp,by simp,by simp,by simp⟩
    by_cases hz : ∃ m, ∀ y z w, P x y z w → z = m
    · obtain ⟨m,h⟩ := hz
      exact ⟨1,a,m,c,by simp,fun y z w hp _ => h y z w hp,by simp,by simp⟩
    by_cases hw : ∃ m, ∀ y z w, P x y z w → w = m
    · obtain ⟨m,h⟩ := hw
      exact ⟨2,a,b,m,by simp,by simp,fun y z w hp _ => h y z w hp,by simp⟩
    refine ⟨3,a,b,c,by simp,by simp,by simp,fun _ => ?_⟩
    rw [MmsBox.mk]
    exact MmsWeak.size (P x) size (hit x) hy hz hw
  choose i a b c h using one
  exact ⟨⟨P,i,a,b,c,fun x => (h x).1,fun x => (h x).2.1,fun x => (h x).2.2.1,
    fun x => (h x).2.2.2⟩,rfl⟩

end Row
end
end MmsBox

namespace MmsBox
noncomputable section
open Classical Finset
variable {X Y Z W Ω T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [Fintype Ω] [Fintype T]

lemma outside (e : Ω ≃ (X × Y) × Z) (source : X → Prop) (target : X → Y)
    (H : Z → Prop) (P Q : Ω → Prop)
    (sub : ∀ t, P t → H (e t).2) (sub' : ∀ t, Q t → H (e t).2)
    (dis : ∀ t, P t → Q t → False) :
    Fintype.card Ω * qty (fun t => (source (e t).1.1 ∧ (e t).1.2 = target (e t).1.1) ∧
      ¬ H (e t).2) ≤
      qty source * (Fintype.card Z * (Fintype.card Ω - (qty P + qty Q))) := by
  have m := both sub sub' dis
  let flip := e.trans (Equiv.prodComm _ _)
  have mh : qty (fun t => H (e t).2) = qty H * Fintype.card (X × Y) :=
    (reorder flip _ (fun z => H z.1) (fun _ => .rfl)).trans (cylinder H _)
  rw [mh] at m
  have size : Fintype.card Ω = Fintype.card (X × Y) * Fintype.card Z :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  let L (z : X × Y) := source z.1 ∧ z.2 = target z.1
  have eq := reorder e (fun t => L (e t).1 ∧ ¬ H (e t).2)
    (fun z => L z.1 ∧ ¬ H z.2) (fun _ => .rfl)
  rw [independent L (fun z => ¬ H z)] at eq
  have ge : qty L = qty source := graph _ _
  rw [ge] at eq
  change Fintype.card Ω * qty (fun t => L (e t).1 ∧ ¬ H (e t).2) ≤ _
  rw [eq, mul_left_comm]
  refine Nat.mul_le_mul_left _ ?_
  rw [size]
  have he : Fintype.card (X × Y) * qty (fun z => ¬ H z) ≤
      Fintype.card (X × Y) * Fintype.card Z - (qty P + qty Q) := by
    have te := congrArg (fun a => Fintype.card (X × Y) * a) (total H)
    try dsimp at te
    rw [mul_add] at te
    rw [mul_comm (qty H)] at m
    omega
  rw [mul_right_comm,mul_comm _ (Fintype.card Z)]
  exact Nat.mul_le_mul_left _ he

lemma incident (P : T → X → Z → Prop) (I : X → T → Prop)
    (O : T → X → Prop) (F : T → Prop)
    (sub : ∀ t x z, P t x z → I x t ∨ O t x)
    (unique : ∀ t x y, O t x → O t y → x = y)
    (δ : ℕ) (δle : δ ≤ Fintype.card Z)
    (cut : ∀ t x, I x t → (∀ y, ¬O t y) → ¬ F t →
      qty (P t x) + δ ≤ Fintype.card Z)
    (ic : qty (fun z : X × T => I z.1 z.2) ≤ 5)
    (sz : Fintype.card X ≤ 5) (hX : 1 ≤ Fintype.card X) :
    let w := Fintype.card Z
    let r := qty (fun z : X × T => I z.1 z.2)
    let s := qty (fun z : T × X => O z.1 z.2)
    qty (fun z : T × X × Z => P z.1 z.2.1 z.2.2) ≤
      w * (r+s) - (r - ((Fintype.card X - 1)*s + 5*min 1 (qty F))) * δ := by
  classical
  let w := Fintype.card Z
  let n := Fintype.card X
  let a (t) := qty fun x => I x t
  let b (t) := qty (O t)
  let c (t) := qty fun z : X × Z => P t z.1 z.2
  have crude (t) : c t ≤ w * (a t + b t) := by
    have le := mono (P := fun z : X × Z => P t z.1 z.2)
      (Q := fun z => I z.1 t ∨ O t z.1) (fun z h => sub t _ _ h)
    rw [cylinder (fun x => I x t ∨ O t x) Z,mul_comm] at le
    exact le.trans (Nat.mul_le_mul_left _ (add (fun _ h => h)))
  have per (t) : c t + a t * δ ≤ w * (a t + b t) +
      ((n-1)*b t + 5*mark (F t))*δ := by
    have le : a t ≤ n := bound _
    by_cases h : F t
    · have z : mark (F t) = 1 := by simp [mark,h]
      rw [z]
      exact Nat.add_le_add (crude t) (Nat.mul_le_mul_right _ (by unfold n at *; omega))
    by_cases o : ∃ y, O t y
    · obtain ⟨y,hy⟩ := o
      have e : b t = 1 := by
        unfold b
        rw [mk,card_eq_one]
        refine ⟨y,?_⟩
        ext x
        exact ⟨fun hx => mem_singleton.mpr (unique _ _ _ (mem_filter.mp hx).2 hy),
          fun hx => mem_filter.mpr ⟨mem_univ _,(mem_singleton.mp hx).symm ▸ hy⟩⟩
      by_cases low : a t < n
      · exact Nat.add_le_add (crude t) (Nat.mul_le_mul_right _ (by rw [e]; omega))
      have eq : a t = n := by omega
      have top : c t ≤ w*n := by
        have top := bound (fun z : X × Z => P t z.1 z.2)
        rw [Fintype.card_prod,mul_comm] at top
        exact top
      have r : n * δ = (n-1)*δ + δ := by
        rw [← Nat.succ_mul, show (n-1).succ = n by unfold n; omega]
      rw [e,eq,mul_one,mul_add,mul_one,add_mul,r]
      unfold w at *
      omega
    push Not at o
    have u : c t + a t*δ ≤ w*a t := by
      unfold c a
      rw [split]
      unfold qty
      rw [sum_mul,←sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro x _
      by_cases i : I x t
      · simpa [qty,mark,i,w] using cut t x i o h
      have none (z) : ¬ P t x z := fun e => (sub _ _ _ e).elim i (o x)
      simp [mark,i,none]
    exact u.trans ((Nat.mul_le_mul_left w (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  have ra : qty (fun z : X × T => I z.1 z.2) = ∑ t, a t := by
    exact (reorder (Equiv.prodComm X T) _ (fun z => I z.2 z.1)
      (fun _ => .rfl)).trans (split _)
  have rb : qty (fun z : T × X => O z.1 z.2) = ∑ t, b t := split _
  have rc : qty (fun z : T × X × Z => P z.1 z.2.1 z.2.2) = ∑ t, c t := split _
  dsimp only
  rw [ra,rb,rc]
  have s := sum_le_sum (s := univ) (fun t _ => per t)
  simp only [sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum] at s
  have base := sum_le_sum (s := univ) (fun t _ => crude t)
  simp only [←Finset.mul_sum,sum_add_distrib] at base
  let m := (n-1)*(∑ t, b t) + 5*min 1 (qty F)
  by_cases h : (∑ t, a t) ≤ m
  · rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.sub_zero]
    exact base
  rw [ra] at ic
  have fm : min 1 (qty F) = qty F := by unfold m at h; omega
  rw [fm,Nat.sub_mul]
  change _ ≤ w * (_ + _) - (_ - ((n-1)*_ + 5*qty F)*δ)
  change (∑ t, c t) + (∑ t, a t)*δ ≤ w*((∑ t, a t) + (∑ t, b t)) + ((n-1)*(∑ t, b t) + 5*qty F)*δ at s
  omega
end
end MmsBox

namespace MmsPrice

def fee (n r u v : ℕ) := r * u + (n-r) * v

def line (n u v p : ℕ) := n * max (u-p) v

lemma price {n r : ℕ} (u v p : ℕ) (h : r ≤ n) :
    fee n r u v ≤ r * p + line n u v p := by
  unfold fee line
  have a : u ≤ p + max (u-p) v := by omega
  have b : v ≤ max (u-p) v := le_max_right _ _
  have e : r + (n - r) = n := by omega
  have z := congrArg (fun q => q * max (u-p) v) e
  try dsimp at z
  rw [add_mul] at z
  have j := Nat.mul_le_mul_left r a
  rw [mul_add] at j
  have k := Nat.mul_le_mul_left (n-r) b
  omega

def bill (n m r u v w i j k l : ℕ) :=
  let f (p : ℕ) := l*p + line n u i p + line m v j p + line r w k p
  min (min (f 0) (f (u-i))) (min (f (v-j)) (f (w-k)))

lemma fees {n m r a b c l : ℕ} (u v w i j k : ℕ)
    (ha : a ≤ n) (hb : b ≤ m) (hc : c ≤ r) (ht : a + b + c ≤ l) :
    fee n a u i + fee m b v j + fee r c w k ≤ bill n m r u v w i j k l := by
  have z (p : ℕ) : fee n a u i + fee m b v j + fee r c w k ≤
      l*p + line n u i p + line m v j p + line r w k p := by
    have e := Nat.mul_le_mul_right p ht
    rw [add_mul,add_mul] at e
    have := price u i p ha
    have := price v j p hb
    have := price w k p hc
    omega
  exact le_min (le_min (z 0) (z _)) (le_min (z _) (z _))

def weight (p i j : ℕ) := p * (2000 - (i+j))

def limit0 (x a c : ℕ) : ℕ :=
  if x = 0 then 4 else if x = 1 then 15 else if x = 2 then 6 else
  if x = 3 then (if a+c ≥ 4 then 7 else 6) else
  if a+c ≥ 7 then 6 else if a+c = 6 ∧ (a=5 ∨ c=5) then 5 else 4

def gate0 (x a c : ℕ) : Prop := (2 ≤ x ∨ 4 ≤ a+c) ∧ (x ≤ 2 ∨ a ≤ 2 ∨ c ≤ 2)
instance (x a c : ℕ) : Decidable (gate0 x a c) := by unfold gate0; infer_instance

def gate1 (x s : ℕ) : Prop := x ≤ 1 ∨ 7 ≤ s ∨ (x = 4 ∧ 5 ≤ s)
instance (x s : ℕ) : Decidable (gate1 x s) := by unfold gate1; infer_instance

def limit1 (x s : ℕ) : ℕ :=
  if x = 0 then (if 5 ≤ s then 10 else 3) else if x = 1 then 3 else
  if x = 2 then 10 else if x = 3 then (if 8 ≤ s then 10 else 3) else
  if 7 ≤ s then 10 else 6

lemma split {x a b c d y : ℕ} (hx : x ≤ 4) (ha : a+b ≤ 5) (hc : c+d ≤ 5)
    (hy : y ≤ 5) (p : x ≤ 2 ∨ a ≤ 2 ∨ c ≤ 2) :
    (gate0 x a c ∧ b+d+y ≤ limit0 x a c) ∨ (gate1 x (b+d+y) ∧
      a+c ≤ limit1 x (b+d+y) ∧ (x = 4 → b+d+y = 5 → a+c ≤ 5 ∨ (a ≤ 4 ∧ c ≤ 4))) := by
  unfold gate0 gate1 limit0 limit1
  interval_cases x <;> norm_num <;> (try split_ifs) <;> omega

def cost0 (x a c h i j k l : ℕ) : ℕ :=
  let u := weight 100 j k
  let v := weight 100 i k
  let w := weight 100 i j
  let r := max 110000 (weight 80 h j)
  let s := max 110000 (weight 80 h k)
  let t := max 96000 (weight 80 h (min i j))
  2000*(h+i+j+k+52*l) + (4-x)*max 120000 (weight 100 i (min j k)) +
    bill (5-a) (5-c) 5 u v w r s t (limit0 x a c)

def smallBill (n m r s u v x p : ℕ) :=
  let g (a c : ℕ) := bill a c 0 u v 0 r s 0 p + (n-a)*r + (m-c)*s
  if x ≤ 2 then g n m else max (g (min n 2) m) (g n (min m 2))

def cost1 (x b d y h i j k l : ℕ) : ℕ :=
  let u := weight 100 j k
  let v := weight 100 i k
  let r := max 110000 (weight 80 h j)
  let s := max 110000 (weight 80 h k)
  let q := b+d+y
  let z := if x = 4 ∧ q = 5 then max (smallBill (5-b) (5-d) r s u v x 5)
    (smallBill (min (5-b) 4) (min (5-d) 4) r s u v x 6 +
     (5-b-min (5-b) 4)*r + (5-d-min (5-d) 4)*s)
    else smallBill (5-b) (5-d) r s u v x (limit1 x q)
  2000*(h+i+j+k+60*l) + 4 * max 104000 (max (weight 100 (min i j) k) (weight 100 i j)) +
    (5-y) * max 96000 (weight 80 h (min i j)) + z

def mass (u p q z r e : ℕ) := p * (r+z) - (r - ((q-1)*z + 5*e)) * (p/u)

def test0 (x a c s t v e g f : ℕ) : Bool :=
  let l := 4-s-t-v
  decide (cost0 x a c (mass 5 125 4 0 x e) (mass 5 100 5 s a g)
    (mass 5 100 5 t c f) (100*v) l < 4000000)
def test1 (x b d y s t e g f : ℕ) : Bool :=
  let u := if x = 4 then 4 else 5
  decide (cost1 x b d y (125*x) (mass u 100 5 0 b e) (mass u 100 5 s d g)
    (mass u 100 5 t y f) (4-x-s-t) < 4000000)

def every : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n+1, f => f (n+1) && every n f

def flags (n : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  if n = 0 then f 0 0 0 else if n = 1 then f 1 0 0 && f 0 1 0 && f 0 0 1 else
  if n = 2 then f 1 1 0 && f 0 1 1 && f 1 0 1 else f 1 1 1

def table0 (x : ℕ) : Bool :=
  every 5 fun a => every 5 fun c =>
  if gate0 x a c then
    every 4 fun s => every (4-s) fun t => every (4-s-t) fun v =>
      flags (4-s-t-v) (test0 x a c s t v)
  else true

def table1 (x : ℕ) : Bool :=
  every 5 fun b => every 5 fun d => every 5 fun y =>
  if gate1 x (b+d+y) ∧ (b ≤ 2 ∨ d ≤ 2 ∨ y ≤ 2) then
    every (4-x) fun s => every (4-x-s) fun t =>
      flags (4-x-s-t) (test1 x b d y s t)
  else true


lemma every_yes {n i : ℕ} {f : ℕ → Bool} (h : every n f = true) (hi : i ≤ n) :
    f i = true := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i; exact h
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i = n+1
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

lemma flags_yes {e g f n : ℕ} {P : ℕ → ℕ → ℕ → Bool} (h : flags n P = true)
    (he : e ≤ 1) (hg : g ≤ 1) (hf : f ≤ 1) (total : e+g+f ≤ n) :
    ∃ i j k : ℕ, e ≤ i ∧ g ≤ j ∧ f ≤ k ∧ P i j k = true := by
  unfold flags at h
  split_ifs at h
  · exact ⟨0,0,0,by omega,by omega,by omega,h⟩
  · simp only [Bool.and_eq_true] at h
    by_cases e0 : e = 0
    · by_cases g0 : g = 0
      · exact ⟨0,0,1,by omega,by omega,hf,h.2⟩
      · exact ⟨0,1,0,by omega,hg,by omega,h.1.2⟩
    · exact ⟨1,0,0,he,by omega,by omega,h.1.1⟩
  · simp only [Bool.and_eq_true] at h
    by_cases e0 : e = 0
    · exact ⟨0,1,1,by omega,hg,hf,h.1.2⟩
    by_cases g0 : g = 0
    · exact ⟨1,0,1,he,by omega,hf,h.2⟩
    · exact ⟨1,1,0,he,hg,by omega,h.1.1⟩
  · exact ⟨1,1,1,he,hg,hf,h⟩

lemma mass_mono {e f : ℕ} (u p q z r : ℕ) (he : e ≤ f) :
    mass u p q z r e ≤ mass u p q z r f := by
  unfold mass
  apply Nat.sub_le_sub_left
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by omega) _)

lemma caps0 (check : every 4 table0 = true) {x a c s t v e g f : ℕ}
    (hx : x ≤ 4) (ha : a ≤ 5) (hc : c ≤ 5) (ok : gate0 x a c)
    (he : e ≤ 1) (hg : g ≤ 1) (hf : f ≤ 1) (hs : s+t+v+e+g+f ≤ 4) :
    ∃ i j k, e ≤ i ∧ g ≤ j ∧ f ≤ k ∧
      cost0 x a c (mass 5 125 4 0 x i) (mass 5 100 5 s a j)
        (mass 5 100 5 t c k) (100*v) (4-s-t-v) < 4000000 := by
  have h := every_yes check hx
  unfold table0 at h
  have h := every_yes (every_yes h ha) hc
  simp only [if_pos ok] at h
  have h := every_yes (every_yes (every_yes h (show s ≤ 4 by omega))
    (show t ≤ 4-s by omega)) (show v ≤ 4-s-t by omega)
  obtain ⟨i,j,k,h1,h2,h3,h4⟩ := flags_yes h he hg hf (by omega)
  exact ⟨_,_,_,h1,h2,h3,of_decide_eq_true h4⟩

lemma caps1 (check : every 4 table1 = true) {x b d y s t e g f : ℕ}
    (hb : b ≤ 5) (hd : d ≤ 5) (hy : y ≤ 5) (ok : gate1 x (b+d+y))
    (low : b ≤ 2 ∨ d ≤ 2 ∨ y ≤ 2)
    (he : e ≤ 1) (hg : g ≤ 1) (hf : f ≤ 1) (hs : x+s+t+e+g+f ≤ 4) :
    ∃ i j k, e ≤ i ∧ g ≤ j ∧ f ≤ k ∧
      cost1 x b d y (125*x) (mass (if x=4 then 4 else 5) 100 5 0 b i)
        (mass (if x=4 then 4 else 5) 100 5 s d j)
        (mass (if x=4 then 4 else 5) 100 5 t y k) (4-x-s-t) < 4000000 := by
  have h := every_yes check (show x ≤ 4 by omega)
  unfold table1 at h
  have h := every_yes (every_yes (every_yes h hb) hd) hy
  rw [if_pos ⟨ok,low⟩] at h
  have h := every_yes (every_yes h (show s ≤ 4-x by omega)) (show t ≤ 4-x-s by omega)
  obtain ⟨i,j,k,h1,h2,h3,h4⟩ := flags_yes h he hg hf (by omega)
  exact ⟨_,_,_,h1,h2,h3,of_decide_eq_true h4⟩

lemma checked0 : every 4 table0 = true := by decide +kernel
lemma checked1 : every 4 table1 = true := by decide +kernel
end MmsPrice

namespace MmsPrice

lemma two_fees {n m a c x p : ℕ} (u v r s : ℕ)
    (ha : a ≤ n) (hc : c ≤ m) (low : x ≤ 2 ∨ a ≤ 2 ∨ c ≤ 2) (sum : a+c ≤ p) :
    fee n a u r + fee m c v s ≤ smallBill n m r s u v x p := by
  have aux (i j : ℕ) (hi : a ≤ i) (hj : c ≤ j) (ni : i ≤ n) (mj : j ≤ m) :
      fee n a u r + fee m c v s ≤ bill i j 0 u v 0 r s 0 p + (n-i)*r + (m-j)*s := by
    have A := fees u v 0 r s 0 hi hj (show 0 ≤ 0 by omega) (show a+c+0 ≤ p by omega)
    have B : n-a = i-a+(n-i) := by omega
    have C : m-c = j-c+(m-j) := by omega
    unfold fee at *
    rw [B,C,add_mul,add_mul]
    omega
  unfold smallBill
  dsimp
  split
  · exact aux _ _ ha hc le_rfl le_rfl
  · by_cases h : a ≤ 2
    · exact le_max_of_le_left (aux _ _ (le_min ha h) hc (min_le_left _ _) le_rfl)
    · exact le_max_of_le_right (aux _ _ ha (le_min hc (by omega)) le_rfl (min_le_left _ _))

lemma second {n m a c x q : ℕ} (u v r s : ℕ)
    (ha : a ≤ n) (hc : c ≤ m) (low : x ≤ 2 ∨ a ≤ 2 ∨ c ≤ 2)
    (sum : a+c ≤ limit1 x q) (ex : x = 4 → q = 5 → a+c ≤ 5 ∨ a ≤ 4 ∧ c ≤ 4) :
    fee n a u r + fee m c v s ≤
      (if x = 4 ∧ q = 5 then max (smallBill n m r s u v x 5)
        (smallBill (min n 4) (min m 4) r s u v x 6 + (n - min n 4)*r + (m - min m 4)*s)
      else smallBill n m r s u v x (limit1 x q)) := by
  split
  next h =>
    rcases ex h.1 h.2 with e|⟨aa,cc⟩
    · exact le_max_of_le_left (two_fees _ _ _ _ ha hc low e)
    have lim : a+c ≤ 6 := by simpa [limit1,h.1,h.2] using sum
    have le := two_fees u v r s (le_min ha aa) (le_min hc cc) low lim
    apply le_max_of_le_right
    have B : n-a = min n 4-a+(n-min n 4) := by omega
    have C : m-c = min m 4-c+(m-min m 4) := by omega
    unfold fee at *
    rw [B,C,add_mul,add_mul]
    omega
  exact two_fees _ _ _ _ ha hc low sum

end MmsPrice

namespace MmsPrice

def total (w ab ac ad bc bd cd h i j k : ℕ) : ℕ :=
  2000 * (h+i+j+k) + w +
    weight ab j k + weight ac i k + weight ad i j +
    weight bc h k + weight bd h j + weight cd h i

lemma inc {h i j k h' i' j' k' : ℕ} (w ab ac ad bc bd cd : ℕ)
    (hh : h ≤ h') (hi : i ≤ i') (hj : j ≤ j') (hk : k ≤ k')
    (ha : bc+bd+cd ≤ 2000) (hb : ac+ad+cd ≤ 2000)
    (hc : ab+ad+bd ≤ 2000) (hd : ab+ac+bc ≤ 2000) :
    total w ab ac ad bc bd cd h i j k ≤
      total w ab ac ad bc bd cd h' i' j' k' := by
  have diff {x y a b : ℕ} (p : ℕ) (hx : x ≤ a) (hy : y ≤ b) :
      weight p x y + p*x + p*y ≤ weight p a b + p*a + p*b := by
    unfold weight
    simp only [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have gain {x a z : ℕ} (hx : x ≤ a) (hz : z ≤ 2000) :
      2000*x + z*a ≤ 2000*a + z*x := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [mul_add,mul_add]
    have := Nat.mul_le_mul_right d hz
    omega
  unfold total
  linarith only [diff ab hj hk,diff ac hi hk,diff ad hi hj,
    diff bc hh hk,diff bd hh hj,diff cd hh hi,
    gain hh ha,gain hi hb,gain hj hc,gain hk hd]

end MmsPrice
namespace MmsBox
open Finset
noncomputable section
open Classical

variable {T A B C D : Type} [Fintype T] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
abbrev Cell (T A B C D : Type) := T × A × B × C × D

structure Grid (T A B C D : Type) [Fintype T] [Fintype A] [Fintype B] [Fintype C] [Fintype D] where
  t : Row T B C D
  a : Row A C D T
  b : Row B D T A
  c : Row C T A B
  d : Row D A B C
  full : ∀ t₀ a₀ b₀ c₀ d₀, t.P t₀ b₀ c₀ d₀ ∨ a.P a₀ c₀ d₀ t₀ ∨
    b.P b₀ d₀ t₀ a₀ ∨ c.P c₀ t₀ a₀ b₀ ∨ d.P d₀ a₀ b₀ c₀

namespace Grid
variable (G : Grid T A B C D)

def ha (t : T) (a : A) := G.a.tag a = 2 ∧ t = G.a.right a
def hb (t : T) (b : B) := (G.b.tag b = 1 ∧ t = G.b.mid b) ∨ (G.t.tag t = 0 ∧ b = G.t.left t)
def hc (t : T) (c : C) := (G.c.tag c = 0 ∧ t = G.c.left c) ∨ (G.t.tag t = 1 ∧ c = G.t.mid t)
def hd (t : T) (d : D) := G.t.tag t = 2 ∧ d = G.t.right t

def edge (z : Cell T A B C D) (i : Fin 4) : Prop :=
  ![G.ha z.1 z.2.1, G.hb z.1 z.2.2.1, G.hc z.1 z.2.2.2.1, G.hd z.1 z.2.2.2.2] i

def active (t : T) (i : Fin 4) : Prop :=
  ![∃ a, G.ha t a, ∃ b, G.hb t b, ∃ c, G.hc t c, ∃ d, G.hd t d] i

def priorities (p : T → Fin 4) : Prop :=
  (∀ t, G.t.tag t = 0 → p t = 1) ∧
  (∀ t, G.t.tag t = 1 → p t = 2) ∧
  (∀ t, G.t.tag t = 2 → p t = 3) ∧
  ∀ t i, G.active t i → G.active t (p t)

lemma choose_priority : ∃ p, G.priorities p := by
  have aux (t) : ∃ i : Fin 4,
      (G.t.tag t = 0 → i = 1) ∧ (G.t.tag t = 1 → i = 2) ∧
      (G.t.tag t = 2 → i = 3) ∧ ∀ j, G.active t j → G.active t i := by
    by_cases a : G.t.tag t = 0
    · exact ⟨1,fun _ => rfl,by simp [a],by simp [a],fun _ _ => show ∃ b, G.hb t b from
        ⟨_,Or.inr ⟨a,rfl⟩⟩⟩
    by_cases b : G.t.tag t = 1
    · exact ⟨2,by simp [b],fun _ => rfl,by simp [b],fun _ _ => show ∃ c, G.hc t c from
        ⟨_,Or.inr ⟨b,rfl⟩⟩⟩
    by_cases c : G.t.tag t = 2
    · exact ⟨3,by simp [c],by simp [c],fun _ => rfl,fun _ _ => show ∃ d, G.hd t d from
        ⟨_,c,rfl⟩⟩
    by_cases h : ∃ i, G.active t i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun e => (a e).elim,fun e => (b e).elim,fun e => (c e).elim,fun _ _ => hi⟩
    exact ⟨0,fun e => (a e).elim,fun e => (b e).elim,fun e => (c e).elim,
      fun i e => (h ⟨i,e⟩).elim⟩
  choose p hp using aux
  exact ⟨p,fun t => (hp t).1,fun t => (hp t).2.1,fun t => (hp t).2.2.1,fun t => (hp t).2.2.2⟩

def marked (p : T → Fin 4) (J : Cell T A B C D → Fin 4 → Prop) : Prop :=
  (∀ z i, J z i → G.edge z i) ∧ (∀ z i j, J z i → J z j → i = j) ∧
  (∀ z i, G.edge z i → ∃ j, J z j) ∧ (∀ z, G.edge z (p z.1) → J z (p z.1))

lemma choose_marks (p : T → Fin 4) : ∃ J, G.marked p J := by
  have aux (z) : ∃ i, ((∃ j, G.edge z j) → G.edge z i) ∧ (G.edge z (p z.1) → i = p z.1) := by
    by_cases e : G.edge z (p z.1)
    · exact ⟨_,fun _ => e,fun _ => rfl⟩
    by_cases h : ∃ j, G.edge z j
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ => hj,fun hp => (e hp).elim⟩
    exact ⟨p z.1,fun r => (h r).elim,fun _ => rfl⟩
  choose m hm using aux
  exact ⟨fun z i => G.edge z i ∧ m z = i,fun _ _ h => h.1,
    fun _ _ _ h k => h.2.symm.trans k.2,fun z i h => ⟨_,(hm z).1 ⟨i,h⟩,rfl⟩,
    fun z h => ⟨h,(hm z).2 h⟩⟩

def free (p : T → Fin 4) (i : Fin 4) (t : T) := G.t.tag t = 3 ∧ p t = i
def flag (p : T → Fin 4) (i : Fin 4) := min 1 (qty (G.free p i))

lemma flag_sum (p : T → Fin 4) : G.flag p 0 + G.flag p 1 + G.flag p 2 ≤ G.t.n 3 := by
  have h : qty (G.free p 0) + qty (G.free p 1) + qty (G.free p 2) ≤ G.t.n 3 := by
    simp only [Row.n,qty,←sum_add_distrib]
    apply sum_le_sum
    intro t _
    by_cases h : G.t.tag t = 3
    · obtain ⟨i,e⟩ := (show ∃ i, p t = i from ⟨_,rfl⟩)
      fin_cases i <;> simp [free,mark,h,e]
    · simp [free,mark,h]
  unfold flag
  omega

lemma p_ne (p : T → Fin 4) (hp : G.priorities p) (i : Fin 4) (hi : i ≠ 3) (t : T)
    (ho : (i = 1 → G.t.tag t ≠ 0) ∧ (i = 2 → G.t.tag t ≠ 1))
    (hn : ¬ G.free p i t) : i ≠ p t := by
  intro e
  have l := hp.1 t
  have m := hp.2.1 t
  have r := hp.2.2.1 t
  unfold free at hn
  omega

end Grid
end
end MmsBox

namespace MmsBox
open Finset
noncomputable section
open Classical

lemma avoid {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]
    (e : Ω ≃ X × Y) (P : Ω → Prop) (x : X)
    (no : ∀ z, P z → (e z).1 ≠ x)
    (u : ℕ) (hu : 1 ≤ u) (size : Fintype.card X ≤ u) :
    qty P + Fintype.card Ω / u ≤ Fintype.card Ω := by
  have aux : qty (fun z => (e z).1 = x) = Fintype.card Y := by
    rw [reorder e _ (fun z => z.1 = x) (fun _ => .rfl),cylinder (fun y => y = x) Y]
    simp [qty,mark]
  have s := both (R := fun _ => True) (P := P) (Q := fun z => (e z).1 = x)
    (fun _ _ => trivial) (fun _ _ => trivial) no
  rw [aux] at s
  have le : Fintype.card Ω / u ≤ Fintype.card Y := by
    rw [Fintype.card_congr e,Fintype.card_prod]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_right _ size)).trans
      (le_of_eq (Nat.mul_div_cancel_left _ hu))
  exact (Nat.add_le_add_left le _).trans (s.trans (bound _))

variable {T A B C D : Type} [Fintype T] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
namespace Grid
variable (G : Grid T A B C D)

def sizes (_G : Grid T A B C D) (p : T → Fin 4) (u : ℕ) : Prop := ∀ t : T,
  ![Fintype.card A,Fintype.card B,Fintype.card C,Fintype.card D] (p t) ≤ u

variable {p : T → Fin 4} {J : Cell T A B C D → Fin 4 → Prop} {u : ℕ}

lemma charge_a (hp : G.priorities p) (hj : G.marked p J) (hu : 1 ≤ u) (hs : G.sizes p u)
    (low : 1 ≤ Fintype.card A) (high : Fintype.card A ≤ 5) :
    qty (fun z => J z 0) ≤ MmsPrice.mass u (Fintype.card (B × C × D))
      (Fintype.card A) 0 (G.a.n 2) (G.flag p 0) := by
  let P (t : T) (a : A) (z : B × C × D) := J (t,a,z.1,z.2.1,z.2.2) 0
  let I (a : A) (t : T) := G.a.tag a = 2 ∧ t = G.a.right a
  let O := (fun (_ : T) (_ : A) => False)
  let E : Cell T A B C D ≃ T × A × B × C × D :=
    ⟨fun z => (z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2), fun z => (z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  have hI : qty (fun z : A × T => I z.1 z.2) = G.a.n 2 :=
    graph (fun a => G.a.tag a = 2) G.a.right
  have hO : qty (fun z : T × A => O z.1 z.2) = 0 := by simp [qty,mark,O]
  have hit (t a z) (h : P t a z) : I a t ∨ O t a :=
    Or.inl (hj.1 _ _ h)
  have uniq : ∀ t x y, O t x → O t y → x = y := by
    simp [O]
  have cut (t a) (ii : I a t) (no : ∀ y, ¬ O t y) (nf : ¬ G.free p 0 t) :
      qty (P t a) + Fintype.card (B × C × D) / u ≤ Fintype.card (B × C × D) := by
    have ha : G.active t 0 := show ∃ x, G.ha t x from ⟨a,ii⟩
    have hb := hp.2.2.2 t 0 ha
    have hh := hs t
    have ne : (0 : Fin 4) ≠ p t := by
      refine G.p_ne p hp 0 (by decide) t ?_ nf
      constructor
      · intro h; contradiction
      · intro h; contradiction
    have miss : ∀ z : B × C × D, G.edge (t,a,z.1,z.2.1,z.2.2) (p t) → ¬ P t a z :=
      fun z e => fun h => ne (hj.2.1 _ _ _ h (hj.2.2.2 _ e))
    generalize he : p t = j at hb hh ne miss
    fin_cases j
    · exact (ne rfl).elim
    · obtain ⟨v,hv⟩ := (show ∃ v, G.hb t v from hb)
      let E' : (B × C × D) ≃ B × C × D :=
        ⟨fun z => (z.1,z.2.1,z.2.2), fun z => (z.1,z.2.1,z.2.2), fun _ => rfl, fun _ => rfl⟩
      refine avoid E' (P t a) v ?_ u hu hh
      intro z hz eq
      change z.1 = v at eq
      refine miss z ?_ hz
      change G.hb t z.1
      rwa [eq]
    · obtain ⟨v,hv⟩ := (show ∃ v, G.hc t v from hb)
      let E' : (B × C × D) ≃ C × B × D :=
        ⟨fun z => (z.2.1,z.1,z.2.2), fun z => (z.2.1,z.1,z.2.2), fun _ => rfl, fun _ => rfl⟩
      refine avoid E' (P t a) v ?_ u hu hh
      intro z hz eq
      change z.2.1 = v at eq
      refine miss z ?_ hz
      change G.hc t z.2.1
      rwa [eq]
    · obtain ⟨v,hv⟩ := (show ∃ v, G.hd t v from hb)
      let E' : (B × C × D) ≃ D × B × C :=
        ⟨fun z => (z.2.2,z.1,z.2.1), fun z => (z.2.1,z.2.2,z.1), fun _ => rfl, fun _ => rfl⟩
      refine avoid E' (P t a) v ?_ u hu hh
      intro z hz eq
      change z.2.2 = v at eq
      refine miss z ?_ hz
      change G.hd t z.2.2
      rwa [eq]
  have ic : qty (fun z : A × T => I z.1 z.2) ≤ 5 := hI.le.trans ((bound _).trans high)
  have r := incident P I O (G.free p 0) hit uniq _ (Nat.div_le_self _ _) cut ic high low
  dsimp only at r
  rw [hI,hO] at r
  exact (reorder E _ (fun z => P z.1 z.2.1 z.2.2) (fun _ => .rfl)).le.trans r

lemma charge_b (hp : G.priorities p) (hj : G.marked p J) (hu : 1 ≤ u) (hs : G.sizes p u)
    (low : 1 ≤ Fintype.card B) (high : Fintype.card B ≤ 5) :
    qty (fun z => J z 1) ≤ MmsPrice.mass u (Fintype.card (A × C × D))
      (Fintype.card B) (G.t.n 0) (G.b.n 1) (G.flag p 1) := by
  let P (t : T) (b : B) (z : A × C × D) := J (t,z.1,b,z.2.1,z.2.2) 1
  let I (b : B) (t : T) := G.b.tag b = 1 ∧ t = G.b.mid b
  let O := (fun (t : T) b => G.t.tag t = 0 ∧ b = G.t.left t)
  let E : Cell T A B C D ≃ T × B × A × C × D :=
    ⟨fun z => (z.1,z.2.2.1,z.2.1,z.2.2.2.1,z.2.2.2.2), fun z => (z.1,z.2.2.1,z.2.1,z.2.2.2.1,z.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  have hI : qty (fun z : B × T => I z.1 z.2) = G.b.n 1 :=
    graph (fun b => G.b.tag b = 1) G.b.mid
  have hO : qty (fun z : T × B => O z.1 z.2) = G.t.n 0 :=
    graph (fun t => G.t.tag t = 0) G.t.left
  have hit (t b z) (h : P t b z) : I b t ∨ O t b :=
    hj.1 _ _ h
  have uniq : ∀ t x y, O t x → O t y → x = y := by
    exact fun _ _ _ r s => r.2.trans s.2.symm
  have cut (t b) (ii : I b t) (no : ∀ y, ¬ O t y) (nf : ¬ G.free p 1 t) :
      qty (P t b) + Fintype.card (A × C × D) / u ≤ Fintype.card (A × C × D) := by
    have ha : G.active t 1 := show ∃ x, G.hb t x from ⟨b,Or.inl ii⟩
    have hb := hp.2.2.2 t 1 ha
    have hh := hs t
    have ne : (1 : Fin 4) ≠ p t := by
      refine G.p_ne p hp 1 (by decide) t ?_ nf
      constructor
      · exact fun _ h => no _ ⟨h,rfl⟩
      · intro h; contradiction
    have miss : ∀ z : A × C × D, G.edge (t,z.1,b,z.2.1,z.2.2) (p t) → ¬ P t b z :=
      fun z e => fun h => ne (hj.2.1 _ _ _ h (hj.2.2.2 _ e))
    generalize he : p t = j at hb hh ne miss
    fin_cases j
    · obtain ⟨v,hv⟩ := (show ∃ v, G.ha t v from hb)
      let E' : (A × C × D) ≃ A × C × D :=
        ⟨fun z => (z.1,z.2.1,z.2.2), fun z => (z.1,z.2.1,z.2.2), fun _ => rfl, fun _ => rfl⟩
      refine avoid E' (P t b) v ?_ u hu hh
      intro z hz eq
      change z.1 = v at eq
      refine miss z ?_ hz
      change G.ha t z.1
      rwa [eq]
    · exact (ne rfl).elim
    · obtain ⟨v,hv⟩ := (show ∃ v, G.hc t v from hb)
      let E' : (A × C × D) ≃ C × A × D :=
        ⟨fun z => (z.2.1,z.1,z.2.2), fun z => (z.2.1,z.1,z.2.2), fun _ => rfl, fun _ => rfl⟩
      refine avoid E' (P t b) v ?_ u hu hh
      intro z hz eq
      change z.2.1 = v at eq
      refine miss z ?_ hz
      change G.hc t z.2.1
      rwa [eq]
    · obtain ⟨v,hv⟩ := (show ∃ v, G.hd t v from hb)
      let E' : (A × C × D) ≃ D × A × C :=
        ⟨fun z => (z.2.2,z.1,z.2.1), fun z => (z.2.1,z.2.2,z.1), fun _ => rfl, fun _ => rfl⟩
      refine avoid E' (P t b) v ?_ u hu hh
      intro z hz eq
      change z.2.2 = v at eq
      refine miss z ?_ hz
      change G.hd t z.2.2
      rwa [eq]
  have ic : qty (fun z : B × T => I z.1 z.2) ≤ 5 := hI.le.trans ((bound _).trans high)
  have r := incident P I O (G.free p 1) hit uniq _ (Nat.div_le_self _ _) cut ic high low
  dsimp only at r
  rw [hI,hO] at r
  exact (reorder E _ (fun z => P z.1 z.2.1 z.2.2) (fun _ => .rfl)).le.trans r

lemma charge_c (hp : G.priorities p) (hj : G.marked p J) (hu : 1 ≤ u) (hs : G.sizes p u)
    (low : 1 ≤ Fintype.card C) (high : Fintype.card C ≤ 5) :
    qty (fun z => J z 2) ≤ MmsPrice.mass u (Fintype.card (A × B × D))
      (Fintype.card C) (G.t.n 1) (G.c.n 0) (G.flag p 2) := by
  let P (t : T) (c : C) (z : A × B × D) := J (t,z.1,z.2.1,c,z.2.2) 2
  let I (c : C) (t : T) := G.c.tag c = 0 ∧ t = G.c.left c
  let O := (fun (t : T) c => G.t.tag t = 1 ∧ c = G.t.mid t)
  let E : Cell T A B C D ≃ T × C × A × B × D :=
    ⟨fun z => (z.1,z.2.2.2.1,z.2.1,z.2.2.1,z.2.2.2.2), fun z => (z.1,z.2.2.1,z.2.2.2.1,z.2.1,z.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  have hI : qty (fun z : C × T => I z.1 z.2) = G.c.n 0 :=
    graph (fun c => G.c.tag c = 0) G.c.left
  have hO : qty (fun z : T × C => O z.1 z.2) = G.t.n 1 :=
    graph (fun t => G.t.tag t = 1) G.t.mid
  have hit (t c z) (h : P t c z) : I c t ∨ O t c :=
    hj.1 _ _ h
  have uniq : ∀ t x y, O t x → O t y → x = y := by
    exact fun _ _ _ r s => r.2.trans s.2.symm
  have cut (t c) (ii : I c t) (no : ∀ y, ¬ O t y) (nf : ¬ G.free p 2 t) :
      qty (P t c) + Fintype.card (A × B × D) / u ≤ Fintype.card (A × B × D) := by
    have ha : G.active t 2 := show ∃ x, G.hc t x from ⟨c,Or.inl ii⟩
    have hb := hp.2.2.2 t 2 ha
    have hh := hs t
    have ne : (2 : Fin 4) ≠ p t := by
      refine G.p_ne p hp 2 (by decide) t ?_ nf
      constructor
      · intro h; contradiction
      · exact fun _ h => no _ ⟨h,rfl⟩
    have miss : ∀ z : A × B × D, G.edge (t,z.1,z.2.1,c,z.2.2) (p t) → ¬ P t c z :=
      fun z e => fun h => ne (hj.2.1 _ _ _ h (hj.2.2.2 _ e))
    generalize he : p t = j at hb hh ne miss
    fin_cases j
    · obtain ⟨v,hv⟩ := (show ∃ v, G.ha t v from hb)
      let E' : (A × B × D) ≃ A × B × D :=
        ⟨fun z => (z.1,z.2.1,z.2.2), fun z => (z.1,z.2.1,z.2.2), fun _ => rfl, fun _ => rfl⟩
      refine avoid E' (P t c) v ?_ u hu hh
      intro z hz eq
      change z.1 = v at eq
      refine miss z ?_ hz
      change G.ha t z.1
      rwa [eq]
    · obtain ⟨v,hv⟩ := (show ∃ v, G.hb t v from hb)
      let E' : (A × B × D) ≃ B × A × D :=
        ⟨fun z => (z.2.1,z.1,z.2.2), fun z => (z.2.1,z.1,z.2.2), fun _ => rfl, fun _ => rfl⟩
      refine avoid E' (P t c) v ?_ u hu hh
      intro z hz eq
      change z.2.1 = v at eq
      refine miss z ?_ hz
      change G.hb t z.2.1
      rwa [eq]
    · exact (ne rfl).elim
    · obtain ⟨v,hv⟩ := (show ∃ v, G.hd t v from hb)
      let E' : (A × B × D) ≃ D × A × B :=
        ⟨fun z => (z.2.2,z.1,z.2.1), fun z => (z.2.1,z.2.2,z.1), fun _ => rfl, fun _ => rfl⟩
      refine avoid E' (P t c) v ?_ u hu hh
      intro z hz eq
      change z.2.2 = v at eq
      refine miss z ?_ hz
      change G.hd t z.2.2
      rwa [eq]
  have ic : qty (fun z : C × T => I z.1 z.2) ≤ 5 := hI.le.trans ((bound _).trans high)
  have r := incident P I O (G.free p 2) hit uniq _ (Nat.div_le_self _ _) cut ic high low
  dsimp only at r
  rw [hI,hO] at r
  exact (reorder E _ (fun z => P z.1 z.2.1 z.2.2) (fun _ => .rfl)).le.trans r

lemma charge_d (hj : G.marked p J) :
    qty (fun z => J z 3) ≤ Fintype.card (A × B × C) * G.t.n 2 := by
  let e : Cell T A B C D ≃ (T × D) × (A × B × C) :=
    ⟨fun z => ((z.1,z.2.2.2.2),z.2.1,z.2.2.1,z.2.2.2.1),
     fun z => (z.1.1,z.2.1,z.2.2.1,z.2.2.2,z.1.2),fun _ => rfl,fun _ => rfl⟩
  let P (u : T × D) := G.hd u.1 u.2
  have le : qty (fun z => J z 3) ≤ qty (fun z => P (e z).1) := mono (fun z h => hj.1 z 3 h)
  have eq : qty P = G.t.n 2 := graph (fun t => G.t.tag t = 2) G.t.right
  rw [reorder e _ (fun z => P z.1) (fun _ => .rfl),cylinder P _,eq,mul_comm] at le
  exact le

end Grid
end
end MmsBox

namespace MmsBox
open Finset
noncomputable section
open Classical

variable {T A B C D : Type} [Fintype T] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
namespace Grid
variable (G : Grid T A B C D)
variable {p : T → Fin 4} {J : Cell T A B C D → Fin 4 → Prop}

def lowt (z : Cell T A B C D) := G.t.low (z.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2)
lemma covert : qty G.lowt ≤ G.t.n 3 * (Fintype.card B + Fintype.card C + Fintype.card D - 2) * Fintype.card A := by
  let e : Cell T A B C D ≃ (T × B × C × D) × (A) :=
    ⟨fun z => ((z.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2),z.2.1),
     fun z => (z.1.1,z.2,z.1.2.1,z.1.2.2.1,z.1.2.2.2),fun _ => rfl,fun _ => rfl⟩
  rw [reorder e G.lowt (fun z => G.t.low z.1) (fun _ => .rfl),cylinder G.t.low _]
  exact Nat.mul_le_mul_right _ (Row.small G.t)

def lowa (z : Cell T A B C D) := G.a.low (z.2.1,z.2.2.2.1,z.2.2.2.2,z.1)
lemma covera : qty G.lowa ≤ G.a.n 3 * (Fintype.card C + Fintype.card D + Fintype.card T - 2) * Fintype.card B := by
  let e : Cell T A B C D ≃ (A × C × D × T) × (B) :=
    ⟨fun z => ((z.2.1,z.2.2.2.1,z.2.2.2.2,z.1),z.2.2.1),
     fun z => (z.1.2.2.2,z.1.1,z.2,z.1.2.1,z.1.2.2.1),fun _ => rfl,fun _ => rfl⟩
  rw [reorder e G.lowa (fun z => G.a.low z.1) (fun _ => .rfl),cylinder G.a.low _]
  exact Nat.mul_le_mul_right _ (Row.small G.a)

def lowb (z : Cell T A B C D) := G.b.low (z.2.2.1,z.2.2.2.2,z.1,z.2.1)
lemma coverb : qty G.lowb ≤ G.b.n 3 * (Fintype.card D + Fintype.card T + Fintype.card A - 2) * Fintype.card C := by
  let e : Cell T A B C D ≃ (B × D × T × A) × (C) :=
    ⟨fun z => ((z.2.2.1,z.2.2.2.2,z.1,z.2.1),z.2.2.2.1),
     fun z => (z.1.2.2.1,z.1.2.2.2,z.1.1,z.2,z.1.2.1),fun _ => rfl,fun _ => rfl⟩
  rw [reorder e G.lowb (fun z => G.b.low z.1) (fun _ => .rfl),cylinder G.b.low _]
  exact Nat.mul_le_mul_right _ (Row.small G.b)

def lowc (z : Cell T A B C D) := G.c.low (z.2.2.2.1,z.1,z.2.1,z.2.2.1)
lemma coverc : qty G.lowc ≤ G.c.n 3 * (Fintype.card T + Fintype.card A + Fintype.card B - 2) * Fintype.card D := by
  let e : Cell T A B C D ≃ (C × T × A × B) × (D) :=
    ⟨fun z => ((z.2.2.2.1,z.1,z.2.1,z.2.2.1),z.2.2.2.2),
     fun z => (z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.1.1,z.2),fun _ => rfl,fun _ => rfl⟩
  rw [reorder e G.lowc (fun z => G.c.low z.1) (fun _ => .rfl),cylinder G.c.low _]
  exact Nat.mul_le_mul_right _ (Row.small G.c)

def lowd (z : Cell T A B C D) := G.d.low (z.2.2.2.2,z.2.1,z.2.2.1,z.2.2.2.1)
lemma coverd : qty G.lowd ≤ G.d.n 3 * (Fintype.card A + Fintype.card B + Fintype.card C - 2) * Fintype.card T := by
  let e : Cell T A B C D ≃ (D × A × B × C) × (T) :=
    ⟨fun z => ((z.2.2.2.2,z.2.1,z.2.2.1,z.2.2.2.1),z.1),
     fun z => (z.2,z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.1.1),fun _ => rfl,fun _ => rfl⟩
  rw [reorder e G.lowd (fun z => G.d.low z.1) (fun _ => .rfl),cylinder G.d.low _]
  exact Nat.mul_le_mul_right _ (Row.small G.d)

def outac (z : Cell T A B C D) := (G.a.tag z.2.1 = 0 ∧ z.2.2.2.1 = G.a.left z.2.1) ∧ ¬ (G.hb z.1 z.2.2.1 ∨ G.hd z.1 z.2.2.2.2)
lemma coverac (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) * qty G.outac ≤
      G.a.n 0 * (Fintype.card (T × B × D) * (Fintype.card (Cell T A B C D) -
        (qty (fun z => J z 1) + qty (fun z => J z 3)))) := by
  let e : Cell T A B C D ≃ (A × C) × (T × B × D) :=
    ⟨fun z => ((z.2.1,z.2.2.2.1),(z.1,z.2.2.1,z.2.2.2.2)),
     fun z => (z.2.1,z.1.1,z.2.2.1,z.1.2,z.2.2.2),fun _ => rfl,fun _ => rfl⟩
  exact outside e (fun x => G.a.tag x = 0) G.a.left
    (fun z => G.hb z.1 z.2.1 ∨ G.hd z.1 z.2.2)
    (fun z => J z 1) (fun z => J z 3)
    (fun z h => Or.inl (hj.1 z _ h)) (fun z h => Or.inr (hj.1 z _ h))
    (fun z h g => (by decide : (1 : Fin 4) ≠ 3) (hj.2.1 z _ _ h g))

def outad (z : Cell T A B C D) := (G.a.tag z.2.1 = 1 ∧ z.2.2.2.2 = G.a.mid z.2.1) ∧ ¬ (G.hb z.1 z.2.2.1 ∨ G.hc z.1 z.2.2.2.1)
lemma coverad (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) * qty G.outad ≤
      G.a.n 1 * (Fintype.card (T × B × C) * (Fintype.card (Cell T A B C D) -
        (qty (fun z => J z 1) + qty (fun z => J z 2)))) := by
  let e : Cell T A B C D ≃ (A × D) × (T × B × C) :=
    ⟨fun z => ((z.2.1,z.2.2.2.2),(z.1,z.2.2.1,z.2.2.2.1)),
     fun z => (z.2.1,z.1.1,z.2.2.1,z.2.2.2,z.1.2),fun _ => rfl,fun _ => rfl⟩
  exact outside e (fun x => G.a.tag x = 1) G.a.mid
    (fun z => G.hb z.1 z.2.1 ∨ G.hc z.1 z.2.2)
    (fun z => J z 1) (fun z => J z 2)
    (fun z h => Or.inl (hj.1 z _ h)) (fun z h => Or.inr (hj.1 z _ h))
    (fun z h g => (by decide : (1 : Fin 4) ≠ 2) (hj.2.1 z _ _ h g))

def outbd (z : Cell T A B C D) := (G.b.tag z.2.2.1 = 0 ∧ z.2.2.2.2 = G.b.left z.2.2.1) ∧ ¬ (G.ha z.1 z.2.1 ∨ G.hc z.1 z.2.2.2.1)
lemma coverbd (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) * qty G.outbd ≤
      G.b.n 0 * (Fintype.card (T × A × C) * (Fintype.card (Cell T A B C D) -
        (qty (fun z => J z 0) + qty (fun z => J z 2)))) := by
  let e : Cell T A B C D ≃ (B × D) × (T × A × C) :=
    ⟨fun z => ((z.2.2.1,z.2.2.2.2),(z.1,z.2.1,z.2.2.2.1)),
     fun z => (z.2.1,z.2.2.1,z.1.1,z.2.2.2,z.1.2),fun _ => rfl,fun _ => rfl⟩
  exact outside e (fun x => G.b.tag x = 0) G.b.left
    (fun z => G.ha z.1 z.2.1 ∨ G.hc z.1 z.2.2)
    (fun z => J z 0) (fun z => J z 2)
    (fun z h => Or.inl (hj.1 z _ h)) (fun z h => Or.inr (hj.1 z _ h))
    (fun z h g => (by decide : (0 : Fin 4) ≠ 2) (hj.2.1 z _ _ h g))

def outba (z : Cell T A B C D) := (G.b.tag z.2.2.1 = 2 ∧ z.2.1 = G.b.right z.2.2.1) ∧ ¬ (G.hc z.1 z.2.2.2.1 ∨ G.hd z.1 z.2.2.2.2)
lemma coverba (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) * qty G.outba ≤
      G.b.n 2 * (Fintype.card (T × C × D) * (Fintype.card (Cell T A B C D) -
        (qty (fun z => J z 2) + qty (fun z => J z 3)))) := by
  let e : Cell T A B C D ≃ (B × A) × (T × C × D) :=
    ⟨fun z => ((z.2.2.1,z.2.1),(z.1,z.2.2.2.1,z.2.2.2.2)),
     fun z => (z.2.1,z.1.2,z.1.1,z.2.2.1,z.2.2.2),fun _ => rfl,fun _ => rfl⟩
  exact outside e (fun x => G.b.tag x = 2) G.b.right
    (fun z => G.hc z.1 z.2.1 ∨ G.hd z.1 z.2.2)
    (fun z => J z 2) (fun z => J z 3)
    (fun z h => Or.inl (hj.1 z _ h)) (fun z h => Or.inr (hj.1 z _ h))
    (fun z h g => (by decide : (2 : Fin 4) ≠ 3) (hj.2.1 z _ _ h g))

def outca (z : Cell T A B C D) := (G.c.tag z.2.2.2.1 = 1 ∧ z.2.1 = G.c.mid z.2.2.2.1) ∧ ¬ (G.hb z.1 z.2.2.1 ∨ G.hd z.1 z.2.2.2.2)
lemma coverca (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) * qty G.outca ≤
      G.c.n 1 * (Fintype.card (T × B × D) * (Fintype.card (Cell T A B C D) -
        (qty (fun z => J z 1) + qty (fun z => J z 3)))) := by
  let e : Cell T A B C D ≃ (C × A) × (T × B × D) :=
    ⟨fun z => ((z.2.2.2.1,z.2.1),(z.1,z.2.2.1,z.2.2.2.2)),
     fun z => (z.2.1,z.1.2,z.2.2.1,z.1.1,z.2.2.2),fun _ => rfl,fun _ => rfl⟩
  exact outside e (fun x => G.c.tag x = 1) G.c.mid
    (fun z => G.hb z.1 z.2.1 ∨ G.hd z.1 z.2.2)
    (fun z => J z 1) (fun z => J z 3)
    (fun z h => Or.inl (hj.1 z _ h)) (fun z h => Or.inr (hj.1 z _ h))
    (fun z h g => (by decide : (1 : Fin 4) ≠ 3) (hj.2.1 z _ _ h g))

def outcb (z : Cell T A B C D) := (G.c.tag z.2.2.2.1 = 2 ∧ z.2.2.1 = G.c.right z.2.2.2.1) ∧ ¬ (G.ha z.1 z.2.1 ∨ G.hd z.1 z.2.2.2.2)
lemma covercb (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) * qty G.outcb ≤
      G.c.n 2 * (Fintype.card (T × A × D) * (Fintype.card (Cell T A B C D) -
        (qty (fun z => J z 0) + qty (fun z => J z 3)))) := by
  let e : Cell T A B C D ≃ (C × B) × (T × A × D) :=
    ⟨fun z => ((z.2.2.2.1,z.2.2.1),(z.1,z.2.1,z.2.2.2.2)),
     fun z => (z.2.1,z.2.2.1,z.1.2,z.1.1,z.2.2.2),fun _ => rfl,fun _ => rfl⟩
  exact outside e (fun x => G.c.tag x = 2) G.c.right
    (fun z => G.ha z.1 z.2.1 ∨ G.hd z.1 z.2.2)
    (fun z => J z 0) (fun z => J z 3)
    (fun z h => Or.inl (hj.1 z _ h)) (fun z h => Or.inr (hj.1 z _ h))
    (fun z h g => (by decide : (0 : Fin 4) ≠ 3) (hj.2.1 z _ _ h g))

def outda (z : Cell T A B C D) := (G.d.tag z.2.2.2.2 = 0 ∧ z.2.1 = G.d.left z.2.2.2.2) ∧ ¬ (G.hb z.1 z.2.2.1 ∨ G.hc z.1 z.2.2.2.1)
lemma coverda (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) * qty G.outda ≤
      G.d.n 0 * (Fintype.card (T × B × C) * (Fintype.card (Cell T A B C D) -
        (qty (fun z => J z 1) + qty (fun z => J z 2)))) := by
  let e : Cell T A B C D ≃ (D × A) × (T × B × C) :=
    ⟨fun z => ((z.2.2.2.2,z.2.1),(z.1,z.2.2.1,z.2.2.2.1)),
     fun z => (z.2.1,z.1.2,z.2.2.1,z.2.2.2,z.1.1),fun _ => rfl,fun _ => rfl⟩
  exact outside e (fun x => G.d.tag x = 0) G.d.left
    (fun z => G.hb z.1 z.2.1 ∨ G.hc z.1 z.2.2)
    (fun z => J z 1) (fun z => J z 2)
    (fun z h => Or.inl (hj.1 z _ h)) (fun z h => Or.inr (hj.1 z _ h))
    (fun z h g => (by decide : (1 : Fin 4) ≠ 2) (hj.2.1 z _ _ h g))

def outdb (z : Cell T A B C D) := (G.d.tag z.2.2.2.2 = 1 ∧ z.2.2.1 = G.d.mid z.2.2.2.2) ∧ ¬ (G.ha z.1 z.2.1 ∨ G.hc z.1 z.2.2.2.1)
lemma coverdb (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) * qty G.outdb ≤
      G.d.n 1 * (Fintype.card (T × A × C) * (Fintype.card (Cell T A B C D) -
        (qty (fun z => J z 0) + qty (fun z => J z 2)))) := by
  let e : Cell T A B C D ≃ (D × B) × (T × A × C) :=
    ⟨fun z => ((z.2.2.2.2,z.2.2.1),(z.1,z.2.1,z.2.2.2.1)),
     fun z => (z.2.1,z.2.2.1,z.1.2,z.2.2.2,z.1.1),fun _ => rfl,fun _ => rfl⟩
  exact outside e (fun x => G.d.tag x = 1) G.d.mid
    (fun z => G.ha z.1 z.2.1 ∨ G.hc z.1 z.2.2)
    (fun z => J z 0) (fun z => J z 2)
    (fun z h => Or.inl (hj.1 z _ h)) (fun z h => Or.inr (hj.1 z _ h))
    (fun z h g => (by decide : (0 : Fin 4) ≠ 2) (hj.2.1 z _ _ h g))

def outdc (z : Cell T A B C D) := (G.d.tag z.2.2.2.2 = 2 ∧ z.2.2.2.1 = G.d.right z.2.2.2.2) ∧ ¬ (G.ha z.1 z.2.1 ∨ G.hb z.1 z.2.2.1)
lemma coverdc (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) * qty G.outdc ≤
      G.d.n 2 * (Fintype.card (T × A × B) * (Fintype.card (Cell T A B C D) -
        (qty (fun z => J z 0) + qty (fun z => J z 1)))) := by
  let e : Cell T A B C D ≃ (D × C) × (T × A × B) :=
    ⟨fun z => ((z.2.2.2.2,z.2.2.2.1),(z.1,z.2.1,z.2.2.1)),
     fun z => (z.2.1,z.2.2.1,z.2.2.2,z.1.2,z.1.1),fun _ => rfl,fun _ => rfl⟩
  exact outside e (fun x => G.d.tag x = 2) G.d.right
    (fun z => G.ha z.1 z.2.1 ∨ G.hb z.1 z.2.2)
    (fun z => J z 0) (fun z => J z 1)
    (fun z h => Or.inl (hj.1 z _ h)) (fun z h => Or.inr (hj.1 z _ h))
    (fun z h g => (by decide : (0 : Fin 4) ≠ 1) (hj.2.1 z _ _ h g))

lemma has (hj : G.marked p J) (z : Cell T A B C D) :
    J z 0 ∨ J z 1 ∨ J z 2 ∨ J z 3 ∨ G.lowt z ∨ G.lowa z ∨ G.lowb z ∨ G.lowc z ∨ G.lowd z ∨ G.outac z ∨ G.outad z ∨ G.outbd z ∨ G.outba z ∨ G.outca z ∨ G.outcb z ∨ G.outda z ∨ G.outdb z ∨ G.outdc z := by
  by_cases h : ∃ i, J z i
  · obtain ⟨i,h⟩ := h
    fin_cases i
    · exact Or.inl (h)
    · exact Or.inr (Or.inl (h))
    · exact Or.inr (Or.inr (Or.inl (h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h))))
  have no (i : Fin 4) : ¬G.edge z i := fun e => h (hj.2.2.1 _ i e)
  rcases G.full z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 with r|r|r|r|r
  · obtain ⟨k,he⟩ := (show ∃ k, G.t.tag z.1 = k from ⟨_,rfl⟩)
    fin_cases k
    · exact (no 1 (Or.inr ⟨he,G.t.pl _ _ _ _ r he⟩)).elim
    · exact (no 2 (Or.inr ⟨he,G.t.pm _ _ _ _ r he⟩)).elim
    · exact (no 3 ⟨he,G.t.pr _ _ _ _ r he⟩).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨he,r⟩)))))
  · obtain ⟨k,he⟩ := (show ∃ k, G.a.tag z.2.1 = k from ⟨_,rfl⟩)
    fin_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨he,G.a.pl _ _ _ _ r he⟩,fun e => e.elim (no 1) (no 3)⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨he,G.a.pm _ _ _ _ r he⟩,fun e => e.elim (no 1) (no 2)⟩)))))))))))
    · exact (no 0 ⟨he,G.a.pr _ _ _ _ r he⟩).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨he,r⟩))))))
  · obtain ⟨k,he⟩ := (show ∃ k, G.b.tag z.2.2.1 = k from ⟨_,rfl⟩)
    fin_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨he,G.b.pl _ _ _ _ r he⟩,fun e => e.elim (no 0) (no 2)⟩))))))))))))
    · exact (no 1 (Or.inl ⟨he,G.b.pm _ _ _ _ r he⟩)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨he,G.b.pr _ _ _ _ r he⟩,fun e => e.elim (no 2) (no 3)⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨he,r⟩)))))))
  · obtain ⟨k,he⟩ := (show ∃ k, G.c.tag z.2.2.2.1 = k from ⟨_,rfl⟩)
    fin_cases k
    · exact (no 2 (Or.inl ⟨he,G.c.pl _ _ _ _ r he⟩)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨he,G.c.pm _ _ _ _ r he⟩,fun e => e.elim (no 1) (no 3)⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨he,G.c.pr _ _ _ _ r he⟩,fun e => e.elim (no 0) (no 3)⟩)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨he,r⟩))))))))
  · obtain ⟨k,he⟩ := (show ∃ k, G.d.tag z.2.2.2.2 = k from ⟨_,rfl⟩)
    fin_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨he,G.d.pl _ _ _ _ r he⟩,fun e => e.elim (no 1) (no 2)⟩))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨he,G.d.pm _ _ _ _ r he⟩,fun e => e.elim (no 0) (no 2)⟩)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨⟨he,G.d.pr _ _ _ _ r he⟩,fun e => e.elim (no 0) (no 1)⟩)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨he,r⟩)))))))))

lemma union_bound (hj : G.marked p J) :
    Fintype.card (Cell T A B C D) ≤
      qty (fun z => J z 0) +
      qty (fun z => J z 1) +
      qty (fun z => J z 2) +
      qty (fun z => J z 3) +
      qty (G.lowt) +
      qty (G.lowa) +
      qty (G.lowb) +
      qty (G.lowc) +
      qty (G.lowd) +
      qty (G.outac) +
      qty (G.outad) +
      qty (G.outbd) +
      qty (G.outba) +
      qty (G.outca) +
      qty (G.outcb) +
      qty (G.outda) +
      qty (G.outdb) +
      qty (G.outdc) := by
  have le : ∀ z : Cell T A B C D, 1 ≤
      mark (J z 0) +
      mark (J z 1) +
      mark (J z 2) +
      mark (J z 3) +
      mark (G.lowt z) +
      mark (G.lowa z) +
      mark (G.lowb z) +
      mark (G.lowc z) +
      mark (G.lowd z) +
      mark (G.outac z) +
      mark (G.outad z) +
      mark (G.outbd z) +
      mark (G.outba z) +
      mark (G.outca z) +
      mark (G.outcb z) +
      mark (G.outda z) +
      mark (G.outdb z) +
      mark (G.outdc z) := by
    intro z
    rcases G.has hj z with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17
    · have : mark (J z 0) = 1 := if_pos h0
      omega
    · have : mark (J z 1) = 1 := if_pos h1
      omega
    · have : mark (J z 2) = 1 := if_pos h2
      omega
    · have : mark (J z 3) = 1 := if_pos h3
      omega
    · have : mark (G.lowt z) = 1 := if_pos h4
      omega
    · have : mark (G.lowa z) = 1 := if_pos h5
      omega
    · have : mark (G.lowb z) = 1 := if_pos h6
      omega
    · have : mark (G.lowc z) = 1 := if_pos h7
      omega
    · have : mark (G.lowd z) = 1 := if_pos h8
      omega
    · have : mark (G.outac z) = 1 := if_pos h9
      omega
    · have : mark (G.outad z) = 1 := if_pos h10
      omega
    · have : mark (G.outbd z) = 1 := if_pos h11
      omega
    · have : mark (G.outba z) = 1 := if_pos h12
      omega
    · have : mark (G.outca z) = 1 := if_pos h13
      omega
    · have : mark (G.outcb z) = 1 := if_pos h14
      omega
    · have : mark (G.outda z) = 1 := if_pos h15
      omega
    · have : mark (G.outdb z) = 1 := if_pos h16
      omega
    · have : mark (G.outdc z) = 1 := if_pos h17
      omega
  have e := Finset.sum_le_sum (s := univ) (fun z _ => le z)
  simpa only [qty,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] using e

lemma budget (hj : G.marked p J) (N : Fintype.card (Cell T A B C D) = 2000) :
    4000000 ≤ MmsPrice.total
      (2000 * (G.t.n 3 * (Fintype.card B + Fintype.card C + Fintype.card D - 2) * Fintype.card A +
          G.a.n 3 * (Fintype.card C + Fintype.card D + Fintype.card T - 2) * Fintype.card B +
          G.b.n 3 * (Fintype.card D + Fintype.card T + Fintype.card A - 2) * Fintype.card C +
          G.c.n 3 * (Fintype.card T + Fintype.card A + Fintype.card B - 2) * Fintype.card D +
          G.d.n 3 * (Fintype.card A + Fintype.card B + Fintype.card C - 2) * Fintype.card T))
      (G.b.n 2 * Fintype.card (T × C × D))
      (G.a.n 0 * Fintype.card (T × B × D) + G.c.n 1 * Fintype.card (T × B × D))
      (G.a.n 1 * Fintype.card (T × B × C) + G.d.n 0 * Fintype.card (T × B × C))
      (G.c.n 2 * Fintype.card (T × A × D))
      (G.b.n 0 * Fintype.card (T × A × C) + G.d.n 1 * Fintype.card (T × A × C))
      (G.d.n 2 * Fintype.card (T × A × B))
      (qty (fun z => J z 0)) (qty (fun z => J z 1))
      (qty (fun z => J z 2)) (qty (fun z => J z 3)) := by
  have le := Nat.mul_le_mul_left 2000 (G.union_bound hj)
  rw [N] at le
  have eac := G.coverac hj
  rw [N] at eac
  have ead := G.coverad hj
  rw [N] at ead
  have ebd := G.coverbd hj
  rw [N] at ebd
  have eba := G.coverba hj
  rw [N] at eba
  have eca := G.coverca hj
  rw [N] at eca
  have ecb := G.covercb hj
  rw [N] at ecb
  have eda := G.coverda hj
  rw [N] at eda
  have edb := G.coverdb hj
  rw [N] at edb
  have edc := G.coverdc hj
  rw [N] at edc
  unfold MmsPrice.total MmsPrice.weight
  linarith only [le,G.covert,G.covera,G.coverb,G.coverc,G.coverd,eac,ead,ebd,eba,eca,ecb,eda,edb,edc]

end Grid
end
end MmsBox
namespace MmsPrice

lemma product {u v : ℕ} (n : ℕ) (e : u ≤ v) : n*u ≤ n*v := Nat.mul_le_mul_left n e

lemma side (p x y z : ℕ) : weight p x y ≤ weight p x (min y z) :=
  Nat.mul_le_mul_left _ (by omega)
lemma side' (p x y z : ℕ) : weight p x z ≤ weight p x (min y z) :=
  Nat.mul_le_mul_left _ (by omega)

lemma sideL (p x y z : ℕ) : weight p y x ≤ weight p (min y z) x :=
  Nat.mul_le_mul_left _ (by omega)
lemma sideL' (p x y z : ℕ) : weight p z x ≤ weight p (min y z) x :=
  Nat.mul_le_mul_left _ (by omega)

lemma price0 (h i j k : ℕ) {n13 n14 n10 n24 n20 n21 n30 n31 n32 n41 n42 n43 w0 w1 w2 w3 w4 : ℕ}
    (r1 : n13 + n14 + n10 + w1 = 4)
    (r2 : n24 + n20 + n21 + w2 = 5)
    (r3 : n30 + n31 + n32 + w3 = 5)
    (r4 : n41 + n42 + n43 + w4 = 5)
    (lim : n21+n31+n41 ≤ limit0 n10 n20 n30) :
    total (2000*(w0*52 + w1*60 + w2*55 + w3*55 + w4*48))
      (n21*100) (n13*100 + n31*100) (n14*100 + n41*100) (n32*80) (n24*80 + n42*80) (n43*80) h i j k ≤
    cost0 n10 n20 n30 h i j k w0 := by
  let r := max 110000 (weight 80 h j)
  let s := max 110000 (weight 80 h k)
  let t := max 96000 (weight 80 h (min i j))
  have h1 := product n13 ((side' 100 i j k).trans (le_max_right 120000 _))
  have h2 := product n14 ((side 100 i j k).trans (le_max_right 120000 _))
  have h3 := product w1 (le_max_left 120000 (weight 100 i (min j k)))
  have h4 := product n24 (le_max_right 110000 (weight 80 h j))
  have h5 := product w2 (le_max_left 110000 (weight 80 h j))
  have h6 := product n32 (le_max_right 110000 (weight 80 h k))
  have h7 := product w3 (le_max_left 110000 (weight 80 h k))
  have h8 := product n42 ((side' 80 h i j).trans (le_max_right 96000 _))
  have h9 := product n43 ((side 80 h i j).trans (le_max_right 96000 _))
  have h10 := product w4 (le_max_left 96000 (weight 80 h (min i j)))
  have h11 := fees (weight 100 j k) (weight 100 i k) (weight 100 i j) r s t
    (show n21 ≤ 5-n20 by omega) (show n31 ≤ 5-n30 by omega) (show n41 ≤ 5 by omega) lim
  unfold fee at h11
  rw [show 5-n20-n21 = n24+w2 by omega, show 5-n30-n31 = n32+w3 by omega,
      show 5-n41 = n42+n43+w4 by omega] at h11
  unfold cost0 total
  rw [show 4-n10 = n13+n14+w1 by omega]
  unfold r s t at h11
  simp only [weight] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]

lemma price1 (h i j k : ℕ) {n10 n02 n03 n04 n24 n20 n21 n30 n31 n32 n41 n42 n43 w0 w1 w2 w3 w4 : ℕ}
    (r0 : n02 + n03 + n04 + w0 = 4)
    (r2 : n24 + n20 + n21 + w2 = 5)
    (r3 : n30 + n31 + n32 + w3 = 5)
    (r4 : n41 + n42 + n43 + w4 = 5)
    (low : n10 ≤ 2 ∨ n20 ≤ 2 ∨ n30 ≤ 2)
    (lim : n20+n30 ≤ limit1 n10 (n21+n31+n41))
    (ex : n10 = 4 → n21+n31+n41 = 5 → n20+n30 ≤ 5 ∨ (n20 ≤ 4 ∧ n30 ≤ 4)) :
    total (2000*(w1*60 + w2*55 + w3*55 + w4*48 + w0*52))
      (n32*80) (n24*80 + n42*80) (n20*100 + n02*100) (n43*80) (n30*100 + n03*100) (n04*100) i j k h ≤
    cost1 n10 n21 n31 n41 h i j k w1 := by
  let r := max 110000 (weight 80 h j)
  let s := max 110000 (weight 80 h k)
  let z := max (weight 100 (min i j) k) (weight 100 i j)
  have h1 := product n02 ((sideL' 100 k i j).trans
    ((le_max_left _ (weight 100 i j)).trans (le_max_right 104000 _)))
  have h2 := product n03 ((sideL 100 k i j).trans
    ((le_max_left _ (weight 100 i j)).trans (le_max_right 104000 _)))
  have h3 := product n04 ((le_max_right (weight 100 (min i j) k) (weight 100 i j)).trans
    (le_max_right 104000 _))
  have h4 := product w0 (le_max_left 104000 z)
  have h5 := product n24 (le_max_right 110000 (weight 80 h j))
  have h6 := product w2 (le_max_left 110000 (weight 80 h j))
  have h7 := product n32 (le_max_right 110000 (weight 80 h k))
  have h8 := product w3 (le_max_left 110000 (weight 80 h k))
  have h9 := product n42 ((side' 80 h i j).trans (le_max_right 96000 _))
  have h10 := product n43 ((side 80 h i j).trans (le_max_right 96000 _))
  have h11 := product w4 (le_max_left 96000 (weight 80 h (min i j)))
  have h12 := second (weight 100 j k) (weight 100 i k) r s
    (show n20 ≤ 5-n21 by omega) (show n30 ≤ 5-n31 by omega) low lim ex
  unfold fee at h12
  rw [show 5-n21-n20 = n24+w2 by omega,show 5-n31-n30 = n32+w3 by omega] at h12
  have h13 := congrArg (fun x => x * max 104000 z) r0
  unfold cost1 total
  rw [show 5-n41 = n42+n43+w4 by omega]
  unfold r s at h12
  unfold z at h4 h13
  simp only [weight,show i+h=h+i by omega,show j+h=h+j by omega,
    show k+h=h+k by omega] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]

end MmsPrice
namespace MmsBox.Grid
open MmsPrice Classical
attribute [local irreducible] Row.n MmsPrice.mass MmsPrice.total cost0 cost1

lemma fullTag {X : Type} [Fintype X] (P : X → Prop) (h : qty P = Fintype.card X) (t : X) : P t := by
  have he : Finset.univ.filter P = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [Finset.card_univ,←MmsBox.mk]
    exact h.ge
  exact (Finset.mem_filter.mp (show t ∈ Finset.univ.filter P by rw [he]; exact Finset.mem_univ t)).2

lemma reject0 (G : Grid (Fin 4) (Fin 4) (Fin 5) (Fin 5) (Fin 5))
    (gate : gate0 (G.a.n 2) (G.b.n 1) (G.c.n 0))
    (lim : (G.b.n 2)+(G.c.n 1)+(G.d.n 0) ≤ limit0 (G.a.n 2) (G.b.n 1) (G.c.n 0)) : False := by
  have r0 := G.t.count
  rw [Fintype.card_fin] at r0
  have r1 := G.a.count
  rw [Fintype.card_fin] at r1
  have r2 := G.b.count
  rw [Fintype.card_fin] at r2
  have r3 := G.c.count
  rw [Fintype.card_fin] at r3
  have r4 := G.d.count
  rw [Fintype.card_fin] at r4
  obtain ⟨p,hp⟩ := G.choose_priority
  obtain ⟨J,hJ⟩ := G.choose_marks p
  have eh := G.flag_sum p
  have e0 : G.flag p 0 ≤ 1 := min_le_left _ _
  have e1 : G.flag p 1 ≤ 1 := min_le_left _ _
  have e2 : G.flag p 2 ≤ 1 := min_le_left _ _
  obtain ⟨u,v,w,eu,ev,ew,check⟩ := caps0 checked0
    (s := G.t.n 0) (t := G.t.n 1) (v := G.t.n 2) (by omega) (by omega) (by omega)
    gate e0 e1 e2 (by omega)
  have hs : G.sizes p 5 := by
    intro t
    generalize p t = i
    fin_cases i <;> simp
  have hu : 1 ≤ 5 := by decide
  have ha := G.charge_a hp hJ hu hs (by simp) (by simp)
  norm_num only [Fintype.card_prod,Fintype.card_fin] at ha
  have la := ha.trans (mass_mono _ _ _ _ _ eu)
  have hb := G.charge_b hp hJ hu hs (by simp) (by simp)
  norm_num only [Fintype.card_prod,Fintype.card_fin] at hb
  have lb := hb.trans (mass_mono _ _ _ _ _ ev)
  have hc := G.charge_c hp hJ hu hs (by simp) (by simp)
  norm_num only [Fintype.card_prod,Fintype.card_fin] at hc
  have lc := hc.trans (mass_mono _ _ _ _ _ ew)
  have ld := G.charge_d hJ
  norm_num only [Fintype.card_prod,Fintype.card_fin] at ld
  have N : Fintype.card (Cell (Fin 4) (Fin 4) (Fin 5) (Fin 5) (Fin 5)) = 2000 := by
    simp [Cell]
  have le := G.budget hJ N
  simp only [mul_assoc] at le
  norm_num only [Fintype.card_prod,Fintype.card_fin] at le
  have le' := le.trans (MmsPrice.inc _ _ _ _ _ _ _ la lb lc ld
    (by linarith only [r0,r1,r2,r3,r4]) (by linarith only [r0,r1,r2,r3,r4]) (by linarith only [r0,r1,r2,r3,r4]) (by linarith only [r0,r1,r2,r3,r4]))
  have z := le'.trans (price0 (w0 := G.t.n 3) _ _ _ _ r1 r2 r3 r4 lim)
  rw [show 4 - G.t.n 0 - G.t.n 1 - G.t.n 2 = G.t.n 3 by omega] at check
  exact (not_lt_of_ge z) check
lemma reject1 (G : Grid (Fin 4) (Fin 5) (Fin 5) (Fin 5) (Fin 4))
    (low : (G.t.n 2) ≤ 2 ∨ (G.a.n 1) ≤ 2 ∨ (G.b.n 0) ≤ 2)
    (low' : (G.a.n 2) ≤ 2 ∨ (G.b.n 1) ≤ 2 ∨ (G.c.n 0) ≤ 2)
    (gate : gate1 (G.t.n 2) ((G.a.n 2)+(G.b.n 1)+(G.c.n 0)))
    (lim : (G.a.n 1)+(G.b.n 0) ≤ limit1 (G.t.n 2) ((G.a.n 2)+(G.b.n 1)+(G.c.n 0)))
    (ex : (G.t.n 2) = 4 → (G.a.n 2)+(G.b.n 1)+(G.c.n 0) = 5 → (G.a.n 1)+(G.b.n 0) ≤ 5 ∨ ((G.a.n 1) ≤ 4 ∧ (G.b.n 0) ≤ 4)) :
    False := by
  have r0 := G.d.count
  rw [Fintype.card_fin] at r0
  have r1 := G.t.count
  rw [Fintype.card_fin] at r1
  have r2 := G.a.count
  rw [Fintype.card_fin] at r2
  have r3 := G.b.count
  rw [Fintype.card_fin] at r3
  have r4 := G.c.count
  rw [Fintype.card_fin] at r4
  obtain ⟨p,hp⟩ := G.choose_priority
  obtain ⟨J,hJ⟩ := G.choose_marks p
  have eh := G.flag_sum p
  have e0 : G.flag p 0 ≤ 1 := min_le_left _ _
  have e1 : G.flag p 1 ≤ 1 := min_le_left _ _
  have e2 : G.flag p 2 ≤ 1 := min_le_left _ _
  obtain ⟨u,v,w,eu,ev,ew,check⟩ := caps1 checked1
    (s := G.t.n 0) (t := G.t.n 1) (b := G.a.n 2) (d := G.b.n 1) (y := G.c.n 0)
    (by omega) (by omega) (by omega) gate low' e0 e1 e2 (by omega)
  have hs : G.sizes p (if G.t.n 2 = 4 then 4 else 5) := by
    intro t
    split
    next hx =>
      have e : G.t.tag t = 2 := by
        apply fullTag (fun a => G.t.tag a = 2) _ t
        rw [Fintype.card_fin]
        simpa only [Row.n] using hx
      rw [hp.2.2.1 t e]
      decide
    generalize p t = i
    fin_cases i <;> simp
  have hu : 1 ≤ (if G.t.n 2 = 4 then 4 else 5) := by split <;> decide
  have ha := G.charge_a hp hJ hu hs (by simp) (by simp)
  norm_num only [Fintype.card_prod,Fintype.card_fin] at ha
  have la := ha.trans (mass_mono _ _ _ _ _ eu)
  have hb := G.charge_b hp hJ hu hs (by simp) (by simp)
  norm_num only [Fintype.card_prod,Fintype.card_fin] at hb
  have lb := hb.trans (mass_mono _ _ _ _ _ ev)
  have hc := G.charge_c hp hJ hu hs (by simp) (by simp)
  norm_num only [Fintype.card_prod,Fintype.card_fin] at hc
  have lc := hc.trans (mass_mono _ _ _ _ _ ew)
  have ld := G.charge_d hJ
  norm_num only [Fintype.card_prod,Fintype.card_fin] at ld
  have N : Fintype.card (Cell (Fin 4) (Fin 5) (Fin 5) (Fin 5) (Fin 4)) = 2000 := by
    simp [Cell]
  have le := G.budget hJ N
  simp only [mul_assoc] at le
  norm_num only [Fintype.card_prod,Fintype.card_fin] at le
  have le' := le.trans (MmsPrice.inc _ _ _ _ _ _ _ la lb lc ld
    (by linarith only [r0,r1,r2,r3,r4]) (by linarith only [r0,r1,r2,r3,r4]) (by linarith only [r0,r1,r2,r3,r4]) (by linarith only [r0,r1,r2,r3,r4]))
  have z := le'.trans (price1 (w1 := G.t.n 3) _ _ _ _ r0 r2 r3 r4 low lim ex)
  rw [show 4 - G.t.n 2 - G.t.n 0 - G.t.n 1 = G.t.n 3 by omega] at check
  exact (not_lt_of_ge z) check
end MmsBox.Grid
namespace MmsBox
open Classical Finset

noncomputable def chosen {X : Type} [Fintype X] (P : X → Prop) := Finset.univ.filter P
lemma chosen_hits {X : Type} [Fintype X] (P : X → Prop) (x) (h : x ∈ chosen P) : P x := (Finset.mem_filter.mp h).2

lemma impossible (f : Fin 4 → Fin 4 → Fin 5 → Fin 5 → Fin 5 → Fin 5)
    (h0 : ∀ t a b c d x y z w, f t a b c d = 0 → f t x y z w = 0 →
      b = y ∨ c = z ∨ d = w)
    (h1 : ∀ t a b c d u y z w, f t a b c d = 1 → f u a y z w = 1 →
      c = z ∨ d = w ∨ t = u)
    (h2 : ∀ t a b c d u x z w, f t a b c d = 2 → f u x b z w = 2 →
      d = w ∨ t = u ∨ a = x)
    (h3 : ∀ t a b c d u x y w, f t a b c d = 3 → f u x y c w = 3 →
      t = u ∨ a = x ∨ b = y)
    (h4 : ∀ t a b c d u x y z, f t a b c d = 4 → f u x y z d = 4 →
      a = x ∨ b = y ∨ c = z)
    : False := by
  let P0 : Fin 4 → Fin 5 → Fin 5 → Fin 5 → Prop :=
    fun t b c d => ∃ a, f t a b c d = 0
  obtain ⟨r0,e0⟩ := Row.build (by simp) P0 (by
    rintro t b c d y z w ⟨a,p⟩ ⟨x,r⟩
    exact h0 _ _ _ _ _ _ _ _ _ p r)
  have g0 (t a b c d) (e : f t a b c d = 0) : r0.P t b c d := by
    rw [e0]
    exact ⟨_,e⟩
  let P1 : Fin 4 → Fin 5 → Fin 5 → Fin 4 → Prop :=
    fun a c d t => ∃ b, f t a b c d = 1
  obtain ⟨r1,e1⟩ := Row.build (by simp) P1 (by
    rintro a c d t z w u ⟨b,p⟩ ⟨y,r⟩
    exact h1 _ _ _ _ _ _ _ _ _ p r)
  have g1 (t a b c d) (e : f t a b c d = 1) : r1.P a c d t := by
    rw [e1]
    exact ⟨_,e⟩
  let P2 : Fin 5 → Fin 5 → Fin 4 → Fin 4 → Prop :=
    fun b d t a => ∃ c, f t a b c d = 2
  obtain ⟨r2,e2⟩ := Row.build (by simp) P2 (by
    rintro b d t a w u x ⟨c,p⟩ ⟨z,r⟩
    exact h2 _ _ _ _ _ _ _ _ _ p r)
  have g2 (t a b c d) (e : f t a b c d = 2) : r2.P b d t a := by
    rw [e2]
    exact ⟨_,e⟩
  let P3 : Fin 5 → Fin 4 → Fin 4 → Fin 5 → Prop :=
    fun c t a b => ∃ d, f t a b c d = 3
  obtain ⟨r3,e3⟩ := Row.build (by simp) P3 (by
    rintro c t a b u x y ⟨d,p⟩ ⟨w,r⟩
    exact h3 _ _ _ _ _ _ _ _ _ p r)
  have g3 (t a b c d) (e : f t a b c d = 3) : r3.P c t a b := by
    rw [e3]
    exact ⟨_,e⟩
  let P4 : Fin 5 → Fin 4 → Fin 5 → Fin 5 → Prop :=
    fun d a b c => ∃ t, f t a b c d = 4
  obtain ⟨r4,e4⟩ := Row.build (by simp) P4 (by
    rintro d a b c x y z ⟨t,p⟩ ⟨u,r⟩
    exact h4 _ _ _ _ _ _ _ _ _ p r)
  have g4 (t a b c d) (e : f t a b c d = 4) : r4.P d a b c := by
    rw [e4]
    exact ⟨_,e⟩
  let G : Grid (Fin 4) (Fin 4) (Fin 5) (Fin 5) (Fin 5) := ⟨r0,r1,r2,r3,r4,by
    intro t a b c d
    obtain ⟨l,e⟩ := (show ∃ l, f t a b c d = l from ⟨_,rfl⟩)
    fin_cases l
    · exact Or.inl (g0 _ _ _ _ _ e)
    · exact Or.inr (Or.inl (g1 _ _ _ _ _ e))
    · exact Or.inr (Or.inr (Or.inl (g2 _ _ _ _ _ e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (g3 _ _ _ _ _ e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (g4 _ _ _ _ _ e))))⟩
  let G' : Grid (Fin 4) (Fin 5) (Fin 5) (Fin 5) (Fin 4) := ⟨r1,r2,r3,r4,r0,by
    intro a b c d t
    rcases G.full t a b c d with h|h|h|h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  have sparse0 : r1.n 2 ≤ 2 ∨ r2.n 1 ≤ 2 ∨ r3.n 0 ≤ 2 := by
    have hh := mms_five_protected_concentration (by simp) (by simp) (by simp) (by simp) f
      h0
      (by intro t a b c d u x z w p r
          have h := h2 _ _ _ _ _ _ _ _ _ p r
          exact h.elim (fun e => Or.inr (Or.inr e)) (fun e => e.elim Or.inl (fun r => Or.inr (Or.inl r))))
      (by intro t a b c d u x y w p r
          exact h3 _ _ _ _ _ _ _ _ _ p r)
      (by intro t a b c d u x y z p r
          exact h4 _ _ _ _ _ _ _ _ _ p r)
      (chosen (fun z => r1.tag z = 2))
      (chosen (fun z => r2.tag z = 1))
      (chosen (fun z => r3.tag z = 0))
      (by intro a hm
          refine ⟨r1.right a,?_⟩
          intro u b c d he
          have ee := chosen_hits _ _ hm
          exact r1.pr _ _ _ _ (g1 u a b c d he) ee)
      (by intro b hm
          refine ⟨r2.mid b,?_⟩
          intro u a c d he
          have ee := chosen_hits _ _ hm
          exact r2.pm _ _ _ _ (g2 u a b c d he) ee)
      (by intro c hm
          refine ⟨r3.left c,?_⟩
          intro u a b d he
          have ee := chosen_hits _ _ hm
          exact r3.pl _ _ _ _ (g3 u a b c d he) ee)
    simp only [Row.n,MmsBox.mk]
    unfold chosen at hh
    exact hh
  let f' : Fin 4 → Fin 5 → Fin 5 → Fin 5 → Fin 4 → Fin 5 := fun a b c d t => f t a b c d + 4
  have rotate : ∀ i j : Fin 5, i + 4 = j → i = j+1 := by decide
  have sparse1 : r2.n 2 ≤ 2 ∨ r3.n 1 ≤ 2 ∨ r4.n 0 ≤ 2 := by
    have hh := mms_five_protected_concentration (by simp) (by simp) (by simp) (by simp) f'
      (by intro a b c d t y z w u p r
          have h := h1 _ _ _ _ _ _ _ _ _ (rotate _ _ p) (rotate _ _ r)
          tauto)
      (by intro a b c d t x y w u p r
          have h := h3 _ _ _ _ _ _ _ _ _ (rotate _ _ p) (rotate _ _ r)
          tauto)
      (by intro a b c d t x y z u p r
          have h := h4 _ _ _ _ _ _ _ _ _ (rotate _ _ p) (rotate _ _ r)
          tauto)
      (by intro a b c d t x y z w p r
          have h := h0 _ _ _ _ _ _ _ _ _ (rotate _ _ p) (rotate _ _ r)
          tauto)
      (chosen (fun z => r2.tag z = 2))
      (chosen (fun z => r3.tag z = 1))
      (chosen (fun z => r4.tag z = 0))
      (by intro b hm
          refine ⟨r2.right b,?_⟩
          intro u c d t he
          have ee := chosen_hits _ _ hm
          exact r2.pr _ _ _ _ (g2 t u b c d (rotate _ _ he)) ee)
      (by intro c hm
          refine ⟨r3.mid c,?_⟩
          intro u b d t he
          have ee := chosen_hits _ _ hm
          exact r3.pm _ _ _ _ (g3 t u b c d (rotate _ _ he)) ee)
      (by intro d hm
          refine ⟨r4.left d,?_⟩
          intro u b c t he
          have ee := chosen_hits _ _ hm
          exact r4.pl _ _ _ _ (g4 t u b c d (rotate _ _ he)) ee)
    simp only [Row.n,MmsBox.mk]
    unfold chosen at hh
    exact hh
  have r := r1.count
  have b := r2.count
  have c := r3.count
  have d := r4.count
  rw [Fintype.card_fin] at r b c d
  rcases MmsPrice.split (x := r1.n 2) (a := r2.n 1) (b := r2.n 2) (c := r3.n 0)
      (d := r3.n 1) (y := r4.n 0) (by omega) (by omega) (by omega) (by omega) sparse0
    with ⟨gate,lim⟩|⟨gate,lim,ex⟩
  · exact G.reject0 gate lim
  · exact G'.reject1 sparse0 sparse1 gate lim ex

def word (t a : Fin 4) (b c d : Fin 5) : Fin 5 → Fin 5 := ![t.castSucc,a.castSucc,b,c,d]

lemma good (t a b c d) : ∀ j : Fin 5, j.val < 2 → (word t a b c d j).val < 4 := by
  intro j
  fin_cases j <;> simp [word]

end MmsBox

open MmsBox

theorem mms_five_protected_loss_collision :
    ∀ f : (Fin 5 → Fin 5) → Fin 5,
      ∃ x y : Fin 5 → Fin 5, (∀ j, j.val < 2 → (x j).val < 4) ∧
        (∀ j, j.val < 2 → (y j).val < 4) ∧
        ∃ i, f x = i ∧ f y = i ∧ x i = y i ∧
          ∀ j, j ≠ i → j ≠ finRotate 5 i → x j ≠ y j := by
  intro f
  by_contra no
  apply impossible (fun t a b c d => f (word t a b c d))
  · intro t a b c d x y z w p q
    by_contra! h
    obtain ⟨h1,h2,h3⟩ := h
    apply no
    refine ⟨word t a b c d,word t x y z w,good _ _ _ _ _,good _ _ _ _ _,0,p,q,rfl,?_⟩
    intro j hj hn
    fin_cases j
    · exact (hj rfl).elim
    · exact (hn (by decide)).elim
    · exact h1
    · exact h2
    · exact h3
  · intro t a b c d u y z w p q
    by_contra! h
    obtain ⟨h1,h2,h3⟩ := h
    apply no
    refine ⟨word t a b c d,word u a y z w,good _ _ _ _ _,good _ _ _ _ _,1,p,q,rfl,?_⟩
    intro j hj hn
    fin_cases j
    · exact fun e => h3 (Fin.castSucc_injective _ e)
    · exact (hj rfl).elim
    · exact (hn (by decide)).elim
    · exact h1
    · exact h2
  · intro t a b c d u x z w p q
    by_contra! h
    obtain ⟨h1,h2,h3⟩ := h
    apply no
    refine ⟨word t a b c d,word u x b z w,good _ _ _ _ _,good _ _ _ _ _,2,p,q,rfl,?_⟩
    intro j hj hn
    fin_cases j
    · exact fun e => h2 (Fin.castSucc_injective _ e)
    · exact fun e => h3 (Fin.castSucc_injective _ e)
    · exact (hj rfl).elim
    · exact (hn (by decide)).elim
    · exact h1
  · intro t a b c d u x y w p q
    by_contra! h
    obtain ⟨h1,h2,h3⟩ := h
    apply no
    refine ⟨word t a b c d,word u x y c w,good _ _ _ _ _,good _ _ _ _ _,3,p,q,rfl,?_⟩
    intro j hj hn
    fin_cases j
    · exact fun e => h1 (Fin.castSucc_injective _ e)
    · exact fun e => h2 (Fin.castSucc_injective _ e)
    · exact h3
    · exact (hj rfl).elim
    · exact (hn (by decide)).elim
  · intro t a b c d u x y z p q
    by_contra! h
    obtain ⟨h1,h2,h3⟩ := h
    apply no
    refine ⟨word t a b c d,word u x y z d,good _ _ _ _ _,good _ _ _ _ _,4,p,q,rfl,?_⟩
    intro j hj hn
    fin_cases j
    · exact (hn (by decide)).elim
    · exact fun e => h1 (Fin.castSucc_injective _ e)
    · exact h2
    · exact h3
    · exact (hj rfl).elim
