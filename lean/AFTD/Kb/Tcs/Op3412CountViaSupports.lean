import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.Tcs.Op3412IntervalCount
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# op3412_count_via_supports

Topic: combinatorics   Node: fe4d0bdddee1

Provenance: helper lemma. OP-3412, arXiv:2612.14000 Question 9.2(b). The positive support method, experiment 82256.

For any n and any m at least one, any tournament T on Fin n and any Boolean colouring c have 2^(m−1) m! times their number of alternating transitive m-sets at most n^m.
-/

noncomputable section
namespace AltGame
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

def swColor (b : Bool) : ℝ := if b then 1 else -1

-- Add a source, then reverse the arcs between opposite colours.
def sw {n : ℕ} (T : Digraph (Fin n)) (c : Fin n → Bool) (b : Bool) :
    Option (Fin n) → Option (Fin n) → ℝ
  | none, none => 0
  | none, some j => swColor b * swColor (c j)
  | some i, none => -(swColor b * swColor (c i))
  | some i, some j =>
      if i = j then 0 else
      if T.Adj i j then swColor (c i) * swColor (c j)
      else -(swColor (c i) * swColor (c j))

theorem sw_skew {n : ℕ} (T : Digraph (Fin n)) (ht : digraph_is_tournament T)
    (c : Fin n → Bool) (b : Bool) (i j : Option (Fin n)) :
    sw T c b i j = -sw T c b j i := by
  cases i with
  | none => cases j <;> simp [sw]
  | some i =>
    cases j with
    | none => simp [sw]
    | some j =>
      by_cases h : i = j
      · subst j
        simp [sw]
      by_cases a : T.Adj i j
      · have a' := (ht.2 i j h).mp a
        simp [sw,h,(Ne.symm h),a,a',mul_comm]
      · have a' := (ht.2 j i (Ne.symm h)).mpr a
        simp [sw,h,(Ne.symm h),a,a',mul_comm]

theorem sw_sign {n : ℕ} (T : Digraph (Fin n)) (ht : digraph_is_tournament T)
    (c : Fin n → Bool) (b : Bool) (i j : Option (Fin n)) :
    i ≠ j → sw T c b i j = 1 ∨ sw T c b i j = -1 := by
  intro hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j => cases b <;> cases e : c j <;> norm_num [sw,swColor,e]
  | some i =>
    cases j with
    | none => cases b <;> cases e : c i <;> norm_num [sw,swColor,e]
    | some j =>
      have h : i ≠ j := fun he => hij (congrArg some he)
      by_cases ha : T.Adj i j
      · cases hi : c i <;> cases hj : c j <;> norm_num [sw,swColor,h,ha,hi,hj]
      · have ha' := (ht.2 j i (Ne.symm h)).mpr ha
        rw [sw_skew T ht c b]
        cases hi : c i <;> cases hj : c j <;> norm_num [sw,swColor,(Ne.symm h),ha',hi,hj]

theorem sw_flip {n : ℕ} (T : Digraph (Fin n)) (c : Fin n → Bool) (i : Fin n) :
    sw T c true none (some i) = -sw T c false none (some i) := by
  cases hi : c i <;> norm_num [sw,swColor,hi]

theorem sw_same {n : ℕ} (T : Digraph (Fin n)) (c : Fin n → Bool) (b : Bool)
    (i j : Fin n) : sw T c b (some i) (some j) = sw T c false (some i) (some j) := by
  simp [sw]

private lemma sw_forward {n : ℕ} (T : Digraph (Fin n)) (ht : digraph_is_tournament T)
    (c : Fin n → Bool) (b : Bool) {i j : Fin n} (h : T.Adj i j) :
    sw T c b (some i) (some j) = swColor (c i) * swColor (c j) := by
  have hne : i ≠ j := by
    intro he
    subst j
    exact ht.1 i h
  simp [sw,hne,h]

private lemma sw_opposite {a b : Bool} (h : a ≠ b) : swColor b = -swColor a := by
  cases a <;> cases b <;> simp_all [swColor]

private lemma sw_prefix {m : ℕ} (p : ℕ → ℝ)
    (hp : ∀ i, i+1 < m → p (i+1) = -p i) (i : ℕ) (hi : i < m) :
    p i + 2 * (∑ j ∈ range i, p j) = p 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,hp i hi]
    linarith only [ih (by omega)]

private lemma sw_total {m : ℕ} (p : ℕ → ℝ)
    (hp : ∀ i, i+1 < m → p (i+1) = -p i) :
    (∑ j ∈ range m, p j) = if Even m then 0 else p 0 := by
  have he (k : ℕ) (hk : 2*k ≤ m) : (∑ j ∈ range (2*k), p j) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega,sum_range_succ,sum_range_succ,
        hp (2*k) (by omega),ih (by omega)]
      ring
  by_cases h : Even m
  · rw [if_pos h]
    obtain ⟨k,hk⟩ := h
    rw [show m = 2*k by omega]
    exact he k (by omega)
  · have ho : m = 2*(m/2)+1 := by
      by_contra h'
      exact h ⟨m/2,by omega⟩
    have hr := sw_prefix p hp (2*(m/2)) (by omega)
    rw [if_neg h,ho,sum_range_succ,he (m/2) (by omega)]
    linarith only [hr,he (m/2) (by omega)]

-- Removing the diagonal and reversing all earlier entries in an alternating
-- sequence changes its sum by exactly the first entry.
private lemma sw_row_sum {m : ℕ} (p : ℕ → ℝ)
    (hp : ∀ i, i+1 < m → p (i+1) = -p i) (i : ℕ) (hi : i < m) :
    (∑ j ∈ range m, (p j - (if j = i then p j else 0) -
      2 * (if j < i then p j else 0))) = (if Even m then 0 else p 0) - p 0 := by
  have hf : (range m).filter (fun j => j < i) = range i := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq',if_pos (mem_range.mpr hi),
    ← sum_filter,hf,sw_total p hp]
  linarith only [sw_prefix p hp i hi]

theorem sw_win {n m : ℕ} (T : Digraph (Fin n)) (ht : digraph_is_tournament T)
    (c : Fin n → Bool) (X : Finset (Fin n)) (hx : is_alternating_transitive_set T c m X) :
    ∃ b : Bool, let Y := if Even m then insert none (X.image some) else X.image some;
      ∀ i ∈ Y, (∑ j ∈ Y, sw T c b i j) = 0 := by
  by_cases hm : m = 0
  · subst m
    have hx0 := card_eq_zero.mp hx.1
    subst X
    exact ⟨false,by simp [sw]⟩
  obtain ⟨_,f,fi,hf,ha,hc⟩ := hx
  let u (i : ℕ) := if hi : i < m then f ⟨i,hi⟩ else f ⟨0,by omega⟩
  have hu (i : ℕ) (hi : i < m) : u i = f ⟨i,hi⟩ := dif_pos hi
  let p (i : ℕ) := swColor (c (u i))
  have hp (i : ℕ) (hi : i+1 < m) : p (i+1) = -p i := by
    apply sw_opposite
    rw [hu i (by omega),hu (i+1) hi]
    exact hc i hi
  have he (i j : ℕ) (hij : i < j) (hj : j < m) : T.Adj (u i) (u j) := by
    rw [hu i (by omega),hu j hj]
    exact ha _ _ (Fin.mk_lt_mk.mpr hij)
  let v (i : ℕ) := some (u i)
  have him : (range m).image v = X.image some := by
    rw [← hf,image_image]
    ext z
    simp only [mem_image,mem_range,mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,congrArg some (hu i hi).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.isLt,congrArg some (hu i.val i.isLt)⟩
  have hinj : Set.InjOn v (↑(range m) : Set ℕ) := by
    intro i hi j hj h
    have e : u i = u j := Option.some.inj h
    rw [hu i (mem_range.mp hi),hu j (mem_range.mp hj)] at e
    exact congrArg Fin.val (fi e)
  let b := !(c (u 0))
  have hb : swColor b = -p 0 := by
    apply sw_opposite
    change c (u 0) ≠ !(c (u 0))
    cases c (u 0) <;> decide
  have hs (i : ℕ) (hi : i < m) :
      (∑ j ∈ X.image some, sw T c b (v i) j) =
        p i * ((if Even m then 0 else p 0) - p 0) := by
    rw [← him,sum_image hinj,← sw_row_sum p hp i hi,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    change sw T c b (some (u i)) (some (u j)) = _
    rcases lt_trichotomy j i with h|h|h
    · rw [sw_skew T ht c b,sw_forward T ht c b (he j i h hi),if_neg h.ne,if_pos h]
      unfold p
      ring
    · subst j
      simp [sw]
    · rw [sw_forward T ht c b (he i j h hj'),if_neg h.ne',if_neg (not_lt_of_ge h.le)]
      simp [p]
  refine ⟨b,?_⟩
  by_cases h : Even m
  · simp only [h,if_true]
    have hn : none ∉ X.image some := by simp
    intro i hi
    rw [sum_insert hn]
    rcases mem_insert.mp hi with rfl|hi
    · have hd : (∑ j ∈ X.image some, sw T c b none j) = 0 := by
        rw [← him,sum_image hinj]
        change (∑ j ∈ range m, swColor b * p j) = 0
        rw [← mul_sum,sw_total p hp,if_pos h,mul_zero]
      rw [hd]
      simp [sw]
    · rw [← him] at hi
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
      rw [hs r (mem_range.mp hr),if_pos h]
      change -(swColor b * p r) + p r * (0 - p 0) = 0
      rw [hb]
      ring
  · simp only [h,if_false]
    intro i hi
    rw [← him] at hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    rw [hs r (mem_range.mp hr),if_neg h,sub_self,mul_zero]

end AltGame
end

namespace AltGame
open Finset
variable {n : ℕ}

def liftS (m : ℕ) (X : Finset (Fin n)) : Finset (Option (Fin n)) :=
  if Even m then insert none (X.image some) else X.image some

@[simp] theorem memS (m : ℕ) (X : Finset (Fin n)) (i : Fin n) :
    some i ∈ liftS m X ↔ i ∈ X := by
  by_cases h : Even m <;> simp [liftS,h]

@[simp] theorem memN (m : ℕ) (X : Finset (Fin n)) :
    none ∈ liftS m X ↔ Even m := by
  by_cases h : Even m <;> simp [liftS,h]

theorem subS (m : ℕ) {X Y : Finset (Fin n)} :
    liftS m X ⊆ liftS m Y ↔ X ⊆ Y := by
  constructor
  · exact fun h i hi => (memS _ _ _).mp (h ((memS _ _ _).mpr hi))
  · intro h i hi
    cases i with
    | none => simpa using hi
    | some j => exact (memS _ _ _).mpr (h ((memS _ _ _).mp hi))

theorem injS (m : ℕ) {X Y : Finset (Fin n)} (h : liftS m X = liftS m Y) : X = Y := by
  ext i
  rw [← memS m X i, ← memS m Y i, h]

theorem projS (m : ℕ) {U : Finset (Option (Fin n))} (h : none ∈ U ↔ Even m) :
    ∃ X, liftS m X = U := by
  refine ⟨univ.filter (fun i => some i ∈ U), ?_⟩
  ext i
  cases i with
  | none => rw [memN,h]
  | some j => simp

theorem self {ι : Type} {A : ι → ι → ℝ} {X : Finset ι} (h : Good A X) :
    Fits A X X := ⟨h, Finset.Subset.refl _, fun i hi => ((vec_spec h).2.2 i hi).le⟩

variable (T : Digraph (Fin n)) (ht : digraph_is_tournament T) (c : Fin n → Bool)

theorem sameRows (b : Bool) {X : Finset (Option (Fin n))} (hx : none ∉ X)
    (w : Option (Fin n) → ℝ) (i : Option (Fin n)) (hi : i ≠ none) :
    (∑ j ∈ X, sw T c b i j * w j) = ∑ j ∈ X, sw T c false i j * w j := by
  cases i with
  | none => contradiction
  | some i =>
    refine sum_congr rfl fun j hj => ?_
    cases j with
    | none => exact (hx hj).elim
    | some j => rw [sw_same T c b i j]

theorem sameKer (b : Bool) {X : Finset (Option (Fin n))} (hx : none ∉ X)
    (w : Option (Fin n) → ℝ) :
    Kernel (sw T c b) X w ↔ Kernel (sw T c false) X w := by
  unfold Kernel
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [sameRows T c b hx w i (fun he => hx (he ▸ hi))]

include ht in
theorem oneSign {Y : Finset (Fin n)} (hy : Y.Nonempty) :
    ∃! b : Bool, ∃ U, Fits (sw T c b) U (insert none (Y.image some)) ∧ none ∈ U := by
  let L := Y.image some
  have hn : none ∉ L := by simp [L]
  have hY : L.Nonempty := hy.image _
  obtain ⟨X,hx,_⟩ := op3412_skew_support_partition (sw_skew T ht c false) (sw_sign T ht c false) L hY
  have hnx : none ∉ X := fun h => hn (hx.2.1 h)
  let w := vec (sw T c false) X
  have hw : Kernel (sw T c false) X w := vec_spec hx.1
  let d := fun b => ∑ j ∈ X, sw T c b none j * w j
  have hne : d false ≠ 0 := strict (sw_skew T ht c false) (sw_sign T ht c false) hw hnx
  have hflip : d true = -d false := by
    dsimp only [d]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    cases j with
    | none => exact (hnx hj).elim
    | some j => rw [sw_flip T c j, neg_mul]
  have hiff (b : Bool) :
      (∃ U, Fits (sw T c b) U (insert none L) ∧ none ∈ U) ↔ 0 < d b := by
    have hs := sw_skew T ht c b
    have ha := sw_sign T ht c b
    have hw' := (sameKer T c b hnx w).mpr hw
    have hxb : Fits (sw T c b) X L := by
      refine ⟨⟨w,hw'⟩,hx.2.1,fun i hi => transfer hs ha hw' i ?_⟩
      rw [sameRows T c b hnx w i (fun he => hn (he ▸ hi))]
      exact hx.2.2 i hi
    obtain ⟨U,hu,uniq⟩ := op3412_skew_support_partition hs ha (insert none L) (insert_nonempty _ _)
    constructor
    · rintro ⟨Z,hz,hz'⟩
      by_contra! hd
      have hf : Fits (sw T c b) X (insert none L) := by
        refine ⟨hxb.1,hxb.2.1.trans (subset_insert _ _),fun i hi => ?_⟩
        rcases mem_insert.mp hi with rfl|hi
        · exact transfer hs ha hw' none hd
        · exact hxb.2.2 i hi
      have he : Z = X := (uniq Z hz).trans (uniq X hf).symm
      exact hnx (he ▸ hz')
    · intro hd
      refine ⟨U,hu,?_⟩
      by_contra hnu
      have hr : Fits (sw T c b) U L := by
        refine ⟨hu.1,?_,fun i hi => hu.2.2 i (mem_insert_of_mem hi)⟩
        exact fun i hi => (mem_insert.mp (hu.2.1 hi)).resolve_left (fun he => hnu (he ▸ hi))
      have he := (op3412_skew_support_partition hs ha L hY).unique hr hxb
      subst U
      exact hd.not_ge (transfer_to hs ha (vec_spec hu.1) hw' none (hu.2.2 none (mem_insert_self _ _)))
  change ∃! b : Bool, ∃ U, Fits (sw T c b) U (insert none L) ∧ none ∈ U
  simp_rw [hiff]
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨true,by linarith,fun b hb => ?_⟩
    cases b
    · exact (h.not_gt hb).elim
    · rfl
  · refine ⟨false,h,fun b hb => ?_⟩
    cases b
    · rfl
    · linarith
end AltGame

namespace AltGame
open Finset
variable {n : ℕ} (m : ℕ) (T : Digraph (Fin n)) (ht : digraph_is_tournament T) (c : Fin n → Bool)

def family (b : Bool) (X Y : Finset (Fin n)) : Prop :=
  (Even m ∨ b = false) ∧ Fits (sw T c b) (liftS m X) (liftS m Y)

include ht in
theorem uniq (Y : Finset (Fin n)) (hy : Y.Nonempty) :
    ∃! p : Bool × Finset (Fin n), family m T c p.1 p.2 Y := by
  have hY : (liftS m Y).Nonempty := by
    obtain ⟨i,hi⟩ := hy
    exact ⟨some i,(memS _ _ _).mpr hi⟩
  have he : ∃! b : Bool, (Even m ∨ b = false) ∧
      ∃ U, Fits (sw T c b) U (liftS m Y) ∧ (none ∈ U ↔ Even m) := by
    by_cases h : Even m
    · simpa [h,liftS] using oneSign T ht c hy
    · obtain ⟨U,hu,_⟩ := op3412_skew_support_partition (sw_skew T ht c false) (sw_sign T ht c false)
        _ hY
      refine ⟨false, ⟨Or.inr rfl,U,hu,?_⟩, fun b hb => hb.1.resolve_left h⟩
      exact ⟨fun hi => (memN m Y).mp (hu.2.1 hi), fun e => (h e).elim⟩
  obtain ⟨b,⟨hb,U,hu,hn⟩,hb'⟩ := he
  obtain ⟨X,rfl⟩ := projS m hn
  refine ⟨(b,X), ⟨hb,hu⟩, ?_⟩
  rintro ⟨d,Z⟩ ⟨hd,hz⟩
  have hdb : d = b := hb' d ⟨hd,_,hz,memN m Z⟩
  subst d
  have heq := (op3412_skew_support_partition (sw_skew T ht c b) (sw_sign T ht c b) _ hY).unique hz hu
  exact Prod.ext rfl (injS m heq)

theorem empty_family (b : Bool) (X : Finset (Fin n)) :
    family m T c b X ∅ ↔ X = ∅ ∧ Even m := by
  constructor
  · intro h
    have hz := (subS m).mp h.2.2.1
    have he : X = ∅ := Finset.Subset.antisymm hz (empty_subset _)
    subst X
    obtain ⟨i,hi⟩ := (vec_spec h.2.1).1
    cases i with
    | none => exact ⟨rfl,(memN _ _).mp hi⟩
    | some i => simp at hi
  · rintro ⟨rfl,h⟩
    refine ⟨Or.inl h, self ?_⟩
    simp only [liftS,h,if_true,image_empty]
    exact ⟨fun _ => 1,by simp [Kernel, sw]⟩

include ht in
theorem parity_family (b : Bool) (X : Finset (Fin n)) (h : family m T c b X X) :
    Even m ↔ Even X.card := by
  have ho := odd (sw_skew T ht c b) (sw_sign T ht c b) h.2.1
  have hi : Function.Injective (some : Fin n → Option (Fin n)) := fun _ _ e => Option.some.inj e
  by_cases he : Even m
  · rw [liftS, if_pos he, card_insert_of_notMem (by simp),card_image_of_injective _ hi,
      Nat.even_add_one] at ho
    exact iff_of_true he (not_not.mp ho)
  · rw [liftS, if_neg he,card_image_of_injective _ hi] at ho
    exact iff_of_false he ho

theorem zone (b : Bool) (X : Finset (Fin n)) (h : family m T c b X X) :
    ∃ Z, X ⊆ Z ∧ ∀ Y, family m T c b X Y ↔ X ⊆ Y ∧ Y ⊆ Z := by
  let U := liftS m X
  let A := sw T c b
  let P := fun i => (∑ j ∈ U, A i j * vec A U j) ≤ 0
  let Z := univ.filter fun i => P (some i)
  refine ⟨Z,fun i hi => mem_filter.mpr ⟨mem_univ _,h.2.2.2 _ ((memS m X i).mpr hi)⟩,?_⟩
  intro Y
  constructor
  · intro hf
    exact ⟨(subS m).mp hf.2.2.1,fun i hi =>
      mem_filter.mpr ⟨mem_univ _,hf.2.2.2 _ ((memS m Y i).mpr hi)⟩⟩
  · rintro ⟨hxy,hyz⟩
    refine ⟨h.1,h.2.1,(subS m).mpr hxy,?_⟩
    intro i hi
    cases i with
    | none => exact h.2.2.2 none ((memN m X).mpr ((memN m Y).mp hi))
    | some j => exact (mem_filter.mp (hyz ((memS m Y j).mp hi))).2

include ht in
theorem hit (hm : 1 ≤ m) (X : Finset (Fin n)) (hX : is_alternating_transitive_set T c m X) :
    X.card = m ∧ ∃ b, family m T c b X X := by
  obtain ⟨b,h⟩ := sw_win T ht c X hX
  change ∀ i ∈ liftS m X, (∑ j ∈ liftS m X, sw T c b i j) = 0 at h
  have hne : (liftS m X).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by rw [hX.1]; omega)
    exact ⟨some x, (memS _ _ _).mpr hx⟩
  have hw : Kernel (sw T c b) (liftS m X) (fun _ => 1) :=
    ⟨hne,fun i _ => one_pos,fun i hi => by simpa using h i hi⟩
  refine ⟨hX.1,?_⟩
  by_cases he : Even m
  · exact ⟨b,Or.inl he,self ⟨_,hw⟩⟩
  · have hn : none ∉ liftS m X := by simp [he]
    exact ⟨false,Or.inr rfl,self ⟨_,(sameKer T c b hn _).mp hw⟩⟩

end AltGame

theorem op3412_count_via_supports {n m : ℕ} (hm : 1 ≤ m)
    (T : Digraph (Fin n)) (ht : digraph_is_tournament T) (c : Fin n → Bool) :
    2 ^ (m - 1) * m.factorial * alternating_transitive_count T c m ≤ n ^ m := by
  classical
  let F := (Finset.univ.powersetCard m).filter (fun X => is_alternating_transitive_set T c m X)
  have hk := op3412_interval_count F m hm (AltGame.family m T c)
    (AltGame.uniq m T ht c) (AltGame.empty_family m T c)
    (AltGame.parity_family m T ht c) (AltGame.zone m T c)
    (fun b X Y h => ⟨h.1,AltGame.self h.2.1⟩)
    (fun X hx => AltGame.hit m T ht c hm X (Finset.mem_filter.mp hx).2)
  rw [Fintype.card_fin] at hk
  exact hk
