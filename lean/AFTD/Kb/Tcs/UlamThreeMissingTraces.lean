import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamThreePivots

/-!
# ulam_three_missing_traces

Topic: combinatorics   Node: 71d7555dd1af

Provenance: helper lemma. IN-3904, OP-4544. For the t=3 two-list support approach to Conjecture 1 in arXiv:2403.02276 and the second question in arXiv:2612.40620 §6. See state/campaigns/ulam_three_anticode/riffle.md and the finite proof notes. Related global estimates in arXiv:2307.01356.

Let F satisfy all numerical two-list caps. Fix x,y,z distinct. Count the pairs of lists partitioning the labels with x alone among the three on the first list, y before z on the second, and no interleaving in F. Twelve times this count bounds (n+1) times the number of words of F with z before y.
-/

open Finset UBound UCutRank
open scoped Classical
namespace UAlts
noncomputable section
variable {n : ℕ}

def hit (F : Fam n) (S : Pool n) (w : Word n) : Prop :=
  ∃ f ∈ F, Same w f S ∧ Same w f (univ \ S)
def alt (F : Fam n) (x y z : Fin n) (b : Bool) : Finset (Pool n × Word n) :=
  univ.filter fun u => Lead u.2 u.1 ∧ x ∈ u.1 ∧ y ∉ u.1 ∧ z ∉ u.1 ∧
    (if b then pos u.2 z < pos u.2 y ∧ hit F u.1 u.2
     else pos u.2 y < pos u.2 z ∧ ¬hit F u.1 u.2)

def tri (a b c : Fin n) : Fam n :=
  univ.filter fun w => pos w a < pos w b ∧ pos w b < pos w c


end
end UAlts

open Finset UBound UCutRank
open scoped Classical
namespace UAlts
noncomputable section
variable {n : ℕ}

private def patterns (S : Pool n) : Finset (Pool n) :=
  univ.filter fun A : Pool n => A.card = S.card

private def slots (S : Pool n) (w : Word n) : Pool n :=
  univ.filter fun i => w i ∈ S

private def leads (S : Pool n) : Fam n :=
  univ.filter fun w => Lead w S

private lemma lead_index {w : Word n} {S : Pool n} (h : Lead w S) (i : Fin n) :
    i ∈ S ↔ pos w i < S.card := by
  let A := univ.filter fun j => pos w j < pos w i
  have size : A.card = pos w i := count_preceding w i
  rw [← size]
  constructor
  · intro hi
    have sub : A ⊆ S := by
      intro j hj
      by_contra hn
      exact ((mem_filter.mp hj).2).asymm (h i hi j hn)
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨i, hi, by simp [A]⟩)
  · intro lt
    by_contra hi
    have sub : S ⊆ A := fun j hj => mem_filter.mpr ⟨mem_univ _, h j hj i hi⟩
    exact lt.not_ge (card_le_card sub)

-- Sort positions in A before the other positions, preserving order within both lists.
private lemma prefix_sort (A : Pool n) :
    ∃ σ : Word n, Lead σ A ∧ ∀ i j, (i ∈ A ↔ j ∈ A) →
      (pos σ i < pos σ j ↔ i.val < j.val) := by
  let key (i : Fin n) := if i ∈ A then i.val else n + i.val
  have inj : Function.Injective key := by
    intro i j e
    apply Fin.ext
    unfold key at e
    split_ifs at e <;> omega
  obtain ⟨σ, ord⟩ := UChart.order_of_positions key inj
  refine ⟨σ, ?_, ?_⟩
  · intro i hi j hj
    rw [ord]
    simp only [key, if_pos hi, if_neg hj]
    omega
  · intro i j side
    rw [ord]
    simp only [key, side]
    split <;> omega

-- Fixing which positions contain S gives one copy of every concatenated
-- pair of orders. A property of those two orders survives the sorting.
private lemma fixed_slots (S A : Pool n) (ha : A.card = S.card)
    (p : Word n → Prop) [DecidablePred p]
    (hp : ∀ u v : Word n, Same u v S → Same u v (univ \ S) → (p u ↔ p v)) :
    ((univ.filter p).filter (fun w => slots S w = A)).card = ((leads S).filter p).card := by
  obtain ⟨σ, hσ, ord⟩ := prefix_sort A
  let perm : Word n ≃ Word n :=
    { toFun := fun w => σ.trans w
      invFun := fun w => σ.symm.trans w
      left_inv := fun w => by apply Equiv.ext; intro i; simp
      right_inv := fun w => by apply Equiv.ext; intro i; simp }
  apply card_equiv perm
  intro w
  have side (e : slots S w = A) (i : Fin n) : i ∈ S ↔ w.symm i ∈ A := by
    rw [← e]
    simp [slots]
  have ahead : Lead (σ.trans w) S ↔ slots S w = A := by
    constructor
    · intro h
      ext i
      simp only [slots, mem_filter, mem_univ, true_and]
      rw [lead_index h (w i), lead_index hσ i]
      simp [pos, ha]
    · intro e i hi j hj
      exact hσ _ ((side e i).mp hi) _ (mt (side e j).mpr hj)
  have keep (e : slots S w = A) : p (σ.trans w) ↔ p w := by
    have same (i j : Fin n) (h : i ∈ S ↔ j ∈ S) :
        pos (σ.trans w) i < pos (σ.trans w) j ↔ pos w i < pos w j :=
      ord _ _ ((side e i).symm.trans (h.trans (side e j)))
    apply hp
    · exact fun i hi j hj => same i j (by simp [hi, hj])
    exact fun i hi j hj => same i j (by simp [(mem_sdiff.mp hi).2, (mem_sdiff.mp hj).2])
  simp only [leads, mem_filter, mem_univ, true_and]
  change (p w ∧ slots S w = A) ↔ (Lead (σ.trans w) S ∧ p (σ.trans w))
  rw [ahead]
  exact ⟨fun h => ⟨h.2, (keep h.2).mpr h.1⟩, fun h => ⟨(keep h.1).mp h.2, h.1⟩⟩

private lemma lead_count (S : Pool n) (p : Word n → Prop) [DecidablePred p]
    (hp : ∀ u v : Word n, Same u v S → Same u v (univ \ S) → (p u ↔ p v)) :
    (univ.filter p).card = (patterns S).card * ((leads S).filter p).card := by
  have size (w : Word n) : (slots S w).card = S.card := by
    apply card_equiv w
    intro i
    simp [slots]
  calc
    _ = ∑ A ∈ patterns S, ((univ.filter p).filter (fun w => slots S w = A)).card :=
      card_eq_sum_card_fiberwise (f := slots S) (s := univ.filter p) (t := patterns S)
        (fun w _ => by simp [patterns, size])
    _ = ∑ _A ∈ patterns S, ((leads S).filter p).card :=
      sum_congr rfl fun A hA => fixed_slots S A (mem_filter.mp hA).2 p hp
    _ = _ := by rw [sum_const, smul_eq_mul]

private lemma half_orient (y z : Fin n) (yz : y ≠ z) :
    n.factorial ≤ 2 * (univ.filter fun w : Word n => pos w y < pos w z).card := by
  let B := univ.filter fun w : Word n => pos w y < pos w z
  have sub : (univ : Fam n) ⊆ B ∪ B.image (@UWinding.reverse n) := by
    intro w _
    by_cases h : pos w y < pos w z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    refine mem_union_right _ (mem_image.mpr ⟨UWinding.reverse w, mem_filter.mpr
      ⟨mem_univ _, ?_⟩, UWinding.rev_rev _⟩)
    change (w.symm y).rev < (w.symm z).rev
    rw [Fin.rev_lt_rev]
    exact (not_lt.mp h).lt_of_ne (mt (fun e => pos_inj w e.symm) yz)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simpa only [B, card_univ, Word, Fintype.card_perm, Fintype.card_fin, two_mul] using le

private lemma one_balance (F : Fam n) (hf : Cap F) (S : Pool n) (y z : Fin n)
    (yz : y ≠ z) (hy : y ∉ S) (hz : z ∉ S) :
    (univ.filter fun w : Word n => Lead w S ∧ pos w z < pos w y ∧ hit F S w).card ≤
    (univ.filter fun w : Word n => Lead w S ∧ pos w y < pos w z ∧ ¬hit F S w).card := by
  let p (w : Word n) := pos w y < pos w z
  have stable (u v : Word n) (a : Same u v S) (b : Same u v (univ \ S)) :
      hit F S u ↔ hit F S v := by
    constructor
    · rintro ⟨f, he, c, d⟩
      exact ⟨f, he, a.symm.trans c, b.symm.trans d⟩
    rintro ⟨f, he, c, d⟩
    exact ⟨f, he, a.trans c, b.trans d⟩
  have orient (u v : Word n) (_ : Same u v S) (b : Same u v (univ \ S)) : p u ↔ p v :=
    b y (by simp [hy]) z (by simp [hz])
  have cap := hf S (univ.filter (hit F S)) (fun w hw => (mem_filter.mp hw).2)
  have half : n.factorial ≤ 2 * (univ.filter p).card := half_orient y z yz
  have cmp : (univ.filter (hit F S)).card ≤ (univ.filter p).card := by omega
  rw [lead_count S (hit F S) stable, lead_count S p orient] at cmp
  have kp : 0 < (patterns S).card := card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have bound := Nat.le_of_mul_le_mul_left cmp kp
  have left := card_filter_add_card_filter_not (s := (leads S).filter (hit F S)) p
  have right := card_filter_add_card_filter_not (s := (leads S).filter p) (hit F S)
  have common : ((leads S).filter (hit F S)).filter p = ((leads S).filter p).filter (hit F S) := by
    ext w
    simp only [mem_filter]
    tauto
  rw [common] at left
  have opposite (w : Word n) : ¬p w ↔ pos w z < pos w y := by
    have ne : pos w y ≠ pos w z := fun e => yz (pos_inj w e)
    unfold p
    omega
  have bad : (univ.filter fun w : Word n => Lead w S ∧ pos w z < pos w y ∧ hit F S w) =
      ((leads S).filter (hit F S)).filter (fun w => ¬p w) := by
    ext w
    simp only [leads, mem_filter, mem_univ, true_and, opposite]
    tauto
  have holes : (univ.filter fun w : Word n => Lead w S ∧ pos w y < pos w z ∧ ¬hit F S w) =
      ((leads S).filter p).filter (fun w => ¬hit F S w) := by
    ext w
    simp only [leads, mem_filter, mem_univ, true_and, p]
    tauto
  rw [bad, holes]
  omega

lemma alt_balance (F : Fam n) (hf : Cap F) (x y z : Fin n) (yz : y ≠ z) :
    (alt F x y z true).card ≤ (alt F x y z false).card := by
  unfold alt
  rw [card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_le_sum fun S _ => ?_
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp [hy]
    by_cases hz : z ∈ S
    · simp [hz]
    have h := one_balance F hf S y z yz hy hz
    rw [card_filter, card_filter] at h
    simpa [hx, hy, hz] using h
  simp [hx]

end
end UAlts

open Finset UBound UCutRank
open scoped Classical
namespace UAlts
noncomputable section
variable {n : ℕ}

-- Positions start at zero. This counts the two second-list anchors strictly
-- before a position or a mark. At an anchor the count jumps on the next step.
private def bRank (Y Z i : ℕ) : ℕ := (if Y < i then 1 else 0) + (if Z < i then 1 else 0)

private lemma bRank_mono (Y Z : ℕ) : Monotone (bRank Y Z) := by
  intro i j hij
  unfold bRank
  split_ifs <;> omega

private lemma bRank_le (Y Z i : ℕ) : bRank Y Z i ≤ 2 := by
  unfold bRank
  split_ifs <;> omega

private lemma bRank_stable {X Y Z : ℕ} (hy : X ≠ Y) (hz : X ≠ Z) :
    bRank Y Z (X+1) = bRank Y Z X := by
  unfold bRank
  split_ifs <;> omega

private lemma bRank_jumps (Y Z : ℕ) :
    bRank Y Z Y < bRank Y Z (Y+1) ∧ bRank Y Z Z < bRank Y Z (Z+1) := by
  constructor <;> unfold bRank <;> split_ifs <;> omega

-- Store the position of X among the three anchors and the number of anchors
-- before the mark. The latter exceeds the former exactly when X < t.
private def slotTag (X Y Z t : ℕ) : Fin 12 :=
  ⟨4 * bRank Y Z X + bRank Y Z t + (if X < t then 1 else 0), by
    have h := bRank_le Y Z X
    have k := bRank_le Y Z t
    split <;> omega⟩

private lemma slotTag_read {X Y Z t A B C u : ℕ} (e : slotTag X Y Z t = slotTag A B C u) :
    bRank Y Z X = bRank B C A ∧ bRank Y Z t = bRank B C u ∧ (X < t ↔ A < u) := by
  have f := congrArg Fin.val e
  change 4 * bRank Y Z X + bRank Y Z t + (if X < t then 1 else 0) =
    4 * bRank B C A + bRank B C u + (if A < u then 1 else 0) at f
  clear e
  have m := bRank_le Y Z t
  have k := bRank_le B C u
  by_cases xt : X < t
  · have h := bRank_mono Y Z xt.le
    by_cases au : A < u
    · simp only [if_pos xt, if_pos au] at f
      omega
    · have g := bRank_mono B C (le_of_not_gt au)
      simp only [if_pos xt, if_neg au] at f
      omega
  · have h := bRank_mono Y Z (le_of_not_gt xt)
    by_cases au : A < u
    · have g := bRank_mono B C au.le
      simp only [if_neg xt, if_pos au] at f
      omega
    · simp only [if_neg xt, if_neg au] at f
      omega

-- Before the mark use the side of the next anchor, defaulting to the first
-- side. After the mark use the preceding anchor, defaulting to the second.
-- Counting through i on the right makes this formula work at anchors too.
private def firstSide (r : ℕ → ℕ) (X t i : ℕ) : Prop :=
  (i < t ∧ r i = if X < i then r t else min (r X) (r t)) ∨
  (t ≤ i ∧ t ≤ X ∧ X ≤ i ∧ r (i+1) = r X)

private lemma first_self {r : ℕ → ℕ} (mr : Monotone r) {X : ℕ}
    (stable : r (X+1) = r X) (t : ℕ) : firstSide r X t X := by
  by_cases h : X < t
  · exact Or.inl ⟨h, by simp [min_eq_left (mr h.le)]⟩
  exact Or.inr ⟨le_of_not_gt h, le_of_not_gt h, le_rfl, stable⟩

-- On the first side the comparison with X determines the two second-list
-- counts and the position relative to the mark.
private lemma read_first {r : ℕ → ℕ} (mr : Monotone r) {X t i : ℕ}
    (stable : r (X+1) = r X) (h : firstSide r X t i) :
    (i < t ↔ i < X ∨ X < t) ∧
    (r i = if X < i then max (r X) (r t) else if i < X then min (r X) (r t) else r X) ∧
    r (i+1) = r i := by
  have step : r i ≤ r (i+1) := mr (Nat.le_succ i)
  rcases h with ⟨hi, hb⟩ | ⟨hi, ht, hx, hb⟩
  · have it : r (i+1) ≤ r t := mr (Nat.succ_le_of_lt hi)
    rcases lt_trichotomy X i with xi | xi | ix
    · have xt := mr (xi.trans hi).le
      rw [if_pos xi] at hb
      rw [if_pos xi, max_eq_right xt]
      omega
    · subst i
      simp [stable]
    · have ix' := mr (Nat.succ_le_of_lt ix)
      rw [if_neg ix.not_gt] at hb
      rw [if_neg ix.not_gt, if_pos ix]
      exact ⟨by omega, hb, le_antisymm ((le_min ix' it).trans_eq hb.symm) step⟩
  · have lo := mr hx
    have mt := mr ht
    rcases hx.eq_or_lt with e | e
    · subst i
      simp [stable]
    · rw [if_pos e, max_eq_left mt]
      omega

-- On the second side we have both counts from the trace itself. The count
-- through i distinguishes a second-list anchor from the gap just before it.
private lemma read_second {r : ℕ → ℕ} (mr : Monotone r) {X t i : ℕ} (ne : i ≠ X)
    (h : ¬ firstSide r X t i) :
    (i < t ↔ r i < r t) ∧
    (X < i ↔ (X < t ∧ r X ≤ r i) ∨ (t ≤ X ∧ r X < r (i+1))) := by
  have step : r i ≤ r (i+1) := mr (Nat.le_succ i)
  unfold firstSide at h
  rcases lt_or_gt_of_ne ne with ix | xi
  · have ix' := mr (Nat.succ_le_of_lt ix)
    rw [if_neg ix.not_gt] at h
    have left : i < t ↔ r i < r t := by
      constructor
      · intro ht
        have it := mr ht.le
        have diff : r i ≠ min (r X) (r t) := fun e => h (Or.inl ⟨ht, e⟩)
        exact lt_of_not_ge fun ge =>
          diff (le_antisymm (le_min (step.trans ix') it) ((min_le_right _ _).trans ge))
      · exact fun lt => lt_of_not_ge fun ge => lt.not_ge (mr ge)
    refine ⟨left, iff_of_false ix.not_gt ?_⟩
    rintro (⟨xt, le⟩ | ⟨_, lt⟩)
    · exact h (Or.inl ⟨ix.trans xt, (le_antisymm (step.trans ix') le).trans
        (min_eq_left (mr xt.le)).symm⟩)
    · exact lt.not_ge ix'
  · have xi' := mr xi.le
    rw [if_pos xi] at h
    constructor
    · exact ⟨fun it => (mr it.le).lt_of_ne fun e => h (Or.inl ⟨it, e⟩),
        fun lt => lt_of_not_ge fun ge => lt.not_ge (mr ge)⟩
    refine iff_of_true xi ?_
    rcases lt_or_ge X t with xt | xt
    · exact Or.inl ⟨xt, xi'⟩
    · exact Or.inr ⟨xt, (xi'.trans step).lt_of_ne fun e =>
        h (Or.inr ⟨xt.trans xi.le, xt, xi.le, e.symm⟩)⟩

private def markedCut (x y z : Fin n) (w : Word n) (t : Fin (n+1)) : Pool n :=
  univ.filter fun i => firstSide (bRank (pos w y) (pos w z)) (pos w x) t.val (pos w i)

private lemma in_marked {x y z i : Fin n} {w : Word n} {t : Fin (n+1)} :
    i ∈ markedCut x y z w t ↔
      firstSide (bRank (pos w y) (pos w z)) (pos w x) t.val (pos w i) := by
  simp [markedCut]

private lemma stable_at_x {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z) (w : Word n) :
    bRank (pos w y) (pos w z) (pos w x + 1) = bRank (pos w y) (pos w z) (pos w x) :=
  bRank_stable (fun e => xy (pos_inj w e)) (fun e => xz (pos_inj w e))

private lemma marked_anchors {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z)
    (w : Word n) (t : Fin (n+1)) :
    x ∈ markedCut x y z w t ∧ y ∉ markedCut x y z w t ∧ z ∉ markedCut x y z w t := by
  have st := stable_at_x xy xz w
  have mr := bRank_mono (pos w y) (pos w z)
  obtain ⟨jy, jz⟩ := bRank_jumps (pos w y) (pos w z)
  simp only [in_marked]
  exact ⟨first_self mr st _, fun h => jy.ne (read_first mr st h).2.2.symm,
    fun h => jz.ne (read_first mr st h).2.2.symm⟩

private structure CutData (r s : ℕ → ℕ) (X A t u i j : ℕ) : Prop where
  cross : X < i ↔ A < j
  back : i < X ↔ j < A
  leftOf : i < t ↔ j < u
  prior : r i = s j
  through : r (i+1) = s (j+1)

private lemma cut_le {a b c d : ℕ} (e : b < a ↔ d < c) : a ≤ b ↔ c ≤ d := by omega

private lemma cut_succ {a b c d : ℕ} (e : b < a ↔ d < c) : a < b+1 ↔ c < d+1 := by omega

private lemma cut_back {a b c d : ℕ} (ab : a ≠ b) (cd : c ≠ d) (e : b < a ↔ d < c) :
    a < b ↔ c < d := by omega

private lemma marked_data {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z)
    {w v : Word n} {t u : Fin (n+1)}
    (cuts : markedCut x y z w t = markedCut x y z v u)
    (tags : slotTag (pos w x) (pos w y) (pos w z) t.val =
      slotTag (pos v x) (pos v y) (pos v z) u.val)
    (l : Same w v (markedCut x y z w t)) (q : Same w v (univ \ markedCut x y z w t))
    (i : Fin n) : CutData (bRank (pos w y) (pos w z)) (bRank (pos v y) (pos v z))
      (pos w x) (pos v x) t.val u.val (pos w i) (pos v i) := by
  obtain ⟨hm, hk, ht⟩ := slotTag_read tags
  obtain ⟨cx, cy, cz⟩ := marked_anchors xy xz w t
  have mw := bRank_mono (pos w y) (pos w z)
  have mv := bRank_mono (pos v y) (pos v z)
  have cc : i ∈ markedCut x y z w t ↔ i ∈ markedCut x y z v u := by rw [cuts]
  by_cases hi : i ∈ markedCut x y z w t
  · have xi := l x cx i hi
    have ix := l i hi x cx
    obtain ⟨tw, rw', sw⟩ := read_first mw (stable_at_x xy xz w) (in_marked.mp hi)
    obtain ⟨tv, rv, sv⟩ := read_first mv (stable_at_x xy xz v) (in_marked.mp (cc.mp hi))
    have eq : bRank (pos w y) (pos w z) (pos w i) = bRank (pos v y) (pos v z) (pos v i) := by
      rw [rw', rv]
      simp only [xi, ix, hm, hk]
    refine ⟨xi, ix, ?_, eq, sw.trans (eq.trans sv.symm)⟩
    simp only [tw, tv, ix, ht]
  · have ne : i ≠ x := by
      intro h
      subst i
      exact hi cx
    have iw : pos w i ≠ pos w x := fun e => ne (pos_inj w e)
    have iv : pos v i ≠ pos v x := fun e => ne (pos_inj v e)
    have ni := mem_sdiff.mpr ⟨mem_univ i, hi⟩
    have ny := mem_sdiff.mpr ⟨mem_univ y, cy⟩
    have nz := mem_sdiff.mpr ⟨mem_univ z, cz⟩
    have yi := q y ny i ni
    have zi := q z nz i ni
    have iy := q i ni y ny
    have iz := q i ni z nz
    have eq : bRank (pos w y) (pos w z) (pos w i) = bRank (pos v y) (pos v z) (pos v i) := by
      simp only [bRank, yi, zi]
    have eq' : bRank (pos w y) (pos w z) (pos w i+1) =
        bRank (pos v y) (pos v z) (pos v i+1) := by
      simp only [bRank, cut_succ iy, cut_succ iz]
    obtain ⟨tw, xw⟩ := read_second mw iw (mt in_marked.mpr hi)
    obtain ⟨tv, xv⟩ := read_second mv iv (mt in_marked.mpr (mt cc.mpr hi))
    have tt := cut_le ht
    have xi : pos w x < pos w i ↔ pos v x < pos v i := by
      rw [xw, xv]
      simp only [ht, tt, hm, eq, eq']
    refine ⟨xi, cut_back iw iv xi, ?_, eq, eq'⟩
    rw [tw, tv, eq, hk]

-- A reversed pair can cross none of the recovered boundaries. It therefore
-- has the same values of every comparison in the definition of firstSide.
private lemma inversion {r s : ℕ → ℕ} (mr : Monotone r) (ms : Monotone s)
    {X A t u i j a b : ℕ} (di : CutData r s X A t u i a)
    (dj : CutData r s X A t u j b) (ij : i < j) (ba : b < a) :
    firstSide r X t i ↔ firstSide r X t j := by
  have c : X < i ↔ X < j :=
    ⟨fun h => h.trans ij, fun h => di.cross.mpr ((dj.cross.mp h).trans ba)⟩
  have d : X ≤ i ↔ X ≤ j := cut_le (show i < X ↔ j < X from
    ⟨fun h => dj.back.mpr (ba.trans (di.back.mp h)), fun h => ij.trans h⟩)
  have e : i < t ↔ j < t :=
    ⟨fun h => dj.leftOf.mpr (ba.trans (di.leftOf.mp h)), fun h => ij.trans h⟩
  have f := cut_le e
  have p : r i = r j := le_antisymm (mr ij.le) (by
    rw [di.prior, dj.prior]
    exact ms ba.le)
  have q : r (i+1) = r (j+1) := le_antisymm (mr (Nat.succ_le_succ ij.le)) (by
    rw [di.through, dj.through]
    exact ms (Nat.succ_le_succ ba.le))
  simp only [firstSide, c, d, e, f, p, q]

private lemma marked_ext {w v : Word n} {t u : Fin (n+1)}
    (same : ∀ i j, pos w i < pos w j ↔ pos v i < pos v j)
    (before : ∀ i, pos w i < t.val ↔ pos v i < u.val) : w = v ∧ t = u := by
  constructor
  · have eq : w.symm = v.symm := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      change pos w i = pos v i
      rw [← count_preceding w i, ← count_preceding v i]
      exact congrArg Finset.card (Finset.ext fun j => by simp only [mem_filter, same])
    exact congrArg Equiv.symm eq
  · have size (a : Word n) (k : Fin (n+1)) :
        (univ.filter fun i => pos a i < k.val).card = k.val := by
      calc
        _ = (univ.filter fun i : Fin n => i.val < k.val).card :=
          by
            apply Finset.card_equiv a.symm
            intro i
            rw [mem_filter,mem_filter]
            simp only [mem_univ,pos]
        _ = _ := by rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ k.isLt)]
    apply Fin.ext
    rw [← size w t, ← size v u]
    exact congrArg Finset.card (Finset.ext fun i => by simp only [mem_filter, before])

lemma cut_assignment (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ (cut : Word n → Fin (n+1) → Pool n) (idx : Word n → Fin (n+1) → Fin 12),
    (∀ w t, x ∈ cut w t ∧ y ∉ cut w t ∧ z ∉ cut w t) ∧
    ∀ w v t u, pos w z < pos w y → pos v z < pos v y →
      cut w t = cut v u → idx w t = idx v u →
      Same w v (cut w t) → Same w v (univ \ cut w t) → w = v ∧ t = u := by
  refine ⟨markedCut x y z, fun w t => slotTag (pos w x) (pos w y) (pos w z) t.val,
    marked_anchors xy xz, ?_⟩
  intro w v t u _ _ cuts tags l q
  have data := marked_data xy xz cuts tags l q
  have bad (i j : Fin n) (ij : pos w i < pos w j) (ji : pos v j < pos v i) : False := by
    have side : i ∈ markedCut x y z w t ↔ j ∈ markedCut x y z w t :=
      in_marked.trans ((inversion (bRank_mono _ _) (bRank_mono _ _) (data i) (data j) ij ji).trans
        in_marked.symm)
    by_cases hi : i ∈ markedCut x y z w t
    · exact ji.asymm ((l i hi j (side.mp hi)).mp ij)
    have hj := mt side.mpr hi
    exact ji.asymm ((q i (by simp [hi]) j (by simp [hj])).mp ij)
  refine marked_ext ?_ (fun i => (data i).leftOf)
  intro i j
  constructor
  · intro ij
    by_contra! ji
    rcases ji.eq_or_lt with e | e
    · exact ij.ne (congrArg (pos w) (pos_inj v e).symm)
    exact bad i j ij e
  · intro ij
    by_contra! ji
    rcases ji.eq_or_lt with e | e
    · exact ij.ne (congrArg (pos v) (pos_inj w e).symm)
    exact bad j i e ij

end
end UAlts

open Finset UBound UCutRank
open scoped Classical
namespace UAlts
noncomputable section
variable {n : ℕ}

lemma join_orders (S : Pool n) (w : Word n) :
    ∃ z : Word n, Lead z S ∧ Same z w S ∧ Same z w (univ \ S) := by
  let f (i) := if i ∈ S then pos w i else n + pos w i
  have small (i) : pos w i < n := (w.symm i).isLt
  have inj : Function.Injective f := by
    intro i j h
    apply pos_inj w
    have := small i
    have := small j
    unfold f at h
    split_ifs at h <;> omega
  obtain ⟨z,hz⟩ := UChart.order_of_positions f inj
  refine ⟨z,?_,?_,?_⟩
  · intro i hi j hj
    rw [hz]
    simp only [f,if_pos hi,if_neg hj]
    exact (small i).trans_le (Nat.le_add_right _ _)
  · intro i hi j hj
    simp only [hz,f,if_pos hi,if_pos hj]
  intro i hi j hj
  simp only [hz,f,if_neg (mem_sdiff.mp hi).2,if_neg (mem_sdiff.mp hj).2,add_lt_add_iff_left]

def wrong (F : Fam n) (y z : Fin n) := F.filter fun w => pos w z < pos w y

lemma cut_bound (F : Fam n) (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (n+1) * (wrong F y z).card ≤ 12 * (alt F x y z true).card := by
  obtain ⟨s,j,mem,decode⟩ := cut_assignment x y z xy xz yz
  choose c lead a b using fun (w : Word n) (t : Fin (n+1)) => join_orders (s w t) w
  let code (p : Fin (n+1) × Word n) := (j p.2 p.1,s p.2 p.1,c p.2 p.1)
  rw [show n+1 = (univ : Finset (Fin (n+1))).card by simp,
    show 12 = (univ : Finset (Fin 12)).card by simp,← card_product,← card_product]
  refine card_le_card_of_injOn code ?_ ?_
  · rintro ⟨t,w⟩ hw
    obtain ⟨wf,lt⟩ := mem_filter.mp (mem_product.mp hw).2
    obtain ⟨xs,ys,zs⟩ := mem w t
    have l := (b w t z (mem_sdiff.mpr ⟨mem_univ _,zs⟩)
      y (mem_sdiff.mpr ⟨mem_univ _,ys⟩)).mpr lt
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,lead w t,xs,ys,zs,
      l,w,wf,a w t,b w t⟩⟩
  rintro ⟨t,w⟩ hw ⟨u,v⟩ hv eq
  simp only [code,Prod.mk.injEq] at eq
  obtain ⟨ej,es,ec⟩ := eq
  have h₁ := (a w t).symm
  have h₂ := (b w t).symm
  rw [ec] at h₁ h₂
  have a' := a v u
  have b' := b v u
  rw [← es] at a' b'
  obtain ⟨rfl,rfl⟩ := decode w v t u (mem_filter.mp (mem_product.mp hw).2).2
    (mem_filter.mp (mem_product.mp hv).2).2 es ej (h₁.trans a') (h₂.trans b')
  rfl

end
end UAlts

open UAlts

theorem ulam_three_missing_traces {n : ℕ} (F : Fam n) (hf : Cap F)
    (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (n+1) * (wrong F y z).card ≤ 12 * (alt F x y z false).card := by
  exact (cut_bound F x y z xy xz yz).trans (Nat.mul_le_mul_left _ (alt_balance F hf x y z yz))
