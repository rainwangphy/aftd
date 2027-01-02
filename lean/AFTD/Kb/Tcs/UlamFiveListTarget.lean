import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamFiveListEncode
import AFTD.Kb.Tcs.UlamFiveListPlacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_five_list_target

Topic: combinatorics   Node: 04014daabf55

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

For a five-list plan and a merger, any assignment of the letters to the four output blocks with the prescribed separator colors and any strict ordering within each block is represented by a layout. Use the number of separators before an ordinary letter in its block to determine its destination, preserving the within-block ordinary order.
-/

set_option maxHeartbeats 950000
namespace UGapFive
open Finset UBound UPacket UFourGaps UGapSpin
variable {n t m : ℕ} {S : Pool n} {P : Plan t} {e : Fin 4}
  {E : Book S P m} {c : Fin m → Fin 4} {r : Fin m → ℕ}

def flags (P : Plan t) (e g : Fin 4) : Finset (Flag P) :=
  univ.filter (fun b => merge e b.1 = g)

lemma flag_size (P : Plan t) (e g : Fin 4) :
    (flags P e g).card = atoms P.count e g := by
  have h : (flags P e g).card = ∑ b : Flag P,
      if merge e b.1 = g then (1:ℕ) else 0 := by simp [flags]
  rw [h]
  unfold Flag
  rw [Fintype.sum_sigma]
  unfold atoms
  apply sum_congr rfl
  intro i _
  by_cases hi : merge e i = g <;> simp [hi]

structure Sound (E : Book S P m) (e : Fin 4) (c : Fin m → Fin 4) (r : Fin m → ℕ) : Prop where
  fixed : ∀ b : Flag P, c (E (.inr b)) = merge e b.1
  tie : ∀ i j, c i = c j → r i = r j → i = j

def keys (E : Book S P m) (e : Fin 4) (c : Fin m → Fin 4) (r : Fin m → ℕ)
    (x : Outside S) :=
  (flags P e (c (E (.inl x)))).filter fun b => r (E (.inr b)) < r (E (.inl x))

def slot (E : Book S P m) (e : Fin 4) (c : Fin m → Fin 4) (r : Fin m → ℕ)
    (x : Outside S) := P.dst e (c (E (.inl x))) (keys E e c r x).card

lemma key_le (E : Book S P m) (e : Fin 4) (c : Fin m → Fin 4) (r : Fin m → ℕ)
    (x : Outside S) :
    (keys E e c r x).card ≤ atoms P.count e (c (E (.inl x))) := by
  rw [← flag_size]
  exact card_le_card (filter_subset _ _)

lemma slot_le (E : Book S P m) (e : Fin 4) (c : Fin m → Fin 4) (r : Fin m → ℕ)
    (x : Outside S) : slot E e c r x ≤ t := P.range _ _ _ (key_le _ _ _ _ _)

lemma slot_mono (E : Book S P m) (e : Fin 4) (c : Fin m → Fin 4) (r : Fin m → ℕ)
    (x y : Outside S) (eq : c (E (.inl x)) = c (E (.inl y)))
    (lt : r (E (.inl x)) < r (E (.inl y))) : slot E e c r x ≤ slot E e c r y := by
  have le : keys E e c r x ⊆ keys E e c r y := by
    unfold keys
    rw [eq]
    intro b hb
    obtain ⟨mem,lo⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem,lo.trans lt⟩
  unfold slot
  rw [eq]
  rcases (card_le_card le).eq_or_lt with same|less
  · rw [same]
  exact (P.strict _ _ _ _ less).le

structure Represents (E : Book S P m) (e : Fin 4) (c : Fin m → Fin 4) (r : Fin m → ℕ)
    (q : Word n) : Prop where
  gap : ∀ x : Outside S, rk q S x.val = slot E e c r x
  order : ∀ x y : Outside S, c (E (.inl x)) = c (E (.inl y)) →
    (pos q x.val < pos q y.val ↔ r (E (.inl x)) < r (E (.inl y)))

-- The private rank calculation of ulam_packet_pair.
private lemma slot_rank {n : ℕ} (b c : Word n) (S : Pool n) (x : Fin n) (k : ℕ)
    (hk : k ≤ S.card)
    (cut : ∀ y ∈ S, pos c y < pos c x ↔ rk b S y < k) :
    rk c S x = k := by
  have inj : Set.InjOn (rk b S) (S : Set (Fin n)) := by
    intro y hy z hz he
    rcases lt_trichotomy (pos b y) (pos b z) with h|h|h
    · exact (((rk_lt (a := b) hy hz).mpr h).ne he).elim
    · exact pos_inj b h
    exact (((rk_lt (a := b) hz hy).mpr h).ne he.symm).elim
  have full : S.image (rk b S) = range S.card := by
    apply eq_of_subset_of_card_le
    · refine image_subset_iff.mpr fun y hy => mem_range.mpr ?_
      have sub := filter_subset (fun z => pos b z < pos b y) S
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨y,hy,by simp⟩)
    rw [card_range,card_image_of_injOn inj]
  have count : (S.filter fun y => pos c y < pos c x).card = (range k).card := by
    refine Finset.card_bij (fun y _ => rk b S y) ?_ ?_ ?_
    · intro y hy
      obtain ⟨ys,h⟩ := mem_filter.mp hy
      exact mem_range.mpr ((cut y ys).mp h)
    · intro y hy z hz e
      exact inj (mem_filter.mp hy).1 (mem_filter.mp hz).1 e
    · intro i hi
      have lt := mem_range.mp hi
      have mem : i ∈ S.image (rk b S) := by
        rw [full]
        exact mem_range.mpr (lt.trans_le hk)
      obtain ⟨y,ys,e⟩ := mem_image.mp mem
      exact ⟨y,mem_filter.mpr ⟨ys,(cut y ys).mpr (e.trans_lt lt)⟩,e⟩
  rw [card_range] at count
  exact count

lemma place_word {P : Plan S.card} (E : Book S P m) (e : Fin 4)
    (c : Fin m → Fin 4) (r : Fin m → ℕ) (ok : Sound E e c r) :
    ∃ q : Word n, Represents E e c r q := by
  classical
  let band := fun i : Fin n => if hi : i ∈ (univ \ S : Pool n)
    then 2 * slot E e c r ⟨i,hi⟩ else 2 * rk (1 : Word n) S i + 1
  let inner := fun i : Fin n => if hi : i ∈ (univ \ S : Pool n)
    then r (E (.inl ⟨i,hi⟩)) else 0
  obtain ⟨q,main,tie⟩ := UGapFive.lex band inner
  have off (x : Outside S) : band x.val = 2 * slot E e c r x := by
    simp [band,outside x]
  have on (i : Fin n) (hi : i ∈ S) : band i = 2 * rk (1 : Word n) S i + 1 := by
    simp [band,hi]
  have step (x y : Outside S) (eq : c (E (.inl x)) = c (E (.inl y)))
      (lt : r (E (.inl x)) < r (E (.inl y))) : pos q x.val < pos q y.val := by
    rcases (slot_mono E e c r x y eq lt).eq_or_lt with a|a
    · apply tie
      · rw [off,off,a]
      simpa [inner,outside x,outside y] using lt
    exact main _ _ (by rw [off,off]; omega)
  refine ⟨q,?_,?_⟩
  · intro x
    apply slot_rank 1 q S x.val _ (slot_le E e c r x)
    intro y hy
    have ox := off x
    have oy := on y hy
    constructor
    · intro h
      by_contra! no
      exact h.asymm (main _ _ (by omega))
    intro h
    exact main _ _ (by omega)
  intro x y eq
  refine ⟨fun h => ?_,step x y eq⟩
  rcases lt_trichotomy (r (E (.inl x))) (r (E (.inl y))) with lt|a|lt
  · exact lt
  · have xy := Sum.inl.inj (E.injective (ok.tie _ _ eq a))
    exact (h.ne (congrArg (fun z : Outside S => pos q z.val) xy)).elim
  exact (h.asymm (step y x eq.symm lt)).elim

end UGapFive
open UGapFive UGapSpin UAllMarks UBound UPacket Finset

theorem ulam_five_list_target {n m : ℕ} {S : Pool n} (P : UGapFive.Plan S.card) (E : UGapFive.Book S P m)
    (e : Fin 4) (c : Fin m → Fin 4) (r : Fin m → ℕ) (ok : UGapFive.Sound E e c r) :
    ∃ q ∈ reps S, UGapFive.Represents E e c r q := by
  obtain ⟨w,a⟩ := UGapFive.place_word E e c r ok
  obtain ⟨q,hq,co⟩ := rep_full S w
  refine ⟨q,hq,?_,?_⟩
  · intro x
    rw [← rank_layout co x.val (outside x),a.gap x]
  intro x y eq
  rw [← co x.val (outside x),← co y.val (outside y)]
  exact a.order x y eq
