import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSparseGapRigidity
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamComplementaryGapCollision
import AFTD.Kb.Tcs.UlamOrderedGapVote
import AFTD.Kb.Tcs.UlamSparseGapAlignment
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamTwoPacketTest
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamPacketPair

/-!
# ulam_cyclic_anticode

Topic: combinatorics   Node: 7b9a1314e1f7

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cyclic-3959.md

Let S be a pool of marks with 4 ≤ S.card < n. Let F be a family of words on Fin n satisfying UBound.Anti F (n − (S.card+1)) and UGapTurn.Apart S F. The latter says that no two distinct rows have the same ordered ordinary lists up to cyclic shift of their gaps. Then F.card ≤ n.descFactorial (n − (S.card+1)). Also, if F.card = n.descFactorial (n − (S.card+1)), there exist x outside S and a word w with F = UBound.cylinder w (Finset.univ ∖ insert x S).
-/

set_option maxHeartbeats 1050000
namespace UGapTurn
open Finset UBound UPacket UGapSpin
open scoped Classical
variable {n : ℕ} {S : Pool n} {F : Fam n} {a b p q : Word n}

noncomputable def slot (S : Pool n) (p : Word n) (x : Fin n) : Gap S :=
  ⟨rk p S x,Nat.lt_succ_of_le (rk_bound _ _ _)⟩

def Apart (S : Pool n) (F : Fam n) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ r : Gap S,
    (∀ x ∉ S, slot S a x = slot S b x + r) → Fits S a b → a = b

def Sent (S : Pool n) (p q : Word n) (r : Gap S) :=
  (∀ x ∉ S, slot S q x = slot S p x + r) ∧
    ∀ x ∉ S, ∀ y ∉ S, rk p S x = rk p S y →
      (pos q x < pos q y ↔ pos p y < pos p x)

lemma send (p : Word n) (r : Gap S) : ∃ q ∈ reps S, Sent S p q r := by
  let f (k : ℕ) := if h : k ≤ S.card then
    ((⟨k,Nat.lt_succ_of_le h⟩ : Gap S) + r).val else 0
  have bound (k) (hk : k ≤ S.card) : f k ≤ S.card := by
    rw [show f k = ((⟨k,Nat.lt_succ_of_le hk⟩ : Gap S) + r).val by simp [f,hk]]
    exact Nat.le_of_lt_succ (Fin.isLt _)
  obtain ⟨q,co,eq,rev⟩ := arrange p 1 S f bound
  refine ⟨q,rep_iff.mpr co.symm,?_,?_⟩
  · intro x xs
    apply Fin.ext
    change rk q S x = _
    rw [eq x xs]
    unfold f
    rw [dif_pos (rk_bound _ _ _)]
    rfl
  intro x xs y ys h
  refine ⟨fun l => ?_,rev _ ys _ xs h.symm⟩
  rcases lt_trichotomy (pos p y) (pos p x) with l'|l'|l'
  · exact l'
  · exact (l.ne (congrArg (pos q) (pos_inj p l').symm)).elim
  exact (l.asymm (rev x xs y ys h l')).elim

lemma inj {r s : Gap S} (sn : S.card < n) (h : Apart S F)
    (af : a ∈ F) (bf : b ∈ F) (u : Sent S a q r) (v : Sent S b q s) :
    a = b ∧ r = s := by
  have shift (x) (xs : x ∉ S) : slot S a x = slot S b x + (s-r) := by
    have he := (u.1 _ xs).symm.trans (v.1 _ xs)
    rw [← add_sub_assoc,← he,add_sub_cancel_right]
  have eq : a = b := by
    apply h a af b bf (s-r) shift
    intro x xs y ys e
    have same : slot S b x = slot S b y := Fin.ext e
    have axy : rk a S x = rk a S y :=
      congrArg Fin.val (show slot S a x = slot S a y by rw [shift _ xs,shift _ ys,same])
    exact (v.2 y ys x xs e.symm).symm.trans (u.2 y ys x xs axy.symm)
  subst b
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (rest S).card by
    rw [rest,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega)
  have xs := (mem_sdiff.mp hx).2
  exact ⟨rfl,add_left_cancel ((u.1 x xs).symm.trans (v.1 x xs))⟩

lemma realize (S : Pool n) (p : Word n) (f : Fin n → Gap S) :
    ∃ q ∈ reps S, (∀ x ∉ S, slot S q x = f x) ∧
      ∀ x ∉ S, ∀ y ∉ S, f x = f y → (pos q x < pos q y ↔ pos p y < pos p x) := by
  classical
  let band (x) := if x ∈ S then 2*rk (1 : Word n) S x + 1 else 2*(f x).val
  let key (x) := band x * (n+1) + (n-pos p x)
  obtain ⟨q,ord⟩ := UChart.realizing key
  have inc (x y) (lt : band x < band y) : pos q x < pos q y := by
    apply ord
    have step := Nat.mul_le_mul_right (n+1) (show Nat.succ (band x) ≤ band y from lt)
    rw [Nat.succ_mul] at step
    unfold key
    omega
  have onS (x) (xs : x ∈ S) (y) (ys : y ∈ S) (h : pos (1 : Word n) x < pos 1 y) :
      pos q x < pos q y := by
    have m := (rk_lt xs ys).mpr h
    apply inc
    simp only [band,if_pos xs,if_pos ys]
    omega
  have rev (x) (xs : x ∉ S) (y) (ys : y ∉ S) (e : f x = f y)
      (lt : pos p y < pos p x) : pos q x < pos q y := by
    apply ord
    have eq : band x = band y := by simp [band,xs,ys,e]
    unfold key
    rw [eq]
    have := (show pos p x < n from (p.symm x).isLt)
    omega
  refine ⟨q,rep_iff.mpr ?_,?_,?_⟩
  · intro x xs y ys
    refine ⟨fun l => ?_,onS _ xs _ ys⟩
    rcases lt_trichotomy (pos (1 : Word n) x) (pos 1 y) with lt|lt|lt
    · exact lt
    · exact (l.ne (congrArg (pos q) (pos_inj _ lt))).elim
    exact (l.asymm (onS _ ys _ xs lt)).elim
  · intro x xs
    apply Fin.ext
    change rk q S x = (f x).val
    have cut (y) (ys : y ∈ S) : pos q y < pos q x ↔ rk 1 S y < (f x).val := by
      constructor
      · intro h
        by_contra! ge
        exact h.asymm (inc x y (by simp only [band,if_neg xs,if_pos ys]; omega))
      intro h
      exact inc y x (by simp only [band,if_neg xs,if_pos ys]; omega)
    have full := UGapMatch.full_rank (1 : Word n) S
    have im : (S.filter (fun y => pos q y < pos q x)).image (rk 1 S) = range (f x).val := by
      ext k
      rw [mem_range]
      constructor
      · intro h
        obtain ⟨y,yh,rfl⟩ := mem_image.mp h
        exact (cut y (mem_filter.mp yh).1).mp (mem_filter.mp yh).2
      intro l
      have h : k ∈ S.image (rk 1 S) := by rw [full,mem_range]; omega
      obtain ⟨y,ys,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨ys,(cut y ys).mpr l⟩,rfl⟩
    have eq := congrArg Finset.card im
    rw [card_range,card_image_of_injOn] at eq
    · exact eq
    exact Set.InjOn.mono (show ↑(S.filter fun y => pos q y < pos q x) ⊆ (S : Set (Fin n))
      from filter_subset _ _) (card_image_iff.mp (by rw [full,card_range]))
  intro x xs y ys e
  refine ⟨fun h => ?_,rev _ xs _ ys e⟩
  rcases lt_trichotomy (pos p y) (pos p x) with z|z|z
  · exact z
  · exact (h.ne (congrArg (pos q) (pos_inj _ z).symm)).elim
  exact (h.asymm (rev _ ys _ xs e.symm z)).elim


lemma count (sn : S.card < n) (apart : Apart S F) :
    F.card ≤ n.descFactorial (n-(S.card+1)) ∧
    (n.descFactorial (n-(S.card+1)) ≤ F.card → Covers S F) := by
  choose g hg sendG using fun p : Word n × Gap S => send p.1 p.2
  let T := F ×ˢ (univ : Finset (Gap S))
  have gi : Set.InjOn g ↑T := by
    rintro ⟨a,r⟩ ha ⟨b,s⟩ hb e
    have u := sendG (a,r)
    rw [e] at u
    obtain ⟨ab,rs⟩ := inj sn apart (mem_product.mp ha).1 (mem_product.mp hb).1 u (sendG (b,s))
    exact Prod.ext ab rs
  have size : (T.image g).card = (S.card+1)*F.card := by
    rw [card_image_of_injOn gi]
    simp [T,Gap,mul_comm]
  have slots : (reps S).card = (S.card+1)*n.descFactorial (n-(S.card+1)) := by
    rw [size_reps,show n-S.card = (n-(S.card+1))+1 by omega,Nat.descFactorial_succ,
      show n-(n-(S.card+1)) = S.card+1 by omega]
  have sub : T.image g ⊆ reps S := image_subset_iff.mpr (fun q _ => hg q)
  have le := card_le_card sub
  rw [size,slots] at le
  refine ⟨Nat.le_of_mul_le_mul_left le (by omega),fun big => ?_⟩
  have all : T.image g = reps S := eq_of_subset_of_card_le sub
    (by rw [slots,size]; exact Nat.mul_le_mul_left _ big)
  intro p f _
  obtain ⟨q,qr,rule,rev⟩ := realize S p f
  rw [← all] at qr
  obtain ⟨⟨a,r⟩,h,e⟩ := mem_image.mp qr
  have sent := sendG (a,r)
  rw [e] at sent
  have eq (x) (xs : x ∉ S) : f x = slot S a x + r :=
    (rule x xs).symm.trans (sent.1 x xs)
  refine ⟨a,(mem_product.mp h).1,?_, -r,?_⟩
  · intro x xs y ys xy
    have fc : f y = f x := by
      rw [eq y ys,eq x xs,show slot S a x = slot S a y from Fin.ext xy]
    exact (sent.2 _ ys _ xs xy.symm).symm.trans (rev _ ys _ xs fc)
  intro x xs
  rw [eq _ xs,add_neg_cancel_right]
  rfl
end UGapTurn
open Finset UBound UGapTurn

theorem ulam_cyclic_anticode {n : ℕ} (S : Pool n) (sc : 4 ≤ S.card) (sn : S.card < n)
    (F : Fam n) (ha : Anti F (n-(S.card+1))) (apart : UGapTurn.Apart S F) :
    F.card ≤ n.descFactorial (n-(S.card+1)) ∧
    (F.card = n.descFactorial (n-(S.card+1)) →
      ∃ x ∉ S, ∃ w : Word n, F = cylinder w (univ \ insert x S)) := by
  have h : UGapTurn.Long S F := by
    intro a af b bf
    have := ha _ af _ bf
    rwa [Nat.sub_sub_self sn] at this
  obtain ⟨le,cov⟩ := UGapTurn.count sn apart
  refine ⟨le,fun eq => ?_⟩
  obtain ⟨x,xs,w,sub⟩ := ulam_sparse_gap_rigidity S sc sn F h (cov eq.ge)
  refine ⟨x,xs,w,eq_of_subset_of_card_le sub ?_⟩
  rw [eq,card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_insert_of_notMem xs]
