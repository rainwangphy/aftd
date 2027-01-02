import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamLayoutProgram
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLayoutRigidity

/-!
# ulam_double_layout_transport

Topic: combinatorics   Node: caa303b825ee

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/rotation-3959.md

Suppose a permutation f of the gaps around S forces any common subsequence of length at least |S| between an input and a reversed-gap output to lie in S. In an anticode sharing |S| letters the total of all layout multiplicities capped at two is at most n!/|S|!. At equality each empty layout is the output of a multiple layout. Each layout is counted once by choosing the filling with marks in increasing order.
-/

set_option maxHeartbeats 900000
namespace UGapSpin
open UBound UPacket UAllMarks Finset
variable {n : ℕ} {S : Pool n} {F : Fam n} {p q a b : Word n} {f : ℕ → ℕ}

def Agree (S : Pool n) (p a : Word n) : Prop := ∀ x ∉ S, pos p x = pos a x

lemma Agree.symm (h : Agree S p a) : Agree S a p := fun x hx => (h x hx).symm
lemma Agree.trans (h : Agree S p a) (g : Agree S a b) : Agree S p b :=
  fun x hx => (h x hx).trans (g x hx)

lemma Agree.fill (h : Agree S p a) (co : Same p a S) : p = a :=
  UBound.fill p a (univ \ S) (by rwa [show univ \ (univ \ S) = S by ext; simp])
    (fun x hx => h x (mem_sdiff.mp hx).2)

lemma change (h : Sends S f p q) (u : Agree S p a) (v : Agree S q b) : Sends S f a b := by
  constructor
  · intro x xs
    rw [← rank_layout u x xs,← rank_layout v x xs,h.1 x xs]
  intro x xs y ys eq lt
  rw [← u x xs,← u y ys] at lt
  rw [← rank_layout u x xs,← rank_layout u y ys] at eq
  rw [← v x xs,← v y ys]
  exact h.2 x xs y ys eq lt

noncomputable def line (S : Pool n) (F : Fam n) (p : Word n) : Fam n := by
  classical
  exact F.filter (Agree S p)

lemma mem_line : a ∈ line S F p ↔ a ∈ F ∧ Agree S p a := by
  classical
  exact mem_filter

lemma eq_line (h : Agree S p q) : line S F p = line S F q := by
  ext z
  rw [mem_line,mem_line]
  exact and_congr_right fun _ => ⟨h.symm.trans,h.trans⟩

def Double (S : Pool n) (F : Fam n) (p : Word n) := 1 < (line S F p).card
def Hole (S : Pool n) (F : Fam n) (p : Word n) := line S F p = ∅

lemma exclude (d : Double S F p)
    (pair : ∀ a ∈ line S F p, ∀ b ∈ line S F q, Same a b S) : Hole S F q := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp d
  refine eq_empty_iff_forall_notMem.mpr fun b hb => ne ?_
  exact ((mem_line.mp hx).2.symm.trans (mem_line.mp hy).2).fill
    ((pair x hx b hb).trans (pair y hy b hb).symm)

def Rigid (S : Pool n) (f : ℕ → ℕ) :=
  ∀ a b : Word n, Sends S f a b → ∀ L : Pool n, S.card ≤ L.card → Same a b L → L ⊆ S

def Saturated (S : Pool n) (F : Fam n) (f : ℕ → ℕ) :=
  ∀ p, Hole S F p → ∃ a, Double S F a ∧ Sends S f a p

lemma blocks (ha : Anti F (n-S.card)) (rig : Rigid S f)
    (d : Double S F p) (send : Sends S f p q) : Hole S F q := by
  apply exclude d
  intro a ah b bh
  obtain ⟨af,aa⟩ := mem_line.mp ah
  obtain ⟨bf,bb⟩ := mem_line.mp bh
  obtain ⟨D,du,dc,matchD⟩ := deletion a b univ
  let L := (univ : Pool n) \ D
  have same : Same a b L := matchD
  have size : S.card ≤ L.card := by
    have h := dist_of_lcs (ha a af b bf)
    have sc : S.card ≤ n := by simpa using card_le_univ S
    unfold L
    rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin,dc]
    omega
  exact same.mono (eq_of_subset_of_card_le (rig a b (change send aa bb) L size same)
    size).symm.subset

noncomputable def reps (S : Pool n) : Fam n := cylinder 1 (univ \ S)

lemma rep_iff : p ∈ reps S ↔ Same p 1 S := by
  rw [reps,mem_cylinder,show univ \ (univ \ S) = S by ext; simp]

lemma size_reps (S : Pool n) : (reps S).card = n.descFactorial (n-S.card) := by
  rw [reps,card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

lemma rep_full (S : Pool n) (p : Word n) : ∃ q ∈ reps S, Agree S p q := by
  have sd : (univ \ S).card = n-S.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  apply (cover S sd (reps S) ?_).2 (size_reps S).ge p
  intro a ha b hb e
  exact Agree.fill (S:=S) e ((rep_iff.mp ha).trans (rep_iff.mp hb).symm)

lemma total (S : Pool n) (F : Fam n) : ∑ p ∈ reps S, (line S F p).card = F.card := by
  classical
  choose g hg eq using rep_full S
  have lin (p) (hp : p ∈ reps S) : line S F p = F.filter (fun x => g x = p) := by
    ext a
    rw [mem_line,mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => h ▸ (eq a).symm⟩
    exact ((eq a).symm.trans h.symm).fill ((rep_iff.mp (hg a)).trans (rep_iff.mp hp).symm)
  rw [sum_congr (s₁:=reps S) rfl (fun p hp => congrArg Finset.card (lin p hp))]
  exact (card_eq_sum_card_fiberwise (fun x _ => hg x : Set.MapsTo g ↑F ↑(reps S))).symm

end UGapSpin

open UBound UPacket UGapSpin Finset

theorem ulam_double_layout_transport {n : ℕ} (S : Pool n) (F : Fam n)
    (ha : Anti F (n-S.card)) (f : ℕ → ℕ)
    (rng : ∀ i ≤ S.card, f i ≤ S.card)
    (inj : ∀ i ≤ S.card, ∀ j ≤ S.card, f i = f j → i = j) (rig : Rigid S f) :
    (∑ p ∈ reps S, min 2 (line S F p).card) ≤ n.descFactorial (n-S.card) ∧
    (n.descFactorial (n-S.card) ≤ ∑ p ∈ reps S, min 2 (line S F p).card →
      Saturated S F f) := by
  classical
  choose g hg using fun p => arrange p 1 S f rng
  have sends (p : Word n) : Sends S f p (g p) := (hg p).2
  have inj' : Set.InjOn g ↑(reps S) := by
    intro x hx y hy eq
    have s := sends x
    rw [eq] at s
    exact recover ((rep_iff.mp hx).trans (rep_iff.mp hy).symm) s (sends y) inj
  have moves (p) : g p ∈ reps S := rep_iff.mpr (hg p).1.symm
  let D := (reps S).filter (Double S F)
  let H := (reps S).filter (Hole S F)
  have sub : D.image g ⊆ H := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨moves x,blocks ha rig (mem_filter.mp hx).2 (sends x)⟩
  have eq : (D.image g).card = D.card := card_image_of_injOn (inj'.mono (filter_subset _ _))
  have le := card_le_card sub
  have balance : (∑ p ∈ reps S, min 2 (line S F p).card) + H.card =
      (reps S).card + D.card := by
    unfold H D
    have count (P : Word n → Prop) : ((reps S).filter P).card =
        ∑ p ∈ reps S, if P p then (1:ℕ) else 0 := by simp
    rw [count (Hole S F),count (Double S F),← sum_add_distrib]
    have units : (reps S).card = ∑ _p ∈ reps S, (1:ℕ) := by simp
    rw [units,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h1 : Hole S F p <;> by_cases h2 : Double S F p <;>
      simp only [h1,h2,if_true,if_false] <;>
      simp only [Hole,Double,← card_eq_zero] at h1 h2 <;> omega
  rw [size_reps] at balance
  refine ⟨by omega,?_⟩
  intro mass p hole
  obtain ⟨q,hq,aq⟩ := rep_full S p
  have hq' : q ∈ H := mem_filter.mpr ⟨hq,by unfold Hole; rw [← eq_line aq]; exact hole⟩
  have onto := eq_of_subset_of_card_le sub (by omega)
  rw [← onto] at hq'
  obtain ⟨a,ha',e⟩ := mem_image.mp hq'
  have s := sends a
  rw [e] at s
  exact ⟨a,(mem_filter.mp ha').2,change s (fun _ _ => rfl) aq.symm⟩
