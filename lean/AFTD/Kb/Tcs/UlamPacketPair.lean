import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_packet_pair

Topic: combinatorics   Node: 0564f5d75208

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Collective exclusion in the local step. Applies at all ambient lengths. For m=t≥27 it bounds the sum of any two distinct order classes by the size of one full cylinder.

Two families fix orders on the same m labels, and every cross pair shares a subsequence of length t. If 4((m−t)₊+7)≤m+1 and the sum of their sizes exceeds n!/m!, then their fixed orders agree on at least t labels.
-/

namespace UPacket
-- Split the gaps into four intervals, move the last two before the first two,
-- and reverse each interval internally.
lemma shuffle {m h : ℕ} (room : 4*(h+2) ≤ m+1) :
    ∃ f g : ℕ → ℕ, (∀ i ≤ m, f i ≤ m) ∧ (∀ i ≤ m, g i < 4) ∧
      (∀ i ≤ m, f i + h ≤ i ∨ i+h ≤ f i) ∧
      (∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) ∧
      ∀ i ≤ m, ∀ j ≤ m, g i = g j → i < j → f j < f i := by
  let q := (m+1)/4
  have lo : 4*q ≤ m+1 := by unfold q; omega
  have hiq : m ≤ 4*q+2 := by unfold q; omega
  have long : h+2 ≤ q := by unfold q; omega
  let f (i : ℕ) :=
    if i < q then m-q-i else if i < 2*q then m+q-i else
    if i < 3*q then 3*q-1-i else q+m-i
  let g (i : ℕ) := if i < q then 0 else if i < 2*q then 1 else if i < 3*q then 2 else 3
  refine ⟨f,g,?_,?_,?_,?_,?_⟩
  · intro i hi; unfold f; split_ifs <;> omega
  · intro i hi; unfold g; split_ifs <;> omega
  · intro i hi; unfold f; split_ifs <;> omega
  · intro i hi j hj e; unfold f at e; split_ifs at e <;> omega
  · intro i hi j hj e lt; unfold f; unfold g at e; split_ifs at * <;> omega

end UPacket

namespace UPacket
open UBound Finset

private lemma packet_rank {n : ℕ} (b c : Word n) (S : Pool n) (x : Fin n) (k : ℕ)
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

lemma arrange {n : ℕ} (a b : Word n) (S : Pool n) (f : ℕ → ℕ)
    (hf : ∀ i ≤ S.card, f i ≤ S.card) :
    ∃ c : Word n, Same b c S ∧ (∀ x ∉ S, rk c S x = f (rk a S x)) ∧
      ∀ x ∉ S, ∀ y ∉ S, rk a S x = rk a S y → pos a x < pos a y → pos c y < pos c x := by
  classical
  -- Odd levels contain the fixed letters. Even levels hold the intervening packets.
  let band (x : Fin n) : ℕ :=
    if x ∈ S then 2*rk b S x + 1 else 2*f (rk a S x)
  let key (x : Fin n) := band x * (n+1) + (n-1-pos a x)
  obtain ⟨c,ord⟩ := UChart.realizing key
  have inc (x y : Fin n) (h : band x < band y) : pos c x < pos c y := by
    apply ord x y
    have step := Nat.mul_le_mul_right (n+1) (show Nat.succ (band x) ≤ band y from h)
    rw [Nat.succ_mul] at step
    unfold key
    omega
  have members (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S)
      (h : pos b x < pos b y) : pos c x < pos c y := by
    have lt := (rk_lt (a := b) hx hy).mpr h
    apply inc x y
    simp only [band,if_pos hx,if_pos hy]
    omega
  refine ⟨c,?_,?_,?_⟩
  · intro x hx y hy
    refine ⟨members x hx y hy,?_⟩
    intro h
    by_contra! ge
    have ne : pos b y ≠ pos b x :=
      fun e => h.ne (congrArg (pos c) (pos_inj b e).symm)
    exact h.asymm (members y hy x hx (lt_of_le_of_ne ge ne))
  · intro x hx
    have rank_le : rk a S x ≤ S.card := card_le_card (filter_subset _ _)
    refine packet_rank b c S x _ (hf _ rank_le) ?_
    intro y hy
    have lx : band x = 2*f (rk a S x) := by simp only [band,if_neg hx]
    have ly : band y = 2*rk b S y + 1 := by simp only [band,if_pos hy]
    constructor
    · intro h
      by_contra! ge
      exact h.asymm (inc x y (by omega))
    · intro h
      exact inc y x (by omega)
  · intro x hx y hy e h
    have eq : band y = band x := by simp only [band,if_neg hx,if_neg hy,e]
    have yn : pos a y < n := (a.symm y).isLt
    apply ord y x
    unfold key
    rw [eq]
    omega

end UPacket

namespace UPacket
open Finset UBound
variable {n t : ℕ}

def Sends (S : Pool n) (f : ℕ → ℕ) (a b : Word n) : Prop :=
  (∀ x ∉ S, rk b S x = f (rk a S x)) ∧
  ∀ x ∉ S, ∀ y ∉ S, rk a S x = rk a S y → pos a x < pos a y → pos b y < pos b x

private lemma recover_pos {S : Pool n} {f : ℕ → ℕ} {a b c : Word n}
    (co : Same a b S) (u : Sends S f a c) (v : Sends S f b c)
    (inj : ∀ i ≤ S.card, ∀ j ≤ S.card, f i = f j → i = j)
    (x y : Fin n) (lt : pos a x < pos a y) : pos b x < pos b y := by
  have eq (z : Fin n) : rk a S z = rk b S z := by
    by_cases zs : z ∈ S
    · unfold rk
      apply congrArg Finset.card
      exact filter_congr fun w hw => co w hw z zs
    exact inj _ (rk_bound _ _ _) _ (rk_bound _ _ _) ((u.1 z zs).symm.trans (v.1 z zs))
  by_contra! opp
  have neq : pos b y ≠ pos b x := fun e => lt.ne (congrArg (pos a) (pos_inj b e).symm)
  have rev := lt_of_le_of_ne opp neq
  have same : rk a S x = rk a S y := by
    have := rk_mono (S := S) opp
    rw [← eq,← eq] at this
    exact le_antisymm (rk_mono lt.le) this
  have other : rk b S y = rk b S x := by rw [← eq,← eq,same]
  have xs : x ∉ S := fun h => (rk_strict h lt).ne same
  have ys : y ∉ S := fun h => (rk_strict h rev).ne other
  exact (u.2 x xs y ys same lt).asymm (v.2 y ys x xs other rev)

lemma recover {S : Pool n} {f : ℕ → ℕ} {a b c : Word n}
    (co : Same a b S) (u : Sends S f a c) (v : Sends S f b c)
    (inj : ∀ i ≤ S.card, ∀ j ≤ S.card, f i = f j → i = j) : a = b := by
  refine fill a b ∅ ?_ (by simp)
  intro x _ y _
  exact ⟨recover_pos co u v inj x y,recover_pos co.symm v u inj x y⟩

lemma gaps_only {S L : Pool n} {f g : ℕ → ℕ} {a b : Word n}
    (tg : ∀ i ≤ S.card, g i < 4)
    (far : ∀ i ≤ S.card, f i + (S.card-t+5) ≤ i ∨ i+(S.card-t+5) ≤ f i)
    (rev : ∀ i ≤ S.card, ∀ j ≤ S.card, g i = g j → i < j → f j < f i)
    (send : Sends S f a b) (sz : t ≤ L.card) (same : Same a b L) : L ⊆ S := by
  let tag (x : Fin n) := g (rk a S x)
  have step {x y : Fin n} (hx : x ∈ L \ S) (hy : y ∈ L \ S) (eq : tag x = tag y)
      (lt : pos a x < pos a y) : False := by
    obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
    obtain ⟨yl,ys⟩ := mem_sdiff.mp hy
    have ord := (same x xl y yl).mp lt
    rcases (rk_mono (S := S) lt.le).eq_or_lt with e|h
    · exact ord.asymm (send.2 x xs y ys e lt)
    have less := rev _ (rk_bound _ _ _) _ (rk_bound _ _ _) eq h
    rw [← send.1 x xs,← send.1 y ys] at less
    exact less.not_ge (rk_mono ord.le)
  have small : (L \ S).card ≤ 4 := by
    calc
      _ = ((L \ S).image tag).card := by
        symm
        refine card_image_of_injOn ?_
        intro x hx y hy eq
        rcases lt_trichotomy (pos a x) (pos a y) with lt|e|lt
        · exact (step hx hy eq lt).elim
        · exact pos_inj a e
        exact (step hy hx eq.symm lt).elim
      _ ≤ (range 4).card := card_le_card (image_subset_iff.mpr fun x _ =>
        mem_range.mpr (tg _ (rk_bound _ _ _)))
      _ = 4 := card_range _
  have total := card_sdiff_add_card_inter L S
  intro x xl
  by_contra xs
  have hi := match_rank (S := S) same xl
  have lo := match_rank (S := S) same.symm xl
  have m := far _ (rk_bound a S x)
  rw [← send.1 x xs] at m
  omega

end UPacket

open Finset UBound UPacket

theorem ulam_packet_pair {n t : ℕ} (S : Pool n)
    (room : 4*(S.card-t+7) ≤ S.card+1) (a b : Word n) (F G : Fam n)
    (fa : ∀ c ∈ F, Same a c S) (gb : ∀ c ∈ G, Same b c S)
    (cross : ∀ c ∈ F, ∀ e ∈ G, t ≤ ulam_lcs n c e)
    (mass : n.descFactorial (n-S.card) < F.card + G.card) :
    ∃ L ⊆ S, t ≤ L.card ∧ Same a b L := by
  classical
  obtain ⟨f,g,rng,tg,far,inj,rev⟩ := shuffle room
  choose shift sh using fun c : Word n => arrange c b S f rng
  have send (c : Word n) : Sends S f c (shift c) := (sh c).2
  have inj' : Set.InjOn shift (F : Set (Word n)) := by
    intro x hx y hy eq
    have sx := send x
    rw [eq] at sx
    exact recover ((fa x hx).symm.trans (fa y hy)) sx (send y) inj
  have hit : ∃ c ∈ F, shift c ∈ G := by
    by_contra! miss
    have dis : Disjoint (F.image shift) G := by
      refine disjoint_left.mpr ?_
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact miss y hy
    have sub : F.image shift ∪ G ⊆ cylinder b (univ \ S) := by
      intro x hx
      apply mem_cylinder.mpr
      have ex : Same b x S := by
        rcases mem_union.mp hx with h|h
        · obtain ⟨y,_,rfl⟩ := mem_image.mp h
          exact (sh y).1
        exact gb x h
      simpa using ex.symm
    have le := card_le_card sub
    rw [card_union_of_disjoint dis,card_image_of_injOn inj',card_cylinder,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
    exact mass.not_ge le
  obtain ⟨c,hc,he⟩ := hit
  have cs := cross c hc _ he
  obtain ⟨D,sub,dc,same⟩ := deletion c (shift c) univ
  rw [dist_univ] at dc
  have big : t ≤ (univ \ D).card := by
    have bound : t ≤ n := by
      have lim : ulam_lcs n c (shift c) ≤ n := by
        apply Finset.sup_le
        intro U _
        simpa using card_le_univ U
      exact cs.trans lim
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
    omega
  have keep := gaps_only tg far rev (send c) big same
  exact ⟨_,keep,big,((fa c hc).mono keep).trans (same.trans ((gb _ he).mono keep).symm)⟩
