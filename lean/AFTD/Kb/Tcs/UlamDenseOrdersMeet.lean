import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamShortOrdersMeet
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_dense_orders_meet

Topic: combinatorics   Node: 6786a68982ec

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Partial-cylinder version of ulam_short_orders_meet in the OP-4544 campaign.

Two families fix orders on possibly different sets of at most t+k labels. Suppose each has more than three quarters of its extensions and all cross pairs have a t-match. For t≥256(k+256)² the prescribed orders have a t-match on the intersection.
-/

namespace UPacket
open Finset UBound

lemma outer_pair {n t : ℕ} (S : Pool n) (a b : Word n) (F G : Fam n)
    (fa : ∀ c ∈ F, Same a c S) (gb : ∀ c ∈ G, Same b c S)
    (cross : ∀ c ∈ F, ∀ e ∈ G, t ≤ ulam_lcs n c e)
    (mass : n.descFactorial (n-S.card) < F.card + G.card) :
    ∃ L ⊆ S, t ≤ L.card+1 ∧ Same a b L := by
  classical
  let f (i : ℕ) := S.card - i
  have rng : ∀ i ≤ S.card, f i ≤ S.card := fun _ _ => Nat.sub_le _ _
  have inj : ∀ i ≤ S.card, ∀ j ≤ S.card, f i = f j → i = j := by
    intro i hi j hj e
    unfold f at e
    omega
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
      have comp : (univ : Pool n) \ (univ \ S) = S := by
        ext z
        simp
      rw [comp]
      exact ex.symm
    have le := card_le_card sub
    rw [card_union_of_disjoint dis,card_image_of_injOn inj',card_cylinder,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
    exact mass.not_ge le
  obtain ⟨c,hc,he⟩ := hit
  have cs := cross c hc (shift c) he
  obtain ⟨D,sub,dc,same⟩ := deletion c (shift c) univ
  rw [dist_univ] at dc
  let T : Pool n := univ \ D
  have big : t ≤ T.card := by
    have lim : ulam_lcs n c (shift c) ≤ n := by
      unfold ulam_lcs
      apply Finset.sup_le
      intro U _
      simpa using card_le_univ U
    unfold T
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
    omega
  -- The gap order and each order within a gap are both reversed.
  have step {x y : Fin n} (hx : x ∈ T \ S) (hy : y ∈ T \ S)
      (lt : pos c x < pos c y) : False := by
    obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
    obtain ⟨yt,ys⟩ := mem_sdiff.mp hy
    have ord := (same x xt y yt).mp lt
    rcases (rk_mono (S := S) lt.le).eq_or_lt with e|h
    · exact ord.asymm ((send c).2 x xs y ys e lt)
    have rev : rk (shift c) S y < rk (shift c) S x := by
      rw [(send c).1 y ys, (send c).1 x xs]
      unfold f
      have bound := rk_bound c S y
      omega
    exact ord.asymm (pos_of_rk rev)
  have small : (T \ S).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    rcases lt_trichotomy (pos c x) (pos c y) with lt|e|lt
    · exact (step hx hy lt).elim
    · exact pos_inj c e
    exact (step hy hx lt).elim
  have total := card_sdiff_add_card_inter T S
  have keep : T ∩ S ⊆ S := inter_subset_right
  have meet : Same c (shift c) (T ∩ S) := same.mono inter_subset_left
  refine ⟨T ∩ S, keep, by omega, ?_⟩
  exact ((fa c hc).mono keep).trans (meet.trans ((gb _ he).mono keep).symm)

end UPacket

namespace UPacket
open UBound Finset

-- Fixing a single insertion rank cuts the cylinder by a factor of |A| + 1.
private lemma trim_slice {n : ℕ} (a : Word n) (A : Pool n) (x : Fin n) (xa : x ∉ A)
    (H : Fam n) (ne : H.Nonempty) (pure : ∀ c ∈ H, Same a c A)
    (r : ℕ) (fixed : ∀ c ∈ H, rk c A x = r) :
    (A.card + 1) * H.card ≤ n.descFactorial (n - A.card) := by
  classical
  obtain ⟨p, hp⟩ := ne
  have same (c : Word n) (hc : c ∈ H) : Same c p (insert x A) := by
    have co := (pure c hc).symm.trans (pure p hp)
    refine fillRank c p (insert x A) {x} (co.mono ?_) ?_
    · intro z hz
      obtain ⟨hz₁, hz₂⟩ := mem_sdiff.mp hz
      exact (mem_insert.mp hz₁).resolve_left fun e => hz₂ (mem_singleton.mpr e)
    intro z hz
    have zx := mem_singleton.mp (mem_inter.mp hz).2
    subst z
    simpa [rk, filter_insert] using (fixed c hc).trans (fixed p hp).symm
  have sub : H ⊆ cylinder p (univ \ insert x A) := by
    intro c hc
    exact mem_cylinder.mpr (by simpa using same c hc)
  have bound := card_le_card sub
  rw [card_cylinder, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_insert_of_notMem xa] at bound
  have room : A.card + 1 ≤ n := by
    simpa [card_insert_of_notMem xa] using card_le_card (subset_univ (insert x A))
  calc
    _ ≤ (A.card + 1) * n.descFactorial (n - (A.card + 1)) := Nat.mul_le_mul_left _ bound
    _ = n.descFactorial (n - (A.card + 1) + 1) := by
      rw [Nat.descFactorial_succ, show n - (n - (A.card + 1)) = A.card + 1 by omega]
    _ = _ := by rw [show n - (A.card + 1) + 1 = n - A.card by omega]

lemma trim {n t J : ℕ} (a b : Word n) (W A E : Pool n) (F : Fam n)
    (wa : W ⊆ A) (wt : W.card = t) (cb : A.card ≤ t + J) (ec : E.card ≤ J)
    (dis : ∀ x ∈ E, x ∉ A) (cap : 4*J*(6*J+1) ≤ t+1)
    (pure : ∀ c ∈ F, Same a c A)
    (mass : 3*n.descFactorial (n-A.card) < 4*F.card) :
    ∃ G ⊆ F, n.descFactorial (n-A.card) < 2*G.card ∧
      ∀ c ∈ G, ∀ x ∈ E, rk b W x + 2*J < rk c W x ∨ rk c W x + 2*J < rk b W x := by
  classical
  let O (x : Fin n) := Icc (rk b W x - 3*J) (rk b W x + 3*J)
  let B (x : Fin n) := F.filter fun c => rk c A x ∈ O x
  have each (x : Fin n) (hx : x ∈ E) :
      (A.card+1) * (B x).card ≤ (6*J+1) * n.descFactorial (n-A.card) := by
    by_cases ne : (B x).Nonempty
    · have few : (O x).card ≤ 6*J+1 := by unfold O; rw [Nat.card_Icc]; omega
      obtain ⟨r, _, H, sub, hn, big, fixed⟩ := UBound.pin (B x) ne
        (fun c => rk c A x) (O x) (fun c hc => (mem_filter.mp hc).2) few
      have slice := trim_slice a A x (dis x hx) H hn
        (fun c hc => pure c (mem_filter.mp (sub hc)).1) r fixed
      calc
        _ ≤ (A.card+1) * ((6*J+1) * H.card) := Nat.mul_le_mul_left _ big
        _ = (6*J+1) * ((A.card+1) * H.card) := mul_left_comm _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ slice
    rw [not_nonempty_iff_eq_empty.mp ne, card_empty, mul_zero]
    exact Nat.zero_le _
  have loss : 4 * (E.biUnion B).card ≤ n.descFactorial (n-A.card) := by
    have enough : 4 * E.card * (6*J+1) ≤ A.card+1 := by
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 ec)).trans (cap.trans ?_)
      have := card_le_card wa
      omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos A.card)
    calc
      (A.card+1) * (4 * (E.biUnion B).card) = 4 * ((A.card+1) * (E.biUnion B).card) :=
        mul_left_comm _ _ _
      _ ≤ 4 * ((A.card+1) * ∑ x ∈ E, (B x).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
      _ = 4 * ∑ x ∈ E, (A.card+1) * (B x).card := by rw [mul_sum]
      _ ≤ 4 * ∑ _x ∈ E, (6*J+1) * n.descFactorial (n-A.card) :=
        Nat.mul_le_mul_left _ (sum_le_sum each)
      _ = 4 * E.card * (6*J+1) * n.descFactorial (n-A.card) := by
        simp only [sum_const, smul_eq_mul, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ enough
  refine ⟨F \ E.biUnion B, sdiff_subset, ?_, ?_⟩
  · have := le_card_sdiff (E.biUnion B) F
    omega
  intro c hc x hx
  obtain ⟨cf, avoid⟩ := mem_sdiff.mp hc
  by_contra! near
  apply avoid
  refine mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨cf, ?_⟩⟩
  obtain ⟨lo, hi⟩ := rank_delta c wa x
  change rk c A x ∈ Icc (rk b W x - 3*J) (rk b W x + 3*J)
  rw [mem_Icc]
  omega

end UPacket

namespace UPacket
open UBound Finset

private lemma pinup_insert {n : ℕ} (a b : Word n) (S : Pool n) (x : Fin n)
    (same : Same a b S) (eq : rk a S x = rk b S x) : Same a b (insert x S) := by
  refine fillRank a b (insert x S) {x} (same.mono ?_) ?_
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
    exact (mem_insert.mp hz₁).resolve_left fun e => hz₂ (mem_singleton.mpr e)
  intro z hz
  have zx := mem_singleton.mp (mem_inter.mp hz).2
  subst z
  simpa [rk,filter_insert] using eq

private lemma pinup_steps {n : ℕ} (Y : Pool n) (k : ℕ) (A : Pool n) (G : Fam n)
    (sub : A ⊆ Y) (gap : A.card+k = Y.card)
    (same : ∀ c ∈ G, ∀ e ∈ G, Same c e A)
    (mass : n.descFactorial (n-A.card) < 2*G.card) :
    ∃ c ∈ G, ∃ H ⊆ G, (∀ e ∈ H, Same c e Y) ∧ n.descFactorial (n-Y.card) < 2*H.card := by
  classical
  induction k generalizing A G with
  | zero =>
    have eq : A = Y := eq_of_subset_of_card_le sub (by omega)
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < G.card by omega)
    rw [eq] at same mass
    exact ⟨c,hc,G,Subset.rfl,same c hc,mass⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Y \ A).card by
      rw [card_sdiff_of_subset sub]
      omega)
    obtain ⟨xy,xa⟩ := mem_sdiff.mp hx
    have nextSub : insert x A ⊆ Y := insert_subset xy sub
    have nextGap : (insert x A).card+k = Y.card := by
      rw [card_insert_of_notMem xa]
      omega
    have gn : G.Nonempty := card_pos.mp (by omega)
    have inside (c : Word n) (_ : c ∈ G) : rk c A x ∈ range (A.card+1) := by
      have bound : rk c A x ≤ A.card := card_le_card (filter_subset _ _)
      exact mem_range.mpr (by omega)
    obtain ⟨_,_,L,lg,_,bd,val⟩ := pin G gn (fun c => rk c A x) _ inside
      (card_range (A.card+1)).le
    have nextSame (c : Word n) (hc : c ∈ L) (e : Word n) (he : e ∈ L) :
        Same c e (insert x A) :=
      pinup_insert c e A x (same c (lg hc) e (lg he)) ((val c hc).trans (val e he).symm)
    have factor : n.descFactorial (n-A.card) =
        (A.card+1)*n.descFactorial (n-(insert x A).card) := by
      have yn : Y.card ≤ n := by simpa using card_le_card (subset_univ Y)
      rw [card_insert_of_notMem xa,show n-A.card = n-(A.card+1)+1 by omega,
        Nat.descFactorial_succ,show n-(n-(A.card+1)) = A.card+1 by omega]
    have strict : (A.card+1)*n.descFactorial (n-(insert x A).card) <
        (A.card+1)*(2*L.card) := by
      calc
        (A.card+1)*n.descFactorial (n-(insert x A).card) = n.descFactorial (n-A.card) :=
          factor.symm
        _ < 2*G.card := mass
        _ ≤ 2*((A.card+1)*L.card) := Nat.mul_le_mul_left _ bd
        _ = (A.card+1)*(2*L.card) := by ring
    have nextMass := Nat.lt_of_mul_lt_mul_left strict
    obtain ⟨c,hc,H,hl,co,big⟩ := ih (insert x A) L nextSub nextGap nextSame nextMass
    exact ⟨c,lg hc,H,hl.trans lg,co,big⟩

lemma pinup {n : ℕ} (A Y : Pool n) (G : Fam n) (sub : A ⊆ Y)
    (same : ∀ c ∈ G, ∀ e ∈ G, Same c e A)
    (mass : n.descFactorial (n-A.card) < 2*G.card) :
    ∃ c ∈ G, ∃ H ⊆ G, (∀ e ∈ H, Same c e Y) ∧ n.descFactorial (n-Y.card) < 2*H.card := by
  exact pinup_steps Y (Y.card-A.card) A G sub (Nat.add_sub_of_le (card_le_card sub)) same mass

end UPacket

namespace UPacket
open UBound Finset

-- The maximal-increase argument of ulam_common_order_core recovers a permutation
-- of T from the relative order of its entries.
private lemma relabel_le {α : Type} [Fintype α] (r : α → ℕ) (e f : Equiv.Perm α)
    (ord : ∀ i j, r (e i) < r (e j) → r (f i) < r (f j)) (i : α) :
    r (f i) ≤ r (e i) := by
  classical
  by_contra! bad
  let L := univ.filter fun j => r (e j) < r (f j)
  have ne : L.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  obtain ⟨j,hj,mx⟩ := L.exists_max_image (fun x => r (e x)) ne
  let k := e.symm (f j)
  have ek : e k = f j := e.apply_symm_apply _
  have jk : r (e j) < r (e k) := by
    rw [ek]
    exact (mem_filter.mp hj).2
  have hk : k ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ek]
    exact ord j k jk
  exact jk.not_ge (mx k hk)

private lemma relabel_recover {n : ℕ} {p q : Word n} {T : Pool n} (same : Same p q T)
    (e f : Equiv.Perm ↥T)
    (eq : ∀ i : ↥T, p.symm (e i).val = q.symm (f i).val) : e = f := by
  let r (i : ↥T) := pos p i.val
  have ord (i j : ↥T) : r (e i) < r (e j) ↔ r (f i) < r (f j) := by
    dsimp only [r]
    rw [same _ (f i).property _ (f j).property]
    unfold pos
    rw [eq i,eq j]
  apply Equiv.ext
  intro i
  have he : r (e i) = r (f i) := le_antisymm
    (relabel_le r f e (fun j k => (ord j k).mpr) i)
    (relabel_le r e f (fun j k => (ord j k).mp) i)
  exact Subtype.ext (p.symm.injective (Fin.ext he))

lemma disjoint_order {n : ℕ} (a b : Word n) (A T : Pool n) (ht : Disjoint A T)
    (H : Fam n) (ha : ∀ c ∈ H, Same a c A) (hb : ∀ c ∈ H, Same b c T) :
    T.card.factorial * H.card ≤ n.descFactorial (n-A.card) := by
  classical
  let enc : Equiv.Perm ↥T × ↥H → Word n :=
    fun u => (u.2.val.symm * Equiv.Perm.ofSubtype u.1).symm
  have inj : Function.Injective enc := by
    rintro ⟨e,p⟩ ⟨f,q⟩ h
    have eq : p.val.symm * Equiv.Perm.ofSubtype e = q.val.symm * Equiv.Perm.ofSubtype f :=
      congrArg Equiv.symm h
    have ef : e = f := by
      have co := (hb p.val p.property).symm.trans (hb q.val q.property)
      refine relabel_recover co e f ?_
      intro i
      have hi := congrArg (fun w : Word n => w i.val) eq
      change p.val.symm (Equiv.Perm.ofSubtype e i.val) =
        q.val.symm (Equiv.Perm.ofSubtype f i.val) at hi
      rwa [Equiv.Perm.ofSubtype_apply_coe e i,Equiv.Perm.ofSubtype_apply_coe f i] at hi
    subst f
    have hpq : p.val.symm = q.val.symm := mul_right_cancel eq
    have pq : p = q := Subtype.ext (congrArg Equiv.symm hpq)
    subst q
    rfl
  let C := cylinder a (univ \ A)
  have into (u : Equiv.Perm ↥T × ↥H) : enc u ∈ C := by
    have fixed (x : Fin n) (hx : x ∈ A) : pos (enc u) x = pos u.2.val x := by
      have xt : x ∉ T := disjoint_left.mp ht hx
      change pos u.2.val (Equiv.Perm.ofSubtype u.1 x) = pos u.2.val x
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem u.1 xt]
    apply mem_cylinder.mpr
    rw [show (univ \ (univ \ A) : Pool n) = A by ext x; simp]
    intro x hx y hy
    rw [fixed x hx,fixed y hy]
    exact (ha u.2.val u.2.property x hx y hy).symm
  let pack : Equiv.Perm ↥T × ↥H → ↥C := fun u => ⟨enc u,into u⟩
  have pi : Function.Injective pack := fun _ _ h => inj (congrArg Subtype.val h)
  have cap := Fintype.card_le_of_injective pack pi
  simpa only [Fintype.card_prod,Fintype.card_perm,Fintype.card_coe,C,card_cylinder,
    card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin] using cap

end UPacket

namespace UPacket
open UBound Finset

-- Bound the two ranges of factors above 32 and above 64 separately.
private lemma sparse_factorial {r : ℕ} (hr : 128 ≤ r) :
    4 * 2^(4*r) ≤ r.factorial := by
  have low : 32^(64-32) ≤ Nat.factorial 64 := by
    calc
      _ = 1 * 32^(64-32) := (one_mul _).symm
      _ ≤ Nat.factorial 32 * 32^(64-32) := Nat.mul_le_mul_right _ (Nat.factorial_pos 32)
      _ ≤ _ := Nat.factorial_mul_pow_sub_le_factorial (by decide : 32 ≤ 64)
  calc
    4 * 2^(4*r) = 2^(2+4*r) := by rw [pow_add, show (2 : ℕ)^2 = 4 by decide]
    _ ≤ 2^(5*(64-32) + 6*(r-64)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 32^(64-32) * 64^(r-64) := by
      rw [pow_add, pow_mul, pow_mul, show (2 : ℕ)^5 = 32 by decide,
        show (2 : ℕ)^6 = 64 by decide]
    _ ≤ Nat.factorial 64 * 64^(r-64) := Nat.mul_le_mul_right _ low
    _ ≤ _ := Nat.factorial_mul_pow_sub_le_factorial (by omega : 64 ≤ r)

lemma sparse {n r : ℕ} (a b : Word n) (A E : Pool n) (ht : Disjoint A E)
    (ec : E.card ≤ 4*r) (hr : 128 ≤ r) (F : Fam n) (ha : ∀ c ∈ F, Same a c A)
    (mass : 3*n.descFactorial (n-A.card) < 4*F.card) :
    ∃ G ⊆ F, n.descFactorial (n-A.card) < 2*G.card ∧
      ∀ c ∈ G, ∀ L ⊆ E, Same b c L → L.card < r := by
  classical
  let P := E.powersetCard r
  let B (T : Pool n) := F.filter fun c => Same b c T
  have each (T : Pool n) (hT : T ∈ P) :
      r.factorial * (B T).card ≤ n.descFactorial (n-A.card) := by
    obtain ⟨te, tc⟩ := mem_powersetCard.mp hT
    have bound := disjoint_order a b A T (ht.mono_right te) (B T)
      (fun c hc => ha c (mem_filter.mp hc).1) (fun c hc => (mem_filter.mp hc).2)
    rwa [tc] at bound
  have cnt : 4 * P.card ≤ r.factorial := by
    have sub : P ⊆ E.powerset := fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    have small := card_le_card sub
    rw [card_powerset] at small
    exact (Nat.mul_le_mul_left 4 (small.trans (Nat.pow_le_pow_right (by decide) ec))).trans
      (sparse_factorial hr)
  have loss : 4 * (P.biUnion B).card ≤ n.descFactorial (n-A.card) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
    calc
      r.factorial * (4 * (P.biUnion B).card) = 4 * (r.factorial * (P.biUnion B).card) :=
        mul_left_comm _ _ _
      _ ≤ 4 * (r.factorial * ∑ T ∈ P, (B T).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
      _ = 4 * ∑ T ∈ P, r.factorial * (B T).card := by rw [mul_sum]
      _ ≤ 4 * ∑ _T ∈ P, n.descFactorial (n-A.card) := Nat.mul_le_mul_left _ (sum_le_sum each)
      _ = 4 * P.card * n.descFactorial (n-A.card) := by
        simp only [sum_const, smul_eq_mul, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ cnt
  refine ⟨F \ P.biUnion B, sdiff_subset, ?_, ?_⟩
  · have := le_card_sdiff (P.biUnion B) F
    omega
  intro c hc L le agree
  obtain ⟨cf, avoid⟩ := mem_sdiff.mp hc
  by_contra! large
  obtain ⟨T, tl, tc⟩ := exists_subset_card_eq large
  exact avoid (mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨tl.trans le, tc⟩,
    mem_filter.mpr ⟨cf, agree.mono tl⟩⟩)

end UPacket

namespace UPacket
open UBound Finset
variable {n t J : ℕ}

lemma refine_order (a : Word n) (A Y : Pool n) (G : Fam n) (sub : A ⊆ Y)
    (pure : ∀ c ∈ G, Same a c A)
    (mass : n.descFactorial (n-A.card) < 2*G.card) :
    ∃ c ∈ G, ∃ H ⊆ G, (∀ e ∈ H, Same c e Y) ∧ n.descFactorial (n-Y.card) < 2*H.card :=
  pinup A Y G sub (fun _ hc _ he => (pure _ hc).symm.trans (pure _ he)) mass

lemma overlap {k : ℕ} (a b : Word n) (A B : Pool n) (F G : Fam n)
    (ac : A.card ≤ t+k) (bc : B.card ≤ t+k)
    (fa : ∀ c ∈ F, Same a c A) (gb : ∀ c ∈ G, Same b c B)
    (cross : ∀ c ∈ F, ∀ e ∈ G, t ≤ ulam_lcs n c e)
    (mf : 3*n.descFactorial (n-A.card) < 4*F.card)
    (mg : 3*n.descFactorial (n-B.card) < 4*G.card) :
    t ≤ (A ∩ B).card + 2*(k+256) := by
  classical
  by_contra! miss
  let r := (t-(A ∩ B).card)/2
  have lr : 256 ≤ r := by unfold r; omega
  have total : (A ∩ B).card + 2*r ≤ t := by unfold r; omega
  have ct := card_sdiff_add_card_inter A B
  have ct' := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at ct'
  have small : (B \ A).card ≤ 4*r := by unfold r; omega
  have small' : (A \ B).card ≤ 4*r := by unfold r; omega
  obtain ⟨P,pf,mp,pureP⟩ := sparse a b A (B \ A) (by exact disjoint_left.mpr (fun _ hx hz => (mem_sdiff.mp hz).2 hx)) small (by omega) F fa mf
  obtain ⟨Q,qg,mq,pureQ⟩ := sparse b a B (A \ B) (by exact disjoint_left.mpr (fun _ hx hz => (mem_sdiff.mp hz).2 hx)) small' (by omega) G gb mg
  obtain ⟨c,hc,H,hp,ph,bh⟩ := refine_order a A (A ∪ B) P subset_union_left
    (fun z hz => fa z (pf hz)) mp
  obtain ⟨e,he,K,kq,pk,bk⟩ := refine_order b B (A ∪ B) Q subset_union_right
    (fun z hz => gb z (qg hz)) mq
  obtain ⟨L,sub,big,same⟩ := outer_pair (A ∪ B) c e H K ph pk
    (fun x hx y hy => cross x (pf (hp hx)) y (qg (kq hy))) (by omega)
  have left := pureP c hc (L ∩ (B \ A)) inter_subset_right
    (((gb e (qg he)).mono (inter_subset_right.trans sdiff_subset)).trans
      (same.symm.mono inter_subset_left))
  have right := pureQ e he (L ∩ (A \ B)) inter_subset_right
    (((fa c (pf hc)).mono (inter_subset_right.trans sdiff_subset)).trans
      (same.mono inter_subset_left))
  have splitL : L ⊆ (A ∩ B) ∪ (L ∩ (B \ A)) ∪ (L ∩ (A \ B)) := by
    intro x hx
    have := sub hx
    simp only [mem_union,mem_inter,mem_sdiff] at *
    tauto
  have bound := (card_le_card splitL).trans (card_union_le _ _)
  have extra := card_union_le (A ∩ B) (L ∩ (B \ A))
  omega
end UPacket

namespace UPacket
open UBound Finset

private lemma stay {n J : ℕ} (c e b : Word n) (W B A L : Pool n)
    (wb : W ⊆ B) (eb : Same b e B) (co : Same c e L) (few : W.card ≤ (L ∩ W).card + 2*J)
    (apart : ∀ x ∈ B \ A, rk b W x + 2*J < rk c W x ∨ rk c W x + 2*J < rk b W x) :
    ∀ x ∈ L, x ∈ B → x ∈ A := by
  intro x hx xb
  by_contra xa
  have jump := apart x (mem_sdiff.mpr ⟨xb,xa⟩)
  have eq : rk b W x = rk e W x := by
    unfold rk
    apply congrArg Finset.card
    exact filter_congr fun y hy => eb y (wb hy) x xb
  have hi := match_rank (S := W) co hx
  have lo := match_rank (S := W) co.symm hx
  omega

end UPacket
open Finset UBound UPacket

theorem ulam_dense_orders_meet {n t k : ℕ}
    (a b : Word n) (A B : Pool n) (F G : Fam n)
    (ac : A.card ≤ t+k) (bc : B.card ≤ t+k) (room : 256*(k+256)^2 ≤ t)
    (fa : ∀ c ∈ F, Same a c A) (gb : ∀ c ∈ G, Same b c B)
    (cross : ∀ c ∈ F, ∀ e ∈ G, t ≤ ulam_lcs n c e)
    (mf : 3*n.descFactorial (n-A.card) < 4*F.card)
    (mg : 3*n.descFactorial (n-B.card) < 4*G.card) :
    ∃ L ⊆ A ∩ B, t ≤ L.card ∧ Same a b L := by
  classical
  let W := A ∩ B
  let J := 3*(k+256)
  have wa : W ⊆ A := inter_subset_left
  have wb : W ⊆ B := inter_subset_right
  have large : t ≤ W.card + 2*(k+256) := overlap a b A B F G ac bc fa gb cross mf mg
  have ct := card_sdiff_add_card_inter A B
  have ct' := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at ct'
  change _ + W.card = _ at ct ct'
  have cap : 4*J*(6*J+1) ≤ W.card+1 := by unfold J; nlinarith
  obtain ⟨P,pf,mp,avoidP⟩ := trim a b W A (B \ A) F wa rfl
    (by unfold J; omega) (by unfold J; omega) (fun _ h => (mem_sdiff.mp h).2) cap fa mf
  obtain ⟨Q,qg,mq,avoidQ⟩ := trim b a W B (A \ B) G wb rfl
    (by unfold J; omega) (by unfold J; omega) (fun _ h => (mem_sdiff.mp h).2) cap gb mg
  obtain ⟨c,hc,H,hp,ph,bh⟩ := refine_order a A (A ∪ B) P subset_union_left
    (fun z hz => fa z (pf hz)) mp
  obtain ⟨e,he,K,kq,pk,bk⟩ := refine_order b B (A ∪ B) Q subset_union_right
    (fun z hz => gb z (qg hz)) mq
  have cab : (A ∪ B).card + W.card = A.card + B.card := card_union_add_card_inter A B
  have lw := card_le_card (show W ⊆ A ∪ B from wa.trans subset_union_left)
  have test : 4*((A ∪ B).card-t+7) ≤ (A ∪ B).card+1 := by
    have : 20*(k+256) ≤ t := by nlinarith
    omega
  obtain ⟨L,sub,big,same⟩ := ulam_packet_pair (A ∪ B) test c e H K ph pk
    (fun x hx y hy => cross x (pf (hp hx)) y (qg (kq hy))) (by omega)
  have few : W.card ≤ (L ∩ W).card + 2*J := by
    have tot := card_union_add_card_inter L W
    have lt := card_le_card (union_subset sub (wa.trans subset_union_left))
    unfold J
    omega
  have le := stay c e b W B A L wb (gb _ (qg he)) same few (avoidP _ hc)
  have ge := stay e c a W A B L wa (fa _ (pf hc)) same.symm few (avoidQ _ he)
  have both : L ⊆ W := by
    intro x hx
    rcases mem_union.mp (sub hx) with h|h
    · exact mem_inter.mpr ⟨h,ge x hx h⟩
    exact mem_inter.mpr ⟨le x hx h,h⟩
  exact ⟨L,both,big,((fa c (pf hc)).mono (both.trans wa)).trans
    (same.trans ((gb e (qg he)).mono (both.trans wb)).symm)⟩
