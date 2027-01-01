import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBlockSpread
import AFTD.Kb.Tcs.UlamBlockSelection
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamCommonOrderCore

/-!
# ulam_separate_blocks

Topic: combinatorics   Node: 78952b3fd816

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Control of exterior matches for the proposed general local theorem, Section 3 of the OP-4544 argument. The parameters permit L a sufficiently large multiple of N/w, the number of extra fixed letters and log n, when L log n is small compared with w and N.

Two nonempty families each fix an order on a support and coincide on Q, missing at most L support letters apiece. Let X consist of N letters outside both supports. Both families have extension parameter w and fill at least 2^(−L) of their respective cylinders. Under the displayed finite block-size, spread and factorial conditions, even after removing up to one quarter from each family we can choose one row on each side so that every common subsequence uses at most half as many letters from X as it omits from Q.
-/

namespace UCells
open UBound Finset
open scoped Classical
def Fiber {n : ℕ} (A Q X : Pool n) (L : ℕ) (a c : Word n) : Prop :=
  Same a c A ∧ ∀ x ∈ X, block Q L a x = block Q L c x

def Long {n : ℕ} (Q X : Pool n) (L k : ℕ) (a b : Word n) : Prop :=
  ∃ i ≤ Q.card, ∃ T ⊆ X.filter (fun x => block Q L a x = i), T.card = k ∧ Same b a T
end UCells

namespace UCells
open UBound Finset
open scoped Classical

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

lemma order_count {n L : ℕ} (a b : Word n) (A Q X T : Pool n) (H : Fam n)
    (qa : Q ⊆ A) (dis : Disjoint A X) (tx : T ⊆ X)
    (eq : ∀ x ∈ T, ∀ y ∈ T, block Q L a x = block Q L a y)
    (fix : ∀ c ∈ H, Fiber A Q X L a c) (co : ∀ c ∈ H, Same b c T) :
    T.card.factorial * H.card ≤ (univ.filter fun c : Word n => Fiber A Q X L a c).card := by
  classical
  let enc : Equiv.Perm ↥T × ↥H → Word n :=
    fun u => (u.2.val.symm * Equiv.Perm.ofSubtype u.1).symm
  have inj : Function.Injective enc := by
    rintro ⟨e, p⟩ ⟨f, q⟩ h
    have same : p.val.symm * Equiv.Perm.ofSubtype e = q.val.symm * Equiv.Perm.ofSubtype f :=
      congrArg Equiv.symm h
    have ef : e = f := by
      have agree := (co p.val p.property).symm.trans (co q.val q.property)
      refine relabel_recover agree e f ?_
      intro i
      have hi := congrArg (fun w : Word n => w i.val) same
      change p.val.symm (Equiv.Perm.ofSubtype e i.val) =
        q.val.symm (Equiv.Perm.ofSubtype f i.val) at hi
      rwa [Equiv.Perm.ofSubtype_apply_coe e i, Equiv.Perm.ofSubtype_apply_coe f i] at hi
    subst f
    have hpq : p.val.symm = q.val.symm := mul_right_cancel same
    have pq : p = q := Subtype.ext (congrArg Equiv.symm hpq)
    subst q
    rfl
  let C := univ.filter fun c : Word n => Fiber A Q X L a c
  have into (u : Equiv.Perm ↥T × ↥H) : enc u ∈ C := by
    have origin := fix u.2.val u.2.property
    have moved (x : Fin n) : pos (enc u) x = pos u.2.val (Equiv.Perm.ofSubtype u.1 x) :=
      rfl
    have fixed (x : Fin n) (hx : x ∈ A) : pos (enc u) x = pos u.2.val x := by
      have xt : x ∉ T := fun h => disjoint_left.mp dis hx (tx h)
      rw [moved x, Equiv.Perm.ofSubtype_apply_of_not_mem u.1 xt]
    -- Only the queried label moves, since all Q-labels belong to A.
    have slot (x : Fin n) :
        block Q L (enc u) x = block Q L u.2.val (Equiv.Perm.ofSubtype u.1 x) := by
      unfold block rk
      apply congrArg (fun k : ℕ => k / L)
      apply congrArg Finset.card
      apply filter_congr
      intro y hy
      rw [fixed y (qa hy), moved x]
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro x hx y hy
      rw [fixed x hx, fixed y hy]
      exact origin.1 x hx y hy
    intro x hx
    rw [slot x]
    by_cases xt : x ∈ T
    · let i : ↥T := ⟨x, xt⟩
      have label : Equiv.Perm.ofSubtype u.1 x = (u.1 i).val :=
        Equiv.Perm.ofSubtype_apply_coe u.1 i
      rw [label]
      exact (eq x xt _ (u.1 i).property).trans (origin.2 _ (tx (u.1 i).property))
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem u.1 xt]
    exact origin.2 x hx
  let pack : Equiv.Perm ↥T × ↥H → ↥C := fun u => ⟨enc u, into u⟩
  have pi : Function.Injective pack := fun _ _ h => inj (congrArg Subtype.val h)
  have cap := Fintype.card_le_of_injective pack pi
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_coe, C] using cap

end UCells

namespace UCells
open UBound Finset
open scoped Classical

lemma align {n L k m : ℕ} (a b : Word n) (A Q X : Pool n) (H : Fam n)
    (qa : Q ⊆ A) (dis : Disjoint A X)
    (cap : ∀ i : ℕ, (X.filter fun x => block Q L a x = i).card ≤ m)
    (fix : ∀ c ∈ H, Fiber A Q X L a c) (bad : ∀ c ∈ H, Long Q X L k c b) :
    k.factorial * H.card ≤ (Q.card+1)*m.choose k *
      (univ.filter fun c : Word n => Fiber A Q X L a c).card := by
  classical
  let U := univ.filter fun c : Word n => Fiber A Q X L a c
  let S (i : ℕ) := X.filter fun x => block Q L a x = i
  let P (i : ℕ) := (S i).powersetCard k
  let B (T : Pool n) := H.filter fun c => Same b c T
  have each (i : ℕ) (T : Pool n) (ht : T ∈ P i) :
      k.factorial * (B T).card ≤ U.card := by
    obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
    have same : ∀ x ∈ T, ∀ y ∈ T, block Q L a x = block Q L a y :=
      fun x hx y hy => (mem_filter.mp (ts hx)).2.trans (mem_filter.mp (ts hy)).2.symm
    have bound := order_count a b A Q X T (B T) qa dis (ts.trans (filter_subset _ _))
      same (fun c hc => fix c (mem_filter.mp hc).1) (fun c hc => (mem_filter.mp hc).2)
    rw [tc] at bound
    exact bound
  let D (i : ℕ) := (P i).biUnion B
  have cost (i : ℕ) : k.factorial * (D i).card ≤ m.choose k * U.card := by
    have cnt : (P i).card ≤ m.choose k := by
      unfold P
      rw [card_powersetCard]
      exact Nat.choose_le_choose k (cap i)
    calc
      _ ≤ k.factorial * ∑ T ∈ P i, (B T).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ T ∈ P i, k.factorial * (B T).card := mul_sum _ _ _
      _ ≤ ∑ _T ∈ P i, U.card := sum_le_sum (each i)
      _ = (P i).card * U.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ cnt
  have sub : H ⊆ (range (Q.card+1)).biUnion D := by
    intro c hc
    obtain ⟨i,hi,T,tx,tc,co⟩ := bad c hc
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨T,mem_powersetCard.mpr ⟨?_,tc⟩,mem_filter.mpr ⟨hc,co⟩⟩⟩
    intro x hx
    obtain ⟨xu,eq⟩ := mem_filter.mp (tx hx)
    exact mem_filter.mpr ⟨xu,((fix c hc).2 x xu).trans eq⟩
  calc
    _ ≤ k.factorial * ∑ i ∈ range (Q.card+1), (D i).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ i ∈ range (Q.card+1), k.factorial * (D i).card := mul_sum _ _ _
    _ ≤ ∑ _i ∈ range (Q.card+1), m.choose k * U.card := sum_le_sum fun i _ => cost i
    _ = _ := by simp [U,mul_assoc]
end UCells

namespace UCells
open Finset UBound USlice
open scoped Classical

lemma flexible {n L k m : ℕ} (A Q X : Pool n) (G H : Fam n) (hg : H ⊆ G)
    (qa : Q ⊆ A) (dis : Disjoint A X) (gn : G.Nonempty) (fix : Uniform G A)
    (den : n.descFactorial (n-A.card) ≤ 2^L * G.card)
    (cap : ∀ a ∈ H, ∀ i : ℕ, (X.filter fun x => block Q L a x = i).card ≤ m)
    (price : 8*(Q.card+1)*m.choose k*2^L ≤ k.factorial) :
    ∃ K ⊆ H, 8*H.card ≤ 8*K.card + G.card ∧
      ∀ a ∈ K, ∀ b : Word n, ∃ c ∈ H, Fiber A Q X L a c ∧ ¬Long Q X L k c b := by
  classical
  obtain ⟨u,hu⟩ := gn
  let key (a : Word n) (x : Fin n) := if x ∈ X then block Q L a x else 0
  let D := H.filter fun a => ∃ b : Word n, ∀ c ∈ H, Fiber A Q X L a c → Long Q X L k c b
  let C := cylinder u (univ \ A)
  let S := D.image key
  have each (y) (hy : y ∈ S) :
      k.factorial * (D.filter fun c => key c = y).card ≤
        (Q.card+1)*m.choose k * (C.filter fun c => key c = y).card := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨ah,b,avoid⟩ := mem_filter.mp ha
    let Y := D.filter fun c => key c = key a
    have yh : Y ⊆ H := (filter_subset _ _).trans (filter_subset _ _)
    have cov (c : Word n) (hc : c ∈ Y) : Fiber A Q X L a c := by
      refine ⟨fix a (hg ah) c (hg (yh hc)),?_⟩
      intro x hx
      simpa only [key,if_pos hx] using congrFun (mem_filter.mp hc).2.symm x
    have many := align a b A Q X Y qa dis (cap a ah) cov
      (fun c hc => avoid c (yh hc) (cov c hc))
    refine many.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro c hc
    have co := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_cylinder.mpr ?_,?_⟩
    · rw [show (univ \ (univ \ A) : Pool n) = A by ext x; simp]
      exact co.1.symm.trans (fix a (hg ah) u hu)
    funext x
    by_cases hx : x ∈ X
    · simpa only [key,if_pos hx] using (co.2 x hx).symm
    simp [key,hx]
  have tot : k.factorial * D.card ≤ (Q.card+1)*m.choose k * C.card := by
    have cnt := sum_le_sum each
    rw [← mul_sum,← mul_sum,sum_card_fiberwise_eq_card_filter,
      sum_card_fiberwise_eq_card_filter] at cnt
    have eq : D.filter (fun c => key c ∈ S) = D :=
      filter_true_of_mem (fun _ h => mem_image_of_mem _ h)
    rw [eq] at cnt
    exact cnt.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))
  have csize : C.card ≤ 2^L * G.card := by
    unfold C
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact den
  have small : 8*D.card ≤ G.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
    calc
      _ = 8*(k.factorial * D.card) := mul_left_comm _ _ _
      _ ≤ 8*((Q.card+1)*m.choose k * (2^L*G.card)) :=
        Nat.mul_le_mul_left _ (tot.trans (Nat.mul_le_mul_left _ csize))
      _ = 8*(Q.card+1)*m.choose k*2^L*G.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ price
  have h1 := card_sdiff_add_card_inter H D
  have h2 := card_le_card (show H ∩ D ⊆ D from inter_subset_right)
  refine ⟨H \ D,sdiff_subset,by omega,?_⟩
  intro a ha b
  by_contra! bad
  exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,b,bad⟩)
end UCells

namespace UCells
open Finset UBound
open scoped Classical

private lemma apart_rank {i j L : ℕ} (lp : 0 < L) (sep : i/L + 1 < j/L) :
    i + L ≤ j := by
  have hi : i < (i/L+1)*L :=
    (Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have lo : (i/L+1+1)*L ≤ j :=
    (Nat.le_div_iff_mul_le lp).mp (by omega)
  rw [add_mul (i/L+1) 1, one_mul] at lo
  omega

lemma apart {n L r : ℕ} (Q X : Pool n) (F G : Fam n) (lp : 0 < L)
    (room : X.card < 2^r) (ne : F.Nonempty) (gn : G.Nonempty)
    (sx : ∀ T ⊆ X, ∀ f : Fin n → ℕ, (512*r)^T.card *
      (F.filter fun c => ∀ x ∈ T, block Q L c x = f x).card ≤ F.card)
    (sy : ∀ T ⊆ X, ∀ f : Fin n → ℕ, (512*r)^T.card *
      (G.filter fun c => ∀ x ∈ T, block Q L c x = f x).card ≤ G.card) :
    ∃ c ∈ F, ∃ e ∈ G, ∀ x ∈ X,
      ∀ a : Word n, block Q L c x = block Q L a x →
        rk a Q x + L ≤ rk e Q x ∨ rk e Q x + L ≤ rk a Q x := by
  have qn : Q.card ≤ n := by simpa using card_le_univ Q
  have bound (c : Word n) (x : Fin n) : block Q L c x < n+1 := by
    unfold block
    exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans ((UPacket.rk_bound c Q x).trans qn))
  let code (c : Word n) (x : Fin n) : Fin n × Fin (n+2) :=
    (x, ⟨block Q L c x, (bound c x).trans (Nat.lt_succ_self _)⟩)
  let sites (c : Word n) := X.image (code c)
  have size (c : Word n) : (sites c).card < 2^r := card_image_le.trans_lt room
  have transfer (H : Fam n)
      (sp : ∀ T ⊆ X, ∀ f : Fin n → ℕ, (512*r)^T.card *
        (H.filter fun c => ∀ x ∈ T, block Q L c x = f x).card ≤ H.card)
      (T : Finset (Fin n × Fin (n+2))) :
      (512*r)^T.card * (H.filter fun c => T ⊆ sites c).card ≤ H.card := by
    let C := H.filter fun c => T ⊆ sites c
    change (512*r)^T.card * C.card ≤ H.card
    by_cases cn : C.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp cn]
    obtain ⟨a, ha⟩ := cn
    have pull (c : Word n) (hc : c ∈ C) (v) (hv : v ∈ T) :
        v.1 ∈ X ∧ code c v.1 = v := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ((mem_filter.mp hc).2 hv)
      exact ⟨hx, rfl⟩
    let U := T.image Prod.fst
    have sub : U ⊆ X := image_subset_iff.mpr fun v hv => (pull a ha v hv).1
    have count : U.card = T.card := by
      unfold U
      apply card_image_of_injOn
      intro u hu v hv eq
      exact (pull a ha u hu).2.symm.trans
        ((congrArg (code a) eq).trans (pull a ha v hv).2)
    have fit : C ⊆ H.filter fun c => ∀ x ∈ U, block Q L c x = block Q L a x := by
      intro c hc
      refine mem_filter.mpr ⟨(mem_filter.mp hc).1, ?_⟩
      intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact congrArg (fun z : Fin n × Fin (n+2) => z.2.val)
        ((pull c hc v hv).2.trans (pull a ha v hv).2.symm)
    rw [← count]
    exact (Nat.mul_le_mul_left _ (card_le_card fit)).trans (sp U sub (block Q L a))
  let p : Equiv.Perm (Fin n × Fin (n+2)) :=
    Equiv.prodCongr (Equiv.refl (Fin n)) (finRotate (n+2))
  have nextBlock (c e : Word n) (x : Fin n)
      (eq : block Q L c x + 1 = block Q L e x) : p (code c x) = code e x := by
    exact Prod.ext rfl ((finRotate_of_lt (bound c x)).trans (Fin.ext eq))
  obtain ⟨c, hc, e, he, away⟩ := ulam_block_selection (r := r) p p.symm F G sites sites ne gn
    (fun c _ => size c) (fun e _ => size e) (transfer F sx) (transfer G sy)
  refine ⟨c, hc, e, he, ?_⟩
  intro x hx
  obtain ⟨same, forward, back⟩ := away (code c x) (mem_image_of_mem (code c) hx)
  have hit : code e x ∈ sites e := mem_image_of_mem _ hx
  have a : block Q L c x ≠ block Q L e x := by
    intro eq
    have h : code c x = code e x := Prod.ext rfl (Fin.ext eq)
    exact same (h.symm ▸ hit)
  have b : block Q L c x + 1 ≠ block Q L e x := by
    intro eq
    apply forward
    rw [nextBlock c e x eq]
    exact hit
  have d : block Q L e x + 1 ≠ block Q L c x := by
    intro eq
    apply back
    rw [← nextBlock e c x eq, Equiv.symm_apply_apply]
    exact hit
  have gap : block Q L c x + 1 < block Q L e x ∨ block Q L e x + 1 < block Q L c x := by
    omega
  intro a h
  rw [h] at gap
  unfold block at gap
  exact gap.imp (fun h => apart_rank lp h) (fun h => apart_rank lp h)

end UCells

namespace UCells
open UBound Finset
open scoped Classical

private lemma segment_ranks {n : ℕ} (c : Word n) (Q : Pool n) :
    Q.image (rk c Q) = range Q.card := by
  have inj : Set.InjOn (rk c Q) (Q : Set (Fin n)) := by
    intro x hx y hy eq
    rcases lt_trichotomy (pos c x) (pos c y) with lt|e|gt
    · exact (((rk_lt (a := c) hx hy).mpr lt).ne eq).elim
    · exact pos_inj c e
    exact (((rk_lt (a := c) hy hx).mpr gt).ne eq.symm).elim
  apply eq_of_subset_of_card_le
  · refine image_subset_iff.mpr fun x hx => mem_range.mpr ?_
    have sub := filter_subset (fun z => pos c z < pos c x) Q
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x,hx,by simp⟩)
  rw [card_range,card_image_of_injOn inj]

private lemma segment_div {a b L : ℕ} (lp : 0 < L) (le : a ≤ b+L) :
    a/L ≤ b/L+1 := by
  have lt : b < (b/L+1)*L := (Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have gt : a < (b/L+1+1)*L := by rw [add_mul (b/L+1) 1,one_mul]; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul lp).mpr gt)

private def adjacent_blocks {n : ℕ} (Q : Pool n) (L : ℕ) (c : Word n)
    (x y : Fin n) : Prop :=
  block Q L c x ≤ block Q L c y + 1 ∧ block Q L c y ≤ block Q L c x + 1

-- A retained letter y of Q must be on the same side of x in both orders.
-- Thus the first L ranks crossed by x all belong to omitted letters.
private lemma segment_lower {n L : ℕ} (Q M : Pool n) (c e : Word n)
    (lp : 0 < L) (same : Same c e Q) (co : Same c e M)
    (x : Fin n) (xm : x ∈ M)
    (far : rk c Q x + L ≤ rk e Q x ∨ rk e Q x + L ≤ rk c Q x) :
    L ≤ ((Q \ M).filter (adjacent_blocks Q L c x)).card := by
  have keep (y : Fin n) (yq : y ∈ Q) (ym : y ∈ M) :
      rk c Q y < rk c Q x ↔ rk c Q y < rk e Q x := by
    have eq : rk c Q y = rk e Q y := by
      unfold rk
      apply congrArg Finset.card
      exact filter_congr fun z hz => same z hz y yq
    constructor
    · intro lt
      rw [eq]
      exact UPacket.rk_strict yq ((co y ym x xm).mp (UPacket.pos_of_rk lt))
    · intro lt
      rw [eq] at lt
      exact UPacket.rk_strict yq ((co y ym x xm).mpr (UPacket.pos_of_rk lt))
  let j := if rk c Q x ≤ rk e Q x then rk c Q x else rk c Q x - L
  have interval (i : ℕ) (hi : i ∈ Ico j (j+L)) :
      i < Q.card ∧ rk c Q x ≤ i+L ∧ i ≤ rk c Q x+L ∧
      ¬ (i < rk c Q x ↔ i < rk e Q x) := by
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    have bc := UPacket.rk_bound c Q x
    have be := UPacket.rk_bound e Q x
    unfold j at lo up
    split_ifs at lo up <;> omega
  have sub : Ico j (j+L) ⊆
      ((Q \ M).filter (adjacent_blocks Q L c x)).image (rk c Q) := by
    intro i hi
    obtain ⟨lt,left,right,bad⟩ := interval i hi
    have mem : i ∈ Q.image (rk c Q) := by rw [segment_ranks]; exact mem_range.mpr lt
    obtain ⟨y,yq,rfl⟩ := mem_image.mp mem
    have ym : y ∉ M := fun h => bad (keep y yq h)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨yq,ym⟩,
      segment_div lp left,segment_div lp right⟩,rfl⟩
  have sz : (Ico j (j+L)).card = L := by simp
  exact sz.ge.trans ((card_le_card sub).trans card_image_le)

private lemma segment_upper {n L k : ℕ} (Q P : Pool n) (c : Word n)
    (few : ∀ i : ℕ, (P.filter fun x => block Q L c x = i).card ≤ k) (y : Fin n) :
    (P.filter fun x => adjacent_blocks Q L c x y).card ≤ 3*k := by
  let I := Icc (block Q L c y - 1) (block Q L c y + 1)
  let Z (i : ℕ) := P.filter fun x => block Q L c x = i
  have small : I.card ≤ 3 := by unfold I; rw [Nat.card_Icc]; omega
  have sub : (P.filter fun x => adjacent_blocks Q L c x y) ⊆ I.biUnion Z := by
    intro x hx
    obtain ⟨xp,close⟩ := mem_filter.mp hx
    unfold adjacent_blocks at close
    exact mem_biUnion.mpr ⟨block Q L c x,mem_Icc.mpr (by omega),mem_filter.mpr ⟨xp,rfl⟩⟩
  calc
    _ ≤ (I.biUnion Z).card := card_le_card sub
    _ ≤ ∑ i ∈ I, (Z i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, k := sum_le_sum fun i _ => few i
    _ = I.card*k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ small

lemma segments {n L k : ℕ} (Q X M : Pool n) (c e : Word n)
    (lp : 0 < L) (kl : 6*k ≤ L) (same : Same c e Q) (co : Same c e M)
    (far : ∀ x ∈ X, rk c Q x + L ≤ rk e Q x ∨ rk e Q x + L ≤ rk c Q x)
    (few : ∀ i : ℕ, ((M ∩ X).filter fun x => block Q L c x = i).card ≤ k) :
    2*(M ∩ X).card ≤ (Q \ M).card := by
  have total : (M ∩ X).card*L ≤ (Q \ M).card*(3*k) := by
    calc
      _ = ∑ _x ∈ M ∩ X, L := by simp
      _ ≤ ∑ x ∈ M ∩ X, ((Q \ M).filter (adjacent_blocks Q L c x)).card :=
        sum_le_sum fun x hx =>
          segment_lower Q M c e lp same co x (mem_inter.mp hx).1 (far x (mem_inter.mp hx).2)
      _ = ∑ y ∈ Q \ M, ((M ∩ X).filter fun x => adjacent_blocks Q L c x y).card := by
        simp only [card_filter]
        exact sum_comm
      _ ≤ ∑ _y ∈ Q \ M, 3*k :=
        sum_le_sum fun y _ => segment_upper Q (M ∩ X) c few y
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_right _ lp
  calc
    2*(M ∩ X).card*L = 2*((M ∩ X).card*L) := by ring
    _ ≤ 2*((Q \ M).card*(3*k)) := Nat.mul_le_mul_left _ total
    _ = (Q \ M).card*(6*k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ kl

end UCells

open UCells Finset USlice UBound

theorem ulam_separate_blocks {n L w m r k : ℕ}
    (A B Q X : Pool n) (F G D E : Fam n) (fn : F.Nonempty) (gn : G.Nonempty)
    (dfc : 4*D.card ≤ F.card) (egc : 4*E.card ≤ G.card)
    (qa : Q ⊆ A) (aq : A.card ≤ Q.card + L) (ax : Disjoint A X)
    (qb : Q ⊆ B) (bq : B.card ≤ Q.card + L) (bx : Disjoint B X)
    (lp : 0 < L) (wp : 0 < w) (ml : 2*L ≤ m) (room : 12*X.card*L ≤ m*w)
    (log : 8*(Q.card+1) ≤ 2^L) (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r) ≤ X.card)
    (width : X.card < 2^r) (kl : 6*k ≤ L)
    (price : 8*(Q.card+1)*m.choose k*2^L ≤ k.factorial)
    (fa : Uniform F A) (sf : Spread F A w) (fd : n.descFactorial (n-A.card) ≤ 2^L * F.card)
    (gb : Uniform G B) (sg : Spread G B w) (gd : n.descFactorial (n-B.card) ≤ 2^L * G.card)
    (cross : ∀ a ∈ F, ∀ b ∈ G, Same a b Q) :
    ∃ c ∈ F \ D, ∃ e ∈ G \ E, ∀ M : Pool n, Same c e M → 2*(M ∩ X).card ≤ (Q \ M).card := by
  classical
  obtain ⟨H,hf,hd,hc,hsp⟩ := ulam_block_spread A Q X F qa aq ax lp wp ml room log sm lg fa sf fd
  obtain ⟨Y,yg,yd,_,ysp⟩ := ulam_block_spread B Q X G qb bq bx lp wp ml room log sm lg gb sg gd
  have sub : H \ D ⊆ H := sdiff_subset
  obtain ⟨K,kh,kd,go⟩ := flexible A Q X F (H \ D) (sub.trans hf) qa ax fn fa fd
    (fun c h => hc c (sub h)) price
  have fpos := card_pos.mpr fn
  have gpos := card_pos.mpr gn
  have d1 := card_sdiff_add_card_inter H D
  have d2 := card_le_card (show H ∩ D ⊆ D from inter_subset_right)
  have e1 := card_sdiff_add_card_inter Y E
  have e2 := card_le_card (show Y ∩ E ⊆ E from inter_subset_right)
  have kbig : F.card ≤ 2*K.card := by omega
  have ybig : G.card ≤ 2*(Y \ E).card := by omega
  obtain ⟨a,ha,e,he,far⟩ := apart Q X K (Y \ E) lp width
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (hsp _ (kh.trans sub) kbig) (ysp _ sdiff_subset ybig)
  obtain ⟨c,ch,ac,miss⟩ := go a ha e
  have cf := hf (sub ch)
  have ge := yg (mem_sdiff.mp he).1
  refine ⟨c,mem_sdiff.mpr ⟨cf,(mem_sdiff.mp ch).2⟩,e,mem_sdiff.mpr ⟨ge,(mem_sdiff.mp he).2⟩,?_⟩
  intro M co
  apply segments Q X M c e lp kl (cross c cf e ge) co (fun x hx => far x hx c (ac.2 x hx))
  intro i
  by_contra! many
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt many)
  have hi : i ≤ Q.card := by
    rw [← (mem_filter.mp hx).2]
    exact (Nat.div_le_self _ _).trans (UPacket.rk_bound _ _ _)
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq many.le
  refine miss ⟨i,hi,T,?_,tc,co.symm.mono (ts.trans ((filter_subset _ _).trans inter_subset_left))⟩
  exact fun y hy => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp (ts hy)).1).2,
    (mem_filter.mp (ts hy)).2⟩
