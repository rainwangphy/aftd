import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMixingCoupling
import AFTD.Kb.Tcs.UlamRankGrid
import AFTD.Kb.Tcs.UlamMaskedOrdersMeet
import AFTD.Kb.Tcs.UlamConditionedOrdersLoss
import AFTD.Kb.Tcs.UlamTwoSidedLoss
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamSpreadOrdersMeet
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDenseOrdersMeet

/-!
# ulam_grid_orders_loss

Topic: combinatorics   Node: d73e4089f97d

Provenance: helper lemma. IN-3847, OP-4544. Rank grid variant of Sections 3–6 of state/campaigns/ulam_anticode_conjecture/coupling.md. Partial resolution of arXiv:2403.02276 Conjecture 1 in the direction of arXiv:2612.40620 Section 6 Problem 2.

The fixed-order supports of two sufficiently large spread groups with cross agreement on t labels agree on at least t−10k common labels, under the rank bin and sparse shift tests.
-/

set_option maxHeartbeats 1200000




namespace UGrid
open Finset UBound USlice UPacket

private lemma extend_one {n : ℕ} {x y : Word n} {A : Pool n} {i : Fin n}
    (base : Same x y A) (eq : rk x A i = rk y A i) :
    Same x y (A ∪ {i}) := by
  apply fillRank x y _ {i}
  · apply base.mono
    exact fun k hk => (mem_union.mp (mem_sdiff.mp hk).1).resolve_right (mem_sdiff.mp hk).2
  intro k hk
  have ki := mem_singleton.mp (mem_inter.mp hk).2
  subst k
  simpa [rk,filter_insert] using eq

private lemma rank_step {n : ℕ} (x : Word n) {A : Pool n} {i : Fin n} (ia : i ∉ A)
    (j : Fin n) : rk x (A ∪ {i}) j =
      rk x A j + (if decide (pos x i < pos x j) = true then 1 else 0) := by
  unfold rk
  rw [union_singleton,filter_insert]
  by_cases h : pos x i < pos x j
  · have out : i ∉ A.filter (fun k => pos x k < pos x j) := by simp [ia]
    rw [if_pos h,card_insert_of_notMem out]
    simp [h]
  simp [h]

private lemma recover_rank {r s l z : ℕ} (a : r/l = z) (b : s/l = z) (e : r%l = s%l) :
    r = s := by
  calc
    _ = l*(r/l) + r%l := (Nat.div_add_mod r l).symm
    _ = l*(s/l) + s%l := by rw [a,b,e]
    _ = _ := Nat.div_add_mod s l

lemma bins {n w l : ℕ} (F : Fam n) (A : Pool n) (uf : Uniform F A) (sf : Spread F A w)
    (i j : Fin n) (ia : i ∉ A) (ja : j ∉ A) (ij : i ≠ j) (lp : 0 < l) (z : ℕ) :
    w^2 * (F.filter fun x => rk x A i / l = z ∧ rk x A j / l = z).card ≤
      2*l^2 * F.card := by
  let G := F.filter fun x => rk x A i / l = z ∧ rk x A j / l = z
  change w^2 * G.card ≤ _
  by_cases gn : G.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp gn]
  -- The two remainders fix the ranks in A. One bit orders the insertions.
  let tag (x : Word n) : Bool × Fin l × Fin l :=
    (decide (pos x i < pos x j), ⟨rk x A i % l,Nat.mod_lt _ lp⟩, ⟨rk x A j % l,Nat.mod_lt _ lp⟩)
  have count : (univ : Finset (Bool × Fin l × Fin l)).card ≤ 2*l^2 := by
    simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,sq] <;> exact le_rfl
  obtain ⟨_,_,H,hg,_,bound,fixed⟩ := pin G gn tag univ (fun _ _ => mem_univ _) count
  have hf := hg.trans (show G ⊆ F from filter_subset _ _)
  have ext : Uniform H (A ∪ {i,j}) := by
    intro x hx y hy
    have e := (fixed x hx).trans (fixed y hy).symm
    have ord : decide (pos x i < pos x j) = decide (pos y i < pos y j) :=
      congrArg Prod.fst e
    have xi := (mem_filter.mp (hg hx)).2
    have yi := (mem_filter.mp (hg hy)).2
    have ri : rk x A i = rk y A i := recover_rank xi.1 yi.1
      (congrArg (fun v : Bool × Fin l × Fin l => v.2.1.val) e)
    have rj : rk x A j = rk y A j := recover_rank xi.2 yi.2
      (congrArg (fun v : Bool × Fin l × Fin l => v.2.2.val) e)
    have last : rk x (A ∪ {i}) j = rk y (A ∪ {i}) j := by
      rw [rank_step x ia j,rank_step y ia j,rj,ord]
    have both := extend_one (extend_one (uf x (hf hx) y (hf hy)) ri) last
    rw [union_assoc,singleton_union] at both
    exact both
  have dis : Disjoint A ({i,j} : Pool n) :=
    disjoint_insert_right.mpr ⟨ia,disjoint_singleton_right.mpr ja⟩
  have price := sf H hf {i,j} dis ext
  rw [card_pair_eq_two_iff.mpr ij] at price
  calc
    _ ≤ w^2 * (2*l^2 * H.card) := Nat.mul_le_mul_left _ bound
    _ = 2*l^2 * (w^2 * H.card) := mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ price

end UGrid

namespace UBridge
open UBound Finset
open scoped Classical

-- Recover a relabeling from the prescribed order, as in UPacket.disjoint_order.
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

-- Only the labels of A may move. Every other label keeps its exact position.
private noncomputable def inflate {n : ℕ} (A : Pool n) (F : Fam n) : Fam n :=
  univ.filter fun y : Word n => ∃ x ∈ F, ∀ i ∉ A, x.symm i = y.symm i

private lemma mem_inflate {n : ℕ} {A : Pool n} {F : Fam n} {y : Word n} :
    y ∈ inflate A F ↔ ∃ x ∈ F, ∀ i ∉ A, x.symm i = y.symm i := by
  simp only [inflate, mem_filter, mem_univ, true_and]

private lemma inflate_same {n : ℕ} {A : Pool n} {x y : Word n}
    (fixed : ∀ i ∉ A, x.symm i = y.symm i) : Same x y (univ \ A) := by
  intro i hi j hj
  unfold pos
  rw [fixed i (mem_sdiff.mp hi).2, fixed j (mem_sdiff.mp hj).2]

private lemma card_inflate {n : ℕ} (T : Pool n) (b : Word n) (H : Fam n)
    (hb : ∀ c ∈ H, Same b c T) :
    (inflate T H).card = T.card.factorial * H.card := by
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
  have image_eq : univ.image enc = inflate T H := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, _, rfl⟩ := mem_image.mp hy
      refine mem_inflate.mpr ⟨u.2.val, u.2.property, ?_⟩
      intro i hi
      change u.2.val.symm i = u.2.val.symm (Equiv.Perm.ofSubtype u.1 i)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem u.1 hi]
    intro hy
    obtain ⟨x, hx, fixed⟩ := mem_inflate.mp hy
    have fix : ∀ i ∉ T, (x * y.symm) i = i := by
      intro i hi
      change x (y.symm i) = i
      rw [← fixed i hi, x.apply_symm_apply]
    obtain ⟨e, he⟩ := (Equiv.Perm.subtypeEquivSubtypePerm
      (fun i : Fin n => i ∈ T)).surjective ⟨x * y.symm, fix⟩
    have eq := congrArg Subtype.val he
    change Equiv.Perm.ofSubtype e = x * y.symm at eq
    refine mem_image.mpr ⟨(e, ⟨x, hx⟩), mem_univ _, ?_⟩
    change (x.symm * Equiv.Perm.ofSubtype e).symm = y
    have cancel : x.symm * (x * y.symm) = y.symm := by
      apply Equiv.ext
      intro i
      exact x.symm_apply_apply (y.symm i)
    rw [eq, cancel]
    rfl
  rw [← image_eq, card_image_of_injOn inj.injOn, card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_coe, Fintype.card_coe]


private def marked_order {n N : ℕ} (a : Word n) (T : Pool n) (y : Fin n → ZMod N) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, pos a i < pos a j → (y i).val < (y j).val

private lemma marked_inj {n N : ℕ} {a : Word n} {T : Pool n} {y : Fin n → ZMod N}
    (ord : marked_order a T y) : Set.InjOn y (T : Set (Fin n)) := by
  intro i hi j hj eq
  have e : (y i).val = (y j).val := by rw [eq]
  rcases lt_trichotomy (pos a i) (pos a j) with lt|same|gt
  · exact ((ord i hi j hj lt).ne e).elim
  · exact pos_inj a same
  exact ((ord j hj i hi gt).ne e.symm).elim

-- At a first strict discrepancy, the smaller value already appeared earlier.
private lemma marked_read {n N : ℕ} {a : Word n} {T : Pool n} {y z : Fin n → ZMod N}
    (oy : marked_order a T y) (oz : marked_order a T z) (eq : T.image y = T.image z)
    (i : Fin n) (hi : i ∈ T) : (z i).val ≤ (y i).val := by
  by_contra! bad
  let D := T.filter fun j => (y j).val < (z j).val
  have ne : D.Nonempty := ⟨i,mem_filter.mpr ⟨hi,bad⟩⟩
  obtain ⟨k,hk,first⟩ := D.exists_min_image (pos a) ne
  obtain ⟨kt,lt⟩ := mem_filter.mp hk
  have mem : y k ∈ T.image z := by rw [← eq]; exact mem_image_of_mem y kt
  obtain ⟨j,jt,e⟩ := mem_image.mp mem
  have less : (z j).val < (z k).val := by rw [e]; exact lt
  have earlier : pos a j < pos a k := by
    rcases lt_trichotomy (pos a j) (pos a k) with h|h|h
    · exact h
    · exact (less.ne (congrArg (fun x => (z x).val) (pos_inj a h))).elim
    exact (less.asymm (oz k kt j jt h)).elim
  have gap : (y j).val < (z j).val := by rw [e]; exact oy j jt k kt earlier
  exact earlier.not_ge (first j (mem_filter.mpr ⟨jt,gap⟩))

private lemma encode_desc {N n : ℕ} [NeZero N] (le : n ≤ N) (small : 4*n^2 ≤ N) :
    3*N^n ≤ 4*N.descFactorial n := by
  have np : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have nr : (n : ℝ) ≤ N := by exact_mod_cast le
  have sm : 4*(n : ℝ)^2 ≤ N := by exact_mod_cast small
  have low : -2 ≤ -(n : ℝ)/N := by
    rw [le_div_iff₀ np]
    linarith only [nr, np]
  have frac : (3 : ℝ)/4 ≤ 1 + (n : ℝ)*(-(n : ℝ)/N) := by
    have neg : -(1 : ℝ)/4 ≤ (n : ℝ)*(-(n : ℝ)/N) := by
      rw [← mul_div_assoc, le_div_iff₀ np]
      linarith only [sm]
    linarith only [neg]
  have iden : (1 + -(n : ℝ)/N) * N = (N : ℝ) - n := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ np.ne', sub_eq_add_neg]
  have mult := mul_le_mul_of_nonneg_right (frac.trans (one_add_mul_le_pow low n))
    (pow_nonneg np.le n)
  rw [← mul_pow, iden] at mult
  have weak : (N-n)^n ≤ N.descFactorial n :=
    (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ N) n) n).trans
      (Nat.pow_sub_le_descFactorial N n)
  have wr : (((N-n : ℕ) : ℝ)^n) ≤ (N.descFactorial n : ℝ) := by exact_mod_cast weak
  rw [Nat.cast_sub le] at wr
  have res : 3*(N : ℝ)^n ≤ 4*(N.descFactorial n : ℝ) := by linarith only [mult, wr]
  exact_mod_cast res

private lemma encode_family {N n : ℕ} [NeZero N] (le : n ≤ N)
    (F : Fam n) (fn : F.Nonempty) :
    ∃ (E : Finset (Fin n → ZMod N)) (a : (Fin n → ZMod N) → Word n),
      F.card * N.choose n ≤ E.card ∧
      ∀ x ∈ E, a x ∈ F ∧ ∀ i j, pos (a x) i < pos (a x) j →
        (x i).val < (x j).val := by
  have common : ∀ a ∈ F, Same a (Equiv.refl _) (∅ : Pool n) := by
    intro a _ i hi
    exact (notMem_empty i hi).elim
  obtain ⟨_, E, a, size, good⟩ := UFibre.strict (N := N) (n := n) (t := 0) (d := n)
    (by omega) le ∅ rfl (fun i => i)
    (fun j => ⟨j, notMem_empty _, rfl⟩) (fun _ _ _ _ eq => eq) (Equiv.refl _) F fn common
  rw [Nat.choose_zero_right, one_mul] at size
  refine ⟨E, a, size, ?_⟩
  intro x hx
  obtain ⟨mem, _, ord⟩ := good x hx
  exact ⟨mem, fun i j => ord i (notMem_empty _) j (notMem_empty _)⟩

-- Every word can be encoded by at most one tuple per n-set of priorities.
private lemma encode_cap {N n : ℕ} [NeZero N] (F : Fam n)
    (E : Finset (Fin n → ZMod N)) (a : (Fin n → ZMod N) → Word n)
    (good : ∀ x ∈ E, a x ∈ F ∧ ∀ i j, pos (a x) i < pos (a x) j →
      (x i).val < (x j).val) :
    E.card ≤ F.card * N.choose n := by
  classical
  let labels := F ×ˢ (univ : Finset (ZMod N)).powersetCard n
  let key (x : Fin n → ZMod N) := (a x, univ.image x)
  have ord (x) (hx : x ∈ E) : marked_order (a x) univ x :=
    fun i _ j _ => (good x hx).2 i j
  have into (x) (hx : x ∈ E) : key x ∈ labels := by
    refine mem_product.mpr ⟨(good x hx).1,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩
    exact (card_image_of_injOn (marked_inj (ord x hx))).trans (by rw [card_univ,Fintype.card_fin])
  have inj : Set.InjOn key (E : Set (Fin n → ZMod N)) := by
    intro x hx y hy eq
    have aw : a x = a y := congrArg Prod.fst eq
    have img : univ.image x = univ.image y := congrArg Prod.snd eq
    have ox := ord x hx
    have oy : marked_order (a x) univ y := by rw [aw]; exact ord y hy
    funext i
    exact ZMod.val_injective N (le_antisymm (marked_read oy ox img.symm i (mem_univ _))
      (marked_read ox oy img i (mem_univ _)))
  calc
    _ ≤ labels.card := card_le_card_of_injOn key (fun x hx => into x hx) inj
    _ = _ := by
      unfold labels
      rw [card_product,card_powersetCard,card_univ,ZMod.card]

end UBridge

namespace UBridge
open UBound USlice UPacket Finset UPath
open scoped Classical
variable {n N t J k w L B K : ℕ} [NeZero N] {p : ℝ}

noncomputable def bin (A : Pool n) (l : ℕ) (m : ℕ) (cap : A.card < l*m) (lp : 0 < l)
    (a : Word n) (i : Fin n) : Fin m :=
  ⟨rk a A i/l,(Nat.div_lt_iff_lt_mul lp).mpr (by
    rw [mul_comm]
    exact (show rk a A i ≤ A.card from card_filter_le _ _).trans_lt cap)⟩

lemma mono_bin (A : Pool n) (cap : A.card < L*B) (lp : 0 < L)
    (a : Word n) (i j : Fin n) (ij : pos a i ≤ pos a j) :
    bin A L B cap lp a i ≤ bin A L B cap lp a j := by
  apply Nat.div_le_div_right
  unfold rk
  exact card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,((mem_filter.mp hx).2).trans_le ij⟩

lemma samebin (A : Pool n) (F : Fam n) (fa : Uniform F A) (sf : Spread F A w)
    (lp : 0 < L) (cap : A.card < L*B) (i j : Fin n) (ia : i ∉ A) (ja : j ∉ A) (ij : i ≠ j) :
    w^2 * (F.filter fun x => bin A L B cap lp x i = bin A L B cap lp x j).card ≤
      2*B*L^2*F.card := by
  let Q (r : Fin B) := F.filter fun x => rk x A i / L = r.val ∧ rk x A j / L = r.val
  have incl : (F.filter fun x => bin A L B cap lp x i = bin A L B cap lp x j) ⊆
      univ.biUnion Q := by
    intro x hx
    obtain ⟨xf,eq⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_,mem_univ (bin A L B cap lp x i),
      mem_filter.mpr ⟨xf,rfl,congrArg Fin.val eq.symm⟩⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card incl).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _r : Fin B, 2*L^2*F.card := sum_le_sum fun r _ => UGrid.bins F A fa sf i j ia ja ij lp r.val
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; ring

def Clip (K : ℕ) (A : Pool n) (S : Row n N → Pool n) (x : Row n N) : Pool n :=
  if (S x).card ≤ K then S x \ A else ∅

lemma clip_le (A : Pool n) (S : Row n N → Pool n) (x : Row n N) :
    (Clip K A S x).card ≤ K := by
  unfold Clip
  split
  · exact (card_le_card sdiff_subset).trans ‹_›
  simp

lemma clip_out {S : Row n N → Pool n} {x : Row n N} {A : Pool n} {i : Fin n}
    (h : i ∈ Clip K A S x) : i ∉ A := by
  unfold Clip at h
  split at h
  · exact (mem_sdiff.mp h).2
  simp at h

lemma estimate (A : Pool n) (F : Fam n) (a : Word n) (ha : a ∈ F)
    (fa : Uniform F A) (sf : Spread F A w) (wp : 0 < w)
    (lp : 0 < L) (cap : A.card < L*B) (price : 4*(B:ℝ)*L^2 ≤ p*(w:ℝ)^2)
    (pn : 0 ≤ p)
    (X : Finset (Row n N)) (z u : Row n N → Word n)
    (xn : X.Nonempty) (big : A.card.factorial * F.card * N.choose n ≤ 2*X.card)
    (mem : ∀ x ∈ X, u x ∈ F ∧ ∀ i ∉ A, (u x).symm i = (z x).symm i)
    (ord : ∀ x ∈ X, ∀ i j, pos (z x) i < pos (z x) j → (x i).val < (x j).val)
    (S : Row n N → Pool n) (i j : Fin n) (ij : i ≠ j) :
    UGrid.pr (uniformOn X) (UGrid.Collide (Clip K A S) (fun x => bin A L B cap lp (u x)) i j) ≤ p := by
  let C := UGrid.Collide (Clip K A S) (fun x => bin A L B cap lp (u x)) i j
  have xp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr xn
  have eq := usum X (fun x => if C x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul] at eq
  change UGrid.pr (uniformOn X) C ≤ _
  unfold UGrid.pr
  rw [← sum_filter,eq,div_le_iff₀ xp]
  let Y := X.filter C
  by_cases yn : Y.Nonempty
  swap
  · change (Y.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp yn,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨x,hx⟩ := yn
  obtain ⟨si,sj,_⟩ := (mem_filter.mp hx).2
  let R := F.filter fun v => bin A L B cap lp v i = bin A L B cap lp v j
  have near : w^2*R.card ≤ 2*B*L^2*F.card :=
    samebin A F fa sf lp cap i j (clip_out si) (clip_out sj) ij
  have cnt : Y.card ≤ (inflate A R).card * N.choose n := by
    refine encode_cap _ _ z ?_
    intro y hy
    have yy := (mem_filter.mp hy).1
    obtain ⟨uf,e⟩ := mem y yy
    exact ⟨mem_inflate.mpr ⟨u y, mem_filter.mpr ⟨uf,(mem_filter.mp hy).2.2.2⟩,e⟩, ord y yy⟩
  rw [card_inflate A a R (fun v hv => fa a ha v (mem_filter.mp hv).1)] at cnt
  have bound : w^2*Y.card ≤ 4*B*L^2*X.card := by
    calc
      _ ≤ w^2*(A.card.factorial*R.card*N.choose n) := Nat.mul_le_mul_left _ cnt
      _ = A.card.factorial*(w^2*R.card)*N.choose n := by ring
      _ ≤ A.card.factorial*(2*B*L^2*F.card)*N.choose n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ near)
      _ = 2*B*L^2*(A.card.factorial*F.card*N.choose n) := by ring
      _ ≤ 2*B*L^2*(2*X.card) := Nat.mul_le_mul_left _ big
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < (w:ℝ)^2 by positivity)
  change (w:ℝ)^2*Y.card ≤ _
  exact (show (w:ℝ)^2*Y.card ≤ 4*B*L^2*X.card by exact_mod_cast bound).trans
    ((mul_le_mul_of_nonneg_right price (Nat.cast_nonneg _)).trans_eq (by ring))

lemma rows (A : Pool n) (F H : Fam n) (a : Word n) (ha : a ∈ F)
    (fa : Uniform F A) (sf : Spread F A w) (wp : 0 < w)
    (lp : 0 < L) (cap : A.card < L*B) (price : 4*(B:ℝ)*L^2 ≤ p*(w:ℝ)^2)
    (pn : 0 ≤ p) (hf : H ⊆ F) (half : F.card ≤ 2*H.card)
    (mass : n.descFactorial (n-A.card) ≤ 2^J*F.card)
    (le : n ≤ N) (small : 4*n^2 ≤ N) :
    ∃ (X : Finset (Row n N)) (u : Row n N → Word n),
      X.Nonempty ∧ Real.log ((N:ℝ)^n/X.card) ≤ ((J+1:ℕ):ℝ)+1 ∧
      (∀ x ∈ X, u x ∈ H ∧ ∀ i ∉ A, ∀ j ∉ A, pos (u x) i < pos (u x) j → (x i).val < (x j).val) ∧
      ∀ S : Row n N → Pool n, ∀ i j, i ≠ j →
      UGrid.pr (uniformOn X) (UGrid.Collide (Clip K A S) (fun x => bin A L B cap lp (u x)) i j) ≤ p := by
  let G := inflate A H
  have eq : G.card = A.card.factorial * H.card := card_inflate A a H (fun u hu => fa a ha u (hf hu))
  have dn : n.factorial ≤ 2^(J+1)*G.card := by
    have an : A.card ≤ n := by simpa using card_le_univ A
    have f := Nat.factorial_mul_descFactorial (n := n) (k := n-A.card) (by omega)
    rw [show n-(n-A.card)=A.card by omega] at f
    rw [← f,eq,pow_succ]
    exact (Nat.mul_le_mul_left _ (mass.trans (Nat.mul_le_mul_left _ half))).trans (by apply le_of_eq; ring)
  have gn : G.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.factorial_pos _).trans_le dn))
  obtain ⟨E,z,ez,good⟩ := encode_family le G gn
  have den : N^n ≤ 2^(J+2)*E.card := by
    have am : N.descFactorial n ≤ 2^(J+1)*E.card := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      refine (Nat.mul_le_mul_right (N.choose n) dn).trans ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ez
    rw [pow_succ' 2 (J+1),mul_assoc]
    have := encode_desc le small
    omega

  have xp := Nat.pos_of_mul_pos_left ((pow_pos (NeZero.pos N) n).trans_le den)
  have pick (x : Row n N) : ∃ v : Word n, x ∈ E →
      v ∈ H ∧ (∀ i ∉ A, v.symm i = (z x).symm i) := by
    by_cases hx : x ∈ E
    · obtain ⟨v,hv,e⟩ := mem_inflate.mp (good x hx).1
      exact ⟨v,fun _ => ⟨hv,e⟩⟩
    exact ⟨a,fun h => (hx h).elim⟩
  choose u ok using pick
  refine ⟨E,u,card_pos.mp xp,?_,?_,?_⟩
  · have xr : (0:ℝ) < E.card := by exact_mod_cast xp
    have nr : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
    have ub : (N:ℝ)^n / E.card ≤ 2^(J+2) := by
      rw [div_le_iff₀ xr]
      exact_mod_cast den
    refine (Real.log_le_log (div_pos (pow_pos nr n) xr) ub).trans ?_
    rw [Real.log_pow]
    push_cast
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,b]
  · intro x hx
    refine ⟨(ok x hx).1,?_⟩
    intro i hi j hj less
    apply (good x hx).2
    simpa only [pos,← (ok x hx).2 i hi,← (ok x hx).2 j hj] using less
  have sz : A.card.factorial * F.card * N.choose n ≤ 2*E.card := by
    calc
      _ ≤ A.card.factorial * (2*H.card) * N.choose n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ half)
      _ = 2 * (G.card * N.choose n) := by rw [eq]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ ez
  exact estimate A F a ha fa sf wp lp cap price pn E z u (card_pos.mp xp) sz
    (fun x hx => ⟨hf (ok x hx).1,(ok x hx).2⟩) (fun x hx => (good x hx).2)

open UJoin
lemma shift_bound (A B L : Pool n) {a c : Word n} {x y : Row n N}
    (dx : ∀ i ∉ A, ∀ j ∉ A, pos a i < pos a j → (x i).val < (x j).val)
    (dy : ∀ i ∉ B, ∀ j ∉ B, pos c i < pos c j → (y i).val < (y j).val) (same : Same a c L)
    (r : Fin k → ZMod N) (S : Pool n)
    (sums : ∀ i ∉ S, ∃ u, r u = x i + y i) :
    ((L \ (A ∪ B)) \ S).card ≤ 2*k := by
  let O := L \ (A ∪ B)
  let z (i : Fin n) := (x i).val + (y i).val
  let lo := univ.image (fun u => (r u).val)
  let hi := univ.image (fun u => (r u).val+N)
  have mem (i : Fin n) (out : i ∉ S) : z i ∈ lo ∪ hi := by
    obtain ⟨u,hu⟩ := sums i out
    rcases lt_or_ge (z i) N with lt|ge
    · exact mem_union_left _ (mem_image.mpr
        ⟨u,mem_univ _,by rw [hu]; exact ZMod.val_add_of_lt lt⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨u,mem_univ _,by rw [hu]; exact (ZMod.val_add_val_of_le ge).symm⟩)
  have info (i) (hi : i ∈ O \ S) : i ∈ L ∧ i ∉ A ∧ i ∉ B := by
    simp only [O,mem_sdiff,mem_union] at hi
    tauto
  have strict (i) (hi : i ∈ O \ S) (j) (hj : j ∈ O \ S)
      (lt : pos a i < pos a j) : z i < z j := by
    obtain ⟨il,ia,ib⟩ := info i hi
    obtain ⟨jl,ja,jb⟩ := info j hj
    exact Nat.add_lt_add_of_lt_of_le (dx i ia j ja lt)
      (dy i ib j jb ((same _ il _ jl).mp lt)).le
  have inj : Set.InjOn z ↑(O \ S) := by
    intro i hi j hj eq
    rcases lt_trichotomy (pos a i) (pos a j) with l|e|g
    · exact ((strict i hi j hj l).ne eq).elim
    · exact pos_inj a e
    · exact ((strict j hj i hi g).ne eq.symm).elim
  have bound : (O \ S).card ≤ 2*k := by
    calc
      _ ≤ (lo ∪ hi).card :=
        card_le_card_of_injOn z (fun i h => mem i (mem_sdiff.mp h).2) inj
      _ ≤ lo.card+hi.card := card_union_le _ _
      _ ≤ k+k := Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
      _ = _ := by omega
  exact bound

lemma single_side (A B L : Pool n) {a c : Word n} {y : Row n N} {S T : Pool n}
    (dy : ∀ i ∉ B, ∀ j ∉ B, pos c i < pos c j → (y i).val < (y j).val)
    (same : Same a c L) (noL : ¬ Hit (2*k) a S T y) :
    (((L \ (A ∪ B)) ∩ S) \ T).card < 2*k := by
  by_contra! ge
  obtain ⟨I,hI,sz⟩ := exists_subset_card_eq ge
  have z (i) (hi : i ∈ I) : i ∈ L ∧ i ∉ B ∧ i ∈ S ∧ i ∉ T := by
    have h := hI hi
    simp only [mem_sdiff,mem_inter,mem_union] at h
    tauto
  refine noL ⟨I,fun i hi => (z i hi).2.2.1,sz,fun i hi => (z i hi).2.2.2,?_⟩
  exact fun i hi j hj lt => dy i (z i hi).2.1 j (z j hj).2.1
    ((same i (z i hi).1 j (z j hj).1).mp lt)

lemma match_limit (A C R : Pool n) {a c : Word n} {x y : Row n N}
    {S T : Row n N → Pool n}
    (r : Fin k → ZMod N) (fwd : ∀ i ∉ A, ∀ j ∉ A, pos a i < pos a j → (x i).val < (x j).val)
    (bwd : ∀ i ∉ C, ∀ j ∉ C, pos c i < pos c j → (y i).val < (y j).val)
    (sums : ∀ i ∉ S x ∪ T y, ∃ u, r u = x i + y i)
    (same : Same a c R) (noL : ¬ Hit (2*k) a (S x) (T y) y)
    (noR : ¬ Hit (2*k) c (T y) (S x) x)
    (ls : (S x).card ≤ K) (rs : (T y).card ≤ K)
    (lp : 0 < L) (ac : A.card < L*B) (cc : C.card < L*B)
    (absent : ¬ ∃ I ⊆ Clip K A S x ∩ Clip K C T y, 2*k ≤ I.card ∧
      ∀ i ∈ I, ∀ j ∈ I,
        (bin A L B ac lp a i ≤ bin A L B ac lp a j ∧ bin C L B cc lp c i ≤ bin C L B cc lp c j)
        ∨ (bin A L B ac lp a j ≤ bin A L B ac lp a i ∧ bin C L B cc lp c j ≤ bin C L B cc lp c i)) :
    (R \ (A ∪ C)).card ≤ 8*k := by
  let O := R \ (A ∪ C)
  have shift : (O \ (S x ∪ T y)).card ≤ 2*k := shift_bound A C R fwd bwd same r _ sums
  have left : ((O ∩ S x) \ T y).card < 2*k := single_side A C R bwd same noL
  have right : ((O ∩ T y) \ S x).card < 2*k := by
    unfold O
    rw [union_comm A C]
    exact single_side C A R fwd same.symm noR
  have both : (O ∩ (S x ∩ T y)).card < 2*k := by
    by_contra! ge
    refine absent ⟨_,?_,ge,?_⟩
    · intro i hi
      simp only [O,Clip,if_pos ls,if_pos rs,mem_inter,mem_sdiff,mem_union] at *
      tauto
    intro i hi j hj
    have il := (mem_sdiff.mp (mem_inter.mp hi).1).1
    have jl := (mem_sdiff.mp (mem_inter.mp hj).1).1
    rcases lt_trichotomy (pos a i) (pos a j) with h|h|h
    · exact Or.inl ⟨mono_bin A ac lp a i j h.le,
        mono_bin C cc lp c i j ((same _ il _ jl).mp h).le⟩
    · have eq := pos_inj a h
      subst j
      exact Or.inl ⟨le_rfl,le_rfl⟩
    · exact Or.inr ⟨mono_bin A ac lp a j i h.le,
        mono_bin C cc lp c j i ((same _ jl _ il).mp h).le⟩
  have split : O ∩ (S x ∪ T y) ⊆ ((O ∩ S x) \ T y) ∪
      (((O ∩ T y) \ S x) ∪ (O ∩ (S x ∩ T y))) := by
    intro i hi
    simp only [mem_inter,mem_union,mem_sdiff] at hi ⊢
    tauto
  have e := (card_le_card split).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (card_union_le _ _)))
  have := card_sdiff_add_card_inter O (S x ∪ T y)
  change O.card ≤ _
  omega

lemma count (A B : Pool n) (a b x y : Word n)
    (ax : Same a x A) (byy : Same b y B) 
    (left : ∀ I ⊆ B \ A, Same x b I → I.card < k)
    (right : ∀ I ⊆ A \ B, Same y a I → I.card < k)
    (long : t ≤ ulam_lcs n x y) (short : ∀ R : Pool n, Same x y R → (R \ (A ∪ B)).card ≤ 8*k) :
    ∃ L ⊆ A ∩ B, t ≤ L.card + 10*k ∧ Same a b L := by
  obtain ⟨U,sub,sz,same⟩ := deletion x y univ
  let L : Pool n := univ \ U
  have lm : t ≤ L.card := by
    have lim : ulam_lcs n x y ≤ n := by
      apply Finset.sup_le
      intro T _
      simpa using card_le_univ T
    unfold L
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin,sz,dist_univ]
    omega
  let I := L ∩ A ∩ B
  let X := (L ∩ B) \ A
  let Y := (L ∩ A) \ B
  let O := (L \ A) \ B
  have xy : Same x y L := same
  have xl : X.card < k := by
    refine left X (sdiff_subset_sdiff inter_subset_right (Subset.refl _)) ?_
    exact (xy.mono (sdiff_subset.trans inter_subset_left)).trans
      (byy.symm.mono (sdiff_subset.trans inter_subset_right))
  have yl : Y.card < k := by
    refine right Y (sdiff_subset_sdiff inter_subset_right (Subset.refl _)) ?_
    exact (xy.symm.mono (sdiff_subset.trans inter_subset_left)).trans
      (ax.symm.mono (sdiff_subset.trans inter_subset_right))
  have ol : O.card ≤ 8*k := by
    have eq : O = L \ (A ∪ B) := by ext; simp [O]; tauto
    rw [eq]
    exact short L xy
  have u := card_sdiff_add_card_inter L A
  have v := card_sdiff_add_card_inter (L ∩ A) B
  have w := card_sdiff_add_card_inter (L \ A) B
  rw [show (L \ A) ∩ B = X by ext; simp [X]; tauto] at w
  refine ⟨I,subset_inter (inter_subset_left.trans inter_subset_right) inter_subset_right,
    ?_,(ax.mono (inter_subset_left.trans inter_subset_right)).trans
      ((xy.mono (inter_subset_left.trans inter_subset_left)).trans (byy.symm.mono inter_subset_right))⟩
  unfold I
  unfold Y at yl
  unfold O at ol
  omega

lemma find (X Y : Finset (Row n N)) (xn : X.Nonempty)
    (W : Row n N → Row n N → ℝ) (wn : ∀ x y, 0 ≤ W x y)
    (row : ∀ x, ∑ y, W x y = uniformOn X x)
    (E F G : Row n N → Row n N → Prop)
    (lr : UGrid.joint W E ≤ 3/8) (rl : UGrid.joint (fun y x => W x y) F ≤ 3/8)
    (db : UGrid.joint W G ≤ 1/16) :
    ∃ x y, W x y ≠ 0 ∧ ¬ E x y ∧ ¬ F y x ∧ ¬ G x y := by
  unfold UGrid.joint at *
  rw [sum_comm] at rl
  by_contra no
  have all : (∑ x, ∑ y, W x y) ≤ ∑ x, ∑ y,
        ((if E x y then W x y else 0) +
         (if F y x then W x y else 0) +
         (if G x y then W x y else 0)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases l : E x y
    · rw [if_pos l]
      split_ifs <;> linarith only [wn x y]
    by_cases r : F y x
    · rw [if_pos r,if_neg l]
      split_ifs <;> linarith only [wn x y]
    by_cases d : G x y
    · rw [if_pos d,if_neg l,if_neg r]
      linarith only [wn x y]
    have z : W x y = 0 := by
      by_contra h
      exact no ⟨x,y,h,l,r,d⟩
    simp [z]
  simp only [row, unit X xn, sum_add_distrib] at all
  linarith only [all,lr,rl,db]

end UBridge
open Finset UBound USlice UPath UBridge

theorem ulam_grid_orders_loss {n N t J k w K H B L : ℕ} [NeZero N] {p b δ z : ℝ}
    (le : n ≤ N) (size : 4*n^2 ≤ N) (kp : 0 < k) (wp : 0 < w)
    (kp' : K = 256*(J+1+1)) (pay : 2^20*(J+1+1) ≤ (2*k)^2)
    (bp : 0 < b) (bs : b ≤ 1/20000) (cost : 96*(n:ℝ)*N < Real.exp ((k:ℝ)*b^2/1024))
    (pp : 0 < p)
    (rate : 2*(((2*(t+J+1)+k).choose k : ℕ):ℝ) ≤ p*(w:ℝ)^k)
    (bill : ((J.choose k:ℕ):ℝ)*p ≤ 1)
    (dp : 0 < δ) (np : 0 ≤ z) (bp' : 0 < B)
    (sz : 4*B ≤ k) (lp : 0 < L) (room : t+J < L*B) (price : 4*(B:ℝ)*L^2 ≤ z*(w:ℝ)^2)
    (hs : (K:ℝ) ≤ δ*H) (lr : 32*((δ+2*(800*b))*K) ≤ k)
    (ld : 128*B*((z+2*(800*b))*((H:ℝ)^2*z)) ≤ (k:ℝ)^2)
    (A C : Pool n) (F G : Fam n) (a c : Word n) (ha : a ∈ F) (hc : c ∈ G)
    (ac : A.card ≤ t+J) (bc : C.card ≤ t+J) (meet : t ≤ (A ∩ C).card)
    (fa : Uniform F A) (gb : Uniform G C) (sf : Spread F A w) (sg : Spread G C w)
    (mf : n.descFactorial (n-A.card) ≤ 2^J * F.card)
    (mg : n.descFactorial (n-C.card) ≤ 2^J * G.card)
    (cross : ∀ x ∈ F, ∀ y ∈ G, t ≤ ulam_lcs n x y) :
    ∃ M ⊆ A ∩ C, t ≤ M.card + 10*k ∧ Same a c M := by
  classical
  have h := card_sdiff_add_card_inter A C
  have h' := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at h'
  obtain ⟨U,uf,usize,uout,_⟩ := ULoad.trim A C c F (by omega)
    (by omega) wp pp rate bill fa sf
  obtain ⟨V,vg,vsize,vout,_⟩ := ULoad.trim C A a G (by omega)
    (by omega) wp pp rate bill gb sg
  have ar := ac.trans_lt room
  have cr := bc.trans_lt room
  obtain ⟨X,u,xn,xm,xx,xs⟩ := UBridge.rows (K:=K) A F U a ha fa sf wp lp ar price np
    uf usize mf le size
  obtain ⟨Y,v,yn,ym,yy,ys⟩ := UBridge.rows (K:=K) C G V c hc gb sg wp lp cr price np
    vg vsize mg le size
  obtain ⟨r,E,Z,S,T,W,ex,zy,sx,ty,wn,row,col,mix,cap,rcap,good⟩ :=
    ulam_mixing_coupling le kp bp bs cost (fun _ _ => 0) (fun _ _ => by norm_num)
      (fun _ => by simp; positivity) (fun _ => by simp; positivity) X Y xn yn xm ym
  have small : 4096*K ≤ (2*k)^2 := by rw [kp',← Nat.mul_assoc]; exact pay
  have left := UJoin.toll (by positivity) small kp' X E xn ex u S T W sx wn row cap
  have right := UJoin.toll (by positivity) small kp' Y Z yn zy v T S
    (fun y x => W x y) ty (fun y x => wn x y) col rcap
  have dbl := ulam_rank_grid (uniformOn X) (uniformOn Y) W (un X) (un Y) wn
    (unit X xn) (unit Y yn) (by positivity) mix (Clip K A S) (Clip K C T)
    (clip_le _ _) (clip_le _ _) (fun x => bin A L B ar lp (u x)) (fun y => bin C L B cr lp (v y))
    (xs S) (ys T) bp' kp sz dp np hs lr ld
  obtain ⟨x,y,nz,nl,nr,nd⟩ := UBridge.find X Y xn W wn row (UJoin.Bad (2*k) K X E u S T)
    (UJoin.Bad (2*k) K Y Z v T S) _ left right dbl
  unfold UJoin.Bad at nl nr
  push Not at nl nr
  obtain ⟨hx,xe,ls,noL⟩ := nl
  obtain ⟨hy,yz,rt,noR⟩ := nr
  obtain ⟨xu,fwd⟩ := xx x hx
  obtain ⟨yv,bwd⟩ := yy y hy
  refine UBridge.count A C a c (u x) (v y) (fa a ha _ (uf xu)) (gb c hc _ (vg yv))
    (uout _ xu) (vout _ yv) (cross _ (uf xu) _ (vg yv)) ?_
  intro R same
  exact match_limit A C R r fwd bwd (fun i hi => (good x hx xe y hy yz nz i hi).2)
    same noL noR ls rt lp ar cr nd
