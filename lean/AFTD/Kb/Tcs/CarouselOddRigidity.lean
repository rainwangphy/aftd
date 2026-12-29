import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselCanonicalOddCount
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.Tcs.CarouselExchangeRigidity
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.Tcs.CarouselShadowRatio
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.Tcs.CarouselPoolLine

/-!
# carousel_odd_rigidity

Topic: combinatorics   Node: 0e2f35590bb8

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

For odd m at least five and any finite tournament of order at least m, the sharp two-binomial count is attained precisely by the canonical carousel.
-/

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X Y U W Z : Finset V} {a b c e u v z : V} {m : ℕ}

structure Sat (S : V → V → ℤ) (m : ℕ) : Prop extends Law S m where
  odd : Odd m
  cls (X : Finset V) : X.card = m → Reg S X → Clean S X

theorem saturated (hs : Skew S) (ho : Odd m) (hb : 5 ≤ m)
    (he : (copies S m univ).card = B m (Fintype.card V)) : Sat S m := by
  let F := copies S m univ
  have hf (X : Finset V) (hx : X ∈ F) : X.card = m ∧ Shape S X := by
    obtain ⟨_,hc,st⟩ := mem_copies.mp hx
    exact ⟨hc,carousel_odd_shape hs st (hc.symm ▸ ho) (by omega)⟩
  refine ⟨Law.of_sharp hs ho hb F hf he,ho,?_⟩
  have h := (carousel_support_equality hs ho hb F
    (fun _ hx => ⟨(hf _ hx).1,(hf _ hx).2.1⟩) he).1
  intro X hc hr
  have hx := h X hc ⟨_,hr.ones hs (card_pos.mp (by omega))⟩
  exact (mem_copies.mp hx).2.2.clean hs

theorem On.std (hx : On S m U X) (h : Sat S m) : Std S U := by
  rw [← hx.2.2]
  exact carousel_pool_standard h.toLaw h.cls hx.1 hx.2.1

theorem Sat.includes (h : Sat S m) (hx : On S m U X)
    (hy : On S m W Y) (yu : Y ⊆ U) : U ⊆ W := by
  have cl := (hx.std h).clean h.s
  rw [← hy.2.2]
  intro z hz
  by_cases zy : z ∈ Y
  · exact hy.2.1.sub zy
  have hb := h.big
  have hc := hy.1
  obtain ⟨a,ha⟩ := hy.2.1.plus_dup h.s (hc.symm ▸ h.odd) (by omega)
    (cl.sub (insert_subset hz yu)) zy
  rw [mem_pool,ha.delta h.s hy.2.1]
  rcases h.s.unit a z (ne_of_mem_of_not_mem ha.1 zy) with e|e <;> omega

theorem Sat.eq (h : Sat S m) (hx : On S m U X)
    (hy : On S m W Y) (yu : Y ⊆ U) : U = W := by
  have l := h.includes hx hy yu
  exact Subset.antisymm l (h.includes hy hx (hx.sub.trans l))

theorem Sat.up (h : Sat S m) (hx : On S m U X)
    (hy : Y ∈ copies S (m-2) U) : ∃ Z, Y ⊆ Z ∧ On S m U Z := by
  obtain ⟨yu,cy,st⟩ := mem_copies.mp hy
  have hm := h.big
  have hyodd : Odd Y.card := by
    have ho := h.odd
    rw [Nat.odd_iff] at ho ⊢
    omega
  have mx := hx.1
  obtain ⟨Z,yz,zu,cz,sz⟩ := (hx.std h).extend h.s yu (st.reg h.s hyodd (by omega))
    (show 3 ≤ m by omega) (by omega) (by rw [← mx]; exact card_le_card hx.sub)
  have rz := sz.reg h.s (cz.symm ▸ h.odd) (by omega)
  have q : On S m (pool S Z) Z := ⟨cz,rz,rfl⟩
  exact ⟨Z,yz,cz,rz,(h.eq hx q zu).symm⟩

structure Wing (S : V → V → ℤ) (Y X : Finset V) (p q : V) : Prop where
  p_out : p ∉ Y
  q_out : q ∉ Y
  win : S p q = 1
  full : X = insert p (insert q Y)
  reg : Reg S X

omit [Fintype V] in
theorem wing (hs : Skew S) (hr : Reg S X) (sub : Y ⊆ X) (card : Y.card+2 = X.card) :
    ∃ p q, Wing S Y X p q := by
  have dif : (X \ Y).card = 2 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨p,q,ne,e⟩ := card_eq_two.mp dif
  have p' : p ∈ X \ Y := by rw [e]; simp
  have q' : q ∈ X \ Y := by rw [e]; simp
  have eq := sdiff_union_of_subset sub
  rw [e] at eq
  simp only [insert_union,singleton_union] at eq
  rcases hs.unit p q ne with h|h
  · exact ⟨p,q,(mem_sdiff.mp p').2,(mem_sdiff.mp q').2,h,eq.symm,hr⟩
  exact ⟨q,p,(mem_sdiff.mp q').2,(mem_sdiff.mp p').2,
    by rw [hs.skew q p,h]; decide,eq.symm.trans (insert_comm _ _ _),hr⟩

variable {p q x y : V}

omit [Fintype V] in
theorem Wing.mem (w : Wing S Y X p q) {i : V} :
    i ∈ X ↔ i = p ∨ i = q ∨ i ∈ Y := by rw [w.full,mem_insert,mem_insert]

omit [Fintype V] in
theorem Wing.col (w : Wing S Y X p q) (hs : Skew S) (i : V) :
    d S X i = S p i + (S q i + d S Y i) := by
  rw [w.full,d_plus S (show p ∉ insert q Y by simp [hs.ne w.win,w.p_out]),d_plus S w.q_out]

omit [Fintype V] in
theorem Wing.totals (w : Wing S Y X p q) (hs : Skew S) :
    d S Y p = 1 ∧ d S Y q = -1 := by
  have i := w.reg p (w.mem.mpr (.inl rfl))
  have j := w.reg q (w.mem.mpr (.inr (.inl rfl)))
  rw [w.col hs,hs.diag,hs.skew q p,w.win] at i
  rw [w.col hs,hs.diag,w.win] at j
  omega

omit [Fintype V] in
theorem Wing.opposite (w : Wing S Y X p q) (hs : Skew S) (hy : Reg S Y)
    (hi : z ∈ Y) : S z p = - S z q := by
  have t := w.reg z (w.mem.mpr (.inr (.inr hi)))
  rw [w.col hs,hy z hi,hs.skew p z,hs.skew q z] at t
  omega

omit [Fintype V] in
theorem Skew.lim (hs : Skew S) (i j : V) : -1 ≤ S i j ∧ S i j ≤ 1 := by
  by_cases e : i = j
  · subst j; rw [hs.diag]; decide
  rcases hs.unit i j e with t|t <;> omega

theorem Wing.both (w : Wing S Y X p q) (r : Wing S Y Z x y) (hs : Skew S) :
    x ∈ pool S X ∨ p ∈ pool S Z := by
  by_cases xp : p = x
  · subst x; exact .inl (w.reg.sub (w.mem.mpr (.inl rfl)))
  rw [mem_pool,mem_pool,w.col hs,r.col hs,(r.totals hs).1,(w.totals hs).1,hs.skew x p]
  have i := hs.unit p x xp
  have j := hs.lim q x
  have k := hs.lim y p
  omega

theorem Wing.contain (w : Wing S Y X p q) (r : Wing S Y Z x y) (hy : Reg S Y)
    (h : Law S m) (hc : X.card = m) (xl : x ∈ pool S X) : Z ⊆ pool S X := by
  have hs := h.s
  have yl : y ∈ pool S X := by
    by_contra no
    have notin : y ∉ X := fun hy => no (w.reg.sub hy)
    have a := hs.unit p y (ne_of_mem_of_not_mem (w.mem.mpr (.inl rfl)) notin)
    have b' := hs.unit q y (ne_of_mem_of_not_mem (w.mem.mpr (.inr (.inl rfl))) notin)
    rw [mem_pool,w.col hs,(r.totals hs).2] at no
    have l := hs.lim p y
    have k := hs.lim q y
    have dy : d S X y = -3 := by rw [w.col hs,(r.totals hs).2]; omega
    have rule (b : V) (hb : b ∈ X)
        (hu : ∀ i ∈ Y, i ≠ b → S i x = S i b) : S b y = -1 := by
      rcases w.mem.mp hb with e|e|by'
      · subst b; omega
      · subst b; omega
      have t : d S (Y.erase b) x = d S (Y.erase b) b := by
        refine sum_congr rfl (fun i hi => hu i (mem_of_mem_erase hi) (mem_erase.mp hi).1)
      rw [d_erase S by',d_erase S by',hy b by',hs.diag,(r.totals hs).1,
        r.opposite hs hy by'] at t
      omega
    by_cases xx : x ∈ X
    · have j := rule x xx (fun _ _ _ => rfl)
      have := r.win
      omega
    obtain ⟨b,hu⟩ := h.root hc w.reg xl xx
    have j := rule b hu.1 (fun i hi => hu.2.2 i (w.mem.mpr (.inr (.inr hi))))
    have eq := h.fix hc w.reg hu y
    rw [d_change S hu.1 hu.2.1,dy,j,r.win] at eq
    revert eq
    decide
  intro i hi
  rcases r.mem.mp hi with rfl|rfl|t
  · exact xl
  · exact yl
  exact w.reg.sub (w.mem.mpr (.inr (.inr t)))

theorem Sat.unique (h : Sat S m) (hx : On S m U X) (hz : On S m W Z)
    (hy : Y ∈ copies S (m-2) U) (hw : Y ∈ copies S (m-2) W) : U = W := by
  obtain ⟨B,yb,b⟩ := h.up hx hy
  obtain ⟨D,yd,d'⟩ := h.up hz hw
  obtain ⟨_,cy,st⟩ := mem_copies.mp hy
  have hb := h.big
  have ho := h.odd
  have oy : Odd Y.card := by rw [Nat.odd_iff] at ho ⊢; omega
  have ry := st.reg h.s oy (by omega)
  obtain ⟨p,q,u⟩ := wing h.s b.2.1 yb (by rw [b.1]; omega)
  obtain ⟨x,y,v⟩ := wing h.s d'.2.1 yd (by rw [d'.1]; omega)
  rcases u.both v h.s with bx|dp
  · exact h.eq b d' ((u.contain v ry h.toLaw b.1 bx).trans (by rw [b.2.2]))
  exact (h.eq d' b ((v.contain u ry h.toLaw d'.1 dp).trans (by rw [d'.2.2]))).symm

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X Y U W Z : Finset V} {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem Sat.span (h : Sat S m) (hn : m ≤ Fintype.card V)
    (he : (copies S m univ).card = B m (Fintype.card V)) : Std S univ := by
  classical
  let F := copies S m univ
  let P := F.image (pool S)
  have hb := h.big
  have ho := h.odd
  have reg (X : Finset V) (hx : X ∈ F) : On S m (pool S X) X := by
    obtain ⟨_,cx,sx⟩ := mem_copies.mp hx
    exact ⟨cx,sx.reg h.s (cx.symm ▸ ho) (by omega),rfl⟩
  have rep (U : Finset V) (hu : U ∈ P) : ∃ X, On S m U X := by
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
    exact ⟨X,reg X hx⟩
  have small (U) (hu : U ∈ P) : m ≤ U.card := by
    obtain ⟨X,hx⟩ := rep U hu
    rw [← hx.1]
    exact card_le_card hx.sub
  have can (U) (hu : U ∈ P) : Std S U := by
    obtain ⟨X,hx⟩ := rep U hu
    exact hx.std h
  have cover : F ⊆ P.biUnion (copies S m) := by
    intro X hx
    obtain ⟨_,cx,sx⟩ := mem_copies.mp hx
    exact mem_biUnion.mpr ⟨pool S X,mem_image_of_mem _ hx,
      mem_copies.mpr ⟨(reg X hx).sub,cx,sx⟩⟩
  have lo : B m (Fintype.card V) ≤ ∑ U ∈ P, B m U.card := by
    rw [← he]
    exact ((card_le_card cover).trans card_biUnion_le).trans
      (sum_le_sum fun U _ => copies_le h.s m ho (by omega) U)
  have shadow : P.biUnion (copies S (m-2)) ⊆ copies S (m-2) univ := by
    intro Y hy
    obtain ⟨U,_,hu⟩ := mem_biUnion.mp hy
    exact mem_copies.mpr ⟨subset_univ _,(mem_copies.mp hu).2⟩
  have dis : (P : Set (Finset V)).PairwiseDisjoint (copies S (m-2)) := by
    intro U hu W hw ne
    obtain ⟨X,hx⟩ := rep U hu
    obtain ⟨Z,hz⟩ := rep W hw
    exact disjoint_left.mpr fun _ i j => ne (h.unique hx hz i j)
  have ho' : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  have hi : ∑ U ∈ P, B (m-2) U.card ≤ B (m-2) (Fintype.card V) := by
    have v := copies_le h.s (m-2) ho' (by omega) (univ : Finset V)
    rw [card_univ] at v
    apply le_trans _ ((card_le_card shadow).trans v)
    rw [card_biUnion dis]
    exact sum_le_sum fun U hu => (can U hu).lower _ (by omega)
  have pos : P.Nonempty := by
    have fp : 0 < F.card := by unfold F; rw [he]; exact CrBin.positive hn
    exact (card_pos.mp fp).image _
  by_contra no
  have lt (U) (hu : U ∈ P) : U.card < Fintype.card V := by
    apply lt_of_le_of_ne (card_le_univ U)
    intro e
    have eq := eq_univ_of_card U e
    exact no (eq ▸ can U hu)
  have strong :
      (∑ U ∈ P, B m U.card) * B (m-2) (Fintype.card V) <
        B m (Fintype.card V) * ∑ U ∈ P, B (m-2) U.card := by
    rw [sum_mul,mul_sum]
    exact sum_lt_sum_of_nonempty pos fun U hu => carousel_shadow_ratio hb (small U hu) (lt U hu)
  exact strong.not_ge (Nat.mul_le_mul lo hi)

end Cr

theorem carousel_odd_rigidity {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
    (hs : Cr.Skew S) {m : ℕ} (ho : Odd m) (hb : 5 ≤ m) (hn : m ≤ Fintype.card V) :
    (Cr.copies S m Finset.univ).card = Cr.B m (Fintype.card V) ↔ Cr.Std S Finset.univ := by
  constructor
  · intro he
    exact (Cr.saturated hs ho hb he).span hn he
  intro st
  rw [st.exact_count hs ho (by omega),Finset.card_univ]
