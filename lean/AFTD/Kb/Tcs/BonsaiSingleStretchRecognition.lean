import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiHookRowPunctureWindow
import AFTD.Kb.Tcs.BonsaiLeafPolynomialWindow
import AFTD.Kb.Tcs.BonsaiHookNextCounts
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.G

/-!
# bonsai_single_stretch_recognition

Topic: combinatorics   Node: 386fb4b0ee96

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiments 69852, 69885 and 69886. Strengthening of bonsai_single_stretch_window to an arbitrary competing rooted tree.

For natural n and D, let A and B be two relations on Fin n satisfying is_bonsai_ancestor_order. Assume 6*D+3 < n and 2*(D+1)*2^(4*(D+1))*(3*D+3)^(2*(D+1)*(D+2)) < n−(3*D+2). Assume that there exists x in Fin n such that for each natural j less than n−D some y in Fin n satisfies A x y and (bonsai_descendants A y).card + j = (bonsai_descendants A x).card. Only A has this hypothesis. Assume also that for every natural i ≤ 3*D+2, bonsai_hook_moment A (n−i) = bonsai_hook_moment B (n−i). Then there exists a permutation f of Fin n such that for every x and y, A x y holds if and only if B (f x) (f y) holds.
-/

namespace BonsaiRecognize
open Finset BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 480000
variable {n m s k : ℕ} {A B : Fin n → Fin n → Prop} {x y w v : Fin n}
local notation "D" => bonsai_descendants

def size (A : Fin n → Fin n → Prop) (x : Fin n) := (D A x).card
def occurs (A : Fin n → Fin n → Prop) (k : ℕ) := ∃ x, size A x = k
def cut (A : Fin n → Fin n → Prop) (m : ℕ) :=
  univ.filter (fun p : Fin n × Fin n => (D A p.1 \ D A p.2).card=m)
def seen (A : Fin n → Fin n → Prop) (m : ℕ) := (cut A m).image Prod.snd
def slot (m j : ℕ) := if j ≤ m then j else j-m

lemma pos (ha : is_bonsai_ancestor_order A) (x : Fin n) : 0 < size A x :=
  card_pos.mpr ⟨x,ddroot ha x⟩

lemma le (A : Fin n → Fin n → Prop) (x : Fin n) : size A x ≤ n := by
  simpa [size] using card_le_univ (D A x)

lemma meet (b : n < size A x + size A y) : ¬ Disjoint (D A x) (D A y) := by
  intro h
  have c := card_le_univ (D A x ∪ D A y)
  rw [card_union_of_disjoint h,Fintype.card_fin] at c
  exact b.not_ge c

lemma inside (ha : is_bonsai_ancestor_order A)
    (h : ¬ Disjoint (D A x) (D A y)) (p : size A y ≤ size A x) : D A y ⊆ D A x := by
  rcases bonsai_descendants_comparable ha h with g|g
  · exact (eq_of_subset_of_card_le g p).symm.subset
  exact g

lemma memSeen : w ∈ seen A m ↔ ∃ x, (D A x \ D A w).card = m := by
  simp [seen,cut,Prod.exists]

lemma more (ha : is_bonsai_ancestor_order A) (h : A x y)
    (ne : x ≠ y) (p : 0 < (D A y \ D A w).card) :
    (D A y \ D A w).card < (D A x \ D A w).card := by
  have sub : D A y \ D A w ⊆ (D A x \ D A w).erase x := by
    intro u hu
    obtain ⟨a,b⟩ := mem_sdiff.mp hu
    exact mem_erase.mpr ⟨(mem_erase.mp (dsubset ha h ne a)).1,
      mem_sdiff.mpr ⟨bonsai_descendants_nested ha h a,b⟩⟩
  have q : x ∈ D A x \ D A w := by
    refine mem_sdiff.mpr ⟨ddroot ha _,?_⟩
    intro z
    obtain ⟨u,hu⟩ := card_pos.mp p
    exact (mem_sdiff.mp hu).2 (bonsai_descendants_nested ha (dtop A _ _ z)
      (bonsai_descendants_nested ha h (mem_sdiff.mp hu).1))
  exact (card_le_card sub).trans_lt (card_lt_card (erase_ssubset q))

lemma countSeen (ha : is_bonsai_ancestor_order A) (b : n<2*m) :
    (seen A m).card = (cut A m).card := by
  apply card_image_of_injOn
  rintro ⟨x,u⟩ hx ⟨y,w⟩ hy e
  change u=w at e
  subst u
  have a : (D A x \ D A w).card = m := (mem_filter.mp hx).2
  have c : (D A y \ D A w).card = m := (mem_filter.mp hy).2
  have ax : m ≤ size A x := a.ge.trans (card_le_card sdiff_subset)
  have ay : m ≤ size A y := c.ge.trans (card_le_card sdiff_subset)
  have d : ¬ Disjoint (D A x) (D A y) := meet (by omega)
  obtain ⟨u,i,j⟩ := not_disjoint_iff.mp d
  suffices x=y by rw [this]
  by_contra ne
  rcases ha.2.2.2.2 _ _ _ (dtop A _ _ i) (dtop A _ _ j) with h|h
  · have := more (w:=w) ha h ne (by omega)
    omega
  · have := more (w:=w) ha h (Ne.symm ne) (by omega)
    omega

lemma yes (ha : is_bonsai_ancestor_order A) (b : n < 2*m)
    (occ : occurs A m) (q : occurs A (m+size A w)) : w ∈ seen A m := by
  obtain ⟨x,hx⟩ := q
  apply memSeen.mpr
  by_cases h : Disjoint (D A x) (D A w)
  · obtain ⟨y,hy⟩ := occ
    have sub : D A y ⊆ D A x := inside ha (meet (by omega)) (by omega)
    exact ⟨y,by rw [sdiff_eq_self_of_disjoint (h.mono_left sub)]; exact hy⟩
  · have sub : D A w ⊆ D A x := inside ha h (by omega)
    refine ⟨x,?_⟩
    rw [card_sdiff_of_subset sub]
    change size A x - size A w = m
    omega

lemma seenOccurs (ha : is_bonsai_ancestor_order A) (b : n<2*m)
    (u : n-m < 2*s) (q : occurs A (m+s)) (h : s < size A w)
    (p : w ∈ seen A m) : occurs A (m+size A w) := by
  obtain ⟨x,hx⟩ := memSeen.mp p
  have c : m ≤ size A x := hx.ge.trans (card_le_card sdiff_subset)
  by_cases g : Disjoint (D A x) (D A w)
  · rw [sdiff_eq_self_of_disjoint g] at hx
    change size A x = m at hx
    obtain ⟨v,hv⟩ := q
    have z : size A x + size A w ≤ n := by
      change (D A x).card + (D A w).card ≤ n
      rw [←card_union_of_disjoint g]
      simpa using card_le_univ (D A x ∪ D A w)
    have l : D A x ⊆ D A v := inside ha (meet (by omega)) (by omega)
    have r : D A w ⊆ D A v := inside ha (meet (by omega)) (by omega)
    have a := card_le_card (union_subset l r)
    rw [card_union_of_disjoint g] at a
    change size A x + size A w ≤ size A v at a
    omega
  rcases bonsai_descendants_comparable ha g with g'|g'
  · rw [sdiff_eq_empty_iff_subset.mpr g',card_empty] at hx
    omega
  have t := card_sdiff_of_subset g'
  rw [hx] at t
  have z : size A w ≤ size A x := card_le_card g'
  change m = size A x - size A w at t
  exact ⟨x,by omega⟩

lemma plenty (ha : is_bonsai_ancestor_order A) (h : s < size A x) :
    s ≤ ((D A x).filter (fun z => size A z ≤ s)).card := by
  let U := (D A x).filter (fun y => s < size A y)
  obtain ⟨y,hy,q⟩ := exists_min_image U (size A) ⟨x,mem_filter.mpr ⟨ddroot ha x,h⟩⟩
  obtain ⟨g,b⟩ := mem_filter.mp hy
  have sub : (D A y).erase y ⊆ (D A x).filter (fun z => size A z ≤ s) := by
    intro z hz
    obtain ⟨u,t⟩ := mem_erase.mp hz
    have a := bonsai_descendants_nested ha (dtop A x _ g) t
    refine mem_filter.mpr ⟨a,?_⟩
    by_contra! hh
    exact (q z (mem_filter.mpr ⟨a,hh⟩)).not_gt (dlt ha (dtop A _ _ t) u.symm)
  have c := card_erase_add_one (ddroot ha y)
  change ((D A y).erase y).card + 1 = size A y at c
  exact le_trans (by omega) (card_le_card sub)

lemma uniqueLarge (ha : is_bonsai_ancestor_order A) (b : n<2*m)
    (f : (seen A m).card < 2*s)
    (r : ∀ i, m ≤ i → i ≤ m+s → occurs A i)
    (a : x ∉ seen A m) (c : y ∉ seen A m) (e : size A x = size A y) : x=y := by
  have lo (w : Fin n) (p : size A w ≤ s) : w ∈ seen A m :=
    yes ha b (r _ le_rfl (by omega)) (r _ (by omega) (by omega))
  have g : s < size A x := lt_of_not_ge fun h => a (lo _ h)
  have h : s < size A y := lt_of_not_ge fun h => c (lo _ h)
  have d : ¬ Disjoint (D A x) (D A y) := by
    intro dis
    let P := fun z => size A z ≤ s
    have sub : (D A x).filter P ∪ (D A y).filter P ⊆ seen A m := by
      intro z hz
      rcases mem_union.mp hz with u|u <;> exact lo z (mem_filter.mp u).2
    have k := card_le_card sub
    rw [card_union_of_disjoint (dis.mono (filter_subset P _) (filter_subset P _))] at k
    have v := Nat.add_le_add (plenty ha g) (plenty ha h)
    exact f.not_ge (by rw [two_mul]; exact v.trans k)
  exact bonsai_descendants_injective ha (eq_of_subset_of_card_le (inside ha d e.ge) e.le).symm

lemma onto (ha : is_bonsai_ancestor_order A) (b : n<2*m)
    (u : n-m < 2*s)
    (r : ∀ i, s < i → i ≤ m+s → occurs A i) (lt : s < m) :
    (cut A m).card ≤ n-m := by
  have sub : Ioc 0 m ⊆ (seen A m)ᶜ.image (fun w => slot m (size A w)) := by
    intro j hj
    obtain ⟨p,q⟩ := mem_Ioc.mp hj
    by_cases e : occurs A (m+j)
    · obtain ⟨w,hw⟩ := e
      refine mem_image.mpr ⟨w,mem_compl.mpr (fun g => ?_),by simp [slot,hw,show ¬ m+j ≤ m by omega]⟩
      obtain ⟨x,hx⟩ := seenOccurs ha b u (r _ (by omega) le_rfl) (by omega : s < size A w) g
      have := le A x
      omega
    · have z : s < j := lt_of_not_ge fun h => e (r _ (by omega) (by omega))
      obtain ⟨w,hw⟩ := r j z (by omega)
      refine mem_image.mpr ⟨w,mem_compl.mpr (fun g => ?_),by simp [slot,hw,q]⟩
      have k := seenOccurs ha b u (r _ (by omega) le_rfl) (by omega : s < size A w) g
      rw [hw] at k
      exact e k
  have h := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ioc,Nat.sub_zero,card_compl,Fintype.card_fin,countSeen ha b] at h
  obtain ⟨v,hv⟩ := r _ lt (by omega : m ≤ m+s)
  have := le A v
  omega

lemma force (ha : is_bonsai_ancestor_order A) (b : n<2*m)
    (u : n-m < 2*s) (t : m+s ≤ n)
    (r : ∀ i, m ≤ i → i ≤ m+s → occurs A i)
    (cutBound : (cut A m).card ≤ n-m) :
    ∀ i, n-m < i → i ≤ m → occurs A i := by
  let S := (seen A m)ᶜ
  let f := fun w => slot m (size A w)
  have fr : (seen A m).card < 2*s := by rw [countSeen ha b]; omega
  have g (x) (a : x ∈ S) (y) (c : y ∈ S) : size A x ≠ m+size A y :=
    fun e => mem_compl.mp c (yes ha b (r _ le_rfl (by omega)) ⟨x,e⟩)
  have inj : Set.InjOn f S := by
    intro x a y c eq
    apply uniqueLarge ha b fr r (mem_compl.mp a) (mem_compl.mp c)
    have p := g x a y c
    have q := g y c x a
    unfold f slot at eq
    split_ifs at eq <;> omega
  have sub : S.image f ⊆ Ioc 0 m := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    have l := le A x
    have := pos ha x
    apply mem_Ioc.mpr
    unfold f slot
    split_ifs <;> omega
  have e : S.image f = Ioc 0 m := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj,Nat.card_Ioc,Nat.sub_zero]
    unfold S
    rw [card_compl,Fintype.card_fin,countSeen ha b]
    omega
  intro i p q
  have z : i ∈ S.image f := e.symm ▸ mem_Ioc.mpr ⟨by omega,q⟩
  obtain ⟨x,_,h⟩ := mem_image.mp z
  refine ⟨x,?_⟩
  have := le A x
  unfold f slot at h
  split_ifs at h <;> omega

lemma fringe (A : Fin n → Fin n → Prop) (j : ℕ) :
    occurs A j ↔ 0 < bonsai_fringe_count A j := by
  simp [occurs, bonsai_fringe_count, card_pos, Finset.Nonempty,size]

lemma recognize (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (big : 4*k+2 < n)
    (h : ∃ x, run A (n-k) x)
    (eq : ∀ j, n-(2*k+1) ≤ j → j ≤ n → bonsai_hook_row A j = bonsai_hook_row B j) :
    ∃ y, run B (n-(3*k+1)) y := by
  let m := n-(2*k+1)
  let s := k+1
  have b : n < 2*m := by unfold m; omega
  have sm : s < m := by unfold s m; omega
  have t : m+s = n-k := by unfold s m; omega
  have u : n-m < 2*s := by unfold s m; omega
  have r : ∀ i, s < i → i ≤ m+s → occurs A i := by
    intro i p q
    obtain ⟨x,hx⟩ := h
    have sz : n-k ≤ size A x := (runBounds ha hx (by omega)).1
    have := le A x
    change k+1 < i at p
    obtain ⟨y,_,g⟩ := hx (size A x-i) (by omega)
    change size A y+(size A x-i) = size A x at g
    exact ⟨y,by omega⟩
  have w := bonsai_hook_row_puncture_window eq
  have rb : ∀ i, m ≤ i → i ≤ m+s → occurs B i := by
    intro i a c
    rw [fringe,←(w i a (by omega)).1,←fringe]
    exact r i (by omega) c
  have z : (cut B m).card ≤ n-m := by
    have e : (cut A m).card = (cut B m).card := (w m le_rfl (by omega)).2
    rw [←e]
    exact onto ha b u r sm
  have f := force hb b u (by omega) rb z
  obtain ⟨v,hv⟩ := rb _ (by omega) (le_refl (m+s))
  refine ⟨v,?_⟩
  intro j hj
  have h0 : n-m < size B v-j := by unfold m at *; omega
  have p : occurs B (size B v-j) := by
    by_cases l : size B v-j ≤ m
    · exact f _ h0 l
    exact rb _ (by omega) (by omega)
  obtain ⟨y,hy⟩ := p
  have sub : D B y ⊆ D B v := inside hb (meet (by omega)) (by omega)
  exact ⟨y,dtop B v _ (sub (ddroot hb y)),by change size B y+j = size B v; omega⟩

lemma leafCount (ha : is_bonsai_ancestor_order A) :
    {x | ∀ y, A x y → x=y}.ncard = bonsai_fringe_count A 1 := by
  unfold bonsai_fringe_count
  rw [←Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,Finset.mem_coe,mem_filter,mem_univ,true_and]
  constructor
  · intro p
    exact card_eq_one.mpr ⟨x, Finset.ext fun y => by
      simp only [mem_singleton,bonsai_descendants_mem]
      exact ⟨fun h => (p y h).symm,by rintro rfl; exact ha.1 _⟩⟩
  · intro c y p
    have hx := ddroot ha x
    have hy := (bonsai_descendants_mem _ _ _).mpr p
    obtain ⟨z,hz⟩ := card_eq_one.mp c
    rw [hz,mem_singleton] at hx hy
    exact hx.trans hy.symm

lemma leafEq (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (big : 2 ≤ n) (eq : bonsai_hook_moment A (n-1) = bonsai_hook_moment B (n-1)) :
    {x | ∀ y, A x y → x=y}.ncard = {x | ∀ y, B x y → x=y}.ncard := by
  rw [leafCount ha,leafCount hb]
  obtain ⟨x,hx⟩ := ha.2.2.2.1
  obtain ⟨y,hy⟩ := hb.2.2.2.1
  let e := Equiv.swap x y
  have ey : e x = y := Equiv.swap_apply_left _ _
  have root {C : Fin n → Fin n → Prop} (hc : is_bonsai_ancestor_order C)
      {v : Fin n} (hr : ∀ u, C v u) (z : Fin n) (l : n-1 < (D C z).card) : z=v := by
    by_contra h
    have := dlt hc (hr z) (Ne.symm h)
    have t : (D C v).card ≤ n := le C v
    omega
  refine (bonsai_hook_next_counts (k:=1) ha hb (by omega) (by omega) (by omega) e ?_ eq).1
  intro z h
  have a := pos ha z
  have b := pos hb (e z)
  unfold size at a b
  have w : z=x := by
    rcases h with h|h|h|h
    · omega
    · exact root ha hx z h
    · omega
    · exact e.injective ((root hb hy _ h).trans ey.symm)
  rw [w,ey]
  exact fun u => iff_of_true (hx u) (hy (e u))

end
end BonsaiRecognize

theorem bonsai_single_stretch_recognition {n D : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : 6*D+3 < n)
    (large : 2*(D+1)*2^(4*(D+1))*(3*D+3)^(2*(D+1)*(D+2)) < n-(3*D+2))
    (p : ∃ x, ∀ j < n-D, ∃ y, A x y ∧
      (bonsai_descendants A y).card+j = (bonsai_descendants A x).card)
    (he : ∀ i ≤ 3*D+2, bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∃ f : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (f x) (f y) := by
  have kn : n-D+D=n := by omega
  obtain ⟨_,_,v,_⟩ := BonsaiLong.extract ha (by omega) kn p
  have l := BonsaiLong.smallLeaf v kn
  have lb := (BonsaiRecognize.leafEq ha hb (by omega) (he 1 (by omega))).symm.le.trans l
  have raw := bonsai_leaf_polynomial_window ha hb l lb large he
  have r := BonsaiRecognize.recognize (k:=D) ha hb (by omega) p (by
    intro j a b
    have e := raw (n-j) (by omega)
    rwa [Nat.sub_sub_self b] at e)
  have eq : n-(3*D+1)+(3*D+1)=n := by omega
  obtain ⟨x,hx⟩ := p
  obtain ⟨T,L,t,c⟩ := BonsaiLong.extract ha (by omega) eq
    ⟨x,fun j hj => hx j (by omega)⟩
  obtain ⟨V,M,u,d⟩ := BonsaiLong.extract hb (by omega) eq r
  exact BonsaiLong.isomorph ha hb (BonsaiLong.high ha hb eq (by omega) t u c d raw)
