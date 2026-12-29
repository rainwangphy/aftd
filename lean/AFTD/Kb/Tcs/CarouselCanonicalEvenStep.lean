import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.Tcs.CarouselPoolLine
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# carousel_canonical_even_step

Topic: combinatorics   Node: 9a64bc57070d

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

For odd m at least three, twice the count of canonical carousels of order m+1 is at most the count at order m times the number of unused vertices. Equality holds in every canonical host.
-/

/-
An odd alternating ordering gives opposite columns away from their two
endpoints at each cyclic gap, including the one from the last rank to
zero. The consecutive column sums are negatives of one another, so odd
periodicity makes every sum vanish. Reversing the ranks gives the
alternating ordering for the opposite tournament.
-/

namespace CrShape
open Cr Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {X : Finset V} {f : V → ℕ}

omit [DecidableEq V] in
lemma opposite (hs : Skew S) (st : StdAt S X f) : Cr.Std (-S) X := by
  refine ⟨fun i => X.card-1-f i,⟨⟨?_⟩,?_⟩⟩
  · ext k
    constructor
    · intro hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      have := st.toRank.lt hi
      exact mem_range.mpr (by omega)
    · intro hk
      have ku := mem_range.mp hk
      obtain ⟨i,hi,e⟩ := st.toRank.atIdx (X.card-1-k) (by omega)
      exact mem_image.mpr ⟨i,hi,by omega⟩
  · intro i hi j hj h
    have a := st.toRank.lt hi
    have b := st.toRank.lt hj
    change X.card-1-f i < X.card-1-f j at h
    change -S i j = alt (X.card-1-f i) (X.card-1-f j)
    rw [hs.skew i j,neg_neg,st.edge j hj i hi (by omega)]
    unfold alt
    split_ifs <;> omega

omit [DecidableEq V] in
lemma step (hs : Skew S) (st : StdAt S X f) (ho : Odd X.card) (h3 : 3 ≤ X.card)
    {a b : V} (ha : a ∈ X) (hb : b ∈ X)
    (succ : f b = f a + 1 ∨ f a + 1 = X.card ∧ f b = 0) : Gap S X a b := by
  obtain ⟨r,odd⟩ := ho
  refine ⟨ha,hb,?_,?_⟩
  · rcases succ with ab|⟨aend,bstart⟩
    · rw [hs.skew b a, st.edge a ha b hb (by omega)]
      unfold alt
      split_ifs <;> omega
    · rw [st.edge b hb a ha (by omega)]
      unfold alt
      split_ifs <;> omega
  · intro v hv va vb
    have x := st.toRank.ne hv ha va
    have y := st.toRank.ne hv hb vb
    have z := st.toRank.lt hv
    rcases succ with ab|⟨aend,bstart⟩
    · rcases lt_or_gt_of_ne x with l|l
      · rw [st.edge v hv a ha l,st.edge v hv b hb (by omega)]
        unfold alt
        split_ifs <;> omega
      · rw [hs.skew v a,hs.skew v b,st.edge a ha v hv l,st.edge b hb v hv (by omega)]
        unfold alt
        split_ifs <;> omega
    · rw [hs.skew v b,st.edge v hv a ha (by omega),st.edge b hb v hv (by omega)]
      unfold alt
      split_ifs <;> omega

lemma cyclic (hs : Skew S) (st : Cr.Std S X) (ho : Odd X.card) (h3 : 3 ≤ X.card) :
    Cr.Circle S X := by
  obtain ⟨f,r⟩ := st
  have pos : 0 < X.card := by omega
  choose g mem idx using fun i : ℕ => r.toRank.atIdx (i % X.card) (Nat.mod_lt _ pos)
  refine ⟨g,?_,?_,?_⟩
  · intro i
    apply r.toRank.inj (mem _) (mem _)
    rw [idx,idx,Nat.add_mod_right]
  · ext v
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem i
    · intro hv
      have lt := r.toRank.lt hv
      refine mem_image.mpr ⟨f v,mem_range.mpr lt,r.toRank.inj (mem _) hv ?_⟩
      rw [idx,Nat.mod_eq_of_lt lt]
  · intro i
    refine step hs r ho h3 (mem i) (mem (i+1)) ?_
    have lt := Nat.mod_lt i pos
    have modstep : (i+1) % X.card = (i % X.card + 1) % X.card :=
      (Nat.mod_add_mod _ _ _).symm
    rw [idx i,idx (i+1),modstep]
    by_cases h : i % X.card + 1 < X.card
    · exact .inl (Nat.mod_eq_of_lt h)
    · have e : i % X.card + 1 = X.card := by omega
      exact .inr ⟨e,by rw [e,Nat.mod_self]⟩

lemma gap_sum (hs : Skew S) {a b : V} (g : Gap S X a b) :
    d S X a + d S X b = 0 := by
  have hb : b ∈ X.erase a := mem_erase.mpr ⟨(g.ne hs).symm,g.2.1⟩
  have e : d S ((X.erase a).erase b) a = -d S ((X.erase a).erase b) b := by
    unfold d
    rw [← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i hi
    obtain ⟨ib,hi⟩ := mem_erase.mp hi
    obtain ⟨ia,hi⟩ := mem_erase.mp hi
    exact g.2.2.2 i hi ia ib
  rw [d_erase S hb a,d_erase S hb b,d_erase S g.1 a,d_erase S g.1 b,
    hs.diag a,hs.diag b,hs.skew a b] at e
  omega

lemma regular (hs : Skew S) (hc : Cr.Circle S X) (ho : Odd X.card) : Reg S X := by
  obtain ⟨g,per,img,gaps⟩ := hc
  let p := fun i => d S X (g i)
  have adj (i) : p i + p (i+1) = 0 := gap_sum hs (gaps i)
  have two (i k : ℕ) : p (i+2*k) = p i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := adj (i+2*k)
      have b := adj (i+2*k+1)
      rw [show i+2*(k+1) = i+2*k+1+1 by omega]
      omega
  obtain ⟨k,hk⟩ := ho
  intro v hv
  have hx : v ∈ (range X.card).image g := by rw [img]; exact hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have back : p (i+2*k+1) = p i := by
    unfold p
    rw [show i+2*k+1 = i+X.card by omega, per i]
  have a := adj (i+2*k)
  rw [two i k,back] at a
  change p i = 0
  omega

end CrShape

theorem carousel_odd_shape {V : Type} [DecidableEq V] {S : V → V → ℤ}
    (hs : Cr.Skew S) {X : Finset V} (st : Cr.Std S X) (ho : Odd X.card) (h3 : 3 ≤ X.card) :
    Cr.Shape S X := by
  have hc := CrShape.cyclic hs st ho h3
  obtain ⟨_,ord⟩ := st
  exact ⟨CrShape.regular hs hc ho, hc,
    CrShape.cyclic hs.opp (CrShape.opposite hs ord) ho h3⟩

open Finset in
set_option maxHeartbeats 1200000 in
theorem carousel_even_transfer {V : Type} [DecidableEq V] (S : V → V → ℤ)
    (m : ℕ) (U : Finset V)
    (del : ∀ Y ∈ Cr.copies S (m+1) U, (Cr.copies S m Y).card = 2) :
    2 * (Cr.copies S (m+1) U).card ≤ (U.card-m) * (Cr.copies S m U).card ∧
    ((∀ X ∈ Cr.copies S m U, ∀ y ∈ U, y ∉ X → Cr.Std S (insert y X)) →
      2 * (Cr.copies S (m+1) U).card = (U.card-m) * (Cr.copies S m U).card) := by
  classical
  let A := Cr.copies S m U
  let B := Cr.copies S (m+1) U
  let D := fun X : Finset V => B.filter fun Y => X ⊆ Y
  let E := fun X : Finset V => (U \ X).image fun y => insert y X
  have small (X) (hx : X ∈ A) : X ⊆ U ∧ X.card = m ∧ Cr.Std S X := by
    simpa only [A,Cr.mem_copies] using hx
  have large (Y) (hy : Y ∈ B) : Y ⊆ U ∧ Y.card = m+1 ∧ Cr.Std S Y := by
    simpa only [B,Cr.mem_copies] using hy
  have fiber (Y) (hy : Y ∈ B) :
      Cr.copies S m Y = A.filter (fun X => X ⊆ Y) := by
    ext X
    simp only [A,mem_filter,Cr.mem_copies]
    exact ⟨fun h => ⟨⟨h.1.trans (large Y hy).1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have count : 2 * B.card = ∑ X ∈ A, (D X).card := by
    calc
      _ = ∑ Y ∈ B, (Cr.copies S m Y).card := by
        rw [sum_const_nat del,mul_comm]
      _ = ∑ Y ∈ B, (A.filter fun X => X ⊆ Y).card :=
        sum_congr rfl fun Y hy => congrArg Finset.card (fiber Y hy)
      _ = _ := by
        have e : (∑ Y ∈ B, ∑ X ∈ A, if X ⊆ Y then (1:ℕ) else 0) =
            ∑ X ∈ A, ∑ Y ∈ B, if X ⊆ Y then (1:ℕ) else 0 := sum_comm
        simpa only [D,sum_boole,Nat.cast_id] using e
  have size (X) (hx : X ∈ A) : (E X).card = U.card-m := by
    have inj : Set.InjOn (fun y => insert y X) (↑(U \ X)) := by
      intro y hy z _ e
      change insert y X = insert z X at e
      have h : y ∈ insert z X := by rw [← e]; exact mem_insert_self _ _
      exact (mem_insert.mp h).resolve_right (mem_sdiff.mp hy).2
    unfold E
    rw [card_image_iff.mpr inj,card_sdiff_of_subset (small X hx).1,(small X hx).2.1]
  have total : (U.card-m) * A.card = ∑ X ∈ A, (E X).card := by
    rw [sum_const_nat size,mul_comm]
  have sub (X) (hx : X ∈ A) : D X ⊆ E X := by
    intro Y hy
    obtain ⟨yb,xy⟩ := mem_filter.mp hy
    obtain ⟨yu,cy,_⟩ := large Y yb
    have cx := (small X hx).2.1
    obtain ⟨y,h⟩ := sdiff_nonempty_of_card_lt_card (show X.card < Y.card by omega)
    obtain ⟨mem,out⟩ := mem_sdiff.mp h
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨yu mem,out⟩,?_⟩
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem,xy⟩)
    rw [card_insert_of_notMem out]
    omega
  constructor
  · exact count.le.trans ((sum_le_sum fun X hx => card_le_card (sub X hx)).trans total.ge)
  intro all
  have eq (X) (hx : X ∈ A) : D X = E X := by
    refine Subset.antisymm (sub X hx) ?_
    intro Y hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨yu,out⟩ := mem_sdiff.mp hy'
    refine mem_filter.mpr ⟨?_,subset_insert _ _⟩
    simp only [B,Cr.mem_copies]
    exact ⟨insert_subset_iff.mpr ⟨yu,(small X hx).1⟩,
      by rw [card_insert_of_notMem out,(small X hx).2.1],all X hx y yu out⟩
  exact count.trans ((sum_congr rfl fun X hx => congrArg Finset.card (eq X hx)).trans total.symm)

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {X Y U : Finset V}
  {a b c e u v z : V} {m : ℕ} {f : V → ℕ}

theorem Rank.trim (_hu : a ∈ U) (lt : ∀ i ∈ U.erase a, f i < (U.erase a).card)
    (inj : ∀ i ∈ U.erase a, ∀ j ∈ U.erase a, f i = f j → i = j) :
    Rank (U.erase a) f := by
  refine ⟨eq_of_subset_of_card_le (fun y hy => ?_) ?_⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (lt i hi)
  have h : Set.InjOn f ((U.erase a) : Set V) := fun i hi j hj => inj i hi j hj
  rw [card_image_iff.mpr h,card_range]

theorem StdAt.drop_first (r : StdAt S U f) (ha : a ∈ U) (fa : f a = 0) :
    Std S (U.erase a) := by
  have le (i : V) (hi : i ∈ U.erase a) : 1 ≤ f i := by
    have t := r.toRank.ne (mem_of_mem_erase hi) ha (mem_erase.mp hi).1
    omega
  refine ⟨fun i => f i-1,⟨Rank.trim ha ?_ ?_,?_⟩⟩
  · intro i hi
    have := r.toRank.lt (mem_of_mem_erase hi)
    have := le i hi
    have := card_erase_add_one ha
    omega
  · intro i hi j hj eq
    refine r.toRank.inj (mem_of_mem_erase hi) (mem_of_mem_erase hj) ?_
    have li := le i hi
    have lj := le j hj
    omega
  · intro i hi j hj lt
    have li := le i hi
    have lj := le j hj
    rw [r.edge i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) (by omega),
      ← alt_shift (f i-1) (f j-1) 1,Nat.sub_add_cancel li,Nat.sub_add_cancel lj]

theorem StdAt.drop_last (r : StdAt S U f) (hb : b ∈ U) (fb : f b + 1 = U.card) :
    Std S (U.erase b) := by
  refine ⟨f,⟨Rank.trim hb ?_ ?_,?_⟩⟩
  · intro i hi
    have := r.toRank.lt (mem_of_mem_erase hi)
    have := card_erase_add_one hb
    have := r.toRank.ne (mem_of_mem_erase hi) hb (mem_erase.mp hi).1
    omega
  · exact fun _ hi _ hj => r.toRank.inj (mem_of_mem_erase hi) (mem_of_mem_erase hj)
  · exact fun _ hi _ hj => r.edge _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj)

theorem Std.ends (st : Std S U) (hs : Skew S) (he : Even U.card) (hb : 2 ≤ U.card) :
    ∃ a b, Twin S U a b ∧ Std S (U.erase a) ∧ Std S (U.erase b) := by
  obtain ⟨f,r⟩ := st
  obtain ⟨a,ha,fa⟩ := r.toRank.atIdx (U.card-1) (by omega)
  obtain ⟨b,hb',fb⟩ := r.toRank.atIdx 0 (by omega)
  have h : f a % 2 = 1 := by rw [Nat.even_iff] at he; omega
  refine ⟨a,b,⟨ha,hb',?_,?_⟩,r.drop_last ha (by omega),r.drop_first hb' fb⟩
  · rw [hs.skew a b,r.edge _ hb' _ ha (by omega),fb,alt,h]; decide
  intro i hi ia ib
  have ca := r.toRank.ne hi ha ia
  have cb := r.toRank.ne hi hb' ib
  have fi := r.toRank.lt hi
  rw [hs.skew i b,r.edge b hb' i hi (by omega),r.edge i hi a ha (by omega)]
  unfold alt
  split_ifs <;> omega

theorem Reg.drop_any (hr : Reg S U) (hs : Skew S) (cl : Clean S U) (ha : a ∈ U) :
    Std S (U.erase a) := by
  obtain ⟨f,s,r,fa⟩ := cl.start hs ha
  exact (hr.stdAt hs r).drop_first ha fa

theorem Reg.add_std (hr : Reg S X) (hs : Skew S) (cl : Clean S (insert z X))
    (hz : z ∉ X) : Std S (insert z X) := by
  have touch {a b : V} (p : Twin S (insert z X) a b) : a = z ∨ b = z := by
    by_contra! no
    exact hr.apart hs ((mem_insert.mp p.l).resolve_left no.1)
      ((mem_insert.mp p.r).resolve_left no.2) (hs.ne p.win)
      (fun _ hy => p.same _ (mem_insert_of_mem hy))
  refine cl.std hs (insert_nonempty _ _) ?_
  intro a b c e p q
  have ne := hs.ne p.win
  have nf := hs.ne q.win
  have sameleft (ac : a = c) : b = e := by
    subst c
    by_contra hne
    have s := p.same e q.r nf.symm (Ne.symm hne)
    have t := q.same b p.r ne.symm hne
    rw [hs.skew e b,hs.skew e a,q.win] at s
    rw [hs.skew b a,p.win] at t
    omega
  have sameright (be : b = e) : a = c := by
    subst e
    by_contra hne
    have s := p.same c q.l (Ne.symm hne) nf
    have t := q.same a p.l hne ne
    rw [hs.skew c a,q.win] at s
    rw [p.win] at t
    omega
  have middle {i j : V} (r : Twin S (insert z X) i z) (t : Twin S (insert z X) z j) : False := by
    have iz := hs.ne r.win
    have jz := (hs.ne t.win).symm
    have ij : i ≠ j := by
      intro e
      subst j
      have u := r.win
      rw [hs.skew i z,t.win] at u
      omega
    refine hr.apart hs ((mem_insert.mp r.l).resolve_left iz)
      ((mem_insert.mp t.r).resolve_left jz) ij ?_
    intro y hy yi yj
    have yz := ne_of_mem_of_not_mem hy hz
    exact (t.same y (mem_insert_of_mem hy) yz yj).trans (r.same y (mem_insert_of_mem hy) yi yz)
  rcases touch p with pa|pb <;> rcases touch q with qc|qe
  · exact ⟨pa.trans qc.symm,sameleft (pa.trans qc.symm)⟩
  · subst a; subst e; exact (middle q p).elim
  · subst b; subst c; exact (middle p q).elim
  · exact ⟨sameright (pb.trans qe.symm),pb.trans qe.symm⟩

theorem Reg.plus_dup (hr : Reg S X) (hs : Skew S) (ho : Odd X.card) (hp : 1 ≤ X.card)
    (cl : Clean S (insert z X)) (hz : z ∉ X) : ∃ a, Dup S X a z := by
  have card := card_insert_of_notMem hz
  have he : Even (insert z X).card := by rw [card,Nat.even_add_one,Nat.not_even_iff_odd]; exact ho
  obtain ⟨a,b,p,_,_⟩ := (hr.add_std hs cl hz).ends hs he (by omega)
  by_cases za : a = z
  · subst a
    have by' := (mem_insert.mp p.r).resolve_left (hs.ne p.win).symm
    exact ⟨b,by',hz,fun i hi ib =>
      (p.same i (mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi hz) ib).symm⟩
  have ax := (mem_insert.mp p.l).resolve_left za
  by_cases zb : b = z
  · subst b
    exact ⟨a,ax,hz,fun i hi ia => p.same i (mem_insert_of_mem hi) ia (ne_of_mem_of_not_mem hi hz)⟩
  exact (hr.apart hs ax ((mem_insert.mp p.r).resolve_left zb) (hs.ne p.win)
    (fun _ hi => p.same _ (mem_insert_of_mem hi))).elim

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {X Y U : Finset V}
  {a b c e u v z : V} {m : ℕ} {f : V → ℕ}

theorem Std.reg (r : Std S U) (hs : Skew S) (ho : Odd U.card) (hb : 3 ≤ U.card) :
    Reg S U := (carousel_odd_shape hs r ho hb).1

theorem Std.reduce (r : Std S U) (hs : Skew S) (hy : Y ⊆ U) (hr : Reg S Y)
    (hk : 3 ≤ U.card) (ht : Y.card < U.card) :
    ∃ a ∈ U, Y ⊆ U.erase a ∧ Std S (U.erase a) := by
  have drop (i : V) (hi : i ∉ Y) : Y ⊆ U.erase i :=
    fun _ hz => mem_erase.mpr ⟨ne_of_mem_of_not_mem hz hi,hy hz⟩
  rcases Nat.even_or_odd U.card with he|ho
  · obtain ⟨a,b,p,aa,bb⟩ := r.ends hs he (by omega)
    by_cases ay : a ∈ Y
    · have by' : b ∉ Y := fun by' => hr.apart hs ay by' (hs.ne p.win)
        (fun i hi => p.same i (hy hi))
      exact ⟨b,p.r,drop b by',bb⟩
    exact ⟨a,p.l,drop a ay,aa⟩
  have no : ¬U ⊆ Y := fun h => ht.not_ge (card_le_card h)
  obtain ⟨a,ha,ay⟩ := not_subset.mp no
  exact ⟨a,ha,drop a ay,(r.reg hs ho hk).drop_any hs (r.clean hs) ha⟩

theorem Std.extend (r : Std S U) (hs : Skew S) (hy : Y ⊆ U) (hr : Reg S Y)
    (hk : 3 ≤ m) (ht : Y.card ≤ m) (hu : m ≤ U.card) :
    ∃ X, Y ⊆ X ∧ X ⊆ U ∧ X.card = m ∧ Std S X := by
  induction n : U.card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hn : m = U.card
    · exact ⟨U,hy,Subset.rfl,hn.symm,r⟩
    obtain ⟨a,ha,ya,st⟩ := r.reduce hs hy hr (by omega) (by omega)
    have l := card_erase_add_one ha
    obtain ⟨X,yx,xu,xm,sx⟩ := ih (U.erase a).card (by omega) st ya (by omega) rfl
    exact ⟨X,yx,xu.trans (erase_subset _ _),xm,sx⟩

theorem same_erase (hy : Y ⊆ U) (hc : Y.card + 1 = U.card) (ha : a ∈ U)
    (hn : a ∉ Y) : Y = U.erase a := by
  apply eq_of_subset_of_card_le (fun _ h => mem_erase.mpr ⟨ne_of_mem_of_not_mem h hn,hy h⟩)
  have := card_erase_add_one ha
  omega

theorem Std.two (r : Std S U) (hs : Skew S) (ho : Odd m) (hb : 3 ≤ m)
    (hc : U.card = m+1) : (copies S m U).card = 2 := by
  have he : Even U.card := by rw [hc,Nat.even_add_one,Nat.not_even_iff_odd]; exact ho
  obtain ⟨a,b,p,aa,bb⟩ := r.ends hs he (by omega)
  have size (i : V) (hi : i ∈ U) : (U.erase i).card = m := by
    have := card_erase_add_one hi
    omega
  have eq : copies S m U = {U.erase a,U.erase b} := by
    ext Y
    rw [mem_copies,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hy,hc',ry⟩
      have reg := ry.reg hs (hc'.symm ▸ ho) (by omega)
      by_cases ay : a ∈ Y
      · have by' : b ∉ Y := fun by' => reg.apart hs ay by' (hs.ne p.win)
          (fun _ hi => p.same _ (hy hi))
        exact .inr (same_erase hy (by omega) p.r by')
      exact .inl (same_erase hy (by omega) p.l ay)
    rintro (rfl|rfl)
    · exact ⟨erase_subset _ _,size _ p.l,aa⟩
    exact ⟨erase_subset _ _,size _ p.r,bb⟩
  have diff : U.erase a ≠ U.erase b := by
    intro e
    have t : a ∈ U.erase b := mem_erase.mpr ⟨hs.ne p.win,p.l⟩
    rw [← e] at t
    exact notMem_erase _ _ t
  rw [eq,card_pair diff]

theorem Std.even_eq (r : Std S U) (hs : Skew S) (ho : Odd m) (hb : 3 ≤ m) :
    2 * (copies S (m+1) U).card = (U.card-m) * (copies S m U).card := by
  apply (carousel_even_transfer S m U (fun _ hy => (mem_copies.mp hy).2.2.two hs ho hb
    (mem_copies.mp hy).2.1)).2
  intro X hx y hy yx
  obtain ⟨xu,hc,st⟩ := mem_copies.mp hx
  exact (st.reg hs (hc.symm ▸ ho) (by omega)).add_std hs
    ((r.clean hs).sub (insert_subset hy xu)) yx

theorem even_le (S : V → V → ℤ) (hs : Skew S) (ho : Odd m) (hb : 3 ≤ m) (U : Finset V) :
    2 * (copies S (m+1) U).card ≤ (U.card-m) * (copies S m U).card :=
  (carousel_even_transfer S m U (fun _ hy => (mem_copies.mp hy).2.2.two hs ho hb
    (mem_copies.mp hy).2.1)).1

end Cr

theorem carousel_canonical_even_step {V : Type} [DecidableEq V] {S : V → V → ℤ}
    (hs : Cr.Skew S) {m : ℕ} (ho : Odd m) (hb : 3 ≤ m) (U : Finset V) :
    2 * (Cr.copies S (m+1) U).card ≤ (U.card-m) * (Cr.copies S m U).card ∧
    (Cr.Std S U → 2 * (Cr.copies S (m+1) U).card = (U.card-m) * (Cr.copies S m U).card) := by
  exact ⟨Cr.even_le S hs ho hb U,fun st => st.even_eq hs ho hb⟩
