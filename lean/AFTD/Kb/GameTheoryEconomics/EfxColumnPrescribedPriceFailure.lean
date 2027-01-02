import AFTD.Prelude

/-!
# efx_column_prescribed_price_failure

Topic: fair_division   Node: bd5077669a32

Provenance: helper lemma. OP-7, IN-4034. Steps 84, 86 and 87, with the earlier column test. Compare arXiv:2001.09838 Theorem 4.4 for ratio at most two, arXiv:2612.45371 Sections 4 and 7 and the n+5 result at https://github.com/jb11206/EFX_five-more-goods-than-agents. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103203, 103209 and 103251.

In the explicit three-row five-good market EfxSweepFail.price restricted to goods zero through four, the minimum maximum deletion in row 0 on an EFX partition by the two other rows is 31, and it is 38 for row 2. Give good 5 value zero in row 1 and natural values at least 31 and 38 in rows 0 and 2 respectively. No complete EFX allocation can give good 5 to row 1.
-/

set_option maxHeartbeats 1400000
set_option maxHeartbeats 180000
namespace EfxSweepFail
open Finset

abbrev Agent := Fin 3
abbrev Item := Fin 6
abbrev Bag := Finset Item

def reg : Bag := {0,1,2,3,4}

def price (a b : ℕ) (i : Agent) (x : Item) : ℕ :=
  if i = 0 then
    if x = 5 then a else if x = 4 then 18 else if x = 3 then 13 else if x = 2 then 11 else 19
  else if i = 1 then
    if x = 5 then 0 else if x = 4 then 15 else if x = 3 then 14 else if x = 2 then 18
    else if x = 1 then 16 else 19
  else
    if x = 5 then b else if x = 3 then 20 else if x = 2 then 16 else if x = 0 then 18 else 19

def pay (a b : ℕ) (i : Agent) (S : Bag) : ℕ := ∑ x ∈ S, price a b i x

def pass (a b : ℕ) (i : Agent) (P Q : Bag) : Prop :=
  ∀ x ∈ Q, pay a b i (Q.erase x) ≤ pay a b i P

def cut (j k : Agent) (P Q : Bag) : Prop :=
  Disjoint P Q ∧ P ∪ Q = reg ∧ pass 0 0 j P Q ∧ pass 0 0 k Q P

def ceilingAt (i : Agent) (P Q : Bag) (t : ℕ) : Prop :=
  (∀ x ∈ P, pay 0 0 i (P.erase x) ≤ t) ∧ (∀ x ∈ Q, pay 0 0 i (Q.erase x) ≤ t)

/-- The least upper bound on deletions obtainable by choosing an EFX cut. -/
def threshold (i j k : Agent) (a : ℕ) : Prop :=
  (∃ P Q, cut j k P Q ∧ ceilingAt i P Q a) ∧
  ∀ P Q t, cut j k P Q → ceilingAt i P Q t → a ≤ t

def completeEFX (a b : ℕ) (X : Agent → Bag) : Prop :=
  (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
  (∀ x, ∃ i, x ∈ X i) ∧
  ∀ i j, i ≠ j → pass a b i (X i) (X j)

lemma payTwo {a b : ℕ} {i : Agent} {x y : Item} (ne : x ≠ y) :
    pay a b i {x,y} = price a b i x + price a b i y := by
  unfold pay
  rw [sum_insert (show x ∉ ({y} : Bag) by simpa only [mem_singleton] using ne),sum_singleton]

lemma payThree {a b : ℕ} {i : Agent} {x y z : Item}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    pay a b i {x,y,z} = price a b i x + (price a b i y + price a b i z) := by
  unfold pay
  rw [sum_insert (show x ∉ ({y,z} : Bag) by simp [xy,xz]),
      sum_insert (show y ∉ ({z} : Bag) by simp [yz]),sum_singleton]

lemma testTwo {i : Agent} {x y : Item} {t : ℕ} (ne : x ≠ y)
    (a : price 0 0 i x ≤ t) (b : price 0 0 i y ≤ t) :
    ∀ g ∈ ({x,y} : Bag), pay 0 0 i (({x,y} : Bag).erase g) ≤ t := by
  intro g hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl <;> simp [erase_insert_of_ne,ne,pay,a,b]

lemma testThree {i : Agent} {x y z : Item} {t : ℕ}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : price 0 0 i y + price 0 0 i z ≤ t)
    (b : price 0 0 i x + price 0 0 i z ≤ t)
    (c : price 0 0 i x + price 0 0 i y ≤ t) :
    ∀ g ∈ ({x,y,z} : Bag), pay 0 0 i (({x,y,z} : Bag).erase g) ≤ t := by
  intro g hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl <;>
    simp [erase_insert_of_ne,xy,xz,yz,pay,sum_insert,a,b,c]

lemma twoLe {i : Agent} {P : Bag} {x y : Item} (ne : x ≠ y)
    (hx : x ∈ P) (hy : y ∈ P) :
    price 0 0 i x + price 0 0 i y ≤ pay 0 0 i P := by
  have sub : ({x,y} : Bag) ⊆ P := insert_subset hx (singleton_subset_iff.mpr hy)
  have h : pay 0 0 i {x,y} ≤ pay 0 0 i P := sum_le_sum_of_subset sub
  rw [pay,sum_insert (show x ∉ ({y} : Bag) by simpa only [mem_singleton] using ne),sum_singleton] at h
  exact h

lemma largeLe {i : Agent} {P : Bag} {x y : Item} (ne : x ≠ y)
    (hx : x ∈ P) (hy : y ∈ P) (sz : 3 ≤ P.card) (a : ℕ)
    (lo : a ≤ price 0 0 i x + price 0 0 i y) :
    ∃ z ∈ P, a ≤ pay 0 0 i (P.erase z) := by
  have ct : ({x,y} : Bag).card < P.card := by
    rw [card_insert_of_notMem (show x ∉ ({y} : Bag) by simpa only [mem_singleton] using ne),
      card_singleton]
    exact sz
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card ct
  have xz : x ≠ z := fun e => out (mem_insert.mpr (.inl e.symm))
  have yz : y ≠ z := fun e => out (mem_insert_of_mem (mem_singleton.mpr e.symm))
  exact ⟨z,hz,lo.trans (twoLe ne (mem_erase.mpr ⟨xz,hx⟩) (mem_erase.mpr ⟨yz,hy⟩))⟩

lemma low0 {P : Bag} (sub : P ⊆ reg) (sz : 3 ≤ P.card) :
    ∃ z ∈ P, 31 ≤ pay 0 0 0 (P.erase z) := by
  have bounds (x) (hx : x ∈ reg) (n : x ≠ 2) :
      13 ≤ price 0 0 0 x ∧ (x ≠ 3 → 18 ≤ price 0 0 0 x) := by
    simp only [reg,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact (n rfl).elim | decide
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card
    (s := {2}) (t := P) (by rw [card_singleton]; omega)
  have xt : x ≠ 2 := fun e => nx (mem_singleton.mpr e)
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,2}) (t := P) (by
      rw [card_insert_of_notMem (show x ∉ ({2} : Bag) by simpa only [mem_singleton] using xt),
        card_singleton]
      exact sz)
  have xy : x ≠ y := fun e => ny (mem_insert.mpr (.inl e.symm))
  have yt : y ≠ 2 := fun e => ny (mem_insert_of_mem (mem_singleton.mpr e))
  have bx := bounds x (sub hx) xt
  have by' := bounds y (sub hy) yt
  apply largeLe xy hx hy sz 31
  by_cases z : x = 3
  · exact Nat.add_le_add bx.1 (by'.2 (fun e => xy (z.trans e.symm)))
  exact Nat.add_le_add (bx.2 z) by'.1

lemma low2 {i : Agent} {P Q : Bag} (hi : i = 0 ∨ i = 1)
    (sub : P ⊆ reg) (sz : 3 ≤ P.card) (eq : reg \ P = Q) (test : pass 0 0 i Q P) :
    ∃ z ∈ P, 38 ≤ pay 0 0 2 (P.erase z) := by
  subst Q
  by_cases hd : (3 : Item) ∈ P
  · obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card
      (s := {3,2}) (t := P) (by rw [show ({3,2} : Bag).card = 2 by simp [Fin.ext_iff]]; exact sz)
    have ne : (3 : Item) ≠ x := fun e => nx (mem_insert.mpr (.inl e.symm))
    apply largeLe ne hd hx sz 38
    have l := sub hx
    simp only [reg,mem_insert,mem_singleton] at l
    simp only [mem_insert,mem_singleton] at nx
    rcases l with rfl|rfl|rfl|rfl|rfl <;>
      first | exact (nx (.inl rfl)).elim | exact (nx (.inr rfl)).elim | decide
  by_cases hb : (1 : Item) ∈ P
  · by_cases he : (4 : Item) ∈ P
    · exact largeLe (by decide : (1 : Item) ≠ 4) hb he sz 38 (by decide)
    have same : P = {0,1,2} := by
      apply eq_of_subset_of_card_le
      · intro x hx
        have h := sub hx
        have n : x ≠ 3 := fun e => hd (e ▸ hx)
        have n' : x ≠ 4 := fun e => he (e ▸ hx)
        simp only [reg,mem_insert,mem_singleton] at h ⊢
        tauto
      rw [show ({0,1,2} : Bag).card = 3 by simp [Fin.ext_iff]]
      exact sz
    subst P
    have e : reg \ ({0,1,2} : Bag) = {3,4} := by
      ext x
      fin_cases x <;> simp [reg,Fin.ext_iff]
    have bad := test 2 (by simp)
    rw [e,show ({0,1,2} : Bag).erase 2 = {0,1} by simp [erase_insert_of_ne,Fin.ext_iff],
      payTwo (by decide : (0 : Item) ≠ 1),payTwo (by decide : (3 : Item) ≠ 4)] at bad
    rcases hi with rfl|rfl
    · exact (show ¬19 + 19 ≤ 13 + 18 by decide) bad |>.elim
    exact (show ¬19 + 16 ≤ 14 + 15 by decide) bad |>.elim
  have same : P = {0,2,4} := by
    apply eq_of_subset_of_card_le
    · intro x hx
      have h := sub hx
      have n : x ≠ 3 := fun e => hd (e ▸ hx)
      have n' : x ≠ 1 := fun e => hb (e ▸ hx)
      simp only [reg,mem_insert,mem_singleton] at h ⊢
      tauto
    rw [show ({0,2,4} : Bag).card = 3 by simp [Fin.ext_iff]]
    exact sz
  subst P
  have e : reg \ ({0,2,4} : Bag) = {1,3} := by
    ext x
    fin_cases x <;> simp [reg,Fin.ext_iff]
  have bad := test 2 (by simp)
  rw [e,show ({0,2,4} : Bag).erase 2 = {0,4} by simp [erase_insert_of_ne,Fin.ext_iff],
    payTwo (by decide : (0 : Item) ≠ 4),payTwo (by decide : (1 : Item) ≠ 3)] at bad
  rcases hi with rfl|rfl
  · exact (show ¬19 + 18 ≤ 19 + 13 by decide) bad |>.elim
  exact (show ¬19 + 15 ≤ 16 + 14 by decide) bad |>.elim

lemma cheap {P : Bag} (sub : P ⊆ reg) (h : 31 ≤ pay 0 0 0 P ∨ 38 ≤ pay 0 0 2 P) :
    2 ≤ P.card ∧ (P.card = 2 → (2 : Item) ∉ P) := by
  have lim (S : Bag) (g : S ⊆ reg) :
      pay 0 0 0 S ≤ S.card * 19 ∧ pay 0 0 2 S ≤ S.card * 20 := by
    have u : ∀ x ∈ reg, price 0 0 0 x ≤ 19 ∧ price 0 0 2 x ≤ 20 := by
      intro x hx
      simp only [reg,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide
    constructor
    · simpa only [pay,smul_eq_mul] using
        (sum_le_card_nsmul S (price 0 0 0) 19 (fun x hx => (u x (g hx)).1))
    simpa only [pay,smul_eq_mul] using
      (sum_le_card_nsmul S (price 0 0 2) 20 (fun x hx => (u x (g hx)).2))
  have top := lim P sub
  refine ⟨by omega,?_⟩
  intro sz hp
  have b := lim (P.erase 2) ((erase_subset _ _).trans sub)
  have a : pay 0 0 0 (P.erase 2) + 11 = pay 0 0 0 P := sum_erase_add _ (price 0 0 0) hp
  have c : pay 0 0 2 (P.erase 2) + 16 = pay 0 0 2 P := sum_erase_add _ (price 0 0 2) hp
  rw [card_erase_of_mem hp] at b
  omega

lemma cutInfo {j k : Agent} {P Q : Bag} (h : cut j k P Q) :
    P ⊆ reg ∧ reg \ P = Q := by
  obtain ⟨d,e,_⟩ := h
  rw [← e]
  refine ⟨subset_union_left, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨u,np⟩ := mem_sdiff.mp hx
    exact (mem_union.mp u).resolve_left np
  intro hx
  exact mem_sdiff.mpr ⟨mem_union_right _ hx,disjoint_right.mp d hx⟩

lemma oneLarge {j k : Agent} {P Q : Bag} (h : cut j k P Q) :
    3 ≤ P.card ∨ 3 ≤ Q.card := by
  have hc : (P ∪ Q).card = 5 := by rw [h.2.1]; simp [reg,Fin.ext_iff]
  rw [card_union_of_disjoint h.1] at hc
  omega

lemma threshold_zero : threshold 0 1 2 31 := by
  constructor
  · refine ⟨{0,1},{2,3,4},?_⟩
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    · simp [Fin.ext_iff]
    · ext x
      simp only [reg,mem_union,mem_insert,mem_singleton]
      tauto
    · unfold pass
      rw [payTwo (by decide : (0 : Item) ≠ 1)]
      apply testThree (by decide : (2 : Item) ≠ 3) (by decide : (2 : Item) ≠ 4) (by decide : (3 : Item) ≠ 4) <;> decide
    · unfold pass
      rw [payThree (by decide : (2 : Item) ≠ 3) (by decide : (2 : Item) ≠ 4) (by decide : (3 : Item) ≠ 4)]
      apply testTwo (by decide : (0 : Item) ≠ 1) <;> decide
    · apply testTwo (by decide : (0 : Item) ≠ 1) <;> decide
    · apply testThree (by decide : (2 : Item) ≠ 3) (by decide : (2 : Item) ≠ 4) (by decide : (3 : Item) ≠ 4) <;> decide
  intro P Q t c h
  rcases oneLarge c with ge|ge
  · have s : P ⊆ reg := c.2.1 ▸ (subset_union_left : P ⊆ P ∪ Q)
    obtain ⟨z,hz,lo⟩ := low0 s ge
    exact lo.trans (h.1 z hz)
  have s : Q ⊆ reg := c.2.1 ▸ (subset_union_right : Q ⊆ P ∪ Q)
  obtain ⟨z,hz,lo⟩ := low0 s ge
  exact lo.trans (h.2 z hz)

lemma threshold_two : threshold 2 0 1 38 := by
  constructor
  · refine ⟨{1,4},{0,2,3},?_⟩
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    · simp [Fin.ext_iff]
    · ext x
      simp only [reg,mem_union,mem_insert,mem_singleton]
      tauto
    · unfold pass
      rw [payTwo (by decide : (1 : Item) ≠ 4)]
      apply testThree (by decide : (0 : Item) ≠ 2) (by decide : (0 : Item) ≠ 3) (by decide : (2 : Item) ≠ 3) <;> decide
    · unfold pass
      rw [payThree (by decide : (0 : Item) ≠ 2) (by decide : (0 : Item) ≠ 3) (by decide : (2 : Item) ≠ 3)]
      apply testTwo (by decide : (1 : Item) ≠ 4) <;> decide
    · apply testTwo (by decide : (1 : Item) ≠ 4) <;> decide
    · apply testThree (by decide : (0 : Item) ≠ 2) (by decide : (0 : Item) ≠ 3) (by decide : (2 : Item) ≠ 3) <;> decide
  intro P Q t c h
  rcases oneLarge c with ge|ge
  · obtain ⟨m,e⟩ := cutInfo c
    obtain ⟨z,hz,lo⟩ := low2 (.inr rfl) m ge e c.2.2.2
    exact lo.trans (h.1 z hz)
  have d : cut 1 0 Q P := ⟨c.1.symm,(union_comm Q P).trans c.2.1,c.2.2.2,c.2.2.1⟩
  obtain ⟨m,e⟩ := cutInfo d
  obtain ⟨z,hz,lo⟩ := low2 (.inl rfl) m ge e c.2.2.1
  exact lo.trans (h.2 z hz)

lemma singleLe {a b : ℕ} {i : Agent} {P Q : Bag} {x : Item}
    (h : pass a b i P Q) (sz : 2 ≤ Q.card) (hx : x ∈ Q) :
    price a b i x ≤ pay a b i P := by
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x}) (t := Q) (by rw [card_singleton]; omega)
  have ne : y ≠ x := fun e => ny (mem_singleton.mpr e)
  have xy : ({x} : Bag) ⊆ Q.erase y :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨ne.symm,hx⟩)
  have le : pay a b i {x} ≤ pay a b i (Q.erase y) := sum_le_sum_of_subset xy
  simpa only [pay,sum_singleton] using le.trans (h y hy)

lemma regularPay (a b : ℕ) (i : Agent) (S : Bag) (h : (5 : Item) ∉ S) :
    pay a b i S = pay 0 0 i S := by
  apply sum_congr rfl
  intro x hx
  have n : x ≠ 5 := fun e => h (e ▸ hx)
  simp [price,n]

lemma impossible (a b : ℕ) (ha : 31 ≤ a) (hb : 38 ≤ b)
    (X : Agent → Bag) (ok : completeEFX a b X) : (5 : Item) ∉ X 1 := by
  intro hx
  obtain ⟨dis,cov,fair⟩ := ok
  have ng (j : Agent) (ne : j ≠ 1) : (5 : Item) ∉ X j :=
    disjoint_left.mp (dis 1 j ne.symm) hx
  have small (j : Agent) (ne : j ≠ 1) : X j ⊆ reg := by
    intro x t
    have n : x ≠ 5 := fun e => ng j ne (e ▸ t)
    fin_cases x <;> first | exact (n rfl).elim | simp [reg]
  have count : (X 0).card + (X 1).card + (X 2).card = 6 := by
    have all : X 0 ∪ X 1 ∪ X 2 = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨i,hi⟩ := cov x
      rw [mem_union,mem_union]
      fin_cases i
      · exact .inl (.inl hi)
      · exact .inl (.inr hi)
      · exact .inr hi
    have d : Disjoint (X 0 ∪ X 1) (X 2) :=
      disjoint_union_left.mpr ⟨dis 0 2 (by decide),dis 1 2 (by decide)⟩
    have c := congrArg Finset.card all
    rw [card_union_of_disjoint d,card_union_of_disjoint (dis 0 1 (by decide)),
      card_univ,Fintype.card_fin] at c
    exact c
  have two : 2 ≤ (X 1).card := by
    by_contra! h
    have e : X 1 = {5} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      (by rw [card_singleton]; omega)).symm
    have large (j : Agent) (ne : j ≠ 1) (sz : 2 ≤ (X j).card) : False := by
      obtain ⟨x,xj⟩ := card_pos.mp (show 0 < (X j).card by omega)
      have pos : 0 < price a b 1 x := by
        have n : x ≠ 5 := fun z => ng j ne (z ▸ xj)
        simp only [price,show (1 : Agent) ≠ 0 by decide,if_neg,if_pos,not_false_eq_true,n]
        split_ifs <;> decide
      have p := pos.trans_le (singleLe (fair 1 j ne.symm) sz xj)
      rw [e] at p
      rw [pay,sum_singleton] at p
      exact lt_irrefl 0 p
    rcases (show 2 ≤ (X 0).card ∨ 2 ≤ (X 2).card by omega) with s|s
    · exact large 0 (by decide) s
    exact large 2 (by decide) s
  have p0 : a ≤ pay a b 0 (X 0) := singleLe (fair 0 1 (by decide)) two hx
  have p2 : b ≤ pay a b 2 (X 2) := singleLe (fair 2 1 (by decide)) two hx
  rw [regularPay a b 0 _ (ng 0 (by decide))] at p0
  rw [regularPay a b 2 _ (ng 2 (by decide))] at p2
  obtain ⟨s0,c0⟩ := cheap (small 0 (by decide)) (.inl (ha.trans p0))
  obtain ⟨s2,c2⟩ := cheap (small 2 (by decide)) (.inr (hb.trans p2))
  have owns : (2 : Item) ∈ X 1 := by
    obtain ⟨i,t⟩ := cov 2
    fin_cases i
    · exact (c0 (by omega) t).elim
    · exact t
    exact (c2 (by omega) t).elim
  have eq : X 1 = {2,5} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset owns (singleton_subset_iff.mpr hx))
    rw [show ({2,5} : Bag).card = 2 by simp [Fin.ext_iff]]
    omega
  have short : pay a b 1 (X 1) = 18 := by
    rw [eq,payTwo (by decide : (2 : Item) ≠ 5)]
    rfl
  have need (j : Agent) (ne : 1 ≠ j) (sj : 2 ≤ (X j).card) (t : (0 : Item) ∈ X j) : False := by
    have p : 19 ≤ pay a b 1 (X 1) := singleLe (fair 1 j ne) sj t
    omega
  obtain ⟨i,hi⟩ := cov 0
  fin_cases i
  · exact need 0 (by decide) s0 hi
  · change (0 : Item) ∈ X 1 at hi
    rw [eq] at hi
    simp [Fin.ext_iff] at hi
  exact need 2 (by decide) s2 hi

end EfxSweepFail
open EfxSweepFail

theorem efx_column_prescribed_price_failure :
    threshold 0 1 2 31 ∧ threshold 2 0 1 38 ∧
    ∀ a b : ℕ, 31 ≤ a → 38 ≤ b → ∀ X : Agent → Bag, completeEFX a b X → (5 : Item) ∉ X 1 := by
  exact ⟨threshold_zero,threshold_two,impossible⟩
