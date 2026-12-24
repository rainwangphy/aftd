import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsProjectionTwoException
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.V

/-!
# mms_rule_projection_surplus

Topic: fair_division   Node: 3cef3f67dad8

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms, state/campaigns/subadditive_half_mms/session6.md. Reuses the switched packing in mms_three_distinct_failure_bound. Experiments 76402, 76408, 76412, 76421 and 76438–76441.

Let X,Y,Z each consist of n ≥ 3 monotone self-dual rules with disjoint minimal supports within a family. For x in X outside Z and z in Z outside X count the y in Y unequal to x admitting no simultaneous disjoint win with x and z. Sum the positive parts of these counts minus one and add the number of rules common to X and Y outside Z. Add the corresponding sum with X,Y exchanged. The total is at most (|X∖Z|+|Y∖Z|)(n−1).
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}

structure Base (X Y Z : Finset (V α)) (u v k l : V α) : Prop where
  sx : Sep X
  sy : Sep Y
  sz : Sep Z
  n : 3 ≤ Z.card
  e : X.card = Z.card
  f : Y.card = Z.card
  large : budget X Z < surplus X Y Z
  A : X \ Z = {u,v}
  U : Z \ X = {k,l}
  uv : u ≠ v
  kl : k ≠ l

namespace Base
variable (b : Base X Y Z u v k l)
include b
lemma um : u ∈ X \ Z := by rw [b.A]; simp
lemma vm : v ∈ X \ Z := by rw [b.A]; simp
lemma km : k ∈ Z \ X := by rw [b.U]; simp
lemma lm : l ∈ Z \ X := by rw [b.U]; simp
lemma du : Apart u v := b.sx (mem_sdiff.mp b.um).1 (mem_sdiff.mp b.vm).1 b.uv
lemma dk : Apart k l := b.sz (mem_sdiff.mp b.km).1 (mem_sdiff.mp b.lm).1 b.kl
lemma dform : ((X \ Z) ∩ Y).card = (if u ∈ Y then 1 else 0) + (if v ∈ Y then 1 else 0) := by
  rw [← show ((X \ Z).filter fun i => i ∈ Y) = ((X \ Z) ∩ Y) from by ext; simp,← countIf,b.A]
  rw [sum_insert (by simp [b.uv]),sum_singleton]
lemma sform : score X Y Z = cost Y u k + cost Y v k + (cost Y u l + cost Y v l) := by
  rw [score,b.A,b.U]; simp [b.uv,b.kl]
lemma bform : budget X Z = 2*(Y.card-1) := by
  rw [budget,b.A,b.f]; simp [b.uv]
lemma swapA : Base X Y Z v u k l :=
  ⟨b.sx,b.sy,b.sz,b.n,b.e,b.f,b.large,b.A.trans (pair_comm _ _),b.U,b.uv.symm,b.kl⟩
lemma swapU : Base X Y Z u v l k :=
  ⟨b.sx,b.sy,b.sz,b.n,b.e,b.f,b.large,b.A,b.U.trans (pair_comm _ _),b.uv,b.kl.symm⟩

lemma cycle4 (p : 1 < (L Y u k).card) (q : 1 < (L Y v k).card)
    (r : 1 < (L Y u l).card) (s : 1 < (L Y v l).card) (uk : ToC u k) : False := by
  have n1 : ¬ ToC u l := fun g => no_two uk g b.dk
  have lu := (dense b.sy r).resolve_left n1
  have n2 : ¬ ToC l v := fun g => no_two lu g b.du
  have vl := (dense b.sy s).resolve_right n2
  have n3 : ¬ ToC v k := fun g => no_two g vl b.dk
  have kv := (dense b.sy q).resolve_left n3
  have n4 : ¬ ToC k u := fun g => no_two g kv b.du
  have dp : Disjoint (L Y u k) (L Y v l) :=
    disjoint_left.mpr fun _ a c => no_two (lt_right b.sy p n4 a) (lt_right b.sy s n2 c) b.dk
  have dq : Disjoint (L Y u l) (L Y v k) :=
    disjoint_left.mpr fun _ a c => no_two (lt_left b.sy r n1 a) (lt_left b.sy q n3 c) b.du
  have pl := card_le_card (union_subset (Lsub (Y:=Y) (x:=u) (z:=k)) (Lsub (x:=v) (z:=l)))
  have ql := card_le_card (union_subset (Lsub (Y:=Y) (x:=u) (z:=l)) (Lsub (x:=v) (z:=k)))
  rw [card_union_of_disjoint dp] at pl
  rw [card_union_of_disjoint dq] at ql
  have g := b.large
  rw [surplus,b.sform,b.bform,b.dform] at g
  unfold cost at g
  split_ifs at g <;> omega

lemma corner : ∃ u v k l, Base X Y Z u v k l ∧ (L Y v l).card ≤ 1 := by
  by_cases p : 1 < (L Y u k).card
  · by_cases q : 1 < (L Y v k).card
    · by_cases r : 1 < (L Y u l).card
      · by_cases s : 1 < (L Y v l).card
        · have n : ¬ToC u k := b.cycle4 p q r s
          have h := (dense b.sy p).resolve_left n
          have t := (dense b.sy q).resolve_right (fun a => no_two h a b.du)
          exact False.elim (b.swapA.cycle4 q p s r t)
        exact ⟨_,_,_,_,b,by omega⟩
      exact ⟨_,_,_,_,b.swapA,by omega⟩
    exact ⟨_,_,_,_,b.swapU,by omega⟩
  exact ⟨_,_,_,_,b.swapA.swapU,by omega⟩
end Base

def triple (Y : Finset (V α)) (u v k l : V α) :=
  L Y u k ∩ L Y u l ∩ L Y v k

lemma raw_bound (n : 2 ≤ Y.card) (x z : V α) :
    cost Y x z + (if x ∈ Y then 1 else 0) ≤ Y.card-1 := by
  unfold cost
  by_cases h : x ∈ Y
  · have s : L Y x z ⊆ Y.erase x := fun y m => mem_erase.mpr ⟨(ml.mp m).2.1.symm,Lsub m⟩
    have r := card_le_card s
    rw [card_erase_of_mem h] at r
    rw [if_pos h]
    omega
  rw [if_neg h,add_zero]
  exact Nat.sub_le_sub_right (card_le_card Lsub) _

lemma Base.overrun (b : Base X Y Z u v k l) (vl : (L Y v l).card ≤ 1) :
    surplus X Y Z + 1 ≤ budget X Z + (triple Y u v k l).card := by
  let I := L Y u k ∩ L Y u l
  have xi : v ∉ I := by
    intro h
    have p := (ml.mp (mem_inter.mp h).1).2.2
    have q := (ml.mp (mem_inter.mp h).2).2.2
    exact no_two (p.sw.hit b.du (outside b.vm b.km).symm)
      (q.sw.hit b.du (outside b.vm b.lm).symm) b.dk
  have ui : u ∉ L Y u k ∪ L Y u l := fun h => (mem_union.mp h).elim
    (fun a => (ml.mp a).2.1 rfl) (fun a => (ml.mp a).2.1 rfl)
  have ai := card_le_card (show L Y u k ∪ L Y u l ⊆ Y.erase u from
    fun _ h => mem_erase.mpr ⟨fun e => ui (e ▸ h),union_subset Lsub Lsub h⟩)
  have vi := card_le_card (show I ∪ L Y v k ⊆ Y.erase v from by
    intro j hj
    rcases mem_union.mp hj with m|m
    · exact mem_erase.mpr ⟨fun e => xi (e ▸ m),Lsub (mem_inter.mp m).1⟩
    exact mem_erase.mpr ⟨(ml.mp m).2.1.symm,Lsub m⟩)
  have big := b.large
  rw [surplus,b.sform,b.bform,b.dform] at big ⊢
  have y : 2 ≤ Y.card := by rw [b.f]; exact le_trans (by decide) b.n
  have g := raw_bound y v k
  have p := raw_bound y u k
  have q := raw_bound y u l
  have r := card_union_add_card_inter (L Y u k) (L Y u l)
  have m := card_union_add_card_inter I (L Y v k)
  have j : I.card ≤ (Y \ (X \ Z)).card := by
    apply card_le_card
    intro i h
    refine mem_sdiff.mpr ⟨Lsub (mem_inter.mp h).1,?_⟩
    rw [b.A]
    simp only [mem_insert,mem_singleton]
    exact fun e => e.elim (fun e => (ml.mp (mem_inter.mp h).1).2.1 e.symm) (fun e => xi (e ▸ h))
  have t := card_sdiff_add_card_inter Y (X \ Z)
  rw [inter_comm,b.dform] at t
  unfold cost at *
  unfold triple
  unfold I at *
  have a0 := card_le_card (erase_subset u Y)
  have b0 := card_le_card (erase_subset v Y)
  by_cases mu : u ∈ Y <;> by_cases mv : v ∈ Y <;> simp only [mu,mv,if_true,if_false,card_erase_of_mem,erase_eq_of_notMem] at * <;> omega
end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}
structure Corner (X Y Z : Finset (V α)) (u v k l : V α) : Prop extends Base X Y Z u v k l where
  vl : (L Y v l).card ≤ 1

lemma tr_mem : y ∈ triple Y u v k l ↔ y ∈ L Y u k ∧ y ∈ L Y u l ∧ y ∈ L Y v k := by
  simp [triple,and_assoc]

namespace Corner
variable (b : Corner X Y Z u v k l)
include b

lemma big : 1 < (triple Y u v k l).card := by
  have := b.toBase.overrun b.vl
  have h := b.large
  omega
lemma uk : 1 < (L Y u k).card := lt_of_lt_of_le b.big (card_le_card
  (fun _ h => (tr_mem.mp h).1))
lemma ul : 1 < (L Y u l).card := lt_of_lt_of_le b.big (card_le_card
  (fun _ h => (tr_mem.mp h).2.1))
lemma vk : 1 < (L Y v k).card := lt_of_lt_of_le b.big (card_le_card
  (fun _ h => (tr_mem.mp h).2.2))

lemma yk (m : y ∈ triple Y u v k l) : ToC y k := by
  by_cases a : ToC k u
  · exact lt_right b.sy b.vk (fun g => no_two a g b.du) (tr_mem.mp m).2.2
  exact lt_right b.sy b.uk a (tr_mem.mp m).1

lemma ky : k ∉ Y := by
  intro m
  obtain ⟨y,p,n⟩ := exists_mem_ne b.big k
  exact offC (b.sy (Lsub (tr_mem.mp p).1) m n) (b.yk p)

lemma subB : triple Y u v k l ⊆ Y \ Z := by
  intro y m
  refine mem_sdiff.mpr ⟨Lsub (tr_mem.mp m).1,fun e => b.ky ?_⟩
  have f := eq_to b.sz (mem_sdiff.mp b.km).1 e (b.yk m) (full y)
  rw [f]
  exact Lsub (tr_mem.mp m).1

lemma yu (m : y ∈ triple Y u v k l) : ToC y u := by
  obtain ⟨t,p,n⟩ := exists_mem_ne b.big y
  exact focus b.sy (outside b.um b.lm) (tr_mem.mp m).2.1 (tr_mem.mp p).2.1 n.symm
    (fun a => no_two (b.yk p) a b.dk) (fun a => no_two (b.yk m) a b.dk)
lemma lu : ToC l u := by
  obtain ⟨y,m⟩ := card_pos.mp (Nat.zero_lt_of_lt b.big)
  exact byContradiction fun no =>
    no_two (b.yk m) (lt_right b.sy b.ul no (tr_mem.mp m).2.1) b.dk
lemma v_k : ToC v k := by
  obtain ⟨y,m⟩ := card_pos.mp (Nat.zero_lt_of_lt b.big)
  exact byContradiction fun no =>
    no_two (b.yu m) (lt_left b.sy b.vk no (tr_mem.mp m).2.2) b.du

lemma restrictX (p : ToC u y) (q : ToC v y) (m : y ∈ Y) :
    y ∈ triple Y u v k l ∧ (triple Y u v k l).card = 2 := by
  have l0 : ((triple Y u v k l).erase y).card ≤ 1 := by
    apply card_le_one.mpr
    intro i a j e
    obtain ⟨ni,mi⟩ := mem_erase.mp a
    obtain ⟨nj,mj⟩ := mem_erase.mp e
    have t := (ml.mp (tr_mem.mp mi).1).2.2
    have r := (ml.mp (tr_mem.mp mj).2.2).2.2
    have si := Lsub (tr_mem.mp mi).1
    have sj := Lsub (tr_mem.mp mj).1
    exact byContradiction fun ne => crossed t.rev r.rev (b.sy si sj ne) b.du
      p q (b.sy si m ni) (b.sy sj m nj)
  have g := b.big
  by_cases e : y ∈ triple Y u v k l
  · rw [card_erase_of_mem e] at l0
    exact ⟨e,by omega⟩
  rw [erase_eq_of_notMem e] at l0
  omega
lemma restrictZ (p : ToC k y) (q : ToC l y) (m : y ∈ Y) :
    y ∈ triple Y u v k l ∧ (triple Y u v k l).card = 2 := by
  have l0 : ((triple Y u v k l).erase y).card ≤ 1 := by
    apply card_le_one.mpr
    intro i a j e
    obtain ⟨ni,mi⟩ := mem_erase.mp a
    obtain ⟨nj,mj⟩ := mem_erase.mp e
    have t := (ml.mp (tr_mem.mp mi).1).2.2
    have r := (ml.mp (tr_mem.mp mj).2.1).2.2
    have si := Lsub (tr_mem.mp mi).1
    have sj := Lsub (tr_mem.mp mj).1
    exact byContradiction fun ne => crossed t.cyc r.cyc (b.sy si sj ne) b.dk
      p q (b.sy si m ni) (b.sy sj m nj)
  have g := b.big
  by_cases e : y ∈ triple Y u v k l
  · rw [card_erase_of_mem e] at l0
    exact ⟨e,by omega⟩
  rw [erase_eq_of_notMem e] at l0
  omega

lemma fourth (m : y ∈ triple Y u v k l) (g : y ∈ L Y v l) :
    ToC k y ∧ ToC l y ∧ (triple Y u v k l).card = 2 := by
  have no : ¬ToC y v := fun a => no_two (b.yu m) a b.du
  have t : ¬ToC y l := fun a => no_two (b.yk m) a b.dk
  have vy : ToC v y := byContradiction fun p =>
    no_two b.lu ((ml.mp g).2.2.orient p t) b.du
  have ly := (ml.mp g).2.2.asym vy no
  have ky := (ml.mp (tr_mem.mp m).2.2).2.2.asym vy no
  exact ⟨ky,ly,(b.restrictZ ky ly (Lsub g)).2⟩

end Corner
end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}

def shared (X Y Z : Finset (V α)) := (X ∩ Z) \ Y
def fresh (X Y Z : Finset (V α)) := (Z \ X) \ Y
def mates (X : Finset (V α)) (y t : V α) := (L X y t).erase t
def addOns (X Y Z : Finset (V α)) (y t : V α) :=
  (fresh X Y Z).filter fun z => t ∈ L X y z
def countAt (X Y Z : Finset (V α)) (y t : V α) :=
  (mates X y t).card + (addOns X Y Z y t).card
def loadAt (X Y Z : Finset (V α)) (t : V α) :=
  ∑ y ∈ Y \ Z, countAt X Y Z y t

lemma sh : t ∈ shared X Y Z ↔ (t ∈ X ∧ t ∈ Z) ∧ t ∉ Y := by
  simp only [shared,mem_sdiff,mem_inter]
lemma fr : k ∈ fresh X Y Z ↔ k ∈ Z \ X ∧ k ∉ Y := mem_sdiff
lemma mate : x ∈ mates X y t ↔ x ≠ t ∧ x ∈ X ∧ y ≠ x ∧ Fail y x t := by
  simp only [mates,mem_erase,ml]
lemma extra : z ∈ addOns X Y Z y t ↔ z ∈ fresh X Y Z ∧ t ∈ L X y z := mem_filter

lemma splitPlanes (X Y Z : Finset (V α)) :
    Z \ Y = shared X Y Z ∪ fresh X Y Z := by
  ext; simp only [sh,fr,mem_union,mem_sdiff]; tauto

lemma arrowsT (sx : Sep X) (m : t ∈ shared X Y Z) (j : y ∈ Y \ Z)
    (p : x ∈ mates X y t) : ToC t y ∧ ToC x y := by
  obtain ⟨n,a,e,g⟩ := mate.mp p
  have d := sx a (sh.mp m).1.1 n
  have ne : y ≠ t := fun h => (sh.mp m).2 (h ▸ (mem_sdiff.mp j).1)
  exact ⟨g.cyc.cyc.hit d.symm e,g.rev.hit d ne⟩

lemma arrowsZ (sz : Sep Z) (m : t ∈ shared X Y Z) (j : y ∈ Y \ Z)
    (p : z ∈ addOns X Y Z y t) : ToC t y ∧ ToC z y := by
  obtain ⟨a,r⟩ := extra.mp p
  have h := (fr.mp a).1
  obtain ⟨i,e,g⟩ := ml.mp r
  have d := sz (sh.mp m).1.2 (mem_sdiff.mp h).1 (fun u => (mem_sdiff.mp h).2 (u ▸ i))
  exact ⟨g.rev.hit d (outside j (show z ∈ Z \ Y from mem_sdiff.mpr
    ⟨(mem_sdiff.mp h).1,(fr.mp a).2⟩)),g.cyc.cyc.hit d.symm e⟩

lemma arCount (sx : Sep X) (sz : Sep Z) (m : t ∈ shared X Y Z) (j : y ∈ Y \ Z)
    (p : 0 < countAt X Y Z y t) : ToC t y := by
  unfold countAt at p
  by_cases c : 0 < (mates X y t).card
  · obtain ⟨i,r⟩ := card_pos.mp c
    exact (arrowsT sx m j r).1
  obtain ⟨i,r⟩ := card_pos.mp (show 0 < (addOns X Y Z y t).card by omega)
  exact (arrowsZ sz m j r).1

lemma splitCost (sx : Sep X) (sy : Sep Y) (sz : Sep Z) (a : z ∈ fresh X Y Z)
    (j : y ∈ Y \ Z) :
    cost X y z ≤ ((L X y z ∩ (X \ Z)).card-1) +
      ∑ t ∈ shared X Y Z, if t ∈ L X y z then 1 else 0 := by
  have p : L X y z ⊆ (L X y z ∩ (X \ Z)) ∪ ((shared X Y Z).filter fun t => t ∈ L X y z) := by
    intro t h
    obtain ⟨i,e,g⟩ := ml.mp h
    by_cases v : t ∈ Z
    · have m : t ∈ shared X Y Z := by
        apply sh.mpr
        refine ⟨⟨i,v⟩,fun r => ?_⟩
        have d := sz v (mem_sdiff.mp (fr.mp a).1).1
          (fun u => (mem_sdiff.mp (fr.mp a).1).2 (u ▸ i))
        exact offC (sy r (mem_sdiff.mp j).1 e.symm)
          (g.rev.hit d (fun u => (fr.mp a).2 (u ▸ (mem_sdiff.mp j).1)))
      exact mem_union_right _ (mem_filter.mpr ⟨m,h⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨h,mem_sdiff.mpr ⟨i,v⟩⟩)
  have r := (card_le_card p).trans (card_union_le _ _)
  rw [countIf,cost]
  change (L X y z).card - 1 ≤ _ + ((shared X Y Z).filter fun t => t ∈ L X y z).card
  omega

lemma splitScore (sx : Sep X) (sy : Sep Y) (sz : Sep Z) :
    score Y X Z ≤
      (∑ y ∈ Y \ Z, ∑ z ∈ fresh X Y Z, ((L X y z ∩ (X \ Z)).card-1)) +
      ∑ t ∈ shared X Y Z, loadAt X Y Z t := by
  have g : Disjoint (shared X Y Z) (fresh X Y Z) := disjoint_left.mpr fun t m r =>
    (mem_sdiff.mp (fr.mp r).1).2 (sh.mp m).1.1
  have le : (∑ t ∈ shared X Y Z, ∑ y ∈ Y \ Z, cost X y t) ≤
      ∑ t ∈ shared X Y Z, ∑ y ∈ Y \ Z, (mates X y t).card := by
    refine sum_le_sum fun t _ => sum_le_sum fun y _ => ?_
    rw [cost,mates]
    by_cases m : t ∈ L X y t
    · rw [card_erase_of_mem m]
    rw [erase_eq_of_notMem m]
    omega
  have u := sum_le_sum (s:=fresh X Y Z) fun z m =>
    sum_le_sum (s:=Y \ Z) fun y r => splitCost sx sy sz m r
  simp only [sum_add_distrib] at u
  have q : (∑ z ∈ fresh X Y Z, ∑ y ∈ Y \ Z, ∑ t ∈ shared X Y Z, if t ∈ L X y z then 1 else 0) =
      ∑ t ∈ shared X Y Z, ∑ y ∈ Y \ Z, (addOns X Y Z y t).card := by
    simp only [addOns,← countIf]
    rw [sum_comm (s:=shared X Y Z)]
    rw [sum_comm (s:=fresh X Y Z)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [q] at u
  conv_rhs => lhs; rw [sum_comm]
  rw [score,splitPlanes X Y Z,sum_union g]
  simp only [loadAt,countAt,sum_add_distrib]
  omega
end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}

def plusSet (Y : Finset (V α)) (u v k l : V α) :=
  ((triple Y u v k l) ∩ L Y v l).filter fun _ => l ∉ Y
lemma mpPlus : y ∈ plusSet Y u v k l ↔ (y ∈ triple Y u v k l ∧ y ∈ L Y v l) ∧ l ∉ Y := by
  simp only [plusSet,mem_filter,mem_inter]
lemma exchange_member (d : x ∈ X) (m : y ∈ Y) :
    x ∈ L X y z ↔ y ∈ L Y x z := by
  rw [ml,ml]
  exact ⟨fun h => ⟨m,h.2.1.symm,h.2.2.rev⟩,fun h => ⟨d,h.2.1.symm,h.2.2.rev⟩⟩

namespace Corner
variable (b : Corner X Y Z u v k l)
include b
lemma pf : (plusSet Y u v k l).card ≤ 1 :=
  (card_le_card (show plusSet Y u v k l ⊆ L Y v l from
    fun y m => (mpPlus.mp m).1.2)).trans b.vl

lemma fk : k ∈ fresh X Y Z := fr.mpr ⟨b.km,b.ky⟩
lemma pairFresh (j : l ∉ Y) : fresh X Y Z = {k,l} := by
  rw [fresh,b.U]
  ext i; simp only [mem_sdiff,mem_insert,mem_singleton]
  have := b.ky
  grind
lemma soloFresh (j : l ∈ Y) : fresh X Y Z = {k} := by
  rw [fresh,b.U]
  ext i; simp only [mem_sdiff,mem_insert,mem_singleton]
  have := b.ky
  grind

lemma plane_id : (Y \ Z).card = (shared X Y Z).card + (fresh X Y Z).card := by
  have g : Disjoint (shared X Y Z) (fresh X Y Z) := disjoint_left.mpr fun t m r =>
    (mem_sdiff.mp (fr.mp r).1).2 (sh.mp m).1.1
  rw [equal_diff b.f,splitPlanes X Y Z,card_union_of_disjoint g]
lemma hsmall : (shared X Y Z).card+2 ≤ Z.card := by
  have d : Disjoint (shared X Y Z) (Z \ X) :=
    disjoint_left.mpr fun t m r => (mem_sdiff.mp r).2 (sh.mp m).1.1
  have c := card_le_card (show shared X Y Z ∪ (Z \ X) ⊆ Z from
    union_subset (fun t m => (sh.mp m).1.2) sdiff_subset)
  rw [card_union_of_disjoint d, b.U] at c
  simpa [b.kl] using c

lemma cap (j : y ∈ Y \ Z) (z : V α) :
    (L X y z ∩ (X \ Z)).card - 1 =
      if y ∈ L Y u z ∧ y ∈ L Y v z then 1 else 0 := by
  have a := exchange_member (mem_sdiff.mp b.um).1 (mem_sdiff.mp j).1 (z:=z)
  have c := exchange_member (mem_sdiff.mp b.vm).1 (mem_sdiff.mp j).1 (z:=z)
  rw [inter_comm,b.A,← show ({u,v} : Finset (V α)).filter (fun i => i ∈ L X y z) =
    {u,v} ∩ L X y z from by ext; simp,← countIf,sum_insert (by simp [b.uv]),sum_singleton]
  simp only [a,c]
  by_cases s : y ∈ L Y u z <;> by_cases t : y ∈ L Y v z <;> simp [s,t]

lemma charge (j : y ∈ Y \ Z) :
    (∑ z ∈ fresh X Y Z, ((L X y z ∩ (X \ Z)).card - 1)) + (if y ∈ X then 1 else 0) ≤
      1 + (if y ∈ plusSet Y u v k l then 1 else 0) := by
  simp_rw [b.cap j]
  by_cases p : y ∈ X
  · have zero (z : V α) : ¬(y ∈ L Y u z ∧ y ∈ L Y v z) := by
      have e : y ∈ X \ Z := mem_sdiff.mpr ⟨p,(mem_sdiff.mp j).2⟩
      rw [b.A,mem_insert,mem_singleton] at e
      exact fun h => e.elim (fun a => (ml.mp h.1).2.1 a.symm)
        (fun a => (ml.mp h.2).2.1 a.symm)
    simp only [zero,if_false,sum_const_zero,zero_add,if_pos p]
    omega
  rw [if_neg p,add_zero]
  by_cases lY : l ∈ Y
  · rw [b.soloFresh lY,sum_singleton]
    split <;> omega
  rw [b.pairFresh lY,sum_insert (by simp [b.kl]),sum_singleton]
  split
  · rename_i g
    split
    · rename_i h
      have f := mpPlus.mpr (show (y ∈ triple Y u v k l ∧ y ∈ L Y v l) ∧ l ∉ Y from
        ⟨⟨tr_mem.mpr ⟨g.1,h.1,g.2⟩,h.2⟩,lY⟩)
      rw [if_pos f]
    omega
  split <;> omega

lemma opposite :
    surplus Y X Z ≤ (Y \ Z).card + (plusSet Y u v k l).card +
      ∑ t ∈ shared X Y Z, loadAt X Y Z t := by
  have g := sum_le_sum (s:=Y \ Z) fun i h => b.charge h
  rw [sum_add_distrib,sum_add_distrib,countIf,countIf,sumNat,mul_one,
    show ((Y \ Z).filter fun i => i ∈ X) = (Y \ Z) ∩ X from by ext; simp] at g
  have le := card_le_card (show ((Y \ Z).filter fun i => i ∈ plusSet Y u v k l) ⊆ plusSet Y u v k l
    from fun i h => (mem_filter.mp h).2)
  change (_ + _ ≤ _ + ((Y \ Z).filter fun i => i ∈ plusSet Y u v k l).card) at g
  have q := splitScore b.sx b.sy b.sz
  unfold surplus
  omega

end Corner
end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}
namespace Corner
variable (b : Corner X Y Z u v k l)
include b

lemma inR (i : t ∈ shared X Y Z) (j : y ∈ triple Y u v k l) :
    countAt X Y Z y t ≤ 1 := by
  obtain ⟨⟨tx,tz⟩,ty⟩ := sh.mp i
  have tr : t ≠ u := fun e => (mem_sdiff.mp b.um).2 (e ▸ tz)
  have txu := b.sx tx (mem_sdiff.mp b.um).1 tr
  have p : mates X y t ⊆ {u} := by
    intro x m
    obtain ⟨ne,mx,_,g⟩ := mate.mp m
    apply mem_singleton.mpr
    by_contra e
    exact ne (g.cyc.inside (b.yu j) (b.sx mx (mem_sdiff.mp b.um).1 e) txu)
  have q : addOns X Y Z y t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z r
    obtain ⟨a,c⟩ := extra.mp r
    have h := (ml.mp c).2.2
    have f := (fr.mp a).1
    have tq := b.sz tz (mem_sdiff.mp f).1 (fun e => (mem_sdiff.mp f).2 (e ▸ tx))
    by_cases e : z=k
    · subst z
      obtain ⟨w,m,ne⟩ := exists_mem_ne b.big y
      have yw := b.sy (mem_sdiff.mp (b.subB j)).1 (mem_sdiff.mp (b.subB m)).1 ne.symm
      have tv := b.sx tx (mem_sdiff.mp b.vm).1 (fun e => (mem_sdiff.mp b.vm).2 (e ▸ tz))
      exact crossed h.rev (ml.mp (tr_mem.mp m).2.2).2.2 tv yw (b.yu j) (b.yu m) txu b.du.symm
    have tk := b.sz tz (mem_sdiff.mp b.km).1 (fun e => (mem_sdiff.mp b.km).2 (e ▸ tx))
    exact aneq tq (h.cyc.inside (b.yk j) tk (b.sz (mem_sdiff.mp f).1 (mem_sdiff.mp b.km).1 e))
  rw [countAt,q,card_empty,add_zero]
  simpa using card_le_card p

lemma onlyOne (m : y ∈ Y \ Z) (no : y ∉ triple Y u v k l) (a : x ∈ X \ Z)
    (c : z ∈ X \ Z) (p : ToC x y) (q : ToC z y) : x=z := by
  rw [b.A,mem_insert,mem_singleton] at a c
  have f := fun h g => no (b.restrictX h g (mem_sdiff.mp m).1).1
  rcases a with rfl|rfl <;> rcases c with rfl|rfl <;> first | rfl | exact (f p q).elim | exact (f q p).elim

lemma oneZ (m : y ∈ Y \ Z) (no : y ∉ triple Y u v k l) (a : x ∈ Z \ X)
    (c : z ∈ Z \ X) (p : ToC x y) (q : ToC z y) : x=z := by
  rw [b.U,mem_insert,mem_singleton] at a c
  have f := fun h g => no (b.restrictZ h g (mem_sdiff.mp m).1).1
  rcases a with rfl|rfl <;> rcases c with rfl|rfl <;> first | rfl | exact (f p q).elim | exact (f q p).elim

lemma inShared (i : t ∈ shared X Y Z) (m : y ∈ Y \ Z)
    (p : x ∈ mates X y t) (q : x ∉ X \ Z) : x ∈ (shared X Y Z).erase t := by
  obtain ⟨n,a,e,g⟩ := mate.mp p
  have z : x ∈ Z := byContradiction fun no => q (mem_sdiff.mpr ⟨a,no⟩)
  exact mem_erase.mpr ⟨n,sh.mpr ⟨⟨a,z⟩,fun hx =>
    offC (b.sy hx (mem_sdiff.mp m).1 e.symm) (arrowsT b.sx i m p).2⟩⟩

lemma pBound (i : t ∈ shared X Y Z) (m : y ∈ Y \ Z) (no : y ∉ triple Y u v k l) :
    (mates X y t).card ≤ (shared X Y Z).card := by
  have s : (mates X y t \ (X \ Z)) ⊆ (shared X Y Z).erase t :=
    fun _ p => b.inShared i m (mem_sdiff.mp p).1 (mem_sdiff.mp p).2
  have l : (mates X y t ∩ (X \ Z)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    exact b.onlyOne m no (mem_inter.mp hx).2 (mem_inter.mp hz).2
      (arrowsT b.sx i m (mem_inter.mp hx).1).2 (arrowsT b.sx i m (mem_inter.mp hz).1).2
  have card := card_le_card s
  rw [card_erase_of_mem i] at card
  have r := card_sdiff_add_card_inter (mates X y t) (X \ Z)
  have pos := card_pos.mpr ⟨_,i⟩
  omega

lemma sBound (i : t ∈ shared X Y Z) (m : y ∈ Y \ Z) (no : y ∉ triple Y u v k l) :
    (addOns X Y Z y t).card ≤ 1 := by
  apply card_le_one.mpr
  intro a p c q
  exact b.oneZ m no (fr.mp (extra.mp p).1).1 (fr.mp (extra.mp q).1).1
    (arrowsZ b.sz i m p).2 (arrowsZ b.sz i m q).2

lemma upper (i : t ∈ shared X Y Z) (m : y ∈ Y \ Z) :
    countAt X Y Z y t ≤ (shared X Y Z).card + 1 := by
  by_cases f : y ∈ triple Y u v k l
  · exact (b.inR i f).trans (by omega)
  exact Nat.add_le_add (b.pBound i m f) (b.sBound i m f)

lemma pick (i : t ∈ shared X Y Z) :
    ∃ y ∈ Y \ Z, loadAt X Y Z t = countAt X Y Z y t := by
  unfold loadAt
  by_cases p : ∃ y ∈ Y \ Z, 0 < countAt X Y Z y t
  · obtain ⟨y,m,g⟩ := p
    refine ⟨y,m,sum_eq_single_of_mem y m ?_⟩
    intro w a ne
    exact Nat.eq_zero_of_not_pos fun f => ne (eq_to b.sy (mem_sdiff.mp a).1 (mem_sdiff.mp m).1
      (arCount b.sx b.sz i a f) (arCount b.sx b.sz i m g))
  push Not at p
  obtain ⟨y,r⟩ := card_pos.mp (Nat.zero_lt_of_lt b.big)
  have z := b.subB r
  exact ⟨y,z,(sum_eq_zero fun x m => Nat.eq_zero_of_le_zero (p x m)).trans
    (Nat.eq_zero_of_le_zero (p y z)).symm⟩

lemma maxLoad (i : t ∈ shared X Y Z) :
    loadAt X Y Z t ≤ (shared X Y Z).card + 1 := by
  obtain ⟨y,j,h⟩ := b.pick i
  rw [h]
  exact b.upper i j
end Corner
end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}
namespace Corner
variable (b : Corner X Y Z u v k l)
include b

lemma saturated (i : t ∈ shared X Y Z) (big : (shared X Y Z).card < loadAt X Y Z t) :
    ∃ y ∈ Y \ Z, y ∉ triple Y u v k l ∧
      (shared X Y Z).erase t ⊆ mates X y t ∧
      (∃ x ∈ X \ Z, x ∈ mates X y t) ∧ (addOns X Y Z y t).Nonempty := by
  obtain ⟨y,m,h⟩ := b.pick i
  have pos := card_pos.mpr ⟨_,i⟩
  rw [h] at big
  have no : y ∉ triple Y u v k l := fun f => (show ¬ countAt X Y Z y t ≤ 1 by omega) (b.inR i f)
  have p := b.pBound i m no
  have q := b.sBound i m no
  unfold countAt at big
  have a : (mates X y t \ (X \ Z)) ⊆ (shared X Y Z).erase t :=
    fun _ w => b.inShared i m (mem_sdiff.mp w).1 (mem_sdiff.mp w).2
  have l : (mates X y t ∩ (X \ Z)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    exact b.onlyOne m no (mem_inter.mp hx).2 (mem_inter.mp hz).2
      (arrowsT b.sx i m (mem_inter.mp hx).1).2 (arrowsT b.sx i m (mem_inter.mp hz).1).2
  have card := card_le_card a
  rw [card_erase_of_mem i] at card
  have r := card_sdiff_add_card_inter (mates X y t) (X \ Z)
  have sub := eq_of_subset_of_card_le a (by rw [card_erase_of_mem i]; omega)
  obtain ⟨x,u⟩ := card_pos.mp (show 0 < (mates X y t ∩ (X \ Z)).card by omega)
  exact ⟨y,m,no,sub ▸ sdiff_subset,⟨x,(mem_inter.mp u).2,(mem_inter.mp u).1⟩,card_pos.mp (by omega)⟩

lemma uniqueSat (g : l ∈ Y) (i : t ∈ shared X Y Z) (j : w ∈ shared X Y Z)
    (p : (shared X Y Z).card < loadAt X Y Z t)
    (q : (shared X Y Z).card < loadAt X Y Z w) : t=w := by
  by_contra ne
  obtain ⟨y,m,_,f,⟨x,a,c⟩,_⟩ := b.saturated i p
  obtain ⟨z,r,_,_,_,⟨v,hv⟩⟩ := b.saturated j q
  have e := extra.mp hv
  rw [b.soloFresh g,mem_singleton] at e
  obtain ⟨rfl,lw⟩ := e
  have yz : y=z := eq_to b.sy (mem_sdiff.mp m).1 (mem_sdiff.mp r).1
    (arrowsT b.sx i m (f (mem_erase.mpr ⟨Ne.symm ne,j⟩))).2
    (arrowsZ b.sz j r hv).1
  subst z
  have tw := b.sx (sh.mp i).1.1 (sh.mp j).1.1 ne
  have tk := b.sz (sh.mp i).1.2 (mem_sdiff.mp b.km).1
    (fun e => (mem_sdiff.mp b.km).2 (e ▸ (sh.mp i).1.1))
  have xw := b.sx (mem_sdiff.mp a).1 (sh.mp j).1.1
    (fun e => (mem_sdiff.mp a).2 (e.symm ▸ (sh.mp j).1.2))
  have xt := b.sx (mem_sdiff.mp a).1 (sh.mp i).1.1 (fun e => (mem_sdiff.mp a).2 (e.symm ▸ (sh.mp i).1.2))
  have wk := b.sz (sh.mp j).1.2 (mem_sdiff.mp b.km).1 (fun e => (mem_sdiff.mp b.km).2 (e ▸ (sh.mp j).1.1))
  obtain ⟨S,D,hx,hk,rs,rd,sd⟩ := both (outside a b.km)
  apply clash _ ((mate.mp c).2.2.2.cyc.need hx (full _) (xt.mono_left rs))
    ((ml.mp lw).2.2.cyc.need (full _) hk (wk.mono_right rd))
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨xw.mono_left rs,sd⟩,tw,tk.mono_right rd⟩

lemma noSatPlus (g : (Y \ Z).card = (triple Y u v k l).card + 1)
    (h : (plusSet Y u v k l).Nonempty) (i : t ∈ shared X Y Z) :
    loadAt X Y Z t ≤ (shared X Y Z).card := by
  by_contra! no
  obtain ⟨y,m,n,_,_,⟨z,p⟩⟩ := b.saturated i no
  obtain ⟨w,j⟩ := h
  have e := (mpPlus.mp j).1
  obtain ⟨a,c,_⟩ := b.fourth e.1 e.2
  have r := (fr.mp (extra.mp p).1).1
  rw [b.U,mem_insert,mem_singleton] at r
  have eq : w=y := eq_to b.sy (mem_sdiff.mp (b.subB e.1)).1 (mem_sdiff.mp m).1
    (show ToC z w from r.elim (fun f => f.symm ▸ a) (fun f => f.symm ▸ c)) (arrowsZ b.sz i m p).2
  exact n (eq ▸ e.1)

lemma allLoad (e : (Y \ Z).card = (triple Y u v k l).card) :
    (∑ t ∈ shared X Y Z, loadAt X Y Z t) ≤ (shared X Y Z).card := by
  have eq := eq_of_subset_of_card_le b.subB e.le
  have le (t) (i : t ∈ shared X Y Z) : loadAt X Y Z t ≤ 1 := by
    obtain ⟨y,m,h⟩ := b.pick i
    rw [h]
    exact b.inR i (eq.symm ▸ m)
  simpa using sumBound le
end Corner
end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}
namespace Corner
variable (b : Corner X Y Z u v k l)
include b

lemma payOpposite :
    (triple Y u v k l).card + (plusSet Y u v k l).card +
      (∑ t ∈ shared X Y Z, loadAt X Y Z t) ≤ (Y \ Z).card * (Z.card-2) + 1 := by
  let H := shared X Y Z
  let r := triple Y u v k l
  let P := plusSet Y u v k l
  have n := b.n
  have big : 1 < r.card := b.big
  have small : r.card ≤ (Y \ Z).card := card_le_card b.subB
  have hs : H.card+2 ≤ Z.card := b.hsmall
  have pc : P.card ≤ 1 := b.pf
  have pp : 0 < P.card → r.card=2 := by
    intro h
    obtain ⟨y,m⟩ := card_pos.mp h
    exact (b.fourth (mpPlus.mp m).1.1 (mpPlus.mp m).1.2).2.2
  have gh : (Y \ Z).card * H.card ≤ (Y \ Z).card * (Z.card-2) :=
    Nat.mul_le_mul_left _ (by omega)
  have cap : (∑ t ∈ H, loadAt X Y Z t) ≤ H.card * (H.card+1) := sumBound (fun _ m => b.maxLoad m)
  have q := b.plane_id
  change r.card + P.card + (∑ t ∈ H, loadAt X Y Z t) ≤ _
  by_cases e : (Y \ Z).card = r.card
  · have lo : (∑ t ∈ H, loadAt X Y Z t) ≤ H.card := b.allLoad e
    by_cases smallH : H.card ≤ 1
    · have ge := Nat.mul_le_mul_left (Y \ Z).card (show 1 ≤ Z.card-2 by omega)
      rw [mul_one] at ge
      by_cases zz : H.card=0
      · omega
      have geq : (Y \ Z).card = H.card+(fresh X Y Z).card := q
      by_cases ly : l ∈ Y
      · have pz : P = ∅ := eq_empty_of_forall_notMem fun _ m => (mpPlus.mp m).2 ly
        rw [pz,card_empty]
        omega
      rw [b.pairFresh ly,card_pair b.kl] at geq
      by_cases pg : 0 < P.card
      · have := pp pg
        omega
      omega
    have bound := Nat.mul_le_mul (show 1 ≤ (Y \ Z).card-1 by omega)
      (show 1 ≤ H.card-1 by omega)
    have p : (Y \ Z).card * H.card ≥ (Y \ Z).card + H.card := by
      have u := Nat.mul_le_mul (show 0 ≤ (Y \ Z).card-2 from Nat.zero_le _)
        (show 0 ≤ H.card-2 from Nat.zero_le _)
      have ee : (Y \ Z).card = (Y \ Z).card - 2 + 2 := by omega
      have hh : H.card = H.card - 2 + 2 := by omega
      nlinarith only [ee,hh,u,show 0 ≤ H.card-2 from Nat.zero_le _,
        show 0 ≤ (Y \ Z).card-2 from Nat.zero_le _]
    omega
  by_cases ly : l ∈ Y
  · have pz : P = ∅ := eq_empty_of_forall_notMem fun _ m => (mpPlus.mp m).2 ly
    rw [pz,card_empty]
    change (Y \ Z).card = H.card + _ at q
    rw [b.soloFresh ly,card_singleton] at q
    have spike : (∑ t ∈ H, (loadAt X Y Z t-H.card)) ≤ 1 := by
      apply sparseSum
      · intro t m
        have u : loadAt X Y Z t ≤ H.card+1 := b.maxLoad m
        omega
      intro t m w j p s
      exact b.uniqueSat ly m j (Nat.lt_of_sub_pos p) (Nat.lt_of_sub_pos s)
    have adj := sum_le_sum (s:=H) fun t _ =>
      (show loadAt X Y Z t ≤ H.card + (loadAt X Y Z t-H.card) by omega)
    rw [sum_add_distrib,sumNat] at adj
    rw [q,add_mul,one_mul] at gh
    rw [q]
    omega
  change (Y \ Z).card = H.card + _ at q
  rw [b.pairFresh ly,card_pair b.kl] at q
  rw [q,add_mul] at gh
  rw [mul_add,mul_one] at cap
  rw [q]
  by_cases g : (Y \ Z).card = r.card + 1 ∧ 0 < P.card
  · have u : (∑ t ∈ H, loadAt X Y Z t) ≤ H.card*H.card :=
      sumBound (fun _ m => b.noSatPlus g.1 (card_pos.mp g.2) m)
    omega
  omega

lemma finish :
    surplus X Y Z + surplus Y X Z ≤ budget X Z + budget Y Z := by
  have w := b.toBase.overrun b.vl
  have g := b.opposite
  have p := b.payOpposite
  have f : budget Y Z = (Y \ Z).card * (Z.card-2) + (Y \ Z).card := by
    have n := b.n
    rw [budget,show Z.card-1 = Z.card-2+1 by omega,mul_add,mul_one]
  omega

end Corner

end
end MmsAvg

open MmsAvg Finset Classical

theorem mms_rule_projection_surplus {α : Type} [DecidableEq α]
    {X Y Z : Finset (MmsAvg.V α)} (sx : MmsAvg.Sep X) (sy : MmsAvg.Sep Y) (sz : MmsAvg.Sep Z)
    (n : 3 ≤ Z.card) (e : X.card = Z.card) (f : Y.card = Z.card) :
    MmsAvg.surplus X Y Z + MmsAvg.surplus Y X Z ≤ MmsAvg.budget X Z + MmsAvg.budget Y Z := by
  have run (X Y : Finset (V α)) (sx : Sep X) (sy : Sep Y)
      (e : X.card = Z.card) (f : Y.card = Z.card)
      (bad : budget X Z < surplus X Y Z) :
      surplus X Y Z + surplus Y X Z ≤ budget X Z + budget Y Z := by
    have z := mms_projection_two_exception sx sy sz n e f bad
    obtain ⟨u,v,d,a⟩ := card_eq_two.mp z
    obtain ⟨k,l,g,r⟩ := card_eq_two.mp ((equal_diff e).symm.trans z)
    have h : Base X Y Z u v k l := ⟨sx,sy,sz,n,e,f,bad,a,r,d,g⟩
    obtain ⟨i,j,s,t,b,w⟩ := h.corner
    exact Corner.finish (u:=i) (v:=j) (k:=s) (l:=t) ⟨b,w⟩
  by_cases h : budget X Z < surplus X Y Z
  · exact run _ _ sx sy e f h
  by_cases p : budget Y Z < surplus Y X Z
  · have := run _ _ sy sx f e p
    omega
  omega
