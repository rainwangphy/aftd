import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsProjectionTwoException
import AFTD.Kb.GameTheoryEconomics.MmsRuleProjectionSurplus
import AFTD.Kb.GameTheoryEconomics.MmsThreeLabelExtension
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.Tcs.V

/-!
# mms_three_averaged_projection

Topic: fair_division   Node: 144c2364b5c7

Provenance: helper lemma. OP-4106, session 5 of subadditive_half_mms. Symmetric variant of the ordered bound refuted in experiment 76243. Grid test 76244. See state/campaigns/subadditive_half_mms/session5.md. Compare arXiv:2612.31277 §4 on the open question and arXiv:2502.05141 on the few-agent case.

Three agents each have n ≥ 3 disjoint classes on m goods and a monotone self-dual rule per class. F counts pairs of labels of the first two agents admitting disjoint wins. B counts the extensions of such pairs by a label of the third row that fail to admit three disjoint wins. Let H1 and H2 count the distinct pairs in the projections of B retaining the first and third, or second and third, labels respectively. For every such instance 2|B|+2n ≤ 2|F|+H1+H2.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}

def charge (X Y Z : Finset (V α)) := ∑ z ∈ Z, ∑ x ∈ X, cost Y x z

lemma charges (sx : Sep X) (sy : Sep Y) (sz : Sep Z) :
    charge X Y Z = score X Y Z + ∑ x ∈ X ∩ Z, cost Y x x := by
  have e : ∑ z ∈ Z \ X, ∑ x ∈ X, cost Y x z = score X Y Z := by
    apply sum_congr rfl
    intro z m
    symm
    apply sum_subset sdiff_subset
    intro x i j
    have a : x ∈ Z := by_contra fun h => j (mem_sdiff.mpr ⟨i,h⟩)
    exact sep_cost sy (sz a (mem_sdiff.mp m).1 (fun h => (mem_sdiff.mp m).2 (h ▸ i)))
  have f : ∑ z ∈ Z ∩ X, ∑ x ∈ X, cost Y x z = ∑ z ∈ X ∩ Z, cost Y z z := by
    rw [inter_comm Z X]
    apply sum_congr rfl
    intro z m
    exact sum_eq_single_of_mem z (mem_inter.mp m).1
      (fun _ i h => sep_cost sy (sx i (mem_inter.mp m).1 h))
  rw [←e,←f,←sum_union (show Disjoint (Z \ X) (Z ∩ X) by
    rw [disjoint_left]; simp; tauto),show (Z \ X) ∪ (Z ∩ X) = Z by ext; simp; tauto]
  rfl

lemma charge_le (sx : Sep X) (sy : Sep Y) (sz : Sep Z) {n : ℕ}
    (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) (hn : 3 ≤ n) :
    charge X Y Z + n + budget X Z + (X ∩ Y).card ≤ n*n + surplus X Y Z := by
  have d := sumBound (A:=X ∩ Z) (fun x _ => raw_bound (Y:=Y) (by omega) x x)
  rw [sum_add_distrib,countIf,show ((X ∩ Z).filter fun x => x ∈ Y) = ((X ∩ Z) ∩ Y) by
    ext; simp; tauto,hy] at d
  have p := card_sdiff_add_card_inter (X ∩ Y) Z
  rw [show (X ∩ Y) \ Z = ((X \ Z) ∩ Y) by ext; simp; tauto,
      show (X ∩ Y) ∩ Z = ((X ∩ Z) ∩ Y) by ext; simp; tauto] at p
  have q : (X \ Z).card*(n-1)+(X ∩ Z).card*(n-1) + n = n*n := by
    rw [← add_mul,card_sdiff_add_card_inter,hx,←Nat.mul_succ,show (n-1).succ=n by omega]
  rw [charges sx sy sz,budget,hz,surplus]
  omega

end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}

variable {n : ℕ}
def row (a : Fin n → V α) := univ.image a
lemma atRow (a : Fin n → V α) (i) : a i ∈ row a := mem_image.mpr ⟨i,mem_univ _,rfl⟩
lemma lab_inj {a : Fin n → V α} (s : Pairwise fun i j => Apart (a i) (a j)) :
    Function.Injective a := fun _ _ h => byContradiction fun e => aneq (s e) h
lemma lab_card {a : Fin n → V α} (s : Pairwise fun i j => Apart (a i) (a j)) :
    (row a).card = n := by
  rw [row,card_image_of_injective _ (lab_inj s),card_univ,Fintype.card_fin]
lemma lab_sep {a : Fin n → V α} (s : Pairwise fun i j => Apart (a i) (a j)) :
    Sep (row a) := by
  intro x i y j ne
  obtain ⟨p,_,rfl⟩ := mem_image.mp i
  obtain ⟨q,_,rfl⟩ := mem_image.mp j
  exact s (fun h => ne (congrArg a h))

variable {a b c : Fin n → V α}
lemma goodPairs (i : Function.Injective a) (j : Function.Injective b)
    (F : Finset (Fin n × Fin n)) (h : ∀ p, p ∈ F ↔ a p.1 ≠ b p.2) :
    F.card + (row a ∩ row b).card = n*n := by
  have e (p : Fin n × Fin n) : p ∈ univ \ F ↔ a p.1 = b p.2 := by
    simp [h p]
  have f : (univ \ F).card = (row a ∩ row b).card := by
    apply card_bij (fun p _ => a p.1)
    · intro p m
      exact mem_inter.mpr ⟨atRow _ _,(e p).mp m ▸ atRow b p.2⟩
    · intro p m q l r
      exact Prod.ext (i r) (j (((e p).mp m).symm.trans (r.trans ((e q).mp l))))
    intro x m
    obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_inter.mp m).1
    obtain ⟨q,_,l⟩ := mem_image.mp (mem_inter.mp m).2
    exact ⟨(p,q),(e _).mpr l.symm,rfl⟩
  rw [←f,add_comm,card_sdiff_add_card_eq_card (subset_univ _),card_univ,
    Fintype.card_prod,Fintype.card_fin]

abbrev Tr (n : ℕ) := Fin n × Fin n × Fin n
def BadSet (a b c : Fin n → V α) (B : Finset (Tr n)) :=
  ∀ p, p ∈ B ↔ a p.1 ≠ b p.2.1 ∧ Fail (a p.1) (b p.2.1) (c p.2.2)

lemma countB (i : Function.Injective a) (j : Function.Injective b) (k : Function.Injective c)
    {B : Finset (Tr n)} (h : BadSet a b c B) :
    B.card = ∑ z ∈ row c, ∑ x ∈ row a, (L (row b) x z).card := by
  let f (p : Tr n) := (c p.2.2,a p.1)
  have m : Set.MapsTo f (↑B) ↑(row c ×ˢ row a) := fun _ _ => mem_product.mpr ⟨atRow _ _,atRow _ _⟩
  rw [card_eq_sum_card_fiberwise m,sum_product]
  refine sum_congr rfl fun z u => sum_congr rfl fun x v => ?_
  obtain ⟨t,_,rfl⟩ := mem_image.mp u
  obtain ⟨r,_,rfl⟩ := mem_image.mp v
  apply card_bij (fun p _ => b p.2.1)
  · intro p hp
    obtain ⟨o,l⟩ := mem_filter.mp hp
    obtain ⟨l₁,l₂⟩ := Prod.mk.inj l
    rw [←l₁,←l₂]
    exact ml.mpr ⟨atRow _ _,(h p).mp o⟩
  · intro p hp q hq l
    obtain ⟨u,v⟩ := Prod.mk.inj ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    exact Prod.ext (i v) (Prod.ext (j l) (k u))
  intro y hy
  obtain ⟨w,_,rfl⟩ := mem_image.mp (ml.mp hy).1
  exact ⟨(r,w,t),mem_filter.mpr ⟨(h _).mpr (ml.mp hy).2,rfl⟩,rfl⟩
end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}
variable {n : ℕ} {a b c : Fin n → V α}

lemma countH (i : Function.Injective a) (k : Function.Injective c)
    {B : Finset (Tr n)} (h : BadSet a b c B) :
    (B.image fun t => (t.1,t.2.2)).card =
      ∑ z ∈ row c, ∑ x ∈ row a, if (L (row b) x z).Nonempty then 1 else 0 := by
  let P (p : V α × V α) := (L (row b) p.2 p.1).Nonempty
  have d := countIf (row c ×ˢ row a) P
  rw [sum_product] at d
  refine Eq.trans ?_ d.symm
  apply card_bij (fun p _ => (c p.2,a p.1))
  · intro p m
    obtain ⟨t,ht,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨atRow _ _,atRow _ _⟩,
      b t.2.1,ml.mpr ⟨atRow _ _,(h t).mp ht⟩⟩
  · intro p _ q _ l
    exact Prod.ext (i (Prod.mk.inj l).2) (k (Prod.mk.inj l).1)
  rintro ⟨z,x⟩ m
  obtain ⟨u,y,w⟩ := mem_filter.mp m
  obtain ⟨v,l⟩ := mem_product.mp u
  change z ∈ row c at v
  change x ∈ row a at l
  obtain ⟨s,_,rfl⟩ := mem_image.mp v
  obtain ⟨t,_,rfl⟩ := mem_image.mp l
  obtain ⟨r,_,rfl⟩ := mem_image.mp (ml.mp w).1
  exact ⟨(t,s),mem_image.mpr ⟨(t,r,s),(h _).mpr (ml.mp w).2,rfl⟩,rfl⟩

lemma excess (i : Function.Injective a) (j : Function.Injective b) (k : Function.Injective c)
    {B : Finset (Tr n)} (h : BadSet a b c B) :
    B.card ≤ (B.image fun t => (t.1,t.2.2)).card + charge (row a) (row b) (row c) := by
  rw [countH i k h,countB i j k h,charge,←sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [cost,←card_pos]
  split <;> omega

lemma finalCount (hn : 3 ≤ n) (s : Pairwise fun i j => Apart (a i) (a j))
    (u : Pairwise fun i j => Apart (b i) (b j)) (v : Pairwise fun i j => Apart (c i) (c j))
    (F : Finset (Fin n × Fin n)) (r : ∀ p, p ∈ F ↔ a p.1 ≠ b p.2)
    (B : Finset (Tr n)) (h : BadSet a b c B) :
    2 * B.card + 2 * n ≤ 2 * F.card + (B.image fun t => (t.1,t.2.2)).card +
      (B.image fun t => (t.2.1,t.2.2)).card := by
  let f (p : Tr n) := (p.2.1,p.1,p.2.2)
  have fi : Function.Injective f := Function.Involutive.injective (show Function.Involutive f from fun _ => rfl)
  have tr : BadSet b a c (B.image f) := by
    intro t
    constructor
    · intro m
      obtain ⟨p,w,rfl⟩ := mem_image.mp m
      exact ⟨((h _).mp w).1.symm,((h _).mp w).2.rev⟩
    rintro ⟨e,g⟩
    exact mem_image.mpr ⟨f t,(h _).mpr ⟨e.symm,g.rev⟩,rfl⟩
  have l := excess (lab_inj s) (lab_inj u) (lab_inj v) h
  have p := excess (lab_inj u) (lab_inj s) (lab_inj v) tr
  rw [card_image_of_injective _ fi,image_image] at p
  change B.card ≤ (B.image fun t => (t.2.1,t.2.2)).card + _ at p
  have e := goodPairs (lab_inj s) (lab_inj u) F r
  have q := charge_le (lab_sep s) (lab_sep u) (lab_sep v) (lab_card s) (lab_card u) (lab_card v) hn
  have g := charge_le (lab_sep u) (lab_sep s) (lab_sep v) (lab_card u) (lab_card s) (lab_card v) hn
  rw [inter_comm (row b) (row a)] at g
  have o := mms_rule_projection_surplus (lab_sep s) (lab_sep u) (lab_sep v) (by rw [lab_card v]; exact hn)
    ((lab_card s).trans (lab_card v).symm) ((lab_card u).trans (lab_card v).symm)
  omega
end
end MmsAvg

theorem mms_three_averaged_projection (n m : ℕ) (hn : 3 ≤ n)
    (C : Fin 3 → Fin n → Finset (Fin m))
    (W : Fin 3 → Fin n → Finset (Fin m) → Prop)
    (F : Finset (Fin n × Fin n)) (B : Finset (Fin n × Fin n × Fin n)) :
    (∀ i, Pairwise fun j l => Disjoint (C i j) (C i l))
    → (∀ i j, mms_self_dual (C i j) (W i j))
    → (∀ p, p ∈ F ↔ ∃ X Y, W 0 p.1 X ∧ W 1 p.2 Y ∧ Disjoint X Y)
    → (∀ t, t ∈ B ↔ (t.1,t.2.1) ∈ F ∧ ¬ ∃ X Y Z,
      W 0 t.1 X ∧ W 1 t.2.1 Y ∧ W 2 t.2.2 Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) →
    2 * B.card + 2 * n ≤ 2 * F.card + (B.image fun t => (t.1,t.2.2)).card +
      (B.image fun t => (t.2.1,t.2.2)).card := by
  classical
  intro sep dual pairs bad
  choose R eq using fun i j => MmsAvg.core (W i j) (C i j) (dual i j)
  have sub (i j) : (R i j).val.C ⊆ C i j := (R i j).property _
    (by rw [eq]; exact dual i j)
  have s (i) : Pairwise fun p q => MmsAvg.Apart (R i p) (R i q) := fun p q ne =>
    (sep i ne).mono (sub i p) (sub i q)
  have feasible (p : Fin n × Fin n) : p ∈ F ↔ R 0 p.1 ≠ R 1 p.2 := by
    rw [pairs p,←eq 0 p.1,←eq 1 p.2,MmsTrio.two_iff]
    exact ⟨fun h e => h (by rw [e]),fun h e => h (MmsAvg.same e)⟩
  apply MmsAvg.finalCount hn (s 0) (s 1) (s 2) F feasible B
  intro t
  rw [bad t,feasible]
  simp only [MmsAvg.Fail,MmsTrio.Pack,eq]
