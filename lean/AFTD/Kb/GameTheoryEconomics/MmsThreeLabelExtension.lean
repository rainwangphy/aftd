import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_three_label_extension

Topic: fair_division   Node: c86e12ad6580

Provenance: original. Related work: OP-4106, session 4 of subadditive_half_mms. Label-growth approach from experiments 75865 and 75866, proof in state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2502.05141 Theorem 3 on the existence question for three agents and arXiv:2612.31277 §4 on the general question.

Three agents each have n pairwise disjoint classes of goods, on the same ground set. Each class has a monotone self-dual winning rule on subsets of the ground set. A label denotes one class. A tuple of labels, one per participating agent, is feasible if pairwise disjoint sets can be given to those agents that win according to their chosen rules. Let n be at least 19. If P is the set of all feasible label pairs for the first two agents and G the set of all feasible label triples for all three agents, counting each tuple just once, then |G| ≥ (n−2)|P|.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace MmsTrio
open Finset Classical
noncomputable section
variable {α : Type} [DecidableEq α] {n : ℕ}

abbrev Game (α : Type) := Finset α → Prop
def rules (X : Row α n) := univ.image fun i => (X.atL i).W

lemma distinct (X : Row α n) : Function.Injective (fun i => (X.atL i).W) := by
  intro i j h
  change (X.atL i).W = (X.atL j).W at h
  have g := (mms_self_dual_full (X.atL j).dual).2.1
  rw [←h] at g
  exact uniq _ X (show arrow (X.atL i) (X.atL i) from
    (mms_self_dual_full (X.atL i).dual).2.1) g

lemma size (X : Row α n) : (rules X).card = n := by
  rw [rules,card_image_of_injective _ (distinct X),card_univ,Fintype.card_fin]

lemma mem (X : Row α n) (i) : (X.atL i).W ∈ rules X :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

def avoid (X : Row α n) (S : Finset (Game α)) :=
  univ.filter fun i => (X.atL i).W ∉ S

lemma avoided (X : Row α n) (S : Finset (Game α)) :
    (avoid X S).card = (rules X \ S).card := by
  let f (i) := (X.atL i).W
  have e : (avoid X S).image f = rules X \ S := by
    ext g
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨mem X i,(mem_filter.mp hi).2⟩
    intro h
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,v⟩,rfl⟩
  rw [←e,card_image_of_injective _ (distinct X)]

def common (X Y Z : Row α n) := rules X ∩ rules Y ∩ rules Z

lemma remain (X Y Z : Row α n) {p} (h : Bads X Y Z p) :
    (X.atL p.1).W ∉ common X Y Z := by
  intro m
  obtain ⟨u,b⟩ := mem_inter.mp m
  have a := (mem_inter.mp u).2
  obtain ⟨j,_,eq⟩ := mem_image.mp a
  obtain ⟨k,_,eq'⟩ := mem_image.mp b
  have jy : j ≠ p.2.1 := by intro e; subst j; exact h.1 eq.symm
  have kz : k ≠ p.2.2 := by intro e; subst k; exact h.2.2.1 eq'
  have g : (X.atL p.1).W ((Y.atL j).C ∩ (Z.atL k).C) := by
    rw [←eq,mms_self_dual_local (Y.atL j).dual,eq,←eq']
    exact (mms_self_dual_full (Z.atL k).dual).2.1
  obtain ⟨T,v,w⟩ := pair _ _ h.2.1
  have y := (mms_self_dual_local (Y.atL p.2.1).dual _).mpr v
  exact h.2.2.2 ⟨_,_,_,g,y,w,
    (Y.sep _ _ jy).mono inter_subset_left inter_subset_left,
    (Z.sep _ _ kz).mono inter_subset_right sdiff_subset,
    (off _ _).symm.mono_left inter_subset_right⟩

lemma reduced (X Y Z : Row α n) (E : Finset (Triple n)) (bad : ∀ p ∈ E, Bads X Y Z p) :
    E.card ≤ 18*((avoid X (rules Z)).card + (avoid Y (rules Z)).card) := by
  let S := common X Y Z
  have h := estimate X Y Z (avoid X S) (avoid Y S) (avoid Z S) E (by
    intro p hp
    have a := bad p hp
    have b : Bads Y Z X (p.2.1,p.2.2,p.1) := cycle a
    have c : Bads Z X Y (p.2.2,p.1,p.2.1) := cycle b
    refine ⟨a,mem_filter.mpr ⟨mem_univ _,remain X Y Z a⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · intro m
      apply remain Y Z X b
      simp only [S,common,mem_inter] at m ⊢
      exact ⟨⟨m.1.2,m.2⟩,m.1.1⟩
    · intro m
      apply remain Z X Y c
      simp only [S,common,mem_inter] at m ⊢
      exact ⟨⟨m.2,m.1.1⟩,m.1.2⟩)
  have sx : S ⊆ rules X := fun _ m => (mem_inter.mp (mem_inter.mp m).1).1
  have sy : S ⊆ rules Y := fun _ m => (mem_inter.mp (mem_inter.mp m).1).2
  have sz : S ⊆ rules Z := fun _ m => (mem_inter.mp m).2
  have t : rules Z \ S ⊆ (rules Z \ rules X) ∪ (rules Z \ rules Y) := by
    intro a
    simp only [S,common,mem_sdiff,mem_inter,mem_union]; tauto
  have u := (card_le_card t).trans (card_union_le _ _)
  have xz := card_sdiff_add_card_inter (rules X) (rules Z)
  have yz := card_sdiff_add_card_inter (rules Y) (rules Z)
  have zx := card_sdiff_add_card_inter (rules Z) (rules X)
  have zy := card_sdiff_add_card_inter (rules Z) (rules Y)
  rw [inter_comm] at zx zy
  simp only [avoided,card_sdiff_of_subset sx,card_sdiff_of_subset sy,card_sdiff_of_subset sz,
    size] at h u xz yz zx zy ⊢
  omega


abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Triple' (n : ℕ) := Pair n × Fin n

lemma scarce (X Z : Row α n) (P : Finset (Pair n)) (f : Pair n → Fin n)
    (low : ∀ i, n-1 ≤ (P.filter fun p => f p = i).card) :
    (((P ×ˢ (univ : Finset (Fin n))).filter fun t =>
      (X.atL (f t.1)).W = (Z.atL t.2).W).card) +
      (n-1)*(avoid X (rules Z)).card ≤ P.card := by
  let A := avoid X (rules Z)
  let H := P.filter fun p => f p ∈ A
  let T := (P ×ˢ (univ : Finset (Fin n))).filter fun t =>
      (X.atL (f t.1)).W = (Z.atL t.2).W
  have c : (n-1)*A.card ≤ H.card := by
    have e : H.card = ∑ i ∈ A, (H.filter fun p => f p = i).card :=
      card_eq_sum_card_fiberwise (f:=f) (fun _ h => (mem_filter.mp h).2)
    have l (i) (hi : i ∈ A) : n-1 ≤ (H.filter fun p => f p = i).card := by
      apply le_trans (low i)
      apply card_le_card
      intro p hp
      obtain ⟨m,r⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,r.symm ▸ hi⟩,r⟩
    rw [e,mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum l
  have s : T.card ≤ (P \ H).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro t ht
      obtain ⟨m,r⟩ := mem_filter.mp ht
      apply mem_sdiff.mpr
      refine ⟨(mem_product.mp m).1,fun h => ?_⟩
      apply (mem_filter.mp (mem_filter.mp h).2).2
      rw [r]
      exact mem _ _
    intro t ht u hu eq
    obtain ⟨_,a⟩ := mem_filter.mp ht
    obtain ⟨_,b⟩ := mem_filter.mp hu
    change t.1 = u.1 at eq
    rw [eq] at a
    exact Prod.ext eq (distinct Z (a.symm.trans b))
  exact (Nat.add_le_add s c).trans_eq (card_sdiff_add_card_eq_card (filter_subset _ _))

lemma two_iff (x y : Rule α) :
    (∃ S T, x.W S ∧ y.W T ∧ Disjoint S T) ↔ x.W ≠ y.W := by
  constructor
  · rintro ⟨S,T,a,b,d⟩ e
    rw [←e] at b
    exact clash x a b d
  intro ne
  obtain ⟨S,a,b⟩ := pair x y ne
  exact ⟨_,_,a,b,(off _ _).symm⟩

lemma ample (x : Rule α) (Y : Row α n) :
    n-1 ≤ (univ.filter fun j => x.W ≠ (Y.atL j).W).card := by
  have t : (univ.filter fun j => x.W = (Y.atL j).W).card ≤ 1 :=
    card_le_one.mpr fun i hi j hj =>
      distinct Y ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have e := card_filter_add_card_filter_not (s:=univ) (fun j => x.W = (Y.atL j).W)
  rw [card_univ,Fintype.card_fin] at e
  change n-1 ≤ (univ.filter fun j => ¬ x.W = (Y.atL j).W).card
  omega

lemma grow (X Y Z : Row α n) (big : 19 ≤ n)
    (P : Finset (Pair n)) (G : Finset (Triple' n))
    (good : ∀ p, p ∈ P ↔ (X.atL p.1).W ≠ (Y.atL p.2).W)
    (three : ∀ t, t ∈ G ↔ Pack (X.atL t.1.1) (Y.atL t.1.2) (Z.atL t.2)) :
    (n-2)*P.card ≤ G.card := by
  let V := P ×ˢ (univ : Finset (Fin n))
  let S := V.filter fun t => (X.atL t.1.1).W = (Z.atL t.2).W
  let T := V.filter fun t => (Y.atL t.1.2).W = (Z.atL t.2).W
  let U := V \ (G ∪ S ∪ T)
  let a := (avoid X (rules Z)).card
  let b := (avoid Y (rules Z)).card
  have s : S.card + (n-1)*a ≤ P.card := by
    apply scarce X Z P Prod.fst
    intro i
    apply le_trans (ample (X.atL i) Y)
    refine card_le_card_of_injOn (fun j => (i,j)) ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨(good _).mpr (mem_filter.mp hj).2,rfl⟩
    exact fun _ _ _ _ e => (Prod.mk.inj e).2
  have t : T.card + (n-1)*b ≤ P.card := by
    apply scarce Y Z P Prod.snd
    intro i
    apply le_trans (ample (Y.atL i) X)
    refine card_le_card_of_injOn (fun j => (j,i)) ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨(good _).mpr (Ne.symm (mem_filter.mp hj).2),rfl⟩
    exact fun _ _ _ _ e => (Prod.mk.inj e).1
  have u : U.card ≤ 18*(a+b) := by
    let f (t : Triple' n) : Triple n := (t.1.1,t.1.2,t.2)
    have inj : Function.Injective f :=
      (show Function.LeftInverse (fun p : Triple n => ((p.1,p.2.1),p.2.2)) f from fun _ => rfl).injective
    rw [←card_image_of_injective U inj]
    apply reduced X Y Z
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨m,q⟩ := mem_sdiff.mp hr
    exact ⟨(good _).mp (mem_product.mp m).1,
      fun e => q (mem_union.mpr <| Or.inr (mem_filter.mpr ⟨m,e⟩)),
      fun e => q (mem_union.mpr <| Or.inl (mem_union.mpr <| Or.inr (mem_filter.mpr ⟨m,e.symm⟩))),
      fun h => q (mem_union.mpr <| Or.inl (mem_union.mpr <| Or.inl ((three _).mpr h)))⟩
  have cover : V ⊆ (G ∪ S ∪ T) ∪ U := by
    intro t ht
    simp only [U,mem_union,mem_sdiff,ht,true_and]; tauto
  have c := (card_le_card cover).trans (card_union_le _ _)
  have d := card_union_le (G ∪ S) T
  have e := card_union_le G S
  have sz : V.card = P.card*n := by simp [V]
  have cost : 18*(a+b) ≤ (n-1)*a+(n-1)*b := by
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have tot : (n-2)*P.card+2*P.card = P.card*n := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega),mul_comm]
  omega
end
end MmsTrio

theorem mms_three_label_extension {α : Type} [DecidableEq α] (n : ℕ) (hn : 19 ≤ n)
    (C : Fin 3 → Fin n → Finset α) (W : Fin 3 → Fin n → Finset α → Prop)
    (sep : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (dual : ∀ i j, mms_self_dual (C i j) (W i j))
    (P : Finset (Fin n × Fin n)) (G : Finset ((Fin n × Fin n) × Fin n))
    (pairs : ∀ p, p ∈ P ↔ ∃ S T, W 0 p.1 S ∧ W 1 p.2 T ∧ Disjoint S T)
    (triples : ∀ t, t ∈ G ↔ ∃ A B D, W 0 t.1.1 A ∧ W 1 t.1.2 B ∧ W 2 t.2 D ∧
      Disjoint A B ∧ Disjoint A D ∧ Disjoint B D) :
    (n-2)*P.card ≤ G.card := by
  let R (i) := MmsTrio.make n (C i) (W i) (sep i) (dual i)
  exact MmsTrio.grow (R 0) (R 1) (R 2) hn P G
    (fun p => (pairs p).trans (MmsTrio.two_iff ((R 0).atL p.1) ((R 1).atL p.2)))
    triples
