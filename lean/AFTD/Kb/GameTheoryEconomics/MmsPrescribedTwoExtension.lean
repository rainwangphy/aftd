import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_prescribed_two_extension

Topic: fair_division   Node: a1f5a70af109

Provenance: original. Related work: OP-4106, session 6 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/pivot.md, experiments 76652,76658. Extends the (4,3,1) case of arXiv:2502.05141 Theorem 3. Compare arXiv:2612.31277 §4.

Let α be a finite type of goods with decidable equality. Fix positive q and natural n≥q+2 and m≥q+3. There are three families of finite classes D,C,E indexed respectively by Fin q, Fin n, Fin m, each family internally pairwise disjoint. For each class in these families there is a monotone self-dual rule R i,U a,V b respectively on finite sets of goods, self-dual relative to that class. There are labels a,b in the second and third families and q+2 pairwise disjoint finite sets B i, S, T with B i winning for R i for every i, S winning for U a and T winning for V b.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsPivot
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α] {q n m : ℕ}

structure Row (α : Type) [DecidableEq α] (n : ℕ) where
  C : Fin n → Finset α
  W : Fin n → Finset α → Prop
  sep : Pairwise fun j k => Disjoint (C j) (C k)
  dual : ∀ j, mms_self_dual (C j) (W j)

def safe (A : Row α q) (X : Row α n) (I : Finset (Fin q)) :=
  univ.filter fun l => ∀ i ∈ I, ¬ A.W i (X.C l)

def side (X : Row α n) (S : Finset α) (U : Finset (Fin n)) :=
  U.filter fun j => X.W j S

variable {S T : Finset α} {U : Finset (Fin n)} {A : Row α q} {X : Row α n}

lemma split (X : Row α n) (j : Fin n) (S : Finset α) :
    X.W j S ↔ ¬ X.W j Sᶜ := by
  rw [(X.dual j).2 S,←mms_self_dual_local (X.dual j) Sᶜ]
  simp [sdiff_eq_inter_compl]

lemma apart (X : Row α n) (j : Fin n)
    (a : X.W j S) (b : X.W j T) (d : Disjoint S T) : False := by
  exact (split X j S).mp a ((X.dual j).1 _ _ (by
    intro x m
    exact mem_compl.mpr (fun z => disjoint_left.mp d z m)) b)

lemma full (X : Row α n) (j : Fin n) : X.W j univ := by
  have h := split X j univ
  by_contra l
  exact l ((X.dual j).1 _ _ (subset_univ _) (Classical.byContradiction fun z => l (h.mpr z)))

lemma count (A : Row α q) (X : Row α n) (I : Finset (Fin q)) :
    n ≤ (safe A X I).card + I.card := by
  let F (i) := univ.filter fun j => A.W i (X.C j)
  have one (i) (u : i ∈ I) : (F i).card ≤ 1 := by
    apply card_le_one.mpr
    intro j mj k mk
    exact Classical.byContradiction fun g =>
      apart A i (mem_filter.mp mj).2 (mem_filter.mp mk).2 (X.sep g)
  have ub := card_biUnion_le (s:=I) (t:=F)
  have b : (I.biUnion F).card ≤ I.card := (ub.trans (sum_le_sum one)).trans_eq (by simp)
  have s : univ ⊆ (safe A X I ∪ I.biUnion F) := by
    intro j _
    by_cases e : ∀ i ∈ I, ¬ A.W i (X.C j)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    push Not at e
    obtain ⟨i,a,l⟩ := e
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,a,mem_filter.mpr ⟨mem_univ _,l⟩⟩)
  have r := (card_le_card s).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at r
  omega

lemma opposite (X : Row α n) (S : Finset α) (U : Finset (Fin n)) :
    (side X S U).card + (side X Sᶜ U).card = U.card := by
  have e : side X Sᶜ U = U.filter fun j => ¬ X.W j S := by
    ext j
    simp [side,split X j S]
  rw [e,side,card_filter_add_card_filter_not]
end
end MmsPivot

namespace MmsPivot
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α] {q n m : ℕ}
variable {S T : Finset α} {U : Finset (Fin n)} {A : Row α q} {X : Row α n}

lemma adjust (h : S ⊆ T) (low : (side X S U).card ≤ 2) (high : 2 ≤ (side X T U).card) :
    ∃ R : Finset α, S ⊆ R ∧ R ⊆ T ∧ (side X R U).card = 2 := by
  have inc : side X S U ⊆ side X T U := by
    intro j m
    obtain ⟨e,w⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨e,(X.dual j).1 _ _ h w⟩
  obtain ⟨J,a,b,c⟩ := exists_subsuperset_card_eq inc low high
  let R := S ∪ (T ∩ J.biUnion X.C)
  have s : S ⊆ R := subset_union_left
  have t : R ⊆ T := union_subset h inter_subset_left
  have eq : side X R U = J := by
    ext j
    constructor
    · intro m
      obtain ⟨e,w⟩ := mem_filter.mp m
      by_contra z
      have u : X.C j ∩ R ⊆ S := by
        intro x hx
        obtain ⟨l,v⟩ := mem_inter.mp hx
        rcases mem_union.mp v with y|y
        · exact y
        obtain ⟨i,r,p⟩ := mem_biUnion.mp (mem_inter.mp y).2
        exact (disjoint_left.mp (X.sep (show j ≠ i from by rintro rfl; contradiction)) l p).elim
      exact z (a (mem_filter.mpr ⟨e,(X.dual j).1 _ _ u ((mms_self_dual_local (X.dual j) _).mpr w)⟩))
    intro m
    obtain ⟨e,w⟩ := mem_filter.mp (b m)
    refine mem_filter.mpr ⟨e,(X.dual j).1 (X.C j ∩ T) _ ?_ ((mms_self_dual_local (X.dual j) _).mpr w)⟩
    intro x hx
    have e' := mem_inter.mp hx
    exact mem_union_right _ (mem_inter.mpr ⟨e'.2,mem_biUnion.mpr ⟨j,m,e'.1⟩⟩)
  exact ⟨R,s,t,eq ▸ c⟩

def rest (i : Fin q) := (univ : Finset (Fin q)).erase i

def clean (A : Row α q) (i : Fin q) (R : Finset α) :=
  ∀ j ∈ rest i, A.C j ⊆ R ∨ Disjoint (A.C j) R

lemma pivot (A : Row α q) (Y : Row α m) (hq : 0 < q) (many : q+3 ≤ m) :
    ∃ (i : Fin q) (R : Finset α), clean A i R ∧
      2 ≤ (side Y R (safe A Y (rest i))).card ∧
      2 ≤ (side Y Rᶜ (safe A Y (rest i))).card := by
  let P (i : Fin q) := A.C i ∪ if i=⟨0,hq⟩ then (univ.biUnion A.C)ᶜ else ∅
  have includeC (i : Fin q) : A.C i ⊆ P i := subset_union_left
  have apartC (i j : Fin q) (ne : i ≠ j) : Disjoint (A.C i) (P j) := by
    apply disjoint_union_right.mpr
    refine ⟨A.sep ne,?_⟩
    split
    · exact disjoint_left.mpr fun x e h =>
        mem_compl.mp h (mem_biUnion.mpr ⟨i,mem_univ _,e⟩)
    simp
  have covers : univ.biUnion P = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases b : x ∈ univ.biUnion A.C
    · obtain ⟨i,u,l⟩ := mem_biUnion.mp b
      exact mem_biUnion.mpr ⟨i,u,includeC i l⟩
    exact mem_biUnion.mpr ⟨⟨0,hq⟩,mem_univ _,mem_union_right _ (by simp [b])⟩
  let W := safe A Y univ
  have w : 3 ≤ W.card := by
    have u := count A Y univ
    rw [card_univ,Fintype.card_fin] at u
    unfold W
    omega
  let M := univ.filter fun V : Finset (Fin q) => 2 ≤ (side Y (V.biUnion P) W).card
  have e : univ ∈ M := by
    have t : side Y univ W = W := by ext j; simp [side,full Y]
    exact mem_filter.mpr ⟨mem_univ _,by rw [covers,t]; omega⟩
  obtain ⟨V,l,minV⟩ := exists_min_image M card ⟨univ,e⟩
  have ht := (mem_filter.mp l).2
  have ne : V.Nonempty := by
    by_contra! empty
    have z (j) : ¬Y.W j ∅ := fun u => apart Y j u u (by simp)
    simp [empty,side,z] at ht
  obtain ⟨i,b⟩ := ne
  let S := (V.erase i).biUnion P
  let T := V.biUnion P
  have low : (side Y S W).card < 2 := by
    by_contra! u
    exact (card_erase_lt_of_mem b).not_ge (minV _ (mem_filter.mpr ⟨mem_univ _,u⟩))
  let U := safe A Y (rest i)
  have sub : W ⊆ U := fun _ m => mem_filter.mpr ⟨mem_univ _,fun j _ =>
    (mem_filter.mp m).2 j (mem_univ _)⟩
  have large : 4 ≤ U.card := by
    have u := count A Y (rest i)
    rw [rest,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at u
    unfold U rest
    omega
  obtain ⟨K,wk,uk,hk⟩ : ∃ K, W ⊆ K ∧ K ⊆ U ∧ K.card ≤ W.card+1 ∧ 4 ≤ K.card := by
    by_cases t : 4 ≤ W.card
    · exact ⟨W,Subset.rfl,sub,by omega,t⟩
    obtain ⟨K,a,c,p⟩ := exists_subsuperset_card_eq sub (show W.card ≤ 4 by omega) large
    exact ⟨K,a,c,by omega,by omega⟩
  have l' : (side Y S K).card ≤ 2 := by
    have y : side Y Sᶜ W ⊆ side Y Sᶜ K := filter_subset_filter _ wk
    have d := card_le_card y
    have c := opposite Y S W
    have f := opposite Y S K
    omega
  have t' : 2 ≤ (side Y T K).card :=
    ht.trans (card_le_card (filter_subset_filter _ wk))
  obtain ⟨R,sr,rt,eq⟩ := adjust (biUnion_subset_biUnion_of_subset_left P (erase_subset i V)) l' t'
  have rev := opposite Y R K
  refine ⟨i,R,?_,eq.symm.le.trans (card_le_card (filter_subset_filter _ uk)),
    le_trans (show 2 ≤ (side Y Rᶜ K).card by omega) (card_le_card (filter_subset_filter _ uk))⟩
  intro j mj
  by_cases c : j ∈ V
  · left
    exact fun x hx => sr (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨(mem_erase.mp mj).1,c⟩,includeC j hx⟩)
  right
  apply disjoint_left.mpr
  intro x hx z
  obtain ⟨k,g,w'⟩ := mem_biUnion.mp (rt z)
  exact disjoint_left.mp (apartC j k (by rintro rfl; contradiction)) hx w'
end
end MmsPivot

namespace MmsPivot
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α] {q n m : ℕ}
def served (A : Row α q) (X : Row α n) (Y : Row α m) :=
  ∃ (x : Fin n) (y : Fin m) (S T : Finset α) (B : Fin q → Finset α),
    X.W x S ∧ Y.W y T ∧ Disjoint S T ∧ (∀ i, A.W i (B i) ∧ Disjoint (B i) (S ∪ T)) ∧
    Pairwise fun i j => Disjoint (B i) (B j)

variable {S T : Finset α} {A : Row α q} {X : Row α n} {Y : Row α m} {i : Fin q}

lemma reject (bad : ¬ served A X Y) (x : Fin n) (y : Fin m)
    (g : X.W x S) (h : Y.W y T) (d : Disjoint S T) :
    ∃ i, A.W i (S ∪ T) := by
  by_contra! no
  apply bad
  refine ⟨x,y,S,T,fun i => A.C i \ (S ∪ T),g,h,d,fun i => ⟨?_,sdiff_disjoint⟩,?_⟩
  · exact Classical.byContradiction fun l => no i (((A.dual i).2 _).mpr l)
  intro i j n
  exact (A.sep n).mono sdiff_subset sdiff_subset

lemma force {R : Finset α} (bad : ¬ served A X Y) (c : clean A i R)
    {x : Fin n} {y : Fin m}
    (u : x ∈ side X R (safe A X (rest i))) (v : y ∈ side Y Rᶜ (safe A Y (rest i))) :
    A.W i ((X.C x ∩ R) ∪ (Y.C y ∩ Rᶜ)) := by
  have s : Disjoint (X.C x ∩ R) (Y.C y ∩ Rᶜ) :=
    Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
  obtain ⟨j,w⟩ := reject bad x y ((mms_self_dual_local (X.dual x) _).mpr (mem_filter.mp u).2)
    ((mms_self_dual_local (Y.dual y) _).mpr (mem_filter.mp v).2) s
  by_cases e : j = i
  · exact e ▸ w
  have j' : j ∈ rest i := mem_erase.mpr ⟨e,mem_univ _⟩
  have z := (mms_self_dual_local (A.dual j) _).mpr w
  rcases c j j' with t|t
  · exfalso
    apply (mem_filter.mp (mem_filter.mp u).1).2 j j'
    refine (A.dual j).1 _ _ ?_ z
    intro a m
    obtain ⟨mj,g⟩ := mem_inter.mp m
    exact (mem_inter.mp ((mem_union.mp g).resolve_right fun k =>
      mem_compl.mp (mem_inter.mp k).2 (t mj))).1
  exfalso
  apply (mem_filter.mp (mem_filter.mp v).1).2 j j'
  refine (A.dual j).1 _ _ ?_ z
  intro a m
  obtain ⟨mj,g⟩ := mem_inter.mp m
  exact (mem_inter.mp ((mem_union.mp g).resolve_left fun k =>
    disjoint_left.mp t mj (mem_inter.mp k).2)).1

lemma two {R : Finset α} (c : clean A i R)
    (u : 2 ≤ (side X R (safe A X (rest i))).card)
    (v : 2 ≤ (side Y Rᶜ (safe A Y (rest i))).card) :
    served A X Y := by
  by_contra bad
  obtain ⟨x,a,x',a',ne⟩ := one_lt_card.mp u
  obtain ⟨y,b,y',b',neq⟩ := one_lt_card.mp v
  apply apart A i (force bad c a b) (force bad c a' b')
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨(X.sep ne).mono inter_subset_left inter_subset_left,
      Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right⟩,
     disjoint_union_right.mpr ⟨Disjoint.mono inter_subset_right inter_subset_right
       (Disjoint.symm disjoint_compl_right),(Y.sep neq).mono inter_subset_left inter_subset_left⟩⟩

lemma solve (A : Row α q) (X : Row α n) (Y : Row α m) (hq : 0 < q)
    (x : q+2 ≤ n) (y : q+3 ≤ m) : served A X Y := by
  obtain ⟨i,R,g,b,c⟩ := pivot A Y hq y
  have s : 3 ≤ (safe A X (rest i)).card := by
    have r := count A X (rest i)
    have k : (rest i).card = q-1 := by rw [rest,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have d := opposite X R (safe A X (rest i))
  by_cases h : 2 ≤ (side X R (safe A X (rest i))).card
  · exact two g h c
  have gr : clean A i Rᶜ := by
    intro j m
    rcases g j m with a|a
    · exact Or.inr (Disjoint.mono_left a disjoint_compl_right)
    exact Or.inl fun _ u => mem_compl.mpr (fun v => disjoint_left.mp a u v)
  exact two gr (by omega) (by simpa)
end
end MmsPivot

theorem mms_prescribed_two_extension {α : Type} [DecidableEq α] [Fintype α]
    (q n m : ℕ) (hq : 0 < q) (x : q+2 ≤ n) (y : q+3 ≤ m)
    (D : Fin q → Finset α) (C : Fin n → Finset α) (E : Fin m → Finset α)
    (R : Fin q → Finset α → Prop) (U : Fin n → Finset α → Prop) (V : Fin m → Finset α → Prop) :
    (Pairwise fun i j => Disjoint (D i) (D j)) →
    (Pairwise fun i j => Disjoint (C i) (C j)) →
    (Pairwise fun i j => Disjoint (E i) (E j)) →
    (∀ i, mms_self_dual (D i) (R i)) →
    (∀ i, mms_self_dual (C i) (U i)) →
    (∀ i, mms_self_dual (E i) (V i)) →
    ∃ (a : Fin n) (b : Fin m) (S T : Finset α) (B : Fin q → Finset α),
      U a S ∧ V b T ∧ Disjoint S T ∧ (∀ i, R i (B i) ∧ Disjoint (B i) (S ∪ T)) ∧
      Pairwise fun i j => Disjoint (B i) (B j) := by
  intro a c e f g h
  exact MmsPivot.solve ⟨D,R,a,f⟩ ⟨C,U,c,g⟩ ⟨E,V,e,h⟩ hq x y
