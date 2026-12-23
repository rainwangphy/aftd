import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_three_distinct_failure_bound

Topic: fair_division   Node: 1e459dc0441c

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Label-growth approach from experiments 75865 and 75866, proof in state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2502.05141 Theorem 3 on the existence question for three agents and arXiv:2612.31277 §4 on the general question.

Three agents each have n pairwise disjoint classes of goods, on the same ground set. Each class has a monotone self-dual winning rule on subsets of the ground set. A label denotes one class. A tuple of labels, one per participating agent, is feasible if pairwise disjoint sets can be given to those agents that win according to their chosen rules. Any set of infeasible triples whose three rules in each triple are pairwise distinct as predicates has cardinality at most 18n.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

namespace MmsTrio
open Finset Classical
noncomputable section

structure Rule (α : Type) [DecidableEq α] where
  C : Finset α
  W : Finset α → Prop
  dual : mms_self_dual C W

structure Row (α : Type) [DecidableEq α] (n : ℕ) where
  atL : Fin n → Rule α
  sep : ∀ i j, i ≠ j → Disjoint (atL i).C (atL j).C

variable {α : Type} [DecidableEq α] {n : ℕ}

def arrow (x y : Rule α) := x.W y.C

lemma wins (x : Rule α) {S T} (h : x.W S) (sub : S ⊆ T) : x.W T := x.dual.1 _ _ sub h

lemma rest (x : Rule α) {S} (h : ¬x.W S) : x.W (x.C \ S) :=
  Classical.byContradiction (fun no => h ((x.dual.2 _).mpr no))

lemma clash (x : Rule α) {S T} (a : x.W S) (b : x.W T) (d : Disjoint S T) : False := by
  apply (x.dual.2 _).mp a
  apply wins x ((mms_self_dual_local x.dual _).mpr b)
  exact fun u hu => mem_sdiff.mpr ⟨(mem_inter.mp hu).1,
    fun s => disjoint_left.mp d s (mem_inter.mp hu).2⟩

lemma uniq (x : Rule α) (Y : Row α n) {j k} (h : arrow x (Y.atL j))
    (g : arrow x (Y.atL k)) : j = k :=
  Classical.byContradiction fun e => clash x h g (Y.sep _ _ e)

lemma pair (x y : Rule α) (ne : x.W ≠ y.W) :
    ∃ T, x.W T ∧ y.W (y.C \ T) := by
  by_contra! h
  apply ne
  funext T
  apply propext
  constructor
  · exact fun hw => (y.dual.2 T).mpr (h T hw)
  intro a
  by_contra b
  have v := rest x b
  exact clash y a ((y.dual.2 _).mpr (h _ v)) (by
    exact disjoint_left.mpr fun u hu hm => (mem_sdiff.mp hm).2 hu)

def Pack (x y z : Rule α) :=
  ∃ A B C, x.W A ∧ y.W B ∧ z.W C ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C

def Bad (x y z : Rule α) :=
  x.W ≠ y.W ∧ y.W ≠ z.W ∧ z.W ≠ x.W ∧ ¬ Pack x y z

lemma cycle {x y z : Rule α} (h : Bad x y z) : Bad y z x := by
  refine ⟨h.2.1,h.2.2.1,h.1,?_⟩
  rintro ⟨A,B,C,a,b,c,d,e,f⟩
  exact h.2.2.2 ⟨C,A,B,c,a,b,e.symm,f.symm,d⟩

lemma exchange {x y z : Rule α} (h : Bad x y z) : Bad x z y := by
  refine ⟨h.2.2.1.symm,h.2.1.symm,h.1.symm,?_⟩
  rintro ⟨A,B,C,a,b,c,d,e,f⟩
  exact h.2.2.2 ⟨A,C,B,a,c,b,e,d,f.symm⟩

lemma off (S T : Finset α) : Disjoint (S \ T) T :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

lemma paid {x y z : Rule α} (h : Bad x y z) {A B} (a : x.W A) (b : y.W B)
    (e : Disjoint A B) : z.W (A ∪ B) := by
  by_contra no
  have w := off z.C (A ∪ B)
  exact h.2.2.2 ⟨A,B,_,a,b,rest z no,e,
    w.symm.mono_left subset_union_left,w.symm.mono_left subset_union_right⟩

lemma directed {x y z : Rule α} (h : Bad x y z) :
    arrow x y ∨ arrow y z ∨ arrow z x := by
  by_contra! e
  exact h.2.2.2 ⟨_,_,_,rest x e.1,rest y e.2.1,rest z e.2.2,
    (off _ _).mono_right sdiff_subset,((off _ _).mono_right sdiff_subset).symm,
    (off _ _).mono_right sdiff_subset⟩

lemma swapped {x y z : Rule α} (h : Bad x y z) (nz : ¬arrow z y)
    (S : Finset α) (_hx : x.W S) (hy : y.W (y.C \ S)) :
    x.W (((x.C ∩ y.C) \ S) ∪ ((x.C ∩ z.C) \ y.C)) := by
  let V := ((x.C ∩ y.C) \ S) ∪ ((x.C ∩ z.C) \ y.C)
  change x.W V
  by_contra no
  have u := rest x no
  have d : Disjoint (x.C \ V) (y.C \ S) := by
    apply disjoint_left.mpr
    intro a hw ha
    exact (mem_sdiff.mp hw).2 (mem_union.mpr <| Or.inl <| mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨(mem_sdiff.mp hw).1,(mem_sdiff.mp ha).1⟩,(mem_sdiff.mp ha).2⟩)
  have w := (mms_self_dual_local z.dual _).mpr (paid h u hy d)
  apply nz
  apply wins z w
  intro a ha
  obtain ⟨az,r⟩ := mem_inter.mp ha
  rcases mem_union.mp r with v|v
  · by_contra n
    exact (mem_sdiff.mp v).2 (mem_union.mpr (Or.inr (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨(mem_sdiff.mp v).1,az⟩,n⟩)))
  exact (mem_sdiff.mp v).1

lemma alone (x y : Rule α) (Z : Row α n) {k l}
    (h : Bad x y (Z.atL k)) (v : Bad x y (Z.atL l))
    (kx : ¬arrow (Z.atL k) x) (ky : ¬arrow (Z.atL k) y)
    (_lx : ¬arrow (Z.atL l) x) (ly : ¬arrow (Z.atL l) y) : k = l := by
  by_contra ne
  obtain ⟨S,hx,hy⟩ := pair x y h.1
  let A := ((x.C ∩ y.C) \ S) ∪ ((x.C ∩ (Z.atL k).C) \ y.C)
  let B := ((y.C ∩ x.C) \ (y.C \ S)) ∪ ((y.C ∩ (Z.atL k).C) \ x.C)
  have a : x.W A := swapped h ky S hx hy
  have b : y.W B := swapped (exchange (cycle h)) kx _ hy
    (rest x (fun m => clash x hx m (off _ _).symm))
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    simp only [A,B,mem_sdiff,mem_union,mem_inter]
    tauto
  have w := (mms_self_dual_local (Z.atL l).dual _).mpr (paid v a b d)
  apply ly
  apply wins _ w
  intro t ht
  have g : t ∉ (Z.atL k).C := fun u =>
    disjoint_left.mp (Z.sep _ _ ne) u (mem_inter.mp ht).1
  simp only [A,B,mem_sdiff,mem_union,mem_inter] at ht
  tauto


lemma double (X Z : Row α n) (y : Rule α) {i j k l}
    (a : Bad (X.atL i) y (Z.atL k)) (b : Bad (X.atL j) y (Z.atL l))
    (same : ¬arrow (Z.atL k) (X.atL i))
    (same' : ¬arrow (Z.atL l) (X.atL j)) :
    i = j ∨ k = l ∨ arrow (X.atL i) (Z.atL l) ∨ arrow (X.atL j) (Z.atL k) := by
  by_contra! no
  have u := rest _ (show ¬(X.atL i).W (Z.atL l).C from no.2.2.1)
  have v := rest _ (show ¬(X.atL j).W (Z.atL k).C from no.2.2.2)
  have s := rest _ (show ¬(Z.atL k).W (X.atL i).C from same)
  have t := rest _ (show ¬(Z.atL l).W (X.atL j).C from same')
  have c := paid (exchange a) u s ((off _ _).symm.mono_left sdiff_subset)
  have d := paid (exchange b) v t ((off _ _).symm.mono_left sdiff_subset)
  apply clash _ c d
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨(X.sep _ _ no.1).mono sdiff_subset sdiff_subset,(off _ _).mono_right sdiff_subset⟩,
    ⟨(off _ _).symm.mono_left sdiff_subset,(Z.sep _ _ no.2.1).mono sdiff_subset sdiff_subset⟩⟩

abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

lemma fork (X Z : Row α n) (y : Rule α) (j : Fin n)
    (A B : Finset (Fin n)) (E : Finset (Triple n))
    (form : ∀ p ∈ E, p.1 ∈ A ∧ p.2.1 = j ∧ p.2.2 ∈ B ∧
      Bad (X.atL p.1) y (Z.atL p.2.2) ∧ ¬arrow (Z.atL p.2.2) (X.atL p.1)) :
    E.card ≤ 3*A.card+B.card := by
  let T := E ×ˢ E
  let I := T.filter fun z => z.1.1 = z.2.1
  let K := T.filter fun z => z.1.2.2 = z.2.2.2
  let U := T.filter fun z => arrow (X.atL z.1.1) (Z.atL z.2.2.2)
  let V := T.filter fun z => arrow (X.atL z.2.1) (Z.atL z.1.2.2)
  have ch {p r : Triple n} (hp : p ∈ E) (hr : r ∈ E)
      (a : p.1 = r.1) (b : p.2.2 = r.2.2) : p = r :=
    Prod.ext a (Prod.ext ((form p hp).2.1.trans (form r hr).2.1.symm) b)
  have i : I.card ≤ E.card*B.card := by
    rw [←card_product]
    refine card_le_card_of_injOn (fun z => (z.1,z.2.2.2)) ?_ ?_
    · intro z hz
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨a,(form _ b).2.2.1⟩
    intro z hz w hw e
    obtain ⟨c,d⟩ := Prod.mk.inj e
    obtain ⟨a,u⟩ := mem_filter.mp hz
    obtain ⟨b,v⟩ := mem_filter.mp hw
    exact Prod.ext c (ch (mem_product.mp a).2 (mem_product.mp b).2
      (u.symm.trans ((congrArg Prod.fst c).trans v)) d)
  have k : K.card ≤ E.card*A.card := by
    rw [←card_product]
    refine card_le_card_of_injOn (fun z => (z.1,z.2.1)) ?_ ?_
    · intro z hz
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨a,(form _ b).1⟩
    intro z hz w hw e
    obtain ⟨c,d⟩ := Prod.mk.inj e
    obtain ⟨a,u⟩ := mem_filter.mp hz
    obtain ⟨b,v⟩ := mem_filter.mp hw
    exact Prod.ext c (ch (mem_product.mp a).2 (mem_product.mp b).2 d
      (u.symm.trans ((congrArg (fun p : Triple n => p.2.2) c).trans v)))
  have u : U.card ≤ E.card*A.card := by
    rw [←card_product]
    refine card_le_card_of_injOn (fun z => (z.1,z.2.1)) ?_ ?_
    · intro z hz
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨a,(form _ b).1⟩
    intro z hz w hw e
    obtain ⟨c,d⟩ := Prod.mk.inj e
    obtain ⟨a,s⟩ := mem_filter.mp hz
    obtain ⟨b,t⟩ := mem_filter.mp hw
    rw [c] at s
    exact Prod.ext c (ch (mem_product.mp a).2 (mem_product.mp b).2 d (uniq _ Z s t))
  have v : V.card ≤ U.card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    intro z hz
    obtain ⟨a,s⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp a).symm,s⟩
  have sub : T ⊆ (I ∪ K) ∪ (U ∪ V) := by
    rintro ⟨p,r⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨_,_,_,s,t⟩ := form p a
    obtain ⟨_,_,_,w,q⟩ := form r b
    simp only [I,K,U,V,mem_union,mem_filter,h,true_and]
    rcases double X Z y s w t q with e|e|e|e <;> tauto
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := card_union_le I K
  have c := card_union_le U V
  have d : E.card*E.card ≤ E.card*(3*A.card+B.card) := by
    rw [show T.card = E.card*E.card from card_product _ _] at a
    nlinarith only [a,b,c,i,k,u,v]
  by_cases h : E.card = 0
  · omega
  exact Nat.le_of_mul_le_mul_left d (by omega)


def Bads (X Y Z : Row α n) (p : Triple n) :=
  Bad (X.atL p.1) (Y.atL p.2.1) (Z.atL p.2.2)

def byRow (X Y : Row α n) (A : Finset (Fin n)) (j : Fin n) :=
  A.filter fun i => arrow (X.atL i) (Y.atL j)

lemma row_sum (X Y : Row α n) (A : Finset (Fin n)) :
    ∑ j, (byRow X Y A j).card ≤ A.card := by
  rw [←card_biUnion]
  · apply card_le_card
    exact biUnion_subset.mpr fun _ _ => filter_subset _ _
  intro i _ k _ ne
  apply disjoint_left.mpr
  intro t ha hb
  exact ne (uniq (X.atL t) Y (mem_filter.mp ha).2 (mem_filter.mp hb).2)

lemma side (X Y Z : Row α n) (A C : Finset (Fin n))
    (E : Finset (Triple n))
    (form : ∀ p ∈ E, Bads X Y Z p ∧ p.1 ∈ A ∧ p.2.2 ∈ C ∧
      arrow (X.atL p.1) (Y.atL p.2.1)) :
    E.card ≤ 4*A.card+2*C.card := by
  let P (p : Triple n) := arrow (Z.atL p.2.2) (X.atL p.1)
  let Q (p : Triple n) := arrow (Z.atL p.2.2) (Y.atL p.2.1)
  let U := E.filter P
  let V := E.filter fun p => ¬P p ∧ ¬Q p
  let F := E.filter fun p => ¬P p ∧ Q p
  have u : U.card ≤ C.card := by
    refine card_le_card_of_injOn (fun p => p.2.2) (fun p h => (form p (mem_filter.mp h).1).2.2.1) ?_
    intro p hp r hr e
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hr
    change p.2.2 = r.2.2 at e
    unfold P at b d
    rw [e] at b
    have i := uniq _ X b d
    have t := (form p a).2.2.2
    rw [i] at t
    exact Prod.ext i (Prod.ext (uniq _ Y t (form r c).2.2.2) e)
  have v : V.card ≤ A.card := by
    refine card_le_card_of_injOn Prod.fst (fun p h => (form p (mem_filter.mp h).1).2.1) ?_
    rintro ⟨i,j,k⟩ hp ⟨i',j',k'⟩ hr e
    change i = i' at e
    subst i'
    obtain ⟨a,b,c⟩ := mem_filter.mp hp
    obtain ⟨d,g,h⟩ := mem_filter.mp hr
    have eq : j = j' := uniq (X.atL i) Y (form _ a).2.2.2 (form _ d).2.2.2
    subst j'
    have l : k = k' := alone (X.atL i) (Y.atL j) Z (form _ a).1 (form _ d).1 b c g h
    rw [l]
  have f : F.card ≤ 3*A.card+C.card := by
    have a : F.card = ∑ j, (F.filter fun p => p.2.1 = j).card :=
      card_eq_sum_card_fiberwise (f:=fun p : Triple n => p.2.1) (fun _ _ => mem_univ _)
    rw [a]
    have b (j : Fin n) :
        (F.filter fun p => p.2.1 = j).card ≤ 3*(byRow X Y A j).card+(byRow Z Y C j).card := by
      apply fork X Z (Y.atL j) j
      intro p hp
      obtain ⟨s,rfl⟩ := mem_filter.mp hp
      obtain ⟨e,ne,q⟩ := mem_filter.mp s
      obtain ⟨bad,m,c,r⟩ := form p e
      exact ⟨mem_filter.mpr ⟨m,r⟩,rfl,mem_filter.mpr ⟨c,q⟩,bad,ne⟩
    have t := sum_le_sum (s:=univ) fun j _ => b j
    rw [sum_add_distrib,←mul_sum] at t
    exact t.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (row_sum X Y A)) (row_sum Z Y C))
  have h : E ⊆ U ∪ V ∪ F := by
    intro p hp
    simp only [U,V,F,mem_union,mem_filter,hp,true_and]
    tauto
  have a := (card_le_card h).trans (card_union_le _ _)
  have b := card_union_le U V
  omega

lemma estimate (X Y Z : Row α n) (A B C : Finset (Fin n))
    (E : Finset (Triple n)) (h : ∀ p ∈ E,
      Bads X Y Z p ∧ p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ C) :
    E.card ≤ 6*(A.card+B.card+C.card) := by
  let U := E.filter fun p => arrow (X.atL p.1) (Y.atL p.2.1)
  let V := E.filter fun p => arrow (Y.atL p.2.1) (Z.atL p.2.2)
  let W := E.filter fun p => arrow (Z.atL p.2.2) (X.atL p.1)
  let rot (p : Triple n) : Triple n := (p.2.1,p.2.2,p.1)
  let rev (p : Triple n) : Triple n := (p.2.2,p.1,p.2.1)
  have u : U.card ≤ 4*A.card+2*C.card := by
    apply side X Y Z
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨e,x,_,z⟩ := h p a
    exact ⟨e,x,z,b⟩
  have v : V.card ≤ 4*B.card+2*A.card := by
    rw [←card_image_of_injective V (f:=rot) (show Function.LeftInverse rev rot from fun _ => rfl).injective]
    apply side Y Z X
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨e,x,y,_⟩ := h t a
    exact ⟨cycle e,y,x,b⟩
  have w : W.card ≤ 4*C.card+2*B.card := by
    rw [←card_image_of_injective W (f:=rev) (show Function.LeftInverse rot rev from fun _ => rfl).injective]
    apply side Z X Y
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨e,_,y,z⟩ := h t a
    exact ⟨cycle (cycle e),z,y,b⟩
  have sub : E ⊆ U ∪ V ∪ W := by
    intro p hp
    simp only [U,V,W,mem_union,mem_filter,hp,true_and]
    exact or_assoc.mpr (directed (h p hp).1)
  have c := (card_le_card sub).trans (card_union_le _ _)
  have d := card_union_le U V
  omega


def make (n : ℕ) (C : Fin n → Finset α) (W : Fin n → Finset α → Prop)
    (sep : Pairwise fun i j => Disjoint (C i) (C j))
    (dual : ∀ i, mms_self_dual (C i) (W i)) : Row α n where
  atL i := ⟨C i,W i,dual i⟩
  sep _ _ ne := sep ne

end
end MmsTrio

theorem mms_three_distinct_failure_bound {α : Type} [DecidableEq α] (n : ℕ)
    (C : Fin 3 → Fin n → Finset α) (W : Fin 3 → Fin n → Finset α → Prop)
    (sep : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (dual : ∀ i j, mms_self_dual (C i j) (W i j))
    (E : Finset (Fin n × Fin n × Fin n))
    (bad : ∀ p ∈ E, W 0 p.1 ≠ W 1 p.2.1 ∧ W 1 p.2.1 ≠ W 2 p.2.2 ∧ W 2 p.2.2 ≠ W 0 p.1 ∧
      ¬∃ A B D, W 0 p.1 A ∧ W 1 p.2.1 B ∧ W 2 p.2.2 D ∧
        Disjoint A B ∧ Disjoint A D ∧ Disjoint B D) :
    E.card ≤ 18*n := by
  classical
  let R (i) := MmsTrio.make n (C i) (W i) (sep i) (dual i)
  have t := MmsTrio.estimate (R 0) (R 1) (R 2) Finset.univ Finset.univ Finset.univ E
    (fun p hp => ⟨bad p hp,Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _⟩)
  simp only [Finset.card_univ,Fintype.card_fin] at t
  omega
