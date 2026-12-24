import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPairReserveBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve

/-!
# mms_unbounded_blocked_extensions

Topic: fair_division   Node: c0db5c414e98

Provenance: original. Related work: OP-4106, session 7 of subadditive_half_mms. Counterexample to extending a robust fixed pair by any one choice from an arbitrarily long row, even assuming robust pairs throughout. Compare mms_pair_reserve_bound, mms_common_tip_obstruction and the general question in arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms/branches.md.

For each natural n take the type of goods Fin 3 plus Option (Option (Fin n)), where plus denotes a disjoint sum. There exist two classes A,B and n pairwise disjoint classes C i with monotone self-dual predicates P,Q,R i respectively. Some disjoint P and Q wins have union disjoint from every C i. For P,Q and also for P,R i and Q,R i for every i, the following holds. For any three pairwise disjoint finite test sets there is one test and two pairs of wins for the indicated predicates, each pair disjoint, whose two occupied unions have disjoint traces on that test. Yet for every i there is a four-element set contained in the union of every triple of pairwise disjoint wins for P,Q,R i. For each i at least one such triple exists.
-/

namespace MmsExtend
open Finset MmsAnchor MmsBranch
open scoped Classical
noncomputable section

abbrev Item (n : ℕ) := Fin 3 ⊕ Option (Option (Fin n))
variable {n : ℕ}
def a : Item n := Sum.inl 0
def b : Item n := Sum.inl 1
def t : Item n := Sum.inl 2
def c : Item n := Sum.inr none
def d : Item n := Sum.inr (some none)
def z (i : Fin n) : Item n := Sum.inr (some (some i))
def leaves (n : ℕ) : Finset (Item n) := univ.image Sum.inr
def majority (S : Finset (Item n)) :=
  (a ∈ S ∧ b ∈ S) ∨ (t ∈ S ∧ (a ∈ S ∨ b ∈ S))
def tip (S : Finset (Item n)) :=
  leaves n ⊆ S ∨ t ∈ S ∧ ∃ x ∈ leaves n, x ∈ S

lemma tri (n : ℕ) : mms_self_dual ({a,b,t} : Finset (Item n)) majority := by
  constructor
  · simp only [majority,subset_iff]
    grind
  intro S
  simp [majority]
  tauto

set_option maxHeartbeats 1500000 in
lemma pole (n : ℕ) : mms_self_dual (insert t (leaves n)) (@tip n) := by
  constructor
  · intro S T st w
    rcases w with h|⟨e,v,p,q⟩
    · exact Or.inl (Subset.trans h st)
    exact Or.inr ⟨st e,v,p,st q⟩
  intro S
  have r : (leaves n ⊆ insert t (leaves n) \ S) ↔ ¬ ∃ x ∈ leaves n, x ∈ S := by
    constructor
    · rintro h ⟨x,e,w⟩
      exact (mem_sdiff.mp (h e)).2 w
    · intro h x e
      exact mem_sdiff.mpr ⟨mem_insert_of_mem e,fun w => h ⟨x,e,w⟩⟩
  have q : (∃ x ∈ leaves n, x ∈ insert t (leaves n) \ S) ↔ ¬ leaves n ⊆ S := by
    constructor
    · rintro ⟨x,e,v⟩ h
      exact (mem_sdiff.mp v).2 (h e)
    · intro h
      obtain ⟨x,e,w⟩ := not_subset.mp h
      exact ⟨x,e,mem_sdiff.mpr ⟨mem_insert_of_mem e,w⟩⟩
  have h : leaves n ⊆ S → ∃ x ∈ leaves n, x ∈ S :=
    fun v => ⟨c,by simp [leaves,c],v (by simp [leaves,c])⟩
  unfold tip
  rw [r,q,mem_sdiff]
  have taut (A B C : Prop) (v : A → C) :
      (A ∨ B ∧ C) ↔ ¬ (¬C ∨ (True ∧ ¬B) ∧ ¬A) := by tauto
  rw [iff_true_intro (mem_insert_self t (leaves n))]
  exact taut _ _ _ h

def X (n : ℕ) : Player (Item n) := ⟨{a,b,t},majority,tri n⟩
def Y (n : ℕ) : Player (Item n) := ⟨insert t (leaves n),tip,pole n⟩
def Z (i : Fin n) : Player (Item n) := ⟨{z i},fun S => z i ∈ S,by
  exact ⟨fun _ _ p h => p h,fun S => by simp⟩⟩

lemma private_pair {α : Type} [DecidableEq α] (x y : Player α)
    (a : x.W (x.C \ y.C)) (b : y.W (y.C \ x.C)) : ¬ bad x y := by
  rintro ⟨D,h⟩
  obtain ⟨i,e,f⟩ := both x y h.dis
  refine h.meet i _ _ _ _ a (avoid y f) ?_ (avoid x e) b ?_ ?_
  all_goals
    simp only [disjoint_left,mem_sdiff,mem_inter,mem_union]
    grind

lemma good₁ (n : ℕ) : ¬ bad (X n) (Y n) := by
  apply private_pair
  · simp [X,Y,majority,a,b,t,leaves]
  apply Or.inl
  intro x hx
  simp [leaves] at hx
  obtain ⟨i,rfl⟩ := hx
  simp [X,Y,leaves,t,a,b]

lemma good₂ (i : Fin n) : ¬ bad (X n) (Z i) := by
  apply private_pair <;> simp [X,Z,majority,z,t,a,b]

lemma good₃ (i : Fin n) : ¬ bad (Y n) (Z i) := by
  rintro ⟨D,h⟩
  let u : Player (Item n) := ⟨{t},fun S => t ∈ S,by
    exact ⟨fun _ _ p h => p h,fun S => by simp⟩⟩
  obtain ⟨j,h₁,h₂⟩ := both u (Z i) h.dis
  change t ∉ D j at h₁
  change z i ∉ D j at h₂
  have p : (Y n).W {t,c} := Or.inr ⟨by simp,c,by simp [leaves,c],by simp⟩
  have q : (Y n).W {t,d} := Or.inr ⟨by simp,d,by simp [leaves,d],by simp⟩
  have w : (Z i).W {z i} := by change z i ∈ _; simp
  refine h.meet j _ _ _ _ p w ?_ q w ?_ ?_
  all_goals
    simp only [disjoint_left,mem_inter,mem_union,mem_insert,mem_singleton,t,c,d,z] at h₁ h₂ ⊢
    grind

end
end MmsExtend


open MmsAnchor MmsBranch MmsExtend

theorem mms_unbounded_blocked_extensions (n : ℕ) :
    ∃ (A B : Finset (Fin 3 ⊕ Option (Option (Fin n)))) (C : Fin n → Finset (Fin 3 ⊕ Option (Option (Fin n))))
      (P Q : Finset (Fin 3 ⊕ Option (Option (Fin n))) → Prop)
      (R : Fin n → Finset (Fin 3 ⊕ Option (Option (Fin n))) → Prop),
      let ok := fun (L M : Finset (Fin 3 ⊕ Option (Option (Fin n))) → Prop) =>
        ∀ D : Fin 3 → Finset (Fin 3 ⊕ Option (Option (Fin n))),
          (Pairwise fun i j => Disjoint (D i) (D j)) →
          ∃ j S T U V, L S ∧ M T ∧ Disjoint S T ∧ L U ∧ M V ∧ Disjoint U V ∧
            Disjoint ((S ∪ T) ∩ D j) (U ∪ V)
      mms_self_dual A P ∧ mms_self_dual B Q ∧ (∀ i, mms_self_dual (C i) (R i)) ∧
        (Pairwise fun i j => Disjoint (C i) (C j)) ∧
        (∃ S T, P S ∧ Q T ∧ Disjoint S T ∧ ∀ i, Disjoint (S ∪ T) (C i)) ∧
        ok P Q ∧ (∀ i, ok P (R i) ∧ ok Q (R i)) ∧
        ∀ i, ∃ H : Finset (Fin 3 ⊕ Option (Option (Fin n))), H.card = 4 ∧
          (∃ S T U, P S ∧ Q T ∧ R i U ∧ Disjoint S T ∧ Disjoint S U ∧ Disjoint T U) ∧
          ∀ S T U, P S → Q T → R i U → Disjoint S T → Disjoint S U → Disjoint T U →
            H ⊆ S ∪ T ∪ U := by
  classical
  have usePair (x y : Player (Item n)) (h : ¬ bad x y) (D : Fin 3 → Finset (Item n))
      (d : Pairwise fun i j => Disjoint (D i) (D j)) :
      ∃ j S T U V, x.W S ∧ y.W T ∧ Disjoint S T ∧ x.W U ∧ y.W V ∧ Disjoint U V ∧
        Disjoint ((S ∪ T) ∩ D j) (U ∪ V) := by
    by_contra no
    exact h ⟨D,d,fun i S T U V a b c e f g k => no ⟨i,S,T,U,V,a,b,c,e,f,g,k⟩⟩
  have x : (X n).W {a,b} := Or.inl (by simp)
  have y : (Y n).W {t,MmsExtend.c} := Or.inr ⟨by simp,MmsExtend.c,by simp [leaves,MmsExtend.c],by simp⟩
  have e : Disjoint ({a,b} : Finset (Item n)) {t,MmsExtend.c} := by simp [a,b,t,MmsExtend.c]
  refine ⟨(X n).C,(Y n).C,fun i => (Z i).C,(X n).W,(Y n).W,fun i => (Z i).W,
    (X n).dual,(Y n).dual,fun i => (Z i).dual,?_,⟨_,_,x,y,e,?_⟩,usePair _ _ (good₁ n),
    fun i => ⟨usePair _ _ (good₂ i),usePair _ _ (good₃ i)⟩,?_⟩
  · intro i j f
    simp [Z,z,f]
  · intro i
    simp [Z,z,a,b,t,MmsExtend.c]
  intro i
  have r : (Z i).W {z i} := by change z i ∈ _; simp
  refine ⟨{a,b,t,z i},by simp [a,b,t,z],⟨_,_,_,x,y,r,e,?_,?_⟩,?_⟩
  · simp [a,b,z]
  · simp [t,MmsExtend.c,z]
  intro S T U p q u st _ tu
  change majority S at p
  change tip T at q
  change z i ∈ U at u
  have tm : t ∈ T := (q.resolve_left fun h =>
    Finset.disjoint_left.mp tu (h (show z i ∈ leaves n by simp [leaves,z])) u).1
  have ab := p.resolve_right fun h => Finset.disjoint_left.mp st h.1 tm
  simp only [Finset.subset_iff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
  grind
