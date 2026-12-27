import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeObservers
import AFTD.Kb.GameTheoryEconomics.Ef1FourCompatibleMajorities
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_four_blocking_walks

Topic: fair_division   Node: 82c4a2253a0f

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Exact reduction of OP-4560 to walks on bundles. Both families of erasures have to use the same chosen rival.

For fixed m, EF1 for every four real set valuations is equivalent to the following directed walk property for every triple of valuations. An available assignment partitions the items into four slots and seats the three known observers at distinct slots satisfying EF1 against every slot. Specify one of the three assigned rivals for every available assignment. Add edges from the spare to the selected rival and its one-item deletions, and from every one-item deletion of the spare to the selected rival. Every such choice must create a walk of length 2^m. Moreover, for every triple the length-one test always passes, and the length-two test is equivalent to the second round of the vacancy criterion.
-/

namespace EfVacant
open Finset
set_option maxHeartbeats 1200000
variable {m k : ℕ} {v : TripleProfile m}

/-- A proposed rival for each possible allocation of the other three agents. -/
abbrev SelectRival (m : ℕ) := Bag m → (Fin 3 → Bag m) → Fin 3

/-- Every failed comparison requires an increase along every such edge. -/
def edge (v : TripleProfile m) (j : SelectRival m) (x y : Bag m) : Prop :=
  ∃ X R, Available v X R ∧
    ((x = X ∧ Short y (R (j X R))) ∨ (Short x X ∧ y = R (j X R)))

def walk (v : TripleProfile m) (j : SelectRival m) : ℕ → Bag m → Prop
  | 0, _ => True
  | n+1, x => ∃ y, edge v j x y ∧ walk v j n y

def challenge (v : TripleProfile m) (k : ℕ) :=
  ∀ j : SelectRival m, ∃ x, walk v j k x

def follow (v : TripleProfile m) (j : SelectRival m) : Game (Bag m) :=
  fun x y => ∃ z, edge v j x z ∧ y = fun _ => z

lemma route (j : SelectRival m) (x : Bag m) :
    survives (follow v j) k x ↔ walk v j k x := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
    constructor
    · rintro ⟨_,⟨z,h,rfl⟩,w⟩
      exact ⟨z,h,(ih _).mp (w 0)⟩
    rintro ⟨z,h,w⟩
    exact ⟨_,⟨z,h,rfl⟩,fun _ => (ih _).mpr w⟩

lemma choose_rival {u : Bag m → Fin k} :
    (∃ X R, Available v X R ∧ ∀ i, Test u X (R i)) ↔
      ∀ j : SelectRival m, beats (follow v j) u := by
  constructor
  · rintro ⟨X,R,h,t⟩ j
    rcases (test_iff (apart h (j X R))).mp (t (j X R)) with ⟨y,hy,b⟩|⟨x,hx,b⟩
    · exact ⟨X,_,⟨y,⟨X,R,h,.inl ⟨rfl,hy⟩⟩,rfl⟩,fun _ => b⟩
    exact ⟨x,_,⟨R (j X R),⟨X,R,h,.inr ⟨hx,rfl⟩⟩,rfl⟩,fun _ => b⟩
  intro steps
  by_contra no
  have choice (X : Bag m) (R : Fin 3 → Bag m) :
      ∃ i, Available v X R → ¬Test u X (R i) := by
    by_cases h : Available v X R
    · by_contra! t
      exact no ⟨X,R,h,fun i => (t i).2⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose j bad using choice
  obtain ⟨x,_,⟨y,⟨X,R,h,move'⟩,rfl⟩,b⟩ := steps j
  apply bad X R h
  apply (test_iff (apart h (j X R))).mpr
  rcases move' with ⟨rfl,hy⟩|⟨hx,rfl⟩
  · exact .inl ⟨y,hy,b 0⟩
  exact .inr ⟨x,hx,b 0⟩

lemma all_ranks (v : TripleProfile m) (k : ℕ) :
    (∀ u : Bag m → Fin k, ∃ X R, Available v X R ∧ ∀ i, Test u X (R i)) ↔ challenge v k := by
  simp_rw [choose_rival]
  unfold challenge
  rw [forall_comm]
  exact forall_congr' fun j => (layers _ _).trans (exists_congr fun x => route j x)

lemma rank_function (u : Bag m → ℝ) :
    ∃ r : Bag m → Fin (2^m), ∀ X Y, r X ≤ r Y ↔ u X ≤ u Y := by
  classical
  let L (X : Bag m) := univ.filter fun z : Bag m => u z < u X
  have sub {X Y : Bag m} (h : u X ≤ u Y) : L X ⊆ L Y := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp ht).2 h⟩
  have ub (X : Bag m) : (L X).card < 2^m := by
    have ss : L X ⊂ univ := by
      refine ⟨subset_univ _,fun bad => ?_⟩
      exact lt_irrefl _ (mem_filter.mp (bad (mem_univ X))).2
    simpa [Bag] using card_lt_card ss
  refine ⟨fun X => ⟨(L X).card,ub X⟩,fun X Y => ?_⟩
  change (L X).card ≤ (L Y).card ↔ _
  refine ⟨?_,fun h => card_le_card (sub h)⟩
  intro le
  by_contra! lt
  have ss : L Y ⊂ L X :=
    ⟨sub lt.le,fun bad => lt_irrefl _ (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ Y,lt⟩))).2⟩
  exact (card_lt_card ss).not_ge le

lemma real_comparisons (v : TripleProfile m) :
    (∀ u : Bag m → ℝ, ∃ X R, Available v X R ∧ ∀ i, Test u X (R i)) ↔
      challenge v (2^m) := by
  rw [← all_ranks]
  constructor
  · intro h u
    obtain ⟨X,R,hA,t⟩ := h (fun x => ((u x).val : ℝ))
    refine ⟨X,R,hA,fun i => ?_⟩
    rcases t i with b|⟨g,hg,b⟩
    · left
      exact Fin.le_iff_val_le_val.mpr ((Nat.cast_le (α := ℝ)).mp b)
    right
    exact ⟨g,hg,Fin.le_iff_val_le_val.mpr ((Nat.cast_le (α := ℝ)).mp b)⟩
  intro h u
  obtain ⟨r,eq⟩ := rank_function u
  obtain ⟨X,R,hA,t⟩ := h r
  refine ⟨X,R,hA,fun i => ?_⟩
  rcases t i with b|⟨g,hg,b⟩
  · exact .inl ((eq _ _).mp b)
  exact .inr ⟨g,hg,(eq _ _).mp b⟩

def Fair (V : Fin 4 → Bag m → ℝ) : Prop :=
  ∃ a : Fin m → Fin 4, ∀ i j : Fin 4,
    let A : Fin 4 → Bag m := fun k => univ.filter (fun g => a g = k)
    Test (V i) (A i) (A j)

lemma fourth_cases (i : Fin 4) : i = 3 ∨ ∃ j : Fin 3, i = j.castSucc :=
  (show ∀ i : Fin 4, i = 3 ∨ ∃ j : Fin 3, i = j.castSucc by decide) i

lemma reindex (V : Fin 4 → Bag m → ℝ) :
    Fair V ↔ ∃ X R, Available (fun i => V i.castSucc) X R ∧ ∀ i, Test (V 3) X (R i) := by
  constructor
  · rintro ⟨a,h⟩
    let A (i : Fin 4) := univ.filter fun g => a g = i
    refine ⟨A 3,fun i => A i.castSucc,⟨⟨A,?_,Fin.castSucc,Fin.castSucc_injective _,3,?_,
      rfl,fun _ => rfl⟩,fun i => h i.castSucc 3,fun i j => h i.castSucc j.castSucc⟩,
      fun i => h 3 i.castSucc⟩
    · intro g
      exact ⟨a g,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun i hi => (mem_filter.mp hi).2.symm⟩
    intro i
    exact (show ∀ i : Fin 3, i.castSucc ≠ (3 : Fin 4) by decide) i
  rintro ⟨X,R,⟨⟨A,hA,f,hf,t,ht,rfl,eq⟩,good,both⟩,last⟩
  let s : Fin 4 → Fin 4 := ![f 0,f 1,f 2,t]
  have named (i : Fin 3) : s i.castSucc = f i := by fin_cases i <;> rfl
  have sid : s 3 = t := rfl
  have inj : Function.Injective s := by
    intro i j e
    rcases fourth_cases i with rfl|⟨u,rfl⟩ <;> rcases fourth_cases j with rfl|⟨w,rfl⟩
    · rfl
    · rw [sid,named] at e
      exact (ht w e.symm).elim
    · rw [named,sid] at e
      exact (ht u e).elim
    rw [named,named] at e
    exact congrArg Fin.castSucc (hf e)
  have cov (g : Fin m) : ∃ i, g ∈ A (s i) := by
    obtain ⟨t',h,_⟩ := hA g
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj t'
    exact ⟨i,by rwa [hi]⟩
  choose a ha using cov
  have bags (i : Fin 4) : (univ.filter fun g => a g = i) = A (s i) := by
    ext g
    constructor
    · intro h
      rw [← (mem_filter.mp h).2]
      exact ha g
    intro h
    exact mem_filter.mpr ⟨mem_univ _,inj ((hA g).unique (ha g) h)⟩
  refine ⟨a,fun i j => ?_⟩
  change Test (V i) (univ.filter fun g => a g = i) (univ.filter fun g => a g = j)
  rw [bags,bags]
  rcases fourth_cases i with rfl|⟨u,rfl⟩ <;> rcases fourth_cases j with rfl|⟨w,rfl⟩
  · exact .inl le_rfl
  · rw [sid,named,← eq w]
    exact last w
  · rw [named,sid,← eq u]
    exact good u
  rw [named,named,← eq u,← eq w]
  exact both u w

lemma short_walk (v : TripleProfile m) : challenge v 1 := by
  obtain ⟨A,part,f,inj,h⟩ := ef1_four_three_observers v
  obtain ⟨t,ht⟩ := EfPoll.unused f
  let R (i : Fin 3) := A (f i)
  have possible' : Available v (A t) R :=
    ⟨⟨A,part,f,inj,t,ht,rfl,fun _ => rfl⟩,fun i => h i t,fun i j => h i (f j)⟩
  intro j
  exact ⟨A t,R (j (A t) R),⟨A t,R,possible',.inl ⟨rfl,.inl rfl⟩⟩,trivial⟩

end EfVacant

open EfVacant in
theorem ef1_four_blocking_walks (m : ℕ) :
    ((∀ V : Fin 4 → Bag m → ℝ, Fair V) ↔ ∀ v : TripleProfile m, challenge v (2^m)) ∧
    ∀ v : TripleProfile m, challenge v 1 ∧ (challenge v 2 ↔ second v) := by
  constructor
  · constructor
    · intro h v
      apply (real_comparisons v).mp
      intro u
      let V : Fin 4 → Bag m → ℝ := ![v 0,v 1,v 2,u]
      have e : (fun i : Fin 3 => V i.castSucc) = v := by funext i; fin_cases i <;> rfl
      have a := (reindex V).mp (h V)
      rw [e] at a
      exact a
    intro h V
    exact (reindex V).mpr ((real_comparisons _).mpr (h _) (V 3))
  intro v
  exact ⟨short_walk v,(all_ranks v 2).symm.trans (ef1_four_vacancy_layers v).2⟩
