import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1SpareTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_vacancy_block_lift

Topic: fair_division   Node: 0d2f7ad75746

Provenance: helper lemma. OP-4560, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . Auxiliary reduction for the binary last observer of ef1_arbitrary_valuations_four_agents by the iteration in ef1_four_vacancy_layers. Compares residual valuations and full valuations, with any number of ordinary observers. Motivated by the removable groups in experiments 88853 and 88869.

For n known observers and n+1 slots, a seating assigns the known observers distinct slots of a partition and satisfies EF1 against every slot, using at most one deletion total per comparison. Initially every bundle survives. At each round a seating supports its spare if all other slots have a shortening surviving the previous round. It also supports every shortening of its spare if all other slots themselves survived. Shortening permits keeping the whole bundle. Take disjoint item sets R and D. Every allowed block can be put at any desired slot in a partition of D into allowed blocks. Assume each known observer's weak comparisons of disjoint bundles in R remain true under the full valuation after adjoining any two disjoint allowed blocks to the two bundles. If X survives t rounds on R then X union B survives t rounds on R union D for every allowed block B.
-/

namespace EfBlock
open EfVacant EfReserve Finset

variable {m n : ℕ}

/-- An indexed partition of a subset of the goods. -/
def OnSet (R : Bag m) (A : Seat n → Bag m) :=
  (∀ j, A j ⊆ R) ∧ (∀ g ∈ R, ∃! j, g ∈ A j)

/-- An arbitrary finite number of rounds with one comparison direction per move. -/
def Live (v : Fin n → Bag m → ℝ) (R : Bag m) : ℕ → Bag m → Prop
  | 0, _ => True
  | t+1, X => ∃ (A : Seat n → Bag m) (s : Seat n), OnSet R A ∧ Seats v A s ∧
    ((X = A s ∧ ∀ j, j ≠ s → ∃ Y, Short Y (A j) ∧ Live v R t Y) ∨
     (Short X (A s) ∧ ∀ j, j ≠ s → Live v R t (A j)))

/-- The unused goods can be distributed with any chosen block at the spare. -/
def Covers (n : ℕ) (D : Bag m) (C : Bag m → Prop) :=
  ∀ B, C B → ∀ s : Seat n, ∃ P : Seat n → Bag m,
    OnSet D P ∧ P s = B ∧ ∀ j, C (P j)

/-- All direct residual comparisons of disjoint bundles still hold when
the two seats receive compatible blocks. -/
def Preserves (R : Bag m) (C : Bag m → Prop) (v u : Fin n → Bag m → ℝ) :=
  ∀ i X Y, X ⊆ R → Y ⊆ R → Disjoint X Y → v i Y ≤ v i X →
    ∀ B D, C B → C D → Disjoint B D → u i (Y ∪ D) ≤ u i (X ∪ B)

variable {R D : Bag m} {A P : Seat n → Bag m}

lemma apart (ha : OnSet R A) {i j} (ne : i ≠ j) : Disjoint (A i) (A j) := by
  refine Finset.disjoint_left.mpr ?_
  intro g gi gj
  exact ne ((ha.2 g (ha.1 i gi)).unique gi gj)

lemma join (ha : OnSet R A) (hp : OnSet D P) (rd : Disjoint R D) :
    OnSet (R ∪ D) (fun j => A j ∪ P j) := by
  refine ⟨fun j => union_subset_union (ha.1 j) (hp.1 j), ?_⟩
  intro g hg
  rcases mem_union.mp hg with gR|gD
  · obtain ⟨j,hj,uniq⟩ := ha.2 g gR
    refine ⟨j,mem_union_left _ hj,fun k hk => ?_⟩
    exact uniq k ((mem_union.mp hk).resolve_right fun h =>
      disjoint_left.mp rd gR (hp.1 k h))
  obtain ⟨j,hj,uniq⟩ := hp.2 g gD
  refine ⟨j,mem_union_right _ hj,fun k hk => ?_⟩
  exact uniq k ((mem_union.mp hk).resolve_left fun h =>
    disjoint_left.mp rd (ha.1 k h) gD)

lemma erase (X B : Bag m) {g : Fin m} (h : g ∉ B) :
    (X ∪ B).erase g = X.erase g ∪ B := by
  ext y
  by_cases ey : y = g
  · subst y
    simp [h]
  simp [ey]

lemma small {X Y B : Bag m} (h : Short X Y) (d : Disjoint Y B) :
    Short (X ∪ B) (Y ∪ B) := by
  rcases h with rfl|⟨g,gY,rfl⟩
  · exact .inl rfl
  exact .inr ⟨g,mem_union_left _ gY,(erase Y B (disjoint_left.mp d gY)).symm⟩

lemma retain {v u : Fin n → Bag m → ℝ} {C : Bag m → Prop} {s}
    (rd : Disjoint R D) (ok : Preserves R C v u)
    (ha : OnSet R A) (hp : OnSet D P) (pc : ∀ j, C (P j)) (h : Seats v A s) :
    Seats u (fun j => A j ∪ P j) s := by
  obtain ⟨f,inj,skip,wins⟩ := h
  refine ⟨f,inj,skip,fun i j => ?_⟩
  by_cases eq : f i = j
  · rw [eq]
    exact .inl le_rfl
  have ap := apart ha eq
  have dp := apart hp eq
  rcases wins i j with pass | ⟨g,hg,pass⟩
  · exact .inl (ok i _ _ (ha.1 _) (ha.1 _) ap pass _ _ (pc _) (pc _) dp)
  have gR := union_subset (ha.1 (f i)) (ha.1 j) hg
  have gn (k) : g ∉ P k := fun gk => disjoint_left.mp rd gR (hp.1 k gk)
  refine .inr ⟨g,?_,?_⟩
  · rcases mem_union.mp hg with a|b
    · exact mem_union_left _ (mem_union_left _ a)
    exact mem_union_right _ (mem_union_left _ b)
  rw [erase _ _ (gn j), erase _ _ (gn (f i))]
  have sub (k) := (erase_subset g (A k)).trans (ha.1 k)
  exact ok i _ _ (sub _) (sub _) (ap.mono (erase_subset _ _) (erase_subset _ _))
    pass _ _ (pc _) (pc _) dp

end EfBlock

open EfBlock EfVacant EfReserve Finset in
theorem ef1_vacancy_block_lift {m n : ℕ} {R D : Bag m} {C : Bag m → Prop}
    {v u : Fin n → Bag m → ℝ} (rd : Disjoint R D)
    (cover : Covers n D C) (ok : Preserves R C v u)
    {t : ℕ} {X B : Bag m} (live : Live v R t X) (cb : C B) :
    Live u (R ∪ D) t (X ∪ B) := by
  induction t generalizing X B with
  | zero => trivial
  | succ t ih =>
    obtain ⟨A,s,ha,hseats,h⟩ := live
    obtain ⟨P,hp,eq,pc⟩ := cover B cb s
    refine ⟨_,s,EfBlock.join ha hp rd,EfBlock.retain rd ok ha hp pc hseats,?_⟩
    have sep (j) := rd.mono (ha.1 j) (hp.1 j)
    rcases h with ⟨rfl,all⟩ | ⟨sh,all⟩
    · refine Or.inl ⟨by rw [eq],fun j ne => ?_⟩
      obtain ⟨Y,sy,good⟩ := all j ne
      exact ⟨Y ∪ P j,EfBlock.small sy (sep j),ih good (pc j)⟩
    refine Or.inr ⟨?_,fun j ne => ih (all j ne) (pc j)⟩
    rw [← eq]
    exact EfBlock.small sh (sep s)
