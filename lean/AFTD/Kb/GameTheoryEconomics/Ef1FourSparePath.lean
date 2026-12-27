import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_spare_path

Topic: fair_division   Node: 14f9cb875688

Provenance: helper lemma. A sufficient condition for ef1_four_vacancy_second_round, OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . Derived from the attempt to extend ef1_four_forced_face to large private classes. See AFTD experiments 84829, 84834, 84836, 84840 and 84858.

For three arbitrary valuations, take a path of two bags R and X that exchange places by the end. Consecutive bags on each side must have a common shortening. A shortening is the same bag or the bag after one deletion. A covered bag has a common shortening with a possible spare. At every step R scores at most a fixed threshold for each observer. For each i there must be two splits of the remaining items between the other observers, who accept each other by EF1 on both splits. In the first split both bags are covered and reach their owners’ thresholds, and i can shorten each bag to a score at most that of R. In the second split i values both bags at most at threshold, and each owner can shorten their own bag to score at least R. Then there is an available assignment with all three assigned bags covered.
-/

namespace EfSparePath
open EfVacant Finset
variable {m : ℕ} {v : TripleProfile m} {X R Y S : Bag m} {i : Fin 3}
  {t : Fin 3 → ℝ} {A : Fin 3 → Bag m}

def Covered (v : TripleProfile m) (X : Bag m) : Prop :=
  ∃ y, Short y X ∧ possible v y

def Near (R S : Bag m) : Prop := ∃ y, Short y R ∧ Short y S

def Spare (v : TripleProfile m) (R : Bag m) : Prop := ∃ A, Available v R A

lemma near_spare (e : Near R S) (a : Spare v S) : Covered v R := by
  obtain ⟨y,r,s⟩ := e
  obtain ⟨A,b⟩ := a
  exact ⟨y,r,S,A,b,s⟩

lemma self (a : Spare v S) : Covered v S :=
  near_spare ⟨S,.inl rfl,.inl rfl⟩ a

/-- Seat i is one of the moving bags. The other two observers
are seated and already accept one another. -/
def Frame (v : TripleProfile m) (i : Fin 3) (R X : Bag m) (A : Fin 3 → Bag m) : Prop :=
  A i = R ∧
  (∃ F : Fin 4 → Bag m, (∀ g, ∃! a, g ∈ F a) ∧
    (∀ j : Fin 3, A j = F j.castSucc) ∧ X = F 3) ∧
  ∀ j k, j ≠ i → k ≠ i → Test (v j) (A j) (A k)

lemma Frame.disj (f : Frame v i R X A) (j) : Disjoint (A j) X := by
  obtain ⟨_,⟨F,h,e,rfl⟩,_⟩ := f
  rw [e j]
  exact disjoint_left.mpr fun g hg hg' => ((show ∀ j : Fin 3, j.castSucc ≠ 3 by decide) j) ((h g).unique hg hg')

lemma Frame.apart (f : Frame v i R X A) {j} (ne : j ≠ i) : Disjoint R (A j) := by
  obtain ⟨rfl,⟨F,h,e,_⟩,_⟩ := f
  rw [e i,e j]
  exact disjoint_left.mpr fun g hg hg' => ne (Fin.castSucc_injective _ ((h g).unique hg' hg))

lemma Frame.seat (f : Frame v i R X A)
    (one : Test (v i) R X)
    (two : ∀ j, j ≠ i → Test (v i) R (A j))
    (rest : ∀ j, j ≠ i → Test (v j) (A j) R ∧ Test (v j) (A j) X) :
    Available v X A := by
  obtain ⟨rfl,⟨F,h,e,a⟩,ok⟩ := f
  refine ⟨⟨F,h,Fin.castSucc,Fin.castSucc_injective _,3,by decide,a,e⟩,?_,?_⟩
  · intro j
    by_cases t : j = i
    · exact t.symm ▸ one
    exact (rest j t).2
  intro j k
  by_cases t : j = i
  · subst j
    by_cases w : k = i
    · subst k
      exact .inl le_rfl
    exact two k w
  by_cases w : k = i
  · subst k
    exact (rest j t).1
  exact ok j k t w

lemma Frame.swap (f : Frame v i R X A) :
    Frame v i X R (Function.update A i X) := by
  obtain ⟨rfl,⟨F,h,e,rfl⟩,ok⟩ := f
  let σ := Equiv.swap i.castSucc (3 : Fin 4)
  refine ⟨by simp,⟨F ∘ σ,?_,?_,?_⟩,?_⟩
  · intro g
    obtain ⟨s,hs,hx⟩ := h g
    exact ⟨σ.symm s,by simpa using hs,fun t ht =>
      σ.injective ((hx _ ht).trans (σ.apply_symm_apply s).symm)⟩
  · intro j
    by_cases n : j = i
    · subst j
      simp [σ]
    rw [Function.update_of_ne n,e j,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne]
    · exact fun w => n (Fin.castSucc_injective _ w)
    exact (show ∀ j : Fin 3, j.castSucc ≠ 3 by decide) j
  · simpa [σ] using e i
  intro j k n o
  rw [Function.update_of_ne n, Function.update_of_ne o]
  exact ok j k n o

lemma Frame.replace (f : Frame v i R X A)
    (one : Test (v i) X R)
    (two : ∀ j, j ≠ i → Test (v i) X (A j))
    (rest : ∀ j, j ≠ i → Test (v j) (A j) R ∧ Test (v j) (A j) X) :
    Spare v R ∧ ((∀ j, j ≠ i → Covered v (A j)) → Covered v X → second v) := by
  have seated : Available v R (Function.update A i X) := by
    apply f.swap.seat one
    · intro j n
      rw [Function.update_of_ne n]
      exact two j n
    intro j n
    rw [Function.update_of_ne n]
    exact (rest j n).symm
  refine ⟨⟨_,seated⟩,fun oth cov => ⟨_,_,seated,?_⟩⟩
  intro j
  by_cases n : j = i
  · subst j
    simpa [Covered] using cov
  rw [Function.update_of_ne n]
  exact oth j n

/-- A primary split of the other two bags for each i. Both bags
are covered. Their owners can face any rival shortened to threshold.
Observer i can reduce either bag to the value of R or lower. -/
def Primary (v : TripleProfile m) (t : Fin 3 → ℝ) (R X : Bag m) : Prop :=
  ∀ i, ∃ A, Frame v i R X A ∧ ∀ j, j ≠ i →
    Covered v (A j) ∧ t j ≤ v j (A j) ∧
      ∃ z, Short z (A j) ∧ v i z ≤ v i R

/-- An alternative split for each i. Observer i sees both bags
below threshold. The others can each shorten to at least R. -/
def Alternative (v : TripleProfile m) (t : Fin 3 → ℝ) (R X : Bag m) : Prop :=
  ∀ i, ∃ A, Frame v i R X A ∧ ∀ j, j ≠ i →
    v i (A j) ≤ t i ∧ ∃ z, Short z (A j) ∧ v j R ≤ v j z

def Ready (v : TripleProfile m) (t : Fin 3 → ℝ) (R X : Bag m) : Prop :=
  (∀ i, v i R ≤ t i) ∧ Primary v t R X ∧ Alternative v t R X

def Low (v : TripleProfile m) (R X : Bag m) := ∀ i, v i X < v i R

lemma under (no : ¬ second v) (r : Ready v t R X) (l : Low v R X) :
    ¬ Covered v R ∧ ∀ y, Short y X → ∀ i, v i y < t i := by
  have nc : ¬ Covered v R := by
    obtain ⟨A,f,h⟩ := r.2.1 0
    intro cov
    refine no ⟨X,A,f.seat (.inl (l 0).le) ?_ ?_,?_⟩
    · intro j n
      exact (test_iff (f.apart n)).mpr (.inl (h j n).2.2)
    · intro j n
      have a := (r.1 j).trans (h j n).2.1
      exact ⟨.inl a,.inl ((l j).le.trans a)⟩
    intro j
    by_cases n : j = 0
    · rw [n,f.1]
      exact cov
    exact (h j n).1
  refine ⟨nc,?_⟩
  intro y hy i
  by_contra! large
  obtain ⟨A,f,h⟩ := r.2.2 i
  apply nc
  apply self
  refine (f.replace ?_ ?_ ?_).1
  · have d : Disjoint R X := f.1 ▸ f.disj i
    exact (test_iff d.symm).mpr (.inr ⟨y,hy,(r.1 i).trans large⟩)
  · intro j n
    exact (test_iff (f.disj j).symm).mpr (.inr ⟨y,hy,(h j n).1.trans large⟩)
  intro j n
  obtain ⟨z,zs,ge⟩ := (h j n).2
  exact ⟨(test_iff (f.apart n).symm).mpr (.inr ⟨z,zs,ge⟩),
    (test_iff (f.disj j)).mpr (.inr ⟨z,zs,(l j).le.trans ge⟩)⟩

lemma take_second (r : Ready v t R X) (high : ¬ Low v R X)
    (s : ∃ y, Short y X ∧ ∀ i, v i y ≤ t i) : Spare v R ∧ (Covered v X → second v) := by
  unfold Low at high
  push Not at high
  obtain ⟨i,hi⟩ := high
  obtain ⟨A,f,h⟩ := r.2.1 i
  obtain ⟨y,hy,small⟩ := s
  suffices w : Spare v R ∧ ((∀ j, j ≠ i → Covered v (A j)) → Covered v X → second v) from
    ⟨w.1,w.2 (fun j n => (h j n).1)⟩
  apply f.replace (.inl hi)
  · intro j n
    obtain ⟨z,hz,w⟩ := (h j n).2.2
    exact (test_iff (f.disj j).symm).mpr (.inl ⟨z,hz,w.trans hi⟩)
  intro j n
  exact ⟨.inl ((r.1 j).trans (h j n).2.1),
    (test_iff (f.disj j)).mpr (.inl ⟨y,hy,(small j).trans (h j n).2.1⟩)⟩

lemma propagate (no : ¬ second v) (r : Ready v t R X) (s : Ready v t S Y)
    (a : Near R S) (b : Near X Y) (l : Low v R X) : Low v S Y := by
  by_contra h
  obtain ⟨nc,w⟩ := under no r l
  obtain ⟨z,hz,zy⟩ := b
  exact nc (near_spare a (take_second s h ⟨z,zy,fun i => (w z hz i).le⟩).1)

lemma Near.symm (h : Near X Y) : Near Y X := by
  obtain ⟨y,h,k⟩ := h
  exact ⟨y,k,h⟩

lemma step (no : ¬ second v) (r : Ready v t R X) (s : Ready v t S Y)
    (a : Near R S) (b : Near X Y) : Low v R X ↔ Low v S Y :=
  ⟨propagate no r s a b,propagate no s r a.symm b.symm⟩

lemma finish (no : ¬ second v) (r : Ready v t R X) (s : Ready v t X R)
    (same : Low v R X ↔ Low v X R) : False := by
  have a : ¬ Low v R X := fun h => (h 0).asymm (same.mp h 0)
  have b : ¬ Low v X R := mt same.mpr a
  have hr := take_second r a ⟨X,.inl rfl,s.1⟩
  have hs := take_second s b ⟨R,.inl rfl,r.1⟩
  exact no (hr.2 (self hs.1))

end EfSparePath

open EfVacant EfSparePath in
theorem ef1_four_spare_path {m n : ℕ} (v : TripleProfile m) (t : Fin 3 → ℝ)
    (R X : ℕ → Bag m) (first : R n = X 0) (last : X n = R 0)
    (ready : ∀ k, k ≤ n → Ready v t (R k) (X k))
    (link : ∀ k, k < n → Near (R k) (R (k+1)) ∧ Near (X k) (X (k+1))) :
    second v := by
  by_contra no
  have all (k : ℕ) (hk : k ≤ n) : Low v (R 0) (X 0) ↔ Low v (R k) (X k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (ih (by omega)).trans (step no (ready k (by omega)) (ready (k+1) hk)
        (link k hk).1 (link k hk).2)
  have h := all n le_rfl
  have s := ready n le_rfl
  rw [first,last] at h s
  exact finish no (ready 0 (Nat.zero_le n)) s h
