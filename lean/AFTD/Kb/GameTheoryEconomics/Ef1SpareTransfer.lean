import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_spare_transfer

Topic: fair_division   Node: 7a5d0081e70b

Provenance: helper lemma. OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. An all-agent-count helper toward ef1_arbitrary_valuations_four_agents via the closed family of spare shortenings in ef1_four_vacancy_layers. The question asks for arbitrary valuations. This implication requires the stated certificate.

Fix n observers with arbitrary real set valuations and n+1 slots. A seating fills the slots with a complete partition and matches these observers to different slots satisfying one-deletion EF1 even against the spare. Suppose a nonempty finite collection C of bundles has these offers. For every X in C there is a seating whose spare is X or X with one extra item p, and each occupied slot has a shortening in C. In the second case require the following at each occupied y whose whole bundle is outside C. Adding p to y must give a bundle with a shortening in C. The observers admit a matching to the occupied slots with EF1 among those slots and no raw envy on comparisons involving y. If an observer strictly prefers X to their assigned bundle, then X must beat or tie every occupied bundle for them and the other observers can be seated by EF1 on the original board avoiding the spare and y. The matchings may vary with y. Then any additional observer with any real set valuation can be accommodated in a complete EF1 allocation. A shortening keeps a bundle or removes one item.
-/

namespace EfReserve
open EfVacant Finset Function
abbrev Seat (n : ℕ) := Fin (n + 1)
variable {n m : ℕ}

/-- An available allocation with a distinguished spare and all the other
slots occupied by the known observers. -/
def Seats (v : Fin n → Bag m → ℝ) (A : Seat n → Bag m) (s : Seat n) :=
  ∃ f : Fin n → Seat n, Injective f ∧ (∀ i, f i ≠ s) ∧
    ∀ i j, Test (v i) (A (f i)) (A j)

def Full (A : Seat n → Bag m) := ∀ g, ∃! j, g ∈ A j

def Wins (v : Fin n → Bag m → ℝ) (w : Bag m → ℝ) (A : Seat n → Bag m) (s : Seat n) :=
  Full A ∧ Seats v A s ∧ ∀ j, Test w (A s) (A j)

def shift (A : Seat n → Bag m) (s y : Seat n) (p : Fin m) (j : Seat n) :=
  if j = s then (A s).erase p else if j = y then insert p (A y) else A j

lemma away {A : Seat n → Bag m} {s t : Seat n} (h : Full A)
    (st : s ≠ t) {p : Fin m} (hp : p ∈ A s) : p ∉ A t := by
  intro ht
  exact st ((h p).unique hp ht)

lemma shorter {A : Seat n → Bag m} {s t : Seat n} (h : Full A)
    (st : s ≠ t) {w : Bag m → ℝ} {B : Bag m} (small : Short B (A t))
    (le : w B ≤ w (A s)) : Test w (A s) (A t) := by
  rcases small with rfl|⟨g,hg,rfl⟩
  · exact Or.inl le
  refine Or.inr ⟨g,mem_union_right _ hg,?_⟩
  rw [erase_eq_of_notMem (away h (Ne.symm st) hg)]
  exact le

lemma shift_full {A : Seat n → Bag m} {s y : Seat n} (h : Full A)
    (ys : y ≠ s) {p : Fin m} (hp : p ∈ A s) :
    Full (shift A s y p) := by
  intro g
  by_cases e : g = p
  · subst g
    refine ⟨y,by simp [shift,ys],?_⟩
    intro t ht
    by_cases ts : t = s
    · simp [shift, ts] at ht
    by_contra ty
    apply away h (Ne.symm ts) hp
    simpa [shift,ts,ty] using ht
  have same : ∀ t, g ∈ shift A s y p t ↔ g ∈ A t := by
    intro t
    by_cases ts : t = s
    · simp [shift,ts,e]
    by_cases ty : t = y
    · simp [shift,ty,ys,e]
    simp [shift,ts,ty]
  obtain ⟨j,hj,unique⟩ := h g
  exact ⟨j,(same j).mpr hj,fun t ht => unique t ((same t).mp ht)⟩

/-- The threshold is the value of the exposed spare after removing p.
Between occupied slots that keep their contents we still allow EF1. -/
def Ready (v : Fin n → Bag m → ℝ) (A : Seat n → Bag m)
    (s y : Seat n) (p : Fin m) :=
  ∃ f : Fin n → Seat n, Injective f ∧ (∀ i, f i ≠ s) ∧
    (∀ i k, k ≠ s → Test (v i) (A (f i)) (A k)) ∧
    (∀ i k, k ≠ s → (f i = y ∨ k = y) → v i (A k) ≤ v i (A (f i))) ∧
    ∀ i, v i (A (f i)) < v i ((A s).erase p) →
      (∀ k, k ≠ s → v i (A k) ≤ v i ((A s).erase p)) ∧
      ∃ g : Fin n → Seat n, Injective g ∧ g i = s ∧ (∀ j, g j ≠ y) ∧
        ∀ j, j ≠ i → ∀ k, Test (v j) (A (g j)) (A k)

lemma exchange {v : Fin n → Bag m → ℝ} {A : Seat n → Bag m} {s y : Seat n}
    {p : Fin m} (h : Full A) (ys : y ≠ s) (hp : p ∈ A s) (room : Ready v A s y p) :
    Seats v A y ∨ Seats v (shift A s y p) s := by
  classical
  obtain ⟨f,hf,fs,ok,raw,move⟩ := room
  by_cases b : ∃ i, v i (A (f i)) < v i ((A s).erase p)
  · obtain ⟨i,hi⟩ := b
    obtain ⟨top,g,hg,gi,gy,rest⟩ := move i hi
    left
    refine ⟨g,hg,gy,?_⟩
    intro j k
    by_cases je : j = i
    · subst j
      rw [gi]
      by_cases ks : k = s
      · subst k
        exact Or.inl le_rfl
      refine Or.inr ⟨p,mem_union_left _ hp,?_⟩
      rw [erase_eq_of_notMem (away h (Ne.symm ks) hp)]
      exact top k ks
    exact rest j je k
  push Not at b
  right
  refine ⟨f,hf,fs,?_⟩
  intro i k
  by_cases iy : f i = y
  · rw [iy,show shift A s y p y = insert p (A y) by simp [shift,ys]]
    by_cases ky : k = y
    · subst k
      simp only [shift, if_neg ys, if_true]
      exact Or.inl le_rfl
    refine Or.inr ⟨p,mem_union_left _ (mem_insert_self ..),?_⟩
    rw [erase_insert (away h (Ne.symm ys) hp)]
    by_cases ks : k = s
    · simpa [shift,ks,iy] using b i
    simpa [shift,ks,ky,iy,erase_eq_of_notMem (away h (Ne.symm ks) hp)]
      using raw i k ks (Or.inl iy)
  rw [show shift A s y p (f i) = A (f i) by simp [shift,fs i,iy]]
  by_cases ks : k = s
  · subst k
    exact Or.inl (by simpa [shift] using b i)
  by_cases ky : k = y
  · subst k
    rw [show shift A s y p y = insert p (A y) by simp [shift,ys]]
    refine Or.inr ⟨p,mem_union_right _ (mem_insert_self ..),?_⟩
    rw [erase_insert (away h (Ne.symm ys) hp), erase_eq_of_notMem (away h (Ne.symm (fs i)) hp)]
    exact raw i y ys (Or.inr rfl)
  simpa [shift,ks,ky] using ok i k ks
end EfReserve

open EfVacant EfReserve Finset in
theorem ef1_spare_transfer (n m : ℕ) (v : Fin n → Bag m → ℝ)
    (C : Finset (Bag m)) (hc : C.Nonempty)
    (offers : ∀ X ∈ C, ∃ (A : Seat n → Bag m) (s : Seat n),
      Full A ∧ Seats v A s ∧ Short X (A s) ∧
      (∀ k, k ≠ s → ∃ B ∈ C, Short B (A k)) ∧
      (X = A s ∨ ∃ p ∈ A s, X = (A s).erase p ∧
        ∀ y, y ≠ s → A y ∉ C → Ready v A s y p ∧
          ∃ B ∈ C, Short B (insert p (A y))))
    (w : Bag m → ℝ) :
    ∃ (A : Seat n → Bag m) (s : Seat n), Wins v w A s := by
  classical
  obtain ⟨X,xC,maxX⟩ := exists_max_image C w hc
  obtain ⟨A,s,full,seats,sx,others,step⟩ := offers X xC
  by_cases a : w X ≤ w (A s)
  · refine ⟨A,s,full,seats,?_⟩
    intro j
    by_cases js : j = s
    · subst j
      exact Or.inl le_rfl
    obtain ⟨B,hB,small⟩ := others j js
    exact shorter full (Ne.symm js) small ((maxX B hB).trans a)
  obtain ⟨p,hp,ex,transfer⟩ := step.resolve_left (fun eq => a (le_of_eq (congrArg w eq)))
  by_cases b : ∀ y, y ≠ s → w (A y) ≤ w X
  · refine ⟨A,s,full,seats,?_⟩
    intro j
    by_cases js : j = s
    · subst j
      exact Or.inl le_rfl
    refine Or.inr ⟨p,mem_union_left _ hp,?_⟩
    rw [erase_eq_of_notMem (away full (Ne.symm js) hp), ← ex]
    exact b j js
  push Not at b
  obtain ⟨y,ys,win⟩ := b
  obtain ⟨room,B,hB,small⟩ := transfer y ys (fun hy => (not_le.mpr win) (maxX _ hy))
  rcases exchange full ys hp room with alt|moved
  · refine ⟨A,y,full,alt,?_⟩
    intro j
    by_cases jy : j = y
    · subst j
      exact Or.inl le_rfl
    by_cases js : j = s
    · subst j
      exact shorter full ys sx win.le
    obtain ⟨D,hD,sd⟩ := others j js
    exact shorter full (Ne.symm jy) sd ((maxX D hD).trans win.le)
  refine ⟨shift A s y p,s,shift_full full ys hp,moved,?_⟩
  intro j
  by_cases js : j = s
  · subst j
    exact Or.inl le_rfl
  have own : shift A s y p s = X := by simp [shift,ex]
  by_cases jy : j = y
  · subst j
    apply shorter (shift_full full ys hp) (Ne.symm ys) (B := B)
    · simpa [shift,ys] using small
    rw [own]
    exact maxX B hB
  obtain ⟨D,hD,sd⟩ := others j js
  apply shorter (shift_full full ys hp) (Ne.symm js) (B := D)
  · simpa [shift,js,jy] using sd
  rw [own]
  exact maxX D hD
