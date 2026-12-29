import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1EnvelopeTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_sparse_dissent

Topic: fair_division   Node: 662ff62e6e42

Provenance: helper lemma. For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

For n at least three, suppose a reference real score passes on each of n slots against all n+1 disjoint slots, with a prescribed spare. Among disjoint bundle pairs where the reference weakly favors the first but an ordinary observer strictly favors the second, at most one observer dissents per ordered pair. No two such pairs with the same first bundle have disjoint second bundles, and likewise with first and second exchanged. Then the n ordinary observers can be matched to the n slots keeping the spare, each passing every EF1 comparison.
-/

namespace EfDissent
open Finset EfVacant
variable {n m : ℕ}

/-- On the rectangle of sources and targets each comparison has one of
two witnesses. Two witnesses of the same kind cannot touch. -/
lemma rectangle {α : Type} [DecidableEq α] (O D : Finset α) (f g : α → ℝ)
    (many : 4 ≤ O.card + D.card) (ho : O.Nonempty) (hd : D.Nonempty)
    (row : ∀ x ∈ O, ∀ y ∈ D, ∀ z ∈ D, (g y ≤ f x ↔ g z ≤ f x) → y = z)
    (col : ∀ y ∈ D, ∀ x ∈ O, ∀ z ∈ O, (g y ≤ f x ↔ g y ≤ f z) → x = z) :
    False := by
  classical
  obtain ⟨x,hx,hmin⟩ := exists_min_image O f ho
  obtain ⟨y,hy⟩ := hd
  have bound {T : Finset α} (P : α → Prop)
      (h : ∀ i ∈ T, ∀ j ∈ T, (P i ↔ P j) → i = j) : T.card ≤ 2 := by
    let u := fun i => decide (P i)
    have inj : Set.InjOn u ↑T := by
      intro i hi j hj e
      exact h _ hi _ hj (by simpa [u] using e)
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans (by simp)
  have h1 := bound (T := D) (fun y => g y ≤ f x) (row x hx)
  have h2 := bound (T := O) (fun x => g y ≤ f x) (col y hy)
  have distinct {T : Finset α} (t : 2 ≤ T.card) (a : α) : ∃ b ∈ T, a ≠ b := by
    by_contra! h
    have u : T ⊆ {a} := fun b hb => mem_singleton.mpr (h b hb).symm
    have := card_le_card u
    simp at this
    omega
  obtain ⟨z,hz,xz⟩ := distinct (T := O) (by omega) x
  have small (t) (ht : t ∈ D) : ¬ g t ≤ f x := by
    intro h
    exact xz (col t ht x hx z hz (iff_of_true h (h.trans (hmin z hz))))
  obtain ⟨a,ha,ya⟩ := distinct (T := D) (by omega) y
  exact ya (row x hx y hy a ha (iff_of_false (small _ hy) (small _ ha)))

abbrev Tags (n : ℕ) := Fin (n+1)
variable {A : Tags n → Bag m}
def Pass (v : Bag m → ℝ) (A : Tags n → Bag m) (x : Tags n) :=
  ∀ y, Test v (A x) (A y)
def Apart (A : Tags n → Bag m) := ∀ i j, i ≠ j → Disjoint (A i) (A j)

lemma oneLoss {v : Bag m → ℝ} {X Y : Bag m} (d : Disjoint X Y) (l : ¬ Test v X Y) :
    (∀ t, Short t X → v t < v Y) ∧ (∀ t, Short t Y → v X < v t) := by
  rw [test_iff d] at l
  exact ⟨fun t h => lt_of_not_ge (fun e => l (.inr ⟨_,h,e⟩)),
    fun t h => lt_of_not_ge (fun e => l (.inl ⟨_,h,e⟩))⟩

lemma apartLoss {v : Bag m → ℝ} (a : Apart A) {x y} (l : ¬ Test v (A x) (A y)) :
    Disjoint (A x) (A y) := a x y (by rintro rfl; exact l (.inl le_rfl))

lemma target (v : Bag m → ℝ) (a : Apart A) (x : Tags n) (h : ¬ Pass v A x) :
    ∃ y, Pass v A y ∧ ¬ Test v (A x) (A y) := by
  classical
  let F := univ.filter fun y => ¬ Test v (A x) (A y)
  have mem (y) : y ∈ F ↔ ¬ Test v (A x) (A y) := by simp [F]
  unfold Pass at h
  push Not at h
  obtain ⟨t,ht⟩ := h
  obtain ⟨y,hy,best⟩ := exists_max_image F (fun i => v (A i)) ⟨t,(mem _).mpr ht⟩
  have l := (mem _).mp hy
  refine ⟨y,fun z => ?_,l⟩
  by_contra k
  have p := oneLoss (apartLoss a l) l
  have q := oneLoss (apartLoss a k) k
  have yz := q.1 _ (.inl rfl)
  have xy := p.1 _ (.inl rfl)
  have xz : x ≠ z := fun e => (xy.trans yz).ne (congrArg (v ∘ A) e)
  apply yz.not_ge (best z ((mem _).mpr ?_))
  rw [test_iff (a _ _ xz)]
  rintro (⟨b,hb,e⟩|⟨b,hb,e⟩)
  · exact (xy.trans (q.2 b hb)).not_ge e
  exact ((p.1 b hb).trans yz).not_ge e


/-- If a common assignment cannot be matched back, some nonempty group
of observers is short of slots. With at most one dissenter per comparison,
the full rectangle across the resulting cut consists of dissents. -/
lemma cut (a : Apart A) (v : Fin n → Bag m → ℝ) (w : Bag m → ℝ) (s : Tags n)
    (ok : ∀ x, x ≠ s → Pass w A x)
    (one : ∀ x y, Test w (A x) (A y) → ∀ i j,
      ¬ Test (v i) (A x) (A y) → ¬ Test (v j) (A x) (A y) → i = j)
    (bad : ¬ ∃ p : Fin n → Tags n, Function.Injective p ∧
      ∀ i, p i ≠ s ∧ Pass (v i) A (p i)) :
    ∃ D : Finset (Tags n), D.Nonempty ∧ Dᶜ.Nonempty ∧
      ∀ x ∈ Dᶜ, ∀ y ∈ D, Test w (A x) (A y) ∧ ∃ i, ¬ Test (v i) (A x) (A y) := by
  classical
  let F (i) := univ.filter fun j => j ≠ s ∧ Pass (v i) A j
  have mF (i j) : j ∈ F i ↔ j ≠ s ∧ Pass (v i) A j := by simp [F]
  have fail : ¬ ∀ S : Finset (Fin n), S.card ≤ (S.biUnion F).card := by
    intro h
    obtain ⟨p,hp,g⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp h
    exact bad ⟨p,hp,fun i => (mF _ _).mp (g i)⟩
  push Not at fail
  obtain ⟨S,hs⟩ := fail
  let D := insert s (S.biUnion F)
  have ds : D.card ≤ S.card := (card_insert_le _ _).trans hs
  have pos : Dᶜ.Nonempty := by
    apply card_pos.mp
    have q := card_le_univ S
    simp at q
    rw [card_compl]
    simp only [Tags,Fintype.card_fin]
    omega
  refine ⟨D,⟨s,mem_insert_self _ _⟩,pos,?_⟩
  intro x hx
  have out := mem_compl.mp hx
  have wpass := ok x (fun e => out (mem_insert.mpr (.inl e)))
  have lose (i) (hi : i ∈ S) : ∃ y ∈ D, ¬ Test (v i) (A x) (A y) := by
    have enter (j) (h : Pass (v i) A j) : j ∈ D := by
      by_cases e : j = s
      · exact mem_insert.mpr (.inl e)
      exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨i,hi,(mF _ _).mpr ⟨e,h⟩⟩))
    obtain ⟨y,hy,l⟩ := target (v i) a x (fun h => out (enter x h))
    exact ⟨y,enter y hy,l⟩
  choose! f hf law using lose
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj e
    have h := law i hi
    rw [e] at h
    exact one _ _ (wpass _) _ _ h (law j hj)
  have eq : S.image f = D := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact hf i hi
    rwa [card_image_of_injOn inj]
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (eq.symm ▸ hy : y ∈ S.image f)
  exact ⟨wpass _,i,law i hi⟩

/-- A directed comparison of two disjoint sets that at least one observer reverses. -/
def Edge (v : Fin n → Bag m → ℝ) (w : Bag m → ℝ) (x y : Bag m) :=
  Disjoint x y ∧ w y ≤ w x ∧ ∃ i, v i x < v i y

def Sparse (v : Fin n → Bag m → ℝ) (w : Bag m → ℝ) :=
  (∀ x y, Disjoint x y → w y ≤ w x → ∀ i j, v i x < v i y → v j x < v j y → i = j) ∧
  (∀ x y z, Edge v w x y → Edge v w x z → ¬ Disjoint y z) ∧
   ∀ x y z, Edge v w y x → Edge v w z x → ¬ Disjoint y z

lemma uniq (a : Apart A) {v : Fin n → Bag m → ℝ} {w : Bag m → ℝ} (h : Sparse v w)
    (x y) (t : Test w (A x) (A y)) (i j) (p : ¬ Test (v i) (A x) (A y))
    (q : ¬ Test (v j) (A x) (A y)) : i = j := by
  have d := apartLoss a p
  have u := oneLoss d p
  have b := oneLoss d q
  rcases (test_iff d).mp t with ⟨z,hz,r⟩|⟨z,hz,r⟩
  · exact h.1 _ _ (d.mono_right (EfEnvelope.subshort hz)) r i j (u.2 z hz) (b.2 z hz)
  exact h.1 _ _ (d.mono_left (EfEnvelope.subshort hz)) r i j (u.1 z hz) (b.1 z hz)

end EfDissent

open EfDissent EfVacant Finset in
theorem ef1_sparse_dissent {n m : ℕ} (hn : 3 ≤ n) (A : Tags n → Bag m)
    (a : Apart A) (v : Fin n → Bag m → ℝ) (w : Bag m → ℝ) (s : Tags n)
    (ok : ∀ x, x ≠ s → Pass w A x) (h : Sparse v w) :
    ∃ p : Fin n → Tags n, Function.Injective p ∧ ∀ i, p i ≠ s ∧ Pass (v i) A (p i) := by
  classical
  by_contra bad
  obtain ⟨D,hd,ho,cross⟩ := cut a v w s ok (uniq a h) bad
  have pick (x : Tags n) : ∃ L H, Short L (A x) ∧ Short H (A x) ∧
      ∀ t, Short t (A x) → w L ≤ w t ∧ w t ≤ w H := by
    let C := univ.filter fun y => Short y (A x)
    have cm (y) : y ∈ C ↔ Short y (A x) := by simp [C]
    have ne : C.Nonempty := ⟨A x,(cm _).mpr (.inl rfl)⟩
    obtain ⟨L,hl,mn⟩ := exists_min_image C w ne
    obtain ⟨H,hh,mx⟩ := exists_max_image C w ne
    exact ⟨L,H,(cm _).mp hl,(cm _).mp hh,fun t ht =>
      ⟨mn _ ((cm _).mpr ht),mx _ ((cm _).mpr ht)⟩⟩
  choose L H l u best using pick
  have edge (x) (hx : x ∈ Dᶜ) (y) (hy : y ∈ D) :
      (w (L y) ≤ w (A x) → Edge v w (A x) (L y)) ∧
      (¬ w (L y) ≤ w (A x) → Edge v w (H x) (A y)) := by
    obtain ⟨t,i,r⟩ := cross _ hx _ hy
    have d := apartLoss a r
    have b := oneLoss d r
    refine ⟨fun e => ⟨d.mono_right (EfEnvelope.subshort (l y)),e,i,b.2 _ (l y)⟩,fun e =>
      ⟨d.mono_left (EfEnvelope.subshort (u x)),?_,i,b.1 _ (u x)⟩⟩
    rcases (test_iff d).mp t with ⟨z,hz,tz⟩|⟨z,hz,tz⟩
    · exact (e ((best _ _ hz).1.trans tz)).elim
    exact tz.trans (best _ _ hz).2
  have many : 4 ≤ Dᶜ.card + D.card := by
    rw [card_compl_add_card]
    simp only [Tags,Fintype.card_fin]; omega
  refine rectangle Dᶜ D (fun x => w (A x)) (fun y => w (L y)) many ho hd ?_ ?_
  · intro x hx y hy z hz e
    by_contra ne
    have p := edge x hx y hy
    have q := edge x hx z hz
    by_cases t : w (L y) ≤ w (A x)
    · exact h.2.1 _ _ _ (p.1 t) (q.1 (e.mp t))
        ((a y z ne).mono (EfEnvelope.subshort (l y)) (EfEnvelope.subshort (l z)))
    exact h.2.1 _ _ _ (p.2 t) (q.2 (mt e.mpr t)) (a _ _ ne)
  intro y hy x hx z hz e
  by_contra ne
  have p := edge x hx y hy
  have q := edge z hz y hy
  by_cases t : w (L y) ≤ w (A x)
  · exact h.2.2 _ _ _ (p.1 t) (q.1 (e.mp t)) (a _ _ ne)
  exact h.2.2 _ _ _ (p.2 t) (q.2 (mt e.mpr t))
    ((a x z ne).mono (EfEnvelope.subshort (u x)) (EfEnvelope.subshort (u z)))
