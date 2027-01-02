import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_three_spare_shape

Topic: fair_division   Node: 5c4f4b96ea06

Provenance: helper lemma. OP-7, IN-3999. Exchange step for efx_twin_minimum_return. Reuse finite_envy_cycle_improvement on the chosen deletion objections. Compare the champion cycles in arXiv:2102.10654, Section 2, and the completion question in arXiv:2612.45371, Section 4.

For three agents with arbitrary real additive item values, start with any disjoint triple of bundles in a finite pool D. There is another disjoint triple in D with the same multiset of bundle sizes and weakly higher individual receipts. For each good of D left unused in this new triple, some bundle can receive it so that both other holders value every deletion of the enlarged bundle at most at their own payment. No EFX requirement is asserted between the untouched bundles.
-/

set_option maxHeartbeats 1200000
namespace EfxShape
open Finset EfxTwin EfxThreeFree EfxSpare
variable {m : ℕ} {u : Rows m} {D : Bag m} {F : I → ℝ} {X : I → Bag m} {g x : Fin m} {i j : I}

def Fit (u : Rows m) (D : Bag m) (F : I → ℝ) (X : I → Bag m) :=
  is_partial_allocation X ∧ (∀ i, X i ⊆ D) ∧ (∀ i, F i ≤ EfxTwin.V (u i) (X i))

def Best (u : Rows m) (D : Bag m) (F : I → ℝ) (X : I → Bag m) :=
  Fit u D F X ∧ ∀ Y, Fit u D F Y → (∃ p : Equiv.Perm I, ∀ i, (Y i).card = (X (p i)).card) →
    ∑ i, EfxTwin.V (u i) (Y i) ≤ ∑ i, EfxTwin.V (u i) (X i)

lemma Best.impossible (h : Best u D F X) (Y : I → Bag m) (p : Equiv.Perm I)
    (di : is_partial_allocation Y) (sub : ∀ i, Y i ⊆ D) (sz : ∀ i, (Y i).card = (X (p i)).card)
    (gain : ∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i))
    (strict : ∃ i, EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (Y i)) : False := by
  obtain ⟨j,lt⟩ := strict
  exact (sum_lt_sum (s:=univ) (fun i _ => gain i) ⟨j,mem_univ _,lt⟩).not_ge
    (h.2 Y ⟨di,sub,fun i => (h.1.2.2 i).trans (gain i)⟩ ⟨p,sz⟩)

lemma Best.spare (h : Best u D F X) (gd : g ∈ D) (free : ∀ i, g ∉ X i)
    (xi : x ∈ X i) : u i g ≤ u i x := by
  by_contra! lt
  let Y := fun a => if a = i then insert g ((X i).erase x) else X a
  have win : EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (Y i) := by
    have n : g ∉ (X i).erase x := fun t => free i (mem_erase.mp t).2
    simp only [Y, if_pos rfl, EfxTwin.V, additive_valuation, sum_insert n]
    rw [← sum_erase_add _ (u i) xi,add_comm]
    exact add_lt_add_left lt _
  apply h.impossible Y (Equiv.refl I) _ _ _ _ ⟨i,win⟩
  · intro a b ab
    have d := h.1.1 a b ab
    simp only [Y]
    split_ifs with ha hb hb
    · exact (ab (ha.trans hb.symm)).elim
    · subst a
      exact disjoint_insert_left.mpr ⟨free b,d.mono_left (erase_subset _ _)⟩
    · subst b
      exact disjoint_insert_right.mpr ⟨free a,d.mono_right (erase_subset _ _)⟩
    exact d
  · intro a
    simp only [Y]
    split
    · exact insert_subset gd ((erase_subset _ _).trans (h.1.2.1 i))
    exact h.1.2.1 a
  · intro a
    by_cases ai : a = i
    · subst a
      have n : g ∉ (X i).erase x := fun t => free i (mem_erase.mp t).2
      simpa only [Y, if_pos rfl, Equiv.refl_apply,card_insert_of_notMem n] using card_erase_add_one xi
    simp [Y,ai]
  · intro a
    by_cases ai : a = i
    · subst a; exact win.le
    simp [Y,ai]

/-- Either keep the incoming seat or replace its marked good by the outgoing mark. -/
def trade (X : I → Bag m) (g : Fin m) (x : I → Fin m) (p : Equiv.Perm I) (i : I) :=
  if x (p i) = g then X (p i) else insert (x i) ((X (p i)).erase (x (p i)))

variable {a : I → Fin m} {p : Equiv.Perm I}
lemma mark_not (dis : is_partial_allocation X) (free : ∀ i, g ∉ X i)
    (mark : ∀ i, a i ∈ insert g (X i)) (i j : I) : a i ∉ (X j).erase (a j) := by
  intro h
  obtain ⟨ne,z⟩ := mem_erase.mp h
  rcases mem_insert.mp (mark i) with e|hi
  · exact free j (e ▸ z)
  exact disjoint_left.mp (dis i j (fun e => ne (congrArg a e))) hi z

lemma mark_unique (dis : is_partial_allocation X) (mark : ∀ i, a i ∈ insert g (X i))
    (ne : i ≠ j) (hi : a (p i) ≠ g) (hj : a (p j) ≠ g) (eq : a i = a j) : False := by
  have ig : a i = g := by
    by_contra ni
    have nj := ne_of_eq_of_ne eq.symm ni
    exact disjoint_left.mp (dis i j ne) ((mem_insert.mp (mark i)).resolve_left ni)
      (eq.symm ▸ (mem_insert.mp (mark j)).resolve_left nj : a i ∈ X j)
  have jg := eq.symm.trans ig
  have eqp := EfxThird.all3 ne (show i ≠ p i from fun t => hi (t ▸ ig))
    (show j ≠ p i from fun t => hi (t ▸ jg)) (p j)
  rcases eqp with e|e|e
  · exact hj (e ▸ ig)
  · exact hj ((congrArg a e).trans jg)
  exact ne (p.injective e.symm)

lemma trade_ok (h : Fit u D F X) (gd : g ∈ D) (free : ∀ i, g ∉ X i)
    (mark : ∀ i, a i ∈ insert g (X i)) (p : Equiv.Perm I) :
    is_partial_allocation (trade X g a p) ∧ (∀ i, trade X g a p i ⊆ D) ∧
      ∀ i, (trade X g a p i).card = (X (p i)).card := by
  have avoid := mark_not h.1 free mark
  have old (i) (e : a (p i) = g) : X (p i) = (X (p i)).erase (a (p i)) := by
    rw [e,erase_eq_of_notMem (free _)]
  refine ⟨?_,?_,?_⟩
  · intro i j ne
    have dis := (h.1 (p i) (p j) (p.injective.ne ne)).mono
      (erase_subset (a (p i)) _) (erase_subset (a (p j)) _)
    unfold trade
    split_ifs with ei ej ej
    · exact h.1 _ _ (p.injective.ne ne)
    · rw [old i ei]
      exact disjoint_insert_right.mpr ⟨avoid j _,dis⟩
    · rw [old j ej]
      exact disjoint_insert_left.mpr ⟨avoid i _,dis⟩
    exact disjoint_insert_left.mpr ⟨fun t => (mem_insert.mp t).elim
      (mark_unique h.1 mark ne ei ej) (avoid _ _),disjoint_insert_right.mpr ⟨avoid _ _,dis⟩⟩
  · intro i
    unfold trade
    split
    · exact h.2.1 _
    exact insert_subset ((insert_subset gd (h.2.1 i)) (mark i)) ((erase_subset _ _).trans (h.2.1 _))
  intro i
  unfold trade
  split
  · rfl
  next ne =>
    rw [card_insert_of_notMem (avoid i (p i))]
    exact card_erase_add_one ((mem_insert.mp (mark _)).resolve_left ne)


lemma trade_value (h : Best u D F X) (gd : g ∈ D) (free : ∀ i, g ∉ X i)
    (mark : ∀ i, a i ∈ insert g (X i)) (p : Equiv.Perm I) (i : I) :
    EfxTwin.V (u i) ((insert g (X (p i))).erase (a (p i))) ≤ EfxTwin.V (u i) (trade X g a p i) := by
  unfold trade
  split
  next e => rw [e,erase_insert (free _)]
  next ne =>
    have le : u i g ≤ u i (a i) := by
      rcases mem_insert.mp (mark i) with e|e
      · exact le_of_eq (congrArg (u i) e.symm)
      exact h.spare gd free e
    have eg : (insert g (X (p i))).erase (a (p i)) = insert g ((X (p i)).erase (a (p i))) := by
      ext t
      simp only [mem_erase,mem_insert]
      grind
    have n : g ∉ (X (p i)).erase (a (p i)) := fun v => free _ (mem_erase.mp v).2
    unfold EfxTwin.V additive_valuation
    rw [eg,sum_insert n,sum_insert (mark_not h.1.1 free mark i (p i))]
    exact add_le_add_left le _

lemma trade_fix (_free : ∀ i, g ∉ X i) (mark : ∀ i, a i ∈ insert g (X i)) (e : p i = i) :
    trade X g a p i = X i := by
  unfold trade
  rw [e]
  split
  · rfl
  next ne => exact insert_erase ((mem_insert.mp (mark _)).resolve_left ne)

lemma Best.safe (h : Best u D F X) (gd : g ∈ D) (free : ∀ i, g ∉ X i) :
    ∃ j, ∀ i, i ≠ j → Pass (u i) (X i) (insert g (X j)) := by
  classical
  by_contra! bad
  unfold Pass at bad
  push Not at bad
  choose f ne a mark win using bad
  let w (i j : I) : ℝ := if i = j then 0 else if f j = i then 1 else -1
  have step : ∀ j, ∃ i, w i i < w i j := by
    intro j
    exact ⟨f j, by simp [w,ne j]⟩
  obtain ⟨p,weak,z,strict⟩ := finite_envy_cycle_improvement w step
  have gain (i) (neq : p i ≠ i) : EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (trade X g a p i) := by
    have e : f (p i) = i := by
      by_contra no
      have aux := weak i
      norm_num [w,neq.symm,no] at aux
    have better := win (p i)
    rw [e] at better
    exact better.trans_le (trade_value h gd free mark p i)
  obtain ⟨dis,sub,sz⟩ := trade_ok h.1 gd free mark p
  refine h.impossible _ p dis sub sz (fun i => ?_) ⟨z,gain z (fun e => strict.ne (congrArg (w z) e.symm))⟩
  by_cases e : p i = i
  · rw [trade_fix free mark e]
  exact (gain i e).le

def Shape (X Y : I → Bag m) := ∃ p : Equiv.Perm I, ∀ i, (Y i).card = (X (p i)).card

lemma select (t : Fit u D F X) :
    ∃ Y, Shape X Y ∧ Best u D F Y := by
  classical
  let pool := univ.filter (fun Y => Shape X Y ∧ Fit u D F Y)
  have init : X ∈ pool := mem_filter.mpr ⟨mem_univ _,⟨Equiv.refl I,fun _ => rfl⟩,t⟩
  obtain ⟨Y,ym,top⟩ := pool.exists_max_image (fun Y => ∑ i, EfxTwin.V (u i) (Y i)) ⟨X,init⟩
  obtain ⟨s,f⟩ := (mem_filter.mp ym).2
  refine ⟨Y,s,f,?_⟩
  rintro Z z ⟨p,hp⟩
  obtain ⟨q,hq⟩ := s
  exact top Z (mem_filter.mpr ⟨mem_univ _,⟨p.trans q,fun i => (hp i).trans (hq _)⟩,z⟩)

end EfxShape
open EfxShape EfxTwin EfxThreeFree Finset

theorem efx_three_spare_shape {m : ℕ} (u : Rows m) (D : Bag m) (X : I → Bag m)
    (dis : is_partial_allocation X) (sub : ∀ i, X i ⊆ D) :
    ∃ Y : I → Bag m, Shape X Y ∧ Fit u D (fun i => EfxTwin.V (u i) (X i)) Y ∧
    ∀ g ∈ D, (∀ i, g ∉ Y i) → ∃ j, ∀ i, i ≠ j → Pass (u i) (Y i) (insert g (Y j)) := by
  obtain ⟨Y,p,h⟩ := EfxShape.select (u:=u) (D:=D) (X:=X)
    (F:=fun i => EfxTwin.V (u i) (X i)) ⟨dis,sub,fun _ => le_rfl⟩
  exact ⟨Y,p,h.1,fun _ gd free => h.safe gd free⟩
