import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyPlacementOrder
import AFTD.Kb.GameTheoryEconomics.SubsidyPlacementLines

/-!
# subsidy_reserve_matrix

Topic: fair_division   Node: 76e921c31ef4

Provenance: helper lemma. OP-4525, IN-3117. Counting placements with common increments for the one-dollar question of arXiv:2612.40813, Section 6. Motivated by the five-partner median bound and experiments 89323 and 89325.

Let D and S be disjoint subsets of n indices with D nonempty and |D| times (n minus |D| minus |S|) at most n minus |D| plus one. Take n rows with one exceptional row z. In each other row i the base values X(i,a) have spread at most one and the extended values Y(i,j,a) for all j in D or S and all a have spread at most one. Each extension exceeds or equals its base value by at most one. At each j in S and a given real number δ(j,a) at most one gives this increment in every nonexceptional row. Then there is a permutation p such that, using the extended value at p(j) for j in D or S and the base value elsewhere, any permutation assignment sending z to a can be replaced by one sending z to b, losing at most one in total on rows other than z, for all labels a and b.
-/

set_option maxHeartbeats 1600000
open Finset SubsidyPlacement

namespace SubsidyReserve
variable {n : ℕ}

noncomputable def score (z : Fin n) (X : Fin n → Fin n → ℝ) (p : P n) :=
  ∑ i, if i = z then 0 else X i (p i)

lemma optimal (z : Fin n) (X : Fin n → Fin n → ℝ) (a : Fin n) :
    ∃ w : ℝ, (∃ p : P n, p z = a ∧ score z X p = w) ∧
      ∀ q : P n, q z = a → score z X q ≤ w := by
  classical
  let T := univ.filter (fun p : P n => p z = a)
  have e : Equiv.swap z a ∈ T := mem_filter.mpr ⟨mem_univ _, Equiv.swap_apply_left _ _⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image T (score z X) ⟨_,e⟩
  exact ⟨_,⟨p,(mem_filter.mp hp).2,rfl⟩,fun q hq =>
    hm q (mem_filter.mpr ⟨mem_univ _,hq⟩)⟩

noncomputable def W (z : Fin n) (X : Fin n → Fin n → ℝ) (a : Fin n) :=
  Classical.choose (optimal z X a)

lemma attains (z : Fin n) (X : Fin n → Fin n → ℝ) (a : Fin n) :
    ∃ p : P n, p z = a ∧ score z X p = W z X a :=
  (Classical.choose_spec (optimal z X a)).1

lemma upper (z : Fin n) (X : Fin n → Fin n → ℝ) (a : Fin n)
    (p : P n) (h : p z = a) : score z X p ≤ W z X a :=
  (Classical.choose_spec (optimal z X a)).2 p h

lemma replace (z : Fin n) (X Y : Fin n → Fin n → ℝ) (a b : Fin n) (r : P n)
    (h : ∀ i, i ≠ z → ∀ j, j ≠ a → X i j ≤ Y i (r j) + if j = b then 1 else 0) :
    W z X a ≤ W z Y (r a) + 1 := by
  classical
  obtain ⟨p,hp,hm⟩ := attains z X a
  have one : (∑ i, if p i = b then (1:ℝ) else 0) = 1 := by
    rw [Equiv.sum_comp p (fun j => if j = b then (1:ℝ) else 0)]
    simp
  rw [← hm]
  refine le_trans ?_ (add_le_add_left (upper z Y (r a) (p.trans r) (by simp [hp])) 1)
  rw [← one,score,score,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = z
  · subst i; simp; split <;> norm_num
  rw [if_neg hi,if_neg hi,Equiv.trans_apply]
  exact h i hi (p i) (fun e => hi (p.injective (e.trans hp.symm)))

lemma changeOmission (z : Fin n) (X : Fin n → Fin n → ℝ) (a b : Fin n)
    (h : ∀ i, i ≠ z → X i b ≤ X i a + 1) :
    W z X a ≤ W z X b + 1 := by
  have hh : W z X a ≤ W z X (Equiv.swap a b a) + 1 := by
    refine replace z X X a b (Equiv.swap a b) ?_
    intro i hi j hj
    by_cases e : j = b
    · subst j; simpa using h i hi
    simp only [Equiv.swap_apply_of_ne_of_ne hj e,if_neg e,add_zero,le_refl]
  simpa using hh

lemma shift (z : Fin n) (X Y : Fin n → Fin n → ℝ) (e : Fin n → ℝ)
    (h : ∀ i, i ≠ z → ∀ j, Y i j = X i j + e j) (a : Fin n) :
    W z Y a + e a = W z X a + ∑ j, e j := by
  classical
  have eq (p : P n) (hp : p z = a) :
      score z Y p + e a = score z X p + ∑ j, e j := by
    rw [← Equiv.sum_comp p e,← hp,
      show e (p z) = ∑ i, if i = z then e (p i) else 0 by simp]
    unfold score
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = z
    · simp [hi]
    · simp [hi,h i hi]
  obtain ⟨p,hp,hpm⟩ := attains z Y a
  obtain ⟨q,hq,hqm⟩ := attains z X a
  apply le_antisymm
  · rw [← hpm,eq p hp]
    exact add_le_add_left (upper z X a p hp) _
  · rw [← hqm,← eq q hq]
    exact add_le_add_left (upper z Y a q hq) _

noncomputable def table (D : Finset (Fin n)) (X : Fin n → Fin n → ℝ)
    (Y : Fin n → Fin n → Fin n → ℝ) (p : P n) (i j : Fin n) : ℝ :=
  if p.symm j ∈ D then Y i (p.symm j) j else X i j

lemma agree (D : Finset (Fin n)) (X : Fin n → Fin n → ℝ)
    (Y : Fin n → Fin n → Fin n → ℝ) (p q : P n) (h : ∀ j ∈ D, p j = q j) :
    table D X Y p = table D X Y q := by
  funext i j
  unfold table
  by_cases hp : p.symm j ∈ D
  · have e : p.symm j = q.symm j :=
      q.injective (by rw [← h _ hp,p.apply_symm_apply,q.apply_symm_apply])
    rw [e]
  have hq : q.symm j ∉ D := by
    intro hu
    have e : p.symm j = q.symm j :=
      p.injective (by rw [h _ hu,p.apply_symm_apply,q.apply_symm_apply])
    exact hp (e.symm ▸ hu)
  rw [if_neg hp,if_neg hq]

lemma donor (z : Fin n) (D : Finset (Fin n)) (X : Fin n → Fin n → ℝ)
    (Y : Fin n → Fin n → Fin n → ℝ)
    (hY : ∀ i, i ≠ z → ∀ j ∈ D, ∀ a, Y i j a ≤ X i a + 1)
    (p : P n) (j : Fin n) (hj : j ∈ D) (k : Fin n) (hk : k ∈ Dᶜ) :
    W z (table D X Y p) (p k) ≤ W z (table D X Y (turn p j k)) (p k) + 1 := by
  refine replace z _ _ (p k) (p j) (Equiv.refl _) ?_
  intro i hi a hak
  have h0 : (turn p j k).symm a = Equiv.swap j k (p.symm a) := rfl
  have nk : k ∉ D := mem_compl.mp hk
  simp only [Equiv.refl_apply,table,h0]
  by_cases ha : a = p j
  · subst a
    simpa [hj,nk] using hY i hi j hj (p j)
  have h1 : p.symm a ≠ j := by rintro he; apply ha; rw [← he,p.apply_symm_apply]
  have h2 : p.symm a ≠ k := by rintro he; apply hak; rw [← he,p.apply_symm_apply]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2,if_neg ha,add_zero]

end SubsidyReserve
open SubsidyReserve

theorem subsidy_reserve_matrix {n : ℕ} (z : Fin n) (D S : Finset (Fin n))
    (hD : D.Nonempty) (hDS : Disjoint D S)
    (hd : D.card * (Dᶜ.card - S.card) ≤ Dᶜ.card + 1)
    (X : Fin n → Fin n → ℝ) (Y : Fin n → Fin n → Fin n → ℝ)
    (δ : Fin n → Fin n → ℝ)
    (hx : ∀ i, i ≠ z → ∀ a b, X i a ≤ X i b + 1)
    (hy : ∀ i, i ≠ z → ∀ j ∈ D ∪ S, ∀ k ∈ D ∪ S, ∀ a b, Y i j a ≤ Y i k b + 1)
    (hg : ∀ i, i ≠ z → ∀ j ∈ D ∪ S, ∀ a, X i a ≤ Y i j a ∧ Y i j a ≤ X i a + 1)
    (hs : ∀ j ∈ S, ∀ a, δ j a ≤ 1 ∧ ∀ i, i ≠ z → Y i j a = X i a + δ j a) :
    ∃ p : Equiv.Perm (Fin n),
      let w := fun i a => if p.symm a ∈ D ∪ S then Y i (p.symm a) a else X i a
      ∀ (a b : Fin n) (π : Equiv.Perm (Fin n)), π z = a →
        ∃ ρ : Equiv.Perm (Fin n), ρ z = b ∧
          (∑ i, if i = z then 0 else w i (π i)) ≤
          (∑ i, if i = z then 0 else w i (ρ i)) + 1 := by
  classical
  let F := fun (u : P n) => W z (table D X Y u)
  obtain ⟨p,hp⟩ := subsidy_placement_order D S hD hDS hd F
    (fun u v h => congrArg (W z) (agree D X Y u v h))
    (donor z D X Y (fun i hi j hj a => (hg i hi j (mem_union_left _ hj) a).2))
  let X₀ := table D X Y p
  let X₁ := table (D ∪ S) X Y p
  let e := fun a => if p.symm a ∈ S then δ (p.symm a) a else 0
  have he (i : Fin n) (hi : i ≠ z) (a : Fin n) : X₁ i a = X₀ i a + e a := by
    by_cases h : p.symm a ∈ S
    · have nd : p.symm a ∉ D := fun h' => disjoint_left.mp hDS h' h
      simp [X₀,X₁,table,e,h,nd,(hs _ h a).2 i hi]
    · simp [X₀,X₁,table,e,h]
  have ht (a : Fin n) : W z X₁ a + e a = F p a + ∑ j, e j := shift z X₀ X₁ e he a
  refine ⟨p,?_⟩
  dsimp only
  intro a b π hπ
  obtain ⟨ρ,hρ,hr⟩ := attains z X₁ b
  refine ⟨ρ,hρ,(upper z X₁ a π hπ).trans ?_⟩
  change W z X₁ a ≤ score z X₁ ρ + 1
  rw [hr]
  by_cases hb : p.symm b ∈ D ∪ S
  · by_cases ha : p.symm a ∈ D ∪ S
    · apply changeOmission
      intro i hi
      simpa only [X₁,table,if_pos ha,if_pos hb] using hy i hi _ hb _ ha b a
    have le := hp _ ha _ hb
    rw [p.apply_symm_apply,p.apply_symm_apply] at le
    have na : p.symm a ∉ S := fun h => ha (mem_union_right _ h)
    have ea : e a = 0 := if_neg na
    by_cases h : p.symm b ∈ D
    · have nb : p.symm b ∉ S := fun h' => disjoint_left.mp hDS h h'
      have eb : e b = 0 := if_neg nb
      rw [if_pos h] at le
      linarith only [ht a,ht b,ea,eb,le]
    · have sb := (mem_union.mp hb).resolve_left h
      have eb : e b ≤ 1 := by simpa only [e,if_pos sb] using (hs _ sb b).1
      rw [if_neg h] at le
      linarith only [ht a,ht b,ea,eb,le]
  · apply changeOmission
    intro i hi
    simp only [X₁,table,if_neg hb]
    split
    · rename_i ha
      exact (hx i hi b a).trans (add_le_add_left (hg i hi _ ha a).1 1)
    · exact hx i hi b a
