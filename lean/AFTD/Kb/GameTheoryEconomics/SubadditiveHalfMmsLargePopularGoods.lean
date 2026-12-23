import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsLargeFewConflicts
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeInterested
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_mms_large_popular_goods

Topic: fair_division   Node: a957ed3d92aa

Provenance: original. Related work: OP-4106, subadditive_half_mms campaign, session 3. Derived here from protected losses and forbidden pairs. Compare arXiv:2612.31277 §4 on the unrestricted half question and arXiv:2506.20317 Theorem 11 on goods of interest to at most two agents. Example of the incidence conditions in experiment 75609.

For every n at least 100000, consider n agents with real valuations on the subsets of m indivisible goods, all zero on the empty set, monotone and subadditive. A good interests an agent if its singleton value is strictly positive. Let D be a set of goods such that every good outside D interests at most three agents. Any two distinct agents are jointly interested in at most ten goods of D. The number of triples consisting of a good in D and an ordered pair of distinct agents both interested in that good is at most n squared divided by 100000. Then a complete allocation exists giving each agent at least half of their n-way maximin share.
-/

theorem subadditive_half_mms_large_popular_goods {m : ℕ} (n : ℕ) (hn : 100000 ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (D : Finset (Fin m))
    (popular : ∀ z, z ∉ D → (Finset.univ.filter fun i => 0 < v i {z}).card ≤ 3)
    (localBound : ∀ i j, i ≠ j →
      (D.filter fun z => 0 < v i {z} ∧ 0 < v j {z}).card ≤ 10)
    (totalBound : 100000*(Finset.univ.filter fun t : Fin m × Fin n × Fin n =>
      t.1 ∈ D ∧ t.2.1 ≠ t.2.2 ∧ 0 < v t.2.1 {t.1} ∧ 0 < v t.2.2 {t.1}).card ≤ n*n) :
    ∃ σ : Fin m → Fin n, ∀ i,
      (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have best (i : Fin n) : ∃ P : Fin m → Fin n, ∀ j,
      maximin_share (v i) n ≤ v i (bundle_of P j) := by
    obtain ⟨P,hP⟩ := exists_eq_ciSup_of_finite
      (f := fun Q : Fin m → Fin n => ⨅ j, v i (bundle_of Q j))
    refine ⟨P,fun j => ?_⟩
    unfold maximin_share
    rw [← hP]
    exact ciInf_le (Finite.bddBelow_range _) j
  choose P hp using best
  have zero (i : Fin n) (S : Finset (Fin m)) (h : ∀ z ∈ S, ¬ 0 < v i {z}) : v i S ≤ 0 := by
    induction S using Finset.induction_on with
    | empty => exact (hv i).1.le
    | @insert z S _ ih =>
      have t := (hv i).2.2 {z} S
      rw [Finset.singleton_union] at t
      exact t.trans (add_nonpos (le_of_not_gt (h z (Finset.mem_insert_self _ _)))
        (ih (fun u q => h u (Finset.mem_insert_of_mem q))))
  have trim (i : Fin n) (S : Finset (Fin m)) : v i S ≤ v i (S.filter fun z => 0 < v i {z}) := by
    have t := (hv i).2.2 (S.filter fun z => 0 < v i {z}) (S.filter fun z => ¬ 0 < v i {z})
    rw [Finset.filter_union_filter_not_eq] at t
    exact t.trans (add_le_of_nonpos_right (zero i _ (fun z h => (Finset.mem_filter.mp h).2)))
  let C (l : Fin n × Fin n) := (bundle_of (P l.1) l.2).filter fun z => 0 < v l.1 {z}
  have sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))) := by
    intro i j k ne
    apply Finset.disjoint_left.mpr
    intro z h g
    have a : P i z = j := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have b : P i z = k := (Finset.mem_filter.mp (Finset.mem_filter.mp g).1).2
    exact ne (a.symm.trans b)
  let E (i j) := D.filter fun z => 0 < v i {z} ∧ 0 < v j {z}
  let R (i j a) := ((E i j).filter fun z => P i z = a).image (P j)
  have rel (i j a b) : b ∈ R i j a ↔
      ∃ z ∈ D, 0 < v i {z} ∧ 0 < v j {z} ∧ P i z = a ∧ P j z = b := by
    simp only [R,E,Finset.mem_image,Finset.mem_filter,and_assoc]
  have sym (i j) (_ : i ≠ j) (a b) (h : b ∈ R i j a) : a ∈ R j i b := by
    obtain ⟨z,hz,x,y,r,s⟩ := (rel _ _ _ _).mp h
    exact (rel _ _ _ _).mpr ⟨z,hz,y,x,s,r⟩
  have small (i j) (ne : i ≠ j) (a) : (R i j a).card ≤ 10 :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (localBound i j ne))
  apply subadditive_half_mms_large_few_conflicts n hn v hv C sep
    (fun l => (hp _ _).trans (trim _ _)) R sym small
  · let map (t : Fin m × Fin n × Fin n) :=
      ((t.2.1,P t.2.1 t.1),(t.2.2,P t.2.2 t.1))
    let T := Finset.univ.filter fun t : Fin m × Fin n × Fin n =>
      t.1 ∈ D ∧ t.2.1 ≠ t.2.2 ∧ 0 < v t.2.1 {t.1} ∧ 0 < v t.2.2 {t.1}
    refine le_trans (Nat.mul_le_mul_left _ ((Finset.card_le_card (t := T.image map) ?_).trans
      Finset.card_image_le)) totalBound
    rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ h
    obtain ⟨ne,r⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨z,hz,x,y,e,g⟩ := (rel i j a b).mp r
    exact Finset.mem_image.mpr ⟨(z,i,j),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hz,ne,x,y⟩,by simp [map,e,g]⟩
  intro z
  by_cases hz : z ∈ D
  · refine ⟨∅,by simp,?_⟩
    intro i a j b ne hi hj no
    exact False.elim (no ((rel i j a b).mpr ⟨z,hz,(Finset.mem_filter.mp hi).2,
      (Finset.mem_filter.mp hj).2,(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩))
  let U := Finset.univ.filter fun i => 0 < v i {z}
  refine ⟨U.image (fun i => (i,P i z)),Finset.card_image_le.trans (popular z hz),?_⟩
  intro i a j b ne hi hj no
  have e : P i z = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,by simp [e]⟩
