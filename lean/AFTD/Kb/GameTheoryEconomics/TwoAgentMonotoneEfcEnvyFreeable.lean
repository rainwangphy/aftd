import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.TwoAgentEnvyFreeableIff

/-!
# two_agent_monotone_efc_envy_freeable

Topic: fair_division   Node: f2f6eceffb74

Provenance: formalization of a published result. Source: Consequence of Consensus Halving for Sets of Items, Theorem A.2 (journal appendix, arXiv:2007.06754), and arXiv:2610.14994, Theorem 2.1. We prove the two-agent Exact1 partition by maximizing an intersection and choose the orientation of higher welfare. Experiments 81871 and 81932.

For every natural number m and two monotone real valuations on subsets of m goods that vanish on the empty set, some complete allocation is both envy-free up to one good and envy-freeable.
-/

namespace EfcPair
open Finset
variable {m : ℕ} {v w : Finset (Fin m) → ℝ}
  {I J P Q : Finset (Fin m)}

def ok (v : Finset (Fin m) → ℝ) (P : Finset (Fin m)) :=
  ∃ D : Finset (Fin m), D.card ≤ 1 ∧ v (Pᶜ \ D) ≤ v P

def balanced (v : Finset (Fin m) → ℝ) (P : Finset (Fin m)) := ok v P ∧ ok v Pᶜ

theorem mono (h : is_monotone_valuation v) (p : ok v P) (s : P ⊆ Q) : ok v Q := by
  obtain ⟨D,c,u⟩ := p
  exact ⟨D,c,(h.2 _ _ (sdiff_subset_sdiff (compl_subset_compl.mpr s)
    (Subset.refl D))).trans (u.trans (h.2 _ _ s))⟩

theorem cross (p : ¬ ok v P) (q : ¬ ok v Qᶜ) {D : Finset (Fin m)}
    (c : D.card ≤ 1) (s : Q ⊆ P ∪ D) (h : is_monotone_valuation v) : False := by
  have x : v P < v (Pᶜ \ D) := lt_of_not_ge fun e => p ⟨D,c,e⟩
  have y : v Qᶜ < v (Q \ D) := lt_of_not_ge fun e => q ⟨D,c,by simpa using e⟩
  have a : Q \ D ⊆ P := by
    intro g u
    exact (mem_union.mp (s (mem_sdiff.mp u).1)).resolve_right (mem_sdiff.mp u).2
  have b : Pᶜ \ D ⊆ Qᶜ := by
    intro g u
    exact mem_compl.mpr fun t => (mem_compl.mp (mem_sdiff.mp u).1)
      (a (mem_sdiff.mpr ⟨t,(mem_sdiff.mp u).2⟩))
  exact (not_lt_of_ge (h.2 _ _ a)) ((x.trans_le (h.2 _ _ b)).trans y)

theorem exists_balanced (h : is_monotone_valuation v) : ∃ S, balanced v S := by
  classical
  have all : ok v univ := ⟨∅,by simp,by simpa using h.2 ∅ _ (empty_subset univ)⟩
  obtain ⟨P,p,t⟩ := exists_min_image (univ.filter (ok v)) card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,all⟩⟩
  refine ⟨P,(mem_filter.mp p).2,?_⟩
  by_cases z : P = ∅
  · simpa [z] using all
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr z
  have f : ¬ ok v (P.erase x) := fun e =>
    (not_le_of_gt (card_erase_lt_of_mem hx)) (t _ (mem_filter.mpr ⟨mem_univ _,e⟩))
  by_contra bad
  exact cross f bad (D := {x}) (by simp)
    (by rw [union_comm,singleton_union,insert_erase hx]) h

theorem step (h : is_monotone_valuation v)
    (p : balanced v P) (ip : I ⊆ P) (ij : I ⊆ J)
    (b : ¬ ok v J ∨ J = I)
    (maximal : ∀ x ∉ J, ok v (insert x J)) :
    ∃ X D : Finset (Fin m), balanced v X ∧ J ⊆ X ∧ X ⊆ J ∪ D ∧ D.card ≤ 1 ∧
      (X = P ∨ I.card < (P ∩ X).card) := by
  by_cases s : P ⊆ J
  · have e : J = I := b.resolve_left fun n => n (mono h p.1 s)
    have eq := Subset.antisymm s (show J ⊆ P by rwa [e])
    subst P
    exact ⟨J,∅,p,Subset.refl _,subset_union_left,by simp,Or.inl rfl⟩
  obtain ⟨x,xp,xj⟩ := not_subset.mp s
  refine ⟨insert x J,{x},⟨maximal x xj,?_⟩,subset_insert _ _,?_,by simp,Or.inr ?_⟩
  · rcases b with n|e
    · by_contra bad
      exact cross n bad (D := {x}) (by simp) (by simp) h
    apply mono h p.2
    exact compl_subset_compl.mpr (insert_subset_iff.mpr ⟨xp,by rwa [e]⟩)
  · simp
  have t : insert x I ⊆ P ∩ insert x J :=
    subset_inter (insert_subset_iff.mpr ⟨xp,ip⟩) (insert_subset_insert x ij)
  exact lt_of_lt_of_le (card_lt_card (ssubset_insert (fun a => xj (ij a)))) (card_le_card t)
end EfcPair
namespace EfcPair
open Finset
variable {m : ℕ} {v w : Finset (Fin m) → ℝ} {P : Finset (Fin m)}

theorem exact_one (h : is_monotone_valuation v) (k : is_monotone_valuation w) :
    ∃ P, balanced v P ∧ balanced w P := by
  classical
  by_contra bad
  have side (S : Finset (Fin m)) (b : balanced v S) : ¬ ok w S ∨ ¬ ok w Sᶜ :=
    or_iff_not_imp_left.mpr fun a d => bad ⟨S,b,not_not.mp a,d⟩
  have start : ∃ S, balanced v S ∧ ¬ ok w S := by
    obtain ⟨S,s⟩ := exists_balanced h
    rcases side S s with f|f
    · exact ⟨S,s,f⟩
    exact ⟨Sᶜ,⟨s.2,by simpa using s.1⟩,f⟩
  obtain ⟨S,s,f⟩ := start
  let F (t : Finset (Fin m) × Finset (Fin m)) :=
    balanced v t.1 ∧ ¬ ok w t.1 ∧ balanced v t.2 ∧ ¬ ok w t.2ᶜ
  obtain ⟨⟨P,Q⟩,m0,mx⟩ := exists_max_image (univ.filter F) (fun t => (t.1 ∩ t.2).card)
    ⟨(S,Sᶜ),mem_filter.mpr ⟨mem_univ _,s,f,⟨s.2,by simpa using s.1⟩,by simpa using f⟩⟩
  obtain ⟨p,a,q,b⟩ := (mem_filter.mp m0).2
  let I := P ∩ Q
  let U := univ.filter (fun J : Finset (Fin m) => I ⊆ J ∧ (¬ ok v J ∨ J = I))
  obtain ⟨J,j,n⟩ := exists_max_image U card
    ⟨I,mem_filter.mpr ⟨mem_univ _,Subset.refl _,.inr rfl⟩⟩
  obtain ⟨ij,t⟩ := (mem_filter.mp j).2
  have high (x) (xj : x ∉ J) : ok v (insert x J) := by
    by_contra u
    exact (not_le_of_gt (card_lt_card (ssubset_insert xj)))
      (n _ (mem_filter.mpr ⟨mem_univ _,ij.trans (subset_insert _ _),.inl u⟩))
  obtain ⟨X,_,u,jx,_,_,rx⟩ := step h p inter_subset_left ij t high
  obtain ⟨Y,D,z,_,yd,c,ry⟩ := step h q inter_subset_right ij t high
  have x : ¬ ok w X := by
    rcases rx with rfl | l
    · exact a
    exact (side X u).resolve_right fun e =>
      l.not_ge (mx (P,X) (mem_filter.mpr ⟨mem_univ _,p,a,u,e⟩))
  have y : ¬ ok w Yᶜ := by
    rcases ry with rfl|l
    · exact b
    rw [inter_comm Q Y] at l
    exact (side Y z).resolve_left fun e =>
      l.not_ge (mx (Y,Q) (mem_filter.mpr ⟨mem_univ _,z,e,q,b⟩))
  exact cross x y c (yd.trans (union_subset_union jx (Subset.refl D))) k

theorem cover (u : ok v P) (A : Fin m → Fin 2) (i j : Fin 2)
    (a : allocation_bundle A i = P) (b : allocation_bundle A j = Pᶜ) :
    ∃ R : Finset (Fin m), R ⊆ allocation_bundle A j ∧ R.card ≤ 1 ∧
      v (allocation_bundle A j \ R) ≤ v (allocation_bundle A i) := by
  obtain ⟨D,c,e⟩ := u
  rw [a,b]
  refine ⟨Pᶜ ∩ D,inter_subset_left,(card_le_card inter_subset_right).trans c,?_⟩
  have s : Pᶜ \ (Pᶜ ∩ D) = Pᶜ \ D := by ext; simp
  rwa [s]
end EfcPair

open EfcPair Finset

theorem two_agent_monotone_efc_envy_freeable (m : ℕ) (v : Fin 2 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) :
    ∃ A : Fin m → Fin 2, allocation_is_efc 1 v A ∧ allocation_is_envy_freeable v A := by
  obtain ⟨S,u,w⟩ := exact_one (hv 0).2 (hv 1).2
  have finish (P : Finset (Fin m)) (p : ok (v 0) P) (q : ok (v 1) Pᶜ)
      (h : 0 ≤ (v 0 P - v 0 Pᶜ) + (v 1 Pᶜ - v 1 P)) :
      ∃ A : Fin m → Fin 2, allocation_is_efc 1 v A ∧ allocation_is_envy_freeable v A := by
    let A : Fin m → Fin 2 := fun g => if g ∈ P then 0 else 1
    have a : allocation_bundle A 0 = P := by ext; simp [allocation_bundle,A]
    have b : allocation_bundle A 1 = Pᶜ := by ext; simp [allocation_bundle,A]
    refine ⟨A,?_,(two_agent_envy_freeable_iff v A).mpr (by rwa [a,b])⟩
    intro i j
    by_cases e : i = j
    · subst j; exact ⟨∅,empty_subset _,by simp,by simp⟩
    fin_cases i <;> fin_cases j
    · exact (e rfl).elim
    · exact cover p A 0 1 a b
    · exact cover q A 1 0 b (by simpa using a)
    · exact (e rfl).elim
  by_cases d : 0 ≤ (v 0 S - v 0 Sᶜ) + (v 1 Sᶜ - v 1 S)
  · exact finish S u.1 w.2 d
  exact finish Sᶜ u.2 (by simpa using w.1) (by rw [compl_compl]; linarith)
