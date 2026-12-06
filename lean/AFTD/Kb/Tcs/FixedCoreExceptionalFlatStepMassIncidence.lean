import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# fixed_core_exceptional_flat_step_mass_incidence

Topic: graphs   Node: 60d4e6ed2ea2

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

After a prescribed initial pair, a flat adjacent pair of span observations gives the signed mass of each eligible mandatory-prefix hull, averaged over the fixed-core terminal orders. This holds for signed weights vanishing on terminal sites, as in every positive exceptional layer.
-/

open Finset SimpleGraph SaturatedCutMetric
namespace MandatoryPlateau
noncomputable def hull {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (x : Fin v) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) : ℕ := by
  classical
  let token : Fin (q+1) → Fin v := Fin.lastCases x t
  exact ((univ : Finset (Fin v)).filter fun z => ∃ i k : Fin (q+1),
    i ≤ j ∧ k ≤ j ∧ G.dist (token (p i)) z + G.dist z (token (p k)) =
      G.dist (token (p i)) (token (p k))).card

noncomputable def count {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (hq : 2 ≤ q) (x : Fin v) (j k : Fin (q+1)) (u w z : ℕ) : ℕ := by
  classical
  let firstPair : Fin (q+1) := ⟨1, by omega⟩
  exact ((univ : Finset (Equiv.Perm (Fin (q+1)))).filter fun p =>
    hull G t x p firstPair = u ∧ hull G t x p j = w ∧ hull G t x p k = z).card

variable {v q : ℕ}

noncomputable def drawn (t : Fin q ↪ Fin v) (x : Fin v) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) :=
  (Iic j).image (fun i => (Fin.lastCases x t : Fin (q+1) → Fin v) (p i))
noncomputable def mandatory (t : Fin q ↪ Fin v) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) :=
  (univ.filter (fun i : Fin q => p.symm i.castSucc≤j)).image t

theorem hull_eq (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (x : Fin v) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) :
    hull G t x p j=(tree_metric_hull G (drawn t x p j)).card := by
  apply congrArg Finset.card; ext z
  simp only [mem_filter,mem_univ,true_and,tree_metric_hull_mem,drawn,mem_image,mem_Iic]
  constructor
  · rintro ⟨i,k,hi,hk,dd⟩; exact ⟨_,⟨i,hi,rfl⟩,_,⟨k,hk,rfl⟩,dd⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,_,⟨k,hk,rfl⟩,dd⟩; exact ⟨i,k,hi,hk,dd⟩

private theorem token_cast (t : Fin q ↪ Fin v) (x : Fin v) (y : Fin (q+1)) (i : Fin q)
    (dis : ∀ j,x≠t j) : (Fin.lastCases x t : Fin (q+1) → Fin v) y=t i ↔ y=i.castSucc := by
  refine Fin.lastCases ?_ (fun j => ?_) y
  · simp [dis,Ne.symm (Fin.castSucc_ne_last i)]
  · simp [t.injective.eq_iff]

private theorem absent (t : Fin q ↪ Fin v) (x : Fin v) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1))
    (after_ : j<p.symm (Fin.last q)) : drawn t x p j=mandatory t p j := by
  ext z; simp only [drawn,mandatory,mem_image,mem_Iic,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have ne : p a≠Fin.last q:=fun eq => (not_le_of_gt after_) (by simpa [←eq] using ha)
    obtain ⟨i,hi⟩:=Fin.eq_castSucc_of_ne_last ne
    exact ⟨i,by simpa [hi] using ha,by simp [←hi]⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨p.symm i.castSucc,hi,by simp⟩

theorem unchanged (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (x : Fin v)
    (p : Equiv.Perm (Fin (q+1))) (j k : Fin (q+1)) (step : k.val=j.val+1)
    (hl : ∀ i,G.degree (t i)=1) (dis : ∀ i,x≠t i) :
    hull G t x p k=hull G t x p j ↔ p k=Fin.last q ∧ x∈tree_metric_hull G (mandatory t p j) := by
  classical
  let tok:Fin (q+1) → Fin v:=Fin.lastCases x t
  let A:=drawn t x p j
  have sub : drawn t x p k=insert (tok (p k)) A := by
    ext u; simp only [A,drawn,mem_image,mem_Iic,mem_insert]
    constructor
    · rintro ⟨a,ha,rfl⟩; by_cases ak:a=k
      · exact Or.inl (by rw [ak])
      · exact Or.inr ⟨a,by omega,rfl⟩
    · rintro (rfl|⟨a,ha,rfl⟩)
      · exact ⟨k,le_rfl,rfl⟩
      · exact ⟨a,by omega,rfl⟩
  have an:A.Nonempty:=⟨_,mem_image.mpr ⟨j,mem_Iic.mpr le_rfl,rfl⟩⟩
  have inc:tree_metric_hull G A⊆tree_metric_hull G (insert (tok (p k)) A):=hull_mono G (subset_insert ..)
  have iff_ : hull G t x p k=hull G t x p j ↔ tok (p k)∈tree_metric_hull G A := by
    rw [hull_eq,hull_eq,sub]
    constructor
    · intro h
      have e:=eq_of_subset_of_card_le inc h.le
      exact e ▸ tree_metric_hull_extensive G _ (mem_insert_self ..)
    · intro h
      have less:=tree_metric_hull_le_connected ht (tree_metric_hull_connected ht an) (insert_subset h (tree_metric_hull_extensive G A))
      exact congrArg Finset.card (Subset.antisymm less inc)
  rw [iff_]
  by_cases last:p k=Fin.last q
  · have af : j<p.symm (Fin.last q):=by rw [←last,p.symm_apply_apply]; omega
    simp [tok,A,last,absent t x p j af]
  · obtain ⟨i,hi⟩:=Fin.eq_castSucc_of_ne_last last
    have miss : t i∉A := by
      rintro h; obtain ⟨a,ha,hh⟩:=mem_image.mp h
      have eq:=p.injective (((token_cast t x _ i dis).mp hh).trans hi)
      have le:=mem_Iic.mp ha
      omega
    simp [tok,←hi,Fin.castSucc_ne_last,tree_metric_hull_terminal_iff ht _ (hl i),miss]
end MandatoryPlateau

open Finset SimpleGraph SaturatedCutMetric MandatoryPlateau
namespace PlateauCounts
variable {v q : ℕ}
private theorem absent (t : Fin q ↪ Fin v) (x : Fin v) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1))
    (after_ : j<p.symm (Fin.last q)) : drawn t x p j=mandatory t p j := by
  ext z; simp only [drawn,mandatory,mem_image,mem_Iic,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have ne : p a≠Fin.last q:=fun eq => (not_le_of_gt after_) (by simpa [←eq] using ha)
    obtain ⟨i,hi⟩:=Fin.eq_castSucc_of_ne_last ne
    exact ⟨i,by simpa [hi] using ha,by simp [←hi]⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨p.symm i.castSucc,hi,by simp⟩


noncomputable def seed (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) :=
  tree_metric_hull G (mandatory t p j)

noncomputable def eligible (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (hq : 2≤q) (j k : Fin (q+1)) (u w : ℕ) :=
  univ.filter (fun p : Equiv.Perm (Fin (q+1)) => p k=Fin.last q ∧
    (seed G t p ⟨1,by omega⟩).card=u ∧ (seed G t p j).card=w)
end PlateauCounts

open Finset SimpleGraph SaturatedCutMetric MandatoryPlateau PlateauCounts in
theorem fixed_core_exceptional_flat_step_mass_incidence {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hl : ∀ i,G.degree (t i)=1) (hq : 2≤q) (j k : Fin (q+1)) (pos : 1≤j.val) (step : k.val=j.val+1)
    (a : Fin v → ℚ) (tips : ∀ i,a (t i)=0) (u w : ℕ) :
    (∑ x,a x*(MandatoryPlateau.count G t hq x j k u w w : ℚ))=
      ∑ p∈PlateauCounts.eligible G t hq j k u w,∑ x∈PlateauCounts.seed G t p j,a x := by
  classical
  let f:Fin (q+1):=⟨1,by omega⟩
  let E:=eligible G t hq j k u w
  have term_ (x : Fin v) (p : Equiv.Perm (Fin (q+1))) :
      (if hull G t x p f=u ∧ hull G t x p j=w ∧ hull G t x p k=w then a x else 0)=
      (if p∈E ∧ x∈seed G t p j then a x else 0) := by
    by_cases ne:a x=0
    · simp [ne]
    have dis (i : Fin q) : x≠t i:=fun eq => ne (eq ▸ tips i)
    have flat:=unchanged G ht t x p j k step hl dis
    have iff_ : (hull G t x p f=u ∧ hull G t x p j=w ∧ hull G t x p k=w) ↔ p∈E ∧ x∈seed G t p j := by
      have replace (last:p k=Fin.last q) (h : Fin (q+1)) (hh:h.val≤j.val) : hull G t x p h=(seed G t p h).card := by
        have af : h<p.symm (Fin.last q):=by rw [←last,p.symm_apply_apply]; omega
        rw [hull_eq,PlateauCounts.absent t x p h af]; rfl
      have ff : f.val≤j.val:=pos
      constructor
      · rintro ⟨a1,a2,a3⟩
        obtain ⟨last,inside⟩:=flat.mp (a3.trans a2.symm)
        exact ⟨mem_filter.mpr ⟨mem_univ _,last,(replace last f ff).symm.trans a1,(replace last j le_rfl).symm.trans a2⟩,inside⟩
      · rintro ⟨he,inside⟩
        obtain ⟨last,h1,hj⟩:= (mem_filter.mp he).2
        have b2:=(replace last j le_rfl).trans hj
        exact ⟨(replace last f ff).trans h1,b2,(flat.mpr ⟨last,inside⟩).trans b2⟩
    simp only [iff_]
  unfold MandatoryPlateau.count
  change (∑ x,a x*((univ.filter (fun p : Equiv.Perm (Fin (q+1)) => hull G t x p f=u ∧ hull G t x p j=w ∧ hull G t x p k=w)).card:ℚ))=_
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,mul_ite,mul_one,mul_zero]
  simp_rw [term_]
  rw [sum_comm]
  change _=∑ p∈E,∑ x∈seed G t p j,a x
  calc _ = ∑ p,if p∈E then ∑ x∈seed G t p j,a x else 0 := by
          apply sum_congr rfl; intro p _; by_cases h:p∈E
          · simp only [h,true_and,if_true,←sum_filter,filter_mem_eq_inter,univ_inter]
          · simp [h]
       _=_ := by rw [←sum_filter,filter_mem_eq_inter,univ_inter]
