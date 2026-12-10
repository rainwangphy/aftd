import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_permanent_ascent_witness_transfer

Topic: combinatorics   Node: 727ba6f4a35e

Provenance: helper lemma. OP-2872, arXiv:2612.03291v1 §§3 and 7, AFTD permanent-ascent transfer argument. Experiments 57023, 57031.

Suppose a finite sign walk has an edge from height h to h+1 with all earlier vertices at most h and all later vertices at least h+1. The number of later rises with a witness at or before this edge equals the number of values common to two finite sets. The first set consists of the cumulative height deficits below h from an earlier visit to h up to the edge. The second consists of one plus the cumulative height above h from the edge to a later rising departure at h+1.
-/

namespace RecamanPermanentAscent
def reading {N : Nat} (u A : Fin (N+1) → Int) (c : Fin N) (z : Fin (N+1)) : Int :=
  A z-(z.val:Int)*u c.castSucc - (A c.castSucc-(c.val:Int)*u c.castSucc)

theorem crosses {N : Nat} (u A : Fin (N+1) → Int) (c : Fin N)
    (hA : ∀ i : Fin N, A i.succ=A i.castSucc+u i.castSucc)
    (left : ∀ i ≤ c.castSucc, u i ≤ u c.castSucc)
    (right : ∀ i, c.succ ≤ i → u c.castSucc+1 ≤ u i)
    (s : Fin (N+1)) (t : Fin N) (hs : s ≤ c.castSucc) (ht : c<t) :
    finite_walk_witness u s t ↔ u s=u c.castSucc ∧ u t.castSucc=u c.castSucc+1 ∧
      reading u A c s=reading u A c t.castSucc+1 := by
  have after : c.succ ≤ t.castSucc := ht
  have before : s<t.castSucc := lt_of_le_of_lt hs ht
  have l:=left s hs
  have r:=right t.castSucc after
  rw [recaman_witness_of_cumulative_areas u A hA]
  constructor
  · rintro ⟨_,h,a⟩
    have base : u s=u c.castSucc := by omega
    refine ⟨base,by omega,?_⟩
    rw [base,sub_mul] at a
    unfold reading
    change A s-↑s.val*u c.castSucc-_=A t.castSucc-↑t.val*u c.castSucc-_+1
    linarith
  · rintro ⟨base,h,a⟩
    refine ⟨before,by omega,?_⟩
    rw [base,sub_mul]; unfold reading at a
    change A s-↑s.val*u c.castSucc-_=A t.castSucc-↑t.val*u c.castSucc-_+1 at a
    linarith

theorem gain {N : Nat} (u A : Fin (N+1) → Int) (c : Fin N)
    (hA : ∀ i : Fin N, A i.succ=A i.castSucc+u i.castSucc)
    (right : ∀ i, c.succ ≤ i → u c.castSucc+1 ≤ u i) (s t : Fin (N+1))
    (cs : c.succ ≤ s) (st : s ≤ t) :
    reading u A c s+((t.val:Int)-(s.val:Int)) ≤ reading u A c t := by
  revert st
  induction t using Fin.induction with
  | zero =>
    intro le
    have eq : s=0 := le_antisymm le (Fin.zero_le s)
    subst s; simp
  | succ j ih =>
    intro le
    by_cases eq : s=j.succ
    · subst s; simp
    have sl : s ≤ j.castSucc := by
      have x : s.val ≤ j.val+1 := le
      have y : s.val ≠ j.val+1 := fun h => eq (Fin.ext h)
      change s.val ≤ j.val; omega
    have prior:=ih sl
    have inc:=right _ (cs.trans sl)
    unfold reading at prior ⊢
    rw [hA]
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_succ,add_mul,one_mul] at prior ⊢
    linarith

noncomputable section
open Classical
def stock {N : Nat} (u A : Fin (N+1) → Int) (c : Fin N) : Finset Int :=
  (Finset.univ.filter (fun s : Fin (N+1) => s ≤ c.castSucc ∧ u s=u c.castSucc)).image (reading u A c)
def demand {N : Nat} (u A : Fin (N+1) → Int) (c : Fin N) : Finset Int :=
  (Finset.univ.filter (fun t : Fin N => c<t ∧ u t.castSucc=u c.castSucc+1 ∧
    u t.succ=u t.castSucc+1)).image (fun t => reading u A c t.castSucc+1)
def imported {N : Nat} (u : Fin (N+1) → Int) (c : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun t => c<t ∧ u t.succ=u t.castSucc+1 ∧
    ∃ s ≤ c.castSucc, finite_walk_witness u s t)
end
end RecamanPermanentAscent

theorem recaman_permanent_ascent_witness_transfer {N : Nat} (u A : Fin (N+1) → Int) (c : Fin N)
    (hu : finite_walk N u) (hA : ∀ i : Fin N, A i.succ=A i.castSucc+u i.castSucc)
    (left : ∀ i ≤ c.castSucc, u i ≤ u c.castSucc)
    (right : ∀ i, c.succ ≤ i → u c.castSucc+1 ≤ u i) :
    (RecamanPermanentAscent.imported u c).card =
    (RecamanPermanentAscent.stock u A c ∩ RecamanPermanentAscent.demand u A c).card := by
  classical
  let f (t : Fin N) := RecamanPermanentAscent.reading u A c t.castSucc+1
  have eq : (RecamanPermanentAscent.imported u c).image f =
      RecamanPermanentAscent.stock u A c ∩ RecamanPermanentAscent.demand u A c := by
    ext a
    constructor
    · intro ha
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨ct,up,s,sc,w⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨sh,th,e⟩ := (RecamanPermanentAscent.crosses u A c hA left right s t sc ct).mp w
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sc,sh⟩,e⟩,
        Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ct,th,up⟩,rfl⟩⟩
    · intro ha
      obtain ⟨ss,tt⟩:=Finset.mem_inter.mp ha
      obtain ⟨s,hs,sh⟩:=Finset.mem_image.mp ss
      obtain ⟨t,ht,th⟩:=Finset.mem_image.mp tt
      obtain ⟨sc,sl⟩:=(Finset.mem_filter.mp hs).2
      obtain ⟨ct,tl,up⟩:=(Finset.mem_filter.mp ht).2
      have w := (RecamanPermanentAscent.crosses u A c hA left right s t sc ct).mpr ⟨sl,tl,sh.trans th.symm⟩
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ct,up,s,sc,w⟩,th⟩
  have inc (i j : Fin N) (ci : c < i) (ij : i<j) : f i<f j := by
    have g:=RecamanPermanentAscent.gain u A c hA right i.castSucc j.castSucc ci ij.le
    have v : i.val<j.val := ij
    simp only [Fin.val_castSucc] at g
    dsimp [f]; omega
  rw [← eq,Finset.card_image_of_injOn]
  intro i hi j hj same
  have ci: c < i := (Finset.mem_filter.mp hi).2.1
  have cj: c < j := (Finset.mem_filter.mp hj).2.1
  rcases lt_trichotomy i j with l|e|r
  · exact False.elim ((ne_of_lt (inc _ _ ci l)) same)
  · exact e
  · exact False.elim ((ne_of_lt (inc _ _ cj r)) same.symm)
