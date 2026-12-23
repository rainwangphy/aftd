import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientation
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_pair_orientation_necessary

Topic: fair_division   Node: b7866fa81eda

Provenance: helper lemma. Two-agent extension criterion towards subadditive_half_mms (OP-4106, arXiv:2612.31277 §4) using orientations without transitive triangles. Compare https://math.stackexchange.com/questions/4557313 for the graph condition.

Given a family F of occupied sets of goods, consider two new agents with three pairwise disjoint classes each and monotone self-dual rules in those classes. If no member of F leaves room for two mutually disjoint wins for the new agents, then F admits the relation mms_pair_orientation.
-/

namespace MmsOrientation

def majority (F : Fin 3 → Prop) : Prop :=
  (F 0 ∧ F 1) ∨ (F 1 ∧ F 2) ∨ (F 2 ∧ F 0)

theorem both {F G : Fin 3 → Prop} (h : majority F) (k : majority G) :
    ∃ i, F i ∧ G i := by
  suffices (F 0 ∧ G 0) ∨ (F 1 ∧ G 1) ∨ (F 2 ∧ G 2) by
    rcases this with t|t|t
    · exact ⟨0,t⟩
    · exact ⟨1,t⟩
    · exact ⟨2,t⟩
  unfold majority at *
  tauto

theorem two {F : Fin 3 → Prop} (h : majority F) : ∃ i j, i ≠ j ∧ F i ∧ F j := by
  rcases h with t|t|t
  · exact ⟨0,1,by decide,t⟩
  · exact ⟨1,2,by decide,t⟩
  · exact ⟨2,0,by decide,t⟩

theorem opposite {F : Fin 3 → Prop} (h : ¬ majority F) :
    majority (fun i => ¬ F i) := by
  unfold majority at *
  tauto

theorem across {F G : Fin 3 → Prop} (h : majority F) (k : majority G) :
    ∃ i j, i ≠ j ∧ F i ∧ G j := by
  obtain ⟨i,_,_,hi,_⟩ := two h
  obtain ⟨j,l,hjl,hj,hl⟩ := two k
  by_cases e : i = j
  · exact ⟨i,l,e ▸ hjl,hi,hl⟩
  · exact ⟨i,j,e,hi,hj⟩

theorem intersect {α : Type} [DecidableEq α] {C : Finset α} {W : Finset α → Prop}
    (h : mms_self_dual C W) {S T : Finset α} (hw : W S) (hv : W T)
    (hd : ∀ z ∈ C, z ∈ S → z ∈ T → False) : False := by
  apply (h.2 S).mp hw
  exact h.1 (C ∩ T) _ (fun z hz => by
    obtain ⟨hc,ht⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_sdiff.mpr ⟨hc,fun hs => hd z hc hs ht⟩)
    ((mms_self_dual_local h T).mpr hv)

end MmsOrientation

theorem mms_pair_orientation_necessary {α : Type} [DecidableEq α]
    {F : Finset α → Prop} {D E : Fin 3 → Finset α}
    {W V : Fin 3 → Finset α → Prop}
    (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (he : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hw : ∀ i, mms_self_dual (D i) (W i)) (hv : ∀ j, mms_self_dual (E j) (V j))
    (fail : ∀ P, F P → ∀ i j X Y, Disjoint P X → Disjoint P Y →
      Disjoint X Y → W i X → V j Y → False) : mms_pair_orientation F := by
  classical
  let A := fun (P Q : Finset α) (j i : Fin 3) => W i (P ∪ (Q ∩ E j))
  let B := fun P Q j => MmsOrientation.majority (A P Q j)
  let H := fun P Q => MmsOrientation.majority (B P Q)
  have aux (P Q) (hp : F P) (i j) (h : ¬ A P Q j i) :
      V j (P ∪ (D i \ Q)) := by
    by_contra no
    let X := D i \ (P ∪ (Q ∩ E j))
    let Y := E j \ (P ∪ (D i \ Q))
    have wx : W i X := Classical.byContradiction fun n => h (((hw i).2 _).mpr n)
    have vy : V j Y := Classical.byContradiction fun n => no (((hv j).2 _).mpr n)
    refine fail P hp i j X Y ?_ ?_ ?_ wx vy
    · exact Disjoint.mono_left Finset.subset_union_left Finset.disjoint_sdiff
    · exact Disjoint.mono_left Finset.subset_union_left Finset.disjoint_sdiff
    · apply Finset.disjoint_left.mpr
      intro z hx hy
      obtain ⟨hD,nx⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hE,ny⟩ := Finset.mem_sdiff.mp hy
      exact ny (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨hD,fun hq => nx (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq,hE⟩))⟩))
  refine ⟨H,?_,?_⟩
  · intro P Q hp hq dpq
    by_contra hn
    have no := not_or.mp hn
    obtain ⟨j,cp,cq⟩ := MmsOrientation.both
      (MmsOrientation.opposite no.1) (MmsOrientation.opposite no.2)
    obtain ⟨i,k,ne,ni,nk⟩ := MmsOrientation.across
      (MmsOrientation.opposite cp) (MmsOrientation.opposite cq)
    apply MmsOrientation.intersect (hv j) (aux P Q hp i j ni) (aux Q P hq k j nk)
    intro z _ x y
    rcases Finset.mem_union.mp x with x|x <;> rcases Finset.mem_union.mp y with y|y
    · exact Finset.disjoint_left.mp dpq x y
    · exact (Finset.mem_sdiff.mp y).2 x
    · exact (Finset.mem_sdiff.mp x).2 y
    · exact Finset.disjoint_left.mp (hd ne) (Finset.mem_sdiff.mp x).1 (Finset.mem_sdiff.mp y).1
  · intro P Q T _ _ _ dpt dqt pt qt dpq
    obtain ⟨j,k,ne,bj,bk⟩ := MmsOrientation.across pt qt
    obtain ⟨i,wi,vi⟩ := MmsOrientation.both bj bk
    apply MmsOrientation.intersect (hw i) wi vi
    intro z _ x y
    rcases Finset.mem_union.mp x with x|x <;> rcases Finset.mem_union.mp y with y|y
    · exact Finset.disjoint_left.mp dpq x y
    · exact Finset.disjoint_left.mp dpt x (Finset.mem_inter.mp y).1
    · exact Finset.disjoint_left.mp dqt y (Finset.mem_inter.mp x).1
    · exact Finset.disjoint_left.mp (he ne) (Finset.mem_inter.mp x).2 (Finset.mem_inter.mp y).2
