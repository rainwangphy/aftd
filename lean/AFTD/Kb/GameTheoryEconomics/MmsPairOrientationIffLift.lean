import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientationNecessary
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingExtension
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientation

/-!
# mms_pair_orientation_iff_lift

Topic: fair_division   Node: b92805dd33be

Provenance: helper lemma. Two-agent extension criterion towards subadditive_half_mms (OP-4106, arXiv:2612.31277 §4) using orientations without transitive triangles. Compare https://math.stackexchange.com/questions/4557313 for the graph condition.

For a family F of occupied subsets of a finite nonempty ground set and any n at least three, mms_pair_orientation F is equivalent to the following obstruction on an expanded ground set. Make a copy of each good for every cell of an n by n grid, and replace each occupied subset by all copies of its elements. There exist monotone self-dual rules on each row for one new agent and on each column for another, such that no expanded occupied set leaves disjoint winning bundles for those agents.
-/

namespace MmsOrientation

theorem build {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    {F : Finset α → Prop} (H : Finset α → Finset α → Prop)
    (h : ∀ P Q, F P → F Q → Disjoint P Q → H P Q ∨ H Q P)
    (g : β → α) (C : Finset β) (hc : C.Nonempty)
    (full : ∀ a, ∃ z ∈ C, g z = a) :
    ∃ W, mms_self_dual C W ∧
      ∀ P, F P → ∀ X, (∀ z ∈ X, g z ∉ P) → W X →
        ∀ r : α → β, (∀ a, g (r a) = a) → (∀ a, r a ∈ C) →
          ∃ Q, F Q ∧ Disjoint Q P ∧ H Q P ∧ ∀ z ∈ Q, r z ∈ X := by
  classical
  let seed := fun S : Finset β => S ⊆ C ∧ ∃ P, F P ∧
    (∀ z ∈ C, g z ∈ P → z ∈ S) ∧
    ∀ Q, F Q → Disjoint Q P → H Q P → ∃ z ∈ S, g z ∈ Q
  have cross (S T) (hs : seed S) (ht : seed T) : ¬ Disjoint S T := by
    obtain ⟨s,P,hp,hS,kS⟩ := hs
    obtain ⟨t,Q,hq,hT,kT⟩ := ht
    intro d
    by_cases e : Disjoint P Q
    · rcases h P Q hp hq e with p|q
      · obtain ⟨z,hz,hm⟩ := kT P hp e p
        exact Finset.disjoint_left.mp d (hS _ (t hz) hm) hz
      · obtain ⟨z,hz,hm⟩ := kS Q hq e.symm q
        exact Finset.disjoint_left.mp d hz (hT _ (s hz) hm)
    · obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp e
      obtain ⟨z,hz,he⟩ := full a
      exact Finset.disjoint_left.mp d (hS z hz (by rwa [he])) (hT z hz (by rwa [he]))
  obtain ⟨W,hW,hw⟩ := mms_intersecting_extension hc seed (fun _ hs => hs.1) cross
  refine ⟨W,hW,?_⟩
  intro P hp X hX wX r hr hC
  by_contra! no
  apply (hW.2 X).mp wX
  apply hw
  refine ⟨Finset.sdiff_subset,P,hp,?_,?_⟩
  · intro z hz he
    exact Finset.mem_sdiff.mpr ⟨hz,fun hx => hX z hx he⟩
  · intro Q hq hd hh
    obtain ⟨z,hz,hz'⟩ := no Q hq hd hh
    exact ⟨r z,Finset.mem_sdiff.mpr ⟨hC z,hz'⟩,by rwa [hr]⟩

end MmsOrientation

theorem mms_pair_orientation_iff_lift {α : Type} [Nonempty α] [Fintype α]
    [DecidableEq α] {n : ℕ} (hn : 3 ≤ n) (F : Finset α → Prop) :
    mms_pair_orientation F ↔
      ∃ (W V : Fin n → Finset (α × Fin n × Fin n) → Prop),
        (∀ i, mms_self_dual (Finset.univ.filter fun z : α × Fin n × Fin n => z.2.1 = i) (W i)) ∧
        (∀ j, mms_self_dual (Finset.univ.filter fun z : α × Fin n × Fin n => z.2.2 = j) (V j)) ∧
        ∀ P, F P → ∀ i j (X Y : Finset (α × Fin n × Fin n)), (∀ z ∈ X, z.1 ∉ P) → (∀ z ∈ Y, z.1 ∉ P) →
          Disjoint X Y → W i X → V j Y → False := by
  classical
  let D := fun i : Fin n => Finset.univ.filter fun z : α × Fin n × Fin n => z.2.1 = i
  let E := fun j : Fin n => Finset.univ.filter fun z : α × Fin n × Fin n => z.2.2 = j
  let z : Fin n := ⟨0,by omega⟩
  let a := Classical.arbitrary α
  constructor
  · rintro ⟨H,h,hit⟩
    have hD (i) := MmsOrientation.build H h Prod.fst (D i)
      ⟨(a,i,z),by simp [D]⟩ (fun x => ⟨(x,i,z),by simp [D],rfl⟩)
    have hE (j) := MmsOrientation.build H h Prod.fst (E j)
      ⟨(a,z,j),by simp [E]⟩ (fun x => ⟨(x,z,j),by simp [E],rfl⟩)
    choose W hw hx using hD
    choose V hv hy using hE
    refine ⟨W,V,hw,hv,?_⟩
    intro P hp i j X Y hX hY d wx vy
    let r := fun x : α => (x,i,j)
    obtain ⟨Q,hq,dq,hQ,kQ⟩ := hx i P hp X hX wx r (fun _ => rfl) (by simp [r,D])
    obtain ⟨R,hr,dr,hR,kR⟩ := hy j P hp Y hY vy r (fun _ => rfl) (by simp [r,E])
    obtain ⟨x,xq,xr⟩ := Finset.not_disjoint_iff.mp (hit Q R P hq hr hp dq dr hQ hR)
    exact Finset.disjoint_left.mp d (kQ x xq) (kR x xr)
  · rintro ⟨W,V,hw,hv,fail⟩
    let e := Fin.castLE hn
    let L := fun P : Finset α => Finset.univ.filter fun z : α × Fin n × Fin n => z.1 ∈ P
    let G := fun A => ∃ P, F P ∧ A = L P
    have hd : Pairwise (fun i j => Disjoint (D (e i)) (D (e j))) := by
      intro i j ne
      exact Finset.disjoint_left.mpr fun _ hx hy => ne (Fin.ext (congrArg (@Fin.val n)
        ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)))
    have he : Pairwise (fun i j => Disjoint (E (e i)) (E (e j))) := by
      intro i j ne
      exact Finset.disjoint_left.mpr fun _ hx hy => ne (Fin.ext (congrArg (@Fin.val n)
        ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)))
    have no (A) (ha : G A) (i j : Fin 3) (X Y) (dx : Disjoint A X) (dy : Disjoint A Y)
        (d : Disjoint X Y) (x : W (e i) X) (y : V (e j) Y) : False := by
      obtain ⟨P,hp,rfl⟩ := ha
      exact fail P hp _ _ X Y
        (fun z hz h => Finset.disjoint_left.mp dx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) hz)
        (fun z hz h => Finset.disjoint_left.mp dy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) hz)
        d x y
    obtain ⟨H,h,hit⟩ := mms_pair_orientation_necessary (F := G) hd he
      (fun i => hw (e i)) (fun j => hv (e j)) no
    have lift (P) (hp : F P) : G (L P) := ⟨P,hp,rfl⟩
    have dis {P Q} (d : Disjoint P Q) : Disjoint (L P) (L Q) :=
      Finset.disjoint_left.mpr fun _ x y =>
        Finset.disjoint_left.mp d (Finset.mem_filter.mp x).2 (Finset.mem_filter.mp y).2
    exact ⟨fun P Q => H (L P) (L Q),fun P Q hp hq d => h _ _ (lift P hp) (lift Q hq) (dis d),
      fun P Q T hp hq ht d1 d2 t u d =>
        hit _ _ _ (lift P hp) (lift Q hq) (lift T ht) (dis d1) (dis d2) t u (dis d)⟩
