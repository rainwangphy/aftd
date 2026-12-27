import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourStarEndgame
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar

/-!
# ef1_four_resilient

Topic: fair_division   Node: 9f627b325f3c

Provenance: original. Related work: For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

For four agents on six items, suppose three items are marks and the other three singletons are weakly below empty for all agents. After omitting any agent the marks can be assigned to the other three with each assigned singleton strictly above empty. Then there is a complete EF1 allocation with at most one deletion total from the two bundles in each comparison.
-/

namespace EfEnd
open Finset Ef1SmallPairs

variable {v : Values} {H : Bag} {A B C x y z : G} {i j k l : I}

lemma Base.triad (h : Base v H) (r : Row H A B C x y z) (l : I) :
    ∃ i j k, Four i j k l ∧ Likes v {A} i ∧ Likes v {B} j ∧ Likes v {C} k := by
  obtain ⟨f,inj,hf⟩ := h.mat l
  exact ⟨f A,f B,f C,⟨⟨fun e => r.ab (inj r.a r.b e),fun e => r.ac (inj r.a r.c e),
    fun e => r.bc (inj r.b r.c e)⟩,(hf A r.a).1,(hf B r.b).1,(hf C r.c).1⟩,
    (hf A r.a).2,(hf B r.b).2,(hf C r.c).2⟩

namespace Row
variable (r : Row H A B C x y z)
include r

lemma doubleLL : Pack {A,z} {B} {C} {x,y} := by
  intro g
  rcases r.all g with e|e|e|e|e|e <;> subst g <;>
    simp [r.ab,r.ab.symm,r.ac,r.ac.symm,r.bc,r.bc.symm,
      r.xy,r.xy.symm,r.xz,r.xz.symm,r.yz,r.yz.symm,
      apart r.a r.x0,apart r.a r.y0,apart r.a r.z0,
      apart r.b r.x0,apart r.b r.y0,apart r.b r.z0,
      apart r.c r.x0,apart r.c r.y0,apart r.c r.z0,
      (apart r.a r.x0).symm,(apart r.a r.y0).symm,(apart r.a r.z0).symm,
      (apart r.b r.x0).symm,(apart r.b r.y0).symm,(apart r.b r.z0).symm,
      (apart r.c r.x0).symm,(apart r.c r.y0).symm,(apart r.c r.z0).symm]

lemma tripleLL : Pack {x,y,z} {A} {B} {C} := by
  intro g
  rcases r.all g with e|e|e|e|e|e <;> subst g <;>
    simp [r.ab,r.ab.symm,r.ac,r.ac.symm,r.bc,r.bc.symm,
      r.xy,r.xy.symm,r.xz,r.xz.symm,r.yz,r.yz.symm,
      apart r.a r.x0,apart r.a r.y0,apart r.a r.z0,
      apart r.b r.x0,apart r.b r.y0,apart r.b r.z0,
      apart r.c r.x0,apart r.c r.y0,apart r.c r.z0,
      (apart r.a r.x0).symm,(apart r.a r.y0).symm,(apart r.a r.z0).symm,
      (apart r.b r.x0).symm,(apart r.b r.y0).symm,(apart r.b r.z0).symm,
      (apart r.c r.x0).symm,(apart r.c r.y0).symm,(apart r.c r.z0).symm]


end Row

lemma Base.promote (h : Base v H) (r : Row H A B C x y z) (s : Four i j k l)
    (hi : Likes v {A} i) (hj : Likes v {B} j) (hk : Likes v {C} k)
    (hl : Likes v {x,y} l) (hb : v i {B} ≤ v i {A}) (hc : v i {C} ≤ v i {A}) :
    v i {A} < v i {x,y} := by
  by_contra! u
  have az := apart r.a r.z0
  exact h.play s r.doubleLL
    ⟨take2 az hb,take2 az hc,take2 az u⟩
    ⟨drop2 az ((h.lo _ _ r.z0).trans (le_of_lt hj)),drop1 _ (le_of_lt hj),drop2 r.xy ((h.lo _ _ r.y0).trans (le_of_lt hj))⟩
    ⟨drop2 az ((h.lo _ _ r.z0).trans (le_of_lt hk)),drop1 _ (le_of_lt hk),drop2 r.xy ((h.lo _ _ r.y0).trans (le_of_lt hk))⟩
    ⟨drop2 az ((h.lo _ _ r.z0).trans (le_of_lt hl)),drop1 _ (le_of_lt hl),drop1 _ (le_of_lt hl)⟩

lemma Base.crossLL (h : Base v H) (r : Row H A B C x y z) (s : Four i j k l)
    (hi : Likes v {B} i) (hj : Likes v {C} j) (hk : Likes v {A} k)
    (hl : Likes v {x,y} l) (hb : v i {B} ≤ v i {A}) (hc : v i {C} ≤ v i {A}) :
    v i {A} < v i {x,y} := by
  have ha : Likes v {A} i := lt_of_lt_of_le hi hb
  by_cases kb : Likes v {B} k
  · exact h.promote r (show Four i k j l from ⟨⟨s.ik,s.ij,s.jk.symm⟩,s.il,s.kl,s.jl⟩) ha kb hj hl hb hc
  have kb' := (le_of_not_gt kb).trans (le_of_lt hk)
  by_cases jb : Likes v {B} j
  · by_cases kc : Likes v {C} k
    · exact h.promote r s ha jb kc hl hb hc
    have pk : Likes v {x,y} k := lt_trans hk (h.promote r (show Four k i j l from ⟨⟨s.ik.symm,s.jk.symm,s.ij⟩,s.kl,s.il,s.jl⟩) hk hi hj hl kb' ((le_of_not_gt kc).trans (le_of_lt hk)))
    obtain ⟨a,ai,aj,hu⟩ := h.union r.b r.c r.bc i j
    have ll : Likes v {B} l ∨ Likes v {C} l := by
      rcases s.all a with u|u|u|u <;> subst a
      · exact (ai rfl).elim
      · exact (aj rfl).elim
      · exact (hu.elim kb kc).elim
      exact hu
    rcases ll with lb|lc
    · exact h.promote r (show Four i l j k from ⟨⟨s.il,s.ij,s.jl.symm⟩,s.ik,s.kl.symm,s.jk⟩) ha lb hj pk hb hc
    exact h.promote r (show Four i j l k from ⟨⟨s.ij,s.il,s.jl⟩,s.ik,s.jk,s.kl.symm⟩) ha jb lc pk hb hc
  obtain ⟨a,ai,ab⟩ := h.many r.b i
  have lb : Likes v {B} l := by
    rcases s.all a with u|u|u|u <;> subst a
    · exact (ai rfl).elim
    · exact (jb ab).elim
    · exact (kb ab).elim
    exact ab
  by_cases pk : Likes v {x,y} k
  · exact h.promote r (show Four i l j k from ⟨⟨s.il,s.ij,s.jl.symm⟩,s.ik,s.kl.symm,s.jk⟩) ha lb hj pk hb hc
  have ac : v k {A} ≤ v k {C} := le_of_not_ge fun u =>
    pk (lt_trans hk (h.promote r (show Four k i j l from ⟨⟨s.ik.symm,s.jk.symm,s.ij⟩,s.kl,s.il,s.jl⟩) hk hi hj hl kb' u))
  have kc : Likes v {C} k := lt_of_lt_of_le hk ac
  have ca : v j {A} ≤ v j {C} := by
    by_contra! hu
    exact pk (lt_trans kc (h.promote r.swapA.swapB.swapA (show Four k i j l from ⟨⟨s.ik.symm,s.jk.symm,s.ij⟩,s.kl,s.il,s.jl⟩) kc hi (lt_of_lt_of_le hj hu.le) hl
      (kb'.trans ac) ac))
  have pj : Likes v {x,y} j := lt_trans hj (h.promote r.swapA.swapB.swapA (show Four j i k l from ⟨⟨s.ij.symm,s.jk,s.ik⟩,s.jl,s.il,s.kl⟩) hj hi hk hl
    ((le_of_not_gt jb).trans (le_of_lt hj)) ca)
  exact h.promote r (show Four i l k j from ⟨⟨s.il,s.ik,s.kl.symm⟩,s.ij,s.jl.symm,s.jk.symm⟩) ha lb kc pj hb hc

lemma Base.promoteAll (h : Base v H) (r : Row H A B C x y z) (s : Four i j k l)
    (hi : Likes v {A} i) (hj : Likes v {B} j) (hk : Likes v {C} k) (hl : Likes v {x,y} l) :
    v i {A} < v i {x,y} ∧ v i {B} < v i {x,y} ∧ v i {C} < v i {x,y} := by
  rcases le_total (v i {B}) (v i {C}) with bc|cb
  · rcases le_total (v i {A}) (v i {C}) with ac|ca
    · have hu := h.crossLL r.swapB.swapA s hi hj hk hl ac bc
      exact ⟨ac.trans_lt hu,bc.trans_lt hu,hu⟩
    have hu := h.promote r s hi hj hk hl (bc.trans ca) ca
    exact ⟨hu,(bc.trans ca).trans_lt hu,ca.trans_lt hu⟩
  rcases le_total (v i {A}) (v i {B}) with ab|ba
  · have hu := h.crossLL r.swapA (show Four i k j l from ⟨⟨s.ik,s.ij,s.jk.symm⟩,s.il,s.kl,s.jl⟩) hi hk hj hl ab cb
    exact ⟨ab.trans_lt hu,hu,cb.trans_lt hu⟩
  have hu := h.promote r s hi hj hk hl ba (cb.trans ba)
  exact ⟨hu,ba.trans_lt hu,(cb.trans ba).trans_lt hu⟩

lemma Base.allLL (h : Base v H) (r : Row H A B C x y z)
    (hl : Likes v {x,y} l) (a : I) : Likes v {x,y} a := by
  obtain ⟨i,j,k,s,hi,hj,hk⟩ := h.triad r l
  rcases s.all a with u|u|u|u <;> subst a
  · exact lt_trans hi (h.promoteAll r s hi hj hk hl).1
  · exact lt_trans hj (h.promoteAll r.swapA (show Four j i k l from ⟨⟨s.ij.symm,s.jk,s.ik⟩,s.jl,s.il,s.kl⟩) hj hi hk hl).1
  · exact lt_trans hk (h.promoteAll r.swapB.swapA (show Four k i j l from ⟨⟨s.ik.symm,s.jk.symm,s.ij⟩,s.kl,s.il,s.jl⟩) hk hi hj hl).1
  exact hl

lemma Base.spread (h : Base v H) (r : Row H A B C x y z)
    (hl : Likes v {x,y} l) : ∃ a, Likes v {x,z} a := by
  by_contra! hu
  obtain ⟨i,j,k,s,hi,hj,hk⟩ := h.triad r l
  obtain ⟨aa,ab,ac⟩ := h.promoteAll r s hi hj hk hl
  obtain ⟨u,w,b,t,ha,hb,hc⟩ := h.triad r i
  have low (a : I) : v a {x,z} ≤ v a ∅ := hu a
  exact h.play (show Four i u w b from ⟨⟨t.il.symm,t.jl.symm,t.ij⟩,t.kl.symm,t.ik,t.jk⟩) r.tripleLL
    ⟨take3 r.xz r.yz aa.le,take3 r.xz r.yz ab.le,take3 r.xz r.yz ac.le⟩
    ⟨dropMid r.xy r.yz ((low _).trans (le_of_lt ha)),drop1 _ (le_of_lt ha),drop1 _ (le_of_lt ha)⟩
    ⟨dropMid r.xy r.yz ((low _).trans (le_of_lt hb)),drop1 _ (le_of_lt hb),drop1 _ (le_of_lt hb)⟩
    ⟨dropMid r.xy r.yz ((low _).trans (le_of_lt hc)),drop1 _ (le_of_lt hc),drop1 _ (le_of_lt hc)⟩

lemma Base.quietLL (h : Base v H) (r : Row H A B C x y z)
    (hl : Likes v {x,y} l) (i : I) : v i {A,z} ≤ v i ∅ := by
  by_contra! hi
  obtain ⟨j,k,t,hj,hk⟩ := h.two r.b r.c r.bc i
  obtain ⟨a,u⟩ := t.more
  have pa := h.allLL r hl a
  have az := apart r.a r.z0
  exact h.play u r.doubleLL
    ⟨drop1 _ (le_of_lt hi),drop1 _ (le_of_lt hi),drop2 r.xy ((h.lo _ _ r.y0).trans (le_of_lt hi))⟩
    ⟨drop2 az ((h.lo _ _ r.z0).trans (le_of_lt hj)),drop1 _ (le_of_lt hj),drop2 r.xy ((h.lo _ _ r.y0).trans (le_of_lt hj))⟩
    ⟨drop2 az ((h.lo _ _ r.z0).trans (le_of_lt hk)),drop1 _ (le_of_lt hk),drop2 r.xy ((h.lo _ _ r.y0).trans (le_of_lt hk))⟩
    ⟨drop2 az ((h.lo _ _ r.z0).trans (le_of_lt pa)),drop1 _ (le_of_lt pa),drop1 _ (le_of_lt pa)⟩

lemma Base.mustLow (h : Base v H) (r : Row H A B C x y z) (l : I) : v l {x,y} ≤ v l ∅ := by
  by_contra! hl
  obtain ⟨a,ha⟩ := h.spread r hl
  obtain ⟨b,hb⟩ := h.spread r.swapX (l:=l) (by simpa [Likes,pair_comm y x] using hl)
  obtain ⟨i,j,k,s,hi,hj,hk⟩ := h.triad r l
  have ua := h.quietLL r.swapX.swapY hb
  have ub := h.quietLL r.swapA.swapY ha
  have uc := h.quietLL r.swapB.swapA hl
  have ax := apart r.a r.x0
  have by' := apart r.b r.y0
  have cz := apart r.c r.z0
  exact h.play s r.pairs
    ⟨take2 ax ((ub _).trans (le_of_lt hi)),take2 ax ((uc _).trans (le_of_lt hi)),take2 ax (le_of_lt hi)⟩
    ⟨take2 by' ((ua _).trans (le_of_lt hj)),take2 by' ((uc _).trans (le_of_lt hj)),take2 by' (le_of_lt hj)⟩
    ⟨take2 cz ((ua _).trans (le_of_lt hk)),take2 cz ((ub _).trans (le_of_lt hk)),take2 cz (le_of_lt hk)⟩
    ⟨.inl (ua _),.inl (ub _),.inl (uc _)⟩

end EfEnd

open EfEnd Finset Ef1SmallPairs in
lemma EfEnd.allLow (v : Fin 4 → Finset (Fin 6) → ℝ) (H : Finset (Fin 6))
    (hH : H.card = 3) (hL : ∀ i x, x ∉ H → v i {x} ≤ v i ∅)
    (hM : ∀ i, ∃ f : Fin 6 → Fin 4, Set.InjOn f H ∧ ∀ x ∈ H, f x ≠ i ∧ v (f x) ∅ < v (f x) {x})
    (hn : ¬ Solution v) : ∀ i x y, x ∉ H → y ∉ H → v i {x,y} ≤ v i ∅ := by
  intro i x y hx hy
  by_cases hxy : x = y
  · subst y; simpa using hL i x hx
  obtain ⟨A,B,C,ab,ac,bc,e⟩ := card_eq_three.mp hH
  have hu : ({x,y} : Finset (Fin 6)).card < (univ \ H).card := by
    rw [card_sdiff_of_subset (subset_univ _),hH]
    simp [hxy]
  obtain ⟨z,hz,ht⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [mem_insert,mem_singleton,not_or] at ht
  have h : Base v H := ⟨hL,hM,hn⟩
  have r : Row H A B C x y z := ⟨by rw [e]; simp,by rw [e]; simp,by rw [e]; simp,
    hx,hy,(mem_sdiff.mp hz).2,ab,ac,bc,hxy,(Ne.symm ht.1),(Ne.symm ht.2)⟩
  exact h.mustLow r i

open Ef1SmallPairs in
theorem ef1_four_resilient (v : Fin 4 → Finset (Fin 6) → ℝ) (H : Finset (Fin 6))
    (hH : H.card = 3) (hL : ∀ i x, x ∉ H → v i {x} ≤ v i ∅)
    (hM : ∀ i, ∃ f : Fin 6 → Fin 4, Set.InjOn f H ∧ ∀ x ∈ H, f x ≠ i ∧ v (f x) ∅ < v (f x) {x}) :
    ∃ a : Fin 6 → Fin 4, ∀ i j : Fin 4,
      let X : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (X j) ≤ v i (X i) ∨
        ∃ g ∈ X i ∪ X j, v i ((X j).erase g) ≤ v i ((X i).erase g) := by
  change Solution v
  by_contra hn
  exact hn (ef1_four_star_endgame v H hH hL (EfEnd.allLow v H hH hL hM hn) hM)
