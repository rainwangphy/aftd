import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.TreePartitionBoundaryProjection
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticFourBitBoundaryTransfer
import AFTD.Kb.Tcs.QuarticTwoPlaneGluing
import AFTD.Kb.Tcs.QuarticRankFourCutMass
import AFTD.Kb.Tcs.QuarticSixCutResidueOfOnto
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# quartic_six_cut_odd_triples

Topic: graphs   Node: 4dc96453979e

Provenance: original. Related work: OP-3798, derived here by splitting the six edges into two triples. Compare the edge-pair parity theorem https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 and the earlier three-deletion congruence https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ .

Let G be a finite connected simple 4-regular graph, v any vertex and S a vertex set with at least three vertices in S and at least three outside. Let h be an injective enumeration by 0 through 5 of exactly the cut edges, meaning that for every edge the number of endpoints in S modulo two is the indicator of membership in the image of h. Write M for the number of unordered partitions of the edges of G minus v into two spanning trees. Suppose M is two modulo four. Then the number of edge subsets whose graph and complementary graph are both connected spanning 2-regular graphs and which avoid h(0) and contain h(1) and h(2) is odd. Moreover there exist edge-disjoint connected spanning 2-regular graphs A,B with union G and h(1),h(2) in A and h(0) in B, and there exist such A,B with h(1),h(0) in A and h(2) in B.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4200
namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section

open Q3798Graph
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (hc : G.Connected)

lemma differentEnd (e f : G.edgeSet) (ne : e≠f) : ∃ i,i∈e.val ∧ i∉f.val := by
  obtain ⟨a,b,h,_,d⟩ := Q3798Graph.ends G e
  obtain ⟨c,k,r,_,t⟩ := Q3798Graph.ends G f
  by_contra! bad
  have u := bad a (by simp [h])
  have v := bad b (by simp [h])
  apply ne;apply Subtype.ext
  rw [h,r,Sym2.eq_iff]
  rw [r,Sym2.mem_iff] at u v
  grind

lemma toggle [Nonempty I] (e : G.edgeSet)
    (h : 0<Nat.card (unord G SimpleGraph.IsTree)) :
    ∃ X ∈ family G, e∈X := by
  rw [←pinned_parts G e] at h
  obtain ⟨T,k⟩ := card_pos.mp h
  obtain ⟨r,d⟩ := mem_filter.mp k
  have t := ((parts_mem _ _ _).mp r).1
  let y := enc ({e}:Finset G.edgeSet)
  obtain ⟨X,⟨sx,bx⟩,_⟩ :=
    Q3798Projection.exists_word G T t (bd G y) (bd_sum G y)
  refine ⟨dec (enc X+y),?_,?_⟩
  · rw [even_mem,enc_dec,bd_add,bx,dbl]
  rw [←enc_eq,enc_dec,Pi.add_apply,(enc_zero X e).mpr (fun h=>d (sx h)),zero_add]
  exact (enc_eq _ _).mpr (mem_singleton_self e)

include reg hc in
lemma separating (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (p e f : G.edgeSet) (ne : e≠f) :
    ∃ x : pinned G p,x.val e+x.val f≠0 := by
  obtain ⟨i,a,b⟩ := differentEnd G e f ne
  have r := (mass_tree G reg hc n p i v).symm.trans (mass_tree G reg hc n p i i)
  have d : 0<Nat.card (unord (drop G i) SimpleGraph.IsTree) := by
    have z := (ZMod.natCast_eq_natCast_iff _ _ 4).mp r
    unfold Nat.ModEq at z
    omega
  obtain ⟨g,hg⟩ := back_surj G i f b
  haveI : Nonempty (Out i) := Fintype.card_pos_iff.mp (by rw [noVertex];omega)
  obtain ⟨X,k,t⟩ := toggle (drop G i) g d
  let Y := extendSet G i X
  have ay : enc Y e=0 :=
    (enc_zero _ _).mpr (extend_off G i X e ((mem_star G i e).mpr a))
  have by' : enc Y f=1 := (enc_eq _ _).mpr (mem_image.mpr ⟨g,t,hg⟩)
  let y : pinned G e := ⟨enc Y,(even_mem G Y).mp ((extend_cycle G i X).mpr k),ay⟩
  refine ⟨rebase G reg e p y,?_⟩
  change enc Y e+enc Y p+(enc Y f+enc Y p)≠0
  rw [add_add_add_comm,dbl,add_zero,ay,by',zero_add]
  decide

def bits (x : W) (i : Fin 6) : F :=
  let a := x.1.1+x.1.2+x.2.1+x.2.2
  if i=0 then 0 else if i=1 then x.1.1 else if i=2 then x.1.2 else if i=3 then a
    else if i=4 then a+x.2.1 else a+x.2.2

lemma realizePair (t : W) (nz : t≠0) :
    ∃ i j : Fin 6,i≠j ∧ ∀ x, om x t=bits x i+bits x j := by
  revert t;decide +kernel

lemma recoverBits (S : Finset I) (h : Fin 6 ↪ G.edgeSet) (cut : Cut G S h)
    (x : pinned G (h 0)) (i : Fin 6) :
    bits (ports G h x) i=x.val (h i) := by
  have z : x.val (h 1)+x.val (h 2)+x.val (h 3)+x.val (h 4)+x.val (h 5)=0 := by
    simpa [pin_bit,pin_bd] using (cutValue G S h cut x.val).symm
  have r : ∀ a b c d e : F,∀ i : Fin 6, a+b+c+d+e=0 →
      bits ((a,b),(c+d,c+e)) i = (if i=0 then 0 else if i=1 then a else if i=2 then b
        else if i=3 then c else if i=4 then d else e) := by decide +kernel
  have y := r _ _ _ _ _ i z
  fin_cases i <;> simpa [ports,pin_bit] using y

lemma full {V : Type} [AddCommGroup V] [Fintype V] [Module F V] (f : V →ₗ[F] W)
    (h : ∀ t : W,t≠0 → ∃ x,om (f x) t≠0) : Function.Surjective f := by
  intro z
  let T := ∑ x,∑ t,Q3798Fourier.sign (om (f x+z) t)
  have lo : T=(Fintype.card V:ℤ) := by
    unfold T
    rw [sum_comm,sum_eq_single 0]
    · simp [Q3798Fourier.sign,om,det]
    · intro t _ nt
      have p := Q3798Fourier.ortho (fun x=>om (f x) t) (by intro x y;rw [map_add,addO])
      obtain ⟨x,hx⟩ := h t nt
      rw [if_neg (fun k=>hx (k x))] at p
      have u : ∀ a b:F,Q3798Fourier.sign (a+b)=Q3798Fourier.sign a*Q3798Fourier.sign b := by decide
      simp_rw [addO,u,←sum_mul,p,zero_mul]
    simp
  by_contra! no
  have hi : T=0 := by
    refine sum_eq_zero fun x _=>?_
    have p := Q3798Fourier.ortho (om (f x+z)) (by
      intro a b;rw [osym,addO,osym a,osym b])
    have k : ∀ u : W,(∀ t,om u t=0) → u=0 := by decide +kernel
    exact p.trans (if_neg (fun h=>no x (add_right_cancel ((k _ h).trans (dbl _).symm))))
  have eq := lo.symm.trans hi
  exact (by positivity : (Fintype.card V:ℤ)≠0) eq

include reg hc in
lemma onto (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (S : Finset I) (h : Fin 6 ↪ G.edgeSet) (cut : Cut G S h) :
    Function.Surjective (ports G h) := by
  apply full
  intro t nt
  obtain ⟨i,j,d,e⟩ := realizePair t nt
  obtain ⟨x,q⟩ := separating G reg hc n v m (h 0) _ _ (h.injective.ne d)
  exact ⟨x,by rw [e,recoverBits G S h cut,recoverBits G S h cut];exact q⟩

end
end Q3798Join

open Q3798Graph Q3798Join in
open scoped Classical in
theorem quartic_six_cut_odd_triples {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (v : I) (S : Finset I) (h : Fin 6 ↪ G.edgeSet)
    (a : 3≤S.card) (b : 3≤Sᶜ.card) (cut : Cut G S h)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2) :
    let pair := fun A B : SimpleGraph I =>
      Disjoint A B ∧ A ⊔ B = G ∧ A.Connected ∧ A.IsRegularOfDegree 2 ∧
        B.Connected ∧ B.IsRegularOfDegree 2
    (pinnedTours G (h 0) (h 1) (h 2)).card % 2=1 ∧
    (∃ A B : SimpleGraph I, pair A B ∧ (h 1).val ∈ A.edgeSet ∧ (h 2).val ∈ A.edgeSet ∧ (h 0).val ∈ B.edgeSet) ∧
    (∃ A B : SimpleGraph I, pair A B ∧ (h 1).val ∈ A.edgeSet ∧ (h 0).val ∈ A.edgeSet ∧ (h 2).val ∈ B.edgeSet) := by
  have n : 5≤Fintype.card I := by rw [Finset.card_compl] at b;omega
  have r := (quartic_six_cut_residue_of_onto G reg hc v S h a b cut
    (onto G reg hc n v m S h cut)).symm.trans m
  have d : h 0 ≠ h 1 := h.injective.ne (by decide)
  have f : h 0 ≠ h 2 := h.injective.ne (by decide)
  have g : h 1 ≠ h 2 := h.injective.ne (by decide)
  have k := (quartic_three_edge_parity G reg hc n _ _ _ d f g).trans r
  exact ⟨by omega,quartic_pair_flexibility_of_three_deletions G reg hc n _ _ _ d f g r⟩
