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
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticSixCutOddTriples
import AFTD.Kb.Tcs.QuarticSixCutResidueOfOnto
import AFTD.Kb.Tcs.QuarticThirdMomentByOmissions
import AFTD.Kb.Tcs.QuarticSingleOmissionSlope
import AFTD.Kb.Tcs.QuarticBoundarySlopeReciprocity
import AFTD.Kb.Tcs.QuarticTwoPinOmissionTransfer
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt

/-!
# quartic_odd_directions_after_three_exclusions

Topic: graphs   Node: 0bfec48c6268

Provenance: helper lemma. OP-3798. Consequences of the double-deletion identity and third moment transfer in this campaign. Compare https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 for the ordinary even parity and https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ for second moments.

Let I be a finite type with decidable equality and G a simple graph on I with decidable adjacency. Suppose G is connected and regular of degree four, with at least five vertices. Let p be an edge and use the binary space pinned G p of even edge sets missing p. Suppose that deleting vertex v leaves two modulo four unordered partitions into two spanning trees. Every set X of edges missing at most three edges contains an even-degree subset of odd cardinality. Furthermore for any two distinct edges e,f and either binary value b there is a pinned word of odd cardinality with the sum of its bits at e and f equal to b.
-/

set_option maxHeartbeats 4100000
set_option maxRecDepth 3600
namespace Q3798Odd
open Finset Q3798Fourier Q3798Graph Q3798Fiber
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def deg (X : Finset G.edgeSet) (i : I) := (X.filter fun e=>i∈e.val).card
def touches (S : Finset I) (e : G.edgeSet) := (S.filter fun i=>i∈e.val).card
def inner (S : Finset I) := univ.filter fun e : G.edgeSet=>touches G S e=2

lemma touches_eq (S : Finset I) (e : G.edgeSet) {i j : I} (h : e.val=s(i,j)) :
    touches G S e=(if i∈S then 1 else 0)+(if j∈S then 1 else 0) := by
  have d : i≠j := (show G.Adj i j from (show s(i,j)∈G.edgeSet by rw [←h];exact e.property)).ne
  have u : (S.filter fun k=>k∈e.val) = ({i,j}:Finset I).filter fun k=>k∈S := by
    ext k
    simp [h,Sym2.mem_iff,and_comm]
  rw [touches,u,show (({i,j}:Finset I).filter fun k=>k∈S).card=∑ k∈({i,j}:Finset I), if k∈S then 1 else 0 from
    (by simp only [sum_boole,Nat.cast_id]),sum_pair d]

lemma bound (X : Finset G.edgeSet) (S : Finset I) :
    (∑ i∈S,deg G X i)≤X.card+(inner G S).card := by
  have e (i) : deg G X i=∑ e∈X, if i∈e.val then 1 else 0 := by simp [deg]
  have u (e : G.edgeSet) : touches G S e≤1+(if e∈inner G S then 1 else 0) := by
    obtain ⟨a,b,t,_,_⟩ := ends G e
    simp only [inner,mem_filter_univ,touches_eq G S e t]
    split_ifs <;> omega
  simp_rw [e]
  rw [sum_comm]
  calc
    _ = ∑ e∈X,touches G S e := by simp [touches]
    _ ≤ ∑ e∈X,(1+(if e∈inner G S then 1 else 0)) := sum_le_sum fun e _=>u e
    _ = X.card+(X.filter fun e=>e∈inner G S).card := by simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,Nat.cast_id]
    _ ≤ _ := Nat.add_le_add_left (card_le_card fun e h=>(mem_filter.mp h).2) _

include reg hc in
lemma leave (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (a b : I) (d : b≠a) :
    ∃ X : Finset G.edgeSet,X.card+2=Fintype.card I ∧
      ∀ i,i≠a → i≠b → deg G X i=2 := by
  obtain ⟨p⟩ := (show Nonempty G.edgeSet from by
    have h := regular_count G reg
    exact Fintype.card_pos_iff.mp (by omega))
  have mv := (Q3798Join.mass_tree G reg hc n p a v).symm.trans
    (Q3798Join.mass_tree G reg hc n p a a)
  have r := (ZMod.natCast_eq_natCast_iff _ _ 4).mp mv
  unfold Nat.ModEq at r
  let w : Out a := ⟨b,d⟩
  let D := drop G a
  let R := drop D w
  let S := univ.filter fun Y : Finset R.edgeSet =>
      tour (graph R Y) ∧ (graph D (extendSet D w Y)ᶜ).IsTree
  have t : Nat.card (unord (drop G a) SimpleGraph.IsTree)%4=(2*S.card)%4 :=
    quartic_double_deletion_cycle_parity G reg hc a w n
  obtain ⟨Y,h⟩ := card_pos.mp (show 0<S.card by omega)
  have k := (mem_filter.mp h).2.1.2
  have e : Y.card+2=Fintype.card I := by
    have a1 := regular_count (graph R Y) k
    have c := graph_size R Y
    rw [Nat.card_eq_fintype_card] at c
    have q : Fintype.card (Out w)=Fintype.card (Out a)-1 := noVertex w
    have t : Fintype.card (Out a)=Fintype.card I-1 := noVertex a
    change Fintype.card (Out w)*2=2*_ at a1
    omega
  refine ⟨extendSet G a (extendSet D w Y),?_,?_⟩
  · rw [extendSet,card_image_of_injective _ (back_inj G a),extendSet,
      card_image_of_injective _ (back_inj D w)]
    exact e
  intro i ha hb
  let j : Out a := ⟨i,ha⟩
  let l : Out w := ⟨j,fun h=>hb (congrArg Subtype.val h)⟩
  unfold deg
  rw [←graph_degree]
  exact (extend_degree G a (extendSet D w Y) j).trans
    ((extend_degree D w Y l).trans (k.degree_eq l))

end
end Q3798Odd


namespace Q3798Odd
open Finset Q3798Fourier Q3798Graph Q3798Fiber
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

include reg hc in
lemma shore (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2) (S : Finset I) :
    2*S.card+2 ≤ Fintype.card I + (inner G S).card := by
  by_cases t : 1<Sᶜ.card
  · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp t
    obtain ⟨X,k,h⟩ := leave G reg hc n v m a b ab.symm
    have e := bound G X S
    have q : (∑ i∈S,deg G X i)=S.card*2 := by
      rw [sum_congr rfl (fun i hi=>h i (by rintro rfl;exact mem_compl.mp ha hi)
        (by rintro rfl;exact mem_compl.mp hb hi)),sum_const,smul_eq_mul]
    omega
  have e := bound G univ S
  have q : (∑ i∈S,deg G univ i)=S.card*4 := by
    have h (i) : deg G univ i=4 := by
      unfold deg
      rw [←graph_degree,graph_all]
      convert reg.degree_eq i using 2
    simp [h]
  rw [card_univ] at e
  have r := regular_count G reg
  rw [card_compl] at t
  omega

include reg hc in
lemma noncut (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2) (b : I → F) :
    4≤(univ.filter fun e=>cut G b e=0).card := by
  let S := univ.filter fun i=>b i=0
  have h := shore G reg hc n v m S
  have k := shore G reg hc n v m Sᶜ
  have sub : inner G S ∪ inner G Sᶜ ⊆ univ.filter fun e=>cut G b e=0 := by
    intro e he
    obtain ⟨i,j,d,_,_⟩ := ends G e
    simp only [inner,mem_union,mem_filter_univ,touches_eq G _ e d,mem_compl,S] at he
    rw [mem_filter_univ,cut_val G b e d]
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (b i) with a|a <;>
      rcases (by decide : ∀ t:F,t=0 ∨ t=1) (b j) with c|c <;>
      simp [a,c,dbl] at he ⊢
  have dis : Disjoint (inner G S) (inner G Sᶜ) := by
    rw [disjoint_left]
    intro e he ht
    obtain ⟨i,j,d,_,_⟩ := ends G e
    simp only [inner,mem_filter_univ,touches_eq G _ e d,mem_compl] at he ht
    split_ifs at he ht <;> omega
  have a := card_le_card sub
  rw [card_union_of_disjoint dis] at a
  have r := card_add_card_compl S
  omega

end
end Q3798Odd


namespace Q3798Odd
open Finset Q3798Fourier Q3798Graph Q3798Fiber
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

lemma twisted (X : Finset G.edgeSet) (b : I → F) (e : G.edgeSet) (he : e∈X)
    (z : cut G b e=0) :
    (∑ A ∈ X.powerset,Q3798Fourier.sign (∑ f∈A,cut G b f) * Q3798Fourier.sign (A.card:F))=0 := by
  have h (A : Finset G.edgeSet) :
      Q3798Fourier.sign (∑ f∈A,cut G b f)*Q3798Fourier.sign (A.card:F) =
      ∏ f∈A,Q3798Fourier.sign (cut G b f + 1) := by
    induction A using Finset.induction_on with
    | empty => simp [Q3798Fourier.sign]
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,←ih]
      exact (by decide : ∀ a b c:F, Q3798Fourier.sign (a+b)*Q3798Fourier.sign (c+1)=
        Q3798Fourier.sign (a+1)*(Q3798Fourier.sign b*Q3798Fourier.sign c)) _ _ _
  simp_rw [h]
  rw [←prod_one_add]
  exact prod_eq_zero he (by rw [z];decide)

include reg hc in
lemma oddWord (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2) (X : Finset G.edgeSet)
    (d : Xᶜ.card≤3) :
    ∃ A∈family G,A⊆X ∧ (A.card:F)=1 := by
  have r (b : I → F) : (∑ A ∈ X.powerset,Q3798Fourier.sign (∑ f∈A,cut G b f) *
      Q3798Fourier.sign (A.card:F))=0 := by
    have k := noncut G reg hc n v m b
    have ns : ¬ (univ.filter fun e=>cut G b e=0) ⊆ Xᶜ := by
      intro h;have g := card_le_card h;omega
    obtain ⟨e,h,q⟩ := not_subset.mp ns
    exact twisted G X b e (by simpa using q) (mem_filter_univ e |>.mp h)
  have z := sum_eq_zero (s:=univ) fun b _=>r b
  rw [sum_comm] at z
  simp_rw [←sum_mul,ortho_bd] at z
  by_contra! no
  let f := fun A : Finset G.edgeSet=>(if A ∈ family G then (2:ℤ)^Fintype.card I else 0) *
      Q3798Fourier.sign (A.card:F)
  have pos : 0<∑ A∈X.powerset,f A := by
    refine sum_pos' ?_ ⟨∅,mem_powerset.mpr (empty_subset _),?_⟩
    · intro A ha
      by_cases h : A∈family G
      · have w := (by decide : ∀ x:F,x≠1→x=0) _ (no A h (mem_powerset.mp ha))
        simp [f,h,w,Q3798Fourier.sign]
      simp [f,h]
    have h : ∅∈family G := by rw [even_mem];funext i;simp [bd,enc]
    simp [f,h,Q3798Fourier.sign]
  exact pos.ne' z

end
end Q3798Odd


namespace Q3798Odd
open Finset Q3798Fourier Q3798Graph Q3798Fiber
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

include reg hc in
lemma chooseZ (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2) (e f : G.edgeSet) (ne : e≠f)
    (b : F) : ∃ z : pinned G p,wt G p z=1 ∧ z.val e+z.val f=b := by
  let X := ({p,e,f}:Finset G.edgeSet)ᶜ
  have d : Xᶜ.card≤3 := by
    rw [show X=({p,e,f}:Finset G.edgeSet)ᶜ by rfl,compl_compl]
    have a := card_insert_le p ({e,f}:Finset G.edgeSet)
    have g := card_insert_le e ({f}:Finset G.edgeSet)
    rw [card_singleton] at g
    omega
  obtain ⟨A,h,k,t⟩ := oddWord G reg hc n v m X d
  have off (j : G.edgeSet) (q : j∈({p,e,f}:Finset G.edgeSet)) : enc A j=0 :=
    (enc_zero _ _).mpr fun a=>mem_compl.mp (k a) q
  let u : pinned G p := ⟨enc A,(even_mem _ _).mp h,off p (by simp)⟩
  have wu : wt G p u=1 := by
    change (∑ i,enc A i)=1
    simpa [enc,sum_boole] using t
  have ue : u.val e=0 := off e (by simp)
  have uf : u.val f=0 := off f (by simp)
  rcases (by decide : ∀ b:F,b=0 ∨ b=1) b with rfl|rfl
  · exact ⟨u,wu,by rw [ue,uf,add_zero]⟩
  obtain ⟨x,hx⟩ := Q3798Join.separating G reg hc n v m p e f ne
  have kx := (by decide : ∀ r:F,r≠0 → r=1) _ hx
  rcases (by decide : ∀ b:F,b=0 ∨ b=1) (wt G p x) with w|w
  · refine ⟨x+u,?_,?_⟩
    · change (∑ i,(x.val i+u.val i))=1
      rw [sum_add_distrib]
      exact (congrArg₂ (·+·) w wu).trans (zero_add _)
    change x.val e+u.val e+(x.val f+u.val f)=1
    rw [ue,uf,add_zero,add_zero,kx]
  exact ⟨x,w,kx⟩

end
end Q3798Odd

open Q3798Graph Q3798Fiber Q3798Odd Q3798Fourier in
open scoped Classical in
theorem quartic_odd_directions_after_three_exclusions {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2) :
    (∀ X : Finset G.edgeSet, Xᶜ.card≤3 → ∃ A∈family G,A⊆X ∧ (A.card:F)=1) ∧
    (∀ e f : G.edgeSet,e≠f → ∀ b:F,∃ z : pinned G p,wt G p z=1 ∧ z.val e+z.val f=b) := by
  exact ⟨oddWord G reg hc n v m,chooseZ G reg p hc n v m⟩
