import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.Order
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.F

/-!
# quartic_graph_partition_count

Topic: graphs   Node: 8c5345824a94

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Pin an edge on one side. The other side then determines both subgraphs. Complementation is a bijection between the two possible orientations.

For a finite simple graph with a chosen edge, the number of edge subsets for which both spanning subgraphs of the split have property P equals twice the number of unordered graph partitions with property P on both parts.
-/

open Finset
set_option maxHeartbeats 4800000
set_option maxRecDepth 3600
namespace Q3798Graph
open Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

lemma halving (pin : E) (S : Finset (Finset E)) (hc : ∀ X, Xᶜ∈S ↔ X∈S) :
    S.card = 2*(S.filter fun X => pin∉X).card := by
  have e : (S.filter fun X => pin∈X).card=(S.filter fun X => pin∉X).card := by
    apply card_bij (fun X _ => Xᶜ)
    · intro X h;simpa [hc] using h
    · exact fun _ _ _ _ h => compl_injective h
    intro X h
    exact ⟨Xᶜ,by simpa [hc] using h,compl_compl _⟩
  rw [←card_filter_add_card_filter_not (s:=S) (fun X => pin∈X),e,two_mul]

variable (G : SimpleGraph I) [DecidableRel G.Adj]
def parts (P : SimpleGraph I → Prop) :=
    univ.filter fun X : Finset G.edgeSet => P (graph G X) ∧ P (graph G Xᶜ)

lemma parts_mem (P : SimpleGraph I → Prop) (X : Finset G.edgeSet) :
    X∈parts G P ↔ P (graph G X) ∧ P (graph G Xᶜ) := by simp [parts]

lemma graph_pair (X : Finset G.edgeSet) :
    Disjoint (graph G X) (graph G Xᶜ) ∧ graph G X ⊔ graph G Xᶜ=G := by
  constructor
  · rw [←disjoint_edgeSet,Set.disjoint_left]
    intro e h
    obtain ⟨p,hp,rfl⟩ := (graph_edges G X e).mp h
    rw [graph_mem,mem_compl];simp [hp]
  apply SimpleGraph.edgeSet_injective
  ext e
  rw [edgeSet_sup,Set.mem_union]
  constructor
  · rw [graph_edges,graph_edges]
    rintro (⟨p,_,rfl⟩|⟨p,_,rfl⟩) <;> exact p.property
  intro he
  change (⟨e,he⟩ : G.edgeSet).val∈(graph G X).edgeSet ∨
    (⟨e,he⟩ : G.edgeSet).val∈(graph G Xᶜ).edgeSet
  rw [graph_mem,graph_mem,mem_compl]
  exact em _

lemma graph_inj : Function.Injective (graph G) := by
  intro a b e
  ext p
  rw [←graph_mem G,←graph_mem G,e]

lemma recover {A B : SimpleGraph I} (d : Disjoint A B) (u : A ⊔ B=G) :
    ∃ X, graph G X=A ∧ graph G Xᶜ=B := by
  let X := (univ : Finset G.edgeSet).filter fun p => p.val∈A.edgeSet
  have all (e) : e∈G.edgeSet ↔ e∈A.edgeSet ∨ e∈B.edgeSet := by rw [←u,edgeSet_sup,Set.mem_union]
  have dn := Set.disjoint_left.mp (disjoint_edgeSet.mpr d)
  refine ⟨X,?_,?_⟩
  · apply SimpleGraph.edgeSet_injective
    ext e
    rw [graph_edges]
    constructor
    · rintro ⟨p,h,rfl⟩;exact (mem_filter.mp h).2
    intro h
    exact ⟨⟨e,(all e).mpr (.inl h)⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  apply SimpleGraph.edgeSet_injective
  ext e
  rw [graph_edges]
  constructor
  · rintro ⟨p,h,rfl⟩
    have a := (all _).mp p.property
    exact a.resolve_left (fun b => (mem_compl.mp h) (mem_filter.mpr ⟨mem_univ _,b⟩))
  intro h
  exact ⟨⟨e,(all e).mpr (.inr h)⟩,mem_compl.mpr (fun t => dn (mem_filter.mp t).2 h),rfl⟩

def unord (P : SimpleGraph I → Prop) := {p : Sym2 (SimpleGraph I) //
      ∃ A B : SimpleGraph I, p = s(A,B) ∧ Disjoint A B ∧ A ⊔ B = G ∧ P A ∧ P B}

lemma pinned_parts (pin : G.edgeSet) (P : SimpleGraph I → Prop) :
    ((parts G P).filter fun X => pin∉X).card=Nat.card (unord G P) := by
  let S := (parts G P).filter fun X => pin∉X
  let f : ↥S → unord G P := fun x =>
    ⟨s(graph G x.val,graph G x.valᶜ),_,_,rfl,(graph_pair G _).1,(graph_pair G _).2,
      (parts_mem G P _).mp (mem_filter.mp x.property).1⟩
  have h : Function.Bijective f := by
    constructor
    · intro x y e
      have d : s(graph G x.val,graph G x.valᶜ)=s(graph G y.val,graph G y.valᶜ) :=
        congrArg Subtype.val e
      rcases Sym2.eq_iff.mp d with z|z
      · exact Subtype.ext (graph_inj G z.1)
      have ne := (mem_filter.mp x.property).2
      exact absurd ((graph_inj G z.1).symm ▸ mem_compl.mpr (mem_filter.mp y.property).2) ne
    rintro ⟨p,A,B,rfl,d,u,hA,hB⟩
    obtain ⟨X,rfl,rfl⟩ := recover G d u
    by_cases hx : pin∈X
    · refine ⟨⟨Xᶜ,mem_filter.mpr ⟨(parts_mem G _ _).mpr ⟨hB,by rwa [compl_compl]⟩,
        by simp [hx]⟩⟩,Subtype.ext ?_⟩
      change s(graph G Xᶜ,graph G (Xᶜ)ᶜ)=s(graph G X,graph G Xᶜ)
      rw [compl_compl,Sym2.eq_swap]
    exact ⟨⟨X,mem_filter.mpr ⟨(parts_mem G _ _).mpr ⟨hA,hB⟩,hx⟩⟩,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective f h),Nat.card_eq_fintype_card,Fintype.card_coe]

lemma trees [Nonempty I] (X : Finset G.edgeSet) :
    (graph G X).IsTree ↔ Q3798.cnt (family G) X=1 ∧ X.card+1=Fintype.card I := by
  rw [isTree_iff_connected_and_card,graph_size,Nat.card_eq_fintype_card,←(labels_size G X).2]
  by_cases h : X.card+1=Fintype.card I
  · simp only [h,and_true]
    have eq := quartic_incidence_connectivity_count G X
    rw [←h,pow_succ',←mul_assoc] at eq
    have t := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^X.card) eq
    omega
  simp [h]

lemma budget [Nonempty I] (X : Finset G.edgeSet) (one : Q3798.cnt (family G) X=1) :
    X.card+1≤Fintype.card I := by
  have eq := quartic_incidence_connectivity_count G X
  rw [one,one_mul] at eq
  have e : 2^(X.card+1) ≤ (2:ℕ)^Fintype.card I := by
    rw [eq,pow_succ']
    exact Nat.mul_le_mul_right _ (labels_size G X).1
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
end
end Q3798Graph

open Finset
set_option maxHeartbeats 4600000
set_option maxRecDepth 3600
namespace Q3798Graph
open Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

lemma noVertex (v : I) : Fintype.card {i : I // i≠v}=Fintype.card I-1 := by
  rw [Fintype.card_subtype_compl (fun i => i=v)]
  simp

lemma regular_count {d : ℕ} (h : G.IsRegularOfDegree d) :
    Fintype.card I*d=2*Fintype.card G.edgeSet := by
  have e := G.sum_degrees_eq_twice_card_edges
  simp_rw [h.degree_eq] at e
  rwa [sum_const,card_univ,smul_eq_mul,←edge_count] at e

lemma zero_count (X : Finset G.edgeSet) :
    ∑ v, (X.filter (fun e => v∈e.val)).card = 2*X.card := by
  have t (v : I) : (X.filter (fun e => v∈e.val)).card = ∑ e ∈ X, if v∈e.val then 1 else 0 := by
    simp only [sum_boole,Nat.cast_id]
  simp_rw [t]
  rw [sum_comm]
  have j (e : G.edgeSet) : (∑ v, if v∈e.val then 1 else 0)=2 := by
    obtain ⟨a,b,he,_,ne⟩ := ends G e
    rw [sum_boole,show (univ.filter fun i => i∈e.val)={a,b} by ext;simp [he,Sym2.mem_iff]]
    simp [ne]
  simp_rw [j]
  simp [mul_comm]

def oddSites := univ.filter fun i => bd G (enc univ) i≠0

lemma omissions (h : 4≤(oddSites G).card)
    (a b : Finset G.edgeSet) (ha : a∈family G) (hb : b∈family G) (d : a ⊆ bᶜ) :
    2 ≤ ((a∪b)ᶜ).card := by
  have e : enc (a∪b)ᶜ = enc (univ : Finset G.edgeSet)+enc a+enc b := by
    rw [enc_add]
    funext i
    by_cases k : i∈a
    · simp [enc,k,mem_compl.mp (d k)]
    simp [enc,k]
  have t : bd G (enc (a∪b)ᶜ)=bd G (enc univ) := by
    rw [e,bd_add,bd_add,(even_mem _ _).mp ha,(even_mem _ _).mp hb,add_zero,add_zero]
  let X := (a∪b)ᶜ
  have z : (oddSites G).card ≤ 2*X.card := by
    rw [←zero_count]
    calc
      _ = ∑ _i ∈ oddSites G, (1:ℕ) := by simp
      _ ≤ ∑ i ∈ oddSites G, (X.filter (fun e => i∈e.val)).card := by
        refine sum_le_sum fun i hi => ?_
        have u := (mem_filter.mp hi).2
        rw [←t,bd_count] at u
        by_contra! k
        exact u (by rw [show (X.filter fun e => i∈e.val).card=0 by omega,Nat.cast_zero])
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  change 2 ≤ X.card
  omega

abbrev Out (v : I) := {i : I // i≠v}
abbrev drop (v : I) : SimpleGraph (Out v) := G.induce {i | i≠v}

lemma drop_degree (h : G.IsRegularOfDegree 4) (v : I) (i : Out v) (a : G.Adj v i.val) :
    (drop G v).degree i=3 := by
  have q : ((drop G v).neighborFinset i).map (Function.Embedding.subtype (·≠v)) =
      (G.neighborFinset i.val).erase v := by
    ext j
    simp only [mem_map,Function.Embedding.coe_subtype,mem_neighborFinset,mem_erase]
    exact ⟨by rintro ⟨p,hp,rfl⟩;exact ⟨p.property,hp⟩,fun ⟨d,b⟩ => ⟨⟨j,d⟩,b,rfl⟩⟩
  have eq := congrArg Finset.card q
  rw [card_map,card_erase_of_mem (show v∈G.neighborFinset i.val from (G.mem_neighborFinset _ _).mpr a.symm),
    card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,h.degree_eq] at eq
  exact eq

lemma odd_drop (h : G.IsRegularOfDegree 4) (v : I) : 4≤(oddSites (drop G v)).card := by
  have sub : G.neighborFinset v ⊆ (oddSites (drop G v)).image Subtype.val := by
    intro j hj
    have a := (G.mem_neighborFinset _ _).mp hj
    let i : Out v := ⟨j,a.ne.symm⟩
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [bd_count]
    change (((star (drop G v) i).card : ℕ):F)≠0
    rw [card_star,drop_degree G h v i a]
    decide
  rw [←h.degree_eq v,←card_neighborFinset_eq_degree]
  exact (card_le_card sub).trans card_image_le

lemma drop_size (h : G.IsRegularOfDegree 4) (v : I) (n : 5≤Fintype.card I) :
    Fintype.card (drop G v).edgeSet + 2 = 2*Fintype.card (Out v) := by
  have e := regular_count G h
  rw [edge_count] at e
  rw [edge_count,noVertex]
  change (G.induce ({v}ᶜ : Set I)).edgeFinset.card+2=_
  rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet,h.degree_eq]
  omega
end
end Q3798Graph

theorem quartic_graph_partition_count {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (pin : G.edgeSet) (P : SimpleGraph I → Prop) :
    2*Nat.card (Q3798Graph.unord G P) = (Q3798Graph.parts G P).card := by
  rw [←Q3798Graph.pinned_parts G pin, Q3798Graph.halving pin (Q3798Graph.parts G P)
    (by intro X; simp [Q3798Graph.parts_mem,and_comm])]
