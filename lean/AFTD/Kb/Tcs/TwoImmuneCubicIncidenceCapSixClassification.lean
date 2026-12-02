import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneCubicIncidenceDegreeSixEdgeBound
import AFTD.Kb.Tcs.TwoImmuneFourVertexHasAtMostOneCubicNeighborOfIndependentNeighbors
import AFTD.Kb.Tcs.TwoImmuneFiveCubicNeighborsForceLargePartnerOrCompleteBlock
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_cubic_incidence_cap_six_classification

Topic: graphs   Node: 040aba9aabad

Provenance: original. Related work: OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384.

Let G be a finite 2-immune simple graph on at least five vertices with a bipartition P and its complement. Suppose every vertex of P has degree three and every vertex of its complement has degree at most six. Then the complement of P has exactly three vertices, P has either five or six vertices, and the open neighborhood of every vertex of P equals the whole complement.
-/

open Finset
open scoped Classical
noncomputable section
namespace ImmuneIncidence2092.Frame
variable {V : Type*} [Fintype V] [DecidableEq V] (p : Frame V)
theorem at_most_three : p.H.card ≤ 3 := by
  classical
  by_contra! h
  have four : p.H.card = 4 := le_antisymm (p.at_most_four h) h
  have six (w : V) (hw : w ∈ p.H) : (p.N w).card = 6 := (p.G.card_neighborFinset_eq_degree w).trans (p.high6 h hw)
  have ml := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges p.bip
  have mh := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' p.bip
  rw [Finset.sum_congr rfl p.cubic] at ml
  rw [Finset.sum_congr rfl (fun u hu => p.high6 h hu)] at mh
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at ml mh
  change p.H.card * 6 = _ at mh
  have eight : p.L.card = 8 := by omega
  obtain ⟨a,ah,b,bh,ab⟩ := Finset.one_lt_card.mp (by omega : 1 < p.H.card)
  let C : Finset V := {a,b}
  have cc : C.card = 2 := by simp [C,ab]
  have ch : C ⊆ p.H := Finset.insert_subset ah (Finset.singleton_subset_iff.mpr bh)
  have cover : p.N a ∪ p.N b = p.L := by
    apply Finset.Subset.antisymm (Finset.union_subset (p.highAdj ah) (p.highAdj bh))
    intro j jl
    by_contra bad
    have hh : p.N j ⊆ p.H \ C := by
      intro u un
      refine Finset.mem_sdiff.mpr ⟨p.lowAdj jl un,?_⟩
      intro uc
      simp only [C,Finset.mem_insert,Finset.mem_singleton] at uc
      rcases uc with rfl|rfl
      · exact bad (Finset.mem_union_left _ ((p.sym j u).mpr un))
      · exact bad (Finset.mem_union_right _ ((p.sym j u).mpr un))
    have l := Finset.card_le_card hh
    rw [Finset.card_sdiff_of_subset ch,cc,four,p.G.card_neighborFinset_eq_degree,p.cubic j jl] at l
    omega
  let B := p.common a b
  have bc : B.card = 4 := by
    have e := Finset.card_union_add_card_inter (p.N a) (p.N b)
    rw [cover,eight,six a ah,six b bh] at e
    dsimp [B,common]; omega
  apply p.no_shore ch (Finset.inter_subset_left.trans (p.highAdj ah)) (C := C) (B := B)
    ⟨a,by simp [C]⟩ (by omega)
  · intro u hu
    have bu : B ⊆ p.N u := by
      simp only [C,Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact Finset.inter_subset_left
      · exact Finset.inter_subset_right
    rw [Finset.card_sdiff_of_subset bu,six u (ch hu),bc]
  · intro x xh xc
    let K := insert x C
    have kc : K.card = 3 := by simp [K,xc,cc]
    have kh : K ⊆ p.H := Finset.insert_subset xh ch
    obtain ⟨y,yh,yk⟩ : ∃ y ∈ p.H, y ∉ K := by
      by_contra! same; have le := Finset.card_le_card (show p.H ⊆ K from fun y hy => same y hy); omega
    have inc : p.N x ∩ B ⊆ p.L \ p.N y := by
      intro j hj
      obtain ⟨jx,jb⟩ := Finset.mem_inter.mp hj
      have jl := p.highAdj xh jx
      refine Finset.mem_sdiff.mpr ⟨jl,fun jy => ?_⟩
      have sa : C ⊆ p.N j := by
        have t := Finset.mem_inter.mp jb
        have a0 := (p.sym j a).mp t.1; have b0 := (p.sym j b).mp t.2
        exact Finset.insert_subset a0 (Finset.singleton_subset_iff.mpr b0)
      have sub : insert y K ⊆ p.N j :=
        Finset.insert_subset ((p.sym j y).mp jy) (Finset.insert_subset ((p.sym j x).mp jx) sa)
      have le := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem yk,kc,p.G.card_neighborFinset_eq_degree,p.cubic j jl] at le
      omega
    have le := Finset.card_le_card inc
    rw [Finset.card_sdiff_of_subset (p.highAdj yh),eight,six y yh] at le
    exact le
  · intro j jb
    exact ⟨a,Finset.mem_inter.mpr ⟨(p.sym j a).mp (Finset.mem_inter.mp jb).1,by simp [C]⟩⟩
  · exact p.small_full (by omega)
end ImmuneIncidence2092.Frame
end

open scoped Classical in
theorem two_immune_cubic_incidence_cap_six_classification {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (immune : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (P : Finset V) (bip : G.IsBipartiteWith (P : Set V) ((Pᶜ : Finset V) : Set V))
    (cubic : ∀ u ∈ P, G.degree u = 3) (cap : ∀ v ∈ Pᶜ, G.degree v ≤ 6) :
    Pᶜ.card = 3 ∧ (P.card = 5 ∨ P.card = 6) ∧ ∀ u ∈ P, G.neighborFinset u = Pᶜ := by
  classical
  let p : ImmuneIncidence2092.Frame V := ⟨G,P,bip,immune,hn,cubic,cap⟩
  obtain ⟨u,hu⟩ : p.L.Nonempty := by
    obtain ⟨v,_⟩ := Finset.card_pos.mp (by simpa using (by omega : 0 < Fintype.card V) : 0 < (Finset.univ : Finset V).card)
    by_cases vl : v ∈ p.L
    · exact ⟨v,vl⟩
    · have vh := Finset.mem_compl.mpr vl
      have d := p.high5 vh
      have e : (p.N v).card = p.G.degree v := p.G.card_neighborFinset_eq_degree v
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (p.N v).card)
      exact ⟨j,p.highAdj vh hj⟩
  have up := p.at_most_three
  have lo := Finset.card_le_card (p.lowAdj hu)
  have ed (x : V) (xl : x ∈ p.L) : (p.N x).card = 3 := (p.G.card_neighborFinset_eq_degree x).trans (p.cubic x xl)
  have eu := ed u hu
  have eq3 : p.H.card = 3 := by omega
  have allN (x : V) (xl : x ∈ p.L) : p.N x = p.H :=
    Finset.eq_of_subset_of_card_le (p.lowAdj xl) (by rw [eq3,ed x xl])
  obtain ⟨v,vh⟩ := Finset.card_pos.mp (by omega : 0 < p.H.card)
  have allL : p.N v = p.L := by
    apply Finset.Subset.antisymm (p.highAdj vh)
    intro x xl; exact (p.sym x v).mpr ((allN x xl).symm ▸ vh)
  have deg : p.L.card = p.G.degree v := allL ▸ p.G.card_neighborFinset_eq_degree v
  have d5 := p.high5 vh; have d6 := p.cap v vh
  refine ⟨eq3,?_,allN⟩
  change p.L.card = 5 ∨ p.L.card = 6
  omega
