import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarDenseNeighborsPure
import AFTD.Kb.Tcs.EvenLinkedDoubleStarDenseSpanning
import AFTD.Kb.Tcs.EvenLinkedDoubleStarForestSeparateLeafCount
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine
import AFTD.Kb.Tcs.EvenLinkedDoubleStarRamseyNumberGe
import AFTD.Kb.Tcs.EvenLinkedDoubleStarReservedCycleUpper
import AFTD.Kb.Tcs.EvenLinkedDoubleStarSmallerArmSubgraph
import AFTD.Kb.Tcs.EvenLinkedDoubleStarSurplusCut
import AFTD.Kb.Tcs.EvenLinkedDoubleStarUnpolarizedRootPath
import AFTD.Kb.Tcs.EvenLinkedDoubleStarUnrestrictedSpineRecurrence
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty
import AFTD.Kb.Tcs.SimpleGraphRamseyPropertyMono
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# even_linked_double_star_four_input_reduction

Topic: combinatorics   Node: b71755774d0e

Provenance: original. Related work: Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4. The earlier linked-star upper and two-leaf results are Theorems 1.5 and 1.6 of https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p385.pdf. The one-sided bipartite path hypothesis follows by adding a universal column in the bipartite cycle theorem of https://www.sciencedirect.com/science/article/pii/0095895681900502. The marked cycle inequality is a consequence of the weighted graph theorem in https://arxiv.org/abs/2603.18536. The extremal broom bound used in the high-degree reduction is Lemma 20 of the linked-star source. Appendix A supplies the six-vertex spine case. The four-vertex case is Lemma 4.1 of https://old.renyi.hu/~p_erdos/1976-13.pdf.

Let T(p,n,m) be the even-linked double star with a spine of 2p vertices, n additional leaves at one end and m at the other. Write R(p,n,m) for its two-color diagonal Ramsey number and let F(p,n,m)=max(2n+2p−1,n+2m+3p−1). Assume the diagonal Ramsey number of C₂ₖ is at most 3k−1 for every k≥3. Assume R(q,a,b)=F(q,a,b) for every q≥2 and a≥b≥2 satisfying q≤3. Assume the following for all natural N and all simple graphs K on Fin N, for all disjoint row and column sets S,H and all k,δ with |S|=k+1≤δ, |H|+1≤2δ and each row having at least δ neighbors in H. There is an ordering of all k+1 vertices of S and an ordered list of k distinct vertices of H such that each listed column is K-adjacent to the two consecutive rows at its position. Assume for each t≥3, every finite W⊆Fin N for any natural N, every simple graph on the vertex type W and every subset D of W, that if every simple cycle contains fewer than t vertices of D, then the sum of the degrees over D is at most (t−1)|W|. Then R(p,n,m)=F(p,n,m) for every p≥2 and n≥m≥2.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators

private def ds1321_late_even_linked_double_star_four_input_reduction_0_cw (N a b : ℕ) : ℕ :=
  if a ≤ b then b-a else N-a+b

private def ds1321_late_even_linked_double_star_four_input_reduction_1_gap {V : Type*} (r : V → ℕ) (N : ℕ) (s : Bool) (u v : V) : ℕ :=
  if s then ds1321_late_even_linked_double_star_four_input_reduction_0_cw N (r u) (r v) else ds1321_late_even_linked_double_star_four_input_reduction_0_cw N (r v) (r u)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_2_gap_inj {V : Type*} {r : V → ℕ} {B : Finset V} {N : ℕ}
    (bound : ∀ x∈B, r x < N) (inj : Set.InjOn r (B : Set V))
    (s : Bool) {u v w : V} (hu : u∈B) (hv : v∈B) (hw : w∈B)
    (e : ds1321_late_even_linked_double_star_four_input_reduction_1_gap r N s u v = ds1321_late_even_linked_double_star_four_input_reduction_1_gap r N s u w) : v=w := by
  apply inj hv hw
  have bu := bound u hu
  have bv := bound v hv
  have bw := bound w hw
  cases s <;> simp only [ds1321_late_even_linked_double_star_four_input_reduction_1_gap, Bool.false_eq_true, if_false, if_true, ds1321_late_even_linked_double_star_four_input_reduction_0_cw] at e <;>
    split_ifs at e <;> omega

private def ds1321_late_even_linked_double_star_four_input_reduction_3_good {V : Type*} (G : SimpleGraph V) (B : Finset V) (r : V → ℕ)
    (c : ℕ) (s : Bool) (u v : V) : Prop :=
  ∃ L : List V, L.length=c ∧ (u::v::L).Nodup ∧ (u::v::L).IsChain G.Adj ∧
    (∀ w∈u::v::L, w∈B) ∧
    ∀ w∈v::L, ds1321_late_even_linked_double_star_four_input_reduction_1_gap r B.card s u v ≤ ds1321_late_even_linked_double_star_four_input_reduction_1_gap r B.card s u w

private theorem ds1321_late_even_linked_double_star_four_input_reduction_4_good_adj {V : Type*} {G : SimpleGraph V} {B : Finset V} {r : V → ℕ}
    {c s u v} (h : ds1321_late_even_linked_double_star_four_input_reduction_3_good G B r c s u v) : G.Adj u v := by
  obtain ⟨L, _, _, ch, _, _⟩ := h
  exact (List.isChain_cons_cons.mp ch).1

private theorem ds1321_late_even_linked_double_star_four_input_reduction_5_heavy_row {V : Type*} (B : Finset V) (f : V → ℕ) (j : ℕ)
    (h : B.card*j < ∑ u∈B, f u) : ∃ u∈B, j < f u := by
  by_contra! none
  have le := Finset.sum_le_sum none
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at le
  omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_6_gap_nest {V : Type*} {r : V → ℕ} {B : Finset V} {N : ℕ}
    (bound : ∀ x∈B, r x < N) (s : Bool) {u x w : V} (hu : u∈B) (hx : x∈B) (hw : w∈B)
    (lt : ds1321_late_even_linked_double_star_four_input_reduction_1_gap r N s u x < ds1321_late_even_linked_double_star_four_input_reduction_1_gap r N s u w) :
    ds1321_late_even_linked_double_star_four_input_reduction_1_gap r N (!s) x u ≤ ds1321_late_even_linked_double_star_four_input_reduction_1_gap r N (!s) x w := by
  have bu := bound u hu
  have bx := bound x hx
  have bw := bound w hw
  cases s <;> simp [ds1321_late_even_linked_double_star_four_input_reduction_1_gap, ds1321_late_even_linked_double_star_four_input_reduction_0_cw] at lt ⊢ <;> split_ifs at * <;> omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_7_good_step {V : Type*} {G : SimpleGraph V} {B : Finset V} {r : V → ℕ}
    (bound : ∀ w∈B, r w < B.card) {c s u v x}
    (old : ds1321_late_even_linked_double_star_four_input_reduction_3_good G B r c s u v) (hx : x∈B) (edge : G.Adj u x)
    (lt : ds1321_late_even_linked_double_star_four_input_reduction_1_gap r B.card s u x < ds1321_late_even_linked_double_star_four_input_reduction_1_gap r B.card s u v) :
    ds1321_late_even_linked_double_star_four_input_reduction_3_good G B r (c+1) (!s) x u := by
  obtain ⟨L,len,nd,ch,inside,gap⟩ := old
  have hu := inside u (by simp)
  have fresh : x ∉ u::v::L := by
    intro h
    rcases List.mem_cons.mp h with e|h
    · exact edge.ne e.symm
    · exact (not_lt_of_ge (gap x h)) lt
  refine ⟨v::L, by simp [len], List.nodup_cons.mpr ⟨fresh,nd⟩,
    List.isChain_cons_cons.mpr ⟨edge.symm,ch⟩, ?_, ?_⟩
  · intro w h
    rcases List.mem_cons.mp h with rfl|h
    · exact hx
    · exact inside _ h
  · intro w h
    rcases List.mem_cons.mp h with rfl|h
    · exact le_rfl
    · exact ds1321_late_even_linked_double_star_four_input_reduction_6_gap_nest bound s hu hx (inside w (List.mem_cons_of_mem _ h)) (lt_of_lt_of_le lt (gap w h))

private theorem ds1321_late_even_linked_double_star_four_input_reduction_8_many_good {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : V → ℕ) (bound : ∀ w∈B, r w < B.card) (inj : Set.InjOn r (B : Set V)) (c : ℕ) :
    ∃ s : Bool, (∑ u∈B, (B.filter (G.Adj u)).card) ≤
      c * B.card + ∑ u∈B, (B.filter (ds1321_late_even_linked_double_star_four_input_reduction_3_good G B r c s u)).card := by
  classical
  induction c with
  | zero =>
    refine ⟨true, ?_⟩
    simp only [Nat.zero_mul, Nat.zero_add]
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hv,edge⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hv, [], rfl, ?_, ?_, ?_, ?_⟩
    · simpa using edge.ne
    · simpa using edge
    · simpa using And.intro hu hv
    · simp
  | succ c ih =>
    obtain ⟨s,hs⟩ := ih
    let Q := ds1321_late_even_linked_double_star_four_input_reduction_3_good G B r c s
    let T := ds1321_late_even_linked_double_star_four_input_reduction_3_good G B r (c+1) (!s)
    have row (u : V) (hu : u∈B) :
        (B.filter (Q u)).card ≤ 1 + (B.filter (fun x => T x u)).card := by
      let A := B.filter (Q u)
      change A.card ≤ _
      by_cases ne : A.Nonempty
      · obtain ⟨v,hv,mx⟩ := A.exists_max_image (ds1321_late_even_linked_double_star_four_input_reduction_1_gap r B.card s u) ne
        obtain ⟨hvB,ov⟩ := Finset.mem_filter.mp hv
        have sub : A.erase v ⊆ B.filter (fun x => T x u) := by
          intro x hx
          obtain ⟨nx,hx⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxB,ox⟩ := Finset.mem_filter.mp hx
          have lt := lt_of_le_of_ne (mx x hx) (fun eq => nx (ds1321_late_even_linked_double_star_four_input_reduction_2_gap_inj bound inj s hu hxB hvB eq))
          exact Finset.mem_filter.mpr ⟨hxB,ds1321_late_even_linked_double_star_four_input_reduction_7_good_step bound ov hxB (ds1321_late_even_linked_double_star_four_input_reduction_4_good_adj ox) lt⟩
        have card := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem hv] at card
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne]; simp
    have sum := Finset.sum_le_sum row
    rw [Finset.sum_add_distrib] at sum
    have swap : (∑ u∈B, (B.filter (fun x => T x u)).card) = ∑ u∈B, (B.filter (T u)).card :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow T (s:=B) (t:=B)).symm
    rw [swap] at sum
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at sum
    refine ⟨!s, ?_⟩
    change _ ≤ (c+1)*B.card + ∑ u∈B, (B.filter (T u)).card
    change _ ≤ c*B.card + ∑ u∈B, (B.filter (Q u)).card at hs
    rw [Nat.add_mul, one_mul]; omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_9_broom_copy_of_degree_sum {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t m : ℕ) (ht : 1 ≤ t) (hm : 2 ≤ m) (B : Finset V)
    (dense : B.card*(m+t-2) < ∑ b ∈ B, (B.filter (G.Adj b)).card) :
    ∃ z x : V, ∃ P : List V, ∃ M : Finset V, P.length=t ∧ P.Nodup ∧ P.IsChain G.Adj ∧
      P.head?=some z ∧ P.getLast?=some x ∧ (∀ v∈P, v∈B) ∧ m≤M.card ∧ M⊆B ∧
      ∀ v∈M, v∉P ∧ G.Adj z v := by
  classical
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨u,hu,degree⟩ := ds1321_late_even_linked_double_star_four_input_reduction_5_heavy_row B _ _ dense
      refine ⟨u,u,[u],B.filter (G.Adj u), rfl, by simp, by simp, rfl, rfl, ?_, by omega,
        Finset.filter_subset _ _, ?_⟩
      · simpa using hu
      · intro v hv
        have edge := (Finset.mem_filter.mp hv).2
        exact ⟨by simpa using edge.ne.symm,edge⟩
    | succ c =>
      let r (v : V) := if hv : v∈B then ((Fintype.equivFin ↥B) ⟨v,hv⟩).val else 0
      have bound (w : V) (hw : w∈B) : r w < B.card := by
        simpa [r,hw] using ((Fintype.equivFin ↥B) ⟨w,hw⟩).isLt
      have inj : Set.InjOn r (B : Set V) := by
        intro x hx y hy e
        change x∈B at hx
        change y∈B at hy
        have ee : (Fintype.equivFin ↥B) ⟨x,hx⟩ = (Fintype.equivFin ↥B) ⟨y,hy⟩ := Fin.ext (by simpa [r,hx,hy] using e)
        exact congrArg Subtype.val ((Fintype.equivFin ↥B).injective ee)
      obtain ⟨s,hs⟩ := ds1321_late_even_linked_double_star_four_input_reduction_8_many_good G B r bound inj c
      let Q := ds1321_late_even_linked_double_star_four_input_reduction_3_good G B r c s
      have hi : B.card*m < ∑ u∈B, (B.filter (Q u)).card := by
        change _ ≤ _ + ∑ u∈B, (B.filter (Q u)).card at hs
        rw [show m+(c+1+1)-2=m+c by omega,Nat.mul_add,Nat.mul_comm B.card c] at dense
        omega
      obtain ⟨u,hu,du⟩ := ds1321_late_even_linked_double_star_four_input_reduction_5_heavy_row B _ _ hi
      let A := B.filter (Q u)
      change m < A.card at du
      have ne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v,hv,mx⟩ := A.exists_max_image (ds1321_late_even_linked_double_star_four_input_reduction_1_gap r B.card s u) ne
      obtain ⟨hvB,ov⟩ := Finset.mem_filter.mp hv
      obtain ⟨L,len,nd,ch,inside,gap⟩ := ov
      let P := u::v::L
      refine ⟨u,P.getLast (by simp [P]),P,A.erase v,by simp [P,len],nd,ch,rfl,
        List.getLast?_eq_getLast_of_ne_nil _,inside,?_,(Finset.erase_subset _ _).trans (Finset.filter_subset _ _),?_⟩
      · rw [Finset.card_erase_of_mem hv]; omega
      · intro x hx
        obtain ⟨nx,hx⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxB,ox⟩ := Finset.mem_filter.mp hx
        have lt := lt_of_le_of_ne (mx x hx) (fun eq => nx (ds1321_late_even_linked_double_star_four_input_reduction_2_gap_inj bound inj s hu hxB hvB eq))
        have edge := ds1321_late_even_linked_double_star_four_input_reduction_4_good_adj ox
        refine ⟨?_,edge⟩
        intro h
        rcases List.mem_cons.mp h with e|h
        · exact edge.ne e.symm
        · exact (not_lt_of_ge (gap x h)) lt

private theorem ds1321_late_even_linked_double_star_four_input_reduction_10_clique_copy {V U : Type*} [Fintype U] (F : SimpleGraph U)
    (G : SimpleGraph V) (K : Finset V) (size : Fintype.card U ≤ K.card) (cl : G.IsClique (K : Set V)) :
    F.IsContained G := by
  classical
  obtain ⟨f⟩ : Nonempty (U ↪ ↥K) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  let e := f.trans (Function.Embedding.subtype _)
  refine ⟨⟨⟨e,?_⟩,e.injective⟩⟩
  intro i j h; exact cl (f i).property (f j).property (fun he => h.ne (e.injective he))

private def ds1321_late_even_linked_double_star_four_input_reduction_11_clique_in {V : Type*} (G : SimpleGraph V) (a : ℕ) (S : Finset V) : Prop :=
  ∃ K ⊆ S, a ≤ K.card ∧ G.IsClique (K : Set V)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_12_clique_enlarge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : ℕ)
    {R S : Finset V} (x : V) (xs : x∈S) (sub : R⊆S.erase x) (ed : ∀ v∈R, G.Adj x v) :
    ds1321_late_even_linked_double_star_four_input_reduction_11_clique_in G a R → ds1321_late_even_linked_double_star_four_input_reduction_11_clique_in G (a+1) S := by
  rintro ⟨K,hK,hc,cl⟩
  have xK : x∉K := fun h => (Finset.mem_erase.mp (sub (hK h))).1 rfl
  refine ⟨insert x K,Finset.insert_subset xs (hK.trans (sub.trans (Finset.erase_subset ..))),?_,?_⟩
  · rw [Finset.card_insert_of_notMem xK]; omega
  · rw [Finset.coe_insert]; exact cl.insert fun v hv _ => ed v (hK hv)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_13_finite_ramsey {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (a b : ℕ) : ∀ S : Finset V, 2^(a+b) ≤ S.card →
    ds1321_late_even_linked_double_star_four_input_reduction_11_clique_in G a S ∨ ds1321_late_even_linked_double_star_four_input_reduction_11_clique_in Gᶜ b S := by
  classical
  have mono (K : SimpleGraph V) (j : ℕ) {R S : Finset V} (sub : R⊆S) :
      ds1321_late_even_linked_double_star_four_input_reduction_11_clique_in K j R → ds1321_late_even_linked_double_star_four_input_reduction_11_clique_in K j S := fun ⟨X,hX,sz,cl⟩ => ⟨X,hX.trans sub,sz,cl⟩
  induction a generalizing b with
  | zero => exact fun S _ => Or.inl ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | succ a ia =>
    induction b with
    | zero => exact fun S _ => Or.inr ⟨∅,Finset.empty_subset _,by simp,by simp⟩
    | succ b ib =>
      intro S hS
      let c := 2^(a+b+1)
      have size : 2*c ≤ S.card := by
        dsimp [c]; have eq : a+1+(b+1)=(a+b+1)+1 := by omega
        rw [eq,pow_succ,Nat.mul_comm] at hS; exact hS
      have pos : 0 < c := by dsimp [c]; positivity
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      let D := S.erase x
      let R := D.filter (G.Adj x)
      let B := D.filter (fun v => ¬G.Adj x v)
      have parts : R.card+B.card=S.card-1 := by
        rw [show R.card+B.card=D.card from Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x),Finset.card_erase_of_mem hx]
      by_cases red : c ≤ R.card
      · rcases ia (b+1) R (by simpa [c,Nat.add_assoc] using red) with h|h
        · exact Or.inl (ds1321_late_even_linked_double_star_four_input_reduction_12_clique_enlarge G a x hx (Finset.filter_subset ..)
            (fun _ hv => (Finset.mem_filter.mp hv).2) h)
        · exact Or.inr (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
      · have blue : 2^(a+1+b) ≤ B.card := by
          rw [show a+1+b=a+b+1 by omega]; change c ≤ B.card; omega
        rcases ib B blue with h|h
        · exact Or.inl (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
        · exact Or.inr (ds1321_late_even_linked_double_star_four_input_reduction_12_clique_enlarge Gᶜ b x hx (Finset.filter_subset ..) (by
            intro v hv; obtain ⟨vd,neg⟩ := Finset.mem_filter.mp hv
            exact ⟨(Finset.mem_erase.mp vd).1.symm,neg⟩) h)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_14_at_ramsey {U : Type*} [Fintype U] (F : SimpleGraph U) :
    simple_graph_ramsey_property F F (simple_graph_ramsey_number F F) := by
  let a := Fintype.card U
  let N := 2^(a+a)
  have existsN : {N : ℕ | 0 < N ∧ simple_graph_ramsey_property F F N}.Nonempty := by
    refine ⟨N,by dsimp [N]; positivity,?_⟩
    intro G
    rcases ds1321_late_even_linked_double_star_four_input_reduction_13_finite_ramsey G a a Finset.univ (by simp [N]) with ⟨K,_,sz,cl⟩|⟨K,_,sz,cl⟩
    · exact Or.inl (ds1321_late_even_linked_double_star_four_input_reduction_10_clique_copy F G K sz cl)
    · exact Or.inr (ds1321_late_even_linked_double_star_four_input_reduction_10_clique_copy F Gᶜ K sz cl)
  exact (Nat.sInf_mem existsN).2

private theorem ds1321_late_even_linked_double_star_four_input_reduction_15_ramsey_subset {U V : Type*} [Fintype U] [DecidableEq V] (F : SimpleGraph U)
    (G : SimpleGraph V) (S : Finset V) (h : simple_graph_ramsey_number F F ≤ S.card) :
    (∃ f : F.Copy G, ∀ u, f u∈S) ∨ (∃ f : F.Copy Gᶜ, ∀ u, f u∈S) := by
  classical
  let e : Fin S.card ↪ V := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (i) : e i ∈ S := Subtype.property _
  let H := G.comap e
  rcases simple_graph_ramsey_property_mono F F h (ds1321_late_even_linked_double_star_four_input_reduction_14_at_ramsey F) H with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · let g : H.Copy G := ⟨⟨e,fun h => h⟩,e.injective⟩
    exact Or.inl ⟨g.comp f,fun _ => mem _⟩
  · let g : Hᶜ.Copy Gᶜ := ⟨⟨e,fun h => ⟨fun eq => h.ne (e.injective eq),h.2⟩⟩,e.injective⟩
    exact Or.inr ⟨g.comp f,fun _ => mem _⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_16_cycle_order {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (S : Finset V) (hs : simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) ≤ S.card) :
    ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ S ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i)))) := by
  have adj {j : ℕ} (hj : 2 ≤ j) (i : Fin j) : (cycleGraph j).Adj i (finRotate _ i) := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ n =>
        rw [cycleGraph_adj,finRotate_apply]
        exact Or.inr (by abel)
  have pack (K : SimpleGraph V) (f : (cycleGraph (2*k)).Copy K) (mem : ∀ u, f u∈S) :
      ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ S ∧ ∀ i, K.Adj (Z i) (Z (finRotate _ i)) := by
    refine ⟨⟨f,f.injective⟩,?_,fun i => f.toHom.map_rel' (adj (by omega) i)⟩
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx; exact mem i
  rcases ds1321_late_even_linked_double_star_four_input_reduction_15_ramsey_subset (cycleGraph (2*k)) G S hs with ⟨f,hf⟩|⟨f,hf⟩
  · obtain ⟨Z,sub,ed⟩ := pack G f hf; exact ⟨Z,sub,Or.inl ed⟩
  · obtain ⟨Z,sub,ed⟩ := pack Gᶜ f hf; exact ⟨Z,sub,Or.inr ed⟩

private def ds1321_late_even_linked_double_star_four_input_reduction_17_formula (p n m : ℕ) : ℕ := max (2*n+2*p-1) (n+2*m+3*p-1)

private def ds1321_late_even_linked_double_star_four_input_reduction_18_pair {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ r b : V, ∃ A : Finset V, A.card=n+1 ∧ (∀ a∈A, G.Adj r a) ∧ (∀ a∈A, Gᶜ.Adj b a)

private def ds1321_late_even_linked_double_star_four_input_reduction_19_target {V : Type*} (G : SimpleGraph V) (p n m : ℕ) : Prop :=
  (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ

private noncomputable def ds1321_late_even_linked_double_star_four_input_reduction_20_R (p n m : ℕ) := simple_graph_ramsey_number
  (even_linked_double_star p n m) (even_linked_double_star p n m)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_21_R_mono (p n m M : ℕ) (hm : m ≤ M) : ds1321_late_even_linked_double_star_four_input_reduction_20_R p n m ≤ ds1321_late_even_linked_double_star_four_input_reduction_20_R p n M := by
  let U := even_linked_double_star p n M
  let K := simple_graph_ramsey_number U U
  have pos : 0 < K := by
    let D := {r : ℕ | 0 < r ∧ simple_graph_ramsey_property U U r}
    have nonempty : D.Nonempty := by
      refine ⟨max 1 K,by omega,?_⟩
      exact simple_graph_ramsey_property_mono U U (le_max_right ..) (ds1321_late_even_linked_double_star_four_input_reduction_14_at_ramsey U)
    exact (Nat.sInf_mem nonempty).1
  apply Nat.sInf_le
  refine ⟨pos,?_⟩
  intro G; have sub := even_linked_double_star_smaller_arm_subgraph p n m M hm
  exact (ds1321_late_even_linked_double_star_four_input_reduction_14_at_ramsey U G).imp sub.trans sub.trans

private def ds1321_late_even_linked_double_star_four_input_reduction_22_pred (p n m : ℕ) := max (2*n+2*p-1) (n+2*m+3*p-1)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_23_two_base_rows
    (cycles : ∀ k : ℕ, 3 ≤ k →
      simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) ≤ 3*k-1)
    (base : ∀ p n m : ℕ, 2 ≤ p → 2 ≤ m → m ≤ n → p ≤ 3 →
      simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m) = ds1321_late_even_linked_double_star_four_input_reduction_22_pred p n m)
    (critical : ∀ p n m : ℕ, 2 ≤ m → 4 ≤ p → 2*m+p-1 ≤ n → n ≤ 2*m+p+1 →
      ∀ G : SimpleGraph (Fin (ds1321_late_even_linked_double_star_four_input_reduction_22_pred p n m)),
        (even_linked_double_star (p-1) (n+1) m).IsContained G →
        (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ) :
    ∀ p n m : ℕ, 2 ≤ p → 2 ≤ m → m ≤ n →
      simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m) = ds1321_late_even_linked_double_star_four_input_reduction_22_pred p n m := by
  classical
  intro p
  induction p using Nat.strong_induction_on with
  | h p ip =>
    have work (q : ℕ) : ∀ n m, n-m=q → 2 ≤ p → 2 ≤ m → m ≤ n →
        simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m) = ds1321_late_even_linked_double_star_four_input_reduction_22_pred p n m := by
      induction q using Nat.strong_induction_on with
      | h q iq =>
        intro n m hq hp hm hmn
        by_cases short : p ≤ 3
        · exact base p n m hp hm hmn short
        apply le_antisymm _ (even_linked_double_star_ramsey_number_ge p n m hmn (by omega))
        by_cases low : n ≤ 2*m+p-2
        · have boundStep := even_linked_double_star_unrestricted_spine_recurrence p n m (by omega) hm hmn
          have old := ip (p-1) (by omega) (n+2) m (by omega) hm (by omega)
          have cy := cycles (p-1) (by omega)
          dsimp only [ds1321_late_even_linked_double_star_four_input_reduction_22_pred] at old ⊢
          change simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m) ≤ _ at boundStep
          apply boundStep.trans
          rw [old]
          omega
        · by_cases high : 2*m+p+2 ≤ n
          · have next := iq (n-(m+1)) (by omega) n (m+1) rfl hp (by omega) (by omega)
            have order := ds1321_late_even_linked_double_star_four_input_reduction_21_R_mono p n m (m+1) (by omega)
            dsimp only [ds1321_late_even_linked_double_star_four_input_reduction_20_R] at order
            apply order.trans; rw [next]; dsimp [ds1321_late_even_linked_double_star_four_input_reduction_22_pred]; omega
          · let N := ds1321_late_even_linked_double_star_four_input_reduction_22_pred p n m
            let U := even_linked_double_star (p-1) (n+1) m
            have old := ip (p-1) (by omega) (n+1) m (by omega) hm (by omega)
            have has : simple_graph_ramsey_number U U ≤ N := by
              change simple_graph_ramsey_number (even_linked_double_star (p-1) (n+1) m) _ ≤ ds1321_late_even_linked_double_star_four_input_reduction_22_pred p n m
              rw [old]; dsimp [ds1321_late_even_linked_double_star_four_input_reduction_22_pred]; omega
            apply Nat.sInf_le
            have pos : 0<N := by dsimp [N,ds1321_late_even_linked_double_star_four_input_reduction_22_pred]; omega
            refine ⟨pos,?_⟩
            intro G
            have go := critical p n m hm (by omega) (by omega) (by omega)
            rcases simple_graph_ramsey_property_mono U U has (ds1321_late_even_linked_double_star_four_input_reduction_14_at_ramsey U) G with red|blue
            · exact go G red
            · have h := go Gᶜ blue
              exact h.elim Or.inr (fun h₂ => Or.inl (Eq.mp (congrArg
                (fun K : SimpleGraph (Fin N) => (even_linked_double_star p n m).IsContained K) (compl_compl G)) h₂))
    exact fun n m hp hm hnm => work (n-m) n m rfl hp hm hnm

private def ds1321_late_even_linked_double_star_four_input_reduction_24_broom_density (V : Type*) [DecidableEq V] (m : ℕ) : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ), 1 ≤ t → ∀ B : Finset V,
    B.card*(m+t-2) < ∑ b ∈ B, (B.filter (G.Adj b)).card →
      ∃ z x : V, ∃ P : List V, ∃ M : Finset V, P.length=t ∧ P.Nodup ∧ P.IsChain G.Adj ∧
        P.head?=some z ∧ P.getLast?=some x ∧ (∀ v∈P, v∈B) ∧ m≤M.card ∧ M⊆B ∧ ∀ v∈M, v∉P ∧ G.Adj z v

private def ds1321_late_even_linked_double_star_four_input_reduction_25_marked_bound (V : Type*) [DecidableEq V] : Prop :=
  ∀ (t : ℕ), 3 ≤ t → ∀ (W : Finset V) (K : SimpleGraph ↥W) [DecidableRel K.Adj] (D : Finset ↥W),
    (∀ v, ∀ c : K.Walk v v, c.IsCycle → (c.support.toFinset∩D).card < t) →
      (∑ b ∈ D, K.degree b) ≤ (t-1)*Fintype.card ↥W

private theorem ds1321_late_even_linked_double_star_four_input_reduction_26_associate (n p t : ℕ) (h : t < p) : n+(2*p-t-1)=n+2*p-t-1 := by omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_27_density_contradiction (p m t n a b : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) (ht : 1 ≤ t) (tp : t < p)
    (hn : n ≥ 2*m+p-1) (ha : a=n+2*p-t-1) (hb : max n (2*m+p)+t-1 ≤ b) :
    a*(m+t-1)+b*(m+t-2) < b*b := by
  let z := max n (2*m+p)
  have zp : 2*m+p ≤ z := le_max_right .. 
  have zn : n ≤ z := le_max_left .. 
  have zt : 1 ≤ z+t := by omega
  have eb : z+t-1 ≤ b := hb
  have la : a ≤ z+2*p-t-1 := by omega
  have ld : 1 ≤ z+2*p-t := by omega
  have coef : z-m+1 ≤ b-(m+t-2) := by omega
  have mult := Nat.mul_le_mul eb coef
  have mult' := Nat.mul_le_mul_right (m+t-1) la
  have conflict : (z+2*p-t-1)*(m+t-1) < (z+t-1)*(z-m+1) := by
    zify [show t ≤ z+2*p by omega,ld,zt,show 1 ≤ m+t by omega,show m ≤ z by omega] at *
    have hprod : 0 ≤ ((z:ℤ)-2*m-p)*((z:ℤ)+p+1) := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg ((p:ℤ)-t)]
  have bd : m+t-2 ≤ b := by omega
  have eq : b*(m+t-2)+b*(b-(m+t-2))=b*b := by rw [←Nat.mul_add]; congr 1; omega
  omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_28_dense_or_root {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n m t : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) (ht : 1 ≤ t) (tp : t < p) (hn : n ≥ 2*m+p-1)
    (A B : Finset V) (ha : A.card=n+2*p-t-1) (hb : max n (2*m+p)+t-1 ≤ B.card) (ab : Disjoint A B)
    (deg : ∀ b∈B, B.card ≤ ((A∪B).filter (G.Adj b)).card) :
    B.card*(m+t-2) < ∑ b ∈ B, (B.filter (G.Adj b)).card ∨ ∃ y∈A, m+t ≤ (B.filter (G.Adj y)).card := by
  classical
  by_contra! bad
  obtain ⟨inside,no⟩ := bad
  have split (b : V) : ((A∪B).filter (G.Adj b)).card=(A.filter (G.Adj b)).card+(B.filter (G.Adj b)).card := by
    rw [Finset.filter_union,Finset.card_union_of_disjoint (ab.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
  have lower : B.card*B.card ≤ (∑ b ∈ B, (A.filter (G.Adj b)).card)+(∑ b ∈ B, (B.filter (G.Adj b)).card) := by
    have h := Finset.sum_le_sum (s:=B) (f:=fun _ => B.card) deg
    simpa only [split,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using h
  have cross : ∑ b ∈ B, (A.filter (G.Adj b)).card = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
    calc
      _ = ∑ a ∈ A, (B.filter (fun b => G.Adj b a)).card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=B) (t:=A) G.Adj
      _ = _ := Finset.sum_congr rfl (fun a _ => congrArg Finset.card (Finset.filter_congr (fun b _ => G.adj_comm b a)))
  have upper : ∑ a ∈ A, (B.filter (G.Adj a)).card ≤ A.card*(m+t-1) := by
    have h := Finset.sum_le_sum (s:=A) (g:=fun _ => m+t-1) (fun a ha => show (B.filter (G.Adj a)).card ≤ m+t-1 by have := no a ha; omega)
    simpa using h
  have contra := ds1321_late_even_linked_double_star_four_input_reduction_27_density_contradiction p m t n A.card B.card hp hm ht tp hn ha hb
  omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_29_two_roots {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n m : ℕ) (hm : 2 ≤ m) (hp : 4 ≤ p) (hi : n ≤ 2*m+p+1)
    (A S : Finset V) (y : V) (ya : y∈A) (ac : A.card=n+2*p-3) (sc : m+2 ≤ S.card)
    (bd : ∀ s∈S, 2*p-3 ≤ (A.filter (G.Adj s)).card) :
    ∃ s∈S, ∃ b∈S, s≠b ∧ ∃ a∈A.erase y, G.Adj s a ∧ G.Adj b a := by
  classical
  by_contra! fail
  let C := A.erase y
  have cc : C.card=n+2*p-4 := by rw [Finset.card_erase_of_mem ya,ac]; omega
  have low (s) (hs : s∈S) : 2*p-4 ≤ (C.filter (G.Adj s)).card := by
    have le := Finset.pred_card_le_card_erase (s:=A.filter (G.Adj s)) (a:=y)
    dsimp only [C]; rw [Finset.filter_erase]; have h := bd s hs; omega
  have one (a) (ha : a∈C) : (S.filter (fun s => G.Adj s a)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs b hb
    obtain ⟨sm,se⟩ := Finset.mem_filter.mp hs
    obtain ⟨bm,be⟩ := Finset.mem_filter.mp hb
    by_contra neq
    exact fail s sm b bm neq a ha se be
  have count : ∑ s∈S, (C.filter (G.Adj s)).card = ∑ a∈C, (S.filter (fun s => G.Adj s a)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=S) (t:=C) G.Adj
  have avg := Finset.sum_le_sum (s:=S) (f:=fun _ => 2*p-4) low
  have cap := Finset.sum_le_sum (s:=C) (g:=fun _ => 1) one
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at avg cap
  have lh := Nat.mul_le_mul_right (2*p-4) sc
  have pos : n+2*p-4 < (m+2)*(2*p-4) := by
    zify [show 4 ≤ 2*p by omega,show 4 ≤ n+2*p by omega]
    have prod : 0 ≤ ((m:ℤ)-2)*(2*p-6) := mul_nonneg (by omega) (by omega)
    nlinarith
  omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_30_greedy_tail {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (x : V) (C : Finset V)
    (hx : q ≤ (C.filter (G.Adj x)).card) (hc : ∀ v∈C, q ≤ (C.filter (G.Adj v)).card+1) :
    ∃ L : List V, L.length=q ∧ L.Nodup ∧ (∀ v∈L, v∈C) ∧ (x::L).IsChain G.Adj := by
  classical
  induction q generalizing x C with
  | zero => exact ⟨[],rfl,by simp,by simp,by simp⟩
  | succ q ih =>
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (C.filter (G.Adj x)).card by omega)
    obtain ⟨vC,xv⟩ := Finset.mem_filter.mp hv
    have root : q ≤ ((C.erase v).filter (G.Adj v)).card := by
      rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp)]
      have h := hc v vC; omega
    have inner (w) (hw : w∈C.erase v) : q ≤ ((C.erase v).filter (G.Adj w)).card+1 := by
      rw [Finset.filter_erase]
      have d := hc w (Finset.mem_erase.mp hw).2
      have le := Finset.pred_card_le_card_erase (s:=C.filter (G.Adj w)) (a:=v)
      omega
    obtain ⟨L,len,nd,mem,ed⟩ := ih v (C.erase v) root inner
    refine ⟨v::L,by simp [len],List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (mem v h)).1 rfl,nd⟩,?_,
      List.IsChain.cons_cons xv ed⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|h
    · exact vC
    · exact (Finset.mem_erase.mp (mem w h)).2

private theorem ds1321_late_even_linked_double_star_four_input_reduction_31_list_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V) (p n m : ℕ)
    (hk : 0 < p) (P : List V) (plen : P.length=2*p) (pn : P.Nodup) (path : P.IsChain G.Adj)
    (u z : V) (first : P.head?=some u) (last : P.getLast?=some z)
    (L R : Finset V) (ln : n ≤ L.card) (rm : m ≤ R.card) (lr : Disjoint L R)
    (leaves : ∀ x∈L, x∉P ∧ G.Adj u x) (ends : ∀ x∈R, x∉P ∧ G.Adj z x) :
    (even_linked_double_star p n m).IsContained G := by
  let e : Fin (2*p) ↪ V := ⟨fun i => P.get ⟨i.val,by omega⟩,fun i j h =>
    Fin.ext (congrArg (fun z : Fin P.length => z.val) (pn.injective_get h))⟩
  have ed i j (hij : i.val+1=j.val) : G.Adj (e i) (e j) := by
    have he := List.isChain_iff_getElem.mp path i.val (by omega)
    change G.Adj P[i.val] P[j.val]; simpa only [hij] using he
  have h0 : e ⟨0,by omega⟩=u := by
    cases P with
    | nil => simp at first
    | cons v l => exact Option.some.inj first
  have pne : P≠[] := by rintro rfl; simp at first
  have h1 : e ⟨2*p-1,by omega⟩=z := by
    rw [List.getLast?_eq_getLast_of_ne_nil pne] at last
    have he : (⟨2*p-1,by omega⟩ : Fin P.length)=⟨P.length-1,by omega⟩ := Fin.ext (by dsimp; omega)
    change P.get _=z; rw [he]; simpa only [List.getLast_eq_getElem, List.get_eq_getElem] using Option.some.inj last
  apply even_linked_double_star_leaves_on_spine G p n m hk e ed L R ln rm
    (by rw [Finset.card_union_of_disjoint lr]; omega)
  · intro x hx
    refine ⟨?_,h0 ▸ (leaves _ hx).2⟩; rintro ⟨i,rfl⟩; exact (leaves _ hx).1 (List.get_mem ..)
  · intro x hx
    refine ⟨?_,h1 ▸ (ends _ hx).2⟩; rintro ⟨i,rfl⟩; exact (ends _ hx).1 (List.get_mem ..)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_32_wide_broom_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n m t d : ℕ) (eqn : d+t+1=2*p) (hd : 0<d) (u z x : V) (A B M : Finset V) (P : List V)
    (ac : n+d ≤ A.card) (ab : Disjoint A B) (ua : u∉A) (ub : u∉B) (univ : ∀ a∈A, G.Adj u a)
    (inner : ∀ a∈A, d ≤ (A.filter (G.Adj a)).card+1) (tail : d ≤ (A.filter (G.Adj x)).card)
    (plen : P.length=t) (pn : P.Nodup) (pc : P.IsChain G.Adj) (first : P.head?=some z) (last : P.getLast?=some x)
    (pm : ∀ v∈P, v∈B) (mc : m≤M.card) (mb : M⊆B) (leaves : ∀ v∈M, v∉P ∧ G.Adj z v) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  obtain ⟨Q,len,qn,qm,qed⟩ := ds1321_late_even_linked_double_star_four_input_reduction_30_greedy_tail G d x A tail inner
  have qne : Q ≠ [] := by rintro rfl; simp at len; omega
  let U := P++Q
  let T := U++[u]
  have pu : u∉P := fun h => ub (pm u h)
  have qu : u∉Q := fun h => ua (qm u h)
  have pd : P.Disjoint Q := fun _ h h' => Finset.disjoint_left.mp ab (qm _ h') (pm _ h)
  have tn : T.Nodup := List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨pn,qn,pd⟩,by simp,by simp [U,pu,qu]⟩
  have uc : U.IsChain G.Adj := pc.append qed.tail (by simpa [last] using qed.rel_head?)
  have tc : T.IsChain G.Adj := uc.append (by simp) (by
    intro w hw v hv
    obtain rfl := Option.some.inj hv
    rw [List.getLast?_append_of_ne_nil _ qne] at hw
    exact (univ w (qm _ (List.mem_of_mem_getLast? hw))).symm)
  have tl : T.length=2*p := by simp [T,U,plen,len]; omega
  have Lc : n ≤ (A \ Q.toFinset).card := by
    have qc := List.toFinset_card_of_nodup qn
    have le := Finset.le_card_sdiff Q.toFinset A; omega
  have firstT : T.head?=some z := by
    have pne : P≠[] := by rintro rfl; simp at first
    change ((P++Q)++[u]).head?=some z
    rw [List.append_assoc,List.head?_append_of_ne_nil P pne,first]
  apply ds1321_late_even_linked_double_star_four_input_reduction_31_list_copy G p n m (by omega) T.reverse (by simpa using tl) (List.nodup_reverse.mpr tn)
    (List.isChain_reverse.mpr (tc.imp (fun x y h => h.symm))) u z (by simp [T]) (by simpa using firstT)
    (A \ Q.toFinset) M Lc mc (ab.mono Finset.sdiff_subset mb)
  · intro w hw; obtain ⟨wa,nq⟩ := Finset.mem_sdiff.mp hw
    have wq : w∉Q := fun h => nq (List.mem_toFinset.mpr h)
    have wp : w∉P := fun h => Finset.disjoint_left.mp ab wa (pm _ h)
    exact ⟨by simp [T,U,wp,wq,show w≠u by rintro rfl; exact ua wa],univ w wa⟩
  · intro w hw
    have wp := (leaves w hw).1
    have wq : w∉Q := fun h => Finset.disjoint_left.mp ab (qm w h) (mb hw)
    exact ⟨by simp [T,U,wp,wq,show w≠u by rintro rfl; exact ub (mb hw)],(leaves w hw).2⟩

private def ds1321_late_even_linked_double_star_four_input_reduction_33_weight {V : Type*} [DecidableEq V] (t : ℕ) : Prop :=
  ∀ (W : Finset V) (K : SimpleGraph ↥W) [DecidableRel K.Adj] (D : Finset ↥W),
    (∀ v, ∀ c : K.Walk v v, c.IsCycle → (c.support.toFinset∩D).card < t) →
    (∑ b ∈ D, K.degree b) ≤ (t-1)*Fintype.card ↥W

private theorem ds1321_late_even_linked_double_star_four_input_reduction_34_count {V : Type*} [DecidableEq V] (L : List V) (B : Finset V) (nd : L.Nodup) :
    (L.toFinset∩B).card=(L.filter (fun v => decide (v∈B))).length := by
  have eq : L.toFinset∩B=L.toFinset.filter (fun v => v∈B) := by ext v; simp
  rw [eq,L.filter_toFinset]
  exact List.toFinset_card_of_nodup (nd.filter _)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_35_marked_prefix {V : Type*} [DecidableEq V] (B : Finset V) (q : ℕ) (s : V) (hs : s∈B)
    (L : List V) (chain : (s::L).IsChain (fun x y => x∈B ∨ y∈B))
    (count : q+1 ≤ ((s::L).filter (fun v => decide (v∈B))).length) :
    ∃ P : List V, P <+: s::L ∧ P.head?=some s ∧ ∃ z∈B, P.getLast?=some z ∧
      (P.filter (fun v => decide (v∈B))).length=q+1 ∧ P.length ≤ 2*q+1 := by
  induction q generalizing s L with
  | zero =>
    exact ⟨[s],⟨L,rfl⟩,rfl,s,hs,rfl,by simp [hs],by simp⟩
  | succ q ih =>
    cases L with
    | nil => simp [hs] at count
    | cons v L =>
      by_cases hv : v∈B
      · have cnt : q+1 ≤ ((v::L).filter (fun w => decide (w∈B))).length := by
          have eq : (List.filter (fun w => decide (w∈B)) (s::v::L)).length=
              (List.filter (fun w => decide (w∈B)) (v::L)).length+1 := by simp [hs]
          omega
        obtain ⟨P,⟨tail,ht⟩,first,z,hz,last,num,le⟩ := ih v hv L (List.isChain_cons_cons.mp chain).2 cnt
        have ne : P ≠ [] := by rintro rfl; simp at first
        refine ⟨s::P,⟨tail,by simpa only [List.cons_append,ht]⟩,rfl,z,hz,?_,?_,?_⟩
        · exact (List.getLast?_cons_of_ne_nil ne).trans last
        · simp [hs,num]
        · simp only [List.length_cons]; omega
      · cases L with
        | nil => simp [hs,hv] at count
        | cons w L =>
          have hw := ((List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1).resolve_left hv
          have cnt : q+1 ≤ ((w::L).filter (fun u => decide (u∈B))).length := by
            have eq : (List.filter (fun w => decide (w∈B)) (s::v::w::L)).length=
                (List.filter (fun w => decide (w∈B)) (w::L)).length+1 := by simp [hs,hv]
            omega
          obtain ⟨P,⟨tail,ht⟩,first,z,hz,last,num,le⟩ := ih w hw L
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).2 cnt
          have ne : P ≠ [] := by rintro rfl; simp at first
          refine ⟨s::v::P,⟨tail,by simpa only [List.cons_append,ht]⟩,rfl,z,hz,?_,?_,?_⟩
          · rw [List.getLast?_cons_cons,List.getLast?_cons_of_ne_nil ne,last]
          · simp [hs,hv,num]
          · simp only [List.length_cons]; omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_36_list_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V) (p n m : ℕ)
    (hk : 0 < p) (P : List V) (plen : P.length=2*p) (pn : P.Nodup) (path : P.IsChain G.Adj)
    (u z : V) (first : P.head?=some u) (last : P.getLast?=some z)
    (L R : Finset V) (ln : n ≤ L.card) (rm : m ≤ R.card) (lr : Disjoint L R)
    (leaves : ∀ x∈L, x∉P ∧ G.Adj u x) (ends : ∀ x∈R, x∉P ∧ G.Adj z x) :
    (even_linked_double_star p n m).IsContained G := by
  let e : Fin (2*p) ↪ V := ⟨fun i => P.get ⟨i.val,by omega⟩,fun i j h =>
    Fin.ext (congrArg (fun z : Fin P.length => z.val) (pn.injective_get h))⟩
  have ed i j (hij : i.val+1=j.val) : G.Adj (e i) (e j) := by
    have he := List.isChain_iff_getElem.mp path i.val (by omega)
    change G.Adj P[i.val] P[j.val]; simpa only [hij] using he
  have h0 : e ⟨0,by omega⟩=u := by
    cases P with
    | nil => simp at first
    | cons v l => exact Option.some.inj first
  have pne : P≠[] := by rintro rfl; simp at first
  have h1 : e ⟨2*p-1,by omega⟩=z := by
    rw [List.getLast?_eq_getLast_of_ne_nil pne] at last
    have he : (⟨2*p-1,by omega⟩ : Fin P.length)=⟨P.length-1,by omega⟩ := Fin.ext (by dsimp; omega)
    change P.get _=z; rw [he]; simpa only [List.getLast_eq_getElem, List.get_eq_getElem] using Option.some.inj last
  apply even_linked_double_star_leaves_on_spine G p n m hk e ed L R ln rm
    (by rw [Finset.card_union_of_disjoint lr]; omega)
  · intro x hx
    refine ⟨?_,h0 ▸ (leaves _ hx).2⟩; rintro ⟨i,rfl⟩; exact (leaves _ hx).1 (List.get_mem ..)
  · intro x hx
    refine ⟨?_,h1 ▸ (ends _ hx).2⟩; rintro ⟨i,rfl⟩; exact (ends _ hx).1 (List.get_mem ..)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_37_even_linked_double_star_marked_path_extension {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m t d : ℕ) (ht : 1 ≤ t) (hd : t+1 ≤ d) (hlen : d+t+1=2*p)
    (u y : V) (A B S : Finset V) (ac : A.card=n+d) (dis : Disjoint A B) (ua : u∉A) (ub : u∉B) (ya : y∈A)
    (join : ∀ a∈A, G.Adj u a) (ad : ∀ a∈A, d ≤ (A.filter (G.Adj a)).card+1)
    (bd : ∀ b∈B, d ≤ (A.filter (G.Adj b)).card) (sb : S⊆B) (sc : m+t ≤ S.card) (ys : ∀ s∈S, G.Adj y s)
    (s : V) (hs : s∈S) (L : List V) (nd : (s::L).Nodup) (path : (s::L).IsChain G.Adj)
    (chain : (s::L).IsChain (fun x z => x∈B ∨ z∈B)) (parts : ∀ v∈s::L, v∈A ∨ v∈B)
    (avoid : y∉s::L) (count : t ≤ ((s::L).toFinset ∩ B).card) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  rw [ds1321_late_even_linked_double_star_four_input_reduction_34_count _ _ nd] at count
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  obtain ⟨P,initialPart,first,z,hz,last,num,pl⟩ := ds1321_late_even_linked_double_star_four_input_reduction_35_marked_prefix B q s (sb hs) L chain count
  have Pn := nd.sublist initialPart.sublist
  have yp : y∉P := fun h => avoid (initialPart.subset h)
  have psub (v) (h : v∈P) := parts v (initialPart.subset h)
  have pne : P≠[] := by rintro rfl; simp at first
  let F := (y::P).toFinset
  let I := F∩A
  let C := A \ F
  have fn : (y::P).Nodup := List.nodup_cons.mpr ⟨yp,Pn⟩
  have fc : F.card=P.length+1 := List.toFinset_card_of_nodup fn
  have fb : (F∩B).card=q+1 := by
    rw [ds1321_late_even_linked_double_star_four_input_reduction_34_count _ _ fn]; simpa [Finset.disjoint_left.mp dis ya] using num
  have union : I ∪ (F∩B)=F := by
    ext v
    constructor
    · intro h; exact (Finset.mem_union.mp h).elim (fun h => (Finset.mem_inter.mp h).1) (fun h => (Finset.mem_inter.mp h).1)
    · intro h
      have m' : v∈y::P := List.mem_toFinset.mp h
      have ab : v∈A ∨ v∈B := (List.mem_cons.mp m').elim (fun e => Or.inl (e ▸ ya)) (psub v)
      exact Finset.mem_union.mpr (ab.imp (fun a => Finset.mem_inter.mpr ⟨h,a⟩) (fun b => Finset.mem_inter.mpr ⟨h,b⟩))
  have idis : Disjoint I (F∩B) := dis.mono Finset.inter_subset_right Finset.inter_subset_right
  have size : I.card+(q+1)=P.length+1 := by
    rw [←fc,←union,Finset.card_union_of_disjoint idis,fb]
  have cut (v : V) : (A.filter (G.Adj v)).card ≤ (C.filter (G.Adj v)).card+I.card := by
    have eq : (A.filter (G.Adj v)) \ I = C.filter (G.Adj v) := by ext w; simp [I,C]; tauto
    have h := Finset.le_card_sdiff I (A.filter (G.Adj v)); rw [eq] at h; omega
  obtain ⟨Q,ql,qn,qm,qed⟩ := ds1321_late_even_linked_double_star_four_input_reduction_30_greedy_tail G (d-I.card) z C
    (by have h := cut z; have h' := bd z hz; omega) (by
      intro w hw; have h := cut w; have h' := ad w (Finset.mem_sdiff.mp hw).1; omega)
  have qne : Q≠[] := by rintro rfl; simp only [List.length_nil] at ql; omega
  have lastP : (y::P).getLast?=some z := (List.getLast?_cons_of_ne_nil pne).trans last
  let U := (y::P)++Q
  let T := U++[u]
  have pchain : (y::P).IsChain G.Adj := (path.prefix initialPart).cons (by simpa [first] using ys s hs)
  have uc : U.IsChain G.Adj := pchain.append qed.tail (by simpa [lastP] using qed.rel_head?)
  have ulast : U.getLast?=Q.getLast? := List.getLast?_append_of_ne_nil _ qne
  have tc : T.IsChain G.Adj := uc.append (by simp) (by
    intro w hw v hv; have eq : u=v := Option.some.inj hv
    subst v
    rw [ulast] at hw
    have wQ := List.mem_of_mem_getLast? hw
    exact (join _ (Finset.mem_sdiff.mp (qm w wQ)).1).symm)
  have qu : u∉Q := fun mem => ua (Finset.mem_sdiff.mp (qm u mem)).1
  have pu : u∉P := fun h => (psub u h).elim ua ub
  have un : U.Nodup := List.nodup_append'.mpr ⟨fn,qn,by
    intro w h h'; exact (Finset.mem_sdiff.mp (qm w h')).2 (List.mem_toFinset.mpr h)⟩
  have uy : u≠y := fun he => ua (he ▸ ya)
  have tn : T.Nodup := List.nodup_append'.mpr ⟨un,by simp,by
    intro w h h'
    have eq : w=u := List.mem_singleton.mp h'
    rw [eq] at h
    exact (show u∉U by simp [U,uy,pu,qu]) h⟩
  have tl : T.length=2*p := by simp only [T,U,List.length_append,List.length_cons,List.length_nil,List.length_singleton]; omega
  have asize : n ≤ (C \ Q.toFinset).card := by
    have eq : A \ F=A \ I := by ext w; simp [I] <;> tauto
    have cc : C.card=A.card-I.card := by rw [show C=A \ I from eq,Finset.card_sdiff_of_subset Finset.inter_subset_right]
    have qc := List.toFinset_card_of_nodup qn
    have le := Finset.le_card_sdiff Q.toFinset C
    have hIA := Finset.card_le_card (show I⊆A from Finset.inter_subset_right); omega
  have bsize : m ≤ (S \ F).card := by
    have eq : S \ (F∩B)=S \ F := by
      ext w; by_cases h : w∈S <;> simp [h,show w∈S → w∈B from @sb w]
    have le := Finset.le_card_sdiff (F∩B) S; rw [eq,fb] at le; omega
  have off (w : V) (wy : w≠y) (wp : w∉P) (wq : w∉Q) (wu : w≠u) : w∉T.reverse := by simp [T,U,wy,wp,wq,wu]
  apply ds1321_late_even_linked_double_star_four_input_reduction_36_list_copy G p n m (by omega) T.reverse (by simpa using tl) (List.nodup_reverse.mpr tn)
    (List.isChain_reverse.mpr (tc.imp (fun x y h => h.symm))) u y
    (by rw [List.head?_reverse]; simp [T]) (by rw [List.getLast?_reverse]; simp [T,U]) (C \ Q.toFinset) (S \ F) asize bsize
    (dis.mono (Finset.sdiff_subset.trans Finset.sdiff_subset) (Finset.sdiff_subset.trans sb))
  · intro w hw
    obtain ⟨wc,nq⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨wa,nf⟩ := Finset.mem_sdiff.mp wc
    exact ⟨off w (fun e => nf (by simp [F,e])) (fun h => nf (by simp [F,h]))
      (fun h => nq (List.mem_toFinset.mpr h)) (fun e => ua (e ▸ wa)),
      join w wa⟩
  · intro w hw
    obtain ⟨ws,nf⟩ := Finset.mem_sdiff.mp hw
    have wb := sb ws
    have nq : w∉Q := fun h => Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp (qm w h)).1 wb
    exact ⟨off w (fun e => nf (by simp [F,e])) (fun h => nf (by simp [F,h]))
      nq (fun e => ub (e ▸ wb)),
      ys w ws⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_38_even_linked_double_star_high_arm_hub {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m t : ℕ) (hn : p+3 ≤ n) (ht : 3 ≤ t) (htp : t < p)
    (u y : V) (A B S : Finset V) (ac : A.card=n+2*p-t-1) (bc : n+t-1 ≤ B.card)
    (ab : Disjoint A B) (ua : u∉A) (ub : u∉B) (ya : y∈A) (sb : S⊆B) (sc : m+t ≤ S.card)
    (join : ∀ a∈A, G.Adj u a) (ys : ∀ s∈S, G.Adj y s)
    (ad : ∀ a∈A, 2*p-t-1 ≤ (A.filter (G.Adj a)).card+1)
    (cross : ∀ b∈B, 2*p-t-1 ≤ (A.filter (G.Adj b)).card)
    (deg : ∀ b∈B, B.card ≤ ((A∪B).filter (G.Adj b)).card)
    (weight : ds1321_late_even_linked_double_star_four_input_reduction_33_weight (V:=V) t) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  let W := (A∪B).erase y
  let inc : ↥W ↪ V := Function.Embedding.subtype _
  let D := B.subtype (·∈W)
  let T := S.subtype (·∈W)
  let K : SimpleGraph ↥W := ⟨fun v w => G.Adj v.val w.val ∧ (v.val∈B ∨ w.val∈B),
    ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩,⟨fun _ h => h.1.ne rfl⟩⟩
  have yB : y∉B := Finset.disjoint_left.mp ab ya
  have bw : B ⊆ W := fun v h => Finset.mem_erase.mpr ⟨fun he => yB (he ▸ h),Finset.mem_union_right _ h⟩
  have dc : D.card=B.card := by rw [Finset.card_subtype,Finset.filter_true_of_mem bw]
  have tc : T.card=S.card := by rw [Finset.card_subtype,Finset.filter_true_of_mem (sb.trans bw)]
  have dmem (b : ↥W) : b∈D ↔ b.val∈B := Finset.mem_subtype
  have wc : Fintype.card ↥W=A.card+B.card-1 := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_union_left B ya),Finset.card_union_of_disjoint ab]
  have crossset (b : ↥W) (hb : b∈D) :
      (Dᶜ.filter (K.Adj b)).map inc=((A.filter (G.Adj b.val)).erase y) := by
    ext v
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨wd,e⟩ := Finset.mem_filter.mp hw
      obtain ⟨wy,wa⟩ := Finset.mem_erase.mp w.property
      exact Finset.mem_erase.mpr ⟨wy,Finset.mem_filter.mpr ⟨(Finset.mem_union.mp wa).resolve_right
        (fun h => Finset.mem_compl.mp wd ((dmem w).mpr h)),e.1⟩⟩
    · intro hv; obtain ⟨vy,hv⟩ := Finset.mem_erase.mp hv; obtain ⟨va,e⟩ := Finset.mem_filter.mp hv
      let w : ↥W := ⟨v,Finset.mem_erase.mpr ⟨vy,Finset.mem_union_left B va⟩⟩
      exact Finset.mem_map.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (fun h =>
          Finset.disjoint_left.mp ab va ((dmem w).mp h)),e,Or.inl ((dmem b).mp hb)⟩,rfl⟩
  have edgeset (b : ↥W) (hb : b∈D) : (K.neighborFinset b).map inc=
      (((A∪B).filter (G.Adj b.val)).erase y) := by
    ext v
    constructor
    · intro hv; obtain ⟨w,h,rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨vy,vab⟩ := Finset.mem_erase.mp w.property
      exact Finset.mem_erase.mpr ⟨vy,Finset.mem_filter.mpr ⟨vab,((K.mem_neighborFinset b w).mp h).1⟩⟩
    · intro hv; obtain ⟨vy,hv⟩ := Finset.mem_erase.mp hv
      obtain ⟨vab,e⟩ := Finset.mem_filter.mp hv
      let w : ↥W := ⟨v,Finset.mem_erase.mpr ⟨vy,vab⟩⟩
      exact Finset.mem_map.mpr ⟨w,(K.mem_neighborFinset b w).mpr ⟨e,Or.inl ((dmem b).mp hb)⟩,rfl⟩
  obtain ⟨s,hs,z,P,hP,hcnt⟩ := even_linked_double_star_unpolarized_root_path K D T p n t hn ht htp
    (fun v h => (dmem v).mpr (sb (Finset.mem_subtype.mp h))) (by omega) (by omega)
    (by have eq := Finset.card_compl_add_card D; omega)
    (fun b hb => by
      have eq := congrArg Finset.card (edgeset b hb); simp only [Finset.card_map,K.card_neighborFinset_eq_degree] at eq
      have h := Finset.pred_card_le_card_erase (s:=(A∪B).filter (G.Adj b.val)) (a:=y)
      have d := deg b.val ((dmem b).mp hb); omega)
    (fun b hb => by
      have eq := congrArg Finset.card (crossset b hb); simp only [Finset.card_map] at eq
      have h := Finset.pred_card_le_card_erase (s:=A.filter (G.Adj b.val)) (a:=y)
      have d := cross b.val ((dmem b).mp hb); omega)
    (weight W K D)
  let L := P.support.tail.map inc
  have head : s.val::L=P.support.map inc := by
    change (s::P.support.tail).map inc=P.support.map inc
    rw [P.cons_tail_support]
  have parts (v : V) (h : v∈s.val::L) : v∈W := by
    rw [head] at h; obtain ⟨w,_,rfl⟩ := List.mem_map.mp h; exact w.property
  have nd := (P.isPath_def.mp hP).map inc.injective
  have eqcnt : ((P.support.toFinset∩D).map inc)=(P.support.map inc).toFinset∩B := by
    ext v
    constructor
    · intro h; obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨inP,inD⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_toFinset.mp inP,rfl⟩),(dmem w).mp inD⟩
    · intro h; obtain ⟨inP,wb⟩ := Finset.mem_inter.mp h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inP)
      exact Finset.mem_map.mpr ⟨w,Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hw,(dmem w).mpr wb⟩,rfl⟩
  apply ds1321_late_even_linked_double_star_four_input_reduction_37_even_linked_double_star_marked_path_extension G p n m t (2*p-t-1) (by omega) (by omega) (by omega)
    u y A B S (by omega) ab ua ub ya join ad cross sb sc ys s.val (Finset.mem_subtype.mp hs) L
    (head ▸ nd)
  · rw [head]; exact (List.isChain_map inc).mpr (P.isChain_adj_support.imp (fun _ _ h => h.1))
  · rw [head]; exact (List.isChain_map inc).mpr (P.isChain_adj_support.imp (fun _ _ h => h.2))
  · intro v h; exact Finset.mem_union.mp (Finset.mem_erase.mp (parts v h)).2
  · intro h; exact (Finset.mem_erase.mp (parts y h)).1 rfl
  · rw [head,←eqcnt,Finset.card_map]; exact hcnt

private theorem ds1321_late_even_linked_double_star_four_input_reduction_39_even_linked_double_star_critical_degree_all_leaf_counts {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n m t : ℕ) (hm : 2 ≤ m) (hp : 4 ≤ p) (lo : 2*m+p-1 ≤ n) (hi : n ≤ 2*m+p+1) (ht : 1 ≤ t) (tp : t < p)
    (u : V) (A B : Finset V) (ac : A.card=n+2*p-t-1) (bc : max n (2*m+p)+t-1 ≤ B.card)
    (ab : Disjoint A B) (ua : u∉A) (ub : u∉B) (join : ∀ a∈A, G.Adj u a)
    (ad : ∀ a∈A, 2*p-t-1 ≤ (A.filter (G.Adj a)).card+1)
    (bd : ∀ b∈B, 2*p-t-1 ≤ (A.filter (G.Adj b)).card)
    (deg : ∀ b∈B, B.card ≤ ((A∪B).filter (G.Adj b)).card)
    (broom : B.card*(m+t-2) < ∑ b ∈ B, (B.filter (G.Adj b)).card →
      ∃ z x : V, ∃ P : List V, ∃ M : Finset V, P.length=t ∧ P.Nodup ∧ P.IsChain G.Adj ∧
        P.head?=some z ∧ P.getLast?=some x ∧ (∀ v∈P, v∈B) ∧ m≤M.card ∧ M⊆B ∧ ∀ v∈M, v∉P ∧ G.Adj z v)
    (weight : 3 ≤ t → ∀ (W : Finset V) (K : SimpleGraph ↥W) [DecidableRel K.Adj] (D : Finset ↥W),
      (∀ v, ∀ c : K.Walk v v, c.IsCycle → (c.support.toFinset∩D).card < t) →
      (∑ b ∈ D, K.degree b) ≤ (t-1)*Fintype.card ↥W) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  have splitA : A.card=n+(2*p-t-1) := ac.trans (ds1321_late_even_linked_double_star_four_input_reduction_26_associate n p t tp).symm
  rcases ds1321_late_even_linked_double_star_four_input_reduction_28_dense_or_root G p n m t (by omega) hm ht tp lo A B ac bc ab deg with dense|⟨y,ya,ys⟩
  · obtain ⟨z,x,P,M,len,nd,path,first,last,mem,mc,mb,leaves⟩ := broom dense
    exact ds1321_late_even_linked_double_star_four_input_reduction_32_wide_broom_complete G p n m t (2*p-t-1) (by omega) (by omega) u z x A B M P splitA.ge
      ab ua ub join ad (bd x (mem x (List.mem_of_mem_getLast? last))) len nd path first last mem mc mb leaves
  let S := B.filter (G.Adj y)
  have sb : S⊆B := Finset.filter_subset .. 
  have ys' (s) (hs : s∈S) := (Finset.mem_filter.mp hs).2
  have sc : m+t ≤ S.card := ys
  by_cases big : 3 ≤ t
  · exact ds1321_late_even_linked_double_star_four_input_reduction_38_even_linked_double_star_high_arm_hub G p n m t (by omega) big tp u y A B S ac (by omega)
      ab ua ub ya sb sc join ys' ad bd deg (weight big)
  have mk := ds1321_late_even_linked_double_star_four_input_reduction_37_even_linked_double_star_marked_path_extension G p n m t (2*p-t-1) ht (by omega) (by omega) u y
    A B S splitA ab ua ub ya join ad bd sb sc ys'
  have yB : y∉B := Finset.disjoint_left.mp ab ya
  by_cases one : t=1
  · subst t
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    apply mk s hs [] (by simp) (by simp) (by simp) (by simpa using Or.inr (sb hs))
      (by simpa using (show y≠s from fun e => yB (e ▸ sb hs)))
    simp [sb hs]
  · have two : t=2 := by omega
    subst t
    obtain ⟨s,hs,b,hb,ne,a,ay,sa,ba⟩ := ds1321_late_even_linked_double_star_four_input_reduction_29_two_roots G p n m hm hp hi A S y ya (by omega)
      sc (fun w h => by have d := bd w (sb h); omega)
    have aA := (Finset.mem_erase.mp ay).2
    have aB : a∉B := Finset.disjoint_left.mp ab aA
    have ys : y≠s := fun e => yB (e ▸ sb hs)
    have yb : y≠b := fun e => yB (e ▸ sb hb)
    apply mk s hs [a,b] (by simp [ne,show s≠a from fun e => aB (e ▸ sb hs),show a≠b from fun e => aB (e ▸ sb hb)])
      (by simp [sa,ba.symm]) (by simp [sb hs,sb hb]) (by simp; aesop) (by simp [ys,yb,(Finset.mem_erase.mp ay).1.symm])
    simp [sb hs,sb hb,aB,ne]

private theorem ds1321_late_even_linked_double_star_four_input_reduction_40_wide_maximum {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hm : 2 ≤ m) (hp : 4 ≤ p)
    (lo : 2*m+p-1 ≤ n) (hi : n ≤ 2*m+p+1)
    (hc : Fintype.card V=max (2*n+2*p-1) (n+2*m+3*p-1)) (u : V)
    (low : n+p ≤ G.degree u) (high : G.degree u ≤ n+2*p-2)
    (maxdeg : ∀ v, Gᶜ.degree v ≤ G.degree u)
    (nopair : ∀ r b : V, ∀ I : Finset V, (∀ x∈I, G.Adj r x) → (∀ x∈I, Gᶜ.Adj b x) → I.card ≤ n)
    (broom : ds1321_late_even_linked_double_star_four_input_reduction_24_broom_density V m) (weight : ds1321_late_even_linked_double_star_four_input_reduction_25_marked_bound V) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  let A := G.neighborFinset u
  let B := Aᶜ.erase u
  let t := n+2*p-1-A.card
  have ac : A.card=G.degree u := G.card_neighborFinset_eq_degree u
  have ht : 1 ≤ t := by dsimp only [t]; omega
  have tp : t < p := by dsimp only [t]; omega
  have asize : A.card=n+2*p-t-1 := by dsimp only [t]; omega
  have ua : u∉A := by simp [A]
  have ub : u∉B := Finset.notMem_erase _ _
  have part : B.card+A.card+1=Fintype.card V := by
    dsimp only [B]
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr ua)]
    have h := Finset.card_compl_add_card A
    have pos := Finset.card_pos.mpr ⟨u,Finset.mem_compl.mpr ua⟩
    omega
  have ab : Disjoint A B := disjoint_compl_right.mono_right (Finset.erase_subset ..)
  have join (a) (ha : a∈A) : G.Adj u a := (G.mem_neighborFinset u a).mp ha
  have miss (z : V) : ((A.erase z).filter (fun a => ¬G.Adj z a)).card ≤ n := by
    apply nopair u z
    · intro a h; exact join a (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
    · intro a h; obtain ⟨az,e⟩ := Finset.mem_filter.mp h; exact ⟨(Finset.mem_erase.mp az).1.symm,e⟩
  have sides (z : V) : (A.filter (G.Adj z)).card+((A.erase z).filter (fun a => ¬G.Adj z a)).card=(A.erase z).card := by
    have eq := Finset.card_filter_add_card_filter_not (s:=A.erase z) (p:=G.Adj z)
    rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp)] at eq
    exact eq
  apply ds1321_late_even_linked_double_star_four_input_reduction_39_even_linked_double_star_critical_degree_all_leaf_counts G p n m t hm hp lo hi ht tp u A B asize (by omega) ab ua ub join
  · intro a h; have d := sides a; rw [Finset.card_erase_of_mem h] at d; have e := miss a; omega
  · intro b h; have d := sides b; have e := miss b
    rw [Finset.erase_eq_of_notMem (fun x => Finset.disjoint_left.mp ab x h)] at d e; omega
  · intro b h
    have bu := (Finset.mem_erase.mp h).1
    have no := Finset.mem_compl.mp (Finset.mem_erase.mp h).2
    have eq : (A∪B).filter (G.Adj b)=G.neighborFinset b := by
      ext x; constructor
      · intro h; exact (G.mem_neighborFinset b x).mpr (Finset.mem_filter.mp h).2
      · intro hx
        have ed := (G.mem_neighborFinset b x).mp hx
        have xu : x≠u := fun he => no ((G.mem_neighborFinset u b).mpr (he ▸ ed.symm))
        refine Finset.mem_filter.mpr ⟨?_,ed⟩
        by_cases ax : x∈A
        · exact Finset.mem_union_left _ ax
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨xu,Finset.mem_compl.mpr ax⟩)
    rw [eq,G.card_neighborFinset_eq_degree]
    have bound := maxdeg b
    rw [G.degree_compl] at bound
    omega
  · exact broom G t ht B
  · exact weight t

private def ds1321_late_even_linked_double_star_four_input_reduction_41_cover (V : Type*) [DecidableEq V] (k : ℕ) : Prop :=
  ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (S H : Finset V) (δ : ℕ),
    Disjoint S H → S.card=k+1 → k+1 ≤ δ → H.card+1 ≤ 2*δ →
    (∀ s ∈ S, δ ≤ (H.filter (K.Adj s)).card) →
    ∃ X : Fin (k+1) ↪ V, ∃ Y : Fin k ↪ V, (∀ i, X i ∈ S) ∧ (∀ i, Y i ∈ H) ∧
      ∀ i, K.Adj (X i.castSucc) (Y i) ∧ K.Adj (X i.succ) (Y i)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_42_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
    (path : Fin (2*p) → V) (left : Fin n → V) (right : Fin m → V)
    (hinj : Function.Injective (Sum.elim path (Sum.elim left right)))
    (hp : ∀ i j : Fin (2*p), i.val+1=j.val → G.Adj (path i) (path j))
    (hl : ∀ i : Fin (2*p), i.val=0 → ∀ l, G.Adj (path i) (left l))
    (hr : ∀ i : Fin (2*p), i.val+1=2*p → ∀ l, G.Adj (path i) (right l)) :
    (even_linked_double_star p n m).IsContained G := by
  let f := Sum.elim path (Sum.elim left right)
  refine ⟨⟨⟨f,?_⟩,hinj⟩⟩
  intro x y h
  rcases h.2 with h | h <;>
    rcases h with ⟨i,j,rfl,rfl,h|h⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals dsimp [f]
  all_goals first
    | exact hp _ _ (by assumption)
    | exact (hp _ _ (by assumption)).symm
    | exact hl _ (by assumption) _
    | exact (hl _ (by assumption) _).symm
    | exact hr _ (by assumption) _
    | exact (hr _ (by assumption) _).symm

private def ds1321_late_even_linked_double_star_four_input_reduction_43_path_map {V : Type*} {p n m : ℕ} (X : Fin (n+p) → V) (Y : Fin (p+m) → V)
    (i : Fin (2*p)) : V :=
  if i.val % 2 = 0 then Y ⟨i.val/2,by omega⟩ else X ⟨n+i.val/2,by omega⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_44_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_45_cross_copy {V : Type*} {G : SimpleGraph V} {p n m : ℕ} (hp : 0 < p)
    (X : Fin (n+p) ↪ V) (Y : Fin (p+m) ↪ V) (hdis : ∀ i j, X i ≠ Y j)
    (hfirst : ∀ i : Fin (n+p), i.val ≤ n → G.Adj (Y ⟨0,by omega⟩) (X i))
    (hbridge : ∀ (j : Fin (p+m)) (i : Fin (n+p)),
      0 < j.val → j.val < p → (i.val = n+j.val-1 ∨ i.val = n+j.val) → G.Adj (Y j) (X i))
    (hlast : ∀ j : Fin (p+m), p ≤ j.val → G.Adj (X ⟨n+p-1,by omega⟩) (Y j)) :
    (even_linked_double_star p n m).IsContained G := by
  let L (i : Fin n) := X ⟨i.val,by omega⟩
  let R (j : Fin m) := Y ⟨p+j.val,by omega⟩
  apply ds1321_late_even_linked_double_star_four_input_reduction_42_copy_of_arrays (ds1321_late_even_linked_double_star_four_input_reduction_43_path_map X Y) L R
  · apply ds1321_late_even_linked_double_star_four_input_reduction_44_sum_inj
    · intro i j he
      unfold ds1321_late_even_linked_double_star_four_input_reduction_43_path_map at he
      split at he <;> split at he
      · have hh := congrArg Fin.val (Y.injective he); apply Fin.ext; dsimp at hh; omega
      · exact (hdis _ _ he.symm).elim
      · exact (hdis _ _ he).elim
      · have hh := congrArg Fin.val (X.injective he); apply Fin.ext; dsimp at hh; omega
    · apply ds1321_late_even_linked_double_star_four_input_reduction_44_sum_inj (f := L) (g := R)
      · intro i j he; exact Fin.ext (congrArg (fun a : Fin (n+p) => a.val) (X.injective he))
      · intro i j he
        have hh := congrArg Fin.val (Y.injective he)
        apply Fin.ext; dsimp [R] at hh; omega
      · exact fun i j => hdis _ _
    · rintro i (j|j) he
      · change ds1321_late_even_linked_double_star_four_input_reduction_43_path_map X Y i = X _ at he
        unfold ds1321_late_even_linked_double_star_four_input_reduction_43_path_map at he
        split at he
        · exact hdis _ _ he.symm
        · have hh := congrArg Fin.val (X.injective he); dsimp [L] at hh; omega
      · change ds1321_late_even_linked_double_star_four_input_reduction_43_path_map X Y i = Y _ at he
        unfold ds1321_late_even_linked_double_star_four_input_reduction_43_path_map at he
        split at he
        · have hh := congrArg Fin.val (Y.injective he); dsimp [R] at hh; omega
        · exact hdis _ _ he
  · intro i j hij
    unfold ds1321_late_even_linked_double_star_four_input_reduction_43_path_map
    split <;> split
    · omega
    · by_cases hzero : i.val/2=0
      · have hj : j.val/2=0 := by omega
        simpa [hzero,hj] using hfirst ⟨n,by omega⟩ (by simp)
      · apply hbridge <;> dsimp <;> omega
    · apply SimpleGraph.Adj.symm
      apply hbridge <;> dsimp <;> omega
    · omega
  · intro i hi l
    simpa [ds1321_late_even_linked_double_star_four_input_reduction_43_path_map,hi,L] using hfirst ⟨l.val,by omega⟩ (by dsimp; omega)
  · intro i hi l
    have ho : i.val % 2 ≠ 0 := by omega
    have hj : n+i.val/2=n+p-1 := by omega
    simpa [ds1321_late_even_linked_double_star_four_input_reduction_43_path_map,ho,hj,R] using hlast ⟨p+l.val,by omega⟩ (by dsimp; omega)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_47_grow {V : Type*} {G : SimpleGraph V} {p n m s : ℕ} (hp : 0 < p) (hs : s ≤ n)
    (C : Finset V) (f : (even_linked_double_star p (n-s) m).Copy G)
    (hf : ∀ v, f v ∈ C) (g : Fin s ↪ V) (hg : ∀ j, g j ∉ C)
    (hnew : ∀ j, G.Adj (f (.inl ⟨0,by omega⟩)) (g j)) :
    (even_linked_double_star p n m).IsContained G := by
  let P (i : Fin (2*p)) := f (.inl i)
  let L (i : Fin n) := if h : i.val < n-s then f (.inr (.inl ⟨i.val,h⟩))
                        else g ⟨i.val-(n-s),by omega⟩
  let R (i : Fin m) := f (.inr (.inr i))
  have hfg (v) (j) : f v ≠ g j := fun he => hg j (he ▸ hf v)
  apply ds1321_late_even_linked_double_star_four_input_reduction_42_copy_of_arrays P L R
  · apply ds1321_late_even_linked_double_star_four_input_reduction_44_sum_inj (f := P)
    · intro i j he; exact Sum.inl.inj (f.injective he)
    · apply ds1321_late_even_linked_double_star_four_input_reduction_44_sum_inj (f := L) (g := R)
      · intro i j he; dsimp [L] at he
        split at he <;> split at he
        · have hh := Sum.inl.inj (Sum.inr.inj (f.injective he))
          exact Fin.ext (congrArg (fun a : Fin (n-s) => a.val) hh)
        · exact (hfg _ _ he).elim
        · exact (hfg _ _ he.symm).elim
        · have hh := congrArg Fin.val (g.injective he)
          apply Fin.ext; dsimp at hh; omega
      · intro i j he; exact Sum.inr.inj (Sum.inr.inj (f.injective he))
      · intro i j he; dsimp [L,R] at he; split at he
        · cases (Sum.inr.inj (f.injective he))
        · exact hfg _ _ he.symm
    · rintro i (j|j) he
      · change P i = L j at he
        dsimp [L,P] at he; split at he
        · cases (f.injective he)
        · exact hfg _ _ he
      · cases (f.injective he)
  · intro i j hij
    apply f.toHom.map_rel'
    refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl hij⟩)⟩
    intro he; have hh := congrArg Fin.val (Sum.inl.inj he); omega
  · intro i hi l
    dsimp [L,P]; split
    · apply f.toHom.map_rel'
      exact ⟨by simp,Or.inl (Or.inr (.inl ⟨i,_,hi,.inl ⟨rfl,rfl⟩⟩))⟩
    · have hzero : i = ⟨0,by omega⟩ := Fin.ext hi
      rw [hzero]; exact hnew _
  · intro i hi l
    apply f.toHom.map_rel'
    exact ⟨by simp,Or.inl (Or.inr (.inr ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_48_rooted_clique {V U : Type*} [Fintype U] {G : SimpleGraph V}
    (H : SimpleGraph U) (root : U) (C : Finset V) (x : V) (hx : x∈C)
    (hcl : G.IsClique (C : Set V)) (hsize : Fintype.card U ≤ C.card) :
    ∃ f : H.Copy G, (∀ v, f v ∈ C) ∧ f root = x := by
  classical
  have he : Nonempty (U ↪ ↥C) := Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  obtain ⟨e⟩ := he
  let E := e.trans (Equiv.swap (e root) ⟨x,hx⟩).toEmbedding
  let f : U ↪ V := E.trans (Function.Embedding.subtype _)
  have hf (u : U) : f u ∈ C := (E u).property
  refine ⟨⟨⟨f,?_⟩,f.injective⟩,hf,?_⟩
  · intro a b hab
    exact hcl (hf a) (hf b) (fun he => hab.ne (f.injective he))
  · change ((Equiv.swap (e root) ⟨x,hx⟩) (e root)).val = x
    simp

private theorem ds1321_late_even_linked_double_star_four_input_reduction_49_even_linked_double_star_surplus_clique {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hp : 2 ≤ p)
    (hN : n+2*m+3*p-1 ≤ Fintype.card V) (C : Finset V)
    (hc : 2*p+m ≤ C.card) (hbig : n+p ≤ C.card) (hhalf : Fintype.card V ≤ 2*C.card)
    (clique : Gᶜ.IsClique (C : Set V)) (y : V) (hy : y∉C) (join : ∀ x∈C, G.Adj y x) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  let s := n+m+2*p-C.card
  let D := Cᶜ
  have sub : s ≤ n := by dsimp [s]; omega
  have hs : n-s+m+2*p ≤ C.card := by dsimp [s]; omega
  have hD := Finset.card_compl_add_card C
  have hyD : y ∈ D := Finset.mem_compl.mpr hy
  have dis : Disjoint C D := disjoint_compl_right
  by_cases there : ∃ x ∈ C, s ≤ (D.filter (Gᶜ.Adj x)).card
  · right
    obtain ⟨x,hx,d⟩ := there
    obtain ⟨f,hf,h0⟩ := ds1321_late_even_linked_double_star_four_input_reduction_48_rooted_clique (G:=Gᶜ) (even_linked_double_star p (n-s) m)
      (Sum.inl ⟨0,by omega⟩) C x hx clique (by simp; omega)
    obtain ⟨g,hg⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin (D.filter (Gᶜ.Adj x)) s d
    apply ds1321_late_even_linked_double_star_four_input_reduction_47_grow (by omega : 0 < p) sub C f hf g
    · intro i; exact Finset.mem_compl.mp (Finset.mem_filter.mp (hg i)).1
    · intro i; rw [h0]; exact (Finset.mem_filter.mp (hg i)).2
  · left
    push Not at there
    have Cpos := Finset.card_pos.mp (show 0 < C.card by omega)
    obtain ⟨w,hw⟩ := Cpos
    have spos : 0 < s := Nat.zero_lt_of_lt (there w hw)
    refine even_linked_double_star_surplus_cut G p n m hp C D dis hbig y hyD ?_ join ?_
    · rw [Finset.card_erase_of_mem hyD]
      change Cᶜ.card - 1 < C.card
      omega
    · intro x hx
      have eq : D.filter (fun z => ¬G.Adj x z)=D.filter (Gᶜ.Adj x) := by
        ext z; by_cases hz : z∈D
        · have ne : x≠z := fun e => Finset.disjoint_left.mp dis hx (e ▸ hz)
          simp [hz,SimpleGraph.compl_adj,ne]
        · simp [hz]
      have d := Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x)
      rw [eq] at d
      have dh := there x hx
      change D.card+C.card=Fintype.card V at hD
      dsimp only [s] at spos dh
      omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_50_even_linked_double_star_large_pure_side {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p n m : ℕ) (hp : 2 ≤ p) (hn : p-1 ≤ n) (hm : 2 ≤ m)
    (hN : n+2*m+3*p-1 ≤ Fintype.card V) (A H : Finset V) (ha : A.card=n+1)
    (dis : Disjoint A H) (join : ∀ a∈A, ∀ x∈H, G.Adj a x)
    (hbig : n+p ≤ H.card) (hbound : 2*m+2*p-1 ≤ H.card) (hhalf : Fintype.card V ≤ 2*H.card) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  by_cases large : p+m ≤ A.card
  · left
    obtain ⟨X,hX⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin H (n+p) hbig
    obtain ⟨Y,hY⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin A (p+m) large
    apply ds1321_late_even_linked_double_star_four_input_reduction_45_cross_copy (by omega : 0 < p) X Y
      (fun i j he => Finset.disjoint_left.mp dis (hY j) (he ▸ hX i))
    · intro i _; exact join _ (hY _) _ (hX i)
    · intro j i _ _ _; exact join _ (hY j) _ (hX i)
    · intro j _; exact (join _ (hY _) _ (hX _)).symm
  by_cases e : ∃ x∈H, ∃ y∈H, G.Adj x y
  · left
    obtain ⟨x,hx,y,hy,xy⟩ := e
    apply even_linked_double_star_forest_separate_leaf_count G p n m (p-1) (by omega) A H H
      (by omega) (Finset.Subset.refl _) dis (by omega) join [[x,y]] (by simp; omega)
      (by simp [xy.ne]) (by simp; omega)
    · intro w h; simp at h; rcases h with rfl|rfl <;> assumption
    · intro P h; obtain rfl := List.mem_singleton.mp h
      exact ⟨by simpa using xy,x,hx,y,hy,rfl,rfl⟩
  · have clique : Gᶜ.IsClique (H : Set V) := by
      intro x hx y hy ne; exact ⟨ne,fun r => e ⟨x,hx,y,hy,r⟩⟩
    obtain ⟨a,mem⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    exact ds1321_late_even_linked_double_star_four_input_reduction_49_even_linked_double_star_surplus_clique G p n m hp hN H (by omega) hbig hhalf clique a
      (Finset.disjoint_left.mp dis mem) (join a mem)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_51_extra_leaf {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (p n m : ℕ) (hp : 2 ≤ p) (hn : p+m ≤ n) (A H : Finset V) (ha : A.card=n+1)
    (hh : H.card=n+p-1) (dis : Disjoint A H) (join : ∀ a∈A, ∀ h∈H, G.Adj a h)
    (a w : V) (aA : a∈A) (off : w∉H) (aw : G.Adj a w) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  let k := n+p-1
  obtain ⟨X0,hx⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin H k hh.ge
  let X1 := Fin.Embedding.cons X0 (show w∉Set.range X0 by rintro ⟨i,rfl⟩; exact off (hx _))
  have e : n+p = k+1 := by dsimp [k]; omega
  let X := (Fin.castOrderIso e).toEquiv.toEmbedding.trans X1
  have xm (i : Fin (n+p)) (hi : 0 < i.val) : X i∈H := by
    let j : Fin k := ⟨i.val-1,by dsimp [k]; omega⟩
    have he : Fin.cast e i=j.succ := Fin.ext (by dsimp [j]; omega)
    change X1 (Fin.cast e i)∈H; rw [he]; exact hx j
  have xz (i : Fin (n+p)) (hi : i.val=0) : X i=w := by
    have he : Fin.cast e i=0 := Fin.ext hi
    change X1 (Fin.cast e i)=w; rw [he]; rfl
  let B := A.erase w
  have ac : a∈B := Finset.mem_erase.mpr ⟨aw.ne,aA⟩
  have aux := Finset.pred_card_le_card_erase (a:=w) (s:=A)
  have bc : p+m ≤ B.card := by dsimp [B]; omega
  obtain ⟨S,hSB,hS,hAS⟩ : ∃ S ⊆ B, S.card=p+m ∧ a∈S := by
    obtain ⟨S,h1,h2,h3⟩ := Finset.exists_subsuperset_card_eq (show {a}⊆B by simpa using ac)
      (show ({a}:Finset V).card ≤ p+m by simp; omega) bc
    exact ⟨S,h2,h3,h1 (Finset.mem_singleton_self _)⟩
  let o := (Finset.equivFinOfCardEq hS).symm
  let f := o.trans (Equiv.swap (o ⟨0,by omega⟩) ⟨a,hAS⟩)
  let Y := f.toEmbedding.trans (Function.Embedding.subtype _)
  have ym (i) : Y i∈B := hSB (f i).property
  have y0 : Y ⟨0,by omega⟩=a := by simp [Y,f]
  apply ds1321_late_even_linked_double_star_four_input_reduction_45_cross_copy (by omega : 0 < p) X Y
  · intro i j he; by_cases z : i.val=0
    · exact (Finset.mem_erase.mp (ym j)).1 (he.symm.trans (xz i z))
    · exact Finset.disjoint_left.mp dis (Finset.mem_erase.mp (ym j)).2 (he ▸ xm i (by omega))
  · intro i _
    rw [y0]; by_cases z : i.val=0
    · rwa [xz i z]
    · exact join a aA _ (xm i (by omega))
  · intro j i hj _ ind; exact join _ (Finset.mem_erase.mp (ym j)).2 _ (xm i (by rcases ind with h|h <;> omega))
  · intro j _; exact (join _ (Finset.mem_erase.mp (ym j)).2 _ (xm _ (by dsimp; omega))).symm

private def ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map {V : Type*} {k : ℕ} (X Y : Fin k ↪ V) (i : Fin (2*k)) : V :=
  if i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_53_open_alternating {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k ↪ V) (hxy : ∀ i j, Y i ≠ X j)
    (hsame : ∀ i, G.Adj (Y i) (X i))
    (hnext : ∀ i j : Fin k, i.val+1=j.val → G.Adj (X i) (Y j)) :
    ∃ P : Fin (2*k) ↪ V, (∀ i, (∃ j, P i=Y j) ∨ ∃ j, P i=X j) ∧
      (∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j)) ∧
      P ⟨0,by omega⟩=Y ⟨0,by omega⟩ ∧ P ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩ := by
  let P : Fin (2*k) ↪ V := ⟨ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X,by
    intro i j h; dsimp [ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map] at h; split at h <;> split at h
    · have hh := congrArg Fin.val (Y.injective h); apply Fin.ext; dsimp at hh; omega
    · exact (hxy _ _ h).elim
    · exact (hxy _ _ h.symm).elim
    · have hh := congrArg Fin.val (X.injective h); apply Fin.ext; dsimp at hh; omega⟩
  refine ⟨P,?_,?_,?_,?_⟩
  · intro i; change (∃ j, ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X i=Y j) ∨ ∃ j, ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X i=X j
    unfold ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map; split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  · intro a b h
    change G.Adj (ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X a) (ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X b)
    unfold ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map; split <;> split
    · omega
    · have he : (⟨b.val/2,by omega⟩ : Fin k)=⟨a.val/2,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he]; exact hsame _
    · apply hnext; dsimp; omega
    · omega
  · change ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X ⟨0,by omega⟩=Y ⟨0,by omega⟩; simp [ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map]
  · change ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩
    unfold ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map
    rw [if_neg (by dsimp; omega)]
    apply congrArg X; apply Fin.ext; dsimp; omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_54_row_path_attach {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 1 ≤ k) (A H S : Finset V) (asize : n ≤ A.card)
    (asdis : Disjoint A S) (ahdis : Disjoint A H) (shdis : Disjoint S H)
    (join : ∀ a∈A, ∀ z∈H, G.Adj a z) (deg : ∀ s∈S, k+1+m ≤ (H.filter (G.Adj s)).card)
    (X : Fin (k+1) ↪ V) (Y : Fin k ↪ V) (xm : ∀ i, X i∈S) (ym : ∀ i, Y i∈H)
    (ed : ∀ i, G.Adj (X i.castSucc) (Y i) ∧ G.Adj (X i.succ) (Y i)) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  have supply := Finset.le_card_sdiff (Finset.univ.map Y) (H.filter (G.Adj (X 0)))
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at supply
  have rootdeg := deg (X 0) (xm 0)
  obtain ⟨w,h⟩ := Finset.card_pos.mp (show 0 < ((H.filter (G.Adj (X 0))) \ Finset.univ.map Y).card by omega)
  obtain ⟨wh,off⟩ := Finset.mem_sdiff.mp h
  obtain ⟨wh,ew⟩ := Finset.mem_filter.mp wh
  have wy : w ∉ Set.range Y := by rintro ⟨i,rfl⟩; exact off (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let Z := Fin.Embedding.cons Y wy
  have zm (i) : Z i∈H := Fin.cases wh ym i
  obtain ⟨P,vertices,path,first,last⟩ := ds1321_late_even_linked_double_star_four_input_reduction_53_open_alternating G (k+1) (by omega) X Z
    (fun i j e => Finset.disjoint_left.mp shdis (xm j) (e ▸ zm i))
    (fun i => Fin.cases ew.symm (fun j => (ed j).2.symm) i) (by
      intro i j; refine Fin.cases ?_ (fun b eq => ?_) j
      · intro eq; change i.val+1=0 at eq; omega
      · have e : i=b.castSucc := Fin.ext (by change i.val+1=b.val+1 at eq; simpa using eq)
        exact e ▸ (ed b).1)
  let x := X ⟨k+1-1,by omega⟩
  let B := H.filter (G.Adj x) \ Finset.univ.map Z
  have bc : m ≤ B.card := by
    have c := Finset.le_card_sdiff (Finset.univ.map Z) (H.filter (G.Adj x))
    simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at c
    have d := deg x (xm _)
    dsimp only [B]; omega
  have bh : B ⊆ H := Finset.sdiff_subset.trans (Finset.filter_subset ..)
  apply even_linked_double_star_leaves_on_spine G (k+1) n m (by omega) P path A B asize bc
    (by rw [Finset.card_union_of_disjoint (ahdis.mono_right bh)]; omega)
  · intro a ha
    refine ⟨?_,first ▸ (join a ha _ wh).symm⟩
    rintro ⟨i,rfl⟩
    rcases vertices i with ⟨j,h⟩|⟨j,h⟩
    · exact Finset.disjoint_left.mp ahdis ha (h ▸ zm j)
    · exact Finset.disjoint_left.mp asdis ha (h ▸ xm j)
  · intro b hb
    refine ⟨?_,last ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2⟩
    rintro ⟨i,rfl⟩
    rcases vertices i with ⟨j,h⟩|⟨j,h⟩
    · exact (Finset.mem_sdiff.mp hb).2 (h ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    · exact Finset.disjoint_left.mp shdis (h ▸ xm j) (bh hb)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_55_even_linked_double_star_tight_pure_side {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k n m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : 2*m+(k+1) ≤ n)
    (A H J : Finset V) (ac : A.card=n+1) (hc : H.card=n+(k+1)-1) (jc : J.card=k)
    (ah : Disjoint A H) (aj : Disjoint A J) (jh : Disjoint J H)
    (join : ∀ a∈A, ∀ z∈H, G.Adj a z)
    (cover : ∀ S : Finset V, Disjoint S H → S.card=k+1 →
      (∀ s ∈ S, n-m ≤ (H.filter (G.Adj s)).card) →
      ∃ X : Fin (k+1) ↪ V, ∃ Y : Fin k ↪ V, (∀ i, X i ∈ S) ∧ (∀ i, Y i ∈ H) ∧
      ∀ i, G.Adj (X i.castSucc) (Y i) ∧ G.Adj (X i.succ) (Y i)) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  by_cases extra : ∃ a∈A, ∃ w∉H, G.Adj a w
  · obtain ⟨a,ha,w,hw,e⟩ := extra
    exact Or.inl (ds1321_late_even_linked_double_star_four_input_reduction_51_extra_leaf G (k+1) n m (by omega) (by omega) A H ac hc ah join a w ha hw e)
  push Not at extra
  let S := A∪J
  have sc : S.card=n+(k+1) := by rw [Finset.card_union_of_disjoint aj,ac,jc]; omega
  have sh : Disjoint S H := Finset.disjoint_left.mpr fun v hv hh => (Finset.mem_union.mp hv).elim
    (fun h => Finset.disjoint_left.mp ah h hh) (fun h => Finset.disjoint_left.mp jh h hh)
  have miss (v) (hv : v∈S) : (S.filter (Gᶜᶜ.Adj v)).card ≤ (k+1)-2 := by
    have sub : S.filter (Gᶜᶜ.Adj v) ⊆ J.erase v := by
      intro u hu
      obtain ⟨su,e⟩ := Finset.mem_filter.mp hu
      have r : G.Adj v u := by simpa using e
      have nu : u∉A := fun h => extra u h v (Finset.disjoint_left.mp sh hv) r.symm
      exact Finset.mem_erase.mpr ⟨r.ne.symm,(Finset.mem_union.mp su).resolve_left nu⟩
    by_cases vj : v∈J
    · have h := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem vj,jc] at h
      omega
    · have va := (Finset.mem_union.mp hv).resolve_right vj
      have empty : S.filter (Gᶜᶜ.Adj v)=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro u hu
        obtain ⟨su,e⟩ := Finset.mem_filter.mp hu
        exact extra v va u (Finset.disjoint_left.mp sh su) (by simpa using e))
      rw [empty]; simp
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  by_cases blue : ∃ z∈J, (k+1)+m ≤ (H.filter (Gᶜ.Adj z)).card
  · right
    obtain ⟨z,hz,d⟩ := blue
    obtain ⟨f,hf,h0,_⟩ := even_linked_double_star_dense_spanning (V:=V) Gᶜ (k+1) (n-((k+1)+m)) m
      (by omega) S (by omega) (by
        intro v hv
        refine le_trans (le_of_eq (congrArg Finset.card ?_)) (miss v hv)
        ext w; simp only [Finset.mem_filter]) z a (Finset.mem_union_right _ hz) (Finset.mem_union_left _ ha)
      (fun e => Finset.disjoint_left.mp aj (e ▸ ha) hz)
    obtain ⟨L,hL⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin (H.filter (Gᶜ.Adj z)) ((k+1)+m) d
    apply ds1321_late_even_linked_double_star_four_input_reduction_47_grow (by omega : 0 < k+1) (by omega : (k+1)+m ≤ n) S f hf L
    · intro i h; exact Finset.disjoint_left.mp sh h (Finset.mem_filter.mp (hL i)).1
    · intro i; rw [h0]; exact (Finset.mem_filter.mp (hL i)).2
  · left
    push Not at blue
    let R := insert a J
    have aJ : a∉J := Finset.disjoint_left.mp aj ha
    have rc : R.card=k+1 := by simp [R,aJ,jc]
    have rs : R⊆S := by
      intro z h; rcases Finset.mem_insert.mp h with rfl|j
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ j
    have redDeg (z) (hz : z∈R) : n-m ≤ (H.filter (G.Adj z)).card := by
      rcases Finset.mem_insert.mp hz with eqz|j
      · subst z
        have eq : H.filter (G.Adj a)=H := Finset.filter_true_of_mem (join a ha)
        rw [eq]; omega
      · have e : H.filter (fun h => ¬G.Adj z h)=H.filter (Gᶜ.Adj z) := by
          ext h; by_cases hh : h∈H
          · have ne : z≠h := fun e => Finset.disjoint_left.mp jh j (e ▸ hh)
            simp [hh,SimpleGraph.compl_adj,ne]
          · simp [hh]
        have c := Finset.card_filter_add_card_filter_not (s:=H) (p:=G.Adj z)
        rw [e] at c
        have b := blue z j; omega
    have rh := sh.mono_left rs
    obtain ⟨X,Y,xm,ym,ed⟩ := cover R rh rc redDeg
    have ar : Disjoint (A.erase a) R := by
      apply Finset.disjoint_left.mpr
      intro z hz h
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
      exact (Finset.mem_insert.mp h).elim ne (Finset.disjoint_left.mp aj mem)
    apply ds1321_late_even_linked_double_star_four_input_reduction_54_row_path_attach G k n m hk (A.erase a) H R
      (by rw [Finset.card_erase_of_mem ha,ac]; omega) ar (ah.mono_left (Finset.erase_subset ..)) rh
      (fun u h => join u (Finset.mem_erase.mp h).2) (fun s hs => (show k+1+m ≤ n-m by omega).trans (redDeg s hs))
      X Y xm ym ed

private theorem ds1321_late_even_linked_double_star_four_input_reduction_56_even_linked_double_star_sparse_support_upper {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : k ≤ n)
    (hN : Fintype.card V=max (2*n+2*(k+1)-1) (n+2*m+3*(k+1)-1))
    (A H J : Finset V) (ac : A.card=n+1) (jc : J.card ≤ k)
    (parts : H.card+A.card+J.card=Fintype.card V)
    (ah : Disjoint A H) (aj : Disjoint A J) (jh : Disjoint J H) (join : ∀ a∈A, ∀ x∈H, G.Adj a x)
    (cover : ∀ (S : Finset V) (δ : ℕ), Disjoint S H → S.card=k+1 → k+1 ≤ δ → H.card+1 ≤ 2*δ →
      (∀ s∈S, δ ≤ (H.filter (G.Adj s)).card) →
      ∃ X : Fin (k+1) ↪ V, ∃ Y : Fin k ↪ V, (∀ i, X i ∈ S) ∧ (∀ i, Y i ∈ H) ∧
      ∀ i, G.Adj (X i.castSucc) (Y i) ∧ G.Adj (X i.succ) (Y i)) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  by_cases big : n+(k+1) ≤ H.card
  · exact ds1321_late_even_linked_double_star_four_input_reduction_50_even_linked_double_star_large_pure_side G (k+1) n m (by omega) (by omega) hm
      (by omega) A H ac ah join big (by omega) (by omega)
  · apply ds1321_late_even_linked_double_star_four_input_reduction_55_even_linked_double_star_tight_pure_side G k n m hk hm (by omega) A H J ac
      (by omega) (by omega) ah aj jh join
    intro S dis sz ds
    apply cover S (n-m) dis sz (by omega) (by omega) ds

private theorem ds1321_late_even_linked_double_star_four_input_reduction_57_from_small {V : Type*} [DecidableEq V] [Fintype V] (K : SimpleGraph V)
    [DecidableRel K.Adj] (k n m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : k ≤ n)
    (hN : Fintype.card V=max (2*n+2*(k+1)-1) (n+2*m+3*(k+1)-1))
    (A W B : Finset V) (r b : V) (hr : r∉A) (hb : b∉A) (hA : A.card=n+1)
    (hW : ∀ w, w∈W ↔ w∉A ∧ w≠r ∧ w≠b) (sub : B⊆W) (small : B.card < k)
    (join : ∀ a∈A, K.Adj r a) (pure : ∀ w∈W, w∉B → ∀ a∈A, K.Adj w a)
    (cover : ds1321_late_even_linked_double_star_four_input_reduction_41_cover V k) :
    (even_linked_double_star (k+1) n m).IsContained K ∨ (even_linked_double_star (k+1) n m).IsContained Kᶜ := by
  classical
  let J := insert b B
  let H := Aᶜ \ J
  have jA : J⊆Aᶜ := by
    intro j hj
    rcases Finset.mem_insert.mp hj with eq|mem
    · exact Finset.mem_compl.mpr (eq ▸ hb)
    · exact Finset.mem_compl.mpr ((hW j).mp (sub mem)).1
  have jc : J.card ≤ k := (Finset.card_insert_le ..).trans (by omega)
  have part := Finset.card_sdiff_of_subset jA
  have pa := Finset.card_compl_add_card A
  have le := Finset.card_le_card jA
  refine ds1321_late_even_linked_double_star_four_input_reduction_56_even_linked_double_star_sparse_support_upper K k n m hk hm hn hN A H J hA jc
    (by dsimp only [H]; omega) (disjoint_compl_right.mono_right Finset.sdiff_subset)
    (disjoint_compl_right.mono_right jA) (Finset.disjoint_left.mpr (fun _ h e => (Finset.mem_sdiff.mp e).2 h)) ?_ ?_
  · intro a ha w hw
    obtain ⟨wc,nj⟩ := Finset.mem_sdiff.mp hw
    by_cases eq : w=r
    · rw [eq]; exact (join a ha).symm
    · have wp : w∈W := (hW w).mpr ⟨Finset.mem_compl.mp wc,eq,fun e => nj (Finset.mem_insert.mpr (Or.inl e))⟩
      exact (pure w wp (fun e => nj (Finset.mem_insert_of_mem e)) a ha).symm
  · intro S δ; exact cover K S H δ

private theorem ds1321_late_even_linked_double_star_four_input_reduction_58_reserve {V : Type*} [DecidableEq V] (S U : Finset V) (m : ℕ)
    (hU : U ⊆ S) (hm : m ≤ S.card) :
    ∃ F : Finset V, F ⊆ S ∧ F.card=m ∧ (U ⊆ F ∨ F ⊆ U) := by
  by_cases h : m ≤ U.card
  · obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨F,hF.trans hU,hc,Or.inr hF⟩
  · obtain ⟨F,hF,hFS,hc⟩ := Finset.exists_subsuperset_card_eq hU (by omega : U.card ≤ m) hm
    exact ⟨F,hFS,hc,Or.inl hF⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_59_attach {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (A W : Finset V) (r a : V) (hrA : r ∉ A) (hrW : r ∉ W) (ha : a ∈ A) (hAW : Disjoint A W)
    (hcard : n+1 ≤ A.card) (hr : ∀ z ∈ A, G.Adj r z)
    (P : Fin (2*k) ↪ V) (hP : ∀ i, P i ∈ W)
    (hpath : ∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j))
    (haP : G.Adj a (P ⟨0,by omega⟩)) (D : Finset V) (hDW : D ⊆ W)
    (hD : ∀ i, P i ∉ D) (hd : m ≤ (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨L,hL⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))) m hd
  let F (i : Fin (2*(k+1))) := if h : i.val < 2 then (if i.val=0 then r else a) else P ⟨i.val-2,by omega⟩
  have hAW' (x y) (hx : x ∈ A) (hy : y ∈ W) : x ≠ y := fun he => Finset.disjoint_left.mp hAW hx (he ▸ hy)
  have hR' (i) : R i ∈ D := (Finset.mem_filter.mp (hR i)).1
  have hL' (i) : L i ∈ A := (Finset.mem_erase.mp (hL i)).2
  have hrn (v) (h : v ∈ W) : r ≠ v := fun he => hrW (he ▸ h)
  have hra : r ≠ a := fun he => hrA (he ▸ ha)
  have hDis (i j) : P i ≠ R j := fun he => hD i (he ▸ hR' j)
  have hF0 (i : Fin (2*(k+1))) (h : i.val=0) : F i=r := by simp only [F,dif_pos (show i.val < 2 by omega),if_pos h]
  have hF1 (i : Fin (2*(k+1))) (h : i.val=1) : F i=a := by simp only [F,dif_pos (show i.val < 2 by omega),if_neg (show i.val ≠ 0 by omega)]
  have hF2 (i : Fin (2*(k+1))) (h : 2 ≤ i.val) : F i=P ⟨i.val-2,by omega⟩ := by
    simp only [F,dif_neg (show ¬i.val < 2 by omega)]
  apply ds1321_late_even_linked_double_star_four_input_reduction_42_copy_of_arrays F L R
  · apply ds1321_late_even_linked_double_star_four_input_reduction_44_sum_inj
    · intro i j he
      rcases (show i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val by omega) with h|h|h <;>
        rcases (show j.val=0 ∨ j.val=1 ∨ 2 ≤ j.val by omega) with h'|h'|h'
      all_goals first | rw [hF0 i h] at he | rw [hF1 i h] at he | rw [hF2 i h] at he
      all_goals first | rw [hF0 j h'] at he | rw [hF1 j h'] at he | rw [hF2 j h'] at he
      all_goals first
        | exact (hra he).elim | exact (hra he.symm).elim
        | exact (hrn _ (hP _) he).elim | exact (hrn _ (hP _) he.symm).elim
        | exact (hAW' _ _ ha (hP _) he).elim | exact (hAW' _ _ ha (hP _) he.symm).elim
        | have hh := congrArg Fin.val (P.injective he); apply Fin.ext; dsimp at hh; omega
        | apply Fin.ext; omega
    · exact ds1321_late_even_linked_double_star_four_input_reduction_44_sum_inj L.injective R.injective (fun i j => hAW' _ _ (hL' i) (hDW (hR' j)))
    · rintro i (j|j) he
      · change F i=L j at he
        dsimp [F] at he; split at he
        · split at he
          · exact hrA (he ▸ hL' j)
          · exact (Finset.mem_erase.mp (hL j)).1 he.symm
        · exact hAW' _ _ (hL' j) (hP _) he.symm
      · change F i=R j at he
        dsimp [F] at he; split at he
        · split at he
          · exact hrn _ (hDW (hR' j)) he
          · exact hAW' _ _ ha (hDW (hR' j)) he
        · exact hDis _ _ he
  · intro i j hij
    rcases (show i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val by omega) with h|h|h
    · rw [hF0 i h,hF1 j (by omega)]; exact hr _ ha
    · rw [hF1 i h,hF2 j (by omega)]
      have hj : j.val-2=0 := by omega
      simpa only [hj] using haP
    · rw [hF2 i h,hF2 j (by omega)]
      apply hpath; dsimp; omega
  · intro i hi j; rw [hF0 i hi]; exact hr _ (hL' j)
  · intro i hi j
    have hidx : i.val-2=2*k-1 := by omega
    rw [hF2 i (by omega)]; simpa only [hidx] using (Finset.mem_filter.mp (hR j)).2

private theorem ds1321_late_even_linked_double_star_four_input_reduction_60_twostep_large {k : ℕ} (hk : 0 < k) (S : Finset (Fin (2*k)))
    (hS : S.Nonempty) (hrot : ∀ i ∈ S, finRotate _ (finRotate _ i) ∈ S) : k ≤ S.card := by
  classical
  letI : NeZero (2*k) := ⟨by omega⟩
  obtain ⟨u,hu⟩ := hS
  have walk (t : ℕ) : u+((2*t : ℕ) : Fin (2*k)) ∈ S := by
    induction t with
    | zero => simpa using hu
    | succ t ih =>
      have hh := hrot _ ih
      rw [finRotate_apply,finRotate_apply] at hh
      rw [Nat.mul_succ, Nat.cast_add]
      simpa only [Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using hh
  let e : Fin k ↪ Fin (2*k) := ⟨fun i => u+(⟨2*i.val,by omega⟩ : Fin (2*k)),by
    intro a b h
    change u+(⟨2*a.val,by omega⟩ : Fin (2*k))=u+⟨2*b.val,by omega⟩ at h
    have eq : (⟨2*a.val,by omega⟩ : Fin (2*k))=⟨2*b.val,by omega⟩ := add_left_cancel h
    have z := congrArg Fin.val eq; apply Fin.ext; change 2*a.val=2*b.val at z; omega⟩
  have sub : Finset.univ.map e ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    have he : ((2*i.val : ℕ) : Fin (2*k))=⟨2*i.val,by omega⟩ := by
      apply Fin.ext; rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    change u+(⟨2*i.val,by omega⟩ : Fin (2*k)) ∈ S
    rw [← he]; exact walk i.val
  simpa using Finset.card_le_card sub

private theorem ds1321_late_even_linked_double_star_four_input_reduction_61_boundary_gain {k : ℕ} (hk : 0 < k) (I T : Finset (Fin (2*k))) (hI : I.Nonempty)
    (ht : T.card < k) (hp : ∀ i ∈ I, (finRotate _).symm i ∈ T) (hs : ∀ i ∈ I, finRotate _ i ∈ T) :
    I.card < T.card := by
  let R := finRotate (2*k)
  have h1 : I.map R.toEmbedding ⊆ T := by
    intro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi; exact hs j hj
  have h2 : I.map R.symm.toEmbedding ⊆ T := by
    intro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi; exact hp j hj
  by_contra! hc
  have he : T=I.map R.symm.toEmbedding := (Finset.eq_of_subset_of_card_le h2 (by simpa using hc)).symm
  have hi := ds1321_late_even_linked_double_star_four_input_reduction_60_twostep_large hk I hI (by
    intro i hi
    have hm := hs i hi
    rw [he] at hm
    obtain ⟨a,ha,h⟩ := Finset.mem_map.mp hm
    have heq : a=R (R i) := (R.apply_symm_apply a).symm.trans (congrArg R h)
    exact heq ▸ ha)
  have h := Finset.card_le_card h1; simp only [Finset.card_map] at h; omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_62_rot_val {N : ℕ} (hN : 1 < N) (i : Fin N) :
    (finRotate N i).val = if i.val+1 < N then i.val+1 else 0 := by
  cases N with
  | zero => exact i.elim0
  | succ q =>
    rw [coe_finRotate]; split <;> rename_i h
    · subst i; simp
    · have hi := Fin.val_lt_last h
      rw [if_pos (by omega)]

private theorem ds1321_late_even_linked_double_star_four_input_reduction_63_long_arc {V : Type*} (G : SimpleGraph V) (N : ℕ) (hN : 1 < N)
    (Z : Fin N ↪ V) (hZ : ∀ i, G.Adj (Z i) (Z (finRotate N i))) (q : Fin N) :
    ∃ P : Fin N ↪ V, (∀ i, ∃ j, P i=Z j) ∧ (∀ i j, i.val+1=j.val → G.Adj (P i) (P j)) ∧
      P ⟨0,by omega⟩ = Z (finRotate N q) ∧ P ⟨N-1,by omega⟩ = Z q := by
  letI : NeZero N := ⟨by omega⟩
  let u := finRotate N q
  let f : Fin N ↪ V := ⟨fun i => Z (u+i),fun _ _ he => add_left_cancel (Z.injective he)⟩
  have hv (i j : Fin N) (hij : i.val+1=j.val) : finRotate N (u+i)=u+j := by
    have he : i+1=j := Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact hij)
    rw [finRotate_apply,←he,add_assoc]
  refine ⟨f,fun i => ⟨_,rfl⟩,fun i j hij => ?_,?_,?_⟩
  · change G.Adj (Z (u+i)) (Z (u+j)); rw [←hv i j hij]; exact hZ _
  · change Z (u+0)=_; simp [u]
  · let l : Fin N := ⟨N-1,by omega⟩
    have hl : l+1=0 := by
      apply Fin.ext; rw [←finRotate_apply,ds1321_late_even_linked_double_star_four_input_reduction_62_rot_val hN]; dsimp [l]; split <;> omega
    change Z (u+l)=Z q
    congr 1
    calc
      u+l = q+(l+1) := by dsimp [u]; rw [finRotate_apply]; abel
      _ = q := by rw [hl,add_zero]

private theorem ds1321_late_even_linked_double_star_four_input_reduction_64_cycle_endpoint_caps {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 2 ≤ k) (b : V) (A W : Finset V)
    (hbA : b ∉ A) (hbW : b ∉ W) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hb : ∀ a ∈ A, G.Adj b a)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W) (hc : ∀ i, G.Adj (Z i) (Z (finRotate _ i)))
    (hav : ¬(even_linked_double_star (k+1) n m).IsContained G) (i : Fin (2*k)) (hi : ∃ a ∈ A, G.Adj (Z i) a) :
    let D := W \ Finset.univ.map Z
    (D.filter (G.Adj (Z ((finRotate _).symm i)))).card < m ∧
      (D.filter (G.Adj (Z (finRotate _ i)))).card < m := by
  classical
  let C := Finset.univ.map Z
  let D := W \ C
  obtain ⟨a,ha,hia⟩ := hi
  have cap (P : Fin (2*k) ↪ V) (hp : ∀ z, ∃ j, P z=Z j)
      (hed : ∀ u v : Fin (2*k), u.val+1=v.val → G.Adj (P u) (P v)) (h0 : P ⟨0,by omega⟩=Z i) :
      (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card < m := by
    have hPC z : P z ∈ C := by obtain ⟨j,hj⟩ := hp z; rw [hj]; exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
    by_contra! hh
    exact hav (ds1321_late_even_linked_double_star_four_input_reduction_59_attach G k n m hk A W b a hbA hbW ha hAW hA hb P (fun z => hZ (hPC z)) hed
      (h0 ▸ hia.symm) D Finset.sdiff_subset (fun z h => (Finset.mem_sdiff.mp h).2 (hPC z)) hh)
  constructor
  · obtain ⟨P,hp,he,h0,h1⟩ := ds1321_late_even_linked_double_star_four_input_reduction_63_long_arc G (2*k) (by omega) Z hc ((finRotate _).symm i)
    have h := cap P hp he (by rw [h0,Equiv.apply_symm_apply])
    rwa [h1] at h
  · obtain ⟨P,hp,he,h0,h1⟩ := ds1321_late_even_linked_double_star_four_input_reduction_63_long_arc G (2*k) (by omega) Z hc i
    let Q : Fin (2*k) ↪ V := ⟨fun z => P z.rev,fun _ _ h => Fin.rev_injective (P.injective h)⟩
    have eq0 : (⟨0,by omega⟩ : Fin (2*k)).rev=⟨2*k-1,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
    have eq1 : (⟨2*k-1,by omega⟩ : Fin (2*k)).rev=⟨0,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
    have h := cap Q (fun z => hp z.rev) (fun u v heq => (he v.rev u.rev (by simp only [Fin.val_rev]; omega)).symm)
      (by change P _=Z i; rw [eq0,h1])
    change (D.filter (G.Adj (P _))).card < m at h
    rwa [eq1,h0] at h

private theorem ds1321_late_even_linked_double_star_four_input_reduction_65_distinct_bridges {I V : Type*} [DecidableEq I] [DecidableEq V]
    (S : Finset I) (B : Finset V) (hS : 1 < S.card) (hB : 1 < B.card) (red : I → V → Prop)
    (each : ∀ i ∈ S, ∃ w ∈ B, red i w) (avoid : ¬ ∃ w ∈ B, ∀ i ∈ S, ¬red i w) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ c ∈ B, ∃ d ∈ B, c ≠ d ∧ red x c ∧ red y d := by
  classical
  by_contra bad
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hS
  obtain ⟨c,hc,huc⟩ := each u hu
  obtain ⟨d,hd,hvd⟩ := each v hv
  have unique (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hxy : x ≠ y) (a) (ha : a ∈ B) (b) (hb : b ∈ B)
      (hxa : red x a) (hyb : red y b) : a=b := by
    by_contra hh; exact bad ⟨x,hx,y,hy,hxy,a,ha,b,hb,hh,hxa,hyb⟩
  have hcd := unique u hu v hv huv c hc d hd huc hvd
  subst d
  obtain ⟨b,hb,hbc⟩ : ∃ b ∈ B, b ≠ c := by
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (B.erase c).card by rw [Finset.card_erase_of_mem hc]; omega)
    exact ⟨b,(Finset.mem_erase.mp hb).2,(Finset.mem_erase.mp hb).1⟩
  apply avoid
  refine ⟨b,hb,?_⟩
  intro x hx hxb
  by_cases he : x=u
  · subst x; exact hbc (unique u hu v hv huv b hb c hc hxb hvd)
  · exact hbc (unique x hx u hu he b hb c hc hxb huc)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_66_initial_order {V : Type*} [Fintype V] {N : ℕ} (hN : Fintype.card V=N)
    (a b : Fin N) (hab : a ≠ b) (x y : V) (hxy : x ≠ y) :
    ∃ P : Fin N ≃ V, P a=x ∧ P b=y := by
  classical
  let e := (Fintype.equivFinOfCardEq hN).symm
  let Q := e.trans (Equiv.swap (e a) x)
  have ha : Q a=x := by simp [Q]
  have hne : x ≠ Q b := fun h => hab (Q.injective (ha.trans h))
  refine ⟨Q.trans (Equiv.swap (Q b) y),?_,by simp⟩
  simpa only [Equiv.trans_apply,ha] using Equiv.swap_apply_of_ne_of_ne hne hxy

private theorem ds1321_late_even_linked_double_star_four_input_reduction_67_pivot_cap {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (r : V) (A W : Finset V) (hrA : r ∉ A) (hrW : r ∉ W) (hAW : Disjoint A W)
    (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W)
    (hcycle : ∀ i, G.Adj (Z i) (Z (finRotate _ i)))
    (t : Fin (2*k)) (w : V) (hw : w ∈ W) (hwZ : w ∉ Finset.univ.map Z)
    (ha : ∃ a ∈ A, G.Adj w a) (hwt : G.Adj w (Z t))
    (havoid : ¬(even_linked_double_star (k+1) n m).IsContained G) :
    ((W \ Finset.univ.map Z).filter (G.Adj (Z (finRotate _ (finRotate _ t))))).card < m := by
  classical
  letI : NeZero (2*k) := ⟨by omega⟩
  let o := finRotate (2*k) t
  let s := finRotate (2*k) o
  have hZm (i) : Z i ∈ Finset.univ.map Z := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hZn (i) : Z i ≠ w := fun he => hwZ (he ▸ hZm i)
  let F (i : Fin (2*k)) := if i=0 then w else Z (o-i)
  let P : Fin (2*k) ↪ V := ⟨F,by
    intro i j he
    by_cases hi : i=0 <;> by_cases hj : j=0
    · exact hi.trans hj.symm
    · exact (hZn _ (by simpa [F,hi,hj] using he.symm)).elim
    · exact (hZn _ (by simpa [F,hi,hj] using he)).elim
    · apply sub_right_inj.mp
      exact Z.injective (by simpa only [F,if_neg hi,if_neg hj] using he)⟩
  have hP (i) : P i ∈ W := by
    change F i ∈ W
    by_cases hi : i=0
    · simpa only [F,if_pos hi] using hw
    · simp only [F,if_neg hi]; exact hZ (hZm _)
  have hpath (i j : Fin (2*k)) (hij : i.val+1=j.val) : G.Adj (P i) (P j) := by
    have hj : j ≠ 0 := by intro h; subst j; simp at hij
    have he : i+1=j := Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact hij)
    change G.Adj (F i) (F j)
    by_cases hi : i=0
    · have hj1 : j=1 := by rw [←he,hi,zero_add]
      have ht : o-j=t := by rw [hj1]; dsimp [o]; rw [finRotate_apply,add_sub_cancel_right]
      simpa only [F,if_pos hi,if_neg hj,ht] using hwt
    · have ht : finRotate (2*k) (o-j)=o-i := by rw [finRotate_apply,←he]; abel
      simp only [F,if_neg hi,if_neg hj]; exact (ht ▸ hcycle (o-j)).symm
  let l : Fin (2*k) := ⟨2*k-1,by omega⟩
  have hl : l ≠ 0 := by intro he; have hh := congrArg Fin.val he; dsimp [l] at hh; omega
  have hl1 : l+1=0 := by
    apply Fin.ext; rw [←finRotate_apply,ds1321_late_even_linked_double_star_four_input_reduction_62_rot_val (by omega : 1 < 2*k)]; dsimp [l]; split <;> omega
  have hlast : P l=Z s := by
    change F l=Z s
    rw [show F l=Z (o-l) by simp only [F,if_neg hl]]
    congr 1; dsimp [s]; rw [finRotate_apply,sub_eq_iff_eq_add]
    calc
      o = o+(l+1) := by rw [hl1,add_zero]
      _ = o+1+l := by abel
  by_contra! hd
  obtain ⟨a,ha,hwa⟩ := ha
  let D := (W \ Finset.univ.map Z).filter (G.Adj (Z s))
  let E := D.erase w
  have hED : E ⊆ D := Finset.erase_subset _ _
  have hEC : ∀ v ∈ E, v ∉ Finset.univ.map Z := fun _ hv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hED hv)).1).2
  have ho : Z o ∉ E := fun h => hEC _ h (hZm _)
  have hleaf (v) (hv : v ∈ insert (Z o) E) : G.Adj (Z s) v := by
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact (hcycle o).symm
    · exact (Finset.mem_filter.mp (hED hv)).2
  apply havoid
  apply ds1321_late_even_linked_double_star_four_input_reduction_59_attach G k n m hk A W r a hrA hrW ha hAW hA hr P hP hpath
    (by change G.Adj a (F 0); simpa [F] using hwa.symm) (insert (Z o) E)
  · intro v hv; rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hZ (hZm _)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hED hv)).1).1
  · intro i hi
    by_cases h : i=0
    · have hh : P i=w := by change F i=w; simp [F,h]
      rw [hh] at hi
      rcases Finset.mem_insert.mp hi with hh|hh
      · exact hZn _ hh.symm
      · exact (Finset.mem_erase.mp hh).1 rfl
    · have hh : P i=Z (o-i) := by change F i=_; simp [F,h]
      rw [hh] at hi
      rcases Finset.mem_insert.mp hi with hh|hh
      · have he := Z.injective hh
        have hi' : o-i=o-0 := by simpa using he
        exact h (sub_right_inj.mp hi')
      · exact hEC _ hh (hZm _)
  · change m ≤ ((insert (Z o) E).filter (G.Adj (P l))).card
    rw [hlast,Finset.filter_true_of_mem hleaf,Finset.card_insert_of_notMem ho]
    have hD : m ≤ D.card := hd
    by_cases hw' : w ∈ D
    · dsimp [E]; rw [Finset.card_erase_of_mem hw']; omega
    · simpa [E,Finset.erase_eq_of_notMem hw'] using (by omega : m ≤ D.card+1)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_68_reserve_obstruction {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (r : V) (A W E D F : Finset V)
    (hrA : r ∉ A) (hrW : r ∉ W) (hAW : Disjoint A W) (hA : n+1 ≤ A.card)
    (hr : ∀ a ∈ A, G.Adj r a) (hE : E ⊆ W) (hD : D ⊆ W) (hd : k+2*m-1 ≤ D.card)
    (hdis : Disjoint E D) (hF : F ⊆ D) (hFc : m ≤ F.card)
    (hFa : ∀ w ∈ F, ∃ a ∈ A, G.Adj w a)
    (hc : ∀ x ∈ E, (D.filter (fun v => ¬G.Adj x v)).card ≤ m-1)
    (hav : ¬(even_linked_double_star (k+1) n m).IsContained G) : E.card < k := by
  classical
  by_contra! hh
  obtain ⟨S,hSE,hSc⟩ := Finset.exists_subset_card_eq hh
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hv := even_linked_double_star_dense_neighbors_pure G k n m hk hm r A W S D hrA hrW hAW hA hr
    (hSE.trans hE) hD (hdis.mono_left hSE) hSc hd (fun y hy => hc y (hSE hy)) hav x hx
  have hsub : F ⊆ D.filter (fun v => ¬G.Adj x v) := by
    intro w hw
    obtain ⟨a,ha,hwa⟩ := hFa w hw
    exact Finset.mem_filter.mpr ⟨hF hw,fun h => hv w (hF hw) h a ha hwa⟩
  have h1 := Finset.card_le_card hsub
  have h2 := hc x (hSE hx)
  omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_69_sparse_flip {V : Type*} [DecidableEq V] (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj] (x : V)
    (D : Finset V) (hx : x ∉ D) (flip : ∀ z, x ≠ z → (¬J.Adj x z ↔ H.Adj x z)) (m : ℕ)
    (h : (D.filter (H.Adj x)).card < m) : (D.filter (fun v => ¬J.Adj x v)).card ≤ m-1 := by
  classical
  have he : D.filter (fun v => ¬J.Adj x v) = D.filter (H.Adj x) := by
    ext z
    by_cases hz : z ∈ D
    · have hn : x ≠ z := fun he => hx (he ▸ hz)
      simp [hz,flip z hn]
    · simp [hz]
  rw [he]; omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_70_greedy {V : Type*} [DecidableEq V] {k : ℕ}
    (pool : Fin k → Finset V) (h : ∀ i, i.val < (pool i).card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ pool i := by
  induction k with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (fun i => pool i.castSucc) (fun i => h i.castSucc)
    have hcard : (Finset.univ.map f).card < (pool (Fin.last k)).card := by
      simpa using h (Fin.last k)
    obtain ⟨z,hz,hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hnot : z ∉ Set.range f := by
      rintro ⟨i,rfl⟩; exact hnew (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    refine ⟨⟨Fin.snoc f z,Fin.snoc_injective_of_injective f.injective hnot⟩,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hz
    · simpa using hf j

private theorem ds1321_late_even_linked_double_star_four_input_reduction_71_open_alternating {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k ↪ V) (hxy : ∀ i j, Y i ≠ X j)
    (hsame : ∀ i, G.Adj (Y i) (X i))
    (hnext : ∀ i j : Fin k, i.val+1=j.val → G.Adj (X i) (Y j)) :
    ∃ P : Fin (2*k) ↪ V, (∀ i, (∃ j, P i=Y j) ∨ ∃ j, P i=X j) ∧
      (∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j)) ∧
      P ⟨0,by omega⟩=Y ⟨0,by omega⟩ ∧ P ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩ := by
  let P : Fin (2*k) ↪ V := ⟨ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X,by
    intro i j h; dsimp [ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map] at h; split at h <;> split at h
    · have hh := congrArg Fin.val (Y.injective h); apply Fin.ext; dsimp at hh; omega
    · exact (hxy _ _ h).elim
    · exact (hxy _ _ h.symm).elim
    · have hh := congrArg Fin.val (X.injective h); apply Fin.ext; dsimp at hh; omega⟩
  refine ⟨P,?_,?_,?_,?_⟩
  · intro i; change (∃ j, ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X i=Y j) ∨ ∃ j, ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X i=X j
    unfold ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map; split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  · intro a b h
    change G.Adj (ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X a) (ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X b)
    unfold ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map; split <;> split
    · omega
    · have he : (⟨b.val/2,by omega⟩ : Fin k)=⟨a.val/2,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he]; exact hsame _
    · apply hnext; dsimp; omega
    · omega
  · change ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X ⟨0,by omega⟩=Y ⟨0,by omega⟩; simp [ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map]
  · change ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map Y X ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩
    unfold ds1321_late_even_linked_double_star_four_input_reduction_52_alt_map
    rw [if_neg (by dsimp; omega)]
    apply congrArg X; apply Fin.ext; dsimp; omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_72_three_order {V : Type*} (u : V) {l j : ℕ} (L : Fin l ↪ V) (E : Fin j ↪ V)
    (hL : ∀ i, u ≠ L i) (hE : ∀ i, u ≠ E i) (hdis : ∀ i z, L i ≠ E z) :
    ∃ X : Fin (1+l+j) ↪ V, X ⟨0,by omega⟩=u ∧
      (∀ i : Fin l, X ⟨i.val+1,by omega⟩=L i) ∧
      ∀ i : Fin j, X ⟨l+1+i.val,by omega⟩=E i := by
  let f (i : Fin (1+l+j)) := if h : i.val=0 then u else if h : i.val ≤ l then L ⟨i.val-1,by omega⟩ else E ⟨i.val-(l+1),by omega⟩
  have f0 (i : Fin (1+l+j)) (h : i.val=0) : f i=u := by simp only [f,dif_pos h]
  have fL (i : Fin (1+l+j)) (h : 0 < i.val) (h' : i.val ≤ l) : f i=L ⟨i.val-1,by omega⟩ := by
    simp only [f,dif_neg (show i.val≠0 by omega),dif_pos h']
  have fE (i : Fin (1+l+j)) (h : l < i.val) : f i=E ⟨i.val-(l+1),by omega⟩ := by
    simp only [f,dif_neg (show i.val≠0 by omega),dif_neg (show ¬i.val ≤ l by omega)]
  let X : Fin (1+l+j) ↪ V := ⟨f,by
    intro a b he
    rcases (show a.val=0 ∨ (0 < a.val ∧ a.val ≤ l) ∨ l < a.val by omega) with h|⟨h,g⟩|h <;>
      rcases (show b.val=0 ∨ (0 < b.val ∧ b.val ≤ l) ∨ l < b.val by omega) with h'|⟨h',g'⟩|h'
    all_goals first | rw [f0 a h] at he | rw [fL a h g] at he | rw [fE a h] at he
    all_goals first | rw [f0 b h'] at he | rw [fL b h' g'] at he | rw [fE b h'] at he
    all_goals first
      | have hh := congrArg Fin.val (L.injective he); apply Fin.ext; dsimp at hh; omega
      | have hh := congrArg Fin.val (E.injective he); apply Fin.ext; dsimp at hh; omega
      | exact (hL _ he).elim | exact (hL _ he.symm).elim
      | exact (hE _ he).elim | exact (hE _ he.symm).elim
      | exact (hdis _ _ he).elim | exact (hdis _ _ he.symm).elim
      | apply Fin.ext; omega⟩
  refine ⟨X,?_,?_,?_⟩
  · change f ⟨0,by omega⟩=u; simp only [f,dif_pos rfl]
  · intro i; change f ⟨i.val+1,by omega⟩=L i
    simp only [f,dif_neg (show ¬i.val+1=0 by omega),dif_pos (show i.val+1 ≤ l by omega)]
    apply congrArg L; apply Fin.ext <;> dsimp <;> omega
  · intro i; change f ⟨l+1+i.val,by omega⟩=E i
    simp only [f,dif_neg (show ¬l+1+i.val=0 by omega),dif_neg (show ¬l+1+i.val ≤ l by omega)]
    apply congrArg E; apply Fin.ext; dsimp; omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_73_even_linked_double_star_two_block_spine {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l j n m : ℕ) (hl : 1 ≤ l) (hj : 1 ≤ j) (hm : 1 ≤ m) (r : V) (A W D B F : Finset V)
    (hrA : r ∉ A) (hrW : r ∉ W) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a)
    (hDW : D ⊆ W) (hDc : (1+l+j)+2*m-1 ≤ D.card) (hBD : B ⊆ D) (hBc : l+1 ≤ B.card)
    (hFD : F ⊆ D) (hFc : m ≤ F.card) (hFB : Disjoint F B) (hFa : ∀ v ∈ F, ∃ a ∈ A, G.Adj v a)
    (x : V) (L : Fin l ↪ V) (E : Fin j ↪ V) (hx : x ∈ W \ D)
    (hL : ∀ i, L i ∈ W \ D) (hE : ∀ i, E i ∈ W \ D)
    (hxL : ∀ i, x ≠ L i) (hxE : ∀ i, x ≠ E i) (hLE : ∀ i q, L i ≠ E q)
    (hLC : ∀ i, ∀ b ∈ B, G.Adj (L i) b)
    (hmx : (D.filter (fun v => ¬G.Adj x v)).card ≤ m-1)
    (hmE : ∀ i, (D.filter (fun v => ¬G.Adj (E i) v)).card ≤ m-1)
    (c d : V) (hcb : c ∈ B) (hdb : d ∈ B) (hcd : c ≠ d) (hxc : G.Adj x c) (hyd : G.Adj (E ⟨0,by omega⟩) d) :
    (even_linked_double_star ((1+l+j)+1) n m).IsContained G := by
  classical
  let k := 1+l+j
  obtain ⟨X,hX0,hXL,hXE⟩ := ds1321_late_even_linked_double_star_four_input_reduction_72_three_order x L E hxL hxE hLE
  have hXcases (i : Fin k) : X i=x ∨ (∃ a, X i=L a) ∨ ∃ a, X i=E a := by
    by_cases h : i.val=0
    · exact Or.inl ((congrArg X (Fin.ext h)).trans hX0)
    by_cases h' : i.val ≤ l
    · exact Or.inr (Or.inl ⟨⟨i.val-1,by omega⟩,(congrArg X (Fin.ext (by dsimp; omega))).trans (hXL _)⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val-(l+1),by dsimp [k] at *; omega⟩,(congrArg X (Fin.ext (by dsimp; omega))).trans (hXE _)⟩)
  have hX (i) : X i ∈ W \ D := (hXcases i).elim (fun h => h ▸ hx)
    (fun h => h.elim (fun ⟨i,h⟩ => h ▸ hL i) (fun ⟨i,h⟩ => h ▸ hE i))
  have hf : ∃ f ∈ F, G.Adj x f := by
    by_contra! hh
    have h := Finset.card_le_card (show F ⊆ D.filter (fun v => ¬G.Adj x v) from
      fun v hv => Finset.mem_filter.mpr ⟨hFD hv,hh v hv⟩)
    omega
  obtain ⟨f,hf,hxf⟩ := hf
  obtain ⟨a,ha,hfa⟩ := hFa f hf
  have sub : ({c,d} : Finset V) ⊆ B := by intro v hv; simp only [Finset.mem_insert,Finset.mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption
  obtain ⟨Q,hcdQ,hQB,hQc⟩ := Finset.exists_subsuperset_card_eq sub (le_trans Finset.card_le_two (by omega : 2 ≤ l+1)) hBc
  have hQQ : Fintype.card ↥Q=l+1 := by simpa using hQc
  obtain ⟨q,hq0,hql⟩ := ds1321_late_even_linked_double_star_four_input_reduction_66_initial_order hQQ (⟨0,by omega⟩ : Fin (l+1)) ⟨l,by omega⟩
    (fun h => by have hh := congrArg Fin.val h; dsimp at hh; omega)
    (⟨c,hcdQ (by simp)⟩ : ↥Q) ⟨d,hcdQ (by simp)⟩ (fun h => hcd (congrArg Subtype.val h))
  let T := q.toEmbedding.trans (Function.Embedding.subtype _)
  have hT (i) : T i ∈ Q := (q i).property
  have hT0 : T ⟨0,by omega⟩=c := congrArg Subtype.val hq0
  have hTl : T ⟨l,by omega⟩=d := congrArg Subtype.val hql
  let N (i : Fin j) := D.filter (G.Adj (E i))
  have hN (i) : D.card ≤ (N i).card+(m-1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := D) (p := G.Adj (E i)); have h2 := hmE i
    dsimp [N]; omega
  let K (i : Fin (j-1)) := (N ⟨i.val,by omega⟩ ∩ N ⟨i.val+1,by omega⟩) \ insert f Q
  obtain ⟨T',hT'⟩ := ds1321_late_even_linked_double_star_four_input_reduction_70_greedy K (by
    intro i
    let a : Fin j := ⟨i.val,by omega⟩
    let b : Fin j := ⟨i.val+1,by omega⟩
    have h1 := hN a; have h2 := hN b
    have h3 := Finset.card_inter_add_card_union (N a) (N b)
    have h4 := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj (E a)) D) (Finset.filter_subset (G.Adj (E b)) D))
    change (N a ∪ N b).card ≤ D.card at h4
    have h5 := Finset.le_card_sdiff (insert f Q) (N a ∩ N b)
    have h6 := Finset.card_insert_le f Q
    change i.val < ((N a ∩ N b) \ insert f Q).card
    omega)
  have htf (i) : f ≠ T i := fun h => Finset.disjoint_left.mp hFB hf (h ▸ hQB (hT i))
  have htf' (i) : f ≠ T' i := fun h => (Finset.mem_sdiff.mp (hT' i)).2 (Finset.mem_insert.mpr (Or.inl h.symm))
  have htt (i z) : T i ≠ T' z := fun h => (Finset.mem_sdiff.mp (hT' z)).2 (Finset.mem_insert_of_mem (h ▸ hT i))
  obtain ⟨Y0,hY00,hY0T,hY0T'⟩ := ds1321_late_even_linked_double_star_four_input_reduction_72_three_order f T T' htf htf' htt
  have heql : k=1+(l+1)+(j-1) := by dsimp [k]; omega
  let Y := (Fin.castOrderIso heql).toEquiv.toEmbedding.trans Y0
  have hYf : Y ⟨0,by dsimp [k]; omega⟩=f := hY00
  have hYT (i : Fin (l+1)) : Y ⟨i.val+1,by dsimp [k]; omega⟩=T i := hY0T i
  have hYT' (i : Fin (j-1)) : Y ⟨(l+1)+1+i.val,by dsimp [k]; omega⟩=T' i := hY0T' i
  have hYcase (i : Fin k) : Y i=f ∨ (∃ a, Y i=T a) ∨ ∃ a, Y i=T' a := by
    by_cases h : i.val=0
    · exact Or.inl ((congrArg Y (Fin.ext h)).trans hYf)
    by_cases h' : i.val ≤ l+1
    · exact Or.inr (Or.inl ⟨⟨i.val-1,by omega⟩,(congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT _)⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val-(l+2),by dsimp [k] at *; omega⟩,(congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT' _)⟩)
  have hY (i) : Y i ∈ D := (hYcase i).elim (fun h => h ▸ hFD hf)
    (fun h => h.elim (fun ⟨i,h⟩ => h ▸ hBD (hQB (hT i)))
      (fun ⟨i,h⟩ => h ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hT' i)).1).1).1))
  have typesX (i : Fin k) (h : 1 ≤ i.val) (h' : i.val ≤ l) : X i=L ⟨i.val-1,by omega⟩ :=
    (congrArg X (Fin.ext (by dsimp; omega))).trans (hXL _)
  have endX (i : Fin k) (h : l < i.val) : X i=E ⟨i.val-(l+1),by dsimp [k] at *; omega⟩ :=
    (congrArg X (Fin.ext (by dsimp; omega))).trans (hXE _)
  have typesY (i : Fin k) (h : 1 ≤ i.val) (h' : i.val ≤ l+1) : Y i=T ⟨i.val-1,by omega⟩ :=
    (congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT _)
  have endY (i : Fin k) (h : l+1 < i.val) : Y i=T' ⟨i.val-(l+2),by dsimp [k] at *; omega⟩ :=
    (congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT' _)
  have same (i : Fin k) : G.Adj (Y i) (X i) := by
    rcases (show i.val=0 ∨ (1 ≤ i.val ∧ i.val ≤ l) ∨ i.val=l+1 ∨ l+1 < i.val by omega) with h|⟨h,g⟩|h|h
    · have eq : i=⟨0,by dsimp [k]; omega⟩ := Fin.ext h
      rw [eq,hX0,hYf]; exact hxf.symm
    · rw [typesX i h g,typesY i h (by omega)]; exact (hLC _ _ (hQB (hT _))).symm
    · rw [typesY i (by omega) (by omega),endX i (by omega)]
      have ht : i.val-1=l := by omega
      have he : i.val-(l+1)=0 := by omega
      simpa only [ht,he,hTl] using hyd.symm
    · rw [endY i h,endX i (by omega)]
      let q : Fin (j-1) := ⟨i.val-(l+2),by dsimp [k] at *; omega⟩
      have hh := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hT' q)).1).2).2
      have eq : (⟨i.val-(l+1),by dsimp [k] at *; omega⟩ : Fin j) = ⟨q.val+1,by omega⟩ := Fin.ext (by dsimp [q]; omega)
      rw [eq]; exact hh.symm
  have next (i z : Fin k) (hi : i.val+1=z.val) : G.Adj (X i) (Y z) := by
    by_cases h : i.val=0
    · have eq : i=⟨0,by dsimp [k]; omega⟩ := Fin.ext h
      have eq' : z=⟨(⟨0,by omega⟩ : Fin (l+1)).val+1,by dsimp [k]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [eq,eq',hX0,hYT,hT0]; exact hxc
    by_cases h' : i.val ≤ l
    · rw [typesX i (by omega) h',typesY z (by omega) (by omega)]
      exact hLC _ _ (hQB (hT _))
    · rw [endX i (by omega),endY z (by omega)]
      let q : Fin (j-1) := ⟨z.val-(l+2),by dsimp [k] at *; omega⟩
      have hh := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hT' q)).1).1).2
      have eq : (⟨i.val-(l+1),by dsimp [k] at *; omega⟩ : Fin j) = ⟨q.val,by omega⟩ := Fin.ext (by dsimp [q]; omega)
      rw [eq]; exact hh
  obtain ⟨P,hP,hpath,h1,h2⟩ := ds1321_late_even_linked_double_star_four_input_reduction_71_open_alternating G k (by dsimp [k]; omega) X Y
    (fun i z h => (Finset.mem_sdiff.mp (hX z)).2 (h ▸ hY i)) same next
  have hPW (i) : P i ∈ W := (hP i).elim (fun ⟨i,h⟩ => h ▸ hDW (hY i)) (fun ⟨i,h⟩ => h ▸ (Finset.mem_sdiff.mp (hX i)).1)
  apply ds1321_late_even_linked_double_star_four_input_reduction_59_attach G k n m (by dsimp [k]; omega) A W r a hrA hrW ha hAW hA hr P hPW hpath
    (by rw [h1,hYf]; exact hfa.symm) (D \ Finset.univ.map Y) (Finset.sdiff_subset.trans hDW)
  · intro i hi
    rcases hP i with ⟨q,h⟩|⟨q,h⟩
    · exact (Finset.mem_sdiff.mp hi).2 (h ▸ Finset.mem_map.mpr ⟨q,Finset.mem_univ _,rfl⟩)
    · exact (Finset.mem_sdiff.mp (hX q)).2 (h ▸ (Finset.mem_sdiff.mp hi).1)
  · rw [h2,endX _ (by dsimp [k]; omega)]
    let z : Fin j := ⟨(k-1)-(l+1),by dsimp [k]; omega⟩
    have eq : (D \ Finset.univ.map Y).filter (G.Adj (E z)) = N z \ Finset.univ.map Y := by
      ext w; simp only [N,Finset.mem_filter,Finset.mem_sdiff]; tauto
    rw [eq]
    have h := Finset.le_card_sdiff (Finset.univ.map Y) (N z)
    simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
    have h' := hN z
    dsimp [k] at h; omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_74_even_linked_double_star_two_block_cycle_upper {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (r b : V) (A W U B F : Finset V)
    (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W) (hAW : Disjoint A W)
    (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 3*k+2*m-1 ≤ W.card) (hU : U ⊆ W) (hB : B=W \ U)
    (hUa : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a) (hBa : ∀ v ∈ B, ∃ a ∈ A, Gᶜ.Adj v a)
    (hFW : F ⊆ W) (hFc : m ≤ F.card) (hFa : ∀ v ∈ F, ∃ a ∈ A, G.Adj v a)
    (hpriority : U ⊆ F ∨ F ⊆ U)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W) (hzF : Disjoint (Finset.univ.map Z) F)
    (hsupply : k ≤ B.card) (hblueF : m ≤ (B \ Finset.univ.map Z).card)
    (hcyc : ∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  by_contra hab
  have hav := not_or.mp hab
  let C := Finset.univ.map Z
  change m ≤ (B \ C).card at hblueF
  let D := W \ C
  have hzm (i) : Z i ∈ C := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hCc : C.card=2*k := by simp [C]
  have hDc : k+2*m-1 ≤ D.card := by
    have he := Finset.le_card_sdiff C W
    dsimp only [D]; omega
  have hFD : F ⊆ D := fun _ h => Finset.mem_sdiff.mpr ⟨hFW h,fun hh => Finset.disjoint_left.mp hzF hh h⟩
  have hBd : B ⊆ W := hB ▸ Finset.sdiff_subset
  have hBU : Disjoint B U := by rw [hB]; exact Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  let T := Finset.univ.filter (fun i : Fin (2*k) => (D.filter (Gᶜ.Adj (Z i))).card < m)
  have hTc : T.card < k := by
    have hE : T.map Z ⊆ C := Finset.map_subset_map.mpr (Finset.subset_univ _)
    have he := ds1321_late_even_linked_double_star_four_input_reduction_68_reserve_obstruction G k n m hk (by omega) r A W (T.map Z) D F hrA hrW hAW hA hr
      (hE.trans hZ) Finset.sdiff_subset hDc (Finset.disjoint_sdiff.mono_left hE) hFD hFc hFa (by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact ds1321_late_even_linked_double_star_four_input_reduction_69_sparse_flip Gᶜ G (Z i) D (fun h => (Finset.mem_sdiff.mp h).2 (hzm i))
          (fun z h => by simp [SimpleGraph.compl_adj,h]) m (Finset.mem_filter.mp hi).2) hav.1
    simpa using he
  let R := finRotate (2*k)
  have hBCc : (B∩C).card < k := by
    have sub : B∩C ⊆ T.map (R.toEmbedding.trans Z) := by
      intro w hw
      obtain ⟨hwB,hwC⟩ := Finset.mem_inter.mp hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hwC
      let j := R.symm i
      have hj : R j=i := R.apply_symm_apply i
      refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,show Z (R j)=Z i from congrArg Z hj⟩
      by_contra! hdeg
      obtain ⟨a,ha,hxa⟩ := hBa _ hwB
      obtain ⟨P,hP,hpath,hfirst,hlast⟩ := ds1321_late_even_linked_double_star_four_input_reduction_63_long_arc Gᶜ (2*k) (by omega) Z hcyc j
      have hPC (z) : P z ∈ C := by obtain ⟨i,hi⟩ := hP z; exact hi ▸ hzm i
      apply hav.2
      apply ds1321_late_even_linked_double_star_four_input_reduction_59_attach Gᶜ k n m hk A W b a hbA hbW ha hAW hA hb P (fun z => hZ (hPC z)) hpath
        (by rw [hfirst,show finRotate (2*k) j=i from hj]; exact hxa.symm) D Finset.sdiff_subset
        (fun z h => (Finset.mem_sdiff.mp h).2 (hPC z))
      rw [hlast]; exact hdeg
    have he := Finset.card_le_card sub
    simp only [Finset.card_map] at he
    omega
  let M := Finset.univ.filter (fun i : Fin (2*k) => ∃ w ∈ B \ C, Gᶜ.Adj w (Z i))
  have hshift : M.map (R.trans R).toEmbedding ⊆ T := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨w,hw,he⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hwB,hwC⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds1321_late_even_linked_double_star_four_input_reduction_67_pivot_cap Gᶜ k n m hk b A W hbA hbW hAW hA hb
      Z hZ hcyc i w (hBd hwB) hwC (hBa w hwB) he hav.2⟩
  have hMc : M.card < k := by
    have he := Finset.card_le_card hshift
    simp only [Finset.card_map] at he
    omega
  let L := C \ M.map Z
  have hL : k+1 ≤ L.card := by
    have h := Finset.le_card_sdiff (M.map Z) C
    simp only [Finset.card_map] at h; dsimp only [L]; omega
  have hLC : L ⊆ C := Finset.sdiff_subset
  have hcut (x) (hx : x ∈ L) (w) (hw : w ∈ B \ C) : G.Adj w x := by
    obtain ⟨hxc,hxm⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hxc
    by_contra h
    exact hxm (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,
      fun he => (Finset.mem_sdiff.mp hw).2 (he ▸ hzm i),h⟩,rfl⟩)
  have hdiff : L \ U ⊆ B∩C := fun x hx => by
    obtain ⟨hxl,hxu⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_inter.mpr ⟨hB ▸ Finset.mem_sdiff.mpr ⟨hZ (hLC hxl),hxu⟩,hLC hxl⟩
  have htwo : 1 < (L∩U).card := by
    have h1 := Finset.card_le_card hdiff; have h2 := Finset.card_sdiff_add_card_inter L U
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨huL,huU⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvL,hvU⟩ := Finset.mem_inter.mp hv
  have hUF : F ⊆ U := hpriority.elim (fun hh => False.elim (Finset.disjoint_left.mp hzF (hLC huL) (hh huU))) id
  by_cases hmany : k ≤ (B \ C).card
  · exact hab (even_linked_double_star_reserved_cycle_upper G k n m hk (by omega) r b A W U B F
      hrA hrW hbA hbW hAW hA hr hb hW hU hB hUa hBa hFW hFc hFa hpriority Z hZ hzF (Or.inr hmany) hcyc)
  let I := Finset.univ.filter (fun i => Z i ∈ B)
  have hiC : I.map Z=B∩C := by
    ext v; constructor
    · intro h; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,hzm i⟩
    · intro h; obtain ⟨hb,hc⟩ := Finset.mem_inter.mp h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hc
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩
  have hic : I.card=(B∩C).card := by rw [←hiC,Finset.card_map]
  have hsplus := Finset.card_sdiff_add_card_inter B C
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  have hcaps (i) (hi : i ∈ I) := ds1321_late_even_linked_double_star_four_input_reduction_64_cycle_endpoint_caps Gᶜ k n m hk b A W hbA hbW hAW hA hb
    Z hZ hcyc hav.2 i (hBa _ (Finset.mem_filter.mp hi).2)
  have gain := ds1321_late_even_linked_double_star_four_input_reduction_61_boundary_gain (by omega : 0 < k) I T hI hTc
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcaps i hi).1⟩)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcaps i hi).2⟩)
  have ht2 : 1 < T.card := by have hz := Finset.card_pos.mpr hI; omega
  have hBT : k+1 ≤ (B \ C).card+T.card := by omega
  have bad (i) (hi : i ∈ T) : (D.filter (fun v => ¬G.Adj (Z i) v)).card ≤ m-1 :=
    ds1321_late_even_linked_double_star_four_input_reduction_69_sparse_flip Gᶜ G (Z i) D (fun h => (Finset.mem_sdiff.mp h).2 (hzm i))
      (fun z h => by simp [SimpleGraph.compl_adj,h]) m (Finset.mem_filter.mp hi).2
  have hBD : B \ C ⊆ D := fun _ h => Finset.mem_sdiff.mpr ⟨hBd (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
  have each (i) (hi : i ∈ T) : ∃ w ∈ B \ C, G.Adj (Z i) w := by
    by_contra! no
    have hh := Finset.card_le_card (show B \ C ⊆ D.filter (fun v => ¬G.Adj (Z i) v) from
      fun w hw => Finset.mem_filter.mpr ⟨hBD hw,no w hw⟩)
    have h' := bad i hi; omega
  have avoid : ¬ ∃ w ∈ B \ C, ∀ i ∈ T, ¬G.Adj (Z i) w := by
    rintro ⟨w,hw,hp⟩
    have hTM : T ⊆ M := by
      intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,
        fun he => (Finset.mem_sdiff.mp hw).2 (he ▸ hzm i),fun he => hp i hi he.symm⟩
    have hit := ds1321_late_even_linked_double_star_four_input_reduction_60_twostep_large (by omega : 0 < k) T (Finset.card_pos.mp (by omega)) (by
      intro i hi
      exact hshift (Finset.mem_map.mpr ⟨i,hTM hi,rfl⟩))
    omega
  obtain ⟨x,hx,y,hy,hxy,c,hc,d,hd,hcd,hxc,hyd⟩ := ds1321_late_even_linked_double_star_four_input_reduction_65_distinct_bridges T (B \ C) ht2 (by omega)
    (fun i w => G.Adj (Z i) w) each avoid
  let l := k-T.card
  let j := T.card-1
  have hl : 1 ≤ l := by dsimp [l]; omega
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hsum : 1+l+j=k := by dsimp [l,j]; omega
  have hs : l+1 ≤ (B \ C).card := by dsimp [l]; omega
  have hLo : l ≤ (L \ T.map Z).card := by
    have h := Finset.le_card_sdiff (T.map Z) L; simp only [Finset.card_map] at h; dsimp [l]; omega
  obtain ⟨IL,hIL⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin (L \ T.map Z) l hLo
  have hcard : Fintype.card ↥T=T.card := Fintype.card_coe _
  obtain ⟨o,ho0,ho1⟩ := ds1321_late_even_linked_double_star_four_input_reduction_66_initial_order hcard (⟨0,by omega⟩ : Fin T.card) ⟨1,by omega⟩
    (by intro he; have h := congrArg Fin.val he; simp at h) (⟨x,hx⟩ : ↥T) ⟨y,hy⟩
    (fun h => hxy (congrArg Subtype.val h))
  let o' : Fin j ↪ Fin T.card := ⟨fun i => ⟨i.val+1,by dsimp [j] at *; omega⟩,by
    intro i j he; have h := congrArg Fin.val he; apply Fin.ext; dsimp at h; omega⟩
  let eo : Fin j ↪ Fin (2*k) := o'.trans (o.toEmbedding.trans (Function.Embedding.subtype _))
  let IE := eo.trans Z
  have heo (i) : eo i ∈ T := (o (o' i)).property
  have he0 : eo ⟨0,by omega⟩=y := congrArg Subtype.val ho1
  have hTL i (hi : i ∈ T) : Z i ∈ T.map Z := Finset.mem_map.mpr ⟨i,hi,rfl⟩
  have hCW : C ⊆ W \ D := fun v hv => Finset.mem_sdiff.mpr ⟨hZ hv,fun h => (Finset.mem_sdiff.mp h).2 hv⟩
  have hlL i := (Finset.mem_sdiff.mp (hIL i)).1
  have hlT i := (Finset.mem_sdiff.mp (hIL i)).2
  have hxe (i) : Z x ≠ IE i := by
    intro he
    have hval := Z.injective he
    have heq : o ⟨0,by omega⟩=o (o' i) := Subtype.ext ((congrArg Subtype.val ho0).trans hval)
    have h := congrArg Fin.val (o.injective heq)
    change 0=i.val+1 at h; omega
  apply hav.1
  change (even_linked_double_star (k+1) n m).IsContained G
  rw [←hsum]
  exact ds1321_late_even_linked_double_star_four_input_reduction_73_even_linked_double_star_two_block_spine G l j n m hl hj (by omega) r A W D (B \ C) F
    hrA hrW hAW hA hr Finset.sdiff_subset (by simpa only [hsum] using hDc) hBD hs hFD hFc
    (Finset.disjoint_left.mpr fun w hf h => Finset.disjoint_left.mp hBU (Finset.mem_sdiff.mp h).1 (hUF hf))
    hFa (Z x) IL IE (hCW (hzm _)) (fun i => hCW (hLC (hlL i))) (fun i => hCW (hzm (eo i)))
    (fun i h => hlT i (h ▸ hTL x hx)) hxe (fun i z h => hlT i (h ▸ hTL _ (heo z)))
    (fun i w hw => (hcut _ (hlL i) w hw).symm) (bad x hx) (fun i => bad _ (heo i))
    c d hc hd hcd hxc (by change G.Adj (Z (eo _)) d; rw [he0]; exact hyd)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_75_both_reserves {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 3 ≤ k) (hm : 2 ≤ m)
    (r b : V) (A W R B : Finset V) (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W)
    (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 3*k+2*m-1 ≤ W.card) (hR : R ⊆ W) (hB : B ⊆ W)
    (hrc : k ≤ R.card) (hbc : k ≤ B.card) (rm : m ≤ R.card) (bm : m ≤ B.card)
    (hRdef : ∀ w ∈ W, w ∈ R ↔ ∃ a ∈ A, G.Adj w a)
    (hBdef : ∀ w ∈ W, w ∈ B ↔ ∃ a ∈ A, Gᶜ.Adj w a)
    (hcycle : ∀ X : Finset V, X ⊆ W → W.card ≤ X.card+2*m → ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ X ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))))) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  let Ur := W \ B
  let Ub := W \ R
  have dis (w) (hw : w ∈ W) (a) (ha : a ∈ A) : w ≠ a := fun h => Finset.disjoint_left.mp hAW ha (h ▸ hw)
  have red (w) (hw : w ∈ Ur) (a) (ha : a ∈ A) : G.Adj w a := by
    obtain ⟨hwW,hwB⟩ := Finset.mem_sdiff.mp hw
    by_contra he
    exact hwB ((hBdef w hwW).mpr ⟨a,ha,dis w hwW a ha,he⟩)
  have blue (w) (hw : w ∈ Ub) (a) (ha : a ∈ A) : Gᶜ.Adj w a := by
    obtain ⟨hwW,hwR⟩ := Finset.mem_sdiff.mp hw
    exact ⟨dis w hwW a ha,fun h => hwR ((hRdef w hwW).mpr ⟨a,ha,h⟩)⟩
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hur : Ur ⊆ R := fun w hw => (hRdef _ (Finset.mem_sdiff.mp hw).1).mpr ⟨a,ha,red w hw a ha⟩
  have hub : Ub ⊆ B := fun w hw => (hBdef _ (Finset.mem_sdiff.mp hw).1).mpr ⟨a,ha,blue w hw a ha⟩
  obtain ⟨F,hFR,hFc,hFp⟩ := ds1321_late_even_linked_double_star_four_input_reduction_58_reserve R Ur m hur (by omega)
  obtain ⟨H,hHB,hHc,hHp⟩ := ds1321_late_even_linked_double_star_four_input_reduction_58_reserve B Ub m hub (by omega)
  let X := W \ (F∪H)
  have hX : W.card ≤ X.card+2*m := by
    have h1 := Finset.le_card_sdiff (F∪H) W
    have h2 := Finset.card_union_le F H; dsimp only [X]; omega
  obtain ⟨Z,hZ,hc⟩ := hcycle X Finset.sdiff_subset hX
  have hzr : Disjoint (Finset.univ.map Z) F := Finset.disjoint_left.mpr fun _ h f => (Finset.mem_sdiff.mp (hZ h)).2 (Finset.mem_union_left _ f)
  have hzb : Disjoint (Finset.univ.map Z) H := Finset.disjoint_left.mpr fun _ h f => (Finset.mem_sdiff.mp (hZ h)).2 (Finset.mem_union_right _ f)
  have br : B=W \ Ur := by ext w; simp only [Ur,Finset.mem_sdiff]; exact ⟨fun h => ⟨hB h,fun z => z.2 h⟩,fun h => Classical.byContradiction fun z => h.2 ⟨h.1,z⟩⟩
  have rb : R=W \ Ub := by ext w; simp only [Ub,Finset.mem_sdiff]; exact ⟨fun h => ⟨hR h,fun z => z.2 h⟩,fun h => Classical.byContradiction fun z => h.2 ⟨h.1,z⟩⟩
  have redrest : m ≤ (R \ Finset.univ.map Z).card := calc
    m = F.card := hFc.symm
    _ ≤ _ := Finset.card_le_card (fun w hw => Finset.mem_sdiff.mpr ⟨hFR hw,fun h => Finset.disjoint_left.mp hzr h hw⟩)
  have bluerest : m ≤ (B \ Finset.univ.map Z).card := calc
    m = H.card := hHc.symm
    _ ≤ _ := Finset.card_le_card (fun w hw => Finset.mem_sdiff.mpr ⟨hHB hw,fun h => Finset.disjoint_left.mp hzb h hw⟩)
  rcases hc with hc|hc
  · have rev := ds1321_late_even_linked_double_star_four_input_reduction_74_even_linked_double_star_two_block_cycle_upper Gᶜ k n m (by omega) hm b r A W Ub R H
      hbA hbW hrA hrW hAW hA hb (by simpa using hr) hW Finset.sdiff_subset rb blue
      (fun v hv => by simpa using (hRdef v (hR hv)).mp hv) (hHB.trans hB) hHc.ge
      (fun v hv => (hBdef v (hB (hHB hv))).mp (hHB hv)) hHp Z (hZ.trans Finset.sdiff_subset) hzb hrc redrest (by simpa using hc)
    simpa only [compl_compl] using rev.symm
  · exact ds1321_late_even_linked_double_star_four_input_reduction_74_even_linked_double_star_two_block_cycle_upper G k n m (by omega) hm r b A W Ur B F
      hrA hrW hbA hbW hAW hA hr hb hW Finset.sdiff_subset br red
      (fun v hv => (hBdef v (hB hv)).mp hv) (hFR.trans hR) hFc.ge
      (fun v hv => (hRdef v (hR (hFR hv))).mp (hFR hv)) hFp Z (hZ.trans Finset.sdiff_subset) hzr hbc bluerest hc

private theorem ds1321_late_even_linked_double_star_four_input_reduction_76_select_three {V : Type*} [DecidableEq V] (k : ℕ) (hk : 3 ≤ k) (U : Finset V)
    (Z : Fin (2*k) ↪ V) (hexc : (Finset.univ.map Z \ U).card ≤ k-2) :
    ∃ T : Finset (Fin (2*k)), T.card=k ∧ (∀ i ∈ T, Z (finRotate _ i) ∈ U) ∧
      ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ finRotate _ i ∉ T ∧ finRotate _ j ∉ T := by
  classical
  let R := finRotate (2*k)
  let J := Finset.univ.filter (fun i : Fin (2*k) => Z (R i) ∈ U)
  let K := (Finset.univ : Finset (Fin (2*k))) \ J
  have hc : K.card ≤ k-2 := by
    let f := R.toEmbedding.trans Z
    have hsub : K.map f ⊆ (Finset.univ.map Z \ U) := by
      intro x hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨R i,Finset.mem_univ _,rfl⟩,?_⟩
      exact fun hh => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_map] at hh; omega
  have hcJ : k+2 ≤ J.card := by
    have hh := Finset.le_card_sdiff J (Finset.univ : Finset (Fin (2*k)))
    simp only [Finset.card_univ,Fintype.card_fin] at hh; dsimp [K] at hc; omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  let D := ({i,R i,R.symm i} : Finset _)
  have hD : D.card ≤ 3 := by
    have hh := Finset.card_insert_le i ({R i,R.symm i} : Finset _)
    have hp : ({R i,R.symm i} : Finset _).card ≤ 2 := Finset.card_le_two
    dsimp [D]; omega
  obtain ⟨j,hj,hjd⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < J.card by omega)
  have hij : i ≠ j := fun he => hjd (by simp [D,he])
  have hjr : j ≠ R i := fun he => hjd (by simp [D,he])
  have hir : i ≠ R j := by
    intro he; apply hjd
    have hh : j=R.symm i := R.eq_symm_apply.mpr he.symm
    simp [D,hh]
  have hfix (q : Fin (2*k)) : q ≠ R q := by
    intro he
    have hh := congrArg Fin.val he
    change q.val=(finRotate _ q).val at hh
    rw [ds1321_late_even_linked_double_star_four_input_reduction_62_rot_val (by omega)] at hh; split at hh <;> omega
  let L := J \ {R i,R j}
  have hL : k ≤ L.card := by
    have hh := Finset.le_card_sdiff ({R i,R j} : Finset _) J
    have hp : ({R i,R j} : Finset _).card ≤ 2 := Finset.card_le_two
    dsimp [L]; omega
  have hSL : ({i,j} : Finset _) ⊆ L := by
    intro q hq; rcases Finset.mem_insert.mp hq with hqi|hq
    · subst q; exact Finset.mem_sdiff.mpr ⟨hi,by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hfix i,hir⟩⟩
    · have hqj := Finset.mem_singleton.mp hq; subst q
      exact Finset.mem_sdiff.mpr ⟨hj,by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hjr,hfix j⟩⟩
  obtain ⟨T,hST,hTL,hTc⟩ := Finset.exists_subsuperset_card_eq hSL (le_trans Finset.card_le_two (by omega : 2 ≤ k)) hL
  exact ⟨T,hTc,fun q hq => (Finset.mem_filter.mp (Finset.sdiff_subset (hTL hq))).2,
    i,hST (by simp),j,hST (by simp),hij,fun h => (Finset.mem_sdiff.mp (hTL h)).2 (Finset.mem_insert_self _ _),
    fun h => (Finset.mem_sdiff.mp (hTL h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_77_pure_run {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k n m : ℕ) (hk : 2 ≤ k)
    (A W U : Finset V) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hU : U ⊆ W)
    (hUA : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (J : Fin k ↪ V) (K : Fin (k-1) ↪ V) (u v : V) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (hJ : ∀ i, J i ∈ W) (hK : ∀ i, K i ∈ W) (hJK : ∀ i j, J i ≠ K j)
    (hJu : ∀ i, J i ≠ u ∧ J i ≠ v) (hKu : ∀ i, K i ≠ u ∧ K i ≠ v)
    (hmid : ∀ i j, G.Adj (J i) (K j))
    (hfirst : G.Adj u (J ⟨0,by omega⟩)) (hlast : G.Adj (J ⟨k-1,by omega⟩) v)
    (F : Finset V) (hF : F ⊆ U) (hc : m ≤ F.card) (huF : u ∉ F) (hvF : v ∉ F)
    (hjF : ∀ i, J i ∉ F) (hkF : ∀ i, K i ∉ F) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨L,hL⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin F m hc
  let Xf (i : Fin (n+(k+1))) := if h : i.val < n then L ⟨i.val,h⟩ else if h : i.val < n+k then J ⟨i.val-n,by omega⟩ else a
  let Yf (i : Fin (k+1+m)) := if h0 : i.val=0 then u else if h : i.val < k then K ⟨i.val-1,by omega⟩ else if he : i.val=k then v else R ⟨i.val-(k+1),by omega⟩
  have hne {x y} (hx : x ∈ A) (hy : y ∈ W) : x ≠ y := fun he => Finset.disjoint_left.mp hAW hx (he ▸ hy)
  have hLA (i) : L i ∈ A := (Finset.mem_erase.mp (hL i)).2
  have hX0 (i : Fin (n+(k+1))) (hi : i.val < n) : Xf i=L ⟨i.val,hi⟩ := by simp [Xf,hi]
  have hX1 (i : Fin (n+(k+1))) (hi : n ≤ i.val) (hj : i.val < n+k) : Xf i=J ⟨i.val-n,by omega⟩ := by simp [Xf,show ¬i.val < n by omega,hj]
  have hX2 (i : Fin (n+(k+1))) (hi : n+k ≤ i.val) : Xf i=a := by simp [Xf,show ¬i.val < n by omega,show ¬i.val < n+k by omega]
  have hY0 (i : Fin (k+1+m)) (hi : i.val=0) : Yf i=u := by simp only [Yf,dif_pos hi]
  have hY1 (i : Fin (k+1+m)) (hi : 0 < i.val) (hj : i.val < k) : Yf i=K ⟨i.val-1,by omega⟩ := by simp only [Yf,dif_neg (show i.val ≠ 0 by omega),dif_pos hj]
  have hY2 (i : Fin (k+1+m)) (hi : i.val=k) : Yf i=v := by simp only [Yf,dif_neg (show i.val ≠ 0 by omega),dif_neg (show ¬i.val < k by omega),dif_pos hi]
  have hY3 (i : Fin (k+1+m)) (hi : k < i.val) : Yf i=R ⟨i.val-(k+1),by omega⟩ := by simp only [Yf,dif_neg (show i.val ≠ 0 by omega),dif_neg (show ¬i.val < k by omega),dif_neg (show i.val ≠ k by omega)]
  let X : Fin (n+(k+1)) ↪ V := ⟨Xf,by
    intro i j he
    rcases (show i.val < n ∨ (n ≤ i.val ∧ i.val < n+k) ∨ n+k ≤ i.val by omega) with h|⟨h,g⟩|h <;>
      rcases (show j.val < n ∨ (n ≤ j.val ∧ j.val < n+k) ∨ n+k ≤ j.val by omega) with h'|⟨h',g'⟩|h'
    all_goals first | rw [hX0 i h] at he | rw [hX1 i h g] at he | rw [hX2 i h] at he
    all_goals first | rw [hX0 j h'] at he | rw [hX1 j h' g'] at he | rw [hX2 j h'] at he
    all_goals first
      | have hh := congrArg Fin.val (L.injective he); exact Fin.ext hh
      | have hh := congrArg Fin.val (J.injective he); apply Fin.ext; dsimp at hh; omega
      | exact (hne (hLA _) (hJ _) he).elim
      | exact (hne (hLA _) (hJ _) he.symm).elim
      | exact ((Finset.mem_erase.mp (hL _)).1 he).elim
      | exact ((Finset.mem_erase.mp (hL _)).1 he.symm).elim
      | exact (hne ha (hJ _) he).elim
      | exact (hne ha (hJ _) he.symm).elim
      | apply Fin.ext; omega⟩
  let Y : Fin (k+1+m) ↪ V := ⟨Yf,by
    intro i j he
    rcases (show i.val=0 ∨ (0 < i.val ∧ i.val < k) ∨ i.val=k ∨ k < i.val by omega) with h|⟨h,g⟩|h|h <;>
      rcases (show j.val=0 ∨ (0 < j.val ∧ j.val < k) ∨ j.val=k ∨ k < j.val by omega) with h'|⟨h',g'⟩|h'|h'
    all_goals first | rw [hY0 i h] at he | rw [hY1 i h g] at he | rw [hY2 i h] at he | rw [hY3 i h] at he
    all_goals first | rw [hY0 j h'] at he | rw [hY1 j h' g'] at he | rw [hY2 j h'] at he | rw [hY3 j h'] at he
    all_goals first
      | have hh := congrArg Fin.val (K.injective he); apply Fin.ext; dsimp at hh; omega
      | have hh := congrArg Fin.val (R.injective he); apply Fin.ext; dsimp at hh; omega
      | exact (huv he).elim | exact (huv he.symm).elim
      | exact ((hKu _).1 he).elim | exact ((hKu _).1 he.symm).elim
      | exact ((hKu _).2 he).elim | exact ((hKu _).2 he.symm).elim
      | exact (huF (he ▸ hR _)).elim | exact (huF (he.symm ▸ hR _)).elim
      | exact (hvF (he ▸ hR _)).elim | exact (hvF (he.symm ▸ hR _)).elim
      | exact (hkF _ (he ▸ hR _)).elim | exact (hkF _ (he.symm ▸ hR _)).elim
      | apply Fin.ext; omega⟩
  have hYW (i) : Y i ∈ W := by
    change Yf i ∈ W
    rcases (show i.val=0 ∨ (0 < i.val ∧ i.val < k) ∨ i.val=k ∨ k < i.val by omega) with h|⟨h,g⟩|h|h
    · rw [hY0 i h]; exact hU hu
    · rw [hY1 i h g]; exact hK _
    · rw [hY2 i h]; exact hU hv
    · rw [hY3 i h]; exact hU (hF (hR _))
  apply ds1321_late_even_linked_double_star_four_input_reduction_45_cross_copy (by omega : 0 < k+1) X Y
  · intro i j he; change Xf i=Yf j at he
    rcases (show i.val < n ∨ (n ≤ i.val ∧ i.val < n+k) ∨ n+k ≤ i.val by omega) with h|⟨h,g⟩|h
    · rw [hX0 i h] at he; exact hne (hLA _) (hYW j) he
    · rw [hX1 i h g] at he
      rcases (show j.val=0 ∨ (0 < j.val ∧ j.val < k) ∨ j.val=k ∨ k < j.val by omega) with h'|⟨h',g'⟩|h'|h'
      · rw [hY0 j h'] at he; exact (hJu _).1 he
      · rw [hY1 j h' g'] at he; exact hJK _ _ he
      · rw [hY2 j h'] at he; exact (hJu _).2 he
      · rw [hY3 j h'] at he; exact hjF _ (he ▸ hR _)
    · rw [hX2 i h] at he; exact hne ha (hYW j) he
  · intro i hi; change G.Adj (Yf ⟨0,by omega⟩) (Xf i)
    rw [hY0 _ rfl]
    by_cases h : i.val < n
    · rw [hX0 i h]; exact hUA _ hu _ (hLA _)
    · rw [hX1 i (by omega) (by omega)]
      have he : i.val-n=0 := by omega
      simpa only [he] using hfirst
  · intro j i hj hj' he
    change G.Adj (Yf j) (Xf i)
    by_cases h : j.val < k
    · rw [hY1 j hj h,hX1 i (by omega) (by omega)]; exact (hmid _ _).symm
    · have hjk : j.val=k := by omega
      rw [hY2 j hjk]; rcases he with hi|hi
      · rw [hX1 i (by omega) (by omega)]
        have id : i.val-n=k-1 := by omega
        simpa only [id] using hlast.symm
      · rw [hX2 i (by omega)]; exact hUA _ hv _ ha
  · intro j hj; change G.Adj (Xf ⟨n+(k+1)-1,by omega⟩) (Yf j)
    rw [hX2 _ (by dsimp; omega),hY3 j (by omega)]
    exact (hUA _ (hF (hR _)) _ ha).symm

private theorem ds1321_late_even_linked_double_star_four_input_reduction_78_corridor {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k n m : ℕ) (hk : 2 ≤ k)
    (A W U S D : Finset V) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hU : U ⊆ W)
    (hUc : m+k+2 ≤ U.card) (hUA : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (hS : S ⊆ W) (hD : D ⊆ W) (hSc : S.card=k) (hDc : k-1 ≤ D.card)
    (hdis : Disjoint S D) (hpure : Disjoint S U ∨ Disjoint D U)
    (u v x y : V) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (hus : u ∉ S) (hvs : v ∉ S) (hud : u ∉ D) (hvd : v ∉ D)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hux : G.Adj u x) (hyv : G.Adj y v)
    (hcut : ∀ s ∈ S, ∀ z ∈ D, G.Adj s z) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  have hty : Fintype.card ↥S=k := by simpa using hSc
  obtain ⟨e,he0,he1⟩ := ds1321_late_even_linked_double_star_four_input_reduction_66_initial_order hty (⟨0,by omega⟩ : Fin k) ⟨k-1,by omega⟩
    (fun h => by have hh := congrArg Fin.val h; dsimp at hh; omega)
    (⟨x,hx⟩ : ↥S) ⟨y,hy⟩ (fun h => hxy (congrArg Subtype.val h))
  let J := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hJ (i) : J i ∈ S := (e i).property
  obtain ⟨K,hK⟩ := ds1321_late_even_linked_double_star_four_input_reduction_46_embed_fin D (k-1) hDc
  let T := Finset.univ.map K
  have hT (i) : K i ∈ T := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hTD : T ⊆ D := by intro z hz; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz; exact hK i
  let F := ((U \ S) \ T) \ {u,v}
  have hF : F ⊆ U := Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hc : m ≤ F.card := by
    have h1 := Finset.le_card_sdiff S U
    have h2 := Finset.le_card_sdiff T (U \ S)
    have h3 := Finset.le_card_sdiff ({u,v} : Finset V) ((U \ S) \ T)
    have hpair : ({u,v} : Finset V).card ≤ 2 := Finset.card_le_two
    have hcnt : T.card=k-1 := by simp [T]
    change m ≤ ((((U \ S) \ T) \ {u,v}) : Finset V).card
    rcases hpure with hh|hh
    · have eq1 : U \ S=U := Finset.sdiff_eq_self_of_disjoint hh.symm
      rw [eq1] at h2 h3 ⊢; omega
    · have dis : Disjoint (U \ S) T := hh.symm.mono Finset.sdiff_subset hTD
      have eq2 := Finset.sdiff_eq_self_of_disjoint dis
      rw [eq2] at h3 ⊢; omega
  apply ds1321_late_even_linked_double_star_four_input_reduction_77_pure_run G k n m hk A W U hAW hA hU hUA J K u v hu hv huv
    (fun i => hS (hJ i)) (fun i => hD (hK i))
    (fun i j h => Finset.disjoint_left.mp hdis (hJ i) (h ▸ hK j))
    (fun i => ⟨fun he => hus (he ▸ hJ i),fun he => hvs (he ▸ hJ i)⟩)
    (fun i => ⟨fun he => hud (he ▸ hK i),fun he => hvd (he ▸ hK i)⟩)
    (fun i j => hcut _ (hJ i) _ (hK j))
    (by change G.Adj u (e _).val; rw [he0]; exact hux)
    (by change G.Adj (e _).val v; rw [he1]; exact hyv) F hF hc
  · exact fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  · exact fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  · exact fun i h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2 (hJ i)
  · exact fun i h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (hT i)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_79_pure_red_cycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m)
    (r b : V) (A W U : Finset V) (hAW : Disjoint A W)
    (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W)
    (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 3*k+2*m-1 ≤ W.card) (hU : U ⊆ W) (hUc : m+k+2 ≤ U.card)
    (hUr : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (hUb : ∀ z ∈ W, z ∉ U → ∃ a ∈ A, Gᶜ.Adj z a)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W)
    (hcyc : ∀ i, G.Adj (Z i) (Z (finRotate _ i)))
    (hexc : (Finset.univ.map Z \ U).card ≤ k-2)
    (hrest : k ≤ ((W \ U) \ Finset.univ.map Z).card) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  by_contra hneg
  have hav := not_or.mp hneg
  let C := Finset.univ.map Z
  let B := (W \ U) \ C
  let D := W \ C
  have hC : C.card=2*k := by simp [C]
  have hBW : B ⊆ W := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hBU : Disjoint B U := Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 h'
  have hZm (i) : Z i ∈ C := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨I,hIc,hpure,i,hi,j,hj,hij,hi',hj'⟩ := ds1321_late_even_linked_double_star_four_input_reduction_76_select_three k hk U Z hexc
  let S := I.map Z
  have hSC : S ⊆ C := Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hSc : S.card=k := by simp [S,hIc]
  have hSD : Disjoint S D := Finset.disjoint_sdiff.mono_left hSC
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hcap (x) (hx : x ∈ S) : (D.filter (fun v => ¬Gᶜ.Adj x v)).card ≤ m-1 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
    apply ds1321_late_even_linked_double_star_four_input_reduction_69_sparse_flip G Gᶜ (Z t) D (fun h => (Finset.mem_sdiff.mp h).2 (hZm t))
      (fun z hn => by simp [SimpleGraph.compl_adj,hn])
    by_contra! hlarge
    obtain ⟨P,hP,hpath,hfirst,hlast⟩ := ds1321_late_even_linked_double_star_four_input_reduction_63_long_arc G (2*k) (by omega) Z hcyc t
    have hPC (z) : P z ∈ C := by obtain ⟨j,hj⟩ := hP z; exact hj ▸ hZm j
    apply hav.1
    apply ds1321_late_even_linked_double_star_four_input_reduction_59_attach G k n m (by omega) A W r a hrA hrW ha hAW hA hr P (fun z => hZ (hPC z)) hpath
      (by rw [hfirst]; exact (hUr _ (hpure t ht) a ha).symm) D Finset.sdiff_subset
      (fun z h => (Finset.mem_sdiff.mp h).2 (hPC z))
    rw [hlast]; exact hlarge
  have hDc : k+2*m-1 ≤ D.card := by
    have hh := Finset.le_card_sdiff C W; dsimp [D]; omega
  have hno := even_linked_double_star_dense_neighbors_pure Gᶜ k n m (by omega) hm b A W S D
    hbA hbW hAW hA hb (hSC.trans hZ) Finset.sdiff_subset hSD hSc hDc hcap hav.2
  have hcut (v) (hv : v ∈ S) (w) (hw : w ∈ B) : G.Adj v w := by
    have hwd : w ∈ D := Finset.mem_sdiff.mpr ⟨hBW hw,(Finset.mem_sdiff.mp hw).2⟩
    obtain ⟨a,ha,hwa⟩ := hUb w (hBW hw) ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2)
    by_contra hh
    exact hno v hv w hwd ⟨fun he => Finset.disjoint_left.mp hSD hv (he ▸ hwd),hh⟩ a ha hwa
  let u := Z (finRotate (2*k) i)
  let v := Z (finRotate (2*k) j)
  have hu := hpure i hi
  have hv := hpure j hj
  have hus : u ∉ S := by
    intro h; obtain ⟨q,hq,he⟩ := Finset.mem_map.mp h
    exact hi' (Z.injective he ▸ hq)
  have hvs : v ∉ S := by
    intro h; obtain ⟨q,hq,he⟩ := Finset.mem_map.mp h
    exact hj' (Z.injective he ▸ hq)
  apply hav.1
  exact ds1321_late_even_linked_double_star_four_input_reduction_78_corridor G k n m (by omega) A W U S B hAW hA hU hUc hUr (hSC.trans hZ) hBW hSc
    (Nat.le_trans (Nat.sub_le k 1) hrest) (Finset.disjoint_sdiff.mono_left hSC) (Or.inr hBU)
    u v (Z i) (Z j) hu hv (fun h => hij ((finRotate _).injective (Z.injective h)))
    hus hvs (fun h => Finset.disjoint_left.mp hBU h hu) (fun h => Finset.disjoint_left.mp hBU h hv)
    (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    (fun h => hij (Z.injective h)) (hcyc i).symm (hcyc j) hcut

private theorem ds1321_late_even_linked_double_star_four_input_reduction_80_few_supported {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 3≤k) (hm : 2 ≤ m) (r b : V) (A W B : Finset V)
    (hrA : r∉A) (hrW : r∉W) (hbA : b∉A) (hbW : b∉W) (aw : Disjoint A W)
    (ac : n+1≤A.card) (red : ∀ a∈A, G.Adj r a) (blue : ∀ a∈A, Gᶜ.Adj b a)
    (wc : 3*k+2*m-1≤W.card) (bw : B⊆W) (kb : k≤B.card) (bm : B.card < m)
    (support : ∀ w∈W, w∈B ↔ ∃ a∈A, Gᶜ.Adj w a)
    (cycle : ∀ X : Finset V, X⊆W → W.card≤X.card+2*m → ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z⊆X ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))))) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  let U := W \ B
  have uc : U.card=W.card-B.card := Finset.card_sdiff_of_subset bw
  have bwu : B=W \ U := by
    ext w
    simp only [U,Finset.mem_sdiff]
    exact ⟨fun h => ⟨bw h,fun c => c.2 h⟩,fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩⟩
  have pure (w) (hu : w∈U) (a) (ha : a∈A) : G.Adj w a := by
    have ⟨hw,miss⟩ := Finset.mem_sdiff.mp hu
    by_contra h
    exact miss ((support w hw).mpr ⟨a,ha,fun eq => Finset.disjoint_left.mp aw ha (eq ▸ hw),h⟩)
  have su (w) (hw : w∈W) (neg : w∉U) := (support w hw).mp (bwu ▸ Finset.mem_sdiff.mpr ⟨hw,neg⟩ : w∈B)
  obtain ⟨F,fu,fc⟩ := Finset.exists_subset_card_eq (s:=U) (n:=m) (by omega)
  let X := U \ F
  have xc : X.card=U.card-m := by rw [show X=U \ F from rfl,Finset.card_sdiff_of_subset fu,fc]
  obtain ⟨Z,zin,col⟩ := cycle X (Finset.sdiff_subset.trans (show U⊆W from Finset.sdiff_subset)) (by omega)
  let C := Finset.univ.map Z
  have cz : C⊆U := zin.trans Finset.sdiff_subset
  have cw : C⊆W := cz.trans Finset.sdiff_subset
  have rest : k≤(B \ C).card := by
    have e : B \ C=B := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr (fun w wb wc' =>
      (Finset.mem_sdiff.mp (cz wc')).2 wb))
    rwa [e]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  rcases col with c|c
  · exact ds1321_late_even_linked_double_star_four_input_reduction_79_pure_red_cycle G k n m hk (by omega) r b A W U aw hrA hrW hbA hbW ac red blue wc
      Finset.sdiff_subset (by omega) pure su Z cw c (by rw [Finset.sdiff_eq_empty_iff_subset.mpr cz];simp)
      (by rwa [←bwu])
  · exact even_linked_double_star_reserved_cycle_upper G k n m (by omega) (by omega) r b A W U B F
      hrA hrW hbA hbW aw ac red blue wc Finset.sdiff_subset bwu pure (fun w h => (support w (bw h)).mp h)
      (fu.trans Finset.sdiff_subset) fc.ge (fun w h => ⟨a,ha,pure w (fu h) a ha⟩) (Or.inr fu) Z cw
      (Finset.disjoint_left.mpr fun w hw wf => (Finset.mem_sdiff.mp (zin hw)).2 wf) (Or.inr rest) c

private theorem ds1321_late_even_linked_double_star_four_input_reduction_81_even_linked_double_star_mixed_support_all_leaf_counts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 3 ≤ k) (hm : 2 ≤ m)
    (r b : V) (A W R B : Finset V) (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W)
    (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 3*k+2*m-1 ≤ W.card) (hR : R ⊆ W) (hB : B ⊆ W)
    (hrc : k ≤ R.card) (hbc : k ≤ B.card)
    (hRdef : ∀ w ∈ W, w ∈ R ↔ ∃ a ∈ A, G.Adj w a)
    (hBdef : ∀ w ∈ W, w ∈ B ↔ ∃ a ∈ A, Gᶜ.Adj w a)
    (hcycle : ∀ X : Finset V, X ⊆ W → W.card ≤ X.card+2*m → ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ X ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))))) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  by_cases bm : m≤B.card
  · by_cases rm : m≤R.card
    · exact ds1321_late_even_linked_double_star_four_input_reduction_75_both_reserves G k n m hk hm r b A W R B hrA hrW hbA hbW hAW hA hr hb hW hR hB hrc hbc rm bm hRdef hBdef hcycle
    · have h := ds1321_late_even_linked_double_star_four_input_reduction_80_few_supported Gᶜ k n m hk hm b r A W R hbA hbW hrA hrW hAW hA hb (by simpa using hr)
        hW hR hrc (by omega) (by simpa only [compl_compl] using hRdef) (by simpa only [compl_compl,or_comm] using hcycle)
      simpa only [compl_compl] using h.symm
  · exact ds1321_late_even_linked_double_star_four_input_reduction_80_few_supported G k n m hk hm r b A W B hrA hrW hbA hbW hAW hA hr hb hW hB hbc (by omega) hBdef hcycle

private theorem ds1321_late_even_linked_double_star_four_input_reduction_82_wide_polar {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 3 ≤ k) (hn : k ≤ n) (hm : 2 ≤ m)
    (hN : Fintype.card V=max (2*n+2*(k+1)-1) (n+2*m+3*(k+1)-1))
    (r b : V) (A : Finset V) (ac : A.card=n+1) (hr : ∀ a∈A, G.Adj r a) (hb : ∀ a∈A, Gᶜ.Adj b a)
    (cycle : ∀ S : Finset V, 3*k-1 ≤ S.card → ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ S ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i)))))
    (cover : ds1321_late_even_linked_double_star_four_input_reduction_41_cover V k) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  have rA : r∉A := fun h => (hr _ h).ne rfl
  have bA : b∉A := fun h => (hb _ h).ne rfl
  obtain ⟨a,ham⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have br : b≠r := fun h => (hb a ham).2 (h ▸ hr a ham)
  let W := (Aᶜ.erase r).erase b
  let R := W.filter (fun w => ∃ a∈A, G.Adj w a)
  let B := W.filter (fun w => ∃ a∈A, Gᶜ.Adj w a)
  have hW (w) : w∈W ↔ w∉A ∧ w≠r ∧ w≠b := by simp [W,and_comm,and_left_comm,and_assoc]
  have wc : 3*k+2*m-1 ≤ W.card := by
    have pc := Finset.card_compl_add_card A
    dsimp only [W]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨br,Finset.mem_compl.mpr bA⟩),
      Finset.card_erase_of_mem (Finset.mem_compl.mpr rA)]
    omega
  have wb (w) (h : w∈W) : w∈B ↔ ∃ a∈A, Gᶜ.Adj w a := by simp [B,h]
  have wr (w) (h : w∈W) : w∈R ↔ ∃ a∈A, G.Adj w a := by simp [R,h]
  by_cases hR : k ≤ R.card
  · by_cases hB : k ≤ B.card
    · exact ds1321_late_even_linked_double_star_four_input_reduction_81_even_linked_double_star_mixed_support_all_leaf_counts G k n m hk hm r b A W R B rA
        (fun h => ((hW r).mp h).2.1 rfl) bA (fun h => ((hW b).mp h).2.2 rfl)
        (Finset.disjoint_left.mpr fun v h h' => ((hW v).mp h').1 h) ac.ge hr hb wc
        (Finset.filter_subset ..) (Finset.filter_subset ..) hR hB wr wb (fun S _ hs => cycle S (by omega))
    · apply ds1321_late_even_linked_double_star_four_input_reduction_57_from_small G k n m (by omega) hm hn hN A W B r b rA bA ac hW
        (Finset.filter_subset ..) (by omega) hr _ cover
      intro w hw neg a ha
      by_contra no
      exact neg ((wb _ hw).mpr ⟨a,ha,fun e => ((hW w).mp hw).1 (e ▸ ha),no⟩)
  · have rev := ds1321_late_even_linked_double_star_four_input_reduction_57_from_small Gᶜ k n m (by omega) hm hn hN A W R b r bA rA ac
      (fun w => by rw [hW]; tauto) (Finset.filter_subset ..) (by omega) hb (by
        intro w hw neg a ha
        exact ⟨fun e => ((hW w).mp hw).1 (e ▸ ha),fun red => neg ((wr _ hw).mpr ⟨a,ha,red⟩)⟩) cover
    simpa using rev.symm

private theorem ds1321_late_even_linked_double_star_four_input_reduction_83_list_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V) (p n m : ℕ)
    (hk : 0 < p) (P : List V) (plen : P.length=2*p) (pn : P.Nodup) (path : P.IsChain G.Adj)
    (u z : V) (first : P.head?=some u) (last : P.getLast?=some z)
    (L R : Finset V) (ln : n ≤ L.card) (rm : m ≤ R.card) (lr : Disjoint L R)
    (leaves : ∀ x∈L, x∉P ∧ G.Adj u x) (ends : ∀ x∈R, x∉P ∧ G.Adj z x) :
    (even_linked_double_star p n m).IsContained G := by
  let e : Fin (2*p) ↪ V := ⟨fun i => P.get ⟨i.val,by omega⟩,fun i j h =>
    Fin.ext (congrArg (fun z : Fin P.length => z.val) (pn.injective_get h))⟩
  have ed i j (hij : i.val+1=j.val) : G.Adj (e i) (e j) := by
    have he := List.isChain_iff_getElem.mp path i.val (by omega)
    change G.Adj P[i.val] P[j.val]; simpa only [hij] using he
  have h0 : e ⟨0,by omega⟩=u := by
    cases P with
    | nil => simp at first
    | cons v l => exact Option.some.inj first
  have pne : P≠[] := by rintro rfl; simp at first
  have h1 : e ⟨2*p-1,by omega⟩=z := by
    rw [List.getLast?_eq_getLast_of_ne_nil pne] at last
    have he : (⟨2*p-1,by omega⟩ : Fin P.length)=⟨P.length-1,by omega⟩ := Fin.ext (by dsimp; omega)
    change P.get _=z; rw [he]; simpa only [List.getLast_eq_getElem, List.get_eq_getElem] using Option.some.inj last
  apply even_linked_double_star_leaves_on_spine G p n m hk e ed L R ln rm
    (by rw [Finset.card_union_of_disjoint lr]; omega)
  · intro x hx
    refine ⟨?_,h0 ▸ (leaves _ hx).2⟩; rintro ⟨i,rfl⟩; exact (leaves _ hx).1 (List.get_mem ..)
  · intro x hx
    refine ⟨?_,h1 ▸ (ends _ hx).2⟩; rintro ⟨i,rfl⟩; exact (ends _ hx).1 (List.get_mem ..)

private theorem ds1321_late_even_linked_double_star_four_input_reduction_84_broom_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n m t d : ℕ) (eqn : d+t+1=2*p) (hd : 0<d) (u z x : V) (A B M : Finset V) (P : List V)
    (ac : n+d ≤ A.card) (ab : Disjoint A B) (ua : u∉A) (ub : u∉B) (univ : ∀ a∈A, G.Adj u a)
    (inner : ∀ a∈A, d ≤ (A.filter (G.Adj a)).card+1) (tail : d ≤ (A.filter (G.Adj x)).card)
    (plen : P.length=t) (pn : P.Nodup) (pc : P.IsChain G.Adj) (first : P.head?=some z) (last : P.getLast?=some x)
    (pm : ∀ v∈P, v∈B) (mc : m≤M.card) (mb : M⊆B) (leaves : ∀ v∈M, v∉P ∧ G.Adj z v) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  obtain ⟨Q,len,qn,qm,qed⟩ := ds1321_late_even_linked_double_star_four_input_reduction_30_greedy_tail G d x A tail inner
  have qne : Q ≠ [] := by rintro rfl; simp at len; omega
  let U := P++Q
  let T := U++[u]
  have pu : u∉P := fun h => ub (pm u h)
  have qu : u∉Q := fun h => ua (qm u h)
  have pd : P.Disjoint Q := fun _ h h' => Finset.disjoint_left.mp ab (qm _ h') (pm _ h)
  have tn : T.Nodup := List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨pn,qn,pd⟩,by simp,by simp [U,pu,qu]⟩
  have uc : U.IsChain G.Adj := pc.append qed.tail (by simpa [last] using qed.rel_head?)
  have tc : T.IsChain G.Adj := uc.append (by simp) (by
    intro w hw v hv
    obtain rfl := Option.some.inj hv
    rw [List.getLast?_append_of_ne_nil _ qne] at hw
    exact (univ w (qm _ (List.mem_of_mem_getLast? hw))).symm)
  have tl : T.length=2*p := by simp [T,U,plen,len]; omega
  have Lc : n ≤ (A \ Q.toFinset).card := by
    have qc := List.toFinset_card_of_nodup qn
    have le := Finset.le_card_sdiff Q.toFinset A; omega
  have firstT : T.head?=some z := by
    have pne : P≠[] := by rintro rfl; simp at first
    change ((P++Q)++[u]).head?=some z
    rw [List.append_assoc,List.head?_append_of_ne_nil P pne,first]
  apply ds1321_late_even_linked_double_star_four_input_reduction_83_list_copy G p n m (by omega) T.reverse (by simpa using tl) (List.nodup_reverse.mpr tn)
    (List.isChain_reverse.mpr (tc.imp (fun x y h => h.symm))) u z (by simp [T]) (by simpa using firstT)
    (A \ Q.toFinset) M Lc mc (ab.mono Finset.sdiff_subset mb)
  · intro w hw; obtain ⟨wa,nq⟩ := Finset.mem_sdiff.mp hw
    have wq : w∉Q := fun h => nq (List.mem_toFinset.mpr h)
    have wp : w∉P := fun h => Finset.disjoint_left.mp ab wa (pm _ h)
    exact ⟨by simp [T,U,wp,wq,show w≠u by rintro rfl; exact ua wa],univ w wa⟩
  · intro w hw
    have wp := (leaves w hw).1
    have wq : w∉Q := fun h => Finset.disjoint_left.mp ab (qm w h) (mb hw)
    exact ⟨by simp [T,U,wp,wq,show w≠u by rintro rfl; exact ub (mb hw)],(leaves w hw).2⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_85_balanced_cut {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n m : ℕ) (hp : 2 ≤ p) (u : V) (A B : Finset V) (ac : A.card=n+p-1)
    (ab : Disjoint A B) (ua : u∉A) (ub : u∉B) (join : ∀ a∈A, G.Adj u a)
    (ad : ∀ a∈A, p-1 ≤ (A.filter (G.Adj a)).card+1) (bd : ∀ b∈B, p-1 ≤ (A.filter (G.Adj b)).card)
    (deg : ∀ b∈B, B.card ≤ ((A∪B).filter (G.Adj b)).card)
    (broom : B.card*(m+p-2) < ∑ b ∈ B, (B.filter (G.Adj b)).card →
      ∃ z x : V, ∃ P : List V, ∃ M : Finset V, P.length=p ∧ P.Nodup ∧ P.IsChain G.Adj ∧
        P.head?=some z ∧ P.getLast?=some x ∧ (∀ v∈P, v∈B) ∧ m≤M.card ∧ M⊆B ∧ ∀ v∈M, v∉P ∧ G.Adj z v)
    (fail : ¬(even_linked_double_star p n m).IsContained G) :
    B.card*B.card ≤ (∑ b ∈ B, (A.filter (G.Adj b)).card)+B.card*(m+p-2) := by
  classical
  have sparse : ∑ b ∈ B, (B.filter (G.Adj b)).card ≤ B.card*(m+p-2) := by
    by_contra! dense
    obtain ⟨z,x,P,M,len,nd,path,first,last,mem,mc,mb,leaves⟩ := broom dense
    apply fail
    exact ds1321_late_even_linked_double_star_four_input_reduction_84_broom_complete G p n m p (p-1) (by omega) (by omega) u z x A B M P (by omega)
      ab ua ub join ad (bd x (mem _ (List.mem_of_mem_getLast? last))) len nd path first last mem mc mb leaves
  have split (v : V) : ((A∪B).filter (G.Adj v)).card=(A.filter (G.Adj v)).card+(B.filter (G.Adj v)).card := by
    rw [Finset.filter_union,Finset.card_union_of_disjoint (ab.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
  have lower := Finset.sum_le_sum (s:=B) (f:=fun _ => B.card) deg
  simp only [split,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at lower
  omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_86_fresh_hub {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n m l : ℕ) (hp : 2 ≤ p) (u x : V) (A B : Finset V) (ua : u∉A) (ub : u∉B) (ux : u≠x)
    (ab : Disjoint A B) (join : ∀ a∈A, G.Adj u a)
    (space : n+(2*p-2)+l ≤ (A.erase x).card)
    (dx : 2*p-2+l ≤ ((A.erase x).filter (G.Adj x)).card)
    (da : ∀ a∈A.erase x, 2*p-2+l ≤ ((A.erase x).filter (G.Adj a)).card+1)
    (db : m-l ≤ (B.filter (G.Adj x)).card) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  obtain ⟨J,sub,jc⟩ := Finset.exists_subset_card_eq (s:=(A.erase x).filter (G.Adj x)) (n:=l) (by omega)
  let D := B.filter (G.Adj x)
  let M := J∪D
  let C := A.erase x \ J
  let E := insert x M
  have jA : J⊆A.erase x := sub.trans (Finset.filter_subset ..)
  have cc : n+(2*p-2) ≤ C.card := by rw [show C=A.erase x \ J from rfl,Finset.card_sdiff_of_subset jA,jc]; omega
  have mb (v) (h : v∈M) : v≠x ∧ v≠u ∧ G.Adj x v := by
    rcases Finset.mem_union.mp h with j|d
    · obtain ⟨a,edge⟩ := Finset.mem_filter.mp (sub j)
      exact ⟨edge.ne.symm,fun eq => ua (eq ▸ (Finset.mem_erase.mp a).2),edge⟩
    · obtain ⟨b,edge⟩ := Finset.mem_filter.mp d
      exact ⟨edge.ne.symm,fun eq => ub (eq ▸ b),edge⟩
  have mc : m ≤ M.card := by
    have sep := ab.mono (jA.trans (Finset.erase_subset ..)) (show D⊆B from Finset.filter_subset ..)
    dsimp only [M]; rw [Finset.card_union_of_disjoint sep,jc]; dsimp only [D]; omega
  have ce : Disjoint C E := Finset.disjoint_left.mpr (by
    intro a c e
    obtain ⟨ae,nj⟩ := Finset.mem_sdiff.mp c
    rcases Finset.mem_insert.mp e with eq|m
    · exact (Finset.mem_erase.mp ae).1 eq
    · exact (Finset.mem_union.mp m).elim nj (fun d => Finset.disjoint_left.mp ab (Finset.mem_erase.mp ae).2 (Finset.mem_filter.mp d).1))
  have loss (v : V) : ((A.erase x).filter (G.Adj v)).card ≤ (C.filter (G.Adj v)).card+l := by
    have le := Finset.le_card_sdiff J ((A.erase x).filter (G.Adj v))
    have eq : (A.erase x).filter (G.Adj v) \ J=C.filter (G.Adj v) := by ext a; simp [C,and_comm,and_left_comm,and_assoc]
    rw [eq,jc] at le; omega
  apply ds1321_late_even_linked_double_star_four_input_reduction_84_broom_complete G p n m 1 (2*p-2) (by omega) (by omega) u x x C E M [x] cc ce
    (fun h => ua (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2)
    (fun h => (Finset.mem_insert.mp h).elim ux (fun m => (mb _ m).2.1 rfl))
    (fun a c => join a (Finset.mem_erase.mp (Finset.mem_sdiff.mp c).1).2)
    (fun a h => by have h' := da a (Finset.mem_sdiff.mp h).1; have ℓ := loss a; omega)
    (by have h := loss x; omega) rfl (by simp) (by simp) rfl rfl (by simp [E])
    mc (Finset.subset_insert ..)
  intro v h; exact ⟨by simpa using (mb v h).1,(mb v h).2.2⟩

private theorem ds1321_late_even_linked_double_star_four_input_reduction_87_outer_roots {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n m r : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) (u : V) (A B : Finset V)
    (ac : A.card=n+2*p-1+r) (bc : B.card=max n (2*m+p)-r-1) (ab : Disjoint A B) (ua : u∉A) (ub : u∉B)
    (join : ∀ a∈A, G.Adj u a)
    (ad : ∀ a∈A, 2*p-2+r ≤ (A.filter (G.Adj a)).card)
    (bd : ∀ b∈B, 2*p-1+r ≤ (A.filter (G.Adj b)).card)
    (deg : ∀ b∈B, B.card ≤ ((A∪B).filter (G.Adj b)).card) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  have rootA (a) (ha : a∈A) (h : m-r ≤ (B.filter (G.Adj a)).card) : (even_linked_double_star p n m).IsContained G := by
    apply ds1321_late_even_linked_double_star_four_input_reduction_86_fresh_hub G p n m (min r m) hp u a A B ua ub (fun eq => ua (eq ▸ ha)) ab join
    · rw [Finset.card_erase_of_mem ha]; omega
    · rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp)]; have e := ad a ha; omega
    · intro v hv; rw [Finset.filter_erase]
      have h' := ad v (Finset.mem_erase.mp hv).2
      have dr := Finset.pred_card_le_card_erase (s:=A.filter (G.Adj v)) (a:=a); omega
    · omega
  have rootB (b) (hb : b∈B) (h : m-(r+1) ≤ (B.filter (G.Adj b)).card) : (even_linked_double_star p n m).IsContained G := by
    have nb : b∉A := fun e => Finset.disjoint_left.mp ab e hb
    apply ds1321_late_even_linked_double_star_four_input_reduction_86_fresh_hub G p n m (min (r+1) m) hp u b A B ua ub (fun eq => ub (eq ▸ hb)) ab join
    · rw [Finset.erase_eq_of_notMem nb]; omega
    · rw [Finset.erase_eq_of_notMem nb]; have e := bd b hb; omega
    · rw [Finset.erase_eq_of_notMem nb]; intro a ha; have e := ad a ha; omega
    · omega
  by_contra fail
  have da (a) (ha : a∈A) : (B.filter (G.Adj a)).card < m-r := Nat.lt_of_not_ge (fun h => fail (rootA a ha h))
  have db (b) (hb : b∈B) : (B.filter (G.Adj b)).card < m-(r+1) := Nat.lt_of_not_ge (fun h => fail (rootB b hb h))
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  have rl : r < m := by have h := da a ha; omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  have rl' : r+1 < m := by have h := db b hb; omega
  have split (v : V) : ((A∪B).filter (G.Adj v)).card=(A.filter (G.Adj v)).card+(B.filter (G.Adj v)).card := by
    rw [Finset.filter_union,Finset.card_union_of_disjoint (ab.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
  have lower : B.card*B.card ≤ (∑ b ∈ B,(A.filter (G.Adj b)).card)+(∑ b ∈ B,(B.filter (G.Adj b)).card) := by
    have s := Finset.sum_le_sum (s:=B) (f:=fun _ => B.card) deg
    simpa only [split,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using s
  have cross : ∑ b ∈ B, (A.filter (G.Adj b)).card = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
    calc
      _ = ∑ a ∈ A, (B.filter (fun b => G.Adj b a)).card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=B) (t:=A) G.Adj
      _ = _ := Finset.sum_congr rfl (fun a _ => congrArg Finset.card (Finset.filter_congr (fun b _ => G.adj_comm b a)))
  rw [cross] at lower
  have l₁ := Finset.sum_le_sum (s:=A) (g:=fun _ => m-r-1) (fun a ha => show (B.filter (G.Adj a)).card ≤ m-r-1 by have h := da a ha; omega)
  have l₂ := Finset.sum_le_sum (s:=B) (g:=fun _ => m-r-2) (fun b hb => show (B.filter (G.Adj b)).card ≤ m-r-2 by have h := db b hb; omega)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at l₁ l₂
  let z := max n (2*m+p)
  have zl : 2*m+p ≤ z := le_max_right .. 
  have zn : n ≤ z := le_max_left .. 
  have ac' : A.card ≤ z+2*p-1+r := by omega
  have mult := Nat.mul_le_mul_right (m-r-1) ac'
  have bc' : B.card=z-r-1 := bc
  have upper : (z-r-1)*(z-r-1) ≤ (z+2*p-1+r)*(m-r-1)+(z-r-1)*(m-r-2) := by rw [←bc']; omega
  zify [show r ≤ z by omega,show 1 ≤ z-r by omega,show 1 ≤ z+2*p by omega,
    show r ≤ m by omega,show 1 ≤ m-r by omega,show 2 ≤ m-r by omega] at upper
  have hprod : 0 ≤ ((z:ℤ)-2*m-p)*((z:ℤ)+p+1) := mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg ((p:ℤ)+r)]

private theorem ds1321_late_even_linked_double_star_four_input_reduction_88_partition_info {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (u : V)
    (maxdeg : ∀ v, Gᶜ.degree v ≤ G.degree u)
    (nopair : ∀ r b : V, ∀ I : Finset V, (∀ x∈I, G.Adj r x) → (∀ x∈I, Gᶜ.Adj b x) → I.card ≤ n) :
    let A := G.neighborFinset u
    let B := Gᶜ.neighborFinset u
    A.card+B.card+1=Fintype.card V ∧
      (∀ a∈A, A.card ≤ (A.filter (G.Adj a)).card+n+1) ∧
      (∀ b∈B, A.card ≤ (A.filter (G.Adj b)).card+n) ∧
      ∀ b∈B, B.card ≤ ((A∪B).filter (G.Adj b)).card := by
  classical
  let A := G.neighborFinset u
  let B := Gᶜ.neighborFinset u
  have ac : A.card=G.degree u := G.card_neighborFinset_eq_degree u
  have bc : B.card=Fintype.card V-1-G.degree u := by rw [show B=Gᶜ.neighborFinset u from rfl,Gᶜ.card_neighborFinset_eq_degree,G.degree_compl]
  have nonempty : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have ub : G.degree u < Fintype.card V := G.degree_lt_card_verts u
  have part : A.card+B.card+1=Fintype.card V := by omega
  have miss (z : V) : ((A.erase z).filter (fun a => ¬G.Adj z a)).card ≤ n := by
    apply nopair u z
    · intro a h; exact (G.mem_neighborFinset u a).mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
    · intro a h; obtain ⟨az,e⟩ := Finset.mem_filter.mp h; exact ⟨(Finset.mem_erase.mp az).1.symm,e⟩
  have sides (z : V) : (A.filter (G.Adj z)).card+((A.erase z).filter (fun a => ¬G.Adj z a)).card=(A.erase z).card := by
    have eq := Finset.card_filter_add_card_filter_not (s:=A.erase z) (p:=G.Adj z)
    rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp)] at eq
    exact eq
  refine ⟨part,?_,?_,?_⟩
  · intro a h; change A.card ≤ (A.filter (G.Adj a)).card+n+1; have d := sides a; have hsize := Finset.pred_card_le_card_erase (s:=A) (a:=a); have e := miss a; omega
  · intro b h; change A.card ≤ (A.filter (G.Adj b)).card+n; have d := sides b
    have nA : b∉A := fun a => ((Gᶜ.mem_neighborFinset u b).mp h).2 ((G.mem_neighborFinset u b).mp a)
    have e := miss b; rw [Finset.erase_eq_of_notMem nA] at d e; omega
  · intro b h
    have no := (Gᶜ.mem_neighborFinset u b).mp h
    have eq : (A∪B).filter (G.Adj b)=G.neighborFinset b := by
      ext x; constructor
      · intro hx; exact (G.mem_neighborFinset b x).mpr (Finset.mem_filter.mp hx).2
      · intro hx
        have ed := (G.mem_neighborFinset b x).mp hx
        have xu : u≠x := by rintro rfl; exact no.2 ed.symm
        refine Finset.mem_filter.mpr ⟨?_,ed⟩
        by_cases red : G.Adj u x
        · exact Finset.mem_union_left _ ((G.mem_neighborFinset u x).mpr red)
        · exact Finset.mem_union_right _ ((Gᶜ.mem_neighborFinset u x).mpr ⟨xu,red⟩)
    change B.card ≤ ((A∪B).filter (G.Adj b)).card
    rw [eq,G.card_neighborFinset_eq_degree]
    have bound := maxdeg b; rw [G.degree_compl] at bound; omega

private theorem ds1321_late_even_linked_double_star_four_input_reduction_89_even_linked_double_star_outer_degree_upper {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hm : 2 ≤ m) (hp : 2 ≤ p) (lo : 2*m+p-1 ≤ n)
    (hc : Fintype.card V=max (2*n+2*p-1) (n+2*m+3*p-1)) (u : V)
    (mx : ∀ v, G.degree v ≤ G.degree u ∧ Gᶜ.degree v ≤ G.degree u)
    (out : G.degree u<n+p ∨ n+2*p-1≤G.degree u)
    (nopair : ∀ r b : V, ∀ I : Finset V, (∀ x∈I, G.Adj r x) → (∀ x∈I, Gᶜ.Adj b x) → I.card ≤ n)
    (broom : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (B : Finset V),
      B.card*(m+p-2) < ∑ b ∈ B, (B.filter (K.Adj b)).card →
        ∃ z x : V, ∃ P : List V, ∃ M : Finset V, P.length=p ∧ P.Nodup ∧ P.IsChain K.Adj ∧
          P.head?=some z ∧ P.getLast?=some x ∧ (∀ v∈P, v∈B) ∧ m≤M.card ∧ M⊆B ∧ ∀ v∈M, v∉P ∧ K.Adj z v) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  let A := G.neighborFinset u
  let B := Gᶜ.neighborFinset u
  have ac : A.card=G.degree u := G.card_neighborFinset_eq_degree u
  have bc : B.card=Gᶜ.degree u := Gᶜ.card_neighborFinset_eq_degree u
  have ua : u∉A := by simp [A]
  have ub : u∉B := by simp [B]
  have join (v) (h : v∈A) := (G.mem_neighborFinset u v).mp h
  have blue (v) (h : v∈B) := (Gᶜ.mem_neighborFinset u v).mp h
  have ab : Disjoint A B := Finset.disjoint_left.mpr (fun _ a b => (blue _ b).2 (join _ a))
  obtain ⟨part,ad,bd,deg⟩ := ds1321_late_even_linked_double_star_four_input_reduction_88_partition_info G n u (fun v => (mx v).2) nopair
  change A.card+B.card+1=Fintype.card V at part
  change ∀ a∈A, A.card ≤ (A.filter (G.Adj a)).card+n+1 at ad
  change ∀ b∈B, A.card ≤ (A.filter (G.Adj b)).card+n at bd
  have dom := (mx u).2
  rcases out with small|large
  · have eqA : A.card=n+p-1 := by omega
    have eqB : B.card=n+p-1 := by omega
    have eq : G.degree u=Gᶜ.degree u := by omega
    have rev (r b : V) (I : Finset V) (h : ∀ x∈I, Gᶜ.Adj r x) (k : ∀ x∈I, Gᶜᶜ.Adj b x) : I.card ≤ n :=
      nopair b r I (by simpa using k) h
    have dom' (v : V) : Gᶜᶜ.degree v ≤ Gᶜ.degree u := by
      rw [Gᶜ.degree_compl,G.degree_compl,←eq]
      have l := G.degree_lt_card_verts v
      have h := (mx v).1; omega
    have back : Gᶜᶜ.neighborFinset u=A := by
      ext v
      change v∈Gᶜᶜ.neighborFinset u ↔ v∈G.neighborFinset u
      simp only [SimpleGraph.mem_neighborFinset]
      exact Iff.of_eq (congrArg (fun K : SimpleGraph V => K.Adj u v) (compl_compl G))
    obtain ⟨_,ad',bd',deg'⟩ := ds1321_late_even_linked_double_star_four_input_reduction_88_partition_info Gᶜ n u dom' rev
    rw [back] at bd' deg'
    change ∀ b∈B, B.card ≤ (B.filter (Gᶜ.Adj b)).card+n+1 at ad'
    change ∀ a∈A, B.card ≤ (B.filter (Gᶜ.Adj a)).card+n at bd'
    by_contra noTarget
    have neither := not_or.mp noTarget
    have red := ds1321_late_even_linked_double_star_four_input_reduction_85_balanced_cut G p n m hp u A B eqA ab ua ub join
      (fun a h => by have d := ad a h; omega) (fun b h => by have d := bd b h; omega) deg (broom G B) neither.1
    have blu := ds1321_late_even_linked_double_star_four_input_reduction_85_balanced_cut Gᶜ p n m hp u B A eqB ab.symm ub ua blue
      (fun b h => by have d := ad' b h; change B.card ≤ _ at d; omega)
      (fun a h => by have d := bd' a h; change B.card ≤ _ at d; omega) deg' (broom Gᶜ A) neither.2
    have rc : ∑ b ∈ B,(A.filter (G.Adj b)).card = ∑ a ∈ A,(B.filter (G.Adj a)).card := by
      calc
        _ = ∑ a ∈ A,(B.filter (fun b => G.Adj b a)).card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=B) (t:=A) G.Adj
        _ = _ := Finset.sum_congr rfl (fun a _ => congrArg Finset.card (Finset.filter_congr (fun b _ => G.adj_comm b a)))
    have total : (∑ a ∈ A,(B.filter (G.Adj a)).card)+(∑ a ∈ A,(B.filter (Gᶜ.Adj a)).card)=A.card*B.card := by
      rw [←Finset.sum_add_distrib]
      have row (a) (ha : a∈A) : (B.filter (G.Adj a)).card+(B.filter (Gᶜ.Adj a)).card=B.card := by
        have eq : B.filter (Gᶜ.Adj a)=B.filter (fun b => ¬G.Adj a b) := Finset.filter_congr (by
          intro b hb; exact ⟨fun e => e.2,fun e => ⟨fun h => Finset.disjoint_left.mp ab (h ▸ ha) hb,e⟩⟩)
        rw [eq]; exact Finset.card_filter_add_card_filter_not ..
      simp only [Finset.sum_congr rfl row,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    rw [rc] at red
    have le : (n+p-1)*(n+p-1) ≤ (n+p-1)*(2*(m+p-2)) := by
      simp only [eqA,eqB] at total red blu
      rw [show (n+p-1)*(2*(m+p-2))=(n+p-1)*(m+p-2)+(n+p-1)*(m+p-2) by ring]
      omega
    have strict : 2*(m+p-2)<n+p-1 := by omega
    exact (Nat.not_lt_of_ge le) (Nat.mul_lt_mul_of_pos_left strict (by omega))
  · left
    let r := A.card-(n+2*p-1)
    have av : A.card=n+2*p-1+r := by dsimp [r]; omega
    exact ds1321_late_even_linked_double_star_four_input_reduction_87_outer_roots G p n m r hp hm u A B av (by omega) ab ua ub join
      (fun a h => by have d := ad a h; omega) (fun b h => by have d := bd b h; omega) deg

private theorem ds1321_late_even_linked_double_star_four_input_reduction_90_finish_bounded
    (cycle : ∀ k : ℕ, 3  ≤  k →
      simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k))  ≤  3*k-1)
    (short : ∀ p n m : ℕ, 2  ≤  p → 2  ≤  m → m ≤ n → p ≤ 3 →
      simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m)=(max (2*n+2*p-1) (n+2*m+3*p-1)))
    (cover : ∀ (N k : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (S H : Finset (Fin N)) (δ : ℕ),
      Disjoint S H → S.card=k+1 → k+1  ≤  δ → H.card+1  ≤  2*δ → (∀ s∈S, δ  ≤  (H.filter (G.Adj s)).card) →
        ∃ X : Fin (k+1) ↪ Fin N, ∃ Y : Fin k ↪ Fin N, (∀ i, X i∈S) ∧ (∀ i, Y i∈H) ∧
          ∀ i, G.Adj (X i.castSucc) (Y i) ∧ G.Adj (X i.succ) (Y i))
    (broom : ∀ (N t m : ℕ), 1 ≤ t → 2 ≤ m → ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (B : Finset (Fin N)),
      B.card*(m+t-2) < ∑ b ∈ B, (B.filter (G.Adj b)).card →
        ∃ z x : Fin N, ∃ P : List (Fin N), ∃ M : Finset (Fin N), P.length=t ∧ P.Nodup ∧ P.IsChain G.Adj ∧
          P.head?=some z ∧ P.getLast?=some x ∧ (∀ v∈P, v∈B) ∧ m ≤ M.card ∧ M⊆B ∧ ∀ v∈M, v∉P ∧ G.Adj z v)
    (weight : ∀ (N t : ℕ), 3 ≤ t → ∀ (W : Finset (Fin N)) (K : SimpleGraph ↥W) [DecidableRel K.Adj] (D : Finset ↥W),
      (∀ v, ∀ c : K.Walk v v, c.IsCycle → (c.support.toFinset∩D).card < t) →
        (∑ b ∈ D, K.degree b)  ≤  (t-1)*Fintype.card ↥W) :
    ∀ (p n m : ℕ), 2 ≤ p → 2 ≤ m → m ≤ n →
      simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m)=(max (2*n+2*p-1) (n+2*m+3*p-1)) := by
  classical
  apply ds1321_late_even_linked_double_star_four_input_reduction_23_two_base_rows cycle short
  intro p n m hm hp lo hi G _
  let N := ds1321_late_even_linked_double_star_four_input_reduction_17_formula p n m
  change SimpleGraph (Fin N) at G
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have Npos : 0 < N := by dsimp [N,ds1321_late_even_linked_double_star_four_input_reduction_17_formula]; omega
  haveI : Nonempty (Fin N) := ⟨⟨0,Npos⟩⟩
  have handle (K : SimpleGraph (Fin N)) [DecidableRel K.Adj] (u : Fin N)
      (mx : ∀ v, K.degree v  ≤  K.degree u ∧ Kᶜ.degree v  ≤  K.degree u) : ds1321_late_even_linked_double_star_four_input_reduction_19_target K p n m := by
    have extract (pair : ds1321_late_even_linked_double_star_four_input_reduction_18_pair K n) : ds1321_late_even_linked_double_star_four_input_reduction_19_target K p n m := by
      obtain ⟨r,b,A,ac,hr,hb⟩ := pair
      have eq : p-1+1=p := by omega
      have h := ds1321_late_even_linked_double_star_four_input_reduction_82_wide_polar K (p-1) n m (by omega) (by omega) hm
        (by rw [Fintype.card_fin,eq]; rfl) r b A ac hr hb
        (fun S sz => ds1321_late_even_linked_double_star_four_input_reduction_16_cycle_order K (p-1) (by omega) S ((cycle (p-1) (by omega)).trans sz)) (cover N (p-1))
      rwa [eq] at h
    by_cases pair : ds1321_late_even_linked_double_star_four_input_reduction_18_pair K n
    · exact extract pair
    have no (r b : Fin N) (I : Finset (Fin N)) (red : ∀ a∈I, K.Adj r a) (blue : ∀ a∈I, Kᶜ.Adj b a) : I.card  ≤  n := by
      by_contra! large
      obtain ⟨A,sub,ac⟩ := Finset.exists_subset_card_eq (s:=I) (n:=n+1) (by omega)
      exact pair ⟨r,b,A,ac,fun a h => red a (sub h),fun a h => blue a (sub h)⟩
    by_cases outside : K.degree u < n+p ∨ n+2*p-1 ≤ K.degree u
    · exact ds1321_late_even_linked_double_star_four_input_reduction_89_even_linked_double_star_outer_degree_upper K p n m hm (by omega) lo (Fintype.card_fin _) u mx outside no (broom N p m (by omega) hm)
    apply Or.inl
    apply ds1321_late_even_linked_double_star_four_input_reduction_40_wide_maximum K p n m hm hp lo hi (Fintype.card_fin _) u (by omega) (by omega) (fun v => (mx v).2) no
    · intro J _ t ht B; exact broom N t m ht hm J B
    · exact weight N
  obtain ⟨r,_,mr⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun v : Fin N => G.degree v) Finset.univ_nonempty
  obtain ⟨b,_,mb⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun v : Fin N => Gᶜ.degree v) Finset.univ_nonempty
  by_cases red : Gᶜ.degree b  ≤  G.degree r
  · exact handle G r (fun v => ⟨mr v (Finset.mem_univ _),(mb v (Finset.mem_univ _)).trans red⟩)
  · have blue := handle Gᶜ b (fun v => ⟨mb v (Finset.mem_univ _),by
        rw [Gᶜ.degree_compl,G.degree_compl]
        have d := G.degree_lt_card_verts v
        have h : G.degree v ≤ G.degree r := mr v (Finset.mem_univ _); omega⟩)
    change (even_linked_double_star p n m).IsContained Gᶜ ∨ (even_linked_double_star p n m).IsContained Gᶜᶜ at blue
    exact blue.elim Or.inr (fun h₂ => Or.inl (Eq.mp (congrArg
      (fun K : SimpleGraph (Fin N) => (even_linked_double_star p n m).IsContained K) (compl_compl G)) h₂))

theorem even_linked_double_star_four_input_reduction
    (cycle : ∀ k : ℕ, 3  ≤  k →
      simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k))  ≤  3*k-1)
    (short : ∀ p n m : ℕ, 2  ≤  p → 2  ≤  m → m ≤ n → p ≤ 3 →
      simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m)=(max (2*n+2*p-1) (n+2*m+3*p-1)))
    (cover : ∀ (N k : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (S H : Finset (Fin N)) (δ : ℕ),
      Disjoint S H → S.card=k+1 → k+1  ≤  δ → H.card+1  ≤  2*δ → (∀ s∈S, δ  ≤  (H.filter (G.Adj s)).card) →
        ∃ X : Fin (k+1) ↪ Fin N, ∃ Y : Fin k ↪ Fin N, (∀ i, X i∈S) ∧ (∀ i, Y i∈H) ∧
          ∀ i, G.Adj (X i.castSucc) (Y i) ∧ G.Adj (X i.succ) (Y i))
    (weight : ∀ (N t : ℕ), 3 ≤ t → ∀ (W : Finset (Fin N)) (K : SimpleGraph ↥W) [DecidableRel K.Adj] (D : Finset ↥W),
      (∀ v, ∀ c : K.Walk v v, c.IsCycle → (c.support.toFinset∩D).card < t) →
        (∑ b ∈ D, K.degree b)  ≤  (t-1)*Fintype.card ↥W) :
    ∀ (p n m : ℕ), 2 ≤ p → 2 ≤ m → m ≤ n →
      simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m)=(max (2*n+2*p-1) (n+2*m+3*p-1)) := by
  apply ds1321_late_even_linked_double_star_four_input_reduction_90_finish_bounded cycle short cover _ weight
  intro N t m ht hm G _ B dense
  exact ds1321_late_even_linked_double_star_four_input_reduction_9_broom_copy_of_degree_sum G t m ht hm B dense
