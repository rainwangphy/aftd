import AFTD.Prelude
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromEnumeratedCubicIncidenceData
import AFTD.Kb.Tcs.TwoRootCheapBalancedSplitImpliesSourceBoundForAdjacentDominatingPair
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.TwoCutFreeOffACoreBecomesImmuneWhenTheCoreIsCompleted
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheExplicitIncidenceCertificateLibrary
import AFTD.Kb.Tcs.ValidTwoRootIncidenceDataSatisfyTheEnumeratedIntegerEquations
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerRealizesValidFiniteIncidenceData
import AFTD.Kb.Tcs.CheapTwoRootDominatedGraphReducesToSixteenOrdersOrExactAttachment
import AFTD.Kb.Tcs.CheckedIntegerCutBoxesCertifyTwoRootIncidenceColorings
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheSixteenReducedOrders
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerHasEnumeratedOwnerProfile
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.DominatedTwoImmuneGraphHasPositiveIntegerOwnerPricesWithExactSum

/-!
# two_immune_adjacent_dominating_pair_sharp_bound_in_three_residue_classes

Topic: graphs   Node: b5f964319315

Provenance: original. Related work: Original partial result on the sharp extremal bound in Question 1 of arXiv:2611.26556, OP-2092.

A 2-immune simple graph on n ≥ 5 vertices has at least 15(n−1)/7 edges if two adjacent vertices together dominate every other noncubic vertex and n is 0, 1 or 6 modulo 7.
-/

open Finset
open scoped Classical
noncomputable section
namespace RootModulo2092
open RootFinite2092 RootPeel2092
universe u
set_option maxHeartbeats 1500000 in
theorem by_residue (res : ℕ)
    (finiteCase : ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ (G : SimpleGraph W) (a b : W),
      Fintype.card W%7=res → Fintype.card W∈orders → ¬RootHost2092.attachment G a b → a≠b → ¬G.Adj a b → dominated G a b → locked G a b → cheap G → splitRoot G a b)
    (n : ℕ) : n%7=res → ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ (G : SimpleGraph W) (a b : W),
      Fintype.card W=n → a≠b → ¬G.Adj a b → dominated G a b → locked G a b → cheap G → splitRoot G a b := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro residue W _ _ G a b nsize ab bare dom lock cost
    by_cases attach : RootHost2092.attachment G a b
    swap
    · have h := (RootHost2092.rooted_orders G ab bare dom lock cost).resolve_right attach
      exact finiteCase G a b (by omega) h attach ab bare dom lock cost
    obtain ⟨C,U,p,root,cOut,uOut,cs,us,rows,leaves⟩ := attach
    have dis : Disjoint C U := Finset.disjoint_left.mpr (fun v vc vu => (cOut v vc).2.2 (uOut v vu).2.2)
    let E := (C∪U)ᶜ
    have outRoots (v : W) (h : v=a ∨ v=b) : v∈E := by
      apply Finset.mem_compl.mpr; intro m
      rcases Finset.mem_union.mp m with c|u
      · exact h.elim (cOut _ c).1 (cOut _ c).2.1
      · exact h.elim (uOut _ u).1 (uOut _ u).2.1
    have pe := outRoots _ root
    have pc : p∉C := fun h => Finset.mem_compl.mp pe (Finset.mem_union_left U h)
    have pu : p∉U := fun h => Finset.mem_compl.mp pe (Finset.mem_union_right C h)
    let a' : E := ⟨a,outRoots _ (Or.inl rfl)⟩; let b' : E := ⟨b,outRoots _ (Or.inr rfl)⟩
    let p' : E := ⟨p,pe⟩; let K := G.induce (E:Set W)
    obtain ⟨ord,edges,border⟩ := peel_counts G C U p dis pc pu cs us rows leaves
    have rootNe : a'≠b' := fun eq => ab (congrArg Subtype.val eq)
    have atLeast : 2≤Fintype.card E := by
      have z := Finset.card_le_univ ({a',b'}:Finset E); simpa [rootNe] using z
    change Fintype.card E+7=Fintype.card W at ord
    change K.edgeFinset.card+15=G.edgeFinset.card at edges
    have kd : dominated K a' b' := by
      intro v va vb non
      have a0 : v.val≠a := fun eq => va (Subtype.ext eq)
      have b0 : v.val≠b := fun eq => vb (Subtype.ext eq)
      have vp : v.val≠p := fun eq => root.elim (fun h => a0 (eq.trans h)) (fun h => b0 (eq.trans h))
      have closed : G.neighborSet v.val⊆(E:Set W) := by
        intro j ad; by_contra no; exact vp (border j no v.val v.property ad.symm)
      have dg : K.degree v=G.degree v.val := by
        let emb : E ↪ W := Function.Embedding.subtype _
        have row : (K.neighborFinset v).map emb=G.neighborFinset v.val := by
          ext j; simp only [Finset.mem_map,SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨z,hit,rfl⟩; exact hit
          · intro hit; exact ⟨⟨j,closed hit⟩,hit,rfl⟩
        have z := congrArg Finset.card row
        simpa only [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree] using z
      exact dom v.val a0 b0 (fun d => non (dg.trans d))
    have kl : locked K a' b' := by
      intro T na nb cut
      obtain ⟨T',agree,_,ok⟩ := lift_cut G E p' border T cut
      exact lock T' (fun ha => na ((agree a').mp ha)) (fun hb => nb ((agree b').mp hb)) ok
    have kc : cheap K := by
      change 7*K.edgeFinset.card<15*(Fintype.card E-2)+8
      change 7*G.edgeFinset.card<15*(Fintype.card W-2)+8 at cost
      omega
    obtain ⟨T,red,blue,cut,ac,bc⟩ := ih (Fintype.card E) (by omega) (by omega) K a' b' rfl rootNe bare kd kl kc
    obtain ⟨T',agree,budget,ok⟩ := lift_cut G E p' border T cut
    exact ⟨T',(agree a').mpr red,fun hb => blue ((agree b').mp hb),ok,(budget a').trans ac,(budget b').trans bc⟩

theorem one_split {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V)
    (res : Fintype.card V%7=1) (ab : a≠b) (bare : ¬G.Adj a b) (dom : dominated G a b)
    (lock : locked G a b) (cost : cheap G) : splitRoot G a b := by
  apply by_residue 1 _ (Fintype.card V) res G a b rfl ab bare dom lock cost
  intro W _ _ G a b residue small
  simp only [orders,Finset.mem_insert,Finset.mem_singleton] at small
  omega
open scoped Classical in
theorem for_order {V : Type} [Fintype V] [DecidableEq V]
    (split : ∀ (G : SimpleGraph V) (a b : V), a≠b → ¬G.Adj a b →
      5≤Fintype.card V → (∀ v, v≠a → v≠b → 3≤G.degree v) →
      (∀ v, v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b) →
      (∀ T : Finset V, a∉T → b∉T → ¬graph_is_d_cut G 2 T) →
      7*G.edgeFinset.card < 15*(Fintype.card V-2)+8 →
      ∃ T : Finset V, a∈T ∧ b∉T ∧ graph_is_d_cut G 2 T ∧
        (G.neighborFinset a \ T).card ≤ 1 ∧ (G.neighborFinset b ∩ T).card ≤ 1)
    (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (order : 5≤Fintype.card V)
    (a b : V) (edge : G.Adj a b)
    (dom : ∀ v, v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  have hab : a ≠ b := G.ne_of_adj edge
  have min_deg : ∀ v : V, 3 ≤ G.degree v := by
    intro v
    by_contra hv
    have hle : G.degree v ≤ 2 := by omega
    have hcut : graph_is_d_cut G 2 {v} := by
      unfold graph_is_d_cut
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Finset.singleton_nonempty v
      · have h2 : 1 < Fintype.card V := by omega
        obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card h2 v
        exact ⟨w, by simp [hw]⟩
      · intro u hu
        simp only [Finset.mem_singleton] at hu
        subst u
        calc (G.neighborFinset v \ {v}).card ≤ (G.neighborFinset v).card :=
              Finset.card_le_card Finset.sdiff_subset
          _ = G.degree v := rfl
          _ ≤ 2 := hle
      · intro w hw
        calc (G.neighborFinset w ∩ {v}).card ≤ ({v} : Finset V).card :=
              Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton v
          _ ≤ 2 := by omega
    exact imm ⟨{v}, hcut⟩
  by_contra hgoal
  push_neg at hgoal
  let H : SimpleGraph V := G.deleteEdges (↑({s(a,b)} : Finset (Sym2 V)))
  letI : DecidableRel H.Adj := fun x y => Classical.propDecidable (H.Adj x y)
  have hsym_u : ∀ u w : V, s(u,w) = s(a,b) → (u = a ∨ u = b) := by
    intro u w h
    have hmem : u ∈ s(a,b) := by rw [← h]; simp
    simpa [Sym2.mem_iff] using hmem
  have hsym_w : ∀ u w : V, s(u,w) = s(a,b) → (w = a ∨ w = b) := by
    intro u w h
    have hmem : w ∈ s(a,b) := by rw [← h]; simp
    simpa [Sym2.mem_iff] using hmem
  have hHadj : ∀ u w : V, (H.Adj u w ↔ G.Adj u w ∧ s(u,w) ≠ s(a,b)) := by
    intro u w
    show ((G.deleteEdges (↑({s(a,b)} : Finset (Sym2 V)))).Adj u w
      ↔ G.Adj u w ∧ s(u,w) ≠ s(a,b))
    rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_singleton]
  have hnotadj : ¬ H.Adj a b := by
    intro h
    exact ((hHadj a b).mp h).2 rfl
  have hne_s : ∀ w u : V, w ≠ a → w ≠ b → s(w,u) ≠ s(a,b) := by
    intro w u hwa hwb hc
    rcases hsym_u w u hc with h1 | h1
    · exact hwa h1
    · exact hwb h1
  have hne_s' : ∀ u w : V, w ≠ a → w ≠ b → s(u,w) ≠ s(a,b) := by
    intro u w hwa hwb hc
    rcases hsym_w u w hc with h1 | h1
    · exact hwa h1
    · exact hwb h1
  have hHneigh : ∀ u : V, u ≠ a → u ≠ b → H.neighborFinset u = G.neighborFinset u := by
    intro u hua hub
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ((hHadj u w).mp h).1, fun h => (hHadj u w).mpr ⟨h, hne_s u w hua hub⟩⟩
  have hHdegree : ∀ u : V, u ≠ a → u ≠ b → H.degree u = G.degree u := by
    intro u hua hub
    exact congrArg Finset.card (hHneigh u hua hub)
  have hHinter : ∀ (T : Finset V), a ∉ T → b ∉ T → ∀ v : V,
      (H.neighborFinset v ∩ T = G.neighborFinset v ∩ T) := by
    intro T ha hb v
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h, hw⟩
      exact ⟨((hHadj v w).mp h).1, hw⟩
    · rintro ⟨h, hw⟩
      refine ⟨(hHadj v w).mpr ⟨h, hne_s' v w ?_ ?_⟩, hw⟩
      · intro h1; exact ha (h1 ▸ hw)
      · intro h1; exact hb (h1 ▸ hw)
  have hmemG : s(a,b) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact edge
  have hHcard : H.edgeFinset.card ≤ G.edgeFinset.card - 1 := by
    have hsub : H.edgeFinset ⊆ G.edgeFinset.erase s(a,b) := by
      intro x hx
      rw [SimpleGraph.mem_edgeFinset] at hx
      induction x using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet] at hx
        rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨((hHadj u w).mp hx).2, ((hHadj u w).mp hx).1⟩
    calc H.edgeFinset.card ≤ (G.edgeFinset.erase s(a,b)).card := Finset.card_le_card hsub
      _ = G.edgeFinset.card - 1 := Finset.card_erase_of_mem hmemG
  have hdeg' : ∀ v : V, v ≠ a → v ≠ b → 3 ≤ H.degree v := by
    intro v hva hvb
    rw [hHdegree v hva hvb]
    exact min_deg v
  have hdom' : ∀ v : V, v ≠ a → v ≠ b → (H.degree v ≠ 3 → (H.Adj v a ∨ H.Adj v b)) := by
    intro v hva hvb hd
    have hdG : G.degree v ≠ 3 := by rw [← hHdegree v hva hvb]; exact hd
    rcases dom v hva hvb hdG with h | h
    · exact Or.inl ((hHadj v a).mpr ⟨h, hne_s v a hva hvb⟩)
    · exact Or.inr ((hHadj v b).mpr ⟨h, hne_s v b hva hvb⟩)
  have himm' : ∀ T : Finset V, a ∉ T → b ∉ T → ¬ graph_is_d_cut H 2 T := by
    intro T ha hb hcut
    apply imm
    obtain ⟨hneT, hcoT, houtT, hinT⟩ := hcut
    refine ⟨T, hneT, hcoT, ?_, ?_⟩
    · intro u hu
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      have hub : u ≠ b := fun h => hb (h ▸ hu)
      rw [← hHneigh u hua hub]
      exact houtT u hu
    · intro v hv
      rw [← hHinter T ha hb v]
      exact hinT v hv
  have hsmall : 7 * H.edgeFinset.card < 15 * (Fintype.card V - 2) + 8 := by
    have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(a,b), hmemG⟩
    omega
  obtain ⟨T, hTa, hTb, hcutT, hcheapA, hcheapB⟩ :=
    split (G := H) (a := a) (b := b) hab hnotadj order hdeg' hdom' himm' hsmall
  obtain ⟨_, _, houtT, hinT⟩ := hcutT
  refine imm ⟨T, ⟨a, hTa⟩, ⟨b, by simp [hTb]⟩, ?_, ?_⟩
  · intro u hu
    by_cases hua : u = a
    · have huaT : a ∈ T := hua ▸ hu
      rw [hua]
      have hsub : G.neighborFinset a \ T ⊆ (H.neighborFinset a \ T) ∪ {b} := by
        intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨hadj, hwT⟩ := hw
        rw [Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
          Finset.mem_singleton]
        by_cases hwb : w = b
        · exact Or.inr hwb
        · exact Or.inl ⟨(hHadj a w).mpr ⟨hadj, hne_s' a w (fun h1 => hwT (h1 ▸ huaT)) hwb⟩, hwT⟩
      calc (G.neighborFinset a \ T).card
          ≤ ((H.neighborFinset a \ T) ∪ {b}).card := Finset.card_le_card hsub
        _ ≤ (H.neighborFinset a \ T).card + ({b} : Finset V).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_right hcheapA 1
        _ = 2 := rfl
    · have hub : u ≠ b := fun h => hTb (h ▸ hu)
      rw [← hHneigh u hua hub]
      exact houtT u hu
  · intro v hv
    have hvT : v ∉ T := by simpa using hv
    by_cases hvb : v = b
    · rw [hvb]
      have hsub : G.neighborFinset b ∩ T ⊆ (H.neighborFinset b ∩ T) ∪ {a} := by
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨hadj, hwT⟩ := hw
        rw [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_singleton]
        by_cases hwa : w = a
        · exact Or.inr hwa
        · exact Or.inl ⟨(hHadj b w).mpr
            ⟨hadj, hne_s' b w hwa (fun h1 => (G.ne_of_adj hadj) h1.symm)⟩, hwT⟩
      calc (G.neighborFinset b ∩ T).card
          ≤ ((H.neighborFinset b ∩ T) ∪ {a}).card := Finset.card_le_card hsub
        _ ≤ (H.neighborFinset b ∩ T).card + ({a} : Finset V).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_right hcheapB 1
        _ = 2 := rfl
    · have hva : v ≠ a := fun h => hvT (h ▸ hTa)
      rw [← hHneigh v hva hvb]
      exact hinT v hv

theorem charge_of_split {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (ord : 5≤Fintype.card V) (a b : V) (edge : G.Adj a b)
    (dom : dominated G a b)
    (core : ∀(K : SimpleGraph V) (u w : V),u≠w → ¬K.Adj u w → dominated K u w → locked K u w → cheap K → splitRoot K u w) :
    15*(Fintype.card V-1)≤7*G.edgeFinset.card := by
  apply for_order _ G imm ord a b edge dom
  intro K u w diff bare _ _ reach lock cheap
  obtain ⟨T,red,blue,cut,lc,rc⟩ := core K u w diff bare reach lock cheap
  have la : ImmuneMixed2092.opp (K.neighborFinset u) (T:Set V) u=K.neighborFinset u \ T := by
    ext j; simp [ImmuneMixed2092.opp,red]
  have rb : ImmuneMixed2092.opp (K.neighborFinset w) (T:Set V) w=K.neighborFinset w ∩ T := by
    ext j; simp [ImmuneMixed2092.opp,blue]
  exact ⟨T,red,blue,cut,by simpa only [cross,la] using lc,by simpa only [cross,rb] using rc⟩

theorem one_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (ord : 5≤Fintype.card V) (a b : V) (edge : G.Adj a b)
    (dom : dominated G a b) (res : Fintype.card V%7=1) : 15*(Fintype.card V-1)≤7*G.edgeFinset.card :=
  charge_of_split G imm ord a b edge dom (fun K u w => one_split K u w res)
end RootModulo2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootModulo2092
open ImmuneMixed2092 RootPeel2092 RootFinite2092
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem small_charge (G : SimpleGraph V) (imm : graph_is_d_immune G 2)
    (low : 5≤Fintype.card V) (high : Fintype.card V≤8) : 15*(Fintype.card V-1)≤7*G.edgeFinset.card := by
  classical
  have c := two_immune_edge_bound_from_number_of_cubic_vertices G imm low
  have summed := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (f:=fun _ => 4)
    (g:=fun i => G.degree i+(if G.degree i=3 then 1 else 0)) (by
      intro i _; have m := two_immune_min_degree_ge_three G imm (by omega) i
      split <;> omega)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,
    Finset.sum_boole,G.sum_degrees_eq_twice_card_edges] at summed
  have cases' : Fintype.card V=5 ∨ Fintype.card V=6 ∨ Fintype.card V=7 ∨ Fintype.card V=8 := by omega
  rcases cases' with h|h|h|h <;> rw [h] at c summed ⊢ <;> omega

theorem augmented_cut {G : SimpleGraph V} (a b : V) (ab : a≠b) (bare : ¬G.Adj a b) (lock : locked G a b)
    (notImm : ¬graph_is_d_immune (G⊔SimpleGraph.edge a b) 2) : splitRoot G a b := by
  classical
  let K := G⊔SimpleGraph.edge a b
  letI : DecidableRel K.Adj := fun _ _ => Classical.propDecidable _
  obtain ⟨U,cut⟩ := Classical.not_not.mp notImm
  change graph_is_d_cut K 2 U at cut
  obtain ⟨T,blue,cut⟩ : ∃T : Finset V,b∉T ∧ graph_is_d_cut K 2 T := by
    by_cases hb : b∈U
    · exact ⟨Uᶜ,by simp [hb],two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed_cut_compl_imp K 2 cut⟩
    · exact ⟨U,hb,cut⟩
  obtain ⟨redSide,blueSide,budget⟩ := (cut_cross K T).mp cut
  have sub (v) : opp (G.neighborFinset v) (T:Set V) v ⊆ opp (K.neighborFinset v) (T:Set V) v := by
    intro j m; obtain ⟨jn,op⟩ := (mem_opp ..).mp m
    exact (mem_opp ..).mpr ⟨(K.mem_neighborFinset ..).mpr (show G.Adj v j ∨ _ from Or.inl ((G.mem_neighborFinset ..).mp jn)),op⟩
  have orig := (cut_cross G T).mpr ⟨redSide,blueSide,fun v => (Finset.card_le_card (sub v)).trans (budget v)⟩
  have red : a∈T := by by_contra out; exact lock T out blue orig
  have gain (v w : V) (edge : K.Adj v w) (missing : ¬G.Adj v w) (diff : ¬(w∈T ↔ v∈T)) :
      cross G T v<cross K T v := by
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (sub v)).mpr
    exact ⟨w,(mem_opp ..).mpr ⟨(K.mem_neighborFinset ..).mpr edge,diff⟩,
      fun m => missing ((G.mem_neighborFinset ..).mp ((mem_opp ..).mp m).1)⟩
  have joined : K.Adj a b := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ab⟩)
  have ra := gain a b joined bare (fun op => blue (op.mpr red))
  have rb := gain b a joined.symm (fun e => bare e.symm) (fun op => blue (op.mp red))
  exact ⟨T,red,blue,orig,by have := budget a; omega,by have := budget b; omega⟩

theorem count_joined (G K : SimpleGraph V) (a b : V) (step : K=G⊔SimpleGraph.edge a b)
    (bare : ¬G.Adj a b) (ab : a≠b) : K.edgeFinset.card=G.edgeFinset.card+1 := by
    have eq : K.edgeFinset=G.edgeFinset.cons s(a,b) (by simpa using bare) := by
      apply Finset.ext; intro x
      rw [Finset.mem_cons,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeFinset]
      rw [step]
      rw [SimpleGraph.edgeSet_sup,SimpleGraph.edgeSet_edge_of_ne ab]
      simp [or_comm]
    rw [eq,Finset.card_cons]

theorem small_split (G : SimpleGraph V) (a b : V) (low : 5≤Fintype.card V) (high : Fintype.card V≤8)
    (ab : a≠b) (bare : ¬G.Adj a b) (lock : locked G a b) (cost : cheap G) : splitRoot G a b := by
  apply augmented_cut a b ab bare lock
  intro imm
  let K := G⊔SimpleGraph.edge a b
  letI : DecidableRel K.Adj := fun _ _ => Classical.propDecidable _
  have h := small_charge K imm low high
  have edges := count_joined G K a b rfl bare ab
  rw [edges] at h
  change 7*G.edgeFinset.card<15*(Fintype.card V-2)+8 at cost
  omega

theorem zero_split (G : SimpleGraph V) (a b : V) (res : Fintype.card V%7=0) (ab : a≠b)
    (bare : ¬G.Adj a b) (dom : dominated G a b) (lock : locked G a b) (cost : cheap G) : splitRoot G a b := by
  apply by_residue 0 _ (Fintype.card V) res G a b rfl ab bare dom lock cost
  intro W _ _ K u w residue small _ ne non _ pinned price
  have eq : Fintype.card W=7 := by
    simp only [orders,Finset.mem_insert,Finset.mem_singleton] at small
    omega
  exact small_split K u w (by omega) (by omega) ne non pinned price

theorem two_residues_bound {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (imm : graph_is_d_immune G 2) (ord : 5≤Fintype.card W) (a b : W) (adj : G.Adj a b)
    (dom : dominated G a b) (res : Fintype.card W%7≤1) : 15*(Fintype.card W-1)≤7*G.edgeFinset.card := by
  apply charge_of_split G imm ord a b adj dom
  intro K u w; rcases (show Fintype.card W%7=0 ∨ Fintype.card W%7=1 by omega) with h|h
  · exact zero_split K u w h
  · exact one_split K u w h
end RootModulo2092
end
namespace RootLinear2092
open RootCount2092 Finset
abbrev Weights := List (ℕ × ℤ)
def target (s : System) (w : Weights) : ℤ :=
  (w.map fun t => t.2 * ((row s t.1).target : ℤ)).sum
def coefficient (s : System) (w : Weights) (j : ℕ) : ℤ :=
  (w.map fun t => t.2 * ((row s t.1).terms.count j : ℤ)).sum
def ceiling (s : System) (w : Weights) : ℤ :=
  ∑ j∈Finset.range s.hi.size, max 0 (coefficient s w j) * (upper s j : ℤ)
theorem outside (s : System) (x : ℕ→ℕ) (ok : fits s x) {j : ℕ} (h : ¬j<s.hi.size) : x j=0 := by
  have le := (ok.1 j).2
  simpa [upper,Array.getElem?_eq_none (Nat.le_of_not_gt h)] using le
theorem sum_counts (s : System) (x : ℕ→ℕ) (ok : fits s x) (ls : List ℕ) :
    ((ls.map x).sum : ℤ)=∑j∈Finset.range s.hi.size, (ls.count j : ℤ)*(x j : ℤ) := by
  induction ls with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    simp_rw [List.count_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    have single : (∑j∈Finset.range s.hi.size, ((if i==j then 1 else 0 : ℕ) : ℤ) * x j)=(x i : ℤ) := by
      simp only [beq_iff_eq]
      simp_rw [apply_ite ((↑) : ℕ→ℤ),Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
      by_cases h : i<s.hi.size
      · simp [h]
      · simp [h,outside s x ok h]
    linear_combination -single

theorem weighted (s : System) (x : ℕ→ℕ) (ok : fits s x) (w : Weights) :
    target s w=∑j∈Finset.range s.hi.size, coefficient s w j * (x j : ℤ) := by
  induction w with
  | nil => simp [target,coefficient]
  | cons a l ih =>
    change a.2*(row s a.1).target+target s l=_
    have eq := sum_counts s x ok (row s a.1).terms
    rw [ok.2 a.1] at eq
    rw [eq,Finset.mul_sum,ih,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    change _=(a.2*((row s a.1).terms.count i : ℕ)+coefficient s l i)*x i
    ring

inductive Proof where
  | short (i : ℕ)
  | bound (w : Weights)
  | modulo (p : ℤ) (w : Weights)
deriving Repr

def check (s : System) : Proof → Bool
  | .short i => decide (((row s i).terms.map (upper s)).sum < (row s i).target)
  | .bound w => decide (ceiling s w < target s w)
  | .modulo p w => (List.range s.hi.size).all (fun j => coefficient s w j % p == 0) &&
      !(target s w % p == 0)

theorem impossible (s : System) (cert : Proof) (pass : check s cert=true)
    (x : ℕ→ℕ) (ok : fits s x) : False := by
  cases cert with
  | short i =>
    have bad := of_decide_eq_true pass
    have lim (ls : List ℕ) : (ls.map x).sum≤(ls.map (upper s)).sum := by
      induction ls with
      | nil => simp
      | cons j l ih => exact Nat.add_le_add (ok.1 j).2 ih
    have h := lim (row s i).terms
    rw [ok.2] at h
    exact (Nat.not_lt_of_ge h) bad
  | bound w =>
    have bad := of_decide_eq_true pass
    refine (not_lt_of_ge ?_) bad
    rw [weighted s x ok w]
    apply Finset.sum_le_sum; intro j _
    calc coefficient s w j * (x j : ℤ) ≤ max 0 (coefficient s w j) * (x j : ℤ) :=
           mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
         _ ≤ max 0 (coefficient s w j) * (upper s j : ℤ) :=
           mul_le_mul_of_nonneg_left (by exact_mod_cast (ok.1 j).2) (le_max_left _ _)
  | modulo p w =>
    obtain ⟨good,bad⟩ := Bool.and_eq_true_iff.mp pass
    have rem : target s w % p ≠ 0 := by simpa using bad
    apply rem; apply Int.emod_eq_zero_of_dvd
    rw [weighted s x ok w]
    apply Finset.dvd_sum; intro j mem
    have d := List.all_eq_true.mp good j (List.mem_range.mpr (Finset.mem_range.mp mem))
    exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (by simpa using d)) _
end RootLinear2092
namespace RootAtlas2092
open RootCount2092 RootBox2092 RootGrid2092
theorem of_linear (c : Cell) (cert : RootLinear2092.Proof)
    (pass : RootLinear2092.check (system c.edges c.shared #[]) cert=true) : Settled c := by
  refine ⟨#[],by simp,fun x h => False.elim ?_⟩
  exact RootLinear2092.impossible _ cert pass x h

end RootAtlas2092
namespace RootEquality2092
open RootData2092 RootAtlas2092 RootEnum2092

def raw (i : ℕ) := 6*fieldIndex Row.size i+2*fieldIndex Row.allLeaves i+fieldIndex Row.seen i
def gap (i : ℕ) := (11*costIndex i-raw i)/7
def extreme := [0,3,10]
def rowTest (i : ℕ) : Bool :=
  decide (raw i+7*gap i=11*costIndex i ∧ fieldIndex Row.seen i ≤ fieldIndex Row.allLeaves i ∧ (gap i=0 ↔ i∈extreme))
theorem rowsChecked : (List.range table.length).all rowTest=true := by decide +kernel
theorem rowFacts (i : ℕ) (h : i<table.length) :
    raw i+7*gap i=11*costIndex i ∧ fieldIndex Row.seen i ≤ fieldIndex Row.allLeaves i ∧ (gap i=0 ↔ i∈extreme) :=
  of_decide_eq_true (List.all_eq_true.mp rowsChecked i (List.mem_range.mpr h))

theorem bagFacts {cs : List ℕ} {f a b : ℕ} (h : cs∈bags f a b) :
    (cs.map costIndex).sum ≤ b ∧ ∀i∈cs,i<table.length := by
  induction f generalizing cs a b with
  | zero => have emp : cs=[] := by simpa [bags] using h
            simp [emp]
  | succ f ih =>
    rcases List.mem_cons.mp h with rfl|child
    · simp
    obtain ⟨i,legal,t⟩ := List.mem_flatMap.mp child
    obtain ⟨suffix,hs,rfl⟩ := List.mem_map.mp t
    obtain ⟨size,afford⟩ := List.mem_filter.mp legal
    have sz := List.mem_range.mp size
    have budget := (of_decide_eq_true afford).2
    obtain ⟨slim,ok⟩ := ih hs
    constructor
    · simp only [List.map_cons,List.sum_cons]; omega
    · intro j m; rcases List.mem_cons.mp m with rfl|q
      · exact sz
      · exact ok j q

theorem totals (cs : List ℕ) (ok : ∀i∈cs,i<table.length) :
    6*sumField cs Row.size+2*sumField cs Row.allLeaves+sumField cs Row.seen+7*(cs.map gap).sum=
        11*sumField cs Row.cost ∧ sumField cs Row.seen ≤ sumField cs Row.allLeaves := by
  induction cs with
  | nil => simp [sumField]
  | cons i ls ih =>
    obtain ⟨a,b⟩ := ih (fun j h => ok j (List.mem_cons_of_mem _ h))
    obtain ⟨w,v,_⟩ := rowFacts i (ok i (by simp))
    change 6*fieldIndex Row.size i+2*fieldIndex Row.allLeaves i+fieldIndex Row.seen i+7*gap i=11*fieldIndex Row.cost i at w
    simp only [sumField,List.map_cons,List.sum_cons] at *; omega

theorem zero_of_extreme (n p g z : ℕ) (which : n=13 ∨ n=24) (bound : p ≤ 7)
    (id : 6*(n-2)+7*g+63*z=22*p) : z=0 ∧ g=0 := by
  rcases which with rfl|rfl <;> interval_cases p <;> omega

theorem restricted {cs : List ℕ} {z n : ℕ} (target : n=13 ∨ n=24) (cap : z ≤ 2)
    (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z n) :
    z=0 ∧ ∀i∈cs,i∈extreme := by
  obtain ⟨spent,range⟩ := bagFacts bag
  change sumField cs Row.cost ≤ 14-6*z at spent
  obtain ⟨sum,seen⟩ := totals cs range
  obtain ⟨even,_,sz,div2,div3,ord⟩ := adm
  have tally : 6*(n-2)=6*sumField cs Row.size+2*sumField cs Row.allLeaves+sumField cs Row.seen+3*z := by omega
  let p := (sumField cs Row.cost+6*z)/2
  have pc : 2*p=sumField cs Row.cost+6*z := by dsimp [p]; omega
  have boundP : p ≤ 7 := by omega
  have ident : 6*(n-2)+7*(cs.map gap).sum+63*z=22*p := by omega
  have zero := zero_of_extreme n p (cs.map gap).sum z target boundP ident
  refine ⟨zero.1,fun i mem => (rowFacts i (range i mem)).2.2.mp ?_⟩
  have bound : gap i ≤ (cs.map gap).sum := List.single_le_sum (fun _ _ => Nat.zero_le _) (gap i) (List.mem_map.mpr ⟨i,mem,rfl⟩)
  omega

def limited : ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_ => [[]]
  | f+1,start,budget => [] :: (extreme.filter (fun i => decide (start ≤ i ∧ costIndex i ≤ budget))).flatMap
      (fun i => (limited f i (budget-costIndex i)).map (i::·))

theorem in_limited {cs : List ℕ} {f a b : ℕ} (mem : cs∈bags f a b) (good : ∀i∈cs,i∈extreme) :
    cs∈limited f a b := by
  induction f generalizing cs a b with
  | zero => simpa only [bags,limited] using mem
  | succ f ih =>
    rcases List.mem_cons.mp mem with rfl|child
    · simp [limited]
    obtain ⟨i,legal,ys⟩ := List.mem_flatMap.mp child
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp ys
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨good i (by simp),(List.mem_filter.mp legal).2⟩,
      List.mem_map.mpr ⟨l,ih inside (fun j m => good j (List.mem_cons_of_mem _ m)),rfl⟩⟩)

def profiles (n : ℕ) := (limited 14 0 14).filter (fun cs => allowed cs 0 && orderOf cs 0==n)

theorem in_profiles {cs : List ℕ} {z n : ℕ} (target : n=13 ∨ n=24) (cap : z ≤ 2)
    (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z n) : z=0 ∧ cs∈profiles n := by
  obtain ⟨rfl,only⟩ := restricted target cap bag adm
  have ord : n∈RootFinite2092.orders := by rcases target with rfl|rfl <;> decide
  refine ⟨rfl,List.mem_filter.mpr ⟨in_limited (by simpa using bag) only,Bool.and_eq_true_iff.mpr ⟨allowed_of adm ord,?_⟩⟩⟩
  exact beq_iff_eq.mpr adm.2.2.2.2.2.symm
end RootEquality2092
open Finset
open scoped Classical
noncomputable section
namespace RootEqualCases2092
open RootModulo2092 RootFinite2092 RootPeel2092 RootModel2092 RootData2092 RootLayout2092 Domination2092 RootHost2092
open RootLabel2092 RootChildren2092 RootFibers2092 RootAtlas2092 RootEnum2092 RootGrid2092 RootBox2092

def ProfileOK (cs : List ℕ) (z : ℕ) := ∀s : Data cs,Valid s z → Good s
theorem unique_direct (cs : List ℕ) (z : ℕ) (p : List ℕ)
    (unique : walk cs cs.length []=[p]) (settled : Settled ⟨cs,z,p⟩) : ProfileOK cs z := by
  intro s ok
  have inGraph := words_in_walk s ok
  rw [unique,List.mem_singleton] at inGraph
  have eq : s.links=(⟨cs,z,p⟩:Cell).edges := by
    funext i j
    have h := (prefix_row s ok cs.length i j i.isLt).symm
    have len : cs.length=(words s).length := by simp [words]
    rw [show List.take cs.length (words s)=words s by rw [len,List.take_length],inGraph] at h
    exact h
  obtain ⟨bs,verified,cov⟩ := settled
  apply RootFlip2092.of_oriented s ok
  intro u e v orient
  apply good_of_cover u v orient bs
  · rw [e,eq]; exact verified
  · rw [e,eq]; exact cov
theorem bare_from_cases {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) (l r : W)
    (none : ¬attachment F l r) (lr : l≠r) (non : ¬F.Adj l r) (dom : dominated F l r)
    (lock : locked F l r) (price : cheap F)
    (cases : ∀cs z,z≤2 → cs∈bags 14 0 (14-6*z) → admitted cs z (Fintype.card W) → ProfileOK cs z) : splitRoot F l r := by
  let K := host F l r; let S := frame l r; let z := repeated K S
  have immune := no_cut F lr lock
  have sz : S.card=5 := frame_size lr
  have hn := Finset.card_le_univ S
  have sub : S⊆(cubes K)ᶜ := by
    intro v m; apply Finset.mem_compl.mpr; intro vc
    have a := core_high F lr m; have b := mem_cubes.mp vc
    change 4≤K.degree v at a; change K.degree v=3 at b; omega
  obtain ⟨f,cs,bag,cap,num,tally,owner⟩ := profile_in_finite_search F lr non dom lock price none
  obtain ⟨lab,lay⟩ := layout K immune (by omega) S sub cs f owner (bag_range bag) tally
  have v := read_model F l r lr immune lab lay
  have q := cases cs z cap bag num _ v
  obtain ⟨T,blue,cut,loads⟩ := source_cut F l r lr non immune lab lay q
  have red : l∈T := by by_contra h; exact lock T h blue cut
  obtain ⟨a,b⟩ := loads red
  have la : ImmuneMixed2092.opp (F.neighborFinset l) (T:Set W) l=F.neighborFinset l \ T := by
    ext j; simp [ImmuneMixed2092.opp,red]
  have rb : ImmuneMixed2092.opp (F.neighborFinset r) (T:Set W) r=F.neighborFinset r ∩ T := by
    ext j; simp [ImmuneMixed2092.opp,blue]
  exact ⟨T,red,blue,cut,by simpa only [RootPeel2092.cross,la] using a,by simpa only [RootPeel2092.cross,rb] using b⟩

end RootEqualCases2092
end
open RootEqualCases2092 RootAtlas2092 RootCount2092 RootGrid2092 RootBox2092 RootEquality2092 RootData2092 RootModel2092
set_option maxHeartbeats 16000000
set_option maxRecDepth 65000
deriving instance DecidableEq for RootCount2092.Equation
deriving instance DecidableEq for RootCount2092.Limit
deriving instance DecidableEq for RootCount2092.System

namespace RootEqual13P0
def cs : List ℕ := [0,0,0,0,0,0]
def mat : List ℕ := [2,0,8,0,32,0]
def cell : Cell := ⟨cs,0,mat⟩
def sys : System := ⟨#[0,0,0,0,0,0,1,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[⟨[0,3],1⟩,⟨[],1⟩,⟨[0,3],1⟩,⟨[],1⟩,⟨[1,4],1⟩,⟨[],1⟩,⟨[1,4],1⟩,⟨[],1⟩,⟨[2,5],1⟩,⟨[],1⟩,⟨[2,5],1⟩,⟨[],1⟩,⟨[],0⟩],#[]⟩
theorem doneCell : Settled cell := by
  apply RootAtlas2092.of_linear cell (.short 1)
  have eq : system cell.edges cell.shared #[]=sys := by decide +kernel
  rw [eq]; decide +kernel
theorem doneProfile : ProfileOK cs 0 := unique_direct cs 0 mat (by decide +kernel) doneCell
end RootEqual13P0

namespace RootEqual13P1
def cs : List ℕ := [0,0,0,0,3]
def mat : List ℕ := [2,0,8,0,0]
def cell : Cell := ⟨cs,0,mat⟩
def sys : System := ⟨#[0,0,0,0,0,0,1,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[⟨[0,2],1⟩,⟨[4],1⟩,⟨[0,2],1⟩,⟨[4],1⟩,⟨[1,3],1⟩,⟨[5],1⟩,⟨[1,3],1⟩,⟨[5],1⟩,⟨[],0⟩,⟨[4,5],3⟩,⟨[],0⟩,⟨[],2⟩,⟨[],0⟩],#[]⟩
theorem doneCell : Settled cell := by
  apply RootAtlas2092.of_linear cell (.short 9)
  have eq : system cell.edges cell.shared #[]=sys := by decide +kernel
  rw [eq]; decide +kernel
theorem doneProfile : ProfileOK cs 0 := unique_direct cs 0 mat (by decide +kernel) doneCell
end RootEqual13P1

namespace RootEqual13P2
def cs : List ℕ := [0,0,3,3]
def mat : List ℕ := [2,0,0,0]
def cell : Cell := ⟨cs,0,mat⟩
def sys : System := ⟨#[0,0,0,0,0,0,1,0,0,0,0,0],#[1,1,1,1,2,2,1,1,1,1,1,1],#[⟨[0,1],1⟩,⟨[2,3],1⟩,⟨[0,1],1⟩,⟨[2,3],1⟩,⟨[],0⟩,⟨[2,4,5],3⟩,⟨[],0⟩,⟨[3,4,5],3⟩,⟨[],0⟩,⟨[4],2⟩,⟨[],0⟩,⟨[5],2⟩,⟨[],0⟩],#[]⟩
theorem doneCell : Settled cell := by
  apply RootAtlas2092.of_linear cell (.modulo 2 [(1,1),(5,1),(7,1)])
  have eq : system cell.edges cell.shared #[]=sys := by decide +kernel
  rw [eq]; decide +kernel
theorem doneProfile : ProfileOK cs 0 := unique_direct cs 0 mat (by decide +kernel) doneCell
end RootEqual13P2

namespace RootEqual13P3
def cs : List ℕ := [0,0,10]
def mat : List ℕ := [2,0,0]
def cell : Cell := ⟨cs,0,mat⟩
def cuts : Array Box := #[⟨12,#[1,1,1,4],#[0,1,1,0],#[2,3,3,3,3]⟩]
theorem doneCell : Settled cell := by
  refine ⟨cuts,by decide +kernel,?_⟩
  let sys := system cell.edges 0 (cuts.map (limits cell.edges))
  change ∀x,fits sys x → covered sys x
  intro x ok
  have lo : lower sys 4=1 := by decide +kernel
  have bound := (ok.1 4).1
  rw [lo] at bound
  have boxMem : ([⟨4,1,true⟩] : List Limit)∈sys.boxes := by decide +kernel
  refine ⟨_,boxMem,?_⟩
  intro limit h; rw [List.mem_singleton] at h; subst limit
  exact bound
theorem doneProfile : ProfileOK cs 0 := unique_direct cs 0 mat (by decide +kernel) doneCell
end RootEqual13P3

namespace RootEqual13P4
def cs : List ℕ := [3,3,3]
def mat : List ℕ := [0,0,0]
def cell : Cell := ⟨cs,0,mat⟩
def sys : System := ⟨#[0,0,0,0,0,0,0,1,0,0,0,0,0],#[3,2,2,2,2,2,2,1,1,1,1,1,1],#[⟨[],0⟩,⟨[0,1,2,3,4],3⟩,⟨[],0⟩,⟨[0,1,2,5,6],3⟩,⟨[],0⟩,⟨[0,3,4,5,6],3⟩,⟨[],0⟩,⟨[1,3],2⟩,⟨[],0⟩,⟨[2,5],2⟩,⟨[],0⟩,⟨[4,6],2⟩,⟨[],0⟩],#[]⟩
theorem doneCell : Settled cell := by
  apply RootAtlas2092.of_linear cell (.bound [(0,-2),(1,-1),(2,-2),(3,-1),(4,-2),(5,-1),(6,-2),(7,2),(8,-2),(9,2),(10,-2),(11,2),(12,-2)])
  have eq : system cell.edges cell.shared #[]=sys := by decide +kernel
  rw [eq]; decide +kernel
theorem doneProfile : ProfileOK cs 0 := unique_direct cs 0 mat (by decide +kernel) doneCell
end RootEqual13P4

namespace RootEqual13P5
def cs : List ℕ := [3,10]
def mat : List ℕ := [0,0]
def cell : Cell := ⟨cs,0,mat⟩
def sys : System := ⟨#[0,0,0,0,1,0,0,0,0],#[2,3,3,4,1,1,1,1,1],#[⟨[],0⟩,⟨[0,1,2],3⟩,⟨[],0⟩,⟨[0,1,2,3],5⟩,⟨[],0⟩,⟨[0],2⟩,⟨[],0⟩,⟨[1,3],4⟩,⟨[],0⟩,⟨[2,3],4⟩,⟨[],0⟩],#[]⟩
theorem doneCell : Settled cell := by
  apply RootAtlas2092.of_linear cell (.modulo 2 [(1,1),(5,1),(7,1),(9,1)])
  have eq : system cell.edges cell.shared #[]=sys := by decide +kernel
  rw [eq]; decide +kernel
theorem doneProfile : ProfileOK cs 0 := unique_direct cs 0 mat (by decide +kernel) doneCell
end RootEqual13P5
namespace RootEqualCases2092
theorem order13 (cs : List ℕ) (z : ℕ) (cap : z≤2) (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z 13) : ProfileOK cs z := by
  obtain ⟨rfl,inside⟩ := in_profiles (by omega) cap bag adm
  have listed : profiles 13=[[0,0,0,0,0,0],[0,0,0,0,3],[0,0,3,3],[0,0,10],[3,3,3],[3,10]] := by decide +kernel
  rw [listed] at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootEqual13P0.doneProfile
  · exact RootEqual13P1.doneProfile
  · exact RootEqual13P2.doneProfile
  · exact RootEqual13P3.doneProfile
  · exact RootEqual13P4.doneProfile
  · exact RootEqual13P5.doneProfile
end RootEqualCases2092
open Finset
open scoped Classical
noncomputable section
namespace RootModulo2092
open RootFinite2092 RootPeel2092 RootEqualCases2092
theorem six_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V)
    (res : Fintype.card V%7=6) (ab : a≠b) (bare : ¬G.Adj a b) (dom : dominated G a b)
    (lock : locked G a b) (cost : cheap G) : splitRoot G a b := by
  apply by_residue 6 _ (Fintype.card V) res G a b rfl ab bare dom lock cost
  intro W _ _ K u w residue small none ne non reach pinned price
  have base : Fintype.card W=6 ∨ Fintype.card W=13 := by
    simp only [orders,Finset.mem_insert,Finset.mem_singleton] at small
    omega
  rcases base with h|h
  · exact small_split K u w (by omega) (by omega) ne non pinned price
  · apply bare_from_cases K u w none ne non reach pinned price
    intro cs z cap bag adm
    rw [h] at adm
    exact order13 cs z cap bag adm

theorem three_residues_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (ord : 5≤Fintype.card V) (a b : V) (edge : G.Adj a b)
    (dom : dominated G a b) (res : Fintype.card V%7≤1 ∨ Fintype.card V%7=6) :
    15*(Fintype.card V-1)≤7*G.edgeFinset.card := by
  rcases res with first|last
  · exact two_residues_bound G imm ord a b edge dom first
  · exact charge_of_split G imm ord a b edge dom (fun K u w => six_split K u w last)
end RootModulo2092
end

open scoped Classical in
theorem two_immune_adjacent_dominating_pair_sharp_bound_in_three_residue_classes {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (immune : graph_is_d_immune G 2) (order : 5 ≤ Fintype.card V) (a b : V) (edge : G.Adj a b)
    (dominate : ∀ v, v ≠ a → v ≠ b → G.degree v ≠ 3 → G.Adj v a ∨ G.Adj v b)
    (residue : Fintype.card V % 7 ≤ 1 ∨ Fintype.card V % 7 = 6) : 15 * (Fintype.card V - 1) ≤ 7 * G.edgeFinset.card := by exact RootModulo2092.three_residues_bound G immune order a b edge dominate residue
