import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneAdjacentDominatingPairSharpBoundInThreeResidueClasses
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheSixteenReducedOrders
import AFTD.Kb.Tcs.CheapTwoRootDominatedGraphReducesToSixteenOrdersOrExactAttachment
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.C

/-!
# two_immune_adjacent_dominating_pair_has_at_most_four_units_of_density_deficit

Topic: graphs   Node: b2b94d885e19

Provenance: original. Related work: Original partial result on the sharp extremal bound in Question 1 of arXiv:2611.26556, OP-2092.

For every 2-immune graph on n ≥ 5 vertices with adjacent vertices jointly dominating its noncubic exterior, seven times its edge count is at least 15(n−1)−4.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace RootPrice2092
open RootFinite2092 RootPeel2092
universe u

def price {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  7*G.edgeFinset.card<15*(Fintype.card V-2)+k

set_option maxHeartbeats 1500000 in
theorem peel (k : ℕ)
    (reduced : ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ (G : SimpleGraph W) (a b : W),
      ¬RootHost2092.attachment G a b → a≠b → ¬G.Adj a b → dominated G a b →
      locked G a b → price G k → splitRoot G a b)
    (n : ℕ) : ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ (G : SimpleGraph W) (a b : W),
      Fintype.card W=n → a≠b → ¬G.Adj a b → dominated G a b → locked G a b → price G k → splitRoot G a b := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ G a b nsize ab bare dom lock cost
    by_cases attach : RootHost2092.attachment G a b
    swap
    · exact reduced G a b attach ab bare dom lock cost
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
    have kc : price K k := by
      change 7*K.edgeFinset.card<15*(Fintype.card E-2)+k
      change 7*G.edgeFinset.card<15*(Fintype.card W-2)+k at cost
      omega
    obtain ⟨T,red,blue,cut,ac,bc⟩ := ih (Fintype.card E) (by omega) K a' b' rfl rootNe bare kd kl kc
    obtain ⟨T',agree,budget,ok⟩ := lift_cut G E p' border T cut
    exact ⟨T',(agree a').mpr red,fun hb => blue ((agree b').mp hb),ok,(budget a').trans ac,(budget b').trans bc⟩


theorem four_split {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (a b : W)
    (ab : a≠b) (bare : ¬G.Adj a b) (dom : dominated G a b) (lock : locked G a b) (cost : price G 4) :
    splitRoot G a b := by
  apply peel 4 _ (Fintype.card W) G a b rfl ab bare dom lock cost
  intro V _ _ K u w reduced diff non reach pinned small
  let n := Fintype.card V
  have lo : 2≤n := by
    have t := Finset.card_le_univ ({u,w}:Finset V)
    simpa [diff,n] using t
  have bound := (RootHost2092.rooted_gap K diff non reach pinned).resolve_right reduced
  change 48*(n-2)≤22*K.edgeFinset.card at bound
  change 7*K.edgeFinset.card<15*(n-2)+4 at small
  have high : n≤13 := by omega
  have cases' : n=2 ∨ n%7=0 ∨ n%7=6 := by interval_cases n <;> omega
  have c : cheap K := by change 7*K.edgeFinset.card<15*(n-2)+8; omega
  rcases cases' with h|h|h
  · apply RootModulo2092.augmented_cut u w diff non pinned
    intro immune
    apply immune
    refine ⟨{u},Finset.singleton_nonempty _,⟨w,?_⟩,?_,?_⟩
    · simp [Ne.symm diff]
    · intro x _; exact (Finset.card_le_univ _).trans (show Fintype.card V≤2 from h.le)
    · intro x _; exact (Finset.card_le_univ _).trans (show Fintype.card V≤2 from h.le)
  · exact RootModulo2092.zero_split K u w h diff non reach pinned c
  · exact RootModulo2092.six_split K u w h diff non reach pinned c

open scoped Classical in
theorem for_order {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (cap : k≤8)
    (split : ∀ (G : SimpleGraph V) (a b : V), a≠b → ¬G.Adj a b →
      5≤Fintype.card V → (∀ v, v≠a → v≠b → 3≤G.degree v) →
      (∀ v, v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b) →
      (∀ T : Finset V, a∉T → b∉T → ¬graph_is_d_cut G 2 T) →
      7*G.edgeFinset.card < 15*(Fintype.card V-2)+k →
      ∃ T : Finset V, a∈T ∧ b∉T ∧ graph_is_d_cut G 2 T ∧
        (G.neighborFinset a \ T).card ≤ 1 ∧ (G.neighborFinset b ∩ T).card ≤ 1)
    (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (order : 5≤Fintype.card V)
    (a b : V) (edge : G.Adj a b)
    (dom : ∀ v, v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card+(8-k) := by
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
  have hsmall : 7 * H.edgeFinset.card < 15 * (Fintype.card V - 2) + k := by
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
    (k : ℕ) (cap : k≤8) (imm : graph_is_d_immune G 2) (ord : 5≤Fintype.card V) (a b : V) (edge : G.Adj a b)
    (dom : dominated G a b)
    (core : ∀(K : SimpleGraph V) (u w : V),u≠w → ¬K.Adj u w → dominated K u w → locked K u w → price K k → splitRoot K u w) :
    15*(Fintype.card V-1)≤7*G.edgeFinset.card+(8-k) := by
  apply for_order k cap _ G imm ord a b edge dom
  intro K u w diff bare _ _ reach lock cheap
  obtain ⟨T,red,blue,cut,lc,rc⟩ := core K u w diff bare reach lock cheap
  have la : ImmuneMixed2092.opp (K.neighborFinset u) (T:Set V) u=K.neighborFinset u \ T := by
    ext j; simp [ImmuneMixed2092.opp,red]
  have rb : ImmuneMixed2092.opp (K.neighborFinset w) (T:Set V) w=K.neighborFinset w ∩ T := by
    ext j; simp [ImmuneMixed2092.opp,blue]
  exact ⟨T,red,blue,cut,by simpa only [cross,la] using lc,by simpa only [cross,rb] using rc⟩


theorem density {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (immune : graph_is_d_immune G 2) (order : 5≤Fintype.card W) (a b : W)
    (edge : G.Adj a b) (dom : dominated G a b) : 15*(Fintype.card W-1)≤7*G.edgeFinset.card+4 :=
  charge_of_split G 4 (by decide) immune order a b edge dom (fun K u w => four_split K u w)
end RootPrice2092
end

open scoped Classical in
theorem two_immune_adjacent_dominating_pair_has_at_most_four_units_of_density_deficit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (immune : graph_is_d_immune G 2) (order : 5 ≤ Fintype.card V) (a b : V) (edge : G.Adj a b)
    (dominate : ∀ v, v ≠ a → v ≠ b → G.degree v ≠ 3 → G.Adj v a ∨ G.Adj v b) : 15 * (Fintype.card V - 1) ≤ 7 * G.edgeFinset.card + 4 := by exact RootPrice2092.density G immune order a b edge dominate
