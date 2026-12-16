import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440EmptyStepSeparator
import AFTD.Kb.Tcs.Op3440PrivateCircuitReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440TwoFixedPathsSeventyFour
import AFTD.Kb.Tcs.Op3440TwoFixedPathsLinearIntersection
import AFTD.Kb.Tcs.Op3440ShortCyclesTwoVertexCut
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.M

/-!
# op3440_compressed_interval_budget

Topic: graphs   Node: cfee2f194493

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Clean links between tracks of complementary tours for op3440_detour_cummerbund_common_vertices.

Let P and Q be longest paths for their respective fixed ends in a finite k-connected graph. Suppose Q has at least twice k vertices, P is at least as long as Q, and every cycle has at most as many vertices as Q. Mark their common vertices, fewer than k, and take the successor orders on these marks. A step is occupied when it has private interior, treating the two tails together as the wrapping interval. Assume at least two occupied steps on Q. Suppose every simple path disjoint from Q whose ends are adjacent has length plus one at most d, including paths of one edge. Assume k < 480d + 3010 and (k−1)(d+4) ≤ 2L, where L counts the edges in Q. Then k is at most 128 times the larger occupied count.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Trace
open SimpleGraph SimpleGraph.Walk Finset Rect Linear Fans.Strong Cover
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b c e f g x y z w : V} {P : G.Walk a b} {R : G.Walk c e} {Q : G.Walk f g}
  {S D : Finset V} {i j d k n m : ℕ} {T : Set V} {u : V → V}

lemma labels (h : Long P) (t : Rim P S u) :
    ∃ U : Finset ℕ, U.card ≤ S.card - (blanks P S u).card + 1 ∧
      ∀ j x, Site P S j x → j ∈ U := by
  obtain ⟨U,hu,he⟩ := limits h.1 t
  refine ⟨U,hu,?_⟩
  intro j x h
  obtain ⟨l,hl,⟨hx,h1,h2⟩⟩ := he x h.mem h.out
  have hn : x ∉ marks P S x hx := fun h' => h.out (mem_inter.mp h').2
  rw [erase_eq_of_notMem hn,h.eq] at h1
  rw [h.eq] at h2
  exact le_antisymm h2 h1 ▸ hl

lemma sparse_centers (hs : Short G T d) (hp : P.IsPath)
    (U : Finset ℕ) (hu : ∀ j x, Site P S j x → j ∈ U)
    (ht : ∀ i v, Site P S i v → v ∈ T) :
    ∃ D : Finset V, D.card ≤ 2*U.card ∧ ∀ x y, Linear.Link P S T x y → ∃ z ∈ D, Near P d x z := by
  classical
  let E := univ.filter (fun e : V × V => Linear.Link P S T e.1 e.2)
  let u := fun e : V × V => label P S e.1
  let v := fun e : V × V => label P S e.2
  obtain ⟨K,hK,hc,hk⟩ := forest u v E U
    (fun e he => hu _ _ ((mem_filter.mp he).2 : Linear.Link P S T e.1 e.2).1)
    (fun e he => hu _ _ ((mem_filter.mp he).2 : Linear.Link P S T e.1 e.2).2.1)
  refine ⟨K.image Prod.fst ∪ K.image Prod.snd,?_,?_⟩
  · apply (card_union_le _ _).trans
    exact (add_le_add card_image_le card_image_le).trans (by omega)
  intro x y h
  by_contra! hn
  have hh : Agrees u v K (Access P S T x) := by
    intro e he
    have hl := (mem_filter.mp (hK he)).2
    exact ⟨pass_access hs hp ht h.1 hl (hn _ (mem_union_right _ (mem_image_of_mem _ he))),
      pass_access hs hp ht h.1 hl.rev (hn _ (mem_union_left _ (mem_image_of_mem _ he)))⟩
  have hx : Access P S T x (label P S x) :=
    (hk _ hh (x,y) (mem_filter.mpr ⟨mem_univ _,h⟩)).mpr h.access
  exact hx.1 rfl

lemma sparse_starts (P : G.Walk a b) (S : Finset V)
    (U : Finset ℕ) (hu : ∀ j x, Site P S j x → j ∈ U) :
    ∃ D : Finset V, D.card ≤ U.card ∧ ∀ i, ∀ x, Site P S i x →
      ∃ z ∈ D, Site P S i z ∧ pos P z ≤ pos P x ∧
        ∀ v, Site P S i v → pos P z ≤ pos P v := by
  classical
  have he : ∀ i, ∃ z, ∀ x, Site P S i x → Site P S i z ∧ pos P z ≤ pos P x := by
    intro i
    by_cases hn : ∃ x, Site P S i x
    · obtain ⟨x,hx⟩ := hn
      let F := univ.filter (Site P S i)
      obtain ⟨z,hz,hm⟩ := exists_min_image F (pos P)
        ⟨_,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      exact ⟨z,fun _ hv => ⟨(mem_filter.mp hz).2,hm _ (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩⟩
    exact ⟨a,fun _ hv => (hn ⟨_,hv⟩).elim⟩
  choose f hf using he
  refine ⟨U.image f,card_image_le,?_⟩
  intro i x hx
  exact ⟨_,mem_image_of_mem f (hu i x hx),(hf i x hx).1,
    (hf i x hx).2,fun _ hv => (hf i _ hv).2⟩

lemma sparse_block (h : Long P) (g : Long R) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (U : Finset ℕ) (hu : ∀ j x, Site R S j x → j ∈ U) (i : ℕ) : ∃ D : Finset V, D.card ≤ U.card ∧ Block P R S i D := by
  choose f hf using fun j => op3440_zone_pair_blocker h.1 h.2 g.1 g.2 (S := S)
    (fun v h1 h2 => (hs v).mpr ⟨h1,h2⟩) i j
  refine ⟨U.image f,card_image_le,?_⟩
  intro x hx y hy p hp hn
  have hn' : y ∉ S := fun he => hp.right hn ((hs _).mp he).1
  have hy' := label_site S hy hn'
  exact ⟨_,mem_image_of_mem f (hu _ _ hy'),hf _ x hx.in_zone y hy'.in_zone p hp hn⟩

lemma leave (hG : simple_graph_is_k_connected G k) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.support.toFinset.card) (hx : Site P S i x) (hb : Block P R S i D)
    (hSD : ∀ v ∈ S, v ∈ Gates {x} R → v ∈ D) (hd : D.card < k) (hxd : x ∉ D) :
    ∃ u, Site P S i u ∧ LinkedIn G {v | v ∉ R.support ∧ v ∉ D} x u ∧
        ∃ y, Linear.Link P S {v | v ∉ R.support} u y := by
  have hy : ∃ y ∈ R.support, y ∉ D := by
    by_contra! h
    exact hd.not_ge (hr.trans (card_le_card (fun v hv => h v (List.mem_toFinset.mp hv))))
  obtain ⟨y,hy,hyd⟩ := hy
  let B := {v | v ∈ R.support ∨ v ∈ P.support ∧ ¬ Site P S i v}
  have hn : ∀ v ∈ {v | Site P S i v}, v ∉ B := fun v hv h =>
    h.elim (fun h' => Site.out hv ((hs v).mpr ⟨Site.mem hv,h'⟩)) (fun h' => h'.2 hv)
  obtain ⟨u,hu,v,hv,hw,hn',p,hp,hq⟩ :=
    first_exit (D := D) (B := B) (A := {v | Site P S i v}) hx (y := y)
      (.inl hy) hn (within_cut hG hd _ hxd _ hyd)
  change Site P S i u at hu
  have hm : ∀ z ∈ p.support, z ∈ P.support → z = u ∨ z = v := by
    intro z hz hzp
    by_cases ha : Site P S i z
    · exact .inl ((hq _ hz).2.1 ha)
    · exact .inr ((hq _ hz).2.2 (.inr ⟨hzp,ha⟩))
  by_cases hvr : v ∈ R.support
  · have hvp : v ∉ P.support := by
      intro h
      apply (hq _ p.end_mem_support).1
      apply hSD v ((hs v).mpr ⟨h,hvr⟩)
      obtain ⟨f,hf⟩ := hw
      refine gate_iff.mpr ⟨hvr,x,f.append p,mem_singleton_self _,?_⟩
      intro z hz hz'
      rcases (mem_support_append_iff ..).mp hz with hh|hh
      · exact ((hf _ hh).1 (.inl hz')).elim
      exact (hq _ hh).2.2 (.inl hz')
    have hc : Clean P R p := ⟨hp,fun _ hz hw => (hm _ hz hw).resolve_right (fun e => hvp (e ▸ hw)),
      fun _ hz hw => (hq _ hz).2.2 (.inl hw)⟩
    obtain ⟨z,hz,hw⟩ := hb _ hu _ hvr p hc hn'
    exact ((hq _ hw).1 hz).elim
  obtain ⟨hvp,hvi⟩ := Or.resolve_left hv hvr
  have hvs : Site P S (label P S v) v := label_site S hvp (fun h => hvr ((hs v).mp h).2)
  obtain ⟨f,hf⟩ := hw
  refine ⟨u,hu,⟨f,fun _ hz => ⟨fun h => (hf _ hz).1 (.inl h),(hf _ hz).2⟩⟩,
    v,label_site S hu.mem hu.out,hvs,?_,p,?_⟩
  · rw [label_eq hu]
    exact fun h => hvi (h.symm ▸ hvs)
  · intro z hz
    exact ⟨fun h => hvr ((hq _ hz).2.2 (.inl h) ▸ h),hm _ hz⟩

end OP3440.Trace

namespace OP3440.Trace
open SimpleGraph SimpleGraph.Walk Finset Rect Linear Fans.Strong Cover
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b c e f g x y z w : V} {P : G.Walk a b} {R : G.Walk c e} {Q : G.Walk f g}
  {S D : Finset V} {i j d k n m : ℕ} {T : Set V} {u : V → V}

lemma narrow_window (hG : simple_graph_is_k_connected G k) (h : Long P) (r : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.support.toFinset.card) (hk : 2*S.card + 2*(m+4) < 2*k + (blanks R S u).card)
    (t : Rim R S u) (hm : ∀ a, ∀ q : G.Walk a a, q.IsCycle → q.length ≤ R.length+1)
    (U : Finset ℕ) (hu' : ∀ j x, Site R S j x → j ∈ U) (hU : U.card ≤ m)
    (hd : Short G {v | v ∉ R.support} d) (hc : Chart P S i Q)
    (hn : n + (m+5) ≤ Q.length) :
    ∃ u ∈ Q.support, n ≤ pos Q u+8*d ∧ pos Q u ≤ n + (m+5)+8*d ∧
        ∃ y, Linear.Link P S {v | v ∉ R.support} u y := by
  have ht : ∀ v ∈ Q.support, v ∈ {v | v ∉ R.support} := by
    intro v hv
    have hv' := (hc.mem v).mp hv
    exact fun h => hv'.out ((hs v).mpr ⟨hv'.mem,h⟩)
  have hleft : ∃ L : Finset V, L.card ≤ 2 ∧
      (8*d+1 ≤ n → Barrier G {v | v ∉ R.support} Q (n-(8*d+1)) n L) := by
    by_cases h' : 8*d+1 ≤ n
    · obtain ⟨L,hL,hL'⟩ := small_barrier (lo := n-(8*d+1)) (hi := n) hd hc.path ht
        (by omega) (by omega)
      exact ⟨L,hL,fun _ => hL'⟩
    exact ⟨∅,by simp,fun h => (h' h).elim⟩
  have hright : ∃ K : Finset V, K.card ≤ 2 ∧
      (n+(m+5)+8*d+1 ≤ Q.length →
        Barrier G {v | v ∉ R.support} Q (n+(m+5)) (n+(m+5)+8*d+1) K) := by
    by_cases h' : n+(m+5)+8*d+1 ≤ Q.length
    · obtain ⟨K,hK,hK'⟩ := small_barrier (lo := n+(m+5)) hd hc.path ht h' (by omega)
      exact ⟨K,hK,fun _ => hK'⟩
    exact ⟨∅,by simp,fun h => (h' h).elim⟩
  obtain ⟨L,hL,hl⟩ := hleft
  obtain ⟨K,hK,hu⟩ := hright
  obtain ⟨F,hF,hf⟩ := sparse_block h r hs U hu' i
  let D := F ∪ (L ∪ K)
  have hd' : D.card ≤ m+4 := by
    have := card_union_le L K
    have := card_union_le F (L ∪ K)
    unfold D
    omega
  obtain ⟨x,hx,hx1,hx2,hxd⟩ :=
    one_remaining (n := n) hc.path (show D.card < m+5 by omega) (by omega)
  have hx' := (hc.mem _).mp hx
  have hxq : x ∉ R.support := fun he => hx'.out ((hs _).mpr ⟨hx'.mem,he⟩)
  let A := univ.filter (fun i : ↥S => i.val ∈ Gates {x} R)
  have ha : (blanks R S u).card + 2 * A.card ≤ 2 * S.card := by
    apply holes t
    intro i hi hi' hj
    have ht : ∀ v ∈ ({x} : Finset V), v ∉ R.support := by simpa using hxq
    have linked : Linked G {x} 0 := by simp [Linked]
    have hj' : u i ∈ Gates {x} R := (mem_filter.mp hj).2
    have h1 := short_jump ht linked (mem_filter.mp hi').2 hj' (t.ne _ i.2)
    have h2 := span_jump r hm (t.mem _ i.2) (t.mem _ (t.into _ i.2)) (t.ne _ i.2) h1
    have h3 : span R i (u i) = 1 := (mem_filter.mp hi).2
    omega
  let Y := D ∪ A.image Subtype.val
  have hY : Y.card < k := by
    have hy : Y.card ≤ D.card + A.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    omega
  have hblock : Block P R S i Y := by
    intro x hx y hy p hp hn
    obtain ⟨z,hz,hw⟩ := hf x hx y hy p hp hn
    exact ⟨z,mem_union_left _ (mem_union_left _ hz),hw⟩
  have hsub : ∀ v ∈ S, v ∈ Gates {x} R → v ∈ Y := fun v hv hv' => mem_union_right _
    (mem_image.mpr ⟨⟨v,hv⟩,mem_filter.mpr ⟨mem_univ _,hv'⟩,rfl⟩)
  have hy : x ∉ Y := by
    intro he
    rcases mem_union.mp he with he|he
    · exact hxd he
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact hx'.out (hi ▸ i.2)
  obtain ⟨u,hui,⟨p,hp⟩,hlk⟩ := leave hG hs hr hx' hblock hsub hY hy
  have hum := (hc.mem u).mpr hui
  refine ⟨u,hum,?_,?_,hlk⟩
  · by_contra! hle
    apply hl (by omega) u ⟨hum,by omega⟩ x ⟨hx,hx1⟩ p.reverse
    intro v hv
    have hw := hp _ (show v ∈ p.support by simpa using hv)
    exact ⟨hw.1,fun h => hw.2 (mem_union_left _ (mem_union_right _ (mem_union_left _ h)))⟩
  · by_contra! hle
    have hq := pos_bound _ hum
    apply hu (by omega) x ⟨hx,hx2.le⟩ u ⟨hum,by omega⟩ p
    intro v hv
    exact ⟨(hp _ hv).1,fun h => (hp _ hv).2 (mem_union_left _ (mem_union_right _ (mem_union_right _ h)))⟩

lemma sparse_length (hG : simple_graph_is_k_connected G k) (h : Long P) (r : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.support.toFinset.card) (hk : 2*S.card + 2*(m+4) < 2*k + (blanks R S u).card)
    (t : Rim R S u) (hm : ∀ a, ∀ q : G.Walk a a, q.IsCycle → q.length ≤ R.length+1)
    (U : Finset ℕ) (hu : ∀ j x, Site R S j x → j ∈ U) (hU : U.card ≤ m)
    (W : Finset ℕ) (hw : ∀ j x, Site P S j x → j ∈ W) (hW : W.card ≤ m)
    (hd : Short G {v | v ∉ R.support} d) :
    P.length+1 ≤ S.card + m*(36*d+5*m+28) := by
  have ht : ∀ i v, Site P S i v → v ∈ {v | v ∉ R.support} :=
    fun i v hv h => hv.out ((hs v).mpr ⟨hv.mem,h⟩)
  obtain ⟨D,hD,hd'⟩ := sparse_centers hd h.1 W hw ht
  obtain ⟨F,hF,hf⟩ := sparse_starts P S W hw
  let J := m+5
  let g := 9*d+J
  let I := fun z => Icc (pos P z - g) (pos P z + g)
  let M := fun z => Icc (pos P z) (pos P z + J)
  have hsub : Icc 0 P.length ⊆ S.image (pos P) ∪ D.biUnion I ∪ F.biUnion M := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := has_pos P h.1 (mem_Icc.mp hv).2
    by_cases hxs : x ∈ S
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hxs))
    have hxi := label_site S hx hxs
    obtain ⟨a',b',Q,hc⟩ := chart h.1 hxi
    have hxq := (hc.mem _).mpr hxi
    have h1 := hc.shift _ hxq
    have hb := pos_bound _ hxq
    by_cases hl : J ≤ Q.length
    · let n := min (pos Q x) (Q.length-J)
      have hn : n+J ≤ Q.length ∧ n ≤ pos Q x ∧ pos Q x ≤ n+J := by unfold n; omega
      obtain ⟨u,hu,hu1,hu2,y,hy⟩ := narrow_window (n := n) hG h r hs hr hk t hm U hu hU hd hc hn.1
      obtain ⟨z,hz,h1',h2'⟩ := hd' u y hy
      have h2 := hc.shift _ hu
      apply mem_union_left
      apply mem_union_right
      refine mem_biUnion.mpr ⟨z,hz,mem_Icc.mpr ?_⟩
      unfold g J
      unfold J at hn
      omega
    obtain ⟨z,hz,hzi,hzx,_⟩ := hf _ x hxi
    have h2 := hc.shift _ ((hc.mem _).mpr hzi)
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_Icc.mpr ⟨hzx,by omega⟩⟩)
  have hD' : (D.biUnion I).card ≤ (2*(m))*(2*g+1) := by
    apply card_biUnion_le.trans
    have h2 : ∀ z ∈ D, (I z).card ≤ 2*g+1 := by
      intro z _
      simp only [I,Nat.card_Icc]
      omega
    apply (sum_le_sum h2).trans
    simpa using Nat.mul_le_mul_right (2*g+1) (show D.card ≤ 2*m by omega)
  have hF' : (F.biUnion M).card ≤ (m)*(J+1) := by
    apply card_biUnion_le.trans
    have h2 : ∀ z ∈ F, (M z).card ≤ J+1 := by
      intro z _
      simp only [M,Nat.card_Icc]
      omega
    apply (sum_le_sum h2).trans
    simpa using Nat.mul_le_mul_right (J+1) (show F.card ≤ m by omega)
  have h3 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le hD')) hF'))
  rw [Nat.card_Icc,Nat.sub_zero] at h3
  unfold g J at h3
  nlinarith only [h3]

end OP3440.Trace

namespace OP3440.Trace
open SimpleGraph SimpleGraph.Walk Finset Rect Linear Fans.Strong Cover

lemma linear_count {k m d t L : ℕ} (hm : 3 ≤ m) (hdef : t < k)
    (hs : k ≤ 2*m*m + m) (hk : k < 480*d + 3010)
    (hu : L+1 ≤ t + m*(36*d+5*m+28)) (hl : (k-1)*(d+4) ≤ 2*L) :
    k ≤ 128*(m-1) := by
  by_contra! h
  have h43 : 43 ≤ m := by
    by_contra! hn
    have hx := Nat.mul_le_mul_right m (show 2*m ≤ 84 by omega)
    omega
  have hb : 125*m ≤ k-1 := by omega
  have h1 := Nat.mul_le_mul_right d hb
  have h2 := Nat.mul_lt_mul_of_pos_left (show 72*d+10*m+56 < 125*d+250 by omega)
    (show 0 < m by omega)
  rw [Nat.mul_add] at hl
  have ht : t ≤ k-1 := by omega
  have hw : m*(36*d+5*m+28)*2 < (k-1)*d + 2*(k-1) := by
    nlinarith only [h1,h2,hb]
  omega

end OP3440.Trace

open SimpleGraph OP3440.Trace OP3440.Cover OP3440 in
theorem op3440_compressed_interval_budget {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {k : ℕ} (hG : simple_graph_is_k_connected G k)
    {u v a b : W} {P : G.Walk u v} {Q : G.Walk a b}
    (hp : Long P) (hq : Long Q) (hl : Q.length ≤ P.length) (hq' : 2*k ≤ Q.length+1)
    (hc : ∀ x, ∀ R : G.Walk x x, R.IsCycle → R.length ≤ Q.length+1)
    {X : Finset W} (sites : ∀ z, z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support)
    (hdef : X.card < k) {j g : W → W} (r : Rim P X j) (t : Rim Q X g)
    (hn : (blanks Q X g).card + 2 ≤ X.card)
    (d : ℕ) (hd : Linear.Short G {v | v ∉ Q.support} d)
    (lo : k < 480*d + 3010) (hi : (k-1)*(d+4) ≤ 2*Q.length) :
    k ≤ 128 * max (X.card - (blanks P X j).card) (X.card - (blanks Q X g).card) := by
  classical
  let m := max (X.card - (blanks P X j).card) (X.card - (blanks Q X g).card) + 1
  have hm : 3 ≤ m := by unfold m; omega
  have ha : X.card - (blanks P X j).card + 1 ≤ m := by unfold m; omega
  have hb : X.card - (blanks Q X g).card + 1 ≤ m := by unfold m; omega
  have hs : k ≤ 2*m*m + m := by
    have test := op3440_empty_step_separator hG hp hq (by omega) hq' hc
      (fun v R h => (hc v R h).trans (by omega)) sites hdef r t
    dsimp only at test
    rw [mul_assoc]
    have := Nat.mul_le_mul ha hb
    omega
  change k ≤ 128 * (m-1)
  by_cases h : k ≤ 128 * (m-1)
  · exact h
  have hk : 2*X.card + 2*(m+4) < 2*k + (blanks Q X g).card := by omega
  have hr : k ≤ Q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hq.1.support_nodup,SimpleGraph.Walk.length_support]; omega
  obtain ⟨U,hU,hu⟩ := OP3440.Trace.labels hq t
  obtain ⟨W,hW,hw⟩ := OP3440.Trace.labels hp r
  have h1 := sparse_length hG hp hq sites hr hk t hc U hu (hU.trans hb) W hw (hW.trans ha) hd
  exact linear_count hm hdef hs lo ((Nat.succ_le_succ hl).trans h1) hi
