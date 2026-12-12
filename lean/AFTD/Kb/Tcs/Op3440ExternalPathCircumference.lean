import AFTD.Prelude
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# op3440_external_path_circumference

Topic: graphs   Node: 200a2e6a2665

Provenance: original. Related work: OP-3440. Extends the four-fan estimate of arXiv:2611.07145, Lemma 7, from s=3 to arbitrary s<k. Compare arXiv:0907.2490, Theorem E, for a longest path outside C, and arXiv:2609.20724, Theorem 7.1, for a minimum degree bound. Here Q need not be longest outside C.

For any finite simple k-connected graph G with k ≥ 2 and any longest simple cycle C (maximized over all base vertices), let Q be any simple path vertex-disjoint from C whose length s in edges satisfies s < k. Then C has at least (s+2)(k−s) edges. The path Q may consist of just one vertex.
-/

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {m k : ℕ}

structure Arm (P : G.Walk a b) (R : G.Walk c d) (u : V) where
  next : V
  tip : V
  endpt : tip ∈ R.support
  edge : G.Adj u next
  q : G.Walk next tip
  path : q.IsPath
  off : ∀ v ∈ q.support, v ∉ P.support
  hit : ∀ v ∈ q.support, v ∈ R.support → v = tip

def Arm.walk (e : Arm P R u) := cons e.edge e.q

lemma Arm.clean (e : Arm P R u) (hu : u ∈ P.support) (hur : u ∉ R.support) :
    Clean P R e.walk := by
  refine ⟨(cons_isPath_iff _ _).mpr ⟨e.path,fun h => e.off _ h hu⟩,?_,?_⟩
  · intro v hv hw
    exact (List.mem_cons.mp hv).resolve_right (fun h => e.off _ h hw)
  · intro v hv hw
    exact e.hit _ ((List.mem_cons.mp hv).resolve_left (fun h => hur (h ▸ hw))) hw

structure Family (P : G.Walk a b) (R : G.Walk c d) (u : V) (m : ℕ) where
  leg : Fin m → Arm P R u
  sep : ∀ i j, i ≠ j → (leg i).q.support.Disjoint (leg j).q.support

lemma Family.inj (F : Family P R u m) : Function.Injective (fun i => (F.leg i).tip) := by
  intro i j he
  by_contra hn
  have hv : (F.leg i).tip ∈ (F.leg j).q.support := by rw [show (F.leg i).tip = _ from he]; exact end_mem_support _
  exact F.sep _ _ hn (F.leg i).q.end_mem_support hv

variable [DecidableEq V]

lemma has_arms [Fintype V] (hG : simple_graph_is_k_connected G k) (hp : P.IsPath)
    (hr : R.IsPath) (hb : k ≤ R.length + 1) (hm : m + P.length ≤ k)
    (hs : ∀ v ∈ P.support, v ∉ R.support) (hu : u ∈ P.support) :
    Nonempty (Family P R u m) := by
  classical
  let A := {z | G.Adj u z}
  let B := {z | z ∈ R.support}
  let T := {z | z ∉ P.support}
  have h : ∀ D : Finset V, D.card < m → ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      ∀ v ∈ p.support, v ∈ T ∧ v ∉ D := by
    intro D hd
    let E := insert u D
    let W := (D ∪ P.support.toFinset).erase u
    have hu' : u ∈ D ∪ P.support.toFinset := mem_union_right _ (List.mem_toFinset.mpr hu)
    have hw : W.card < k := by
      have hh := card_union_le D P.support.toFinset
      rw [List.toFinset_card_of_nodup hp.support_nodup,length_support] at hh
      unfold W
      rw [card_erase_of_mem hu']
      omega
    have hy : ∃ y ∈ R.support, y ∉ W := by
      by_contra! hh
      have hle := card_le_card (show R.support.toFinset ⊆ W from
        fun _ hv => hh _ (List.mem_toFinset.mp hv))
      rw [List.toFinset_card_of_nodup hr.support_nodup,length_support] at hle
      omega
    obtain ⟨y,hy,hy'⟩ := hy
    obtain ⟨p,hp⟩ := within_cut hG hw u (Finset.notMem_erase _ _) y hy'
    have hn : u ≠ y := fun he => hs _ hu (he.symm ▸ hy)
    obtain ⟨z,e,q,he⟩ := exists_eq_cons_of_ne hn p.bypass
    have hq := p.bypass_isPath
    rw [he] at hq
    refine ⟨z,e,y,hy,q,?_⟩
    intro v hv
    have hne : v ≠ u := fun h => ((cons_isPath_iff _ _).mp hq).2 (h ▸ hv)
    have hv' : v ∈ p.bypass.support := by rw [he]; exact List.mem_cons_of_mem _ hv
    have hh : v ∉ W := hp _ (p.support_bypass_subset_support hv')
    exact ⟨fun h => hh (mem_erase.mpr ⟨hne,mem_union_right _ (List.mem_toFinset.mpr h)⟩),
      fun h => hh (mem_erase.mpr ⟨hne,mem_union_left _ h⟩)⟩
  obtain ⟨f,g,p,hp,hd⟩ := disjoint_paths_avoiding_small_cuts G m A B T h
  have he : ∀ i, ∃ e : Arm P R u, e.q.support ⊆ (p i).support := by
    intro i
    obtain ⟨ha,hb,hp,ht⟩ := hp i
    obtain ⟨v,hv,q,r,he,hq⟩ := prefix_hit (p := p i) B ⟨_,(p i).end_mem_support,hb⟩
    have hsub : q.support ⊆ (p i).support := by rw [he]; exact support_subset_support_append_left .. 
    rw [he] at hp
    exact ⟨⟨_,_,hv,ha,q,hp.of_append_left,fun _ hv => ht _ (hsub hv),hq⟩,hsub⟩
  choose leg sub using he
  exact ⟨⟨leg,fun i j hn _ hv hw => hd i j hn (sub i hv) (sub j hw)⟩⟩

def Family.cost (F : Family P R u m) := ∑ i, pos R (F.leg i).tip

def Optimal (F : Family P R u m) : Prop :=
  ∀ H : Family P R u m, F.cost ≤ H.cost

lemma optimal_exists (h : Nonempty (Family P R u m)) : ∃ F : Family P R u m, Optimal F := by
  classical
  have he : ∃ n, ∃ F : Family P R u m, F.cost = n := ⟨_,h.some,rfl⟩
  obtain ⟨F,hf⟩ := Nat.find_spec he
  exact ⟨F,fun H => hf.le.trans (Nat.find_min' he ⟨H,rfl⟩)⟩

lemma conflict {F : Family P R u m} (hf : Optimal F) (i : Fin m) (p : Arm P R u)
    (he : pos R p.tip < pos R (F.leg i).tip) :
    ∃ j, j ≠ i ∧ ∃ v ∈ p.q.support, v ∈ (F.leg j).q.support := by
  classical
  by_contra! hn
  let L := fun j => if j = i then p else F.leg j
  have hsep : ∀ j k, j ≠ k → (L j).q.support.Disjoint (L k).q.support := by
    intro j k h
    by_cases hj : j = i
    · subst j
      rw [show L i = p by simp [L],show L k = F.leg k from if_neg h.symm]
      exact fun _ hv hw => hn k h.symm _ hv hw
    by_cases hk : k = i
    · subst k
      rw [show L i = p by simp [L],show L j = F.leg j from if_neg hj]
      exact fun _ hv hw => hn j hj _ hw hv
    rw [show L j = F.leg j from if_neg hj,show L k = F.leg k from if_neg hk]
    exact F.sep _ _ h
  have h1 := hf ⟨L,hsep⟩
  apply h1.not_gt
  apply sum_lt_sum
  · intro j _
    change pos R (L j).tip ≤ _
    unfold L
    split
    · subst j
      exact he.le
    · exact le_rfl
  exact ⟨i,mem_univ _,show pos R (L i).tip < _ by simpa [L] using he⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {m k : ℕ}

lemma splice {p : G.Walk u x} {q : G.Walk x y}
    (hs : (p.append q).IsPath) (e : G.Adj v u)
    (hp : ∀ u ∈ (p.append q).support, u ∉ P.support)
    (hr : ∀ u ∈ (p.append q).support, u ∈ R.support → u = y)
    {r : G.Walk x z} (ht : z ∈ R.support)
    (hu : ∀ u ∈ r.support, u ∉ P.support)
    (hw : ∀ u ∈ r.support, u ∈ R.support → u = z) :
    ∃ l : Arm P R v, l.tip = z ∧ ∀ t ∈ l.q.support, t ∈ p.support ∨ t ∈ r.support := by
  have hmem : ∀ t ∈ (p.append r).bypass.support, t ∈ p.support ∨ t ∈ r.support :=
    fun _ h => (mem_support_append_iff _ _).mp ((p.append r).support_bypass_subset_support h)
  refine ⟨⟨_,z,ht,e,_,(p.append r).bypass_isPath,?_,?_⟩,rfl,hmem⟩
  · intro t h
    exact (hmem _ h).elim (fun h => hp _ (support_subset_support_append_left _ _ h)) (hu _)
  · intro t h htr
    rcases hmem _ h with h|h
    · have he := hr _ (support_subset_support_append_left _ _ h) htr
      by_cases hn : t = x
      · exact hw _ (hn.symm ▸ r.start_mem_support) htr
      exact (hs.ne_of_mem_support_of_append hn h (he.symm ▸ q.end_mem_support) rfl).elim
    exact hw _ h htr

lemma alternate (p : Arm P R u) (F : Family P R v m) (hf : Optimal F)
    (j : Fin m) (hlt : pos R p.tip < pos R (F.leg j).tip)
    (hp : z ∈ p.q.support) (hq : z ∈ (F.leg j).q.support) :
    ∃ l : Arm P R v, l.tip = p.tip ∧ z ∉ l.q.support := by
  obtain ⟨a',b',he⟩ := mem_support_iff_exists_append.mp hp
  obtain ⟨m',n',hg⟩ := mem_support_iff_exists_append.mp hq
  have h1 := (F.leg j).path
  have h2 := (F.leg j).off
  have h3 := (F.leg j).hit
  rw [hg] at h1 h2 h3
  have h4 := p.path
  rw [he] at h4
  have h5 : b'.support ⊆ p.q.support := by rw [he]; exact support_subset_support_append_right ..
  obtain ⟨l,hl,hm⟩ := splice h1 (F.leg j).edge h2 h3 (r := b') p.endpt
    (fun _ h => p.off _ (h5 h)) (fun _ h => p.hit _ (h5 h))
  obtain ⟨i,hij,w,hwl,hwi⟩ := conflict hf j l (by rw [hl]; exact hlt)
  have hd := F.sep i j hij
  have hw : w ∈ b'.support := (hm _ hwl).resolve_left (fun hw => hd hwi
    (show w ∈ (F.leg j).q.support by rw [hg]; exact support_subset_support_append_left _ _ hw))
  have hn : z ≠ w := fun h => hd hwi (h ▸ hq)
  obtain ⟨s,t,ht⟩ := mem_support_iff_exists_append.mp hw
  obtain ⟨s',t',ht'⟩ := mem_support_iff_exists_append.mp hwi
  have h6 := (F.leg i).path
  have h7 := (F.leg i).off
  have h8 := (F.leg i).hit
  rw [ht'] at h6 h7 h8
  have h9 : t.support ⊆ p.q.support := fun _ h => h5 (by
    rw [ht]; exact support_subset_support_append_right _ _ h)
  obtain ⟨l',hl',hm'⟩ := splice h6 (F.leg i).edge h7 h8 (r := t) p.endpt
    (fun _ h => p.off _ (h9 h)) (fun _ h => p.hit _ (h9 h))
  refine ⟨l',hl',fun h => ?_⟩
  rcases hm' _ h with h|h
  · exact hd (show z ∈ (F.leg i).q.support by
      rw [ht']; exact support_subset_support_append_left _ _ h) hq
  rw [ht] at h4
  exact h4.of_append_right.ne_of_mem_support_of_append hn s.start_mem_support h rfl

def Interior (P : G.Walk a b) (R : G.Walk c d) [Fintype V] : Finset V :=
  univ.filter (fun v => v ∉ P.support ∧ v ∉ R.support)

lemma leg_inside [Fintype V] (p : Arm P R u) :
    ∀ v ∈ p.walk.support, v = u ∨ v = p.tip ∨ v ∈ Interior P R := by
  intro v hv
  rcases List.mem_cons.mp hv with h|h
  · exact .inl h
  by_cases hr : v ∈ R.support
  · exact .inr (.inl (p.hit _ h hr))
  exact .inr (.inr (mem_filter.mpr ⟨mem_univ _,p.off _ h,hr⟩))

lemma unblock [Fintype V] (hu : u ∈ P.support) (hv : v ∈ P.support) (hn : u ≠ v)
    (p : Arm P R u) (F : Family P R v m) (hf : Optimal F)
    (j : Fin m) (hlt : pos R p.tip < pos R (F.leg j).tip) :
    ∀ z : V, ∃ a ∈ ({u,v} : Set V), ∃ b ∈ ({p.tip,(F.leg j).tip} : Set V), ∃ q : G.Walk a b,
      (∀ w ∈ q.support, w = a ∨ w = b ∨ w ∈ Interior P R) ∧ z ∉ q.support := by
  intro z
  by_cases hp : z ∈ p.walk.support
  · by_cases hq : z ∈ (F.leg j).walk.support
    · have hzu : z ≠ u := by
        rintro rfl
        exact (F.leg j).off _ ((List.mem_cons.mp hq).resolve_left hn) hu
      have hzv : z ≠ v := by
        rintro rfl
        exact p.off _ ((List.mem_cons.mp hp).resolve_left hn.symm) hv
      obtain ⟨l,hl,hz⟩ := alternate p F hf j hlt ((List.mem_cons.mp hp).resolve_left hzu)
        ((List.mem_cons.mp hq).resolve_left hzv)
      exact ⟨v,by simp,l.tip,by simp [hl],l.walk,leg_inside l,fun h => hz
        ((List.mem_cons.mp h).resolve_left hzv)⟩
    exact ⟨v,by simp,(F.leg j).tip,by simp,(F.leg j).walk,leg_inside _,hq⟩
  exact ⟨u,by simp,p.tip,by simp,p.walk,leg_inside _,hp⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {m k n : ℕ}

def Jump (R : G.Walk c d) (x y : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ n+2 ≤ p.length ∧
    ∀ v ∈ p.support, v ∈ R.support → v = x ∨ v = y

lemma Jump.rev (h : Jump R x y n) : Jump R y x n := by
  obtain ⟨p,hp,hl,hh⟩ := h
  exact ⟨p.reverse,hp.reverse,by simpa using hl,fun _ hv hw => (hh _ (by simpa using hv) hw).symm⟩

lemma same_origin (hu : u ∈ P.support) (hr : u ∉ R.support)
    (F : Family P R u m) (i j : Fin m) (hne : i ≠ j) :
    Jump R (F.leg i).tip (F.leg j).tip 0 := by
  have h1 := (F.leg i).clean hu hr
  have h2 := (F.leg j).clean hu hr
  refine ⟨(F.leg i).walk.reverse.append (F.leg j).walk,?_,?_,?_⟩
  · apply join h1.1.reverse h2.1
    intro v hv hw
    rw [support_reverse,List.mem_reverse] at hv
    by_contra hn
    exact F.sep _ _ hne ((List.mem_cons.mp hv).resolve_left hn)
      ((List.mem_cons.mp hw).resolve_left hn)
  · simp only [length_append,length_reverse,Arm.walk,length_cons]
    omega
  · intro v hv hw
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    exact hv.imp (fun h => h1.2.2 _ h hw) (fun h => h2.2.2 _ h hw)

lemma part_dist (hp : P.IsPath) (hu : u ∈ P.support) (hv : v ∈ P.support) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.support ⊆ P.support ∧ q.length = Rect.dist P u v := by
  rcases le_total (pos P u) (pos P v) with h|h
  · obtain ⟨q,hq,hl,hw⟩ := slice hp hu hv h
    exact ⟨q,hq,fun _ h => (hw _ h).1,by unfold Rect.dist; omega⟩
  obtain ⟨q,hq,hl,hw⟩ := slice hp hv hu h
  exact ⟨q.reverse,hq.reverse,fun _ h => (hw _ (by simpa using h)).1,
    by rw [length_reverse]; unfold Rect.dist; omega⟩

lemma different_origins (h : P.IsPath) (hs : ∀ v ∈ P.support, v ∉ R.support)
    (hu : u ∈ P.support) (hv : v ∈ P.support) (hx : x ∈ R.support) (hy : y ∈ R.support)
    {p : G.Walk u x} {q : G.Walk v y}
    (hp : Clean P R p) (hq : Clean P R q) (hd : p.support.Disjoint q.support) :
    Jump R x y (Rect.dist P u v) := by
  obtain ⟨s,hs',hm,hl⟩ := part_dist h hu hv
  have h1 := join hp.1.reverse hs' (fun _ hv hw => hp.2.1 _ (by simpa using hv) (hm hw))
  refine ⟨(p.reverse.append s).append q,?_,?_,?_⟩
  · apply join h1 hq.1
    intro z hz hw
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hz
    exact hq.2.1 _ hw (hm (hz.resolve_left (fun h => hd h hw)))
  · have h2 : p.length ≠ 0 := fun he => hs u hu ((eq_of_length_eq_zero (p := p) he).symm ▸ hx)
    have h3 : q.length ≠ 0 := fun he => hs v hv ((eq_of_length_eq_zero (p := q) he).symm ▸ hy)
    rw [length_append,length_append,length_reverse]
    omega
  · intro z hz hw
    rw [mem_support_append_iff,mem_support_append_iff,support_reverse,List.mem_reverse] at hz
    exact hz.imp (fun h => hp.2.2 _ (h.resolve_right (fun h => hs _ (hm h) hw)) hw)
      (fun h => hq.2.2 _ h hw)

lemma pair_mem (ha : x ∈ ({u,v} : Set V)) : x = u ∨ x = v := by simpa using ha

lemma pair_order (ha : x ∈ ({u,v} : Set V)) (hb : y ∈ ({u,v} : Set V)) (hn : x ≠ y) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  grind

lemma clean_inside [Fintype V] (hs : ∀ v ∈ P.support, v ∉ R.support)
    (hu : u ∈ P.support) (hx : x ∈ R.support)
    {p : G.Walk u x} (hp : p.IsPath)
    (hi : ∀ v ∈ p.support, v = u ∨ v = x ∨ v ∈ Interior P R) : Clean P R p := by
  refine ⟨hp,?_,?_⟩
  · intro v hv hw
    rcases hi v hv with h|h|h
    · exact h
    · exact (hs _ hw (h.symm ▸ hx)).elim
    · exact ((mem_filter.mp h).2.1 hw).elim
  intro v hv hw
  rcases hi v hv with h|h|h
  · exact (hs _ hu (h ▸ hw)).elim
  · exact h
  · exact ((mem_filter.mp h).2.2 hw).elim

lemma opt_jump [Fintype V] (h : P.IsPath) (hs : ∀ v ∈ P.support, v ∉ R.support)
    (hu : u ∈ P.support) (hv : v ∈ P.support) (hn : u ≠ v)
    (p : Arm P R u) (F : Family P R v m) (hf : Optimal F)
    (j : Fin m) (hlt : pos R p.tip < pos R (F.leg j).tip) :
    Jump R p.tip (F.leg j).tip (Rect.dist P u v) := by
  letI : Nonempty V := ⟨u⟩
  obtain ⟨u',hu',x,hx,v',hv',y,hy,L,M,hL,hM,hi,hw,hd⟩ :=
    two_disjoint_paths_of_avoids_one G _ _ _ (unblock hu hv hn p F hf j hlt)
  have hne : u' ≠ v' := by rintro rfl; exact hd L.start_mem_support M.start_mem_support
  have hne' : x ≠ y := by rintro rfl; exact hd L.end_mem_support M.end_mem_support
  have h1 : u' ∈ P.support := (pair_mem hu').elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)
  have h2 : v' ∈ P.support := (pair_mem hv').elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)
  have h3 : x ∈ R.support := (pair_mem hx).elim (fun e => e.symm ▸ p.endpt) (fun e => e.symm ▸ (F.leg j).endpt)
  have h4 : y ∈ R.support := (pair_mem hy).elim (fun e => e.symm ▸ p.endpt) (fun e => e.symm ▸ (F.leg j).endpt)
  have hh := different_origins h hs h1 h2 h3 h4 (clean_inside hs h1 h3 hL hi)
    (clean_inside hs h2 h4 hM hw) hd
  have hdist : Rect.dist P u' v' = Rect.dist P u v := by
    rcases pair_order hu' hv' hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · unfold Rect.dist; omega
  rw [hdist] at hh
  rcases pair_order hx hy hne' with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2] at hh; exact hh
  · rw [h1,h2] at hh; exact hh.rev
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {m k n : ℕ}

lemma no_tail (h : P.IsPath) : a ∉ P.support.tail := by
  have hh := h.support_nodup
  rw [← P.cons_tail_support,List.nodup_cons] at hh
  exact hh.1

lemma jump_bounds (r : Long R)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ R.length+1)
    (hx : x ∈ R.support) (hy : y ∈ R.support)
    (he : pos R x < pos R y) (h : Jump R x y n) :
    pos R x + n + 2 ≤ pos R y ∧ pos R y + n + 2 ≤ pos R x + R.length + 1 := by
  obtain ⟨p,hp,hl,hh⟩ := h
  have hn : x ≠ y := fun h => he.ne (congrArg _ h)
  obtain ⟨l,q,t,ht⟩ := ordered r.1 hx hy he.le
  have h1 := r.1
  have h2 := r.2
  have h3 := hm
  rw [ht] at h1 h2 h3 hh ⊢
  have h4 := middle_max h1 h2 hn p hp hh
  have hq := h1.of_append_left.of_append_right
  have hd : q.support.tail.Disjoint p.reverse.support.tail := by
    intro v hv hw
    have h5 := List.mem_of_mem_tail hv
    have h6 := List.mem_of_mem_tail hw
    rw [support_reverse,List.mem_reverse] at h6
    rcases hh v h6 (support_subset_support_append_left _ _
      (support_subset_support_append_right _ _ h5)) with rfl|rfl
    · exact no_tail hq hv
    · exact no_tail hp.reverse hw
  have hc := h3 _ _ (hq.isCycle_append hp.reverse hd (.inr (by rw [length_reverse]; omega)))
  rw [length_append,length_reverse] at hc
  have := pos_middle h1
  omega

lemma all_jump [Fintype V] (h : P.IsPath) (hs : ∀ v ∈ P.support, v ∉ R.support)
    (F : ∀ i, i ∈ P.support → Family P R i m) (hf : ∀ i hi, Optimal (F i hi))
    (hu : u ∈ P.support) (hv : v ∈ P.support) (i j : Fin m)
    (hlt : pos R ((F u hu).leg i).tip < pos R ((F v hv).leg j).tip) :
    Jump R ((F u hu).leg i).tip ((F v hv).leg j).tip (Rect.dist P u v) := by
  by_cases he : u = v
  · subst v
    have hn : i ≠ j := by rintro rfl; exact hlt.false
    simpa [Rect.dist] using same_origin hu (hs u hu) (F u hu) i j hn
  exact opt_jump h hs hu hv he _ _ (hf _ _) j hlt

lemma mod_neq {a b i j N : ℕ} (ha : a < N) (hb : b < N) (hi : i < N) (hj : j < N)
    (hl : a + i < b + j) (hr : b + j < a + i + N) : (a+i)%N ≠ (b+j)%N := by
  have h : ∀ n, n < N+N → n%N = n ∨ (N ≤ n ∧ n%N = n-N) := by
    intro n hn
    rcases lt_or_ge n N with h|h
    · exact .inl (Nat.mod_eq_of_lt h)
    · exact .inr ⟨h,by rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show n-N < N by omega)]⟩
  have := h (a+i) (by omega)
  have := h (b+j) (by omega)
  omega

lemma pos_get (h : P.IsPath) (i : ℕ) : pos P (P.getVert i) = min i P.length := by
  have hh := pos_prefix (P.take i) (P.drop i) (h.take i)
  rw [append_take_drop_eq,take_length] at hh
  exact hh

lemma pos_lt (R : G.Walk c d) (hx : x ∈ R.support) : pos R x < R.length + 1 := by
  rw [← length_support]
  exact List.idxOf_lt_length_of_mem hx

lemma shift_ne [Fintype V] (h : P.IsPath) (hs : ∀ v ∈ P.support, v ∉ R.support)
    (r : Long R) (hl : P.length + 1 < R.length + 1)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ R.length+1)
    (F : ∀ i, i ∈ P.support → Family P R i m) (hf : ∀ i hi, Optimal (F i hi))
    (i j : Fin (P.length+2)) (s t : Fin m)
    (h1 : x = ((F _ (P.getVert_mem_support i.val)).leg s).tip)
    (h2 : y = ((F _ (P.getVert_mem_support j.val)).leg t).tip)
    (he : pos R x < pos R y) :
    (pos R x + i.val)%(R.length+1) ≠ (pos R y + j.val)%(R.length+1) := by
  subst x y
  have h3 := all_jump h hs F hf (P.getVert_mem_support i.val) (P.getVert_mem_support j.val) s t he
  have h4 := ((F _ (P.getVert_mem_support i.val)).leg s).endpt
  have h5 := ((F _ (P.getVert_mem_support j.val)).leg t).endpt
  obtain ⟨h6,h7⟩ := jump_bounds r hm h4 h5 he h3
  unfold Rect.dist at h6 h7
  rw [pos_get h,pos_get h] at h6 h7
  exact mod_neq (pos_lt R h4) (pos_lt R h5) (by omega) (by omega) (by omega) (by omega)

lemma fan_bound [Fintype V] (hG : simple_graph_is_k_connected G k)
    (h : P.IsPath) (hs : ∀ v ∈ P.support, v ∉ R.support)
    (r : Long R) (hl : P.length < k) (hr : k < R.length+1)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ R.length+1) :
    (P.length + 2)*(k-P.length) ≤ R.length+1 := by
  classical
  let m := k-P.length
  have he : ∀ u, ∀ hu : u ∈ P.support, ∃ F : Family P R u m, Optimal F :=
    fun u hu => optimal_exists (has_arms hG h r.1 hr.le (by unfold m; omega) hs hu)
  choose F hf using he
  let I := Fin (P.length+2) × Fin m
  let x := fun i : I => ((F _ (P.getVert_mem_support i.1.val)).leg i.2).tip
  let f := fun i : I => (⟨(pos R (x i) + i.1.val)%(R.length+1),
    Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (R.length+1))
  have hi : Function.Injective f := by
    intro i j hij
    have hc := congrArg Fin.val hij
    change (pos R (x i) + i.1.val)%(R.length+1) = (pos R (x j) + j.1.val)%(R.length+1) at hc
    have hxy : pos R (x i) = pos R (x j) := by
      rcases lt_trichotomy (pos R (x i)) (pos R (x j)) with h'|h'|h'
      · exact (shift_ne h hs r (by omega) hm F hf i.1 j.1 i.2 j.2 rfl rfl h' hc).elim
      · exact h'
      · exact (shift_ne h hs r (by omega) hm F hf j.1 i.1 j.2 i.2 rfl rfl h' hc.symm).elim
    have hx : ∀ i, x i ∈ R.support := fun i => ((F _ (P.getVert_mem_support i.1.val)).leg i.2).endpt
    have hp := pos_lt _ (hx i)
    have hp' := pos_lt _ (hx j)
    have he : i.1 = j.1 := by
      apply Fin.ext
      rcases lt_trichotomy i.1.val j.1.val with h'|h'|h'
      · exact (mod_neq hp hp' (i := i.1.val) (j := j.1.val)
          (by omega) (by omega) (by omega) (by omega) hc).elim
      · exact h'
      · exact (mod_neq hp' hp (i := j.1.val) (j := i.1.val)
          (by omega) (by omega) (by omega) (by omega) hc.symm).elim
    have hxy' := idx (hx i) (hx j) hxy
    obtain ⟨i,s⟩ := i
    obtain ⟨j,t⟩ := j
    change i = j at he
    subst j
    exact Prod.ext rfl ((F _ (P.getVert_mem_support i.val)).inj hxy')
  simpa [I,m] using Fintype.card_le_of_injective _ hi
end OP3440.Fans

theorem op3440_external_path_circumference {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {a b c : V} (C : G.Walk c c) (hC : C.IsCycle)
    (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (Q : G.Walk a b) (hq : Q.IsPath) (ho : ∀ v ∈ Q.support, v ∉ C.support)
    (hl : Q.length < k) : (Q.length + 2)*(k-Q.length) ≤ C.length := by
  classical
  have h1 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hmax
  have he := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have hm := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hC.not_nil) he (by omega) hmax
  rw [← he]
  exact OP3440.Fans.fan_bound (R := C.dropLast) hG hq
    (fun v h h' => ho _ h ((OP3440.mem_dl hC v).mp h'))
    ⟨hC.isPath_dropLast,hm⟩ hl (by omega) (fun x D hd => (hmax x D hd).trans_eq he.symm)
