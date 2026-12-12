import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op3440_fixed_path_cycle_separator_bound

Topic: graphs   Node: ee47350e6ea1

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. Related segment method for two cycles in arXiv:2508.17438, Proposition 2.2. Here the path may be longest just between fixed endpoints.

Let k be a natural number at least 2. Let G be a finite simple graph with more than k vertices such that deleting any set of fewer than k vertices leaves a connected graph. Let P be a simple path from u to v, longest among simple paths with those fixed endpoints, with at least k vertices. Let C be a longest simple cycle of G, maximizing length over all base vertices. If t is the number of vertices common to P and C, then k ≤ t + 2(t − 2) + (t − 1)(t − 3), where each subtraction is truncated at zero.
-/

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {C : G.Walk c c} {p : G.Walk x z}
  {S : Finset V} [DecidableEq V] {i j : ℕ}

lemma mem_dl (h : C.IsCycle) (x : V) : x ∈ C.dropLast.support ↔ x ∈ C.support := by
  have he : x ∈ C.support ↔ x ∈ C.dropLast.support ∨ x = c := by
    conv_lhs => rw [← support_dropLast_concat h.not_nil]
    simp
  exact ⟨fun ha => he.mpr (.inl ha),fun ha =>
    (he.mp ha).elim id (fun e => e.symm ▸ C.dropLast.start_mem_support)⟩

lemma mem_tl (h : C.IsCycle) (x : V) : x ∈ C.tail.support ↔ x ∈ C.support := by
  rw [support_tail_of_not_nil C h.not_nil]
  exact ⟨List.mem_of_mem_tail,fun ha =>
    ((mem_support_iff C).mp ha).elim (fun e => e.symm ▸ end_mem_tail_support h.not_nil) id⟩

lemma edge_max {Q : G.Walk a b} (e : G.Adj b a) (hl : Q.length + 1 = C.length)
    (hc : 3 ≤ C.length)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (D : G.Walk a b) (hd : D.IsPath) : D.length ≤ Q.length := by
  by_contra! hn
  have hg : (cons e D).IsCycle :=
    (cons_isCycle_iff _ _).mpr ⟨hd,op3440_closing_edge_not_mem_edges _ hd (by omega)⟩
  have := hm _ _ hg
  rw [length_cons] at this
  omega

lemma rank_mem (hx : x ∈ P.support) (hs : x ∈ S) : x ∈ marks P S x hx := by
  simp [marks,hs]
lemma rank_bound (hx : x ∈ P.support) (S : Finset V) :
    (marks P S x hx).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right

lemma rank_zone (hx : x ∈ P.support) (S : Finset V) :
    x ∈ zone P S (marks P S x hx).card :=
  ⟨hx,Finset.card_le_card (Finset.erase_subset _ _),le_rfl⟩

lemma prev_zone (hx : x ∈ P.support) (hs : x ∈ S) :
    x ∈ zone P S ((marks P S x hx).card - 1) := by
  refine ⟨hx,?_,Nat.sub_le _ _⟩
  rw [Finset.card_erase_of_mem (rank_mem hx hs)]

lemma first_mark (P : G.Walk a b) (ha : a ∈ S) :
    (marks P S a P.start_mem_support).card = 1 := by
  simp [marks,ha]

lemma last_mark (h : P.IsPath) (hs : ∀ v ∈ S, v ∈ P.support) :
    (marks P S b P.end_mem_support).card = S.card := by
  unfold marks
  rw [take_end h,Finset.inter_eq_right.mpr (by simpa [Finset.subset_iff] using hs)]

lemma last_transfer (h : C.IsCycle) (hc : c ∈ S) (hx : x ∈ C.dropLast.support)
    (hn : c ≠ x) (he : (marks C.dropLast S x hx).card = S.card) :
    x ∈ zone C.tail S (S.card - 1) := by
  have hx' := (mem_dl h x).mp hx
  have ht := (mem_tl h x).mpr hx'
  have hmark : marks C.dropLast S x hx = S :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right he.ge
  have h0 : C.dropLast.takeUntil x hx = C.takeUntil x hx' := by
    have aux : ∀ {y : V} (u : G.Walk c y) (e : G.Adj y c) (hx : x ∈ u.support)
        (hx' : x ∈ (u.concat e).support), u.takeUntil x hx = (u.concat e).takeUntil x hx' := by
      intro y u e hx hx'
      exact (takeUntil_append_of_mem_left u e.toWalk hx).symm
    have eq : ∀ (Q : G.Walk c c) (_ : Q = C), ∀ hq : x ∈ Q.support,
        C.dropLast.takeUntil x hx = Q.takeUntil x hq := by
      intro Q heq
      have e := adj_penultimate h.not_nil
      have hq : Q = C.dropLast.concat e := heq.trans (concat_dropLast e).symm
      clear heq
      subst Q
      intro hh
      exact aux _ _ _ _
    exact eq C rfl hx'
  have h1 : (C.takeUntil x hx').support = c :: (C.tail.takeUntil x ht).support := by
    cases C with
    | nil => exact (h.not_nil .nil).elim
    | cons e q => simp [takeUntil,hn]
  have hsub : S.erase c ⊆ marks C.tail S x ht := by
    intro v hv
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hv
    have hv' : v ∈ marks C.dropLast S x hx := hmark.symm ▸ hs
    simp [marks,h0,h1,hne] at hv'
    exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv'.1,hs⟩
  have hlu := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hc] at hlu
  have hlt : (marks C.tail S x ht).card < S.card := by
    have hh := rank_bound ht S
    by_contra! hn'
    have h2 : c ∈ marks C.tail S x ht := by
      rw [Finset.eq_of_subset_of_card_le (show marks C.tail S x ht ⊆ S from
        Finset.inter_subset_right) hn']
      exact hc
    have hq := h.isPath_tail
    have h3 : ((C.tail.takeUntil x ht).append (C.tail.dropUntil x ht)).IsPath := by
      rwa [take_spec]
    have h4 : c ∈ (C.tail.takeUntil x ht).support := List.mem_toFinset.mp (Finset.mem_inter.mp h2).1
    exact h3.ne_of_mem_support_of_append hn h4 (C.tail.dropUntil x ht).end_mem_support rfl
  exact ⟨ht,le_trans (Finset.card_le_card (Finset.erase_subset _ _)) (by omega),hlu⟩
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {C : G.Walk c c} {p : G.Walk x z}
  {S : Finset V} [DecidableEq V] {i j : ℕ}

def Hits (P : G.Walk a b) (C : G.Walk c c) (S : Finset V) (i : ℕ) (D : Finset V) : Prop :=
  ∀ x ∈ zone P S i, ∀ y ∈ C.support, ∀ p : G.Walk x y,
    Clean P C p → x ≠ y → ∃ v ∈ D, v ∈ p.support

lemma inner_site (h : C.IsCycle) (hc : c ∈ S) (ht : 3 ≤ S.card)
    (hx : x ∈ C.support) (hxs : x ∈ S) (hn : c ≠ x) :
    ∃ j ∈ Finset.Ico 2 S.card, x ∈ zone C.dropLast S j := by
  have hx' := (mem_dl h x).mpr hx
  have hle := rank_bound hx' S
  have hp := Finset.card_pos.mpr (show (marks C.dropLast S x hx').Nonempty from
    ⟨x,rank_mem hx' hxs⟩)
  have hne : (marks C.dropLast S x hx').card ≠ 1 := fun he =>
    hn (rank_inj h.isPath_dropLast C.dropLast.start_mem_support hx' hc hxs
      ((first_mark C.dropLast hc).trans he.symm))
  by_cases hh : (marks C.dropLast S x hx').card < S.card
  · exact ⟨_,Finset.mem_Ico.mpr ⟨by omega,hh⟩,rank_zone hx' S⟩
  · exact ⟨_,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,prev_zone hx' hxs⟩

lemma row_aux [Fintype V]
    (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (k : C.IsCycle) (km : ∀ (v : V) (D : G.Walk v v), D.IsCycle → D.length ≤ C.length)
    (cl : 3 ≤ C.length)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hc : c ∈ S) (hu : c ∈ zone P S i) (r : ℕ)
    (hr : 3 ≤ S.card → 2 < r → ∃ s ∈ S, s ≠ c ∧ s ∈ zone P S i)
    (hr' : r ≤ 3) : ∃ D : Finset V, D.card ≤ S.card - r ∧ Hits P C S i D := by
  classical
  let R := C.dropLast
  let T := C.tail
  have hR : R.IsPath := k.isPath_dropLast
  have hT : T.IsPath := k.isPath_tail
  have rm : ∀ Q : G.Walk c C.penultimate, Q.IsPath → Q.length ≤ R.length :=
    edge_max (adj_penultimate k.not_nil) (length_dropLast_add_one k.not_nil) cl km
  have tm : ∀ Q : G.Walk C.snd c, Q.IsPath → Q.length ≤ T.length :=
    edge_max (adj_snd k.not_nil) (C.length_tail_add_one k.not_nil) cl km
  have sr : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S :=
    fun v h1 h2 => (hs v).mpr ⟨h1,(mem_dl k v).mp h2⟩
  have st : ∀ v, v ∈ P.support → v ∈ T.support → v ∈ S :=
    fun v h1 h2 => (hs v).mpr ⟨h1,(mem_tl k v).mp h2⟩
  let J := (Finset.Ico 2 S.card).filter
    fun j => ¬ ∃ s ∈ S, s ∈ zone P S i ∧ s ∈ zone R S j
  have hJ : J.card ≤ S.card - r := by
    have hh : J ⊆ Finset.Ico 2 S.card := Finset.filter_subset _ _
    have hle := Finset.card_le_card hh
    rw [Nat.card_Ico] at hle
    by_cases h3 : 3 ≤ S.card
    · by_cases h2 : 2 < r
      · obtain ⟨s,hss,hn,hu⟩ := hr h3 h2
        obtain ⟨j,hj,hz⟩ := inner_site k hc h3 ((hs s).mp hss).2 hss hn.symm
        have hlt := Finset.card_lt_card (show J ⊂ Finset.Ico 2 S.card from
          ⟨hh,fun e => (Finset.mem_filter.mp (e hj)).2 ⟨s,hss,hu,hz⟩⟩)
        rw [Nat.card_Ico] at hlt
        omega
      · omega
    · omega
  choose f hf using fun j => op3440_zone_pair_blocker h hm hR rm sr i j
  refine ⟨J.image f,Finset.card_image_le.trans hJ,?_⟩
  intro x hx y hy p hp hn
  have pr : Clean P R p :=
    ⟨hp.1,hp.2.1,fun v hv hw => hp.2.2 _ hv ((mem_dl k _).mp hw)⟩
  have yr := (mem_dl k y).mpr hy
  let j := (marks R S y yr).card
  have yj : y ∈ zone R S j := rank_zone yr S
  have hyc : c ≠ y := by
    intro he
    exact hp.right hn (he ▸ ((hs c).mp hc).1)
  have hlo : 2 ≤ j := by
    have hj : 0 < j := Finset.card_pos.mpr
      ⟨c,Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (R.takeUntil y yr).start_mem_support,hc⟩⟩
    by_contra! hle
    have h1 : c ∈ zone R S j := by
      have he : j = (marks R S c R.start_mem_support).card := by rw [first_mark R hc]; omega
      rw [he]
      exact rank_zone _ _
    exact no_incident h hm hR rm sr hx yj hu h1 pr hn
  have hhi : j < S.card := by
    by_contra! hle
    have he : j = S.card := le_antisymm (rank_bound yr S) hle
    have yt := last_transfer k hc yr hyc he
    have hct : c ∈ zone T S (S.card - 1) := by
      have hw := prev_zone T.end_mem_support hc
      rw [last_mark hT (fun v hv => (mem_tl k v).mpr ((hs v).mp hv).2)] at hw
      exact hw
    have pt : Clean P T p :=
      ⟨hp.1,hp.2.1,fun v hv hw => hp.2.2 _ hv ((mem_tl k _).mp hw)⟩
    exact no_incident h hm hT tm st hx yt hu hct pt hn
  have hj : j ∈ J := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo,hhi⟩,?_⟩
    rintro ⟨s,-,hs1,hs2⟩
    exact no_incident h hm hR rm sr hx yj hs1 hs2 pr hn
  exact ⟨f j,Finset.mem_image_of_mem _ hj,hf j x hx y yj p pr hn⟩
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {C : G.Walk c c} {p : G.Walk x z}
  {S : Finset V} [DecidableEq V] {i j : ℕ}

lemma zone_sites (h : P.IsPath) (hs : ∀ v ∈ S, v ∈ P.support) (i : ℕ)
    (hi : 1 ≤ i) (hj : i ≤ S.card) :
    ∃ v ∈ S, v ∈ zone P S (i-1) ∧ v ∈ zone P S i ∧
      ∃ hv : v ∈ P.support, (marks P S v hv).card = i := by
  let f : S → ℕ := fun v => (marks P S v (hs v v.2)).card
  have he : Finset.univ.image f = Finset.Icc 1 S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨v,-,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨_,rank_mem _ v.2⟩,rank_bound _ _⟩
    · have hi : Function.Injective f := fun u v e =>
        Subtype.ext (rank_inj h _ _ u.2 v.2 e)
      rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe,Nat.card_Icc]
      omega
  obtain ⟨v,-,hv⟩ := Finset.mem_image.mp (show i ∈ Finset.univ.image f by
    rw [he]; exact Finset.mem_Icc.mpr ⟨hi,hj⟩)
  subst i
  exact ⟨v,v.2,prev_zone _ v.2,rank_zone _ _,hs _ v.2,rfl⟩

lemma row [Fintype V]
    (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (k : C.IsCycle) (km : ∀ (v : V) (D : G.Walk v v), D.IsCycle → D.length ≤ C.length)
    (cl : 3 ≤ C.length) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hu : 0 < S.card) (hi : i ≤ S.card) :
    ∃ D : Finset V, D.card ≤ (if i = 0 ∨ i = S.card then S.card - 2 else S.card - 3)
      ∧ Hits P C S i D := by
  let r := if i = 0 ∨ i = S.card then 2 else 3
  have h1 := fun v (hv : v ∈ S) => ((hs v).mp hv).1
  have hh : ∃ s ∈ S, s ∈ zone P S i ∧ (3 ≤ S.card → 2 < r →
      ∃ t ∈ S, t ≠ s ∧ t ∈ zone P S i) := by
    by_cases hi0 : i = 0
    · obtain ⟨s,hs,hz,-⟩ := zone_sites h h1 1 le_rfl hu
      exact ⟨s,hs,by simpa [hi0] using hz,by simp [r,hi0]⟩
    obtain ⟨s,hs,-,hz,hv,hr⟩ := zone_sites h h1 i (by omega) hi
    refine ⟨s,hs,hz,fun _ h2 => ?_⟩
    have hn : i ≠ S.card := by intro he; simp [r,he] at h2
    obtain ⟨t,ht,htz,-,hw,hr'⟩ := zone_sites h h1 (i+1) (by omega) (by omega)
    refine ⟨t,ht,?_,by simpa using htz⟩
    intro he
    subst t
    omega
  obtain ⟨s,hss,hz,h2⟩ := hh
  have hsc := ((hs s).mp hss).2
  let Q := C.rotate s hsc
  have hq : Q.IsCycle := k.rotate hsc
  have eq : Q.length = C.length := length_rotate _ _ _
  have hmem : ∀ v, v ∈ Q.support ↔ v ∈ C.support := fun v => mem_support_rotate_iff _ _ _
  have hqs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ Q.support := by simp only [hmem,hs,implies_true]
  obtain ⟨D,hD,hd⟩ := row_aux h hm hq (fun v p hp => (km v p hp).trans_eq eq.symm)
    (by omega) hqs hss hz r h2 (by unfold r; split <;> omega)
  refine ⟨D,?_,?_⟩
  · split <;> rename_i he <;> simpa [r,he] using hD
  · intro x hx y hy p hp hn
    exact hd x hx y ((hmem y).mpr hy) p
      ⟨hp.1,hp.2.1,fun v hv hw => hp.2.2 v hv ((hmem v).mp hw)⟩ hn

lemma time_to_hit {A B : Set V} {p : G.Walk x y} (hx : x ∈ A) (hy : y ∈ B)
    (hne : ∀ u ∈ p.support, u ∈ A → u ∉ B) :
    ∃ x' ∈ A, ∃ y' ∈ B, ∃ q : G.Walk x' y', q.support ⊆ p.support ∧ q.IsPath ∧ x' ≠ y' ∧
      (∀ v ∈ q.support, v ∈ A → v = x') ∧ (∀ v ∈ q.support, v ∈ B → v = y') := by
  obtain ⟨y',hy',q,r,rfl,hq⟩ := prefix_hit (p := p) B ⟨y,p.end_mem_support,hy⟩
  obtain ⟨x',hx',m,n,he,hm⟩ := prefix_hit (p := q.reverse) A
    ⟨x,q.reverse.end_mem_support,hx⟩
  have hsub : m.reverse.bypass.support ⊆ m.support := by
    intro v hv
    simpa using m.reverse.support_bypass_subset_support hv
  have hsub' : m.support ⊆ q.support := by
    intro v hv
    have ht : v ∈ q.reverse.support := by rw [he]; exact support_subset_support_append_left _ _ hv
    simpa using ht
  have ht : m.reverse.bypass.support ⊆ (q.append r).support :=
    fun _ h => support_subset_support_append_left _ _ (hsub' (hsub h))
  refine ⟨x',hx',y',hy',_,ht,m.reverse.bypass_isPath,?_,fun _ h => hm _ (hsub h),
    fun _ h => hq _ (hsub' (hsub h))⟩
  intro h
  exact hne x' (ht m.reverse.bypass.start_mem_support) hx' (h.symm ▸ hy')

lemma separator_le [Fintype V] {k : ℕ} (hG : simple_graph_is_k_connected G k)
    (hp : k ≤ P.support.toFinset.card) (hc : k ≤ C.support.toFinset.card)
    (D : Finset V) (hs : ∀ v, v ∈ P.support → v ∈ C.support → v ∈ D)
    (hh : ∀ x ∈ P.support, ∀ y ∈ C.support, ∀ p : G.Walk x y, Clean P C p → x ≠ y →
      ∃ v ∈ D, v ∈ p.support) : k ≤ D.card := by
  by_contra! hn
  have exist : ∀ l : List V, k ≤ l.toFinset.card → ∃ x ∈ l, x ∉ D := by
    intro l hl
    by_contra! h
    have : l.toFinset ⊆ D := fun v hv => h v (List.mem_toFinset.mp hv)
    exact hn.not_ge (hl.trans (Finset.card_le_card this))
  obtain ⟨x,hx,hxd⟩ := exist _ hp
  obtain ⟨y,hy,hyd⟩ := exist _ hc
  let U := (D : Set V)ᶜ
  let f : (G.induce U) →g G := (Embedding.induce U).toHom
  obtain ⟨q⟩ := (hG.2 D hn).preconnected ⟨x,hxd⟩ ⟨y,hyd⟩
  let p : G.Walk x y := q.map f
  have havoid : ∀ v ∈ p.support, v ∉ D := by
    intro v hv
    have hv : v ∈ q.support.map f := (congrArg (fun l : List V => v ∈ l) (Walk.support_map f q)).mp hv
    obtain ⟨v,-,rfl⟩ := List.mem_map.mp hv
    exact v.2
  obtain ⟨x',hx',y',hy',q',hsub,hq',hne,h1,h2⟩ :=
    time_to_hit (A := {v | v ∈ P.support}) (B := {v | v ∈ C.support}) (p := p) hx hy
      (fun v hv hu hw => havoid v hv (hs v hu hw))
  obtain ⟨v,hv,hw⟩ := hh x' hx' y' hy' q' ⟨hq',h1,h2⟩ hne
  exact havoid v (hsub hw) hv
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b c : V}
  {P : G.Walk a b} {C : G.Walk c c}
  {S : Finset V} [DecidableEq V]

lemma not_empty {k : ℕ} (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    (hp : k ≤ P.support.toFinset.card) (hc : k ≤ C.support.toFinset.card)
    (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (hC : C.IsCycle) (km : ∀ (v : V) (D : G.Walk v v), D.IsCycle → D.length ≤ C.length)
    (cl : 3 ≤ C.length) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) :
    0 < S.card := by
  by_contra! hn
  have rm : ∀ Q : G.Walk c C.penultimate, Q.IsPath → Q.length ≤ C.dropLast.length :=
    edge_max (adj_penultimate hC.not_nil) (length_dropLast_add_one hC.not_nil) cl km
  obtain ⟨z,hz⟩ := op3440_zone_pair_blocker h hm hC.isPath_dropLast rm
    (S := S) (fun v ha hb => (hs v).mpr ⟨ha,(mem_dl hC v).mp hb⟩) 0 0
  have hzone : ∀ {u v : V} (Q : G.Walk u v) (x : V), x ∈ Q.support → x ∈ zone Q S 0 := by
    intro u v Q x hx
    have he : (marks Q S x hx).card = 0 := Nat.eq_zero_of_le_zero ((rank_bound hx _).trans hn)
    simpa [he] using rank_zone hx S
  have he : k ≤ ({z} : Finset V).card := by
    apply separator_le hG hp hc
    · intro v h1 h2
      have ht := Finset.card_pos.mpr (show S.Nonempty from ⟨v,(hs v).mpr ⟨h1,h2⟩⟩)
      omega
    intro x hx y hy p hq hne
    exact ⟨z,by simp,hz x (hzone P x hx) y (hzone _ y ((mem_dl hC y).mpr hy)) p
      ⟨hq.1,hq.2.1,fun v hv hw => hq.2.2 v hv ((mem_dl hC v).mp hw)⟩ hne⟩
  simp at he
  omega

lemma combine_rows {k : ℕ} (hG : simple_graph_is_k_connected G k)
    (hp : k ≤ P.support.toFinset.card) (hc : k ≤ C.support.toFinset.card)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : 0 < S.card)
    (h : ∀ i ≤ S.card, ∃ D : Finset V,
      D.card ≤ (if i = 0 ∨ i = S.card then S.card - 2 else S.card - 3) ∧ Hits P C S i D) :
    k ≤ S.card + 2 * (S.card - 2) + (S.card-1) * (S.card-3) := by
  classical
  obtain ⟨L,hL,hl⟩ := h 0 (Nat.zero_le _)
  obtain ⟨R,hR,hr⟩ := h S.card le_rfl
  simp at hL hR
  let J := Finset.Ico 1 S.card
  have hh : ∀ i, ∃ D : Finset V, D.card ≤ S.card - 3 ∧ (i ∈ J → Hits P C S i D) := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
      obtain ⟨D,hD,hd⟩ := h i h2.le
      rw [if_neg (by omega)] at hD
      exact ⟨D,hD,fun _ => hd⟩
    · exact ⟨∅,by simp,by simp [hi]⟩
  choose f hf hg using hh
  have hsum : (J.biUnion f).card ≤ (S.card-1) * (S.card-3) := by
    apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum (s := J) (fun i _ => hf i)).trans (by simp [J,Nat.card_Ico])
  have hk : k ≤ (S ∪ L ∪ R ∪ J.biUnion f).card := by
    apply separator_le hG hp hc
    · intro v h1 h2
      simp [hs,h1,h2]
    intro x hx y hy p hq hn
    let i := (marks P S x hx).card
    have hi : i ≤ S.card := rank_bound hx S
    have hz : x ∈ zone P S i := rank_zone hx S
    rcases eq_or_ne i 0 with e|e
    · rw [e] at hz
      obtain ⟨v,hv,hw⟩ := hl x hz y hy p hq hn
      exact ⟨v,by simp [hv],hw⟩
    rcases hi.eq_or_lt with he|he
    · rw [he] at hz
      obtain ⟨v,hv,hw⟩ := hr x hz y hy p hq hn
      exact ⟨v,by simp [hv],hw⟩
    have hJ : i ∈ J := Finset.mem_Ico.mpr ⟨by omega,he⟩
    obtain ⟨v,hv,hw⟩ := hg i hJ x hz y hy p hq hn
    exact ⟨v,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hJ,hv⟩),hw⟩
  have := Finset.card_union_le S L
  have := Finset.card_union_le (S ∪ L) R
  have := Finset.card_union_le (S ∪ L ∪ R) (J.biUnion f)
  omega
end OP3440

theorem op3440_fixed_path_cycle_separator_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ D : G.Walk u v, D.IsPath → D.length ≤ P.length)
    (hp : k ≤ P.length + 1)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length) :
    let t := {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard
    k ≤ t + 2 * (t - 2) + (t - 1) * (t - 3) := by
  classical
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hs : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hs]
  have hl := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hCmax
  have hp' : k ≤ P.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hP.support_nodup,SimpleGraph.Walk.length_support]
    exact hp
  have hc' : k ≤ C.support.toFinset.card := by
    have he : C.support.toFinset = C.dropLast.support.toFinset := by
      ext x
      simp only [List.mem_toFinset,OP3440.mem_dl hC]
    rw [he,List.toFinset_card_of_nodup hC.isPath_dropLast.support_nodup,
      SimpleGraph.Walk.length_support,SimpleGraph.Walk.length_dropLast_add_one hC.not_nil]
    omega
  have ht := OP3440.not_empty hk hG hp' hc' hP hPmax hC hCmax (by omega) hs
  dsimp only
  rw [heq]
  exact OP3440.combine_rows hG hp' hc' hs ht
    (fun _ hi => OP3440.row hP hPmax hC hCmax (by omega) hs ht hi)
