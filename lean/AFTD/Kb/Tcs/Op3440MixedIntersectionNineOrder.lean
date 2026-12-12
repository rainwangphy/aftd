import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionOrder
import AFTD.Kb.Tcs.Op3440MixedIntersectionSmallOrder
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F

/-!
# op3440_mixed_intersection_nine_order

Topic: graphs   Node: 133ff0979cd0

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. Mixed analogue of the range studied for two cycles in arXiv:2611.07145. The endpoint rotations and the count of all possible positions immediately following three exterior vertices use the detour structure.

For any integer k ≥ 14, consider a finite simple k-connected graph G with strictly fewer than 9k−28 vertices. Then each longest simple path of G and each longest simple cycle of G have at least k common vertices. Both lengths are maximized over all choices of endpoints and base vertex respectively.
-/

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c w x y z : V}
  {P : G.Walk a b} {C : G.Walk c c} {k : ℕ} {S : Finset V}

def Light (C : G.Walk c c) : Prop :=
  ∀ ⦃w x y z⦄, w ∉ C.support → x ∉ C.support → y ∉ C.support → z ∉ C.support →
    G.Adj w x → G.Adj x y → G.Adj y z → w ≠ y → x ≠ z → w ≠ z → False

lemma no_four (hk : 4 ≤ k) (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (hc : C.length < 5*(k-3)) : Light C := by
  intro w x y z hw hx hy hz hf hg he h1 h2 h3
  have hq : (cons hf (cons hg he.toWalk)).IsPath := by
    rw [cons_isPath_iff,cons_isPath_iff]
    simp [hf.ne,hg.ne,he.ne,h1,h2,h3]
  have h0 := op3440_external_path_circumference G k (by omega) hG C hC hmax _ hq
    (by intro v hv; simp at hv; rcases hv with rfl|rfl|rfl|rfl <;> assumption) (by simp; omega)
  simp only [length_cons,Adj.toWalk,length_nil] at h0
  omega

lemma cut_escape (hG : simple_graph_is_k_connected G k) (ht : S.card < k)
    {U : Set V} (hx : x ∈ U) (hxs : x ∉ S) (hy : y ∉ U) (hys : y ∉ S)
    (h : ∀ u ∈ U, ∀ v, G.Adj u v → v ∉ S → v ∈ U) : False := by
  obtain ⟨p,hp⟩ := within_cut hG ht x hxs y hys
  have hh : ∀ (a b : V) (q : G.Walk a b), (∀ z ∈ q.support, z ∉ S) → a ∈ U → b ∈ U := by
    intro a b q
    induction q with
    | nil => exact fun _ h => h
    | @cons a b c e q ih =>
      intro hq ha
      have hv : ∀ z ∈ q.support, z ∉ S := fun _ hz => hq _ (List.mem_cons_of_mem _ hz)
      exact ih hv (h _ ha _ e (hv _ q.start_mem_support))
  exact hy (hh _ _ p hp hx)

lemma leaf_adj {b' : V} (hG : simple_graph_is_k_connected G k)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) (ha : a ∉ C.support) (h1 : ∀ z, G.Adj a z → z ∉ C.support → z = b') :
    ∀ x ∈ S, G.Adj a x := by
  classical
  intro x hx
  by_contra hn
  have hsub : univ.filter (G.Adj a) ⊆ insert b' (S.erase x) := by
    intro v hv
    have he := (mem_filter.mp hv).2
    by_cases hvc : v ∈ C.support
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hn (e ▸ he),
        (hs _).mpr ⟨h.closed _ he,hvc⟩⟩)
    · exact mem_insert.mpr (.inl (h1 v he hvc))
  have hh := (Linear.min_deg hG a).trans ((card_le_card hsub).trans (card_insert_le _ _))
  have := card_erase_add_one hx
  omega

lemma Light.third (h : Light C) (hx : x ∉ C.support) (hy : y ∉ C.support) (hz : z ∉ C.support)
    (e : G.Adj x y) (f : G.Adj y z) (hn : x ≠ z)
    (hw : w ∉ C.support) (g : G.Adj x w) : w = y ∨ w = z := by
  by_contra! hh
  exact h hw hx hy hz g.symm e f hh.1 hn hh.2

lemma Light.leaf (h : Light C) (hx : x ∉ C.support) (hy : y ∉ C.support) (hz : z ∉ C.support)
    (e : G.Adj x y) (f : G.Adj y z) (hn : x ≠ z) (hg : ¬ G.Adj x z)
    (hw : w ∉ C.support) (g : G.Adj y w) :
    ∀ t, G.Adj w t → t ∉ C.support → t = y := by
  intro t ht htc
  by_cases h1 : w = x
  · subst w
    exact (h.third hx hy hz e f hn htc ht).resolve_right (fun he => hg (he ▸ ht))
  by_cases h2 : w = z
  · subst w
    exact (h.third hz hy hx f.symm e.symm hn.symm htc ht).resolve_right
      (fun he => hg (he ▸ ht.symm))
  by_contra hty
  by_cases htx : t = x
  · subst t
    exact h hx hw hy hz ht.symm g.symm f e.ne h2 hn
  exact h htc hw hy hx ht.symm g.symm e.symm hty h1 htx

lemma Detour.change {Q : G.Walk x y} (h : Detour P) (hq : Q.IsPath) (he : P.length = Q.length) :
    Detour Q := ⟨hq,fun _ _ _ h' => (h.2 _ _ _ h').trans_eq he⟩

lemma finish_after {e : G.Adj a x} {p : G.Walk x b}
    (h : Detour (cons e p)) (hy : y ∉ (cons e p).support) (f : G.Adj y x) :
    ∀ z, G.Adj y z → z ∈ p.support := by
  have hq := h.change ((cons_isPath_iff f p).mpr
    ⟨((cons_isPath_iff ..).mp h.1).1,fun hw => hy (List.mem_cons_of_mem _ hw)⟩) (by simp)
  intro z hz
  exact (List.mem_cons.mp (hq.closed _ hz)).resolve_left hz.ne.symm

lemma close_adjacent (hC : C.IsCycle)
    (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (hx : x ∉ C.support) (hy : y ∉ C.support) (hw : w ∈ C.support)
    (e : G.Adj x y) (g : G.Adj y w)
    (hn : ∀ v ∈ C.support, G.Adj w v → G.Adj x v) : False := by
  let Q := C.rotate w hw
  have hq : Q.IsCycle := hC.rotate hw
  have he : Q.length = C.length := length_rotate .. 
  have hm : ∀ v ∈ Q.tail.support, v ∈ C.support := fun v hv =>
    (mem_support_rotate_iff ..).mp ((mem_tl hq v).mp hv)
  have h1 : (cons g Q.tail.reverse).IsPath := (cons_isPath_iff ..).mpr
    ⟨hq.isPath_tail.reverse,fun h => hy (hm _ (by simpa only [support_reverse,List.mem_reverse] using h))⟩
  have h2 := (cons_isPath_iff e (cons g Q.tail.reverse)).mpr
    ⟨h1,fun h => ((List.mem_cons.mp h).elim e.ne (fun h => hx (hm _ (by simpa only [support_reverse,List.mem_reverse] using h))))⟩
  have h3 := hn Q.snd (hm _ Q.tail.start_mem_support) (adj_snd hq.not_nil)
  have h4 := length_tail_add_one hq.not_nil
  have h5 := hmax _ _ ((cons_isCycle_iff _ h3.symm).mpr ⟨h2,
    op3440_closing_edge_not_mem_edges _ h2 (by simp)⟩)
  simp only [length_cons,length_reverse] at h5
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c w x y z : V}
  {P : G.Walk a b} {C : G.Walk c c} {k : ℕ} {S : Finset V}

lemma close_leaf {e : G.Adj a x} {p : G.Walk x b}
    (h : Detour (cons e p))
    (hs : ∀ v, v ∈ S ↔ v ∈ (cons e p).support ∧ v ∈ C.support)
    (ha : ∀ v ∈ S, G.Adj a v)
    (hz : z ∈ (cons e p).support) (hzx : z ≠ x)
    (hl : ∀ t, G.Adj z t → t ∉ C.support → t = x) :
    ClosedAt (cons e p) z := by
  by_cases hza : z = a
  · subst z
    exact h.closed
  by_cases hzb : z = b
  · subst z
    exact fun _ hv => by simpa only [support_reverse,List.mem_reverse] using h.rev.closed _ hv
  have hzp := (List.mem_cons.mp hz).resolve_left hza
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hzp
  obtain ⟨t,f,r,rfl⟩ := exists_eq_cons_of_ne hzb r
  have ht : t ∈ (cons f r).support := List.mem_cons_of_mem _ r.start_mem_support
  have hc : t ∈ C.support := by
    by_contra hn
    have he := hl t f hn
    have hp := ((cons_isPath_iff ..).mp h.1).1
    exact hp.ne_of_mem_support_of_append f.ne.symm l.start_mem_support ht he.symm
  have hv := ha t ((hs t).mpr ⟨List.mem_cons_of_mem _
    (support_subset_support_append_right _ _ ht),hc⟩)
  exact turned (p := cons e l) (e := f) (q := r) h hv

lemma star {e : G.Adj a x} {f : G.Adj x y} {p : G.Walk y b}
    (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour (cons e (cons f p)))
    (hs : ∀ v, v ∈ S ↔ v ∈ (cons e (cons f p)).support ∧ v ∈ C.support)
    (ht : S.card < k) (hc : Light C)
    (ha : a ∉ C.support) (hx : x ∉ C.support) (hy : y ∉ C.support)
    (hn : a ≠ y) (hg : ¬ G.Adj a y)
    (hw : w ∈ C.support) (hw' : w ∉ (cons e (cons f p)).support) : False := by
  have ha' := leaf_adj hG h hs ht ha (fun z e' hz =>
    hc.leaf ha hx hy e f hn hg ha e.symm _ e' hz)
  let U : Set V := {v | v ∉ C.support ∧ (v = x ∨ G.Adj x v)}
  apply cut_escape (U := U) (x := x) (y := w) hG ht ⟨hx,.inl rfl⟩
    (fun h => hx ((hs _).mp h).2) (fun h => h.1 hw) (fun h => hw' ((hs _).mp h).1)
  intro u hu v huv hvs
  obtain ⟨hu,hux⟩ := hu
  have hb : v ∈ C.support → v ∉ (cons e (cons f p)).support :=
    fun hvc hvp => hvs ((hs _).mpr ⟨hvp,hvc⟩)
  rcases hux with rfl|hxu
  · refine ⟨?_,.inr huv⟩
    intro hv
    have hh := finish_after h (hb hv) huv.symm
    exact close_adjacent hC hmax ha hx hv e huv (fun z hz hvz => ha' _ ((hs _).mpr
      ⟨List.mem_cons_of_mem _ (hh _ hvz),hz⟩))
  have hl := hc.leaf ha hx hy e f hn hg hu hxu
  by_cases hvc : v ∈ C.support
  · have hvp := hb hvc
    by_cases hup : u ∈ (cons e (cons f p)).support
    · exact (hvp (close_leaf h hs ha' hup hxu.ne.symm hl _ huv)).elim
    exact (hvp (List.mem_cons_of_mem _
      (finish_after h hup hxu.symm _ huv))).elim
  exact ⟨hvc,.inl (hl _ huv hvc)⟩

lemma triangle {e : G.Adj a x} {f : G.Adj x y} {p : G.Walk y b}
    (hG : simple_graph_is_k_connected G k) (h : Detour (cons e (cons f p)))
    (hs : ∀ v, v ∈ S ↔ v ∈ (cons e (cons f p)).support ∧ v ∈ C.support)
    (ht : S.card < k) (hc : Light C)
    (ha : a ∉ C.support) (hx : x ∉ C.support) (hy : y ∉ C.support)
    (hn : a ≠ y) (hg : G.Adj a y)
    (hw : w ∈ C.support) (hw' : w ∉ (cons e (cons f p)).support) : False := by
  have hxc : ClosedAt (cons e (cons f p)) x :=
    turned (p := e.toWalk) (q := p) (e := f) h hg
  have hax : ∀ v ∈ ({a,x} : Set V), ∀ t, G.Adj v t →
      t ∈ S ∨ t ∈ ({a,x} : Set V) ∨ t = y := by
    intro v hv t ht
    rcases pair_mem hv with rfl|rfl
    · by_cases htc : t ∈ C.support
      · exact .inl ((hs _).mpr ⟨h.closed _ ht,htc⟩)
      exact .inr ((hc.third ha hx hy e f hn htc ht).imp_left (fun h => by simp [h]))
    · by_cases htc : t ∈ C.support
      · exact .inl ((hs _).mpr ⟨hxc _ ht,htc⟩)
      exact .inr ((hc.third hx ha hy e.symm hg f.ne htc ht).imp_left
        (fun h => by simp [h]))
  have hyc : ClosedAt (cons e (cons f p)) y := by
    by_cases he : y = b
    · subst b
      exact fun _ hv => by simpa only [support_reverse,List.mem_reverse] using h.rev.closed _ hv
    obtain ⟨s,g,p,rfl⟩ := exists_eq_cons_of_ne he p
    have hne := ((cons_isPath_iff ..).mp h.1).2
    have hne' := ((cons_isPath_iff ..).mp ((cons_isPath_iff ..).mp h.1).1).2
    have ha' : a ≠ s := fun he => hne (he.symm ▸ List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ p.start_mem_support))
    have hx' : x ≠ s := fun he => hne' (he.symm ▸ List.mem_cons_of_mem _ p.start_mem_support)
    have hsc : s ∈ C.support := by
      by_contra hsc
      exact hc ha hx hy hsc e f g hn hx' ha'
    have hss := (hs s).mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ p.start_mem_support)),hsc⟩
    have hu : G.Adj a s ∨ G.Adj x s := by
      by_contra! hno
      let D := insert y (S.erase s)
      have hD : D.card < k := by
        have := card_erase_add_one hss
        have := card_insert_le y (S.erase s)
        unfold D
        omega
      have hd : ∀ v, v ∉ C.support → v ≠ y → v ∉ D := by
        intro v hv h
        exact fun h' => hv ((hs _).mp (mem_of_mem_erase ((mem_insert.mp h').resolve_left h))).2
      apply cut_escape (U := {a,x}) (x := a) (y := w) hG hD (by simp) (hd _ ha hn)
        (by simp; grind) (by
          intro hwD
          rcases mem_insert.mp hwD with rfl|h'
          · exact hy hw
          exact hw' ((hs _).mp (mem_of_mem_erase h')).1)
      intro v hv t he hd
      rcases hax _ hv _ he with h'|h'|h'
      · have hts : t = s := by
          by_contra hne
          exact hd (mem_insert_of_mem (mem_erase.mpr ⟨hne,h'⟩))
        subst t
        rcases pair_mem hv with rfl|rfl
        · exact (hno.1 he).elim
        · exact (hno.2 he).elim
      · exact h'
      · exact (hd (mem_insert.mpr (.inl h'))).elim
    rcases hu with hu|hu
    · exact turned (p := cons e f.toWalk) (e := g) (q := p) h hu
    have hsub : ∀ v, v ∈ (cons e.symm (cons hg (cons g p))).support ↔
        v ∈ (cons e (cons f (cons g p))).support := by
      simp only [support_cons,List.mem_cons]
      tauto
    have h' := h.change (Q := cons e.symm (cons hg (cons g p))) (by
      apply IsPath.mk'
      have h0 := h.1.support_nodup
      simp only [support_cons,List.nodup_cons,List.mem_cons] at h0 ⊢
      grind) (by simp)
    exact fun _ hv => (hsub _).mp (turned (p := cons e.symm hg.toWalk) (e := g) (q := p) h' hu _ hv)
  apply cut_escape (U := {a,x,y}) (x := a) (y := w) hG ht (by simp)
    (fun h => ha ((hs _).mp h).2) (by simp; grind) (fun h => hw' ((hs _).mp h).1)
  intro v hv t he hn'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv ⊢
  rcases hv with heq|heq|heq <;> subst v
  · have := (hax a (by simp) t he).resolve_left hn'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at this
    tauto
  · have := (hax x (by simp) t he).resolve_left hn'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at this
    tauto
  · have ht' : t ∉ C.support := fun htc => hn' ((hs _).mpr ⟨hyc _ he,htc⟩)
    have hh := hc.third hy hx ha f.symm e.symm hn.symm ht' he
    tauto
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c x y z : V}
  {P : G.Walk a b} {C : G.Walk c c} {k : ℕ} {S : Finset V}

lemma rotate_at (h : Detour P) (hy : G.Adj a y) :
    ∃ (x : V) (Q : G.Walk x b), Detour Q ∧ Q.length = P.length ∧
      (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧ pos P x + 1 = pos P y ∧
      ∀ i < pos P y, Q.getVert i = P.getVert (pos P y - 1 - i) := by
  obtain ⟨l,q,rfl⟩ := mem_support_iff_exists_append.mp (h.closed y hy)
  obtain ⟨x,e,p,he⟩ := exists_eq_cons_of_ne hy.ne.symm l.reverse
  have he' : l = p.reverse.append e.symm.toWalk := by
    rw [← reverse_reverse l,he,reverse_cons]
  subst l
  have he : (p.reverse.append e.symm.toWalk).append q = p.reverse.append (cons e.symm q) :=
    (append_assoc ..).symm
  rw [he] at h ⊢
  let r := p.reverse
  have hd : r.support.Disjoint q.support := by
    intro v hv hw
    have hn : v ≠ x := fun h' =>
      ((cons_isPath_iff e.symm q).mp h.1.of_append_right).2 (h' ▸ hw)
    exact h.1.ne_of_mem_support_of_append hn hv (List.mem_cons_of_mem _ hw) rfl
  have hq : (cons hy q).IsPath :=
    (cons_isPath_iff ..).mpr ⟨((cons_isPath_iff ..).mp h.1.of_append_right).1,hd r.start_mem_support⟩
  have ht : (r.reverse.append (cons hy q)).IsPath := by
    apply join (show r.IsPath from h.1.of_append_left).reverse hq
    intro v hv hw
    rw [support_reverse,List.mem_reverse] at hv
    exact (List.mem_cons.mp hw).resolve_right (hd hv)
  have hl : (r.reverse.append (cons hy q)).length = (r.append (cons e.symm q)).length := by simp
  have hx := pos_prefix r (cons e.symm q) h.1.of_append_left
  have hy' : pos (r.append (cons e.symm q)) y = r.length + 1 := by
    have hs : ((r.append e.symm.toWalk).append q).IsPath := by rw [he]; exact h.1
    have := pos_prefix _ q hs.of_append_left
    rw [show (r.append e.symm.toWalk).append q = _ from he] at this
    simpa using this
  refine ⟨x,_,h.change ht hl.symm,hl,?_,?_,?_⟩
  · intro v
    change v ∈ (r.reverse.append (cons hy q)).support ↔ v ∈ (r.append (cons e.symm q)).support
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse,support_cons,List.mem_cons]
    have := r.start_mem_support
    have := r.end_mem_support
    grind
  · exact (congrArg (· + 1) hx).trans hy'.symm
  · intro i hi
    change (r.reverse.append (cons hy q)).getVert i =
      (r.append (cons e.symm q)).getVert (pos (r.append (cons e.symm q)) y - 1 - i)
    change i < pos (r.append (cons e.symm q)) y at hi
    rw [hy'] at hi ⊢
    rw [getVert_append',getVert_append',length_reverse,if_pos (by omega),if_pos (by omega),
      getVert_reverse,Nat.add_sub_cancel]

lemma detour_out (hG : simple_graph_is_k_connected G k) (h : Detour P)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k) :
    ∃ (x : V) (Q : G.Walk x b), Detour Q ∧ Q.length = P.length ∧ x ∉ C.support ∧
      (∀ v, v ∈ Q.support ↔ v ∈ P.support) := by
  classical
  by_contra hn
  let F := S.image fun x => P.getVert (pos P x + 1)
  have hsub : univ.filter (G.Adj a) ⊆ F := by
    intro y hy
    have ha := (mem_filter.mp hy).2
    obtain ⟨x,Q,hq,hl,hv,hx,_⟩ := rotate_at h ha
    have hxc : x ∈ C.support := by
      by_contra hxc
      exact hn ⟨x,Q,hq,hl,hxc,hv⟩
    have hxs := (hs x).mpr ⟨(hv x).mp Q.start_mem_support,hxc⟩
    exact mem_image.mpr ⟨x,hxs,by rw [hx]; exact P.getVert_support_idxOf (h.closed y ha)⟩
  exact ht.not_ge (((Linear.min_deg hG a).trans (card_le_card hsub)).trans card_image_le)
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c w x y z : V}
  {P : G.Walk a b} {C : G.Walk c c} {k i j : ℕ} {S : Finset V}

lemma no_start (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) (hc : Light C) (hw : w ∈ C.support) (hw' : w ∉ P.support)
    (hl : 2 ≤ P.length) (ho : ∀ i ≤ 2, P.getVert i ∉ C.support) : False := by
  cases P with
  | nil => simp at hl
  | @cons a x b e p =>
    cases p with
    | nil => simp at hl
    | @cons x y b f p =>
      have hn : a ≠ y := fun he => ((cons_isPath_iff ..).mp h.1).2
        (List.mem_cons_of_mem _ (he.symm ▸ p.start_mem_support))
      have ha : a ∉ C.support := ho 0 (by decide)
      have hx : x ∉ C.support := ho 1 (by decide)
      have hy : y ∉ C.support := by simpa [getVert] using ho 2 (by decide)
      by_cases hxy : G.Adj a y
      · exact triangle hG h hs ht hc ha hx hy hn hxy hw hw'
      exact star hG hC hmax h hs ht hc ha hx hy hn hxy hw hw'

def Leader (P : G.Walk a b) (C : G.Walk c c) (y : V) : Prop :=
  y ∈ P.support ∧ 3 ≤ pos P y ∧ ∀ i, i < pos P y → pos P y ≤ i+3 → P.getVert i ∉ C.support

lemma leader_free (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) (hc : Light C) (hw : w ∈ C.support) (hw' : w ∉ P.support)
    (hl : 2 ≤ P.length) (hy : Leader P C y) : ¬ G.Adj a y := by
  intro he
  obtain ⟨z,Q,hq,heq,hm,_,hg⟩ := rotate_at h he
  have hs' : ∀ v, v ∈ S ↔ v ∈ Q.support ∧ v ∈ C.support := by simp only [hm,hs,implies_true]
  apply no_start hG hC hmax hq hs' ht hc hw (fun h => hw' ((hm _).mp h)) (by omega)
  intro i hi
  have := hy.2.1
  rw [hg i (by omega)]
  exact hy.2.2 _ (by omega) (by omega)

lemma leader_site (hp : P.IsPath) (hc : Light C) (hy : Leader P C y) : y ∈ C.support := by
  by_contra hn
  obtain ⟨hym,h3,ho⟩ := hy
  let i := pos P y - 3
  have he : i+3 = pos P y := by unfold i; omega
  have hl : i+3 ≤ P.length := by have := pos_lt P hym; omega
  have hv : P.getVert (i+3) = y := he.symm ▸ P.getVert_support_idxOf hym
  have hd : ∀ l r, l < r → r ≤ P.length → P.getVert l ≠ P.getVert r := by
    intro l r h1 h2 hh
    have := congrArg (pos P) hh
    rw [pos_get hp,pos_get hp] at this
    omega
  exact hc (ho i (by omega) (by omega)) (ho (i+1) (by omega) (by omega))
    (ho (i+2) (by omega) (by omega)) (show P.getVert (i+3) ∉ C.support by rwa [hv])
    (P.adj_getVert_succ (by omega)) (P.adj_getVert_succ (by omega)) (P.adj_getVert_succ (by omega))
    (hd _ _ (by omega) (by omega)) (hd _ _ (by omega) (by omega)) (hd _ _ (by omega) (by omega))

lemma few_others (h : P.IsPath) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) (hc : Light C) (hl : 4*(k-2) ≤ P.length) :
    ∃ E : Finset V, E.card ≤ 6 ∧ ∀ x, x ∈ E ↔ x ∈ S ∧ ¬ Leader P C x := by
  classical
  let F := S.filter (Leader P C)
  let K := S.biUnion (fun v => Icc (pos P v + 1) (pos P v + 3))
  have hk : K.card ≤ 3*S.card := by
    apply card_biUnion_le.trans
    simp [Nat.card_Icc,mul_comm]
  have hsub : Icc 0 P.length ⊆ range 3 ∪ K ∪ F.image (pos P) := by
    intro i hi
    have hl := (mem_Icc.mp hi).2
    by_cases h3 : i < 3
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr h3))
    by_cases h0 : i ∈ K
    · exact mem_union_left _ (mem_union_right _ h0)
    have he := pos_get h i
    rw [min_eq_left hl] at he
    have hf : Leader P C (P.getVert i) := by
      refine ⟨P.getVert_mem_support _,by omega,?_⟩
      intro j hj hj' hn
      have hjs := (hs _).mpr ⟨P.getVert_mem_support j,hn⟩
      exact h0 (mem_biUnion.mpr ⟨_,hjs,mem_Icc.mpr (by rw [pos_get h]; omega)⟩)
    have hv := (hs _).mpr ⟨P.getVert_mem_support _,leader_site h hc hf⟩
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨hv,hf⟩,he⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at h1
  have h2 := card_union_le (range 3) K
  rw [card_range] at h2
  have h3 : (F.image (pos P)).card ≤ F.card := card_image_le
  have hh : F ⊆ S := filter_subset _ _
  refine ⟨S \ F,?_,?_⟩
  · rw [card_sdiff_of_subset hh]
    omega
  intro x
  simp [F]
  tauto
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c w x y z : V}
  {P : G.Walk a b} {C : G.Walk c c} {k : ℕ} {S E : Finset V}

lemma succ_site (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hE : ∀ v, v ∈ E ↔ v ∈ S ∧ ¬ Leader P C v) (he : G.Adj a y)
    (hb : y ≠ b) (h1 : ∀ v, G.Adj y v → v ∉ C.support → v = a) :
    P.getVert (pos P y+1) ∈ E := by
  have hy := h.closed _ he
  have hl : pos P y < P.length :=
    lt_of_le_of_ne (by have := pos_lt _ hy; omega) (fun h0 => hb (idx hy P.end_mem_support
      (h0.trans (pos_last h.1).symm)))
  have hget : P.getVert (pos P y) = y := P.getVert_support_idxOf hy
  have hg : G.Adj y (P.getVert (pos P y+1)) := by
    have hh := P.adj_getVert_succ hl
    conv at hh => lhs; rw [hget]
    exact hh
  have hne : ∀ i, 0 < i → i ≤ P.length → P.getVert i ≠ a := by
    intro i hi hi' he
    have := congrArg (pos P) he
    rw [pos_get h.1,pos_first] at this
    omega
  refine (hE _).mpr ⟨(hs _).mpr ⟨P.getVert_mem_support _,Classical.byContradiction fun h =>
    hne _ (by omega) (by omega) (h1 _ hg h)⟩,?_⟩
  intro hf
  have hpos : pos P (P.getVert (pos P y+1)) = pos P y+1 := by
    rw [pos_get h.1,min_eq_left hl]
  have h2 := hf.2.1
  have hg' : G.Adj y (P.getVert (pos P y-1)) := by
    have hh := P.adj_getVert_succ (i := pos P y-1) (by omega)
    rw [Nat.sub_add_cancel (by omega),hget] at hh
    exact hh.symm
  exact hne _ (by omega) (by omega) (h1 _ hg' (hf.2.2 _ (by omega) (by omega)))

lemma many_neighbors (hk : 14 ≤ k) (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) (hc : Light C) (hw : w ∈ C.support) (hw' : w ∉ P.support)
    (hl : 4*(k-2) ≤ P.length) (ha : a ∉ C.support) : False := by
  classical
  obtain ⟨E,hE,he⟩ := few_others h.1 hs ht hc hl
  let D := univ.filter (G.Adj a)
  let U := D.filter (fun v => v ∉ C.support)
  have hD : k ≤ D.card := Linear.min_deg hG a
  have hsub : D ⊆ E ∪ U := by
    intro v hv
    have hadj := (mem_filter.mp hv).2
    by_cases hvc : v ∈ C.support
    · exact mem_union_left _ ((he _).mpr ⟨(hs _).mpr ⟨h.closed _ hadj,hvc⟩,
        fun hv => leader_free hG hC hmax h hs ht hc hw hw' (by omega) hv hadj⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,hvc⟩)
  have h0 := (card_le_card hsub).trans (card_union_le _ _)
  have hU : 8 ≤ U.card := by omega
  have hadj : ∀ y ∈ U, G.Adj a y := fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2
  have hleaf : ∀ y ∈ U, ∀ z, G.Adj y z → z ∉ C.support → z = a := by
    intro y hy z hz hz'
    by_contra hne
    have hx : ∃ x ∈ U, x ≠ y ∧ x ≠ z := by
      by_contra! hn
      have hsub : U ⊆ {y,z} := by
        intro x hx
        simp only [mem_insert,mem_singleton]
        by_cases he : x = y
        · exact .inl he
        · exact .inr (hn _ hx he)
      have hc' := (card_le_card hsub).trans (card_insert_le _ _)
      rw [card_singleton] at hc'
      omega
    obtain ⟨x,hx,hxy,hxz⟩ := hx
    exact hc (mem_filter.mp hx).2 ha (mem_filter.mp hy).2 hz' (hadj _ hx).symm
      (hadj _ hy) hz hxy (Ne.symm hne) hxz
  let g := fun y => P.getVert (pos P y+1)
  have hsub : (U.erase b).image g ⊆ E := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact succ_site h hs he (hadj _ hy) hne (hleaf _ hy)
  have hpos : ∀ v ∈ U.erase b, pos P (g v) = pos P v + 1 := by
    intro v hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    have hvm := h.closed _ (hadj _ hv)
    have hl := pos_lt _ hvm
    have hn : pos P v ≠ P.length := fun h0 =>
      hne (idx hvm P.end_mem_support (h0.trans (pos_last h.1).symm))
    unfold g
    rw [pos_get h.1,min_eq_left (by omega)]
  have hi : Set.InjOn g ↑(U.erase b) := by
    intro x hx y hy hxy
    have hh := congrArg (pos P) hxy
    rw [hpos x hx,hpos y hy] at hh
    exact idx (h.closed _ (hadj _ (mem_of_mem_erase hx)))
      (h.closed _ (hadj _ (mem_of_mem_erase hy))) (Nat.add_right_cancel hh)
  have h3 := card_le_card hsub
  rw [card_image_of_injOn hi] at h3
  have : U.card ≤ (U.erase b).card+1 := by
    by_cases hb : b ∈ U
    · exact (card_erase_add_one hb).symm.le
    rw [erase_eq_of_notMem hb]
    omega
  omega

lemma five_factor (hk : 14 ≤ k) (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) : 5*(k-3) ≤ C.length := by
  by_contra! hn
  have hl := four_factor (by omega) hG hC hmax h hs ht
  have hc := no_four (by omega) hG hC hmax hn
  have h1 := detour_strict (by omega) hG hC hmax h hs ht
  obtain ⟨x,Q,hq,hql,hx,hm⟩ := detour_out hG h hs ht
  have he : ∃ w ∈ C.support, w ∉ Q.support := by
    by_contra! hh
    have hsub : C.dropLast.support.toFinset ⊆ S := by
      intro v hv
      have hv := (mem_dl hC v).mp (List.mem_toFinset.mp hv)
      exact (hs v).mpr ⟨(hm _).mp (hh _ hv),hv⟩
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup hC.isPath_dropLast.support_nodup,length_support,
      length_dropLast_add_one hC.not_nil] at this
    omega
  obtain ⟨w,hw,hw'⟩ := he
  exact many_neighbors hk hG hC hmax hq (S := S) (by simp only [hm,hs,implies_true])
    ht hc hw hw' (by omega) hx
end OP3440.Fans

theorem op3440_mixed_intersection_nine_order {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 14 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (hn : Fintype.card V < 9*k-28) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  by_contra! ht
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hS]
  rw [heq] at ht
  have hf := OP3440.Fans.five_factor (P := P) (by omega) hG hC hCmax ⟨hP,hPmax⟩ hS ht
  have hp := OP3440.Fans.detour_strict (P := P) (by omega) hG hC hCmax ⟨hP,hPmax⟩ hS ht
  have h0 := OP3440.Fans.union_count hP hC hS
  omega
