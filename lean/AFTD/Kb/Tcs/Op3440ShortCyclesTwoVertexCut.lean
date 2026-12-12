import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Support

/-!
# op3440_short_cycles_two_vertex_cut

Topic: graphs   Node: 3b6cc5062f77

Provenance: helper lemma. Auxiliary vertex cut for OP-3440. Adapts the switching and zigzag construction of arXiv:2609.20724, Theorem 4.2, to intervals of a path inside an allowed set, using six ordered pairs.

Let G be a finite simple graph on vertices with decidable equality and T any vertex subset. Assume that every simple path contained in T whose last vertex is adjacent to its first has at most d vertices, including paths consisting of one edge. Let P be a simple path contained in T, numbering its vertices starting at zero. Suppose lo and hi are natural numbers with lo+11d+4 < hi and hi at most the length of P in edges. There exists a set of at most two vertices of G meeting every walk in T from a vertex of P at index at most lo to a vertex of P at index at least hi, including the walk endpoints as possible meeting points.
-/

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]
  {a b c d x y z w : V} {P : G.Walk a b} {Q : G.Walk c d}
  {lo hi : ℕ} {T : Set V}

lemma split_bounds {l : G.Walk a x} {m : G.Walk x y} {r : G.Walk y b}
    (h : ((l.append m).append r).IsPath) : Slice ((l.append m).append r) m := by
  refine ⟨h.of_append_left.of_append_right,pos_middle h,?_⟩
  intro z hz
  obtain ⟨f,g,rfl⟩ := mem_support_iff_exists_append.mp hz
  refine ⟨support_subset_support_append_left _ _
    (support_subset_support_append_right _ _ hz),?_⟩
  rw [append_assoc] at h ⊢
  have h1 := pos_middle h
  rw [← append_assoc (l.append f)] at h ⊢ h1
  have h2 := pos_middle h
  omega

lemma split_parts {l : G.Walk a x} {m : G.Walk x y} {r : G.Walk y b}
    (h : ((l.append m).append r).IsPath) :
    Slice ((l.append m).append r) l ∧ Slice ((l.append m).append r) m ∧
    Slice ((l.append m).append r) r := by
  refine ⟨?_,split_bounds h,?_⟩
  · rw [← append_assoc] at h ⊢
    exact split_bounds (l := .nil) (m := l) (r := m.append r) h
  · have h0 : (((l.append m).append r).append .nil).IsPath := by simpa
    simpa using split_bounds h0

lemma part {p : G.Walk x y} (h : Slice P p) (v : V) (hv : v ∈ p.support) :
    v ∈ P.support ∧ pos P x ≤ pos P v ∧ pos P v ≤ pos P y := h.2.2 v hv

lemma pref_suff {l : G.Walk a x} {r : G.Walk x b} (h : (l.append r).IsPath) :
    Slice (l.append r) l ∧ Slice (l.append r) r := by
  have h0 : ((l.append r).append .nil).IsPath := by simpa
  exact ⟨by simpa using (split_parts h0).1,by simpa using (split_parts h0).2.1⟩

lemma pos_bound (P : G.Walk a b) (hx : x ∈ P.support) : pos P x ≤ P.length := by
  rw [pos,← length_takeUntil _ hx]
  exact length_takeUntil_le_length _ _

lemma has_pos (P : G.Walk a b) (h : P.IsPath) (hb : hi ≤ P.length) :
    ∃ x ∈ P.support, pos P x = hi := by
  have hh := pos_prefix (P.take hi) (P.drop hi) (h.take hi)
  rw [append_take_drop_eq,take_length,min_eq_left hb] at hh
  exact ⟨_,P.getVert_mem_support hi,hh⟩

lemma idx_inside (P : G.Walk a b) (hx : x ∈ P.support) (he : pos P z = pos P x) : z = x := by
  have hz : z ∈ P.support := List.idxOf_lt_length_iff.mp (by
    change pos P z < _
    rw [he]
    exact List.idxOf_lt_length_of_mem hx)
  exact idx hz hx he

def toll (P : G.Walk a b) (p : G.Walk x y) : ℕ :=
  (p.darts.filter fun e => decide (pos P e.fst + 1 < pos P e.snd ∨
    pos P e.snd + 1 < pos P e.fst)).length

lemma toll_app {l : G.Walk x z} {r : G.Walk z y} :
    toll P (l.append r) = toll P l + toll P r := by
  simp [toll,darts_append]

lemma toll_zero (h : P.IsPath) : toll P P = 0 := by
  have hnone : ∀ e ∈ P.darts, ¬(pos P e.fst + 1 < pos P e.snd ∨
      pos P e.snd + 1 < pos P e.fst) := by
    intro e he
    have hs : e.adj.toWalk.IsSubwalk P := by
      apply (isSubwalk_toWalk_adj_iff_mem_darts P).mpr
      exact he
    obtain ⟨l,r,rfl⟩ := hs
    have hh := pos_middle h
    simp at hh
    omega
  simpa [toll,List.filter_eq_nil_iff] using hnone

lemma toll_rev {q : G.Walk x y} (ht : toll P q = 0) : toll P q.reverse = 0 := by
  simp only [toll,List.length_eq_zero_iff,List.filter_eq_nil_iff] at ht ⊢
  intro e he
  simpa [or_comm] using ht _ (mem_darts_reverse.mp he)

lemma toll_side {q : G.Walk x y} (ht : toll P q = 0)
    (hz : z ∈ P.support) (ha : z ∉ q.support) :
    pos P x < pos P z ↔ pos P y < pos P z := by
  induction q with
  | nil => exact Iff.rfl
  | @cons u v w e q ih =>
    have h1 : pos P u ≠ pos P z := fun he => ha (List.mem_cons.mpr (.inl (idx_inside P hz he).symm))
    have h2 : z ∉ q.support := fun hv => ha (List.mem_cons_of_mem _ hv)
    have h3 : pos P v ≠ pos P z :=
      fun he => h2 (idx_inside P hz he ▸ q.start_mem_support)
    have h0 : ¬ (pos P u + 1 < pos P v ∨ pos P v + 1 < pos P u) ∧ toll P q = 0 := by
      unfold toll at *
      simp only [darts_cons,List.filter_cons] at ht
      split at ht
      · simp at ht
      · rename_i h
        exact ⟨of_decide_eq_false (Bool.eq_false_iff.mpr h),ht⟩
    rw [← ih h0.2 h2]
    omega
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {A B T : Set V}

structure Lane (G : SimpleGraph V) (A B T : Set V) where
  start : V
  stop : V
  p : G.Walk start stop
  path : p.IsPath
  left : start ∈ A
  right : stop ∈ B
  ok : ∀ v ∈ p.support, v ∈ T
  inA : ∀ v ∈ p.support, v ∈ A → v = start
  inB : ∀ v ∈ p.support, v ∈ B → v = stop

variable {i j k : Lane G A B T}

def Splits (i j k : Lane G A B T) :=
  i.p.support.Disjoint j.p.support ∧ i.p.support.Disjoint k.p.support ∧
    j.p.support.Disjoint k.p.support

lemma Splits.swap (h : Splits i j k) : Splits j i k := ⟨h.1.symm,h.2.2,h.2.1⟩
lemma Splits.rotate (h : Splits i j k) : Splits j k i := ⟨h.2.2,h.1.symm,h.2.1.symm⟩

def Used (i j k : Lane G A B T) : Set V :=
  {v | v ∈ i.p.support ∨ v ∈ j.p.support ∨ v ∈ k.p.support}

lemma Used.swap (i j k : Lane G A B T) : Used j i k = Used i j k := by
  ext; simp only [Used,Set.mem_setOf_eq]; tauto
lemma Used.rotate (i j k : Lane G A B T) : Used j k i = Used i j k := by
  ext; simp only [Used,Set.mem_setOf_eq]; tauto

variable [DecidableEq V]

def Cost (P : G.Walk a b) (i j k : Lane G A B T) := toll P i.p + toll P j.p + toll P k.p

structure Best (P : G.Walk a b) (i j k : Lane G A B T) : Prop where
  sep : Splits i j k
  opt : ∀ l m n : Lane G A B T, Splits l m n → Cost P i j k ≤ Cost P l m n

lemma Best.swap (h : Best P i j k) : Best P j i k := by
  refine ⟨h.sep.swap,?_⟩
  intro l m n hs
  exact (show Cost P j i k = Cost P i j k by unfold Cost; omega).le.trans (h.opt l m n hs)

lemma Best.rotate (h : Best P i j k) : Best P j k i := by
  refine ⟨h.sep.rotate,?_⟩
  intro l m n hs
  exact (show Cost P j k i = Cost P i j k by unfold Cost; omega).le.trans (h.opt l m n hs)

lemma best_exists (P : G.Walk a b) (h : Splits i j k) :
    ∃ l m n : Lane G A B T, Best P l m n := by
  classical
  let F := fun d => ∃ l m n : Lane G A B T, Splits l m n ∧ Cost P l m n = d
  have he : ∃ d, F d := ⟨_,i,j,k,h,rfl⟩
  obtain ⟨l,m,n,hs,hc⟩ := Nat.find_spec he
  exact ⟨l,m,n,hs,fun u v w hw => hc.le.trans (Nat.find_min' he ⟨u,v,w,hw,rfl⟩)⟩

def Inner (A B T : Set V) (q : G.Walk x y) : Prop :=
  ∀ v ∈ q.support, v ∈ T ∧ v ∉ A ∧ v ∉ B

def Avoids (U : Set V) (q : G.Walk x y) : Prop :=
  ∀ v ∈ q.support, v ∈ U → v = x ∨ v = y

lemma Avoids.rev {U : Set V} {q : G.Walk x y} (h : Avoids U q) : Avoids U q.reverse :=
  fun v hv hw => (h v (by simpa using hv) hw).symm

lemma join_across {l : G.Walk a x} {r : G.Walk y b} {q : G.Walk x y}
    (hl : l.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hd : l.support.Disjoint r.support)
    (ha : ∀ v ∈ q.support, v ∈ l.support ∨ v ∈ r.support → v = x ∨ v = y) :
    ((l.append q).append r).IsPath := by
  have h1 := join hl hq (fun v hv hw => (ha v hw (.inl hv)).resolve_right
    (fun e => hd hv (e.symm ▸ r.start_mem_support)))
  apply join h1 hr
  intro v hv hw
  rcases (mem_support_append_iff _ _).mp hv with h|h
  · exact (hd h hw).elim
  exact (ha v h (.inr hw)).resolve_left (fun e => hd (e.symm ▸ l.end_mem_support) hw)

lemma sew {i j : Lane G A B T} {l : G.Walk i.start x} {q : G.Walk x y} {r : G.Walk y j.stop}
    (hl : Slice i.p l) (hr : Slice j.p r)
    (hd : l.support.Disjoint r.support)
    (hq : q.IsPath) (hi : Inner A B T q)
    (ha : ∀ v ∈ q.support, v ∈ l.support ∨ v ∈ r.support → v = x ∨ v = y) :
    ∃ m : Lane G A B T, (∀ v, v ∈ m.p.support ↔ v ∈ l.support ∨ v ∈ q.support ∨ v ∈ r.support) ∧
      toll P m.p = toll P l + toll P q + toll P r := by
  have hy := join_across hl.1 hq hr.1 hd ha
  have hleft : ∀ v ∈ l.support, v ∈ T ∧ (v ∈ A → v = i.start) ∧ v ∉ B := by
    intro v hv
    have hvp := (part hl _ hv).1
    refine ⟨i.ok _ hvp,i.inA _ hvp,?_⟩
    intro hb
    have he := i.inB _ hvp hb
    have hx := hl.2.2 _ hv
    have hne : x ∉ B := (hi _ q.start_mem_support).2.2
    have hx' := (hl.2.2 _ l.end_mem_support).1
    have hh : pos i.p v = pos i.p x := by
      rw [he,pos_last i.path] at hx ⊢
      have := pos_bound i.p hx'
      omega
    exact hne (idx hvp hx' hh ▸ hb)
  have hright : ∀ v ∈ r.support, v ∈ T ∧ v ∉ A ∧ (v ∈ B → v = j.stop) := by
    intro v hv
    have hvp := (part hr _ hv).1
    refine ⟨j.ok _ hvp,?_,j.inB _ hvp⟩
    intro ha
    have he := j.inA _ hvp ha
    have hy := hr.2.2 _ hv
    have hne : y ∉ A := (hi _ q.end_mem_support).2.1
    have hy' := (hr.2.2 _ r.start_mem_support).1
    have hh : pos j.p v = pos j.p y := by
      rw [he,pos_first] at hy ⊢
      omega
    exact hne (idx hvp hy' hh ▸ ha)
  have hmem : ∀ v, v ∈ ((l.append q).append r).support ↔
      v ∈ l.support ∨ v ∈ q.support ∨ v ∈ r.support := by
    simp only [mem_support_append_iff,or_assoc,implies_true]
  refine ⟨⟨_,_,_,hy,i.left,j.right,?_,?_,?_⟩,hmem,?_⟩
  · intro v hv
    rcases (hmem _).mp hv with h|h|h
    · exact (hleft _ h).1
    · exact (hi _ h).1
    · exact (hright _ h).1
  · intro v hv hw
    rcases (hmem _).mp hv with h|h|h
    · exact (hleft _ h).2.1 hw
    · exact ((hi _ h).2.1 hw).elim
    · exact ((hright _ h).2.1 hw).elim
  · intro v hv hw
    rcases (hmem _).mp hv with h|h|h
    · exact ((hleft _ h).2.2 hw).elim
    · exact ((hi _ h).2.2 hw).elim
    · exact (hright _ h).2.2 hw
  · exact (toll_app.trans (congrArg (· + toll P r) toll_app))

end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {A B T : Set V} {i j k : Lane G A B T} [DecidableEq V]

structure Gap (P : G.Walk a b) (A B T U : Set V) (p : G.Walk x y) : Prop where
  path : p.IsPath
  cost : toll P p = 0
  ok : Inner A B T p
  clean : Avoids U p

lemma Gap.rev {U : Set V} {p : G.Walk x y} (h : Gap P A B T U p) :
    Gap P A B T U p.reverse :=
  ⟨h.path.reverse,toll_rev h.cost,fun _ hv => h.ok _ (by simpa using hv),h.clean.rev⟩

lemma Gap.no_third {q : G.Walk x y} (hq : Gap P A B T (Used i j k) q)
    (hs : Splits i j k) (hx : x ∈ i.p.support) (hy : y ∈ i.p.support ∨ y ∈ j.p.support) :
    q.support.Disjoint k.p.support := by
  intro v hv hw
  rcases hq.clean _ hv (.inr (.inr hw)) with rfl|rfl
  · exact hs.2.1 hx hw
  · exact hy.elim (fun h => hs.2.1 h hw) (fun h => hs.2.2 h hw)

lemma Best.same {q : G.Walk x y} (h : Best P i j k)
    (hq : Gap P A B T (Used i j k) q) (hn : x ≠ y)
    {l : G.Walk i.start x} {m : G.Walk x y} {r : G.Walk y i.stop}
    (he : i.p = (l.append m).append r) : toll P m = 0 := by
  have hh := i.path
  rw [he] at hh
  have hparts := split_parts hh
  rw [← he] at hparts
  have hl := hparts.1
  have hr := hparts.2.2
  have hx := (hl.2.2 _ l.end_mem_support).1
  have hy := (hr.2.2 _ r.start_mem_support).1
  obtain ⟨f,hf,hcost⟩ := sew (P := P) hl hr (apart hh hn) hq.path hq.ok (by
    intro v hv hu
    exact hq.clean v hv (.inl (hu.elim (fun h => (hl.2.2 _ h).1) (fun h => (hr.2.2 _ h).1))))
  have hsp : Splits f j k := by
    refine ⟨?_,?_,h.sep.2.2⟩
    · intro v hv hw
      rcases (hf v).mp hv with h0|h0|h0
      · exact h.sep.1 (hl.2.2 _ h0).1 hw
      · rcases hq.clean _ h0 (.inr (.inl hw)) with rfl|rfl
        · exact h.sep.1 hx hw
        · exact h.sep.1 hy hw
      · exact h.sep.1 (hr.2.2 _ h0).1 hw
    · intro v hv hw
      rcases (hf v).mp hv with h0|h0|h0
      · exact h.sep.2.1 (hl.2.2 _ h0).1 hw
      · exact hq.no_third h.sep hx (.inl hy) h0 hw
      · exact h.sep.2.1 (hr.2.2 _ h0).1 hw
  have hp := h.opt f j k hsp
  unfold Cost at hp
  rw [he,toll_app,toll_app,hcost,hq.cost] at hp
  omega

lemma Best.no_same {q : G.Walk x y} (h : Best P i j k)
    (hq : Gap P A B T (Used i j k) q)
    (hx : x ∈ i.p.support) (hy : y ∈ i.p.support)
    (hz : z ∈ P.support) (hu : z ∉ Used i j k) (hxz : pos P x < pos P z)
    (hzy : pos P z < pos P y) : False := by
  have hn : x ≠ y := by rintro rfl; omega
  rcases order_paths hx hy with ⟨l,m,r,he⟩|⟨l,m,r,he⟩
  · have ht := h.same hq hn he
    have hs : m.IsSubwalk i.p := ⟨l,r,he⟩
    exact hzy.not_ge ((toll_side ht hz (fun h => hu (.inl (hs.support_subset h)))).mp hxz).le
  · have ht := h.same hq.rev hn.symm he
    have hs : m.IsSubwalk i.p := ⟨l,r,he⟩
    exact hzy.not_ge ((toll_side ht hz (fun h => hu (.inl (hs.support_subset h)))).mpr hxz).le

lemma swap_arms {q : G.Walk x y} (h : Splits i j k)
    (hq : Gap P A B T (Used i j k) q)
    {l : G.Walk i.start x} {r : G.Walk y j.stop}
    (hl : Slice i.p l) (hr : Slice j.p r) :
    ∃ f : Lane G A B T, (∀ v, v ∈ f.p.support ↔ v ∈ l.support ∨ v ∈ q.support ∨ v ∈ r.support) ∧
      toll P f.p = toll P l + toll P r ∧ f.p.support.Disjoint k.p.support := by
  obtain ⟨f,hf,hcost⟩ := sew (P := P) hl hr
    (fun _ hv hw => h.1 (hl.2.2 _ hv).1 (hr.2.2 _ hw).1) hq.path hq.ok (by
      intro v hv hu
      exact hq.clean _ hv (hu.elim (fun h' => .inl (hl.2.2 _ h').1)
        (fun h' => .inr (.inl (hr.2.2 _ h').1))))
  refine ⟨f,hf,by simpa only [hq.cost,add_zero] using hcost,?_⟩
  intro v hv hw
  rcases (hf v).mp hv with h0|h0|h0
  · exact h.2.1 (hl.2.2 _ h0).1 hw
  · exact hq.no_third h (hl.2.2 _ l.end_mem_support).1
      (.inr (hr.2.2 _ r.start_mem_support).1) h0 hw
  · exact h.2.2 (hr.2.2 _ h0).1 hw

lemma Best.crossing (h : Best P i j k)
    {q : G.Walk x y} {p : G.Walk z w}
    (hq : Gap P A B T (Used i j k) q) (hp : Gap P A B T (Used i j k) p)
    (hd : q.support.Disjoint p.support)
    {l : G.Walk i.start x} {m : G.Walk x z} {r : G.Walk z i.stop}
    {l' : G.Walk j.start w} {m' : G.Walk w y} {r' : G.Walk y j.stop}
    (he : i.p = (l.append m).append r) (he' : j.p = (l'.append m').append r') :
    toll P m = 0 ∧ toll P m' = 0 := by
  have hh := i.path
  have hh' := j.path
  rw [he] at hh
  rw [he'] at hh'
  have hparts := split_parts hh
  have hparts' := split_parts hh'
  rw [← he] at hparts
  rw [← he'] at hparts'
  have hl := hparts.1
  have hr := hparts.2.2
  have hl' := hparts'.1
  have hr' := hparts'.2.2
  have hqa : Gap P A B T (Used j i k) p.reverse := by rw [Used.swap]; exact hp.rev
  obtain ⟨f,hf,hcost,hfk⟩ := swap_arms h.sep hq hl hr'
  obtain ⟨g,hg,hcost',hgk⟩ := swap_arms h.sep.swap hqa hl' hr
  have hsep := apart hh (show x ≠ z by rintro rfl; exact hd q.start_mem_support p.start_mem_support)
  have hsep' := apart hh' (show w ≠ y by rintro rfl; exact hd q.end_mem_support p.end_mem_support)
  have hfg : f.p.support.Disjoint g.p.support := by
    intro v hv hw
    have h1 := q.start_mem_support
    have h2 := q.end_mem_support
    have h3 := p.start_mem_support
    have h4 := p.end_mem_support
    rcases (hf v).mp hv with hv|hv|hv <;> rcases (hg v).mp hw with hw|hw|hw
    · exact h.sep.1 (hl.2.2 _ hv).1 (hl'.2.2 _ hw).1
    · rw [support_reverse,List.mem_reverse] at hw
      rcases hp.clean v hw (.inl (hl.2.2 _ hv).1) with rfl|rfl
      · exact hsep hv r.start_mem_support
      · exact h.sep.1 (hl.2.2 _ hv).1 (hl'.2.2 _ l'.end_mem_support).1
    · exact hsep hv hw
    · rcases hq.clean v hv (.inr (.inl (hl'.2.2 _ hw).1)) with rfl|rfl
      · exact h.sep.1 (hl.2.2 _ l.end_mem_support).1 (hl'.2.2 _ hw).1
      · exact hsep' hw r'.start_mem_support
    · exact hd hv (by simpa using hw)
    · rcases hq.clean v hv (.inl (hr.2.2 _ hw).1) with rfl|rfl
      · exact hsep l.end_mem_support hw
      · exact h.sep.1 (hr.2.2 _ hw).1 (hr'.2.2 _ r'.start_mem_support).1
    · exact hsep' hw hv
    · rw [support_reverse,List.mem_reverse] at hw
      rcases hp.clean v hw (.inr (.inl (hr'.2.2 _ hv).1)) with rfl|rfl
      · exact h.sep.1 (hr.2.2 _ r.start_mem_support).1 (hr'.2.2 _ hv).1
      · exact hsep' l'.end_mem_support hv
    · exact h.sep.1 (hr.2.2 _ hw).1 (hr'.2.2 _ hv).1
  have ho := h.opt f g k ⟨hfg,hfk,hgk⟩
  unfold Cost at ho
  rw [he,he',hcost,hcost',toll_app,toll_app,toll_app,toll_app] at ho
  omega
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w : V}
  {P : G.Walk a b} {A B T : Set V} {i j k : Lane G A B T} {e f : V × V}

structure Rung (P : G.Walk a b) (i j k : Lane G A B T) (e : V × V) : Prop where
  x : e.1 ∈ i.p.support
  y : e.2 ∈ j.p.support
  xp : e.1 ∈ P.support
  yp : e.2 ∈ P.support
  miss : ∃ z ∈ P.support, pos P e.1 < pos P z ∧ pos P z < pos P e.2 ∧ z ∉ Used i j k
  clear : ∀ z ∈ P.support, pos P e.1 < pos P z → pos P z < pos P e.2 → z ∉ Used i j k
  via : ∃ q : G.Walk e.1 e.2, Gap P A B T (Used i j k) q ∧ Slice P q

def middle (P : G.Walk a b) (e : V × V) : Set V :=
  {v | v ∈ P.support ∧ pos P e.1 < pos P v ∧ pos P v < pos P e.2}

lemma Rung.long (h : Rung P i j k e) : pos P e.1 < pos P e.2 := by
  obtain ⟨z,_,h1,h2,_⟩ := h.miss
  exact h1.trans h2

lemma Rung.distinct (h : Splits i j k) (he : Rung P i j k e) (hf : Rung P i j k f)
    (hn : e ≠ f) :
    pos P e.2 < pos P f.1 ∨ pos P f.2 < pos P e.1 := by
  have h1 : pos P e.2 ≠ pos P f.1 := fun hh =>
    h.1 hf.x ((idx he.yp hf.xp hh) ▸ he.y)
  have h2 : pos P f.2 ≠ pos P e.1 := fun hh =>
    h.1 he.x ((idx hf.yp he.xp hh) ▸ hf.y)
  have hc1 := fun a b => he.clear _ hf.xp a b (.inl hf.x)
  have hc2 := fun a b => he.clear _ hf.yp a b (.inr (.inl hf.y))
  have hc3 := fun a b => hf.clear _ he.xp a b (.inl he.x)
  have hc4 := fun a b => hf.clear _ he.yp a b (.inr (.inl he.y))
  have h₁ := he.long
  have h₂ := hf.long
  have h₃ : ¬ (pos P e.1 < pos P f.1 ∧ pos P f.1 < pos P e.2) := fun h => hc1 h.1 h.2
  have h₄ : ¬ (pos P e.1 < pos P f.2 ∧ pos P f.2 < pos P e.2) := fun h => hc2 h.1 h.2
  have h₅ : ¬ (pos P f.1 < pos P e.1 ∧ pos P e.1 < pos P f.2) := fun h => hc3 h.1 h.2
  have h₆ : ¬ (pos P f.1 < pos P e.2 ∧ pos P e.2 < pos P f.2) := fun h => hc4 h.1 h.2
  by_contra! ho
  exact hn (Prod.ext (idx he.xp hf.xp (by omega)) (idx he.yp hf.yp (by omega)))

lemma Rung.different_x (h : Splits i j k) (he : Rung P i j k e) (hf : Rung P i j k f)
    (hn : e ≠ f) : pos i.p e.1 ≠ pos i.p f.1 := by
  intro hx
  have heq := congrArg (pos P) (idx he.x hf.x hx)
  have := he.long
  have := hf.long
  have := Rung.distinct h he hf hn
  omega

lemma Rung.forward (h : Best P i j k) (he : Rung P i j k e) (hf : Rung P i j k f)
    (ho : pos i.p e.1 < pos i.p f.1) : pos j.p e.2 < pos j.p f.2 := by
  by_contra! hy
  have hn : e ≠ f := fun ht => (by rw [ht] at ho; exact ho.false)
  have hh := Rung.distinct h.sep he hf hn
  obtain ⟨q,hq,hu⟩ := he.via
  obtain ⟨p,hp,hv⟩ := hf.via
  have hd : q.support.Disjoint p.support := by
    intro v h1 h2
    have := (hu.2.2 _ h1).2
    have := (hv.2.2 _ h2).2
    omega
  obtain ⟨l,m,r,h1⟩ := ordered i.path he.x hf.x ho.le
  obtain ⟨l',m',r',h2⟩ := ordered j.path hf.y he.y hy
  obtain ⟨hc,hc'⟩ := h.crossing hq hp hd h1 h2
  obtain ⟨z,hz,hx,hy,hz'⟩ := he.miss
  have hm : m.IsSubwalk i.p := ⟨l,r,h1⟩
  have hm' : m'.IsSubwalk j.p := ⟨l',r',h2⟩
  have := toll_side hc hz (fun ht => hz' (.inl (hm.support_subset ht)))
  have := toll_side hc' hz (fun ht => hz' (.inr (.inl (hm'.support_subset ht))))
  omega

lemma Slice.interior {m : G.Walk x y} (h : Slice P m)
    {v : V} (hv : v ∈ m.support) : v = x ∨ v = y ∨ v ∈ middle P (x,y) := by
  obtain ⟨hp,h1,h2⟩ := h.2.2 _ hv
  rcases h1.eq_or_lt with he|he
  · exact .inl (idx (h.2.2 _ m.start_mem_support).1 hp he).symm
  rcases h2.eq_or_lt with hf|hf
  · exact .inr (.inl (idx hp (h.2.2 _ m.end_mem_support).1 hf))
  exact .inr (.inr ⟨hp,he,hf⟩)

def prev (P : G.Walk a b) (x v : V) : Prop :=
  v ∈ P.support ∧ pos P v ≤ pos P x

def stage (P : G.Walk a b) (i j : Lane G A B T) (x y : V) (F : Finset (V × V))
    (v : V) : Prop :=
  prev i.p x v ∨ prev j.p y v ∨ ∃ e ∈ F, v ∈ middle P e

lemma stage_excludes (F : Finset (V × V)) (h : Splits i j k)
    (hf : ∀ e ∈ F, Rung P i j k e) {v : V} (hv : stage P i j x y F v) :
    v ∉ k.p.support := by
  intro hw
  rcases hv with hv|hv|⟨e,he,h1,h2,h3⟩
  · exact h.2.1 hv.1 hw
  · exact h.2.2 hv.1 hw
  · exact (hf _ he).clear _ h1 h2 h3 (.inr (.inr hw))
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w : V}
  {P : G.Walk a b} {A B T : Set V} {i j k : Lane G A B T} {e f : V × V}

def Head (G : SimpleGraph V) (A B T : Set V) (U : V → Prop) (d : ℕ) (x : V) : Prop :=
  ∃ a ∈ A, ∃ p : G.Walk a x, p.IsPath ∧ d ≤ p.length ∧
    (∀ v ∈ p.support, v ∈ T ∧ U v) ∧ (∀ v ∈ p.support, v ∈ A → v = a) ∧
      ∀ v ∈ p.support, v ∈ B → v = x

lemma Head.extend {F H : V → Prop} {r : ℕ}
    (h : Head G A B T F r x) (hx : x ∉ B)
    {q : G.Walk x y} (hq : q.IsPath)
    (ht : ∀ v ∈ q.support, v ∈ T ∧ v ∉ A ∧ (v ∈ B → v = y))
    (hs : ∀ v ∈ q.support, F v → v = x)
    (hu : ∀ v, F v ∨ v ∈ q.support → H v)
    {s : ℕ} (hle : s ≤ r + q.length) : Head G A B T H s y := by
  obtain ⟨a,ha,p,hp,hr,hf,hA,hB⟩ := h
  have h1 := join hp hq (fun v hv hw => hs _ hw (hf _ hv).2)
  refine ⟨_,ha,_,h1,by rw [length_append]; omega,?_,?_,?_⟩
  · intro v hv
    rcases (mem_support_append_iff _ _).mp hv with h|h
    · exact ⟨(hf _ h).1,hu _ (.inl (hf _ h).2)⟩
    · exact ⟨(ht _ h).1,hu _ (.inr h)⟩
  · intro v hv hw
    rcases (mem_support_append_iff _ _).mp hv with h|h
    · exact hA _ h hw
    · exact ((ht _ h).2.1 hw).elim
  · intro v hv hw
    rcases (mem_support_append_iff _ _).mp hv with h|h
    · exact (hx (hB _ h hw ▸ hw)).elim
    · exact (ht _ h).2.2 hw

lemma Head.along {F H : V → Prop} {r : ℕ} (h : Head G A B T F r x)
    (i : Lane G A B T) (hx : x ∈ i.p.support) (hy : y ∈ i.p.support)
    (ha : x ∉ A) (hb : x ∉ B) (hle : pos i.p x ≤ pos i.p y)
    (hs : ∀ v, F v → v ∈ i.p.support → pos i.p v ≤ pos i.p x)
    (hu : ∀ v, F v ∨ prev i.p y v → H v) :
    Head G A B T H r y := by
  obtain ⟨q,hq,_,ht⟩ := slice i.path hx hy hle
  apply h.extend hb hq _ _ _ (Nat.le_add_right _ _)
  · intro v hv
    obtain ⟨hv',h1,h2⟩ := ht _ hv
    refine ⟨i.ok _ hv',?_,?_⟩
    · intro hvA
      have he := i.inA _ hv' hvA
      rw [he,pos_first] at h1
      have he' := idx hx i.p.start_mem_support ((Nat.eq_zero_of_le_zero h1).trans (pos_first _).symm)
      exact ha (he'.symm ▸ i.left)
    · intro hvB
      have he := i.inB _ hv' hvB
      rw [he,pos_last i.path] at h2
      exact he.trans (idx i.p.end_mem_support hy ((pos_last i.path).trans
        (le_antisymm h2 (pos_bound _ hy))))
  · intro v hv hu
    obtain ⟨h0,h1,-⟩ := ht _ hv
    exact idx h0 hx (le_antisymm (hs _ hu h0) h1)
  · intro v hv
    exact hu _ (hv.imp_right (fun hw => ⟨(ht _ hw).1,(ht _ hw).2.2⟩))

lemma start_head {F : V → Prop} (i : Lane G A B T) (hx : x ∈ i.p.support)
    (h : ∀ v, prev i.p x v → F v) : Head G A B T F 0 x := by
  obtain ⟨q,hq,_,ht⟩ := slice i.path i.p.start_mem_support hx (by rw [pos_first]; omega)
  refine ⟨i.start,i.left,q,hq,Nat.zero_le _,?_,fun _ hv => i.inA _ (ht _ hv).1,?_⟩
  · exact fun _ hv => ⟨i.ok _ (ht _ hv).1,h _ ⟨(ht _ hv).1,(ht _ hv).2.2⟩⟩
  · intro v hv hw
    obtain ⟨h0,-,h1⟩ := ht _ hv
    have he := i.inB _ h0 hw
    rw [he,pos_last i.path] at h1
    exact he.trans (idx i.p.end_mem_support hx ((pos_last i.path).trans
      (le_antisymm h1 (pos_bound _ hx))))

def mass (P : G.Walk a b) (e : V × V) := pos P e.2 - pos P e.1

lemma stage_bounds {F : Finset (V × V)} (s : Splits i j k) (hf : ∀ r ∈ F, Rung P i j k r)
    {v : V} (h : stage P i j x y F v) :
    (v ∈ i.p.support → pos i.p v ≤ pos i.p x) ∧
    (v ∈ j.p.support → pos j.p v ≤ pos j.p y) := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨f,hf',hu,h1,h2⟩
  · exact ⟨fun _ => h2,fun hv => (s.1 h1 hv).elim⟩
  · exact ⟨fun hv => (s.1 hv h1).elim,fun _ => h2⟩
  · have hn := (hf _ hf').clear _ hu h1 h2
    exact ⟨fun hv => (hn (.inl hv)).elim,fun hv => (hn (.inr (.inl hv))).elim⟩

lemma stage_advance {F : Finset (V × V)}
    (h : Splits i j k) (he : Rung P i j k e) (hf : ∀ f ∈ F, Rung P i j k f)
    (hne : e ∉ F) (hx : pos i.p e.1 ≤ pos i.p x) (hy : pos j.p e.2 ≤ pos j.p y)
    {q : G.Walk e.1 e.2} (hsl : Slice P q) :
    let W := fun v => stage P i j e.1 e.2 F v ∨ v ∈ q.support
    (∀ v ∈ q.support, stage P i j e.1 e.2 F v → v = e.1 ∨ v = e.2) ∧
    (∀ v, W v → (v ∈ i.p.support → pos i.p v ≤ pos i.p e.1) ∧
      (v ∈ j.p.support → pos j.p v ≤ pos j.p e.2)) ∧
    (∀ v, W v → stage P i j x y (insert e F) v) := by
  have hh := fun (v : V) (hv : stage P i j e.1 e.2 F v) => stage_bounds h hf hv
  refine ⟨?_,?_,?_⟩
  · intro v hv hw
    rcases Slice.interior hsl hv with h0|h0|⟨h0,h1,h2⟩
    · exact .inl h0
    · exact .inr h0
    change pos P e.1 < pos P v at h1
    change pos P v < pos P e.2 at h2
    have hn := he.clear _ h0 h1 h2
    rcases hw with ht|ht|⟨f,hf',-,h3,h4⟩
    · exact (hn (.inl ht.1)).elim
    · exact (hn (.inr (.inl ht.1))).elim
    · have := Rung.distinct h he (hf _ hf') (fun e => hne (e.symm ▸ hf'))
      omega
  · intro v hv
    rcases hv with h0|h0
    · exact hh _ h0
    rcases Slice.interior hsl h0 with rfl|rfl|⟨hu,h1,h2⟩
    · exact hh _ (.inl ⟨he.x,le_rfl⟩)
    · exact hh _ (.inr (.inl ⟨he.y,le_rfl⟩))
    · have hn := he.clear _ hu h1 h2
      exact ⟨fun hv => (hn (.inl hv)).elim,fun hv => (hn (.inr (.inl hv))).elim⟩
  · intro v hv
    rcases hv with (h0|h0|⟨f,hf,ht⟩)|h0
    · exact .inl ⟨h0.1,h0.2.trans hx⟩
    · exact .inr (.inl ⟨h0.1,h0.2.trans hy⟩)
    · exact .inr (.inr ⟨_,mem_insert_of_mem hf,ht⟩)
    rcases Slice.interior hsl h0 with rfl|rfl|ht
    · exact .inl ⟨he.x,hx⟩
    · exact .inr (.inl ⟨he.y,hy⟩)
    · exact .inr (.inr ⟨e,mem_insert_self _ _,ht⟩)

end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w : V}
  {P : G.Walk a b} {A B T : Set V} {i j k : Lane G A B T} {e f : V × V}
  {F : Finset (V × V)}

def Aim (G : SimpleGraph V) (A B T : Set V) (U : V → Prop) (d : ℕ) (x y : V) : Prop :=
  Head G A B T (fun v => U v ∧ v ≠ y) d x ∨ Head G A B T (fun v => U v ∧ v ≠ x) d y

lemma advance {H W J : V → Prop} {r d : ℕ} {q : G.Walk x y}
    (hp : Head G A B T (fun v => H v ∧ v ≠ y) r x)
    (i j : Lane G A B T) (hd : i.p.support.Disjoint j.p.support)
    (hq : q.IsPath) (ht : Inner A B T q) (hl : d ≤ r + q.length)
    (he : ∀ v ∈ q.support, H v → v = x ∨ v = y)
    (hw : ∀ v, H v ∨ v ∈ q.support → W v)
    (hi : ∀ v, W v → (v ∈ i.p.support → pos i.p v ≤ pos i.p x) ∧
      (v ∈ j.p.support → pos j.p v ≤ pos j.p y))
    (hj : ∀ v, W v ∨ prev j.p w v → J v)
    (hy : y ∈ j.p.support) (hz : z ∈ i.p.support) (hu : w ∈ j.p.support)
    (hxz : pos i.p x < pos i.p z) (hyw : pos j.p y < pos j.p w) :
    Head G A B T (fun v => J v ∧ v ≠ z) d w := by
  have ho : Head G A B T W d y := hp.extend (ht _ q.start_mem_support).2.2 hq
    (fun v hv => ⟨(ht _ hv).1,(ht _ hv).2.1,fun h => ((ht _ hv).2.2 h).elim⟩)
    (fun v hv ht => (he _ hv ht.1).resolve_right ht.2)
    (fun _ hv => hw _ (hv.imp_left And.left)) hl
  apply ho.along j hy hu (ht _ q.end_mem_support).2.1 (ht _ q.end_mem_support).2.2
    hyw.le (fun _ hv => (hi _ hv).2)
  intro v hv
  refine ⟨hj v hv,?_⟩
  rintro rfl
  exact hv.elim (fun h => hxz.not_ge ((hi _ h).1 hz)) (fun h => hd hz h.1)

lemma zig_step (h : Splits i j k) (he : Rung P i j k e) (hf : ∀ f ∈ F, Rung P i j k f)
    (hne : e ∉ F) (hx : x ∈ i.p.support) (hy : y ∈ j.p.support)
    (hxe : pos i.p e.1 < pos i.p x) (hye : pos j.p e.2 < pos j.p y)
    (ho : Aim G A B T (stage P i j e.1 e.2 F) (∑ f ∈ F, mass P f) e.1 e.2) :
    Aim G A B T (stage P i j x y (insert e F)) (∑ f ∈ insert e F, mass P f) x y := by
  obtain ⟨q,hq,hsl⟩ := he.via
  obtain ⟨h1,h2,h3⟩ := stage_advance h he hf hne hxe.le hye.le hsl
  have hlen : (∑ f ∈ insert e F, mass P f) ≤ (∑ f ∈ F, mass P f) + q.length := by
    rw [sum_insert hne]
    have := hsl.2.1
    unfold mass
    omega
  let W := fun v => stage P i j e.1 e.2 F v ∨ v ∈ q.support
  rcases ho with ho|ho
  · exact .inr (advance (W := W) ho i j h.1 hq.path hq.ok hlen h1
      (fun _ h => h) h2 (fun _ hv => hv.elim (h3 _) (fun h => .inr (.inl h)))
      he.y hx hy hxe hye)
  · refine .inl (advance (W := W) ho j i h.1.symm hq.path.reverse hq.rev.ok
      (by simpa using hlen) ?_ ?_ (fun _ h => (h2 _ h).symm)
      (fun _ hv => hv.elim (h3 _) Or.inl) he.x hy hx hye hxe)
    · exact fun _ hv h => (h1 _ (by simpa using hv) h).symm
    · exact fun _ h => h.imp_right (fun hv => by simpa using hv)

lemma zig (h : Best P i j k) (hf : ∀ e ∈ F, Rung P i j k e)
    (hx : x ∈ i.p.support) (hy : y ∈ j.p.support)
    (hb : ∀ e ∈ F, pos i.p e.1 < pos i.p x ∧ pos j.p e.2 < pos j.p y) :
    Aim G A B T (stage P i j x y F) (∑ e ∈ F, mass P e) x y := by
  induction F using Finset.strongInductionOn generalizing x y with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h0|h0
    · subst F
      rw [sum_empty]
      exact .inl (start_head i hx (fun v hv => ⟨.inl hv,fun he =>
        h.sep.1 hv.1 (he.symm ▸ hy)⟩))
    obtain ⟨e,he,hm⟩ := exists_max_image F (fun e => pos i.p e.1) h0
    have hsub : ∀ f ∈ F.erase e, Rung P i j k f := fun _ h' => hf _ (mem_of_mem_erase h')
    have ho : ∀ f ∈ F.erase e, pos i.p f.1 < pos i.p e.1 ∧ pos j.p f.2 < pos j.p e.2 := by
      intro f hf'
      obtain ⟨hne,hf'⟩ := mem_erase.mp hf'
      have hl := lt_of_le_of_ne (hm _ hf') (Rung.different_x h.sep (hf _ hf') (hf _ he) hne)
      exact ⟨hl,Rung.forward h (hf _ hf') (hf _ he) hl⟩
    have hh := ih _ (erase_ssubset he) hsub (hf _ he).x (hf _ he).y ho
    have hs := zig_step h.sep (hf _ he) hsub (notMem_erase _ _) hx hy
      (hb _ he).1 (hb _ he).2 hh
    rw [insert_erase he] at hs
    exact hs

lemma zig_lane (h : Best P i j k) (hf : ∀ e ∈ F, Rung P i j k e) :
    ∃ l : Lane G A B T, l.p.support.Disjoint k.p.support ∧
      (∑ e ∈ F, mass P e) ≤ l.p.length := by
  have hb : ∀ e ∈ F, pos i.p e.1 < pos i.p i.stop ∧ pos j.p e.2 < pos j.p j.stop := by
    intro e he
    have hr := hf e he
    obtain ⟨q,hq,_⟩ := hr.via
    have h1 : e.1 ≠ i.stop := fun h => (hq.ok _ q.start_mem_support).2.2 (h.symm ▸ i.right)
    have h2 : e.2 ≠ j.stop := fun h => (hq.ok _ q.end_mem_support).2.2 (h.symm ▸ j.right)
    constructor
    · exact lt_of_le_of_ne ((pos_bound _ hr.x).trans_eq (pos_last i.path).symm)
        (fun h => h1 (idx hr.x i.p.end_mem_support h))
    · exact lt_of_le_of_ne ((pos_bound _ hr.y).trans_eq (pos_last j.path).symm)
        (fun h => h2 (idx hr.y j.p.end_mem_support h))
  have hh := zig h hf i.p.end_mem_support j.p.end_mem_support hb
  rcases hh with ⟨a,ha,p,hp,hl,hv,hu,hw⟩|⟨a,ha,p,hp,hl,hv,hu,hw⟩
  · exact ⟨⟨_,_,_,hp,ha,i.right,fun _ h => (hv _ h).1,hu,hw⟩,
      fun v h' => stage_excludes F h.sep hf (hv v h').2.1,hl⟩
  · exact ⟨⟨_,_,_,hp,ha,j.right,fun _ h => (hv _ h).1,hu,hw⟩,
      fun v h' => stage_excludes F h.sep hf (hv v h').2.1,hl⟩
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]
  {a b x y z : V} {P : G.Walk a b} {lo hi d : ℕ} {A B T : Set V}

def Short (G : SimpleGraph V) (T : Set V) (d : ℕ) :=
  ∀ L, Circuit G T L → L ≤ d

lemma outside_aux (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hn : a ≠ b) {q : G.Walk a b} (hq : q.IsPath)
    (hu : ∀ v ∈ q.support, v ∈ T) (hc : Avoids {v | v ∈ P.support} q) :
    P.length ≤ d := by
  cases q with
  | nil => contradiction
  | @cons a z b e q =>
    obtain ⟨hq,ha⟩ := (cons_isPath_iff _ _).mp hq
    have hh : (P.append q.reverse).IsPath := by
      apply join hp hq.reverse
      intro v hv hw
      rw [support_reverse,List.mem_reverse] at hw
      exact (hc _ (List.mem_cons_of_mem _ hw) hv).resolve_left (fun he => ha (he ▸ hw))
    have h := hs _ ⟨_,_,_,hh,e.symm,by
      intro v hv
      rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
      exact hv.elim (ht _) (fun hw => hu _ (List.mem_cons_of_mem _ hw)),rfl⟩
    rw [length_append] at h
    omega

lemma outside (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hn : a ≠ b) {q : G.Walk a b}
    (hu : ∀ v ∈ q.support, v ∈ T) (hc : Avoids {v | v ∈ P.support} q) :
    P.length ≤ d :=
  outside_aux hs hp ht hn q.bypass_isPath (fun _ hv => hu _ (q.support_bypass_subset_support hv))
    (fun _ hv => hc _ (q.support_bypass_subset_support hv))

lemma outside_bound (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hx : x ∈ P.support) (hy : y ∈ P.support) {q : G.Walk x y}
    (hu : ∀ v ∈ q.support, v ∈ T) (hc : ∀ v ∈ q.support, v ∉ middle P (x,y)) :
    pos P y ≤ pos P x + d := by
  by_cases hl : pos P x < pos P y
  · obtain ⟨m,hm⟩ := slice hp hx hy hl.le
    have h0 : m.length ≤ d := by
      apply outside hs hm.1 (fun _ h => ht _ (part hm _ h).1)
        (fun h => hl.ne (congrArg _ h)) hu
      intro v hv hw
      obtain ⟨hv',h1,h2⟩ := part hm v hw
      by_cases e : pos P x = pos P v
      · exact .inl (idx hv' hx e.symm)
      by_cases f : pos P v = pos P y
      · exact .inr (idx hv' hy f)
      exact (hc _ hv ⟨hv',lt_of_le_of_ne h1 e,lt_of_le_of_ne h2 f⟩).elim
    have := hm.2.1
    omega
  omega

def Left (P : G.Walk a b) (lo : ℕ) : Set V := {v | v ∈ P.support ∧ pos P v ≤ lo}
def Right (P : G.Walk a b) (hi : ℕ) : Set V := {v | v ∈ P.support ∧ hi ≤ pos P v}

def LinkedIn (G : SimpleGraph V) (S : Set V) (x y : V) :=
  ∃ q : G.Walk x y, ∀ v ∈ q.support, v ∈ S

lemma LinkedIn.rev {S : Set V} (h : LinkedIn G S x y) : LinkedIn G S y x := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q.reverse,fun _ hv => hq _ (by simpa using hv)⟩

lemma LinkedIn.trans {S : Set V} (h : LinkedIn G S x y) (g : LinkedIn G S y z) :
    LinkedIn G S x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p.append q,fun v hv => ((mem_support_append_iff _ _).mp hv).elim (hp v) (hq v)⟩

lemma segment_in {S : Set V} (hp : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (h : ∀ v ∈ P.support, (pos P x ≤ pos P v ∧ pos P v ≤ pos P y) ∨
      (pos P y ≤ pos P v ∧ pos P v ≤ pos P x) → v ∈ S) :
    LinkedIn G S x y := by
  rcases le_total (pos P x) (pos P y) with h1|h1
  · obtain ⟨p,hp⟩ := slice hp hx hy h1
    exact ⟨p,fun _ hv => h _ (part hp _ hv).1 (.inl (part hp _ hv).2)⟩
  obtain ⟨p,hp⟩ := slice hp hy hx h1
  exact LinkedIn.rev ⟨p,fun _ hv => h _ (part hp _ hv).1 (.inr (part hp _ hv).2)⟩

lemma lane_short (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hl : lo < hi) {i j : Lane G (Left P lo) (Right P hi) T}
    (h : i.p.support.Disjoint j.p.support) : i.p.length ≤ d := by
  obtain ⟨p,hp'⟩ := segment_in (S := Left P lo) hp i.left.1 j.left.1
    (fun v hv h' => ⟨hv,by have := i.left.2; have := j.left.2; omega⟩)
  obtain ⟨q,hq⟩ := segment_in (S := Right P hi) hp j.right.1 i.right.1
    (fun v hv h' => ⟨hv,by have := i.right.2; have := j.right.2; omega⟩)
  have hn : i.start ≠ i.stop := by
    intro he
    have hh := i.left.2
    rw [he] at hh
    exact hl.not_ge (i.right.2.trans hh)
  apply outside (q := (p.append j.p).append q) hs i.path i.ok hn
  · intro v hv
    simp only [mem_support_append_iff] at hv
    exact hv.elim (fun h => h.elim (fun h => ht _ (hp' _ h).1) (j.ok _)) (fun h => ht _ (hq _ h).1)
  · intro v hv hw
    simp only [mem_support_append_iff] at hv
    rcases hv with (h'|h')|h'
    · exact .inl (i.inA _ hw (hp' _ h'))
    · exact (h hw h').elim
    · exact .inr (i.inB _ hw (hq _ h'))
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]
  {a b x y z : V} {P : G.Walk a b} {lo hi d : ℕ} {A B T : Set V}
  {i j k : Lane G (Left P lo) (Right P hi) T}

def Frame (i j k : Lane G A B T) : Set V := A ∪ B ∪ Used i j k

lemma along_lane {S : Set V} (i : Lane G A B T)
    (hu : ∀ v ∈ i.p.support, v ∈ S) (hx : x ∈ i.p.support) : LinkedIn G S i.start x := by
  obtain ⟨p,q,he⟩ := mem_support_iff_exists_append.mp hx
  exact ⟨p,fun v hv => hu _ (he.symm ▸ support_subset_support_append_left p q hv)⟩

lemma frame_link (hp : P.IsPath) (i j k : Lane G (Left P lo) (Right P hi) T)
    (hx : x ∈ Frame i j k) : LinkedIn G (Frame i j k) i.start x := by
  have left : ∀ v ∈ Left P lo, LinkedIn G (Frame i j k) i.start v := by
    intro v hv
    exact segment_in hp i.left.1 hv.1 (fun z hz h => .inl (.inl
      ⟨hz,by have := i.left.2; have := hv.2; omega⟩))
  rcases hx with (hx|hx)|hx|hx|hx
  · exact left x hx
  · have h := along_lane (S := Frame i j k) i (fun _ hv => .inr (.inl hv)) i.p.end_mem_support
    apply h.trans
    exact segment_in hp i.right.1 hx.1 (fun z hz h => .inl (.inr
      ⟨hz,by have := i.right.2; have := hx.2; omega⟩))
  · exact along_lane i (fun _ hv => .inr (.inl hv)) hx
  · exact (left _ j.left).trans (along_lane j (fun _ hv => .inr (.inr (.inl hv))) hx)
  · exact (left _ k.left).trans (along_lane k (fun _ hv => .inr (.inr (.inr hv))) hx)

lemma frame_short (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (h1 : x ∈ Frame i j k) (h2 : y ∈ Frame i j k)
    (h3 : ∀ v ∈ P.support, pos P x < pos P v → pos P v < pos P y → v ∉ Frame i j k) :
    pos P y ≤ pos P x + d := by
  obtain ⟨p,hp'⟩ := (frame_link hp i j k h1).rev.trans (frame_link hp i j k h2)
  refine outside_bound hs hp ht hx hy (q := p) ?_ ?_
  · intro v hv
    rcases hp' _ hv with (h|h)|h|h|h
    · exact ht _ h.1
    · exact ht _ h.1
    · exact i.ok _ h
    · exact j.ok _ h
    · exact k.ok _ h
  · exact fun _ hv h => h3 _ h.1 h.2.1 h.2.2 (hp' _ hv)

lemma neighbors_frame (hp : P.IsPath) (hb : hi ≤ P.length)
    (hz : z ∈ P.support) (hl : lo < pos P z) (hr : pos P z < hi)
    (hu : z ∉ Used i j k) :
    ∃ x ∈ P.support, ∃ y ∈ P.support, x ∈ Frame i j k ∧ y ∈ Frame i j k ∧
      pos P x < pos P z ∧ pos P z < pos P y ∧
      ∀ v ∈ P.support, pos P x < pos P v → pos P v < pos P y → v ∉ Frame i j k := by
  classical
  let F := P.support.toFinset.filter (· ∈ Frame i j k)
  have hm : ∀ v, v ∈ F ↔ v ∈ P.support ∧ v ∈ Frame i j k := by simp [F]
  have hl' : (F.filter (fun v => pos P v < pos P z)).Nonempty :=
    ⟨a,mem_filter.mpr ⟨(hm a).mpr ⟨P.start_mem_support,
      .inl (.inl ⟨P.start_mem_support,by rw [pos_first]; omega⟩)⟩,by rw [pos_first]; omega⟩⟩
  have hr' : (F.filter (fun v => pos P z < pos P v)).Nonempty :=
    ⟨b,mem_filter.mpr ⟨(hm b).mpr ⟨P.end_mem_support,
      .inl (.inr ⟨P.end_mem_support,by rw [pos_last hp]; omega⟩)⟩,by rw [pos_last hp]; omega⟩⟩
  obtain ⟨x,hx,h1⟩ := exists_max_image _ (pos P) hl'
  obtain ⟨y,hy,h2⟩ := exists_min_image _ (pos P) hr'
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hx,h3⟩ := (hm _).mp hx
  obtain ⟨hy,h4⟩ := (hm _).mp hy
  refine ⟨x,hx,y,hy,h3,h4,hx',hy',?_⟩
  intro v hv hvx hvy hw
  have hh := (hm _).mpr ⟨hv,hw⟩
  rcases lt_trichotomy (pos P v) (pos P z) with h|h|h
  · exact hvx.not_ge (h1 _ (mem_filter.mpr ⟨hh,h⟩))
  · have he := idx hv hz h
    subst v
    rcases hw with (h|h)|h
    · exact hl.not_ge h.2
    · exact hr.not_ge h.2
    · exact hu h
  · exact hvy.not_ge (h2 _ (mem_filter.mpr ⟨hh,h⟩))

lemma gap_of_clear (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (h1 : lo < pos P x) (h2 : pos P y < hi)
    (h3 : ∀ v ∈ P.support, pos P x < pos P v → pos P v < pos P y → v ∉ Used i j k)
    (hl : pos P x < pos P y) :
    ∃ q : G.Walk x y, Gap P (Left P lo) (Right P hi) T (Used i j k) q ∧ Slice P q := by
  obtain ⟨l,q,r,he⟩ := ordered hp hx hy hl.le
  have hw := hp
  rw [he] at hw
  have hs := split_bounds hw
  rw [← he] at hs
  refine ⟨q,⟨hs.1,?_,?_,?_⟩,hs⟩
  · have := toll_zero hw
    rw [toll_app,toll_app,← he] at this
    omega
  · intro v hv
    obtain ⟨hv,h4,h5⟩ := part hs _ hv
    exact ⟨ht _ hv,fun h => h1.not_ge (h4.trans h.2),fun h => h2.not_ge (h.2.trans h5)⟩
  · intro v hv hu
    obtain ⟨hv,h4,h5⟩ := part hs _ hv
    rcases h4.eq_or_lt with h|h
    · exact .inl (idx hv hx h.symm)
    rcases h5.eq_or_lt with g|g
    · exact .inr (idx hv hy g)
    exact (h3 _ hv h g hu).elim
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b x y z : V} {P : G.Walk a b} {lo hi d : ℕ} {A B T : Set V}
  {i j k : Lane G (Left P lo) (Right P hi) T}

def Skipped (P : G.Walk a b) (i j k : Lane G A B T) (z : V) : Prop :=
  ∃ e, Rung P i j k e ∧ z ∈ middle P e

lemma skipped_small (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hl : lo < hi) (h : Best P i j k) :
    ∃ F : Finset ℕ, F.card ≤ d ∧ ∀ v, Skipped P i j k v → pos P v ∈ F := by
  classical
  let E := univ.filter (Rung P i j k)
  have hf : ∀ e ∈ E, Rung P i j k e := fun _ h => (mem_filter.mp h).2
  obtain ⟨l,hd,hl'⟩ := zig_lane h hf
  let L := fun e : V × V => Ico (pos P e.1) (pos P e.2)
  refine ⟨E.biUnion L,?_,?_⟩
  · apply card_biUnion_le.trans
    simpa [L,Nat.card_Ico,mass] using hl'.trans (lane_short hs hp ht hl (i := l) (j := k) hd)
  · rintro v ⟨e,he,hv,h1,h2⟩
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,mem_Ico.mpr ⟨h1.le,h2⟩⟩

def Charge (P : G.Walk a b) (i j k : Lane G A B T) (z : V) :=
  z ∈ i.p.support ∨ Skipped P i j k z ∨ Skipped P i k j z

lemma charge_small (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hl : lo < hi) (h : Best P i j k) :
    ∃ F : Finset ℕ, F.card ≤ 3*d+1 ∧ ∀ v, Charge P i j k v → pos P v ∈ F := by
  obtain ⟨F,hF,hf⟩ := skipped_small hs hp ht hl h
  obtain ⟨K,hK,hk⟩ := skipped_small hs hp ht hl h.swap.rotate
  let H := i.p.support.toFinset.image (pos P)
  have hh : H.card ≤ d + 1 := by
    apply card_image_le.trans
    rw [List.toFinset_card_of_nodup i.path.support_nodup,length_support]
    exact Nat.add_le_add_right (lane_short hs hp ht hl (i := i) (j := j) h.sep.1) _
  refine ⟨H ∪ (F ∪ K),?_,?_⟩
  · have := card_union_le F K
    have := card_union_le H (F ∪ K)
    omega
  · intro v hv
    rw [mem_union,mem_union]
    exact hv.imp (fun h => mem_image.mpr ⟨v,List.mem_toFinset.mpr h,rfl⟩)
      (fun h => h.imp (hf v) (hk v))

lemma charge_of_gap (h : Best P i j k) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (hz : z ∈ P.support) (hu : z ∉ Used i j k) (h1 : pos P x < pos P z) (h2 : pos P z < pos P y)
    (h3 : ∀ v ∈ P.support, pos P x < pos P v → pos P v < pos P y → v ∉ Used i j k)
    {q : G.Walk x y} (hq : Gap P (Left P lo) (Right P hi) T (Used i j k) q) (hs : Slice P q)
    (hx' : x ∈ i.p.support) (hy' : y ∈ Used i j k) : Charge P i j k z := by
  rcases hy' with hy'|hy'|hy'
  · exact (h.no_same hq hx' hy' hz hu h1 h2).elim
  · exact .inr (.inl ⟨(x,y),⟨hx',hy',hx,hy,⟨z,hz,h1,h2,hu⟩,h3,q,hq,hs⟩,hz,h1,h2⟩)
  · have hu' : Used i k j = Used i j k := (Used.rotate j i k).trans (Used.swap i j k)
    rw [← hu'] at h3 hq hu
    exact .inr (.inr ⟨(x,y),⟨hx',hy',hx,hy,⟨z,hz,h1,h2,hu⟩,h3,q,hq,hs⟩,hz,h1,h2⟩)

lemma covered (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hb : hi ≤ P.length) (h : Best P i j k) (hz : z ∈ P.support)
    (hl : lo + d < pos P z) (hr : pos P z + d < hi) :
    Charge P i j k z ∨ Charge P j k i z ∨ Charge P k i j z := by
  by_cases hu : z ∈ Used i j k
  · rcases hu with h'|h'|h'
    · exact .inl (.inl h')
    · exact .inr (.inl (.inl h'))
    · exact .inr (.inr (.inl h'))
  obtain ⟨x,hx,y,hy,h1,h2,hxz,hzy,hc⟩ := neighbors_frame hp hb hz (by omega) (by omega) hu
  have hd := frame_short hs hp ht hx hy h1 h2 hc
  have xl : lo < pos P x := by omega
  have yr : pos P y < hi := by omega
  have used : ∀ v ∈ Frame i j k, lo < pos P v → pos P v < hi → v ∈ Used i j k := by
    rintro v ((hv|hv)|hv) hvx hvy
    · exact (hvx.not_ge hv.2).elim
    · exact (hvy.not_ge hv.2).elim
    · exact hv
  have hx' := used x h1 xl (by omega)
  have hy' := used y h2 (by omega) yr
  have hc' : ∀ v ∈ P.support, pos P x < pos P v → pos P v < pos P y → v ∉ Used i j k :=
    fun v hv h1 h2 hw => hc _ hv h1 h2 (.inr hw)
  obtain ⟨q,hq,hs'⟩ := gap_of_clear hp ht hx hy xl yr hc' (by omega)
  rcases hx' with hx'|hx'|hx'
  · exact .inl (charge_of_gap h hx hy hz hu hxz hzy hc' hq hs' hx' hy')
  · rw [← Used.rotate i j k] at hu hc' hq hy'
    exact .inr (.inl (charge_of_gap h.rotate hx hy hz hu hxz hzy hc' hq hs' hx' hy'))
  · rw [← Used.rotate i j k,← Used.rotate j k i] at hu hc' hq hy'
    exact .inr (.inr (charge_of_gap h.rotate.rotate hx hy hz hu hxz hzy hc' hq hs' hx' hy'))

lemma close_cuts (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hb : hi ≤ P.length) (hl : lo < hi) (h : Best P i j k) : hi ≤ lo + 11*d + 4 := by
  obtain ⟨F,hF,hf⟩ := charge_small hs hp ht hl h
  obtain ⟨K,hK,hk⟩ := charge_small hs hp ht hl h.rotate
  obtain ⟨H,hH,hh⟩ := charge_small hs hp ht hl h.rotate.rotate
  have hsub : Ico (lo+d+1) (hi-d) ⊆ F ∪ (K ∪ H) := by
    intro r hr
    obtain ⟨hr1,hr2⟩ := mem_Ico.mp hr
    obtain ⟨z,hz,rfl⟩ := has_pos P hp (show r ≤ P.length by omega)
    rw [mem_union,mem_union]
    exact (covered hs hp ht hb h hz (by omega) (by omega)).imp (hf z) (fun h => h.imp (hk z) (hh z))
  have hcard := card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have := card_union_le F (K ∪ H)
  have := card_union_le K H
  omega
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b x y z : V} {P : G.Walk a b} {lo hi d : ℕ} {A B T : Set V}

def Barrier (G : SimpleGraph V) (T : Set V) (P : G.Walk a b) (lo hi : ℕ) (D : Finset V) :=
  ∀ x ∈ Left P lo, ∀ y ∈ Right P hi, ∀ q : G.Walk x y,
    (∀ v ∈ q.support, v ∈ T ∧ v ∉ D) → False

lemma barrier (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hb : hi ≤ P.length) (hl : lo + 11*d + 4 < hi) :
    ∃ D : Finset V, D.card ≤ 2 ∧ Barrier G T P lo hi D := by
  by_contra hn
  have h : ∀ D : Finset V, D.card < 3 → ∃ a ∈ Left P lo, ∃ b ∈ Right P hi, ∃ p : G.Walk a b,
      ∀ v ∈ p.support, v ∈ T ∧ v ∉ D := by
    intro D hd
    by_contra hf
    exact hn ⟨D,by omega,fun _ hx _ hy q hq => hf ⟨_,hx,_,hy,q,hq⟩⟩
  obtain ⟨f,g,p,hp',hd⟩ := disjoint_paths_avoiding_small_cuts G 3 _ _ _ h
  have he : ∀ u, ∃ i : Lane G (Left P lo) (Right P hi) T, i.p.support ⊆ (p u).support := by
    intro u
    obtain ⟨hx,hy,_,hu⟩ := hp' u
    obtain ⟨x,hx',y,hy',q,hsub,hq,_,h1,h2⟩ := time_to_hit (p := p u) hx hy
      (fun v _ h1 h2 => (show lo < hi by omega).not_ge (h2.2.trans h1.2))
    exact ⟨⟨x,y,q,hq,hx',hy',fun v hv => hu _ (hsub hv),h1,h2⟩,hsub⟩
  choose L hL using he
  have hd' : ∀ u v, u ≠ v → (L u).p.support.Disjoint (L v).p.support :=
    fun u v huv _ h1 h2 => hd u v huv (hL u h1) (hL v h2)
  have hsp : Splits (L 0) (L 1) (L 2) :=
    ⟨hd' 0 1 (by decide),hd' 0 2 (by decide),hd' 1 2 (by decide)⟩
  obtain ⟨i,j,k,hb'⟩ := best_exists P hsp
  exact hl.not_ge (close_cuts hs hp ht hb (by omega) hb')
end OP3440.Linear

theorem op3440_short_cycles_two_vertex_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Set V) (d : ℕ)
    (hs : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → G.Adj y x →
      (∀ v ∈ Q.support, v ∈ T) → Q.length + 1 ≤ d)
    {a b : V} (P : G.Walk a b) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (lo hi : ℕ) (hl : lo + 11*d + 4 < hi) (hb : hi ≤ P.length) :
    ∃ D : Finset V, D.card ≤ 2 ∧
      ∀ x ∈ P.support, P.support.idxOf x ≤ lo →
        ∀ y ∈ P.support, hi ≤ P.support.idxOf y →
          ∀ q : G.Walk x y, (∀ v ∈ q.support, v ∈ T) → ∃ v ∈ q.support, v ∈ D := by
  have h : OP3440.Linear.Short G T d := by
    rintro _ ⟨x,y,Q,hq,ha,hv,rfl⟩
    exact hs _ _ Q hq ha hv
  obtain ⟨D,hD,hd⟩ := OP3440.Linear.barrier h hp ht hb hl
  refine ⟨D,hD,?_⟩
  intro x hx hu y hy hv q hq
  by_contra! hn
  exact hd _ ⟨hx,hu⟩ _ ⟨hy,hv⟩ q (fun _ h => ⟨hq _ h,hn _ h⟩)
