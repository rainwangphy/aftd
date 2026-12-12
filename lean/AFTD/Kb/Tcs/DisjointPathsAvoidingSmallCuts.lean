import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Support

/-!
# disjoint_paths_avoiding_small_cuts

Topic: graphs   Node: fa82bd4d1143

Provenance: helper lemma. Classical vertex separation and path packing step for OP-3440, as used for two cycles in arXiv:2508.17438, Section 2. Here trivial paths and an allowed vertex set are included.

In a finite simple graph G let A, B, T be vertex sets and k a natural number. Suppose that after any deletion of fewer than k vertices there is a walk from A to B whose entire support lies in T and avoids the deleted vertices. Then there are k pairwise vertex-disjoint simple paths with starts in A, ends in B and all their vertices in T. Terminal sets may overlap and trivial paths are permitted.
-/

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

def Within (G : SimpleGraph V) (T : Set V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ T

lemma within_cut [Fintype V] {k : ℕ} (hG : simple_graph_is_k_connected G k)
    {D : Finset V} (hn : D.card < k) : Within G (D : Set V)ᶜ := by
  intro x hx y hy
  let U := (D : Set V)ᶜ
  let f : (G.induce U) →g G := (Embedding.induce U).toHom
  obtain ⟨q⟩ := (hG.2 D hn).preconnected ⟨x,hx⟩ ⟨y,hy⟩
  let p : G.Walk x y := q.map f
  refine ⟨p,?_⟩
  intro v hv
  have hv : v ∈ q.support.map f := (congrArg (fun l : List V => v ∈ l) (Walk.support_map f q)).mp hv
  obtain ⟨v,-,rfl⟩ := List.mem_map.mp hv
  exact v.2

end OP3440

namespace OP3440.Flow
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d u v x y z : V}
  {E : Finset (V × V)} {A B : Set V} {S : Finset V} {k : ℕ}

def Allows (E : Finset (V × V)) (p : G.Walk a b) : Prop :=
  ∀ e ∈ p.darts, (e.fst,e.snd) ∈ E

def Large (G : SimpleGraph V) (E : Finset (V × V)) (A B : Set V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card < k → ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
    Allows E p ∧ ∀ v ∈ p.support, v ∉ S

def Packing (G : SimpleGraph V) (E : Finset (V × V)) (A B : Set V) (k : ℕ) : Prop :=
  ∃ (f g : Fin k → V) (p : ∀ i, G.Walk (f i) (g i)),
    (∀ i, f i ∈ A ∧ g i ∈ B ∧ Allows E (p i) ∧ (p i).IsPath) ∧
    ∀ i j, i ≠ j → (p i).support.Disjoint (p j).support

def Blocks (G : SimpleGraph V) (E : Finset (V × V)) (A B : Set V) (S : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, Allows E p → ∃ v ∈ p.support, v ∈ S

lemma Allows.cons {p : G.Walk b c} {e : G.Adj a b}
    (hp : Allows E p) (h : (a,b) ∈ E) : Allows E (p.cons e) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hd
  · exact h
  exact hp _ hd

lemma allows_cons {p : G.Walk b c} {e : G.Adj a b} :
    Allows E (p.cons e) ↔ (a,b) ∈ E ∧ Allows E p :=
  ⟨fun h => ⟨h _ (List.mem_cons_self ..),fun _ he => h _ (List.mem_cons_of_mem _ he)⟩,
    fun h => h.2.cons h.1⟩

lemma allows_app {p : G.Walk a b} {q : G.Walk b c} :
    Allows E (p.append q) ↔ Allows E p ∧ Allows E q := by
  simp only [Allows,darts_append,List.mem_append,or_imp,forall_and]

lemma Allows.mono {p : G.Walk a b} {D : Finset (V × V)}
    (h : Allows E p) (he : E ⊆ D) : Allows D p := fun e hd => he (h e hd)

lemma split_edge [DecidableEq V] {p : G.Walk a b}
    (h : Allows (insert (u,v) E) p) :
    Allows E p ∨ (G.Adj u v ∧ ∃ (l : G.Walk a u) (r : G.Walk v b),
      Allows E l ∧ Allows E r ∧ l.support ⊆ p.support ∧ r.support ⊆ p.support) := by
  induction p with
  | nil => exact .inl (by simp [Allows])
  | @cons a x b e p ih =>
    obtain ⟨he,hp⟩ := allows_cons.mp h
    rcases Finset.mem_insert.mp he with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rcases ih hp with h0|⟨_,l,r,hl,hr,h1,h2⟩
      · exact .inr ⟨e,.nil,p,by simp [Allows],h0,by simp,
          fun _ hv => List.mem_cons_of_mem _ hv⟩
      · exact .inr ⟨e,.nil,r,by simp [Allows],hr,by simp,
          fun _ hv => List.mem_cons_of_mem _ (h2 hv)⟩
    rcases ih hp with h0|⟨e',l,r,hl,hr,h1,h2⟩
    · exact .inl (h0.cons he)
    · refine .inr ⟨e',l.cons e,r,hl.cons he,hr,?_,fun _ hv => List.mem_cons_of_mem _ (h2 hv)⟩
      intro z hz
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right (fun h => h1 h))

lemma sides [DecidableEq V] (h : Large G (insert (u,v) E) A B k)
    (hc : Blocks G E A B S) (hs : S.card < k) :
    G.Adj u v ∧ u ∉ S ∧ v ∉ S ∧ S.card + 1 = k ∧
    Large G E A (insert u (S : Set V)) k ∧ Large G E (insert v (S : Set V)) B k := by
  have hh : ∀ D : Finset V, D.card < k →
      (∃ a ∈ A, ∃ b ∈ insert u (S : Set V), ∃ p : G.Walk a b, Allows E p ∧
        ∀ z ∈ p.support, z ∉ D) ∧
      (∃ a ∈ insert v (S : Set V), ∃ b ∈ B, ∃ p : G.Walk a b, Allows E p ∧
        ∀ z ∈ p.support, z ∉ D) ∧
      (S ⊆ D → G.Adj u v ∧ u ∉ D ∧ v ∉ D) := by
    intro D hd
    obtain ⟨x,hx,y,hy,p,hp,ha⟩ := h D hd
    rcases split_edge hp with hp|⟨e,l,r,hl,hr,h1,h2⟩
    · obtain ⟨z,hz,hzs⟩ := hc _ hx _ hy _ hp
      obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hz
      exact ⟨⟨x,hx,z,.inr hzs,l,(allows_app.mp hp).1,fun _ hw =>
          ha _ (support_subset_support_append_left l r hw)⟩,
        ⟨z,.inr hzs,y,hy,r,(allows_app.mp hp).2,fun _ hw =>
          ha _ (support_subset_support_append_right l r hw)⟩,
        fun h' => (ha z hz (h' hzs)).elim⟩
    · exact ⟨⟨x,hx,u,.inl rfl,l,hl,fun _ hw => ha _ (h1 hw)⟩,
        ⟨v,.inl rfl,y,hy,r,hr,fun _ hw => ha _ (h2 hw)⟩,
        fun _ => ⟨e,ha _ (h1 l.end_mem_support),ha _ (h2 r.start_mem_support)⟩⟩
  obtain ⟨e,hu,hv⟩ := (hh S hs).2.2 (Finset.Subset.refl S)
  refine ⟨e,hu,hv,?_,fun D hd => (hh D hd).1,fun D hd => (hh D hd).2.1⟩
  by_contra hn
  have hlt : (insert u S).card < k := by rw [Finset.card_insert_of_notMem hu]; omega
  exact ((hh _ hlt).2.2 (Finset.subset_insert _ _)).2.1 (Finset.mem_insert_self _ _)

end OP3440.Flow

namespace OP3440.Flow
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d u v x y z : V}
  {E : Finset (V × V)} {A B : Set V} {S : Finset V} {k : ℕ}

lemma onto [DecidableEq V] (hu : u ∉ S) (hs : S.card + 1 = k)
    {f : Fin k → V} (hm : ∀ i, f i ∈ insert u (S : Set V)) (hi : Function.Injective f) :
    ∀ v ∈ insert u (S : Set V), ∃ i, f i = v := by
  have he : Finset.univ.image f = insert u S := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_insert.mpr (hm i)
    rw [Finset.card_insert_of_notMem hu,hs,Finset.card_image_of_injective _ hi,
      Finset.card_univ,Fintype.card_fin]
  intro v hv
  obtain ⟨i,-,hi⟩ := Finset.mem_image.mp (show v ∈ Finset.univ.image f by
    rw [he]; exact Finset.mem_insert.mpr hv)
  exact ⟨_,hi⟩

lemma no_overlap {p : G.Walk a x} {q : G.Walk y b}
    (hc : Blocks G E A B S)
    (ha : a ∈ A) (hb : b ∈ B) (hp : Allows E p) (hq : Allows E q)
    (hP : p.IsPath) (hQ : q.IsPath)
    (hl : ∀ z ∈ p.support, z ∈ S → z = x) (hr : ∀ z ∈ q.support, z ∈ S → z = y)
    (hne : x ∈ S → x ≠ y) : p.support.Disjoint q.support := by
  intro z hz hz'
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hz
  obtain ⟨m,n,rfl⟩ := mem_support_iff_exists_append.mp hz'
  have hnot : z ∉ S := by
    intro hs
    exact hne ((hl _ hz hs) ▸ hs) ((hl _ hz hs).symm.trans (hr _ hz' hs))
  obtain ⟨w,hw,hs⟩ := hc a ha b hb (l.append n)
    (allows_app.mpr ⟨(allows_app.mp hp).1,(allows_app.mp hq).2⟩)
  have hn : w ≠ z := by rintro rfl; exact hnot hs
  rcases (mem_support_append_iff l n).mp hw with hw|hw
  · have he := hl _ (support_subset_support_append_left l r hw) hs
    exact hP.ne_of_mem_support_of_append hn hw (he.symm ▸ r.end_mem_support) rfl
  · have he := hr _ (support_subset_support_append_right m n hw) hs
    exact hQ.ne_of_mem_support_of_append hn (he.symm ▸ m.start_mem_support) hw rfl

lemma stitch [DecidableEq V] (hc : Blocks G E A B S)
    (e : G.Adj u v) (hu : u ∉ S) (hv : v ∉ S) (hs : S.card + 1 = k)
    (h : Packing G E A (insert u (S : Set V)) k)
    (g : Packing G E (insert v (S : Set V)) B k) :
    Packing G (insert (u,v) E) A B k := by
  classical
  obtain ⟨a,x,p,hp,lp⟩ := h
  obtain ⟨y,b,q,hq,rq⟩ := g
  have xi : Function.Injective x := by
    intro i j he
    by_contra hn
    exact lp i j hn (p i).end_mem_support (he.symm ▸ (p j).end_mem_support)
  have yi : Function.Injective y := by
    intro i j he
    by_contra hn
    exact rq i j hn (q i).start_mem_support (he.symm ▸ (q j).start_mem_support)
  have xo := onto hu hs (fun i => (hp i).2.1) xi
  have yo := onto hv hs (fun i => (hq i).1) yi
  have xl : ∀ i, ∀ z ∈ (p i).support, z ∈ S → z = x i := by
    intro i z hz hs
    obtain ⟨j,rfl⟩ := xo z (.inr hs)
    by_cases he : i = j
    · rw [he]
    exact (lp i j he hz (p j).end_mem_support).elim
  have yr : ∀ i, ∀ z ∈ (q i).support, z ∈ S → z = y i := by
    intro i z hz hs
    obtain ⟨j,rfl⟩ := yo z (.inr hs)
    by_cases he : i = j
    · rw [he]
    exact (rq i j he hz (q j).start_mem_support).elim
  let z := fun i => if x i = u then v else x i
  have hz (i) : z i ∈ insert v (S : Set V) := by
    unfold z
    split
    · exact .inl rfl
    · rename_i hn
      exact .inr (((hp i).2.1).resolve_left hn)
  choose f hf using fun i => yo (z i) (hz i)
  have zi : Function.Injective z := by
    intro i j he
    apply xi
    have h1 := (hp i).2.1
    have h2 := (hp j).2.1
    simp only [Set.mem_insert_iff,Finset.mem_coe] at h1 h2
    unfold z at he
    split at he <;> split at he <;> grind
  have fi : Function.Injective f := fun i j he =>
    zi ((hf i).symm.trans ((congrArg y he).trans (hf j)))
  have cross (i j) (hn : i ≠ j) : (p i).support.Disjoint (q (f j)).support := by
    apply no_overlap hc (hp i).1 (hq _).2.1 (hp _).2.2.1 (hq _).2.2.1
      (hp _).2.2.2 (hq _).2.2.2 (xl i) (yr _)
    intro hxi he
    have hne : x i ≠ u := fun h => hu (h ▸ hxi)
    exact hn (zi (by rw [← hf j,← he]; simp [z,hne]))
  let E' := insert (u,v) E
  have conn : ∀ i, ∃ m : G.Walk (x i) (y (f i)), Allows E' m ∧
      ∀ w ∈ m.support, w = x i ∨ w = y (f i) := by
    intro i
    suffices ∀ a b : V, b = (if a = u then v else a) →
        ∃ m : G.Walk a b, Allows E' m ∧ ∀ w ∈ m.support, w = a ∨ w = b from
      this _ _ (hf i)
    intro a b hb
    split at hb
    · rename_i he
      subst a b
      exact ⟨.cons e .nil,allows_cons.mpr ⟨Finset.mem_insert_self _ _,by simp [Allows]⟩,by simp⟩
    · subst b
      exact ⟨.nil,by simp [Allows]⟩
  choose m hm hmem using conn
  let r := fun i => ((p i).append (m i)).append (q (f i))
  have sub (i) : ∀ z ∈ (r i).support, z ∈ (p i).support ∨ z ∈ (q (f i)).support := by
    intro z hz
    simp only [r,mem_support_append_iff] at hz
    rcases hz with (h|h)|h
    · exact .inl h
    · rcases hmem _ _ h with rfl|rfl
      · exact .inl (p i).end_mem_support
      · exact .inr (q _).start_mem_support
    · exact .inr h
  refine ⟨a,fun i => b (f i),fun i => (r i).bypass,?_,?_⟩
  · intro i
    have h1 : Allows E' (r i) := allows_app.mpr ⟨allows_app.mpr
      ⟨(hp i).2.2.1.mono (Finset.subset_insert _ _),hm i⟩,
      (hq _).2.2.1.mono (Finset.subset_insert _ _)⟩
    exact ⟨(hp i).1,(hq _).2.1,fun _ hd => h1 _ ((r i).darts_bypass_subset_darts hd),
      (r i).bypass_isPath⟩
  · intro i j hn w hi hj
    rcases sub i w ((r i).support_bypass_subset_support hi) with hi|hi <;>
      rcases sub j w ((r j).support_bypass_subset_support hj) with hj|hj
    · exact lp _ _ hn hi hj
    · exact cross _ _ hn hi hj
    · exact cross _ _ hn.symm hj hi
    · exact rq _ _ (fi.ne hn) hi hj
end OP3440.Flow

namespace OP3440.Flow
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {E : Finset (V × V)} {A B : Set V} {S : Finset V} {k : ℕ}

lemma pack (h : Large G E A B k) : Packing G E A B k := by
  classical
  induction E using Finset.induction_on generalizing A B with
  | empty =>
    let S := (A ∩ B).toFinset
    have hs : k ≤ S.card := by
      by_contra! hn
      obtain ⟨a,ha,b,hb,p,hp,hq⟩ := h S hn
      cases p with
      | nil => exact hq _ (start_mem_support .nil) (Set.mem_toFinset.mpr ⟨ha,hb⟩)
      | cons _ _ => exact Finset.notMem_empty _ (allows_cons.mp hp).1
    let f : Fin k ↪ S := (Fin.castLEEmb hs).trans (S.equivFin.symm.toEmbedding)
    refine ⟨fun i => (f i).val,fun i => (f i).val,fun _ => .nil,?_,?_⟩
    · intro i
      have hv : (f i).val ∈ A ∩ B := Set.mem_toFinset.mp (f i).2
      exact ⟨hv.1,hv.2,by simp [Allows],IsPath.nil⟩
    · intro i j hn v hi hj
      exact hn (f.injective (Subtype.ext ((mem_support_nil_iff.mp hi).symm.trans
        (mem_support_nil_iff.mp hj))))
  | @insert e E _ ih =>
    obtain ⟨u,v⟩ := e
    by_cases he : Large G E A B k
    · obtain ⟨a,b,p,hp,hq⟩ := ih he
      exact ⟨a,b,p,fun i => ⟨(hp i).1,(hp i).2.1,
        (hp i).2.2.1.mono (Finset.subset_insert _ _),(hp i).2.2.2⟩,hq⟩
    unfold Large at he
    push Not at he
    obtain ⟨S,hs,hc⟩ := he
    obtain ⟨e,hu,hv,hl,ha,hb⟩ := sides h hc hs
    exact stitch hc e hu hv hl (ih ha) (ih hb)
end OP3440.Flow

theorem disjoint_paths_avoiding_small_cuts {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (A B T : Set V)
    (h : ∀ D : Finset V, D.card < k → ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      ∀ v ∈ p.support, v ∈ T ∧ v ∉ D) :
    ∃ (f g : Fin k → V) (p : ∀ i, G.Walk (f i) (g i)),
      (∀ i, f i ∈ A ∧ g i ∈ B ∧ (p i).IsPath ∧ (∀ v ∈ (p i).support, v ∈ T)) ∧
      ∀ i j, i ≠ j → (p i).support.Disjoint (p j).support := by
  classical
  let E : Finset (V × V) := Finset.univ.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T)
  have he : ∀ {a b : V} (p : G.Walk a b), (∀ v ∈ p.support, v ∈ T) →
      OP3440.Flow.Allows E p := by
    intro a b p
    induction p with
    | nil => simp [OP3440.Flow.Allows]
    | @cons a b c e p ih =>
      intro hp
      apply OP3440.Flow.allows_cons.mpr
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp _ (List.mem_cons_self ..),
        hp _ (List.mem_cons_of_mem _ p.start_mem_support)⟩,
        ih (fun _ hw => hp _ (List.mem_cons_of_mem _ hw))⟩
  have hl : OP3440.Flow.Large G E (A ∩ T) (B ∩ T) k := by
    intro D hd
    obtain ⟨x,hx,y,hy,p,hp⟩ := h D hd
    exact ⟨x,⟨hx,(hp _ p.start_mem_support).1⟩,y,⟨hy,(hp _ p.end_mem_support).1⟩,
      p,he p (fun _ hv => (hp _ hv).1),fun _ hv => (hp _ hv).2⟩
  have recover : ∀ {a b : V} (p : G.Walk a b), a ∈ T → OP3440.Flow.Allows E p →
      ∀ v ∈ p.support, v ∈ T := by
    intro a b p
    induction p with
    | nil => simp [OP3440.Flow.Allows]
    | @cons a b c e p ih =>
      intro ha hp v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact ha
      obtain ⟨he,hp⟩ := OP3440.Flow.allows_cons.mp hp
      exact ih (Finset.mem_filter.mp he).2.2 hp _ hv
  obtain ⟨f,g,p,hp,hq⟩ := OP3440.Flow.pack hl
  exact ⟨f,g,p,fun i => ⟨(hp i).1.1,(hp i).2.1.1,(hp i).2.2.2,
    recover _ (hp i).1.2 (hp i).2.2.1⟩,hq⟩
