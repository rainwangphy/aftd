import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Support

/-!
# op3440_parallel_track_separation

Topic: graphs   Node: 7238e149720e

Provenance: helper lemma. Parallel-track lemma for the interval separator for OP-3440. Adapts the shortest-connection switching step of arXiv:2612.14683, Section 2, to two endpoint-constrained paths.

Consider paths P and R each longest for its own endpoints in a finite graph. Write their supports as disjoint unions S ∪ X ∪ ⋃ Uᵢ and S ∪ Y ∪ ⋃ Wᵢ, with S exactly their common vertices. For each i assume Uᵢ and Wᵢ are the nonempty interiors of subpaths between the same two distinct common vertices in either orientation. Then every walk from Uᵢ to Wᵢ meets S ∪ X and also S ∪ Y.
-/

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {U W : Set V}

def Long (P : G.Walk a b) : Prop :=
  P.IsPath ∧ ∀ q : G.Walk a b, q.IsPath → q.length ≤ P.length

def Part (P : G.Walk a b) (X : Set V) : Prop :=
  ∃ (u v : V) (m : G.Walk u v), m.IsSubwalk P ∧ ∀ z, z ∈ m.support ↔ z ∈ X

def Side (P : G.Walk a b) (s t : V) (X : Set V) : Prop :=
  ∃ m : G.Walk s t, (m.IsSubwalk P ∨ m.reverse.IsSubwalk P) ∧
    (∀ z, z ∈ m.support ↔ z = s ∨ z = t ∨ z ∈ X)

lemma infix_skip {l m r q : List V} (h : q <:+: l ++ (m ++ r))
    (hn : m ≠ []) (hd : m.Disjoint q) : q <:+: l ∨ q <:+: r := by
  induction l with
  | nil =>
    simp only [List.nil_append] at h
    induction m with
    | nil => contradiction
    | cons a m ih =>
      rcases List.infix_cons_iff.mp h with hp|hp
      · cases q with
        | nil => exact .inl (by simp)
        | cons x q =>
          have : x = a := (List.cons_prefix_cons.mp hp).1
          subst x
          exact (hd (by simp : a ∈ a :: m) (by simp)).elim
      · by_cases hm : m = []
        · subst m
          exact .inr hp
        · exact ih hm (fun _ h => hd (List.mem_cons_of_mem _ h)) hp
  | cons a l ih =>
    rcases List.infix_cons_iff.mp h with hp|hp
    · cases m with
      | nil => contradiction
      | cons x m =>
        have hpre : ((a :: l) ++ [x]) <+: (a :: l) ++ (x :: m ++ r) :=
          ⟨m ++ r, by simp⟩
        rcases List.prefix_or_prefix_of_prefix hp hpre with h0|h0
        · by_cases hx : q = (a :: l) ++ [x]
          · exact (hd (by simp : x ∈ x :: m) (by simp [hx])).elim
          have hlen := h0.length_le
          have hne : q.length ≠ ((a :: l) ++ [x]).length := fun he => hx (h0.eq_of_length he)
          have h1 : a :: l <+: ((a :: l) ++ [x]) := List.prefix_append _ _
          rcases List.prefix_or_prefix_of_prefix h0 h1 with hh|hh
          · exact .inl hh.isInfix
          · exact .inl (hh.eq_of_length (by have hlo := hh.length_le; simp at hlen hne hlo ⊢; omega) ▸ List.infix_refl _)
        · exact (hd (by simp : x ∈ x :: m) (h0.subset (by simp))).elim
    · exact (ih hp).imp_left List.infix_cons

lemma support_three (l : G.Walk a x) (m : G.Walk x y) (r : G.Walk y b) (hn : x ≠ y) :
    ((l.append m).append r).support =
      l.support ++ (m.support.tail.dropLast ++ r.support) := by
  rw [← append_assoc,support_append, support_append_eq_support_dropLast_append m]
  obtain ⟨_,_,_,rfl⟩ := exists_eq_cons_of_ne hn m
  simp [List.dropLast_cons_of_ne_nil, support_ne_nil]

lemma support_inside {m : G.Walk x y} (hm : m.IsPath) (hn : x ≠ y) (v : V) :
    v ∈ m.support.tail.dropLast ↔ v ∈ m.support ∧ v ≠ x ∧ v ≠ y := by
  have h : m.support = x :: (m.support.tail.dropLast ++ [y]) := by
    obtain ⟨_,_,_,rfl⟩ := exists_eq_cons_of_ne hn m
    simp only [support_cons,List.tail_cons,dropLast_support_concat]
  have he : ∀ L : List V, m.support = x :: (L ++ [y]) →
      (v ∈ L ↔ v ∈ m.support ∧ v ≠ x ∧ v ≠ y) := by
    intro L he
    have h0 := hm.support_nodup
    rw [he] at h0 ⊢
    simp only [List.nodup_cons,List.nodup_append',List.mem_append,List.mem_cons,
      List.mem_singleton,List.disjoint_left] at h0 ⊢
    grind
  exact he _ h

lemma stable_subwalk {l : G.Walk a x} {m n : G.Walk x y} {r : G.Walk y b}
    {q : G.Walk z w} (hn : x ≠ y) (hu : m.support.tail.dropLast ≠ [])
    (hd : m.support.tail.dropLast.Disjoint q.support)
    (hq : q.IsSubwalk ((l.append m).append r)) :
    q.IsSubwalk ((l.append n).append r) := by
  rw [isSubwalk_iff_support_isInfix,support_three _ _ _ hn] at hq ⊢
  rcases infix_skip hq hu hd with h|h
  · exact h.trans (List.prefix_append _ _).isInfix
  · exact h.trans ((List.suffix_append _ _).trans (List.suffix_append _ _)).isInfix

lemma subpath_ispath {m : G.Walk x y} (h : P.IsPath) (hm : m.IsSubwalk P) : m.IsPath :=
  IsPath.mk' ((isSubwalk_iff_support_isInfix.mp hm).sublist.nodup h.support_nodup)

lemma direct_max {m : G.Walk x y} (h : Long P) (hm : m.IsSubwalk P)
    (hn : x ≠ y) (q : G.Walk x y) (hq : q.IsPath)
    (ha : ∀ v ∈ q.support, v ∈ P.support → v = x ∨ v = y) : q.length ≤ m.length := by
  obtain ⟨l,r,rfl⟩ := hm
  exact middle_max h.1 h.2 hn q hq ha

lemma segment_max {m : G.Walk x y} (h : Long P)
    (hm : m.IsSubwalk P ∨ m.reverse.IsSubwalk P)
    (hn : x ≠ y) (q : G.Walk x y) (hq : q.IsPath)
    (ha : ∀ v ∈ q.support, v ∈ P.support → v = x ∨ v = y) : q.length ≤ m.length := by
  rcases hm with hm|hm
  · exact direct_max h hm hn q hq ha
  · simpa using direct_max h hm hn.symm q.reverse hq.reverse
      (fun v hv hw => (ha v (by simpa using hv) hw).symm)

lemma side_info {m : G.Walk x y} (h : P.IsPath)
    (hm : m.IsSubwalk P ∨ m.reverse.IsSubwalk P) : m.IsPath ∧ m.support ⊆ P.support := by
  rcases hm with hm|hm
  · exact ⟨subpath_ispath h hm,hm.support_subset⟩
  · exact ⟨by simpa using (subpath_ispath h hm).reverse,
      fun _ hv => hm.support_subset (by simpa using hv)⟩

lemma replace_path {l : G.Walk a x} {m n : G.Walk x y} {r : G.Walk y b}
    (h : Long ((l.append m).append r)) (hn : x ≠ y)
    (hq : n.IsPath) (ha : ∀ v ∈ n.support, v ∈ ((l.append m).append r).support → v = x ∨ v = y)
    (he : m.length = n.length) : Long ((l.append n).append r) := by
  have h1 := h.1.of_append_left
  have hh : (l.append n).IsPath := by
    apply join h1.of_append_left hq
    intro v hv hw
    rcases ha v hw (by simp [mem_support_append_iff,hv]) with h0|rfl
    · exact h0
    · exact (h1.ne_of_mem_support_of_append hn.symm hv m.end_mem_support rfl).elim
  refine ⟨join hh h.1.of_append_right ?_,fun q hq => by simpa [he] using h.2 q hq⟩
  intro v hv hw
  by_contra hvy
  apply h.1.ne_of_mem_support_of_append hvy _ hw rfl
  rcases (mem_support_append_iff _ _).mp hv with hv|hv
  · exact support_subset_support_append_left _ _ hv
  · have h0 := (ha v hv (by simp [mem_support_append_iff,hw])).resolve_right hvy
    subst v
    exact support_subset_support_append_left l m l.end_mem_support
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {U W : Set V}

def Retains (P Q : G.Walk a b) (U : Set V) : Prop :=
  ∀ {x y : V} (p : G.Walk x y), p.IsSubwalk P → (∀ v ∈ p.support, v ∉ U) → p.IsSubwalk Q

lemma switch_direct {m n : G.Walk x y}
    (h : Long P) (hn : x ≠ y) (hm : m.IsSubwalk P) (hnp : n.IsPath)
    (he : m.length = n.length)
    (hu : ∀ v, v ∈ m.support ↔ v = x ∨ v = y ∨ v ∈ U)
    (hw : ∀ v, v ∈ n.support ↔ v = x ∨ v = y ∨ v ∈ W)
    (hU : U.Nonempty) (hx : x ∉ U) (hy : y ∉ U)
    (hd : ∀ v ∈ W, v ∉ P.support) :
    ∃ Q : G.Walk a b, Long Q ∧ Retains P Q U ∧
      (∀ v, v ∈ Q.support ↔ (v ∈ P.support ∧ v ∉ U) ∨ v ∈ W) ∧ Side Q x y W := by
  obtain ⟨l,r,rfl⟩ := hm
  have hm' := h.1.of_append_left.of_append_right
  have hn' := replace_path (n := n) h hn hnp (by
    intro v hv hv'
    rcases (hw v).mp hv with ht|ht|ht
    · exact .inl ht
    · exact .inr ht
    · exact (hd _ ht hv').elim) he
  have hnot : m.support.tail.dropLast ≠ [] := by
    obtain ⟨v,hv⟩ := hU
    have hm0 : v ∈ m.support.tail.dropLast := (support_inside hm' hn _).mpr
      ⟨(hu v).mpr (.inr (.inr hv)),by rintro rfl; exact hx hv,by rintro rfl; exact hy hv⟩
    intro h0
    simp [h0] at hm0
  refine ⟨_,hn',?_,?_,n,.inl ⟨l,r,rfl⟩,hw⟩
  · intro u v q hq hq'
    apply stable_subwalk hn hnot _ hq
    intro t ht hq''
    have ht' := (support_inside hm' hn _).mp ht
    exact hq' _ hq'' ((((hu t).mp ht'.1).resolve_left ht'.2.1).resolve_left ht'.2.2)
  · intro v
    have h1 : v ∈ U → v ∉ l.support ∧ v ∉ r.support := by
      intro hv
      have hmx := (hu v).mpr (.inr (.inr hv))
      have hne : v ≠ x := by rintro rfl; exact hx hv
      have hne' : v ≠ y := by rintro rfl; exact hy hv
      exact ⟨fun hl => h.1.of_append_left.ne_of_mem_support_of_append hne hl hmx rfl,
        fun hr => h.1.ne_of_mem_support_of_append hne'
          (support_subset_support_append_right l _ hmx) hr rfl⟩
    simp only [mem_support_append_iff,hu,hw]
    grind

lemma switch_one
    (h : Long P) (k : Long R) (hn : x ≠ y)
    (hm : Side P x y U) (hr : Side R x y W)
    (hU : U.Nonempty) (hx : x ∉ U) (hy : y ∉ U)
    (hd : ∀ v ∈ W, v ∉ P.support) (hd' : ∀ v ∈ U, v ∉ R.support) :
    ∃ Q : G.Walk a b, Long Q ∧ Retains P Q U ∧
      (∀ v, v ∈ Q.support ↔ (v ∈ P.support ∧ v ∉ U) ∨ v ∈ W) ∧ Side Q x y W := by
  obtain ⟨m,hm,hu⟩ := hm
  obtain ⟨n,hr,hw⟩ := hr
  have h1 := (side_info h.1 hm).1
  have h2 := (side_info k.1 hr).1
  have he : m.length = n.length := by
    apply le_antisymm
    · apply segment_max k hr hn m h1
      intro v hv ht
      have := (hu v).mp hv
      grind
    · apply segment_max h hm hn n h2
      intro v hv ht
      have := (hw v).mp hv
      grind
  rcases hm with hm|hm
  · exact switch_direct h hn hm h2 he hu hw hU hx hy hd
  have huu : ∀ v, v ∈ m.reverse.support ↔ v = y ∨ v = x ∨ v ∈ U := by
    intro v
    rw [support_reverse,List.mem_reverse,hu]; tauto
  have hww : ∀ v, v ∈ n.reverse.support ↔ v = y ∨ v = x ∨ v ∈ W := by
    intro v
    rw [support_reverse,List.mem_reverse,hw]; tauto
  obtain ⟨Q,hq,hs,hh,p,hp,hp'⟩ :=
    switch_direct h hn.symm hm h2.reverse (by simpa using he) huu hww hU hy hx hd
  refine ⟨Q,hq,hs,hh,p.reverse,?_,?_⟩
  · simpa using hp.symm
  · intro v
    rw [support_reverse,List.mem_reverse,hp']; tauto

lemma Part.keep {Q : G.Walk a b} (h : Part P W) (hQ : Retains P Q U)
    (hw : ∀ v ∈ W, v ∉ U) : Part Q W := by
  obtain ⟨x,y,m,hm,hs⟩ := h
  exact ⟨x,y,m,hQ m hm (fun v hv => hw _ ((hs v).mp hv)),hs⟩

lemma Side.keep {Q : G.Walk a b} (h : Side P x y W) (hQ : Retains P Q U)
    (hx : x ∉ U) (hy : y ∉ U) (hw : ∀ v ∈ W, v ∉ U) : Side Q x y W := by
  obtain ⟨m,hm,hs⟩ := h
  have hd : ∀ v ∈ m.support, v ∉ U := by
    intro v hv
    rcases (hs v).mp hv with rfl|rfl|hh
    · exact hx
    · exact hy
    · exact hw v hh
  exact ⟨m,hm.imp (fun h => hQ _ h hd) (fun h => hQ _ h (by simpa using hd)),hs⟩
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {n : ℕ}
  {S X Y : Set V} {U W : Fin n → Set V} {s t : Fin n → V}

structure Layout (P : G.Walk a b) (R : G.Walk c d)
    (S X : Set V) (U : Fin n → Set V) (s t : Fin n → V) : Prop where
  longest : Long P
  cover : ∀ v, v ∈ P.support ↔ v ∈ S ∨ v ∈ X ∨ ∃ i, v ∈ U i
  free : ∀ v ∈ X, v ∉ R.support
  side : ∀ i, Side P (s i) (t i) (U i)
  pos : ∀ i, (U i).Nonempty
  distinct : ∀ i, s i ≠ t i
  clear : ∀ i, ∀ v ∈ U i, v ∉ R.support
  away : ∀ i, ∀ v ∈ U i, v ∉ X
  unique : ∀ i j, ∀ v ∈ U i, v ∈ U j → i = j

lemma Layout.core (h : Layout P R S X U s t) {v : V} (hv : v ∈ S) : v ∈ P.support :=
  (h.cover v).mpr (.inl hv)
lemma Layout.rest (h : Layout P R S X U s t) {v : V} (hv : v ∈ X) : v ∈ P.support :=
  (h.cover v).mpr (.inr (.inl hv))
lemma Layout.incl (h : Layout P R S X U s t) {i : Fin n} {v : V} (hv : v ∈ U i) :
    v ∈ P.support := (h.cover v).mpr (.inr (.inr ⟨i,hv⟩))
lemma Layout.ends (h : Layout P R S X U s t) (i : Fin n) :
    s i ∈ P.support ∧ t i ∈ P.support := by
  obtain ⟨m,hm,-⟩ := h.side i
  have hi := (side_info h.longest.1 hm).2
  exact ⟨hi m.start_mem_support,hi m.end_mem_support⟩

def Selected (U W : Fin n → Set V) (F : Finset (Fin n)) (i : Fin n) : Set V :=
  if i ∈ F then W i else U i

lemma select_many (h : Layout P R S X U s t) (k : Layout R P S Y W s t)
    (F : Finset (Fin n)) :
    ∃ Q : G.Walk a b, Long Q ∧
      (∀ v, v ∈ Q.support ↔ v ∈ S ∨ v ∈ X ∨ ∃ i, v ∈ Selected U W F i) ∧
      (∀ i, Side Q (s i) (t i) (Selected U W F i)) ∧
      Retains P Q (S ∪ X)ᶜ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨P,h.longest,by simpa [Selected] using h.cover,by simpa [Selected] using h.side,
      fun _ hp _ => hp⟩
  | @insert i F hi ih =>
    obtain ⟨Q,hQ,hc,ha,hb⟩ := ih
    have old : Selected U W F i = U i := by simp [Selected,hi]
    have new : Selected U W (insert i F) i = W i := by simp [Selected]
    have keep (j : Fin n) (hne : j ≠ i) :
        Selected U W (insert i F) j = Selected U W F j := by simp [Selected,hne]
    have hd : ∀ v ∈ W i, v ∉ Q.support := by
      intro v hv hv'
      have hm := k.clear _ _ hv
      rcases (hc v).mp hv' with hs|hx|⟨j,hj⟩
      · exact hm (h.core hs)
      · exact hm (h.rest hx)
      · unfold Selected at hj
        split at hj
        · rename_i he
          exact hi ((k.unique _ _ _ hj hv) ▸ he)
        · exact hm (h.incl hj)
    have dis (j : Fin n) (hne : j ≠ i) : ∀ v ∈ Selected U W F j, v ∉ U i := by
      intro v hv hv'
      unfold Selected at hv
      split at hv
      · exact h.clear _ _ hv' (k.incl hv)
      · exact hne (h.unique _ _ _ hv hv')
    obtain ⟨Q',hq,hr,he,hs⟩ := switch_one hQ k.longest (h.distinct i)
      (show Side Q (s i) (t i) (U i) from old ▸ ha i) (k.side i) (h.pos i)
      (fun hu => h.clear _ _ hu (k.ends i).1) (fun hu => h.clear _ _ hu (k.ends i).2)
      hd (h.clear i)
    refine ⟨Q',hq,?_,?_,?_⟩
    · intro v
      rw [he,hc]
      constructor
      · rintro (⟨hs|hx|⟨j,hj⟩,hu⟩|hw)
        · exact .inl hs
        · exact .inr (.inl hx)
        · have hn : j ≠ i := by rintro rfl; exact hu (old ▸ hj)
          exact .inr (.inr ⟨j,(keep j hn).symm ▸ hj⟩)
        · exact .inr (.inr ⟨i,new.symm ▸ hw⟩)
      · rintro (hs|hx|⟨j,hj⟩)
        · exact .inl ⟨.inl hs,fun hu => h.clear _ _ hu (k.core hs)⟩
        · exact .inl ⟨.inr (.inl hx),fun hu => h.away _ _ hu hx⟩
        · by_cases hn : j = i
          · subst j
            exact .inr (new ▸ hj)
          · rw [keep _ hn] at hj
            exact .inl ⟨.inr (.inr ⟨_,hj⟩),dis _ hn v hj⟩
    · intro j
      by_cases hn : j = i
      · subst j
        rw [new]
        exact hs
      rw [keep j hn]
      exact (ha j).keep hr (fun hu => h.clear _ _ hu (k.ends j).1)
        (fun hu => h.clear _ _ hu (k.ends j).2) (dis _ hn)

    · intro x y m hm hx
      apply hr m (hb m hm hx)
      intro v hv hu
      exact hx _ hv (fun hf => hf.elim
        (fun hs => h.clear _ _ hu (k.core hs)) (h.away _ _ hu))

end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {X Y : Set V}

def Arc (P : G.Walk a b) (x y : V) (X : Set V) : Prop :=
  ∃ m : G.Walk x y, (m.IsSubwalk P ∨ m.reverse.IsSubwalk P) ∧
    ∀ v ∈ m.support, v ∈ X ∨ v = x ∨ v = y

lemma Part.arc (h : Part P X) (hx : x ∈ X) (hy : y ∈ X) : Arc P x y X := by
  obtain ⟨u,v,m,hm,he⟩ := h
  rcases order_paths ((he x).mpr hx) ((he y).mpr hy) with ⟨l,q,r,rfl⟩|⟨l,q,r,rfl⟩
  · have hh : q.IsSubwalk ((l.append q).append r) := ⟨l,r,rfl⟩
    exact ⟨q,.inl (hh.trans hm),fun t ht => .inl ((he _).mp (hh.support_subset ht))⟩
  · have hh : q.IsSubwalk ((l.append q).append r) := ⟨l,r,rfl⟩
    exact ⟨q.reverse,.inr (by simpa using hh.trans hm),
      fun t ht => .inl ((he _).mp (hh.support_subset (by simpa using ht)))⟩

lemma Side.arc (h : Side P x y X) (hp : P.IsPath) (hz : z ∈ X) (hne : z ≠ y) :
    Arc P z x X := by
  obtain ⟨m,hm,he⟩ := h
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp ((he _).mpr (.inr (.inr hz)))
  have h1 : l.IsSubwalk (l.append r) := isSubwalk_of_append_left rfl
  have h2 : l.reverse.IsSubwalk (l.append r).reverse := by
    rw [reverse_append]
    exact isSubwalk_of_append_right rfl
  have hl := (side_info hp hm).1
  refine ⟨l.reverse,hm.symm.imp h2.trans (fun h => by simpa using h1.trans h),?_⟩
  intro v hv
  rw [support_reverse,List.mem_reverse] at hv
  rcases (he v).mp (h1.support_subset hv) with hv'|rfl|hv'
  · exact .inr (.inr hv')
  · exact (hl.ne_of_mem_support_of_append hne.symm hv r.end_mem_support rfl).elim
  · exact .inl hv'

lemma no_links [Fintype V] {p : G.Walk x z} {q : G.Walk y w}
    (h : Long P) (k : Long R) (hm : Arc P x y X) (hn : Arc R z w Y)
    (hx : ∀ v ∈ X, v ∉ R.support) (hy : ∀ v ∈ Y, v ∉ P.support)
    (hp : Clean P R p) (hq : Clean P R q) (hd : p.support.Disjoint q.support)
    (hpos : x ≠ z) : False := by
  classical
  have hxy : x ≠ y := by rintro rfl; exact hd p.start_mem_support q.start_mem_support
  have hzw : z ≠ w := by rintro rfl; exact hd p.end_mem_support q.end_mem_support
  obtain ⟨m,hm,hm'⟩ := hm
  obtain ⟨n,hn,hn'⟩ := hn
  have hs : ∀ v, v ∈ P.support → v ∈ R.support →
      v ∈ P.support.toFinset ∩ R.support.toFinset := by simp only [Finset.mem_inter,List.mem_toFinset]; tauto
  obtain ⟨h1,h2⟩ := side_info h.1 hm
  obtain ⟨k1,k2⟩ := side_info k.1 hn
  have h3 := replacement h.1 h.2 hs hp hq hd k1 k2
    (fun v hv hv' => (hn' v hv).resolve_left
      (fun hv => hy _ hv (List.mem_toFinset.mp (Finset.mem_inter.mp hv').1))) (segment_max h hm hxy)
  have h4 := replacement k.1 k.2 (fun v a b => hs v b a) hp.rev hq.rev
    (by simpa using hd) h1 h2 (fun v hv hv' => (hm' v hv).resolve_left
      (fun hv => hx _ hv (List.mem_toFinset.mp (Finset.mem_inter.mp hv').2))) (segment_max k hn hzw)
  rw [length_reverse,length_reverse] at h4
  obtain ⟨_,_,_,rfl⟩ := exists_eq_cons_of_ne hpos p
  rw [length_cons] at h3 h4
  omega

lemma no_touch [Fintype V] {p : G.Walk x z}
    (h : Long P) (k : Long R) (hm : Arc P x y X) (hn : Arc R z y Y)
    (hx : ∀ v ∈ X, v ∉ R.support) (hy : ∀ v ∈ Y, v ∉ P.support)
    (hp : Clean P R p) (hpos : x ≠ z) : False := by
  have hnil : Clean P R (.nil : G.Walk y y) := ⟨IsPath.nil,by simp,by simp⟩
  have hd : p.support.Disjoint (.nil : G.Walk y y).support := by
    intro u hu hv
    rw [mem_support_nil_iff] at hv
    subst u
    have hi := (side_info h.1 hm.choose_spec.1).2 hm.choose.end_mem_support
    have hj := (side_info k.1 hn.choose_spec.1).2 hn.choose.end_mem_support
    exact hpos ((hp.2.1 _ hu hi).symm.trans (hp.2.2 _ hu hj))
  exact no_links h k hm hn hx hy hp hnil hd hpos
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {n : ℕ}
  {S X Y : Set V} {U W : Fin n → Set V} {s t : Fin n → V}

lemma shortest_pair {Z : Set V}
    (hd : ∀ i j, ∀ v ∈ U i, v ∉ W j)
    (hh : ∃ i, ∃ x ∈ U i, ∃ y ∈ W i, ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∉ Z) :
    ∃ i, ∃ x ∈ U i, ∃ y ∈ W i, ∃ p : G.Walk x y, p.IsPath ∧ (∀ v ∈ p.support, v ∉ Z) ∧
      ∀ j, ∀ u ∈ p.support, u ∈ U j → ∀ v ∈ p.support, v ∈ W j → u = x ∧ v = y := by
  classical
  let F := fun l => ∃ i, ∃ x ∈ U i, ∃ y ∈ W i, ∃ p : G.Walk x y,
    (∀ v ∈ p.support, v ∉ Z) ∧ p.length = l
  have ex : ∃ l, F l := by
    obtain ⟨i,x,hx,y,hy,p,hp⟩ := hh
    exact ⟨_,i,x,hx,y,hy,p,hp,rfl⟩
  obtain ⟨i,x,hx,y,hy,p,hp,he⟩ := Nat.find_spec ex
  refine ⟨i,x,hx,y,hy,p.bypass,p.bypass_isPath,
    fun _ hv => hp _ (p.support_bypass_subset_support hv),?_⟩
  intro j u hu hu' v hv hv'
  have hmin : ∀ q : G.Walk u v, q.support ⊆ p.support → p.length ≤ q.length :=
    fun q hq => he.le.trans (Nat.find_min' ex
      ⟨j,_,hu',_,hv',q,fun _ ht => hp _ (hq ht),rfl⟩)
  have huv := p.support_bypass_subset_support hu
  have hvu := p.support_bypass_subset_support hv
  clear hu hv
  rcases order_paths huv hvu with ⟨l,m,r,rfl⟩|⟨l,m,r,rfl⟩
  · have hm : m.IsSubwalk ((l.append m).append r) := ⟨l,r,rfl⟩
    have h := hmin m hm.support_subset
    rw [length_append,length_append] at h
    exact ⟨(eq_of_length_eq_zero (p := l) (by omega)).symm,eq_of_length_eq_zero (p := r) (by omega)⟩
  · have hm : m.IsSubwalk ((l.append m).append r) := ⟨l,r,rfl⟩
    have h := hmin m.reverse (fun _ ht => hm.support_subset (by simpa using ht))
    rw [length_append,length_append,length_reverse] at h
    have he : x = v := eq_of_length_eq_zero (p := l) (by omega)
    exact (hd _ _ _ hx (he.symm ▸ hv')).elim
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {n : ℕ}
  {S X Y : Set V} {U W : Fin n → Set V} {s t : Fin n → V}

lemma no_parallel [Fintype V] (h : Layout P R S X U s t) (k : Layout R P S Y W s t)
    (j : Fin n) (hx : x ∈ U j) (hy : y ∈ W j) (q : G.Walk x y)
    (ha : ∀ v ∈ q.support, v ∉ S ∪ X) : False := by
  classical
  have hd : ∀ i j, ∀ v ∈ U i, v ∉ W j :=
    fun _ _ _ hv hw => h.clear _ _ hv (k.incl hw)
  obtain ⟨i,u,hu,v,hv,p,hp,ho,hm⟩ := shortest_pair (G := G) (Z := S ∪ X) hd
    ⟨j,x,hx,y,hy,q,ha⟩
  let F := Finset.univ.filter fun j => ∃ z ∈ p.support, z ∈ U j
  have he (j) : j ∈ F ↔ ∃ z ∈ p.support, z ∈ U j := by simp [F]
  have hi : i ∈ F := (he i).mpr ⟨_,p.start_mem_support,hu⟩
  obtain ⟨A,hA,hA',hsA,-⟩ := select_many h k (F.erase i)
  obtain ⟨B,hB,hB',hsB,-⟩ := select_many h k F
  have hU : ∀ z ∈ U i, z ∉ B.support := by
    intro z hz hz'
    rcases (hB' z).mp hz' with h0|h0|⟨l,h0⟩
    · exact h.clear _ _ hz (k.core h0)
    · exact h.away _ _ hz h0
    · unfold Selected at h0
      split at h0
      · exact hd _ _ _ hz h0
      · rename_i hne
        exact hne ((h.unique _ _ _ hz h0) ▸ hi)
  have hW : ∀ z ∈ W i, z ∉ A.support := by
    intro z hz hz'
    rcases (hA' z).mp hz' with h0|h0|⟨l,h0⟩
    · exact k.clear _ _ hz (h.core h0)
    · exact k.clear _ _ hz (h.rest h0)
    · unfold Selected at h0
      split at h0
      · rename_i hl
        exact (Finset.mem_erase.mp hl).1 (k.unique _ _ _ h0 hz)
      · exact hd _ _ _ h0 hz
  have hcl : Clean A B p := by
    refine ⟨hp,?_,?_⟩
    · intro z hz hz'
      obtain ⟨l,hl⟩ := ((hA' z).mp hz').resolve_left
        (fun h0 => ho _ hz (.inl h0)) |>.resolve_left (fun h0 => ho _ hz (.inr h0))
      unfold Selected at hl
      split at hl
      · rename_i hf
        obtain ⟨t,ht,ht'⟩ := (he l).mp (Finset.mem_erase.mp hf).2
        have hh := (hm l t ht ht' z hz hl).1
        exact ((Finset.mem_erase.mp hf).1 (h.unique _ _ _ ht' (hh.symm ▸ hu))).elim
      · rename_i hf
        have hl' : l = i := by
          by_contra hn
          exact hf (Finset.mem_erase.mpr ⟨hn,(he l).mpr ⟨z,hz,hl⟩⟩)
        subst l
        exact (hm i z hz hl _ p.end_mem_support hv).1
    · intro z hz hz'
      obtain ⟨l,hl⟩ := ((hB' z).mp hz').resolve_left
        (fun h0 => ho _ hz (.inl h0)) |>.resolve_left (fun h0 => ho _ hz (.inr h0))
      unfold Selected at hl
      split at hl
      · rename_i hf
        obtain ⟨t,ht,ht'⟩ := (he l).mp hf
        exact (hm l t ht ht' z hz hl).2
      · rename_i hf
        exact (hf ((he l).mpr ⟨_,hz,hl⟩)).elim
  have h1 : Side A (s i) (t i) (U i) := by simpa [Selected] using hsA i
  have h2 : Side B (s i) (t i) (W i) := by simpa [Selected,hi] using hsB i
  have h3 : u ≠ t i := fun e => h.clear _ _ hu (e.symm ▸ (k.ends i).2)
  have h4 : v ≠ t i := fun e => k.clear _ _ hv (e.symm ▸ (h.ends i).2)
  exact no_touch hA hB (h1.arc hA.1 hu h3) (h2.arc hB.1 hv h4) hU hW hcl
    (fun e => hd _ _ _ hu (e.symm ▸ hv))
end OP3440

theorem op3440_parallel_track_separation {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b c d : V} {P : G.Walk a b} {R : G.Walk c d} {n : ℕ}
    {S X Y : Set V} {U W : Fin n → Set V} {s t : Fin n → V}
    (h : OP3440.Layout P R S X U s t) (g : OP3440.Layout R P S Y W s t)
    (i : Fin n) {x y : V} (hx : x ∈ U i) (hy : y ∈ W i) (p : G.Walk x y) :
    (∃ v ∈ p.support, v ∈ S ∪ X) ∧ (∃ v ∈ p.support, v ∈ S ∪ Y) := by
  constructor
  · by_contra! ha
    exact OP3440.no_parallel h g i hx hy p ha
  · by_contra! ha
    exact OP3440.no_parallel g h i hy hx p.reverse (by simpa using ha)
