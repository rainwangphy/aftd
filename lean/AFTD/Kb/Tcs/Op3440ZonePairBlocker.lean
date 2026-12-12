import AFTD.Prelude
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Support

/-!
# op3440_zone_pair_blocker

Topic: graphs   Node: a3198272356c

Provenance: helper lemma. Mixed and fixed-endpoint adaptation of the segment argument in arXiv:2508.17438, Proposition 2.2, for arXiv:2612.14683, Conjecture 1.

Given two simple paths each of maximum length between its own endpoints in a finite simple graph, mark a set S containing every common vertex. Number the closed intervals on each path from zero by the number of marks already passed, allowing a marked vertex to belong to both adjacent intervals. For any pair of interval indices i and j a single vertex meets all nontrivial simple paths between the specified intervals that meet each original path only at the corresponding endpoint.
-/

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y : V}
  {P : G.Walk a b} {S : Finset V}

lemma join {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ z ∈ p.support, z ∈ q.support → z = b) : (p.append q).IsPath := by
  apply IsPath.mk'
  rw [support_append, List.nodup_append']
  refine ⟨hp.support_nodup,hq.support_nodup.tail,?_⟩
  intro z hz hw
  have e := h z hz (List.mem_of_mem_tail hw)
  subst z
  have hnd := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at hnd
  exact hnd.1 hw

lemma order_paths (hx : x ∈ P.support) (hy : y ∈ P.support) :
    (∃ (l : G.Walk a x) (m : G.Walk x y) (r : G.Walk y b), P = (l.append m).append r) ∨
    (∃ (l : G.Walk a y) (m : G.Walk y x) (r : G.Walk x b), P = (l.append m).append r) := by
  obtain ⟨u,v,rfl⟩ := mem_support_iff_exists_append.mp hx
  rcases (mem_support_append_iff u v).mp hy with h|h
  · obtain ⟨l,m,rfl⟩ := mem_support_iff_exists_append.mp h
    exact .inr ⟨l,m,v,rfl⟩
  · obtain ⟨m,r,rfl⟩ := mem_support_iff_exists_append.mp h
    exact .inl ⟨u,m,r,(append_assoc _ _ _)⟩

lemma middle_max {l : G.Walk a x} {m : G.Walk x y} {r : G.Walk y b}
    (h : ((l.append m).append r).IsPath)
    (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ ((l.append m).append r).length)
    (hne : x ≠ y) (q : G.Walk x y) (hq : q.IsPath)
    (hq' : ∀ v ∈ q.support, v ∈ ((l.append m).append r).support → v = x ∨ v = y) :
    q.length ≤ m.length := by
  have h1 := h.of_append_left
  have h2 := h.of_append_right
  have hxy : y ∉ l.support :=
    fun hh => h1.ne_of_mem_support_of_append hne.symm hh m.end_mem_support rfl
  have hyx : x ∉ r.support :=
    fun hh => h.ne_of_mem_support_of_append hne (support_subset_support_append_left l m l.end_mem_support) hh rfl
  have hj : (l.append q).IsPath := by
    apply join h1.of_append_left hq
    intro v hv hw
    have ht := hq' v hw (by simp [mem_support_append_iff,hv])
    exact ht.resolve_right (by rintro rfl; exact hxy hv)
  have hh : ((l.append q).append r).IsPath := by
    apply join hj h2
    intro v hv hw
    rcases (mem_support_append_iff _ _).mp hv with hv|hv
    · by_contra hn
      exact h.ne_of_mem_support_of_append hn (support_subset_support_append_left _ _ hv) hw rfl
    · have ht := hq' v hv (by simp [mem_support_append_iff,hw])
      exact ht.resolve_left (by rintro rfl; exact hyx hw)
  have := hm _ hh
  simpa only [length_append, Nat.add_le_add_iff_right, Nat.add_le_add_iff_left] using this

lemma take_end [DecidableEq V] (h : P.IsPath) : P.takeUntil b P.end_mem_support = P := by
  induction P with
  | nil => rfl
  | @cons u v w e p ih =>
    have hn : u ≠ w := by
      intro he
      exact ((cons_isPath_iff _ _).mp h).2 (he.symm ▸ p.end_mem_support)
    simp [takeUntil,hn,ih h.of_cons]

variable [DecidableEq V]

def marks (P : G.Walk a b) (S : Finset V) (x : V) (hx : x ∈ P.support) : Finset V :=
  (P.takeUntil x hx).support.toFinset ∩ S

def zone (P : G.Walk a b) (S : Finset V) (i : ℕ) : Set V :=
  {x | ∃ hx : x ∈ P.support, ((marks P S x hx).erase x).card ≤ i ∧ i ≤ (marks P S x hx).card}

lemma marks_split (l : G.Walk a x) (r : G.Walk x b) (h : l.IsPath)
    (S : Finset V) (hx : x ∈ (l.append r).support) :
    marks (l.append r) S x hx = l.support.toFinset ∩ S := by
  unfold marks
  rw [takeUntil_append_of_mem_left l r l.end_mem_support,take_end h]

lemma marks_order {l : G.Walk a x} {m : G.Walk x y} {r : G.Walk y b}
    (h : ((l.append m).append r).IsPath) (hne : x ≠ y)
    (S : Finset V) (hx : x ∈ ((l.append m).append r).support)
    (hy : y ∈ ((l.append m).append r).support) :
    marks _ S x hx ⊆ (marks _ S y hy).erase y ∧
    (∀ v ∈ m.support, v ∈ S → v ≠ x → v ≠ y → v ∈ (marks _ S y hy).erase y ∧ v ∉ marks _ S x hx) := by
  have ex : marks _ S x hx = l.support.toFinset ∩ S := by
    revert hx
    rw [← append_assoc]
    exact marks_split l _ h.of_append_left.of_append_left S
  rw [ex,marks_split _ _ h.of_append_left S hy]
  have sep : ∀ z ∈ l.support, z ∈ m.support → z = x := by
    intro z hz hw
    by_contra hn
    exact h.of_append_left.ne_of_mem_support_of_append hn hz hw rfl
  simp only [Finset.subset_iff,Finset.mem_erase,Finset.mem_inter,List.mem_toFinset,
    mem_support_append_iff]
  have := m.end_mem_support
  grind
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y : V}
  {P : G.Walk a b} {S : Finset V} [DecidableEq V] {i : ℕ}

lemma ordered_arc {l : G.Walk a x} {m : G.Walk x y} {r : G.Walk y b}
    (h : ((l.append m).append r).IsPath) (hne : x ≠ y)
    (hx : x ∈ zone ((l.append m).append r) S i)
    (hy : y ∈ zone ((l.append m).append r) S i) :
    ∀ v ∈ m.support, v ∈ S → v = x ∨ v = y := by
  obtain ⟨hx,-,h1⟩ := hx
  obtain ⟨hy,h2,-⟩ := hy
  obtain ⟨hsub,hnext⟩ := marks_order h hne S hx hy
  have heq := Finset.eq_of_subset_of_card_le hsub (h2.trans h1)
  intro v hv hs
  by_contra! he
  obtain ⟨hm,hn⟩ := hnext v hv hs he.1 he.2
  exact hn (heq.symm ▸ hm)

lemma zone_arc (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (hx : x ∈ zone P S i) (hy : y ∈ zone P S i) (hne : x ≠ y) :
    ∃ m : G.Walk x y, m.IsPath ∧ m.support ⊆ P.support ∧
      (∀ v ∈ m.support, v ∈ S → v = x ∨ v = y) ∧
      ∀ q : G.Walk x y, q.IsPath →
        (∀ v ∈ q.support, v ∈ P.support → v = x ∨ v = y) → q.length ≤ m.length := by
  rcases order_paths hx.choose hy.choose with ⟨l,m,r,rfl⟩|⟨l,m,r,rfl⟩
  · exact ⟨m,h.of_append_left.of_append_right,fun _ hv =>
      support_subset_support_append_left _ _ (support_subset_support_append_right _ _ hv),
      ordered_arc h hne hx hy,middle_max h hm hne⟩
  · refine ⟨m.reverse,h.of_append_left.of_append_right.reverse,?_,?_,?_⟩
    · intro z hz
      rw [support_reverse,List.mem_reverse] at hz
      exact support_subset_support_append_left _ _ (support_subset_support_append_right _ _ hz)
    · intro z hz hs
      rw [support_reverse,List.mem_reverse] at hz
      exact (ordered_arc h hne.symm hy hx z hz hs).symm
    · intro q hq hh
      have := middle_max h hm hne.symm q.reverse hq.reverse
        (fun v hv hv' => (hh v (by simpa using hv) hv').symm)
      simpa using this

lemma rank_inj (h : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (hs : x ∈ S) (ht : y ∈ S) (heq : (marks P S x hx).card = (marks P S y hy).card) : x = y := by
  by_contra hn
  have h1 : x ∈ marks P S x hx := by simp [marks,hs]
  have h2 : y ∈ marks P S y hy := by simp [marks,ht]
  rcases order_paths hx hy with ⟨l,m,r,rfl⟩|⟨l,m,r,rfl⟩
  · have := Finset.card_le_card (marks_order h hn S hx hy).1
    have := Finset.card_erase_lt_of_mem h2
    omega
  · have := Finset.card_le_card (marks_order h (Ne.symm hn) S hy hx).1
    have := Finset.card_erase_lt_of_mem h1
    omega
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {p : G.Walk x z} {q : G.Walk y w}
  {S : Finset V} [DecidableEq V] {i j : ℕ}

def Clean (P : G.Walk a b) (R : G.Walk c d) (p : G.Walk x z) : Prop :=
  p.IsPath ∧ (∀ v ∈ p.support, v ∈ P.support → v = x) ∧
    (∀ v ∈ p.support, v ∈ R.support → v = z)

lemma Clean.rev (h : Clean P R p) : Clean R P p.reverse := by
  refine ⟨h.1.reverse,?_,?_⟩
  · simpa using h.2.2
  · simpa using h.2.1

lemma replacement (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (hp : Clean P R p) (hq : Clean P R q) (hd : p.support.Disjoint q.support)
    {m : G.Walk x y} {n : G.Walk z w}
    (hn : n.IsPath) (hnr : n.support ⊆ R.support)
    (hns : ∀ v ∈ n.support, v ∈ S → v = z ∨ v = w)
    (hmax : ∀ u : G.Walk x y, u.IsPath →
      (∀ v ∈ u.support, v ∈ P.support → v = x ∨ v = y) → u.length ≤ m.length) :
    p.length + n.length + q.length ≤ m.length := by
  have h1 : (p.append n).IsPath :=
    join hp.1 hn (fun v hv h => hp.2.2 v hv (hnr h))
  have h2 : ((p.append n).append q.reverse).IsPath := by
    apply join h1 hq.1.reverse
    intro v hv hw
    rw [support_reverse,List.mem_reverse] at hw
    rcases (mem_support_append_iff _ _).mp hv with h|h
    · exact (hd h hw).elim
    · exact hq.2.2 v hw (hnr h)
  suffices h3 : ∀ v ∈ ((p.append n).append q.reverse).support, v ∈ P.support → v = x ∨ v = y by
    simpa using hmax _ h2 h3
  intro v hv hv'
  simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
  rcases hv with (hv|hv)|hv
  · exact .inl (hp.2.1 v hv hv')
  · rcases hns _ hv (hs v hv' (hnr hv)) with rfl|rfl
    · exact .inl (hp.2.1 _ p.end_mem_support hv')
    · exact .inr (hq.2.1 _ q.end_mem_support hv')
  · exact .inr (hq.2.1 v hv hv')

lemma no_two (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (k : R.IsPath) (km : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (hx : x ∈ zone P S i) (hy : y ∈ zone P S i)
    (hz : z ∈ zone R S j) (hw : w ∈ zone R S j)
    (hp : Clean P R p) (hq : Clean P R q) (hd : p.support.Disjoint q.support)
    (hpos : x ≠ z) : False := by
  have hxy : x ≠ y := by
    rintro rfl
    exact hd p.start_mem_support q.start_mem_support
  have hzw : z ≠ w := by
    rintro rfl
    exact hd p.end_mem_support q.end_mem_support
  obtain ⟨m,hmp,hms,hmi,hmax⟩ := zone_arc h hm hx hy hxy
  obtain ⟨n,hnp,hns,hni,hnax⟩ := zone_arc k km hz hw hzw
  have h1 := replacement h hm hs hp hq hd hnp hns hni hmax
  have h2 := replacement k km (fun v a b => hs v b a) hp.rev hq.rev
    (by simpa using hd) hmp hms hmi hnax
  rw [length_reverse,length_reverse] at h2
  obtain ⟨_,_,_,rfl⟩ := exists_eq_cons_of_ne hpos p
  rw [length_cons] at h1 h2
  omega
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {p : G.Walk x z}
  {S : Finset V} [DecidableEq V] {i j : ℕ}

lemma Clean.left (hp : Clean P R p) (h : x ≠ z) : x ∉ R.support :=
  fun hh => h (hp.2.2 x p.start_mem_support hh)
lemma Clean.right (hp : Clean P R p) (h : x ≠ z) : z ∉ P.support :=
  fun hh => h (hp.2.1 z p.end_mem_support hh).symm

lemma no_incident (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (k : R.IsPath) (km : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (hx : x ∈ zone P S i) (hz : z ∈ zone R S j)
    (hy : y ∈ zone P S i) (hw : y ∈ zone R S j)
    (hp : Clean P R p) (hpos : x ≠ z) : False := by
  have hnil : Clean P R (.nil : G.Walk y y) := ⟨IsPath.nil,by simp,by simp⟩
  have hd : p.support.Disjoint (.nil : G.Walk y y).support := by
    intro u hu hv
    rw [mem_support_nil_iff] at hv
    subst u
    exact hpos ((hp.2.1 _ hu hy.choose).symm.trans (hp.2.2 _ hu hw.choose))
  exact no_two h hm k km hs hx hy hz hw hp hnil hd hpos

lemma cell_blocker [Fintype V]
    (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (k : R.IsPath) (km : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S) (i j : ℕ) :
    ∃ v : V, ∀ x ∈ zone P S i, ∀ y ∈ zone R S j, ∀ p : G.Walk x y,
      Clean P R p → x ≠ y → v ∈ p.support := by
  classical
  letI : Nonempty V := ⟨a⟩
  let A := {x | x ∈ zone P S i ∧ x ∉ R.support}
  let B := {y | y ∈ zone R S j ∧ y ∉ P.support}
  let I : Finset V := Finset.univ.filter fun v => v ∉ P.support ∧ v ∉ R.support
  by_contra! hn
  have hall : ∀ z, Link G A B I z := by
    intro z
    obtain ⟨x,hx,y,hy,p,hp,hne,hz⟩ := hn z
    refine ⟨x,⟨hx,hp.left hne⟩,y,⟨hy,hp.right hne⟩,p,?_,hz⟩
    intro v hv
    by_cases h1 : v = x
    · exact .inl h1
    by_cases h2 : v = y
    · exact .inr (.inl h2)
    exact .inr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun he => h1 (hp.2.1 v hv he),fun he => h2 (hp.2.2 v hv he)⟩))
  have good : ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, p.IsPath → Inside I p → Clean P R p := by
    intro x hx y hy p hp hu
    refine ⟨hp,?_,?_⟩
    · intro v hv hw
      rcases hu v hv with h|rfl|hi
      · exact h
      · exact (hy.2 hw).elim
      · exact ((Finset.mem_filter.mp hi).2.1 hw).elim
    · intro v hv hw
      rcases hu v hv with rfl|h|hi
      · exact (hx.2 hw).elim
      · exact h
      · exact ((Finset.mem_filter.mp hi).2.2 hw).elim
  obtain ⟨x,hx,z,hz,y,hy,w,hw,p,q,hp,hq,hi,hj,hd⟩ :=
    two_disjoint_paths_of_avoids_one G A B I hall
  exact no_two h hm k km hs hx.1 hy.1 hz.1 hw.1 (good x hx z hz p hp hi)
    (good y hy w hw q hq hj) hd (fun e => hz.2 (e ▸ hx.1.choose))
end OP3440

theorem op3440_zone_pair_blocker {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b c d : V} {P : G.Walk a b} {R : G.Walk c d} {S : Finset V}
    (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (k : R.IsPath) (km : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S) (i j : ℕ) :
    ∃ v : V, ∀ x ∈ OP3440.zone P S i, ∀ y ∈ OP3440.zone R S j, ∀ p : G.Walk x y,
      OP3440.Clean P R p → x ≠ y → v ∈ p.support := by
  exact OP3440.cell_blocker h hm k km hs i j
