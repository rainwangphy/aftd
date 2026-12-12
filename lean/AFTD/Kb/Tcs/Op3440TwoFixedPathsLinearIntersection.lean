import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ShortCyclesTwoVertexCut
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Support

/-!
# op3440_two_fixed_paths_linear_intersection

Topic: graphs   Node: b20d18350826

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. Related work arXiv:2609.20724 on pairs of globally longest cycles. Here arbitrary nontrivial paths of maximum length for separate prescribed pairs are allowed. Opening a longest cycle gives the mixed result.

Let k be an integer at least 2. In a finite simple k-connected graph, take a simple path P from a to b of maximum length among all simple paths from a to b, and a simple path R from c to e of maximum length among all simple paths from c to e. Require a ≠ b and c ≠ e. The two pairs may overlap. Then k is at most 400 times the number of vertices common to P and R.
-/

namespace OP3440.Linear
open Finset
variable {I E : Type*} [DecidableEq I] [DecidableEq E]

def Agrees (u v : E → I) (F : Finset E) (f : I → Prop) : Prop :=
  ∀ e ∈ F, f (u e) ↔ f (v e)

lemma forest_aux (u v : E → I) (R : Finset E) (S : Finset I)
    (hu : ∀ e ∈ R, u e ∈ S) (hv : ∀ e ∈ R, v e ∈ S)
    (D : Finset I) (g : I → I) (hg : ∀ i ∈ S, g i ∈ D)
    (F : Finset E) (hF : F ⊆ R) (he : ∀ f, Agrees u v F f → ∀ i ∈ S, f i ↔ f (g i)) :
    ∃ K ⊆ R, K.card ≤ F.card + D.card ∧ ∀ f, Agrees u v K f → Agrees u v R f := by
  classical
  induction D using Finset.strongInductionOn generalizing g F with
  | _ D ih =>
    by_cases h : ∀ f, Agrees u v F f → Agrees u v R f
    · exact ⟨F,hF,by omega,h⟩
    unfold Agrees at h
    push Not at h
    obtain ⟨f,hf,e,her,hn⟩ := h
    let a := g (u e)
    let b := g (v e)
    have ha : a ∈ D := hg _ (hu _ her)
    have hb : b ∈ D := hg _ (hv _ her)
    have hn' : a ≠ b := by
      intro heq
      have h1 : f (u e) ↔ f a := he f hf _ (hu e her)
      have h2 : f (v e) ↔ f b := he f hf _ (hv e her)
      rw [heq] at h1
      have he := h1.trans h2.symm
      exact hn.elim (fun h => h.2 (he.mp h.1)) (fun h => h.1 (he.mpr h.2))
    let g' := fun i => if g i = a then b else g i
    have hg' : ∀ i ∈ S, g' i ∈ D.erase a := by
      intro i hi
      simp only [g']
      split
      · exact mem_erase.mpr ⟨hn'.symm,hb⟩
      · rename_i hn
        exact mem_erase.mpr ⟨hn,hg _ hi⟩
    have he' : ∀ f, Agrees u v (insert e F) f → ∀ i ∈ S, f i ↔ f (g' i) := by
      intro w hw i hi
      have hw' := he w (fun j hj => hw _ (mem_insert_of_mem hj))
      apply (hw' _ hi).trans
      simp only [g']
      split
      · rename_i h'
        rw [h']
        exact (hw' _ (hu _ her)).symm.trans ((hw e (mem_insert_self ..)).trans (hw' _ (hv _ her)))
      exact Iff.rfl
    obtain ⟨K,hK,hc,hk⟩ := ih _ (erase_ssubset ha) g' hg' (insert e F)
      (insert_subset her hF) he'
    have := card_insert_le e F
    have := card_lt_card (erase_ssubset ha)
    exact ⟨K,hK,by omega,hk⟩

lemma forest (u v : E → I) (R : Finset E) (S : Finset I)
    (hu : ∀ e ∈ R, u e ∈ S) (hv : ∀ e ∈ R, v e ∈ S) :
    ∃ K ⊆ R, K.card ≤ S.card ∧ ∀ f, Agrees u v K f → Agrees u v R f := by
  simpa using forest_aux u v R S hu hv S id (fun _ h => h) ∅ (empty_subset _)
    (fun _ _ _ _ => Iff.rfl)
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c e x y z w : V}
  {P : G.Walk a b} {R : G.Walk c e} {S : Finset V} {i j d : ℕ} {T : Set V}

def label (P : G.Walk a b) (S : Finset V) (x : V) :=
  if h : x ∈ P.support then (marks P S x h).card else 0

lemma label_eq (h : Site P S i x) : label P S x = i := by
  rw [label,dif_pos h.mem,h.eq]

lemma label_site (S : Finset V) (h : x ∈ P.support) (hx : x ∉ S) :
    Site P S (label P S x) x := ⟨h,hx,by rw [label,dif_pos h]⟩

lemma label_bound (P : G.Walk a b) (S : Finset V) (x : V) : label P S x ≤ S.card := by
  unfold label
  split
  · rename_i h
    exact rank_bound h S
  · omega

def Link (P : G.Walk a b) (S : Finset V) (T : Set V) (x y : V) :=
  Site P S (label P S x) x ∧ Site P S (label P S y) y ∧ label P S x ≠ label P S y ∧
  ∃ q : G.Walk x y, ∀ v ∈ q.support, v ∈ T ∧ (v ∈ P.support → v = x ∨ v = y)

lemma Link.rev (h : Link P S T x y) : Link P S T y x := by
  obtain ⟨hx,hy,hn,p,hp⟩ := h
  refine ⟨hy,hx,hn.symm,p.reverse,?_⟩
  intro v hv
  have ht := hp v (by simpa using hv)
  exact ⟨ht.1,fun h => (ht.2 h).symm⟩

def Near (P : G.Walk a b) (d : ℕ) (x y : V) :=
  pos P x ≤ pos P y + d ∧ pos P y ≤ pos P x + d

lemma site_bound (hs : Short G T d) (hp : P.IsPath)
    (ht : ∀ i v, Site P S i v → v ∈ T)
    (hx : Site P S i x) (hy : Site P S i y)
    (h : LinkedIn G {v | v ∈ T ∧ (Site P S i v → v = x ∨ v = y)} x y) :
    pos P y ≤ pos P x + d := by
  by_cases hl : pos P x < pos P y
  · obtain ⟨m,hm⟩ := slice hp hx.mem hy.mem hl.le
    have hu : ∀ v ∈ m.support, Site P S i v := by
      intro v hv
      obtain ⟨hv,hl,hr⟩ := part hm _ hv
      exact hx.between hy hp hv hl hr
    obtain ⟨q,hq⟩ := h
    have h0 := outside hs hm.1 (fun _ h => ht _ _ (hu _ h))
      (fun h => hl.ne (congrArg _ h)) (q := q) (fun _ hv => (hq _ hv).1)
      (fun _ hv hw => (hq _ hv).2 (hu _ hw))
    have := hm.2.1
    omega
  omega

def Access (P : G.Walk a b) (S : Finset V) (T : Set V) (x : V) (i : ℕ) :=
  i ≠ label P S x ∧ ∃ y, Site P S i y ∧
    LinkedIn G {v | v ∈ T ∧ (v ∈ P.support → label P S v ≠ label P S x ∨ v = x)} x y

lemma Link.access (h : Link P S T x y) : Access P S T x (label P S y) := by
  obtain ⟨hx,hy,hn,q,hq⟩ := h
  refine ⟨hn.symm,y,hy,q,?_⟩
  intro v hv
  refine ⟨(hq _ hv).1,?_⟩
  intro hw
  rcases (hq _ hv).2 hw with rfl|rfl
  · exact .inr rfl
  · exact .inl hn.symm

lemma pass_access (hs : Short G T d) (hp : P.IsPath)
    (ht : ∀ i v, Site P S i v → v ∈ T) (hx : Site P S (label P S x) x)
    (hl : Link P S T y z) (hn : ¬ Near P d x z)
    (ha : Access P S T x (label P S y)) : Access P S T x (label P S z) := by
  obtain ⟨hny,w,hw,hxw⟩ := ha
  obtain ⟨hy,hz,_,q,hq⟩ := hl
  let U : Set V := {v | v ∈ T ∧ (v ∈ P.support → label P S v ≠ label P S x ∨ v = x)}
  have hwy : LinkedIn G U w y := by
    apply segment_in hp hw.mem hy.mem
    intro v hv hh
    have hsite : Site P S (label P S y) v :=
      hh.elim (fun h => hw.between hy hp hv h.1 h.2) (fun h => hy.between hw hp hv h.1 h.2)
    exact ⟨ht _ _ hsite,fun _ => .inl ((label_eq hsite).symm ▸ hny)⟩
  have hxy : LinkedIn G U x y := hxw.trans hwy
  obtain ⟨p,hp'⟩ := hxy
  have hw : ∀ v ∈ (p.append q).support, v ∈ T ∧
      (v ∈ P.support → (label P S v ≠ label P S x ∨ v = x) ∨ v = z) := by
    intro v hv
    rcases (mem_support_append_iff _ _).mp hv with h|h
    · exact ⟨(hp' _ h).1,fun hw => .inl ((hp' _ h).2 hw)⟩
    refine ⟨(hq _ h).1,fun hv => ?_⟩
    rcases (hq _ h).2 hv with rfl|rfl
    · exact .inl (.inl hny)
    · exact .inr rfl
  have hnz : label P S z ≠ label P S x := by
    intro he
    rw [he] at hz
    have hm : ∀ v ∈ (p.append q).support, v ∈ T ∧
        (Site P S (label P S x) v → v = x ∨ v = z) := by
      intro v hv
      refine ⟨(hw _ hv).1,fun h => ?_⟩
      exact ((hw _ hv).2 h.mem).imp_left (fun h' => h'.resolve_left (fun h' => h' (label_eq h)))
    exact hn ⟨site_bound hs hp ht hz hx ⟨(p.append q).reverse,fun _ hv =>
        ⟨(hm _ (by simpa only [support_reverse,List.mem_reverse] using hv)).1,fun h => ((hm _ (by simpa only [support_reverse,List.mem_reverse] using hv)).2 h).symm⟩⟩,
      site_bound hs hp ht hx hz ⟨_,hm⟩⟩
  refine ⟨hnz,z,hz,p.append q,fun v hv => ⟨(hw _ hv).1,fun h => ?_⟩⟩
  exact ((hw _ hv).2 h).elim id (fun he => .inl (he.symm ▸ hnz))

end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c e x y z w : V}
  {P : G.Walk a b} {R : G.Walk c e} {S : Finset V} {i j d : ℕ} {T : Set V}

lemma centers (hs : Short G T d) (hp : P.IsPath)
    (ht : ∀ i v, Site P S i v → v ∈ T) :
    ∃ D : Finset V, D.card ≤ 2*(S.card+1) ∧ ∀ x y, Link P S T x y → ∃ z ∈ D, Near P d x z := by
  classical
  let E := univ.filter (fun e : V × V => Link P S T e.1 e.2)
  let u := fun e : V × V => label P S e.1
  let v := fun e : V × V => label P S e.2
  obtain ⟨K,hK,hc,hk⟩ := forest u v E (range (S.card+1))
    (fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (label_bound ..)))
    (fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (label_bound ..)))
  rw [card_range] at hc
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
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c e x y z w : V}
  {P : G.Walk a b} {R : G.Walk c e} {S D : Finset V} {i j d k : ℕ} {T : Set V}

lemma first_exit {A B : Set V} (hx : x ∈ A) (hy : y ∈ B)
    (hn : ∀ v ∈ A, v ∉ B)
    (hw : LinkedIn G (D : Set V)ᶜ x y) :
    ∃ u ∈ A, ∃ v ∈ B, LinkedIn G {z | z ∉ B ∧ z ∉ D} x u ∧ u ≠ v ∧
      ∃ p : G.Walk u v, p.IsPath ∧
        ∀ z ∈ p.support, z ∉ D ∧ (z ∈ A → z = u) ∧ (z ∈ B → z = v) := by
  obtain ⟨q,hq⟩ := hw
  obtain ⟨v,hv,r,s,rfl,hr⟩ := prefix_hit (p := q) B ⟨y,q.end_mem_support,hy⟩
  let t := r.bypass.reverse
  have ht : t.IsPath := r.bypass_isPath.reverse
  have hg : ∀ w ∈ t.support, w ∉ D ∧ (w ∈ B → w = v) := by
    intro w hw
    have hwr := r.support_bypass_subset_support (show w ∈ r.bypass.support by simpa [t] using hw)
    exact ⟨hq _ (support_subset_support_append_left _ _ hwr),hr _ hwr⟩
  obtain ⟨u,hu,p,f,he,hp⟩ := prefix_hit (p := t) A ⟨_,t.end_mem_support,hx⟩
  rw [he] at ht hg
  have hn' : u ≠ v := fun he => hn u hu (he.symm ▸ hv)
  refine ⟨u,hu,v,hv,LinkedIn.rev ⟨f,?_⟩,hn',p.reverse,ht.of_append_left.reverse,?_⟩
  · intro z hz
    have h := hg _ (support_subset_support_append_right _ _ hz)
    refine ⟨fun hb => ?_,h.1⟩
    have he := h.2 hb
    subst z
    exact ht.ne_of_mem_support_of_append hn'.symm p.start_mem_support hz rfl
  · intro z hz
    rw [support_reverse,List.mem_reverse] at hz
    have h := hg _ (support_subset_support_append_left _ _ hz)
    exact ⟨h.1,hp _ hz,h.2⟩

def Block (P : G.Walk a b) (R : G.Walk c e) (S : Finset V) (i : ℕ) (D : Finset V) :=
  ∀ x, Site P S i x → ∀ y ∈ R.support, ∀ p : G.Walk x y, Clean P R p → x ≠ y →
    ∃ v ∈ D, v ∈ p.support

lemma block_row (h : Long P) (g : Long R) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (i : ℕ) : ∃ D : Finset V, D.card ≤ S.card + 1 ∧ Block P R S i D := by
  choose f hf using fun j => op3440_zone_pair_blocker h.1 h.2 g.1 g.2 (S := S)
    (fun v h1 h2 => (hs v).mpr ⟨h1,h2⟩) i j
  refine ⟨(range (S.card+1)).image f,card_image_le.trans (by simp),?_⟩
  intro x hx y hy p hp hn
  exact ⟨_,mem_image_of_mem f (mem_range.mpr (Nat.lt_succ_of_le (rank_bound hy S))),
    hf _ x hx.in_zone y (rank_zone hy S) p hp hn⟩

lemma escape (hG : simple_graph_is_k_connected G k) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.support.toFinset.card) (hx : Site P S i x) (hb : Block P R S i D)
    (hSD : S ⊆ D) (hd : D.card < k) (hxd : x ∉ D) :
    ∃ u, Site P S i u ∧ LinkedIn G {v | v ∉ R.support ∧ v ∉ D} x u ∧
        ∃ y, Link P S {v | v ∉ R.support} u y := by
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
      -- A shared endpoint can be excluded by including S in the cut.
      exact (show False from (hq _ p.end_mem_support).1 (by exact hSD ((hs v).mpr ⟨h,hvr⟩)))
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
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c e x y z w : V}
  {P : G.Walk a b} {Q : G.Walk c e} {S D : Finset V} {i j d k : ℕ} {T : Set V}

structure Chart (P : G.Walk a b) (S : Finset V) (i : ℕ) (Q : G.Walk c e) : Prop where
  path : Q.IsPath
  mem : ∀ v, v ∈ Q.support ↔ Site P S i v
  shift : ∀ v ∈ Q.support, pos P v = pos P c + pos Q v

lemma shifted {l : G.Walk a c} {r : G.Walk e b} (h : ((l.append Q).append r).IsPath)
    (hv : x ∈ Q.support) :
    pos ((l.append Q).append r) x = pos ((l.append Q).append r) c + pos Q x := by
  obtain ⟨m,n,rfl⟩ := mem_support_iff_exists_append.mp hv
  rw [pos_prefix m n h.of_append_left.of_append_right.of_append_left]
  rw [append_assoc l m n,← append_assoc (l.append m)] at h ⊢
  exact (pos_middle h).symm

lemma chart (hp : P.IsPath) (hx : Site P S i x) :
    ∃ (c e : V) (Q : G.Walk c e), Chart P S i Q := by
  classical
  let F := P.support.toFinset.filter (Site P S i)
  have hF : ∀ v, v ∈ F ↔ Site P S i v := by
    intro v
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨List.mem_toFinset.mpr h.mem,h⟩⟩
  have he : F.Nonempty := ⟨_,(hF _).mpr hx⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image F (pos P) he
  obtain ⟨v,hv,hmax⟩ := exists_max_image F (pos P) he
  have hu' := (hF _).mp hu
  have hv' := (hF _).mp hv
  obtain ⟨l,q,r,h0⟩ := ordered hp hu'.mem hv'.mem (hmin _ hv)
  have hh := hp
  rw [h0] at hh
  obtain ⟨hl,hq,hr⟩ := split_parts hh
  rw [← h0] at hl hq hr
  refine ⟨u,v,q,hq.1,?_,fun z hz => by rw [h0]; exact shifted hh hz⟩
  intro w
  constructor
  · intro hw
    obtain ⟨hw,h1,h2⟩ := part hq _ hw
    exact hu'.between hv' hp hw h1 h2
  · intro hw
    have h1 := hmin _ ((hF _).mpr hw)
    have h2 := hmax _ ((hF _).mpr hw)
    have hh := hw.mem
    rw [h0,mem_support_append_iff,mem_support_append_iff] at hh
    rcases hh with (hw'|hw')|hw'
    · have he := idx hw.mem hu'.mem (le_antisymm (part hl _ hw').2.2 h1)
      exact he.symm ▸ q.start_mem_support
    · exact hw'
    · have he := idx hw.mem hv'.mem (le_antisymm h2 (part hr _ hw').2.1)
      exact he.symm ▸ q.end_mem_support

lemma one_remaining (hp : P.IsPath) (hD : D.card < k) {n : ℕ} (hn : n+k ≤ P.length) :
    ∃ x ∈ P.support, n ≤ pos P x ∧ pos P x < n+k ∧ x ∉ D := by
  by_contra! h
  have hsub : Ico n (n+k) ⊆ D.image (pos P) := by
    intro r hr
    obtain ⟨h1,h2⟩ := mem_Ico.mp hr
    obtain ⟨x,hx,rfl⟩ := has_pos P hp (show r ≤ P.length by omega)
    exact mem_image.mpr ⟨x,h x hx h1 h2,rfl⟩
  have := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Ico] at this
  omega
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c e f g x y z : V}
  {P : G.Walk a b} {R : G.Walk c e} {Q : G.Walk f g} {S D : Finset V} {i d k n : ℕ}

lemma window (hG : simple_graph_is_k_connected G k) (h : Long P) (r : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.support.toFinset.card) (hk : 2*S.card + 5 < k)
    (hd : Short G {v | v ∉ R.support} d) (hc : Chart P S i Q)
    (hn : n + 22*d + 10 + (2*S.card+6) ≤ Q.length) :
    ∃ u ∈ Q.support, n < pos Q u ∧ pos Q u < n + 22*d + 10 + (2*S.card+6) ∧
        ∃ y, Link P S {v | v ∉ R.support} u y := by
  have ht : ∀ v ∈ Q.support, v ∈ {v | v ∉ R.support} := by
    intro v hv
    have hv' := (hc.mem v).mp hv
    exact fun h => hv'.out ((hs v).mpr ⟨hv'.mem,h⟩)
  obtain ⟨L,hL,hl⟩ := barrier (lo := n) (hi := n+11*d+5) hd hc.path ht (by omega) (by omega)
  obtain ⟨K,hK,hu⟩ := barrier (lo := n+11*d+5+(2*S.card+6)) (hi := n+22*d+10+(2*S.card+6)) hd hc.path ht hn (by omega)
  obtain ⟨F,hF,hf⟩ := block_row h r hs i
  let D := S ∪ F ∪ (L ∪ K)
  have hD : D.card < 2*S.card+6 := by
    have := card_union_le S F
    have := card_union_le L K
    have := card_union_le (S ∪ F) (L ∪ K)
    unfold D
    omega
  have hd' : Block P R S i D := by
    intro x hx y hy p hp hn
    obtain ⟨z,hz,hw⟩ := hf x hx y hy p hp hn
    exact ⟨z,mem_union_left _ (mem_union_right _ hz),hw⟩
  obtain ⟨x,hx,hx1,hx2,hxd⟩ :=
    one_remaining (n := n+11*d+5) hc.path hD (by omega)
  obtain ⟨u,hui,⟨p,hp⟩,hlk⟩ := escape hG hs hr ((hc.mem x).mp hx) hd'
    (fun _ hv => mem_union_left _ (mem_union_left _ hv)) (by omega) hxd
  have hum := (hc.mem u).mpr hui
  refine ⟨u,hum,?_,?_,hlk⟩
  · by_contra! hle
    apply hl u ⟨hum,hle⟩ x ⟨hx,hx1⟩ p.reverse
    intro v hv
    have hw := hp _ (show v ∈ p.support by simpa using hv)
    exact ⟨hw.1,fun h => hw.2 (mem_union_right _ (mem_union_left _ h))⟩
  · by_contra! hle
    apply hu x ⟨hx,hx2.le⟩ u ⟨hum,hle⟩ p
    intro v hv
    exact ⟨(hp _ hv).1,fun h => (hp _ hv).2 (mem_union_right _ (mem_union_right _ h))⟩

lemma starts (hp : P.IsPath) (S : Finset V) :
    ∃ D : Finset V, D.card ≤ S.card + 1 ∧ ∀ i, ∀ x, Site P S i x →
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
  refine ⟨(range (S.card+1)).image f,card_image_le.trans (by simp),?_⟩
  intro i x hx
  have hi := rank_bound hx.mem S
  rw [hx.eq] at hi
  exact ⟨_,mem_image_of_mem f (mem_range.mpr (Nat.lt_succ_of_le hi)),(hf i x hx).1,
    (hf i x hx).2,fun _ hv => (hf i _ hv).2⟩

lemma full_cover (hG : simple_graph_is_k_connected G k) (h : Long P) (r : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.support.toFinset.card) (hk : 2*S.card + 5 < k)
    (hd : Short G {v | v ∉ R.support} d) (hkd : 2*S.card+16 ≤ d) :
    ∃ D : Finset V, D.card ≤ 3*(S.card+1) ∧
      ∀ x ∈ P.support, x ∉ S → ∃ z ∈ D, pos P x ≤ pos P z + 24*d ∧ pos P z ≤ pos P x + d := by
  have ht : ∀ i v, Site P S i v → v ∈ {v | v ∉ R.support} :=
    fun i v hv h => hv.out ((hs v).mpr ⟨hv.mem,h⟩)
  obtain ⟨D,hD,hd'⟩ := centers hd h.1 ht
  obtain ⟨F,hF,hf⟩ := starts h.1 S
  refine ⟨D ∪ F,(card_union_le D F).trans (by omega),?_⟩
  intro x hx hxs
  have hxi := label_site S hx hxs
  obtain ⟨a',b',Q,hc⟩ := chart h.1 hxi
  have hxq := (hc.mem _).mpr hxi
  have h1 := hc.shift _ hxq
  by_cases hl : 22*d+10+(2*S.card+6) ≤ pos Q x
  · let n := pos Q x - (22*d+10+(2*S.card+6))
    have hn : n+22*d+10+(2*S.card+6) = pos Q x := by unfold n; omega
    obtain ⟨u,hu,hu1,hu2,y,hy⟩ := window (n := n) hG h r hs hr hk hd hc
      (hn.le.trans (pos_bound Q hxq))
    obtain ⟨z,hz,h1',h2'⟩ := hd' u y hy
    have h2 := hc.shift _ hu
    exact ⟨z,mem_union_left _ hz,by omega,by omega⟩
  obtain ⟨z,hz,hzi,hzx,hmin⟩ := hf _ x hxi
  have hzq := (hc.mem _).mpr hzi
  have h2 := hc.shift _ hzq
  exact ⟨z,mem_union_right _ hz,by omega,by omega⟩
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c e x y z : V}
  {P : G.Walk a b} {R : G.Walk c e} {S D : Finset V} {i d k n : ℕ}

lemma count_cover (hc : ∀ x ∈ P.support, x ∉ S → ∃ z ∈ D, pos P x ≤ pos P z + 24*d ∧ pos P z ≤ pos P x + d)
    (hp : P.IsPath) (hD : D.card ≤ 3*(S.card+1)) (hd : 1 ≤ d) :
    P.length + 1 ≤ 79*(S.card+1)*d := by
  let I := fun z => Icc (pos P z - d) (pos P z + 24*d)
  have hh : Icc 0 P.length ⊆ S.image (pos P) ∪ D.biUnion I := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := has_pos P hp (mem_Icc.mp hn).2
    by_cases hxs : x ∈ S
    · exact mem_union_left _ (mem_image_of_mem _ hxs)
    obtain ⟨z,hz,ha,hb⟩ := hc _ hx hxs
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_Icc.mpr ⟨by omega,ha⟩⟩)
  have h1 : (D.biUnion I).card ≤ 3*(S.card+1)*(26*d) := by
    apply card_biUnion_le.trans
    have h2 : ∀ z ∈ D, (I z).card ≤ 26*d := by
      intro z _
      simp only [I,Nat.card_Icc]
      omega
    apply (sum_le_sum h2).trans
    simpa using Nat.mul_le_mul_right (26*d) hD
  have h2 := (card_le_card hh).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.sub_zero] at h2
  have h3 : (S.image (pos P)).card ≤ S.card := card_image_le
  nlinarith only [h1,h2,h3,Nat.mul_le_mul_left (S.card+1) hd]

lemma scale_intersection (hG : simple_graph_is_k_connected G k) (h : Long P) (r : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.length + 1) (hp : R.length ≤ P.length) :
    k ≤ 395*(S.card+1) := by
  classical
  by_cases hk : 256*(S.card+1) ≤ k
  · let d := (5*R.length)/k
    have hh := radius hG h r hs hk hr hp
    have hkd : 2*S.card+16 ≤ d := le_trans (by omega : 2*S.card+16 ≤ 2*k/5+2) hh.1
    have hd : Short G {v | v ∉ R.support} d := hh.2
    have hkm : k*d ≤ 5*R.length := Nat.mul_div_le _ _
    have hr' : k ≤ R.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup r.1.support_nodup,length_support]
      exact hr
    obtain ⟨D,hD,hc⟩ := full_cover hG h r hs hr' (by omega) hd hkd
    have h1 := count_cover hc h.1 hD (by omega)
    have h2 := Nat.mul_le_mul_left k (hp.trans ((Nat.le_succ _).trans h1))
    have h3 := Nat.mul_le_mul_left (79*(S.card+1)) hkm
    apply le_of_mul_le_mul_right _ (by omega : 0 < R.length)
    nlinarith only [h2,h3]
  omega
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c e x y z : V}
  {P : G.Walk a b} {R : G.Walk c e} {S D : Finset V} {i d k n : ℕ}

lemma enough_vertices (hG : simple_graph_is_k_connected G k) (h : Long P) (hn : a ≠ b) :
    k ≤ P.length + 1 := by
  classical
  by_contra! ht
  obtain ⟨z,hz,q,rfl⟩ := exists_eq_cons_of_ne hn P
  let F := (cons hz q).support.toFinset
  have hF : F.card < k := by
    unfold F
    rw [List.toFinset_card_of_nodup h.1.support_nodup,length_support]
    exact ht
  have hf : ∀ u, ∃ v, G.Adj u v ∧ v ∉ F := by
    intro u
    by_contra! he
    have hs : univ.filter (G.Adj u) ⊆ F := fun v hv => he v (mem_filter.mp hv).2
    exact hF.not_ge ((min_deg hG u).trans (card_le_card hs))
  obtain ⟨x,hx,hxf⟩ := hf a
  obtain ⟨y,hy,hyf⟩ := hf z
  obtain ⟨p,hp⟩ := within_cut hG hF x hxf y hyf
  have hp' : ∀ v ∈ p.bypass.support, v ∉ (cons hz q).support := by
    intro v hv hw
    exact hp _ (p.support_bypass_subset_support hv) (List.mem_toFinset.mpr hw)
  obtain ⟨hq,ha⟩ := (cons_isPath_iff _ _).mp h.1
  have hr : (cons hy.symm q).IsPath := (cons_isPath_iff ..).mpr
    ⟨hq,fun h => hyf (List.mem_toFinset.mpr (List.mem_cons_of_mem _ h))⟩
  have hu : (p.bypass.append (cons hy.symm q)).IsPath := by
    apply join p.bypass_isPath hr
    intro v hv hw
    exact (List.mem_cons.mp hw).resolve_right (fun h => hp' _ hv (List.mem_cons_of_mem _ h))
  have hw : (cons hx (p.bypass.append (cons hy.symm q))).IsPath := by
    apply (cons_isPath_iff ..).mpr
    refine ⟨hu,?_⟩
    rw [mem_support_append_iff,support_cons,List.mem_cons]
    exact fun h => h.elim (fun h' => hp' _ h' (List.mem_cons_self ..))
      (fun h' => h'.elim (fun he => hyf (List.mem_toFinset.mpr (List.mem_cons.mpr (.inl he.symm)))) ha)
  have := h.2 _ hw
  simp only [length_cons,length_append] at this
  omega

lemma small_intersection (hG : simple_graph_is_k_connected G k) (h : Long P) (r : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hp : k ≤ P.length + 1) (hr : k ≤ R.length + 1) :
    k ≤ S.card + (S.card+1)^2 := by
  classical
  have hp' : k ≤ P.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup h.1.support_nodup,length_support]
    exact hp
  have hr' : k ≤ R.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup r.1.support_nodup,length_support]
    exact hr
  obtain ⟨x,y,p,hp,hd⟩ := link_family hG hp' hr' (S := S) (fun _ h1 h2 => (hs _).mpr ⟨h1,h2⟩)
  choose F hF hf using block_row h r hs
  let D := (range (S.card+1)).biUnion F
  have hD : D.card ≤ (S.card+1)^2 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun i _ => hF i)).trans
    simp [sq]
  have he : ∀ i, ∃ v ∈ D, v ∈ (p i).support := by
    intro i
    obtain ⟨hx,hy,hxs,_,hq⟩ := hp i
    have hn : x i ≠ y i := fun h => hxs ((hs _).mpr ⟨hx,h.symm ▸ hy⟩)
    obtain ⟨v,hv,hw⟩ := hf _ _ (label_site S hx hxs) _ hy _ hq hn
    exact ⟨v,mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (label_bound ..)),hv⟩,hw⟩
  choose f hf' hm using he
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hn
    exact hd i j hn (hm i) (hij.symm ▸ hm j)
  have h1 : (univ.image f) ⊆ D := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hf' i
  have h2 := (card_le_card h1).trans hD
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at h2
  omega

lemma fixed_bound (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (h : Long P) (r : Long R) (ha : a ≠ b) (hc : c ≠ e)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) :
    k ≤ 400*S.card := by
  have h1 := enough_vertices hG h ha
  have h2 := enough_vertices hG r hc
  have h3 := small_intersection hG h r hs h1 h2
  by_cases ht : S.card ≤ 79
  · have ht' : 0 < S.card := by
      by_contra! he
      rw [show S.card = 0 by omega] at h3
      norm_num at h3
      omega
    have h4 := Nat.pow_le_pow_left (show S.card+1 ≤ 80 by omega) 2
    nlinarith [Nat.mul_le_mul_right S.card ht]
  rcases le_total R.length P.length with hle|hle
  · have := scale_intersection hG h r hs h2 hle
    omega
  have := scale_intersection hG r h (S := S) (fun v => (hs v).trans and_comm) h1 hle
  omega

end OP3440.Linear

theorem op3440_two_fixed_paths_linear_intersection {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {a b c e : V} (ha : a ≠ b) (hc : c ≠ e)
    (P : G.Walk a b) (hP : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (R : G.Walk c e) (hR : R.IsPath) (hr : ∀ D : G.Walk c e, D.IsPath → D.length ≤ R.length) :
    k ≤ 400 * {v : V | v ∈ P.support ∧ v ∈ R.support}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  exact OP3440.Linear.fixed_bound (P := P) (R := R) hG hk ⟨hP,hm⟩ ⟨hR,hr⟩ ha hc (by simp)
