import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440TwoFixedPathsLinearIntersection
import AFTD.Kb.Tcs.Op3440ShortCyclesTwoVertexCut
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M

/-!
# op3440_two_fixed_paths_seventy_four

Topic: graphs   Node: 8d92c792aee1

Provenance: original. Related work: Original partial result for OP-3440, arXiv:2612.14683, Conjecture 1. Improves op3440_two_fixed_paths_linear_intersection by applying the disjoint attachment argument of op3440_exterior_set_circumference to a path. The zigzag mechanism originates in arXiv:2609.20724, Theorem 4.2.

Let G be a finite simple k-connected graph with k ≥ 2. Let P and R be two simple paths, each with distinct endpoints and each of maximum length among all simple paths joining its own specified endpoints. If t is the number of their common vertices, then k ≤ 74t.
-/

namespace OP3440.Fans.Strong
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s : ℕ} {T A B : Finset V}


lemma padded_pos (h : R.IsPath) (hx : x ∈ R.support) (q : G.Walk d z) :
    pos (R.append q) x = pos R x := by
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hx
  rw [← append_assoc,pos_prefix _ _ h.of_append_left,pos_prefix _ _ h.of_append_left]

lemma span_pad (r : Long R) (q : G.Walk d z) (hn : n+1 ≤ q.length)
    (hx : x ∈ R.support) (hy : y ∈ R.support) (hne : x ≠ y)
    (hj : Jump R x y n) : n+2 ≤ span (R.append q) x y := by
  unfold span
  rw [padded_pos r.1 hx,padded_pos r.1 hy,length_append]
  split
  next hlt =>
    obtain ⟨l,m,f,he⟩ := ordered r.1 hx hy hlt.le
    obtain ⟨p,hp,hl,h⟩ := hj
    obtain ⟨h1,h2⟩ := r
    rw [he] at h1 h2 h ⊢
    have := middle_max h1 h2 hne p hp h
    have := pos_middle h1
    omega
  next =>
    have := pos_lt _ hx
    have he : pos R x ≠ pos R y := fun h => hne (idx hx hy h)
    omega

variable [Fintype V]

lemma padding (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (x : V) (s : ℕ) : ∃ y, ∃ q : G.Walk x y, q.length = s := by
  classical
  induction s generalizing x with
  | zero => exact ⟨x,.nil,rfl⟩
  | succ s ih =>
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (univ.filter (G.Adj x)).card from
      (show 0 < k by omega).trans_le (Linear.min_deg hG x))
    obtain ⟨y,q,h⟩ := ih z
    exact ⟨y,cons (mem_filter.mp hz).2 q,by rw [length_cons,h]⟩

lemma fixed_routes (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (hr : Long R) (hsize : k ≤ R.length+1) (ht : ∀ v ∈ T, v ∉ R.support)
    (hs : s+1 ≤ T.card) (hs' : 1 ≤ s) (hl : Linked G T s) :
    (k-1)*(s+2) ≤ R.length := by
  classical
  obtain ⟨z,q,hq⟩ := padding hG hk d (s+1)
  let A := Gates T R
  have hA : ∀ x ∈ A, x ∈ R.support := fun _ hx => (gate_iff.mp hx).1
  have hA' : ∀ x ∈ A, x ∈ (R.append q).support :=
    fun _ hx => support_subset_support_append_left _ _ (hA _ hx)
  have hsmall : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 ≤ span (R.append q) x y :=
    fun x hx y hy hn => span_pad hr q (n := 0) (by omega) (hA _ hx) (hA _ hy) hn (short_jump ht hl hx hy hn)
  obtain ⟨f,hf,hf'⟩ := labels T R
  have hB : 2 ≤ (A.image f).card := by
    by_contra! hn
    have hsub : T ⊆ A.image f := by
      apply covers hG hr.1 hsize (by omega)
      intro x hx a p hp
      exact ⟨f x,hf _ hx _ hp,mem_image_of_mem _ hx⟩
    have := card_le_card hsub
    omega
  have hgap : k*(s+2) ≤ (R.append q).length+1 := by
    refine (label_count hG hr.1 hsize ht hs hf).trans (space hA' (by rw [length_append]; omega)
      hsmall f hB ?_)
    intro x hx y hy hn
    exact span_pad hr q hq.ge (hA _ hx) (hA _ hy) (fun e => hn (congrArg f e))
      (long_jump ht hl hx hy (fun z h1 h2 => hn (hf' x hx y hy z h1 h2)))
  rw [length_append,hq] at hgap
  rw [Nat.sub_mul,one_mul]
  omega

lemma fixed_circuit (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (hr : Long R) (hsize : k ≤ R.length+1)
    {L : ℕ} (hl : Linear.Circuit G {v | v ∉ R.support} L) :
    (k-1)*(L+4) ≤ 2*R.length := by
  obtain ⟨x,y,p,hp,he,ho,rfl⟩ := hl
  have hn : 1 ≤ p.length := by
    by_contra! hn
    exact he.ne (eq_of_length_eq_zero (p := p) (by omega)).symm
  let s := (p.length+2)/2
  have h : (k-1)*(s+2) ≤ R.length := by
    apply fixed_routes (T := p.support.toFinset) hG hk hr hsize
      (fun _ h => ho _ (List.mem_toFinset.mp h))
    · rw [List.toFinset_card_of_nodup hp.support_nodup,length_support]
      unfold s
      omega
    · unfold s
      omega
    intro a ha b hb hab
    obtain ⟨q,hq,hss,hq'⟩ := Linear.far_arc hp he (List.mem_toFinset.mp ha)
      (List.mem_toFinset.mp hb) hab
    exact ⟨_,hq,fun _ h => List.mem_toFinset.mpr (hss h),by unfold s; omega⟩
  have h1 := Nat.mul_le_mul_left (k-1) (show p.length+1+4 ≤ 2*(s+2) by unfold s; omega)
  nlinarith only [h1,h]

end OP3440.Fans.Strong

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b x y z : V} {P : G.Walk a b} {lo hi d : ℕ} {A B T : Set V}

omit [Fintype V] [DecidableEq V] in
lemma outside_sum (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hn : a ≠ b) {q : G.Walk a b} (hq : q.IsPath)
    (hu : ∀ v ∈ q.support, v ∈ T) (hc : Avoids {v | v ∈ P.support} q) :
    P.length + q.length ≤ d := by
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
    rw [length_append,length_reverse] at h
    rw [length_cons]
    omega

omit [Fintype V] in
lemma lane_sum (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hl : lo < hi) {i j : Lane G (Left P lo) (Right P hi) T}
    (h : i.p.support.Disjoint j.p.support) : i.p.length+j.p.length+2 ≤ d := by
  obtain ⟨p',hp''⟩ := segment_in (S := Left P lo) hp i.left.1 j.left.1
    (fun v hv h' => ⟨hv,by have := i.left.2; have := j.left.2; omega⟩)
  obtain ⟨q',hq'⟩ := segment_in (S := Right P hi) hp j.right.1 i.right.1
    (fun v hv h' => ⟨hv,by have := i.right.2; have := j.right.2; omega⟩)
  have hn : i.start ≠ i.stop := by
    intro he
    have hh := i.left.2
    rw [he] at hh
    exact hl.not_ge (i.right.2.trans hh)
  let p := p'.bypass
  let q := q'.bypass
  have hp' : ∀ v ∈ p.support, v ∈ Left P lo := fun _ h => hp'' _ (p'.support_bypass_subset_support h)
  have hq : ∀ v ∈ q.support, v ∈ Right P hi := fun _ h => hq' _ (q'.support_bypass_subset_support h)
  have h0 := join p'.bypass_isPath j.path (fun _ h1 h2 => j.inA _ h2 (hp' _ h1))
  have h1 : ((p.append j.p).append q).IsPath := by
    apply join h0 q'.bypass_isPath
    intro v hv hw
    rcases (mem_support_append_iff ..).mp hv with hv|hv
    · exact (hl.not_ge ((hq v hw).2.trans (hp' v hv).2)).elim
    exact j.inB _ hv (hq _ hw)
  have h2 : p.length ≠ 0 := fun he => h i.p.start_mem_support
    ((eq_of_length_eq_zero (p := p) he).symm ▸ j.p.start_mem_support)
  have h3 : q.length ≠ 0 := fun he => h i.p.end_mem_support
    ((eq_of_length_eq_zero (p := q) he) ▸ j.p.end_mem_support)
  refine le_trans ?_ (outside_sum hs i.path i.ok hn h1 ?_ ?_)
  · rw [length_append,length_append]
    omega
  · intro v hv
    simp only [mem_support_append_iff] at hv
    exact hv.elim (fun h => h.elim (fun h => ht _ (hp' _ h).1) (j.ok _)) (fun h => ht _ (hq _ h).1)
  · intro v hv hw
    simp only [mem_support_append_iff] at hv
    rcases hv with (h'|h')|h'
    · exact .inl (i.inA _ hw (hp' _ h'))
    · exact (h hw h').elim
    · exact .inr (i.inB _ hw (hq _ h'))

variable {i j k : Lane G (Left P lo) (Right P hi) T}

lemma skipped_budget (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hl : lo < hi) (h : Best P i j k) :
    ∃ F : Finset ℕ, F.card + k.p.length + 2 ≤ d ∧ ∀ v, Skipped P i j k v → pos P v ∈ F := by
  classical
  let E := univ.filter (Rung P i j k)
  have hf : ∀ e ∈ E, Rung P i j k e := fun _ h => (mem_filter.mp h).2
  obtain ⟨l,hd,hl'⟩ := zig_lane h hf
  let L := fun e : V × V => Ico (pos P e.1) (pos P e.2)
  refine ⟨E.biUnion L,?_,?_⟩
  · have h1 := card_biUnion_le (s := E) (t := L)
    have h2 := lane_sum hs hp ht hl (i := l) (j := k) hd
    have h3 : (∑ e ∈ E, (L e).card) ≤ l.p.length := by
      simpa [L,Nat.card_Ico,mass] using hl'
    omega
  · rintro v ⟨e,he,hv,h1,h2⟩
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,mem_Ico.mpr ⟨h1.le,h2⟩⟩

lemma charge_budget (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hl : lo < hi) (h : Best P i j k) :
    ∃ F : Finset ℕ, F.card+j.p.length+k.p.length+3 ≤ 2*d+i.p.length ∧ ∀ v, Charge P i j k v → pos P v ∈ F := by
  obtain ⟨F,hF,hf⟩ := skipped_budget hs hp ht hl h
  obtain ⟨K,hK,hk⟩ := skipped_budget hs hp ht hl h.swap.rotate
  let H := i.p.support.toFinset.image (pos P)
  have hh : H.card ≤ i.p.length + 1 := by
    apply card_image_le.trans
    rw [List.toFinset_card_of_nodup i.path.support_nodup,length_support]
  refine ⟨H ∪ (F ∪ K),?_,?_⟩
  · have := card_union_le F K
    have := card_union_le H (F ∪ K)
    omega
  · intro v hv
    rw [mem_union,mem_union]
    exact hv.imp (fun h => mem_image.mpr ⟨v,List.mem_toFinset.mpr h,rfl⟩)
      (fun h => h.imp (hf v) (hk v))

lemma sharper_cuts (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hb : hi ≤ P.length) (hl : lo < hi) (h : Best P i j k) : hi ≤ lo + 8*d := by
  obtain ⟨F,hF,hf⟩ := charge_budget hs hp ht hl h
  obtain ⟨K,hK,hk⟩ := charge_budget hs hp ht hl h.rotate
  obtain ⟨H,hH,hh⟩ := charge_budget hs hp ht hl h.rotate.rotate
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

lemma small_barrier (hs : Short G T d) (hp : P.IsPath) (ht : ∀ v ∈ P.support, v ∈ T)
    (hb : hi ≤ P.length) (hl : lo + 8*d < hi) :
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
  exact hl.not_ge (sharper_cuts hs hp ht hb (by omega) hb')
end OP3440.Linear


namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c e f g x y z : V}
  {P : G.Walk a b} {R : G.Walk c e} {Q : G.Walk f g} {S D : Finset V} {i d k n : ℕ}

lemma window_both (hG : simple_graph_is_k_connected G k) (h : Long P) (r : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.support.toFinset.card) (hk : 2*S.card + 5 < k)
    (hd : Short G {v | v ∉ R.support} d) (hc : Chart P S i Q)
    (hn : n + (2*S.card+6) ≤ Q.length) :
    ∃ u ∈ Q.support, n ≤ pos Q u+8*d ∧ pos Q u ≤ n + (2*S.card+6)+8*d ∧
        ∃ y, Link P S {v | v ∉ R.support} u y := by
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
      (n+(2*S.card+6)+8*d+1 ≤ Q.length →
        Barrier G {v | v ∉ R.support} Q (n+(2*S.card+6)) (n+(2*S.card+6)+8*d+1) K) := by
    by_cases h' : n+(2*S.card+6)+8*d+1 ≤ Q.length
    · obtain ⟨K,hK,hK'⟩ := small_barrier (lo := n+(2*S.card+6)) hd hc.path ht h' (by omega)
      exact ⟨K,hK,fun _ => hK'⟩
    exact ⟨∅,by simp,fun h => (h' h).elim⟩
  obtain ⟨L,hL,hl⟩ := hleft
  obtain ⟨K,hK,hu⟩ := hright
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
    one_remaining (n := n) hc.path hD (by omega)
  obtain ⟨u,hui,⟨p,hp⟩,hlk⟩ := escape hG hs hr ((hc.mem x).mp hx) hd'
    (fun _ hv => mem_union_left _ (mem_union_left _ hv)) (by omega) hxd
  have hum := (hc.mem u).mpr hui
  refine ⟨u,hum,?_,?_,hlk⟩
  · by_contra! hle
    apply hl (by omega) u ⟨hum,by omega⟩ x ⟨hx,hx1⟩ p.reverse
    intro v hv
    have hw := hp _ (show v ∈ p.support by simpa using hv)
    exact ⟨hw.1,fun h => hw.2 (mem_union_right _ (mem_union_left _ h))⟩
  · by_contra! hle
    have hq := pos_bound _ hum
    apply hu (by omega) x ⟨hx,hx2.le⟩ u ⟨hum,by omega⟩ p
    intro v hv
    exact ⟨(hp _ hv).1,fun h => (hp _ hv).2 (mem_union_right _ (mem_union_right _ h))⟩

lemma length_budget (hG : simple_graph_is_k_connected G k) (h : Long P) (r : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.support.toFinset.card) (hk : 2*S.card + 5 < k)
    (hd : Short G {v | v ∉ R.support} d) :
    P.length+1 ≤ (S.card+1)*(36*d+10*S.card+34) := by
  have ht : ∀ i v, Site P S i v → v ∈ {v | v ∉ R.support} :=
    fun i v hv h => hv.out ((hs v).mpr ⟨hv.mem,h⟩)
  obtain ⟨D,hD,hd'⟩ := centers hd h.1 ht
  obtain ⟨F,hF,hf⟩ := starts h.1 S
  let J := 2*S.card+6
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
      obtain ⟨u,hu,hu1,hu2,y,hy⟩ := window_both (n := n) hG h r hs hr hk hd hc hn.1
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
  have hD' : (D.biUnion I).card ≤ (2*(S.card+1))*(2*g+1) := by
    apply card_biUnion_le.trans
    have h2 : ∀ z ∈ D, (I z).card ≤ 2*g+1 := by
      intro z _
      simp only [I,Nat.card_Icc]
      omega
    apply (sum_le_sum h2).trans
    simpa using Nat.mul_le_mul_right (2*g+1) hD
  have hF' : (F.biUnion M).card ≤ (S.card+1)*(J+1) := by
    apply card_biUnion_le.trans
    have h2 : ∀ z ∈ F, (M z).card ≤ J+1 := by
      intro z _
      simp only [M,Nat.card_Icc]
      omega
    apply (sum_le_sum h2).trans
    simpa using Nat.mul_le_mul_right (J+1) hF
  have h3 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le hD')) hF'))
  rw [Nat.card_Icc,Nat.sub_zero] at h3
  unfold g J at h3
  nlinarith only [h3]
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  [DecidableEq V] [DecidableRel G.Adj] {a b c e x y : V} {k : ℕ}
  {P : G.Walk a b} {R : G.Walk c e} {S : Finset V}

lemma reach_many (hG : simple_graph_is_k_connected G k) (h : Long P) (g : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (hk : 64*(S.card+1) ≤ k)
    (hr : k ≤ R.support.toFinset.card) (hp : R.support.toFinset.card ≤ P.support.toFinset.card) :
    ∃ X W : Finset V, X ⊆ W ∧ 0 < X.card ∧ 10*W.card ≤ 11*X.card ∧
      (∀ v ∈ W, v ∉ R.support) ∧ (∀ v ∈ X, 3*k/4 < degreeOn G W v) := by
  classical
  obtain ⟨D,hD,hd⟩ := sparse_cut (k := 4*k) h g hs (by omega)
  let X : Finset V := univ.filter fun v =>
    ∃ x ∈ P.support, ∃ p : G.Walk x v, ∀ z ∈ p.support, z ∉ R.support ∧ z ∉ D
  let W := X ∪ (D \ R.support.toFinset)
  have hsub : P.support.toFinset ⊆ X ∪ D ∪ S := by
    intro x hx
    have hxp := List.mem_toFinset.mp hx
    by_cases h1 : x ∈ R.support
    · exact mem_union_right _ ((hs _).mpr ⟨hxp,h1⟩)
    apply mem_union_left
    by_cases h2 : x ∈ D
    · exact mem_union_right _ h2
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,x,hxp,.nil,by simp [h1,h2]⟩)
  have hsize : R.support.toFinset.card ≤ X.card + D.card + S.card := by
    have h0 := hp.trans (card_le_card hsub)
    have := card_union_le (X ∪ D) S
    have := card_union_le X D
    omega
  have hinc : X ⊆ W := subset_union_left
  have hx : 0 < X.card := by omega
  have hw : 10*W.card ≤ 11*X.card := by
    have h0 := card_union_le X (D \ R.support.toFinset)
    have h1 := card_le_card (sdiff_subset (s := D) (t := R.support.toFinset))
    unfold W
    omega
  refine ⟨X,W,hinc,hx,hw,?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨x,_,p,hp⟩ := (mem_filter.mp hv).2
      exact (hp _ p.end_mem_support).1
    · exact fun h => (mem_sdiff.mp hv).2 (List.mem_toFinset.mpr h)
  · intro v hv
    obtain ⟨x,hx,p,hp⟩ := (mem_filter.mp hv).2
    have hn := hd x hx v p hp
    have hss : univ.filter (G.Adj v) ⊆ (R.support.toFinset.filter (G.Adj v)) ∪
        W.filter (G.Adj v) := by
      intro z hz
      have he := (mem_filter.mp hz).2
      by_cases hzr : z ∈ R.support
      · exact mem_union_left _ (mem_filter.mpr ⟨List.mem_toFinset.mpr hzr,he⟩)
      refine mem_union_right _ (mem_filter.mpr ⟨?_,he⟩)
      by_cases hzd : z ∈ D
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hzd,by simpa using hzr⟩)
      refine hinc (mem_filter.mpr ⟨mem_univ _,x,hx,p.concat he,?_⟩)
      intro u hu
      rw [support_concat,List.mem_append,List.mem_singleton] at hu
      exact hu.elim (hp _) (fun e => e.symm ▸ (show z ∉ R.support ∧ z ∉ D from ⟨hzr,hzd⟩))
    have hle : k ≤ degreeOn G R.support.toFinset v + degreeOn G W v :=
      (min_deg hG v).trans ((card_le_card hss).trans (card_union_le _ _))
    omega

lemma large_round (hG : simple_graph_is_k_connected G k) (h : Long P) (g : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (hk : 64*(S.card+1) ≤ k)
    (hr : k ≤ R.support.toFinset.card) (hp : R.support.toFinset.card ≤ P.support.toFinset.card) :
    ∃ L, Circuit G {v | v ∉ R.support} L ∧ k/3+2 ≤ L := by
  obtain ⟨X,W,hsub,hx,hw,ht,hdeg⟩ := reach_many hG h g hs hk hr hp
  by_contra! hn
  have h1 := degree_bound W ht hn
  have h2 : (3*k/4+1)*X.card ≤ ∑ v ∈ W, degreeOn G W v := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _))
    simpa [mul_comm] using sum_le_sum (s := X) (fun v hv =>
      show 3*k/4+1 ≤ degreeOn G W v from hdeg v hv)
  have h3 := Nat.mul_le_mul_left (2*(k/3)) hw
  have h4 := Nat.mul_lt_mul_of_pos_right (show 22*(k/3) < 10*(3*k/4 + 1) by omega) hx
  nlinarith only [h1,h2,h3,h4]

end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b c e x y : V} {k : ℕ} {P : G.Walk a b} {R : G.Walk c e} {S : Finset V}

lemma narrow (hG : simple_graph_is_k_connected G k) (h : Long P) (r : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hr : k ≤ R.length + 1) (hp : R.length ≤ P.length)
    (ht : 71 ≤ S.card) (hk : 74*S.card < k) : False := by
  classical
  have hr' : k ≤ R.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup r.1.support_nodup,length_support]
    exact hr
  have hp' : R.support.toFinset.card ≤ P.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup r.1.support_nodup,List.toFinset_card_of_nodup h.1.support_nodup,
      length_support,length_support]
    omega
  let d := (2*R.length)/(k-1)-4
  have hle : ∀ L, Circuit G {v | v ∉ R.support} L → L+4 ≤ (2*R.length)/(k-1) := by
    intro L hL
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
    rw [Nat.mul_comm]
    exact Fans.Strong.fixed_circuit hG (by omega) r hr hL
  obtain ⟨L,hL,hl⟩ := large_round hG h r hs (by omega) hr' hp'
  have h0 := hle _ hL
  have hkd : k/3+2 ≤ d := by unfold d; omega
  have hd : Short G {v | v ∉ R.support} d := by
    intro n hn
    have := hle _ hn
    unfold d
    omega
  have hkm : d*(k-1) ≤ 2*R.length :=
    (Nat.mul_le_mul_right (k-1) (Nat.sub_le _ 4)).trans (Nat.div_mul_le_self _ _)
  have h1 := length_budget hG h r hs hr' (by omega) hd
  have h2 : 9*(36*d+10*S.card+34) ≤ 328*d := by omega
  have h3 := Nat.mul_le_mul_left (S.card+1) h2
  have h5 := Nat.mul_le_mul_right d (show 656*(S.card+1) ≤ 9*(k-1) by omega)
  nlinarith only [hkm,h1,h3,h5,hp]

lemma sharp_fixed (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (h : Long P) (r : Long R) (ha : a ≠ b) (hc : c ≠ e)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) :
    k ≤ 74*S.card := by
  have h1 := enough_vertices hG h ha
  have h2 := enough_vertices hG r hc
  have h3 := small_intersection hG h r hs h1 h2
  by_cases ht : S.card ≤ 70
  · have ht' : 0 < S.card := by
      by_contra! he
      rw [show S.card = 0 by omega] at h3
      norm_num at h3
      omega
    nlinarith [Nat.mul_le_mul_right S.card ht]
  by_contra! hlt
  rcases le_total R.length P.length with hle|hle
  · exact narrow hG h r hs h2 hle (by omega) hlt
  exact narrow hG r h (S := S) (fun v => (hs v).trans and_comm) h1 hle (by omega) hlt
end OP3440.Linear

theorem op3440_two_fixed_paths_seventy_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {a b c e : V} (ha : a ≠ b) (hc : c ≠ e)
    (P : G.Walk a b) (hP : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (R : G.Walk c e) (hR : R.IsPath) (hr : ∀ D : G.Walk c e, D.IsPath → D.length ≤ R.length) :
    k ≤ 74 * {v : V | v ∈ P.support ∧ v ∈ R.support}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  exact OP3440.Linear.sharp_fixed (P := P) (R := R) hG hk ⟨hP,hm⟩ ⟨hR,hr⟩ ha hc (by simp)
