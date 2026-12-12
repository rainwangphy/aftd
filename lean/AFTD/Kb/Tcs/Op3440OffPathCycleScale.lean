import AFTD.Prelude
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M

/-!
# op3440_off_path_cycle_scale

Topic: graphs   Node: 32c1850bdee8

Provenance: helper lemma. Auxiliary scale estimate for OP-3440, arXiv:2612.14683, Conjecture 1. Related to the two-cycle argument of arXiv:2609.20724. Uses local attachment counting to accommodate paths with fixed endpoints.

In a finite simple k-connected graph, let P and R be two simple paths, each of maximum length between its own fixed endpoints. Write p and r for their lengths in edges and t for their number of common vertices. Suppose k ≤ r+1, r ≤ p and 256(t+1) ≤ k. Then floor(2k/5)+2 ≤ floor(5r/k). Also every simple path Q disjoint from R whose last vertex is adjacent to its first vertex has at most floor(5r/k) vertices, counting a single edge as eligible.
-/

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {k r t L : ℕ} {T : Set V}

def Circuit (G : SimpleGraph V) (T : Set V) (L : ℕ) : Prop :=
  ∃ (a b : V) (P : G.Walk a b), P.IsPath ∧ G.Adj b a ∧
    (∀ v ∈ P.support, v ∈ T) ∧ P.length + 1 = L

lemma apart {l : G.Walk a x} {m : G.Walk x y} {r : G.Walk y b}
    (h : ((l.append m).append r).IsPath) (hne : x ≠ y) : l.support.Disjoint r.support := by
  intro v hv hw
  by_cases he : v = y
  · subst v
    exact h.of_append_left.ne_of_mem_support_of_append hne.symm hv m.end_mem_support rfl
  exact h.ne_of_mem_support_of_append he (support_subset_support_append_left l m hv) hw rfl

lemma around {l : G.Walk a x} {m : G.Walk x y} {r : G.Walk y b}
    (h : ((l.append m).append r).IsPath) (hc : G.Adj b a) (hn : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.support ⊆ ((l.append m).append r).support ∧
      ((l.append m).append r).length + 1 ≤ 2*p.length := by
  by_cases hg : l.length + r.length + 1 ≤ m.length
  · refine ⟨m,h.of_append_left.of_append_right,fun _ hv =>
      support_subset_support_append_left _ _ (support_subset_support_append_right _ _ hv),?_⟩
    rw [length_append,length_append]
    omega
  have hd := apart h hn
  have hq : (cons hc.symm r.reverse).IsPath := by
    apply (cons_isPath_iff _ _).mpr
    exact ⟨h.of_append_right.reverse,fun he => hd l.start_mem_support (by simpa using he)⟩
  have hp : (l.reverse.append (cons hc.symm r.reverse)).IsPath := by
    apply join h.of_append_left.of_append_left.reverse hq
    intro v hv hw
    rw [support_reverse,List.mem_reverse] at hv
    rw [support_cons,List.mem_cons,support_reverse,List.mem_reverse] at hw
    exact hw.resolve_right (hd hv)
  refine ⟨_,hp,?_,?_⟩
  · intro v hv
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse,support_cons,List.mem_cons] at hv ⊢
    have := l.start_mem_support
    grind
  · simp only [length_append,length_cons,length_reverse]
    omega

lemma far_arc (h : P.IsPath) (hc : G.Adj b a)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hne : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.support ⊆ P.support ∧ P.length + 1 ≤ 2*p.length := by
  rcases order_paths hx hy with ⟨l,m,r,rfl⟩|⟨l,m,r,rfl⟩
  · exact around h hc hne
  obtain ⟨p,hp,hs,hl⟩ := around h hc hne.symm
  exact ⟨p.reverse,hp.reverse,fun v hv => hs (by simpa using hv),by simpa using hl⟩

lemma far_points [DecidableEq V] (h : Long P) (g : R.IsPath) (hc : G.Adj d c)
    (hs : ∀ v ∈ R.support, v ∉ P.support)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hz : z ∈ R.support) (hw : w ∈ R.support)
    {p : G.Walk x z} {q : G.Walk y w}
    (hp : Clean P R p) (hq : Clean P R q) (hd : p.support.Disjoint q.support)
    (he : pos P x ≤ pos P y) : 2*pos P x + (R.length + 1) ≤ 2*pos P y := by
  have hne : x ≠ y := by rintro rfl; exact hd p.start_mem_support q.start_mem_support
  have hne' : z ≠ w := by rintro rfl; exact hd p.end_mem_support q.end_mem_support
  obtain ⟨n,hn,hnr,hl⟩ := far_arc g hc hz hw hne'
  obtain ⟨l,m,r,rfl⟩ := ordered h.1 hx hy he
  have h0 := replacement h.1 h.2 (S := ∅) (fun v hv hw => (hs v hw hv).elim) hp hq hd
    hn hnr (by simp) (middle_max h.1 h.2 hne)
  have := pos_middle h.1
  omega

lemma spacing {I : Type*} (A : Finset I) (f : I → ℕ)
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → f i ≤ f j → f i + L ≤ f j)
    (lo hi : ℕ) (hb : ∀ i ∈ A, lo ≤ f i ∧ f i ≤ hi) (hlo : lo ≤ hi) :
    lo + (A.card - 1)*L ≤ hi := by
  classical
  induction A using Finset.strongInductionOn generalizing lo with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h0|hn
    · simpa [h0] using hlo
    obtain ⟨a,ha,hm⟩ := exists_min_image A f hn
    by_cases hc : A.card ≤ 1
    · simpa [Nat.sub_eq_zero_of_le hc] using hlo
    have h1 : ∀ i ∈ A.erase a, f a + L ≤ f i ∧ f i ≤ hi := by
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      exact ⟨h _ ha _ hi hne.symm (hm _ hi),(hb _ hi).2⟩
    have hne : (A.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨i,hi'⟩ := hne
    have ht := ih _ (erase_ssubset ha)
      (fun _ h1 _ h2 => h _ (mem_of_mem_erase h1) _ (mem_of_mem_erase h2))
      _ h1 ((h1 _ hi').1.trans (h1 _ hi').2)
    rw [card_erase_of_mem ha] at ht
    have hb' := (hb _ ha).1
    rw [show A.card - 1 = A.card - 1 - 1 + 1 by omega, Nat.add_mul,one_mul]
    omega

lemma circuit_bound [Fintype V] (hG : simple_graph_is_k_connected G k)
    (h : Long P) (hp : k ≤ P.length + 1)
    (hc : Circuit G {v | v ∉ P.support} L) (hr : r ≤ k) (hl : r ≤ L) :
    (r-1)*L ≤ 2*P.length := by
  classical
  obtain ⟨c,d,R,g,he,hs,rfl⟩ := hc
  have hG' : simple_graph_is_k_connected G r :=
    ⟨hr.trans_lt hG.1,fun D hd => hG.2 D (hd.trans_le hr)⟩
  have ha : r ≤ P.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup h.1.support_nodup,length_support]
    exact hr.trans hp
  have hb : r ≤ R.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup g.support_nodup,length_support]
    exact hl
  obtain ⟨x,y,p,hp,hd⟩ := link_family hG' ha hb (S := ∅) (fun v hv hw => (hs v hw hv).elim)
  let f := fun i => 2*pos P (x i)
  have hfar : ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → f i ≤ f j → f i + (R.length+1) ≤ f j := by
    intro i _ j _ hn hle
    exact far_points h g he hs (hp i).1 (hp j).1 (hp i).2.1 (hp j).2.1
      (hp i).2.2.2.2 (hp j).2.2.2.2 (hd _ _ hn) (by unfold f at hle; omega)
  have hh := spacing univ f hfar 0 (2*P.length) (by
    intro i _
    refine ⟨Nat.zero_le _,?_⟩
    unfold f pos
    rw [← length_takeUntil _ (hp i).1]
    exact Nat.mul_le_mul_left _ (length_takeUntil_le_length _ _)) (Nat.zero_le _)
  rw [card_univ,Fintype.card_fin,card_empty,Nat.sub_zero] at hh
  simpa only [zero_add] using hh

end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  [DecidableEq V] [DecidableRel G.Adj] {a b : V} {k r d : ℕ} {T : Set V}

def degreeOn (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (x : V) :=
  (W.filter (G.Adj x)).card

lemma min_deg (hG : simple_graph_is_k_connected G k) (x : V) : k ≤ degreeOn G univ x := by
  let D := univ.filter (G.Adj x)
  by_contra! hn
  have hlt : D.card < k := hn
  have hh := within_cut hG hlt
  have hx : x ∉ D := by simp [D]
  have hy : ∃ y : V, y ∉ insert x D := by
    by_contra! h
    have h1 : univ ⊆ insert x D := fun y _ => h y
    have h2 := card_le_card h1
    rw [card_univ,card_insert_of_notMem hx] at h2
    have := hG.1
    omega
  obtain ⟨y,hy⟩ := hy
  obtain ⟨p,hp⟩ := hh x hx y (fun h => hy (mem_insert_of_mem h))
  have hne : x ≠ y := fun he => hy (he ▸ mem_insert_self _ _)
  obtain ⟨z,e,q,rfl⟩ := exists_eq_cons_of_ne hne p
  exact hp z (List.mem_cons_of_mem _ q.start_mem_support) (mem_filter.mpr ⟨mem_univ _,e⟩)

lemma long_circuit {W : Finset V} (hw : W.Nonempty) (ht : ∀ v ∈ W, v ∈ T)
    (hd : ∀ v ∈ W, d < degreeOn G W v) :
    ∃ L, Circuit G T L ∧ d+2 ≤ L := by
  classical
  let F := fun n => ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧
    (∀ v ∈ p.support, v ∈ W) ∧ p.length = n
  obtain ⟨x,hx⟩ := hw
  have h0 : F 0 := ⟨x,x,.nil,IsPath.nil,by simp [hx],rfl⟩
  obtain ⟨a,b,p,hp,hW,he⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) h0
  have ha := hW a p.start_mem_support
  let M := W.filter (G.Adj a)
  have inP : ∀ z ∈ M, z ∈ p.support := by
    intro z hz
    obtain ⟨hw,hz⟩ := mem_filter.mp hz
    by_contra hn
    have hq := (cons_isPath_iff hz.symm p).mpr ⟨hp,hn⟩
    have hsub : ∀ v ∈ (cons hz.symm p).support, v ∈ W := by
      intro v hv
      exact (List.mem_cons.mp hv).elim (fun h => h.symm ▸ hw) (hW _)
    have h1 := Nat.le_findGreatest (P := F) hq.length_lt.le ⟨_,_,_,hq,hsub,rfl⟩
    rw [length_cons] at h1
    omega
  have far : ∃ z ∈ M, d+1 ≤ pos p z := by
    by_contra! hn
    have hi : Set.InjOn (pos p) ↑M :=
      fun _ hx _ hy he => idx (inP _ hx) (inP _ hy) he
    have hsub : M.image (pos p) ⊆ Icc 1 d := by
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      have hne : pos p z ≠ 0 := fun ht => (mem_filter.mp hz).2.ne
        (idx p.start_mem_support (inP _ hz) ((pos_first _).trans ht.symm))
      have := hn z hz
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hh := card_le_card hsub
    rw [card_image_of_injOn hi,Nat.card_Icc] at hh
    have : d < M.card := hd _ ha
    omega
  obtain ⟨z,hz,hz'⟩ := far
  obtain ⟨m,hm,hl,hsub⟩ := slice hp p.start_mem_support (inP z hz) (by rw [pos_first]; omega)
  rw [pos_first] at hl
  exact ⟨_,⟨a,z,m,hm,(mem_filter.mp hz).2.symm,
    fun _ hv => ht _ (hW _ (hsub _ hv).1),rfl⟩,by omega⟩

lemma degree_erase (W : Finset V) (x : V) (hx : x ∈ W) :
    ∑ v ∈ W, degreeOn G W v =
      (∑ v ∈ W.erase x, degreeOn G (W.erase x) v) + 2*degreeOn G W x := by
  let U := W.erase x
  have he (v : V) : degreeOn G W v = degreeOn G U v + if G.Adj x v then 1 else 0 := by
    have h0 : insert x U = W := insert_erase hx
    unfold degreeOn
    conv_lhs => rw [← h0,filter_insert]
    by_cases h : G.Adj x v
    · rw [if_pos h.symm,if_pos h,card_insert_of_notMem]
      simp [U]
    · rw [if_neg (fun h' => h h'.symm),if_neg h,add_zero]
  have hsum : ∑ v ∈ U, degreeOn G W v =
      (∑ v ∈ U, degreeOn G U v) + degreeOn G W x := by
    rw [sum_congr rfl (fun v _ => he v),sum_add_distrib,← card_filter]
    have h0 : U.filter (G.Adj x) = W.filter (G.Adj x) := by
      ext v
      simp only [U,mem_filter,mem_erase]
      grind [SimpleGraph.Adj.ne]
    rw [h0]
    rfl
  rw [← add_sum_erase _ _ hx]
  change degreeOn G W x + (∑ v ∈ U, degreeOn G W v) = _
  rw [hsum]
  unfold U
  omega

lemma degree_bound (W : Finset V) (ht : ∀ v ∈ W, v ∈ T)
    (hc : ∀ L, Circuit G T L → L < d+2) :
    ∑ v ∈ W, degreeOn G W v ≤ 2*d*W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with he|hw
    · simp [he]
    have hh : ∃ x ∈ W, degreeOn G W x ≤ d := by
      by_contra! hn
      obtain ⟨L,hL,hl⟩ := long_circuit hw ht hn
      exact (hc _ hL).not_ge hl
    obtain ⟨x,hx,hl⟩ := hh
    have hle := ih _ (erase_ssubset hx) (fun v hv => ht v (mem_of_mem_erase hv))
    rw [degree_erase W x hx]
    have he := card_erase_add_one hx
    calc
      _ ≤ 2*d*(W.erase x).card + 2*d := Nat.add_le_add hle (Nat.mul_le_mul_left _ hl)
      _ = _ := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,he]
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  [DecidableEq V] [DecidableRel G.Adj] {a b c d x y : V} {k r t s : ℕ}
  {P : G.Walk a b} {R : G.Walk c d} {S : Finset V}

lemma last_contact {p : G.Walk x y} (hx : x ∈ P.support) :
    ∃ z ∈ P.support, ∃ q : G.Walk z y, q.IsPath ∧ q.support ⊆ p.support ∧
      ∀ v ∈ q.support, v ∈ P.support → v = z := by
  obtain ⟨z,hz,q,r,he,hq⟩ := prefix_hit (p := p.reverse) {v | v ∈ P.support}
    ⟨x,p.reverse.end_mem_support,hx⟩
  have hs : q.reverse.bypass.support ⊆ q.support := fun v hv => by
    simpa using q.reverse.support_bypass_subset_support hv
  refine ⟨z,hz,_,q.reverse.bypass_isPath,?_,fun _ hv => hq _ (hs hv)⟩
  intro v hv
  have hh : v ∈ p.reverse.support := by rw [he]; exact support_subset_support_append_left _ _ (hs hv)
  simpa using hh

lemma extend_clean {p : G.Walk x y} (hp : p.IsPath)
    (hx : ∀ v ∈ p.support, v ∈ P.support → v = x)
    (hy : ∀ v ∈ p.support, v ∉ R.support)
    {z : V} (hz : z ∈ R.support) (hz' : z ∉ P.support) (h : G.Adj y z) :
    Clean P R (p.concat h) := by
  have hpath : (p.concat h).IsPath := by
    rw [concat_eq_append]
    apply join hp (by simp [h.ne])
    intro v hv ht
    simp at ht
    exact ht.resolve_right (by rintro rfl; exact hy _ hv hz)
  refine ⟨hpath,?_,?_⟩
  · intro v hv hw
    rw [support_concat,List.mem_append,List.mem_singleton] at hv
    exact hx v (hv.resolve_right (by rintro rfl; exact hz' hw)) hw
  · intro v hv hw
    rw [support_concat,List.mem_append,List.mem_singleton] at hv
    exact hv.resolve_left (fun ht => hy _ ht hw)

lemma count_sets {I J : Type*} [Fintype I] [Fintype J] {D : Finset V}
    (E : I → Finset V) (row : I → J) (d : ℕ)
    (hu : ∀ i, d ≤ (E i).card) (hs : ∀ i, E i ⊆ D)
    (hd : ∀ i j, row i = row j → i ≠ j → Disjoint (E i) (E j)) :
    Fintype.card I * d ≤ Fintype.card J * D.card := by
  classical
  let f : (Σ i : I, ↥(E i)) → J × ↥D := fun p =>
    (row p.1,⟨p.2.val,hs p.1 p.2.property⟩)
  have hi : Function.Injective f := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ he
    have e1 : row i = row j := congrArg Prod.fst he
    have e2 : x = y := congrArg (fun a => a.2.val) he
    subst y
    have h : i = j := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd _ _ e1 hn) hx hy
    subst j
    rfl
  have h0 := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe] at h0
  apply le_trans _ h0
  simpa using sum_le_sum (s := univ) (fun i _ => hu i)

lemma packing_limit (h : Long P) (g : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (x y : Fin r → V) (p : ∀ i, G.Walk (x i) (y i))
    (hp : ∀ i, x i ∈ P.support ∧ t ≤ degreeOn G R.support.toFinset (y i) ∧
      (p i).IsPath ∧ (∀ v ∈ (p i).support, v ∉ R.support))
    (hd : ∀ i j, i ≠ j → (p i).support.Disjoint (p j).support) :
    r * (t - (2*S.card+1)) ≤ (S.card+1) * R.support.toFinset.card := by
  classical
  choose z hz q hq using fun i => last_contact (p := p i) (hp i).1
  let row := fun i => (⟨(marks P S (z i) (hz i)).card,
    Nat.lt_succ_of_le (rank_bound (hz i) S)⟩ : Fin (S.card+1))
  have hblock := fun (i j : Fin (S.card+1)) => cell_blocker h.1 h.2 g.1 g.2
    (S := S) (fun v h1 h2 => (hs _).mpr ⟨h1,h2⟩) i.val j.val
  choose f hf using hblock
  let B := fun i => S ∪ univ.image (f i)
  let D := R.support.toFinset
  let E := fun i => (D.filter (G.Adj (y i))) \ B (row i)
  have hcard : ∀ i, t-(2*S.card+1) ≤ (E i).card := by
    intro i
    have h1 : (B (row i)).card ≤ 2*S.card+1 := by
      have h2 := card_image_le (s := univ) (f := f (row i))
      rw [card_univ,Fintype.card_fin] at h2
      exact (card_union_le _ _).trans (by omega)
    have h2 : t ≤ (D.filter (G.Adj (y i))).card := (hp i).2.1
    have h3 : (D.filter (G.Adj (y i))).card ≤ (E i).card + (B (row i)).card :=
      card_le_card_sdiff_add_card
    omega
  have hit (i) (v) (hv : v ∈ E i) (hw : v ∈ R.support) :
      f (row i) ⟨(marks R S v hw).card,Nat.lt_succ_of_le (rank_bound hw S)⟩ ∈ (p i).support := by
    let j : Fin (S.card+1) := ⟨(marks R S v hw).card,Nat.lt_succ_of_le (rank_bound hw S)⟩
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
    have hne : v ∉ P.support := fun hu => h2 (mem_union_left _ ((hs v).mpr ⟨hu,hw⟩))
    have hy : ∀ v ∈ (q i).support, v ∉ R.support := fun _ h0 =>
      (hp i).2.2.2 _ ((hq i).2.1 h0)
    have hc := extend_clean (hq i).1 (hq i).2.2 hy hw hne (mem_filter.mp h1).2
    have ht := hf (row i) j _ (rank_zone (hz i) S) _ (rank_zone hw S) _ hc
      (fun e => hne (e ▸ hz i))
    rw [support_concat,List.mem_append,List.mem_singleton] at ht
    exact (hq i).2.1 (ht.resolve_right (fun e =>
      h2 (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,e⟩))))
  have hsub : ∀ i, E i ⊆ D := fun _ _ h0 => (mem_filter.mp (mem_sdiff.mp h0).1).1
  suffices h0 : ∀ i j, row i = row j → i ≠ j → Disjoint (E i) (E j) by
    simpa [D] using count_sets E row _ hcard hsub h0
  intro i j he hn
  apply Finset.disjoint_left.mpr
  intro v hi hj
  have hw := List.mem_toFinset.mp (hsub _ hi)
  have ht := hit i v hi hw
  rw [he] at ht
  exact hd _ _ hn ht (hit j v hj hw)
end OP3440.Linear

namespace OP3440.Linear
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  [DecidableEq V] [DecidableRel G.Adj] {a b c d x y : V} {k r t s : ℕ}
  {P : G.Walk a b} {R : G.Walk c d} {S : Finset V}

lemma sparse_cut (h : Long P) (g : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (hk : 256*(S.card+1) ≤ k) :
    ∃ D : Finset V, 12*D.card ≤ R.support.toFinset.card ∧
      ∀ x ∈ P.support, ∀ y, ∀ p : G.Walk x y, (∀ v ∈ p.support, v ∉ R.support ∧ v ∉ D) →
        degreeOn G R.support.toFinset y < k/16 := by
  classical
  let A := {x | x ∈ P.support}
  let B := {y | k/16 ≤ degreeOn G R.support.toFinset y}
  let T := {z | z ∉ R.support}
  let r := R.support.toFinset.card/12 + 1
  by_contra! hn
  have hh : ∀ D : Finset V, D.card < r → ∃ x ∈ A, ∃ y ∈ B, ∃ p : G.Walk x y,
      ∀ v ∈ p.support, v ∈ T ∧ v ∉ D := by
    intro D hd
    unfold r at hd
    obtain ⟨x,hx,y,p,hp,hy⟩ := hn D (by omega)
    exact ⟨x,hx,y,hy,p,hp⟩
  obtain ⟨x,y,p,hp,hd⟩ := disjoint_paths_avoiding_small_cuts G r A B T hh
  have hl := packing_limit (t := k/16) h g hs x y p hp hd
  have he : R.support.toFinset.card < 12*r := by unfold r; omega
  have hh' : 12*(S.card+1) ≤ k/16-(2*S.card+1) := by omega
  have h1 := Nat.mul_le_mul_left r hh'
  have h2 := Nat.mul_lt_mul_of_pos_left he (Nat.succ_pos S.card)
  nlinarith only [h1,h2,hl]

lemma reach_dense (hG : simple_graph_is_k_connected G k) (h : Long P) (g : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (hk : 256*(S.card+1) ≤ k)
    (hr : k ≤ R.support.toFinset.card) (hp : R.support.toFinset.card ≤ P.support.toFinset.card) :
    ∃ X W : Finset V, X ⊆ W ∧ 0 < X.card ∧ 10*W.card ≤ 11*X.card ∧
      (∀ v ∈ W, v ∉ R.support) ∧ (∀ v ∈ X, 15*k/16 < degreeOn G W v) := by
  classical
  obtain ⟨D,hD,hd⟩ := sparse_cut h g hs hk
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

lemma circuit_dense (hG : simple_graph_is_k_connected G k) (h : Long P) (g : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (hk : 256*(S.card+1) ≤ k)
    (hr : k ≤ R.support.toFinset.card) (hp : R.support.toFinset.card ≤ P.support.toFinset.card) :
    ∃ L, Circuit G {v | v ∉ R.support} L ∧ 2*k/5+2 ≤ L := by
  obtain ⟨X,W,hsub,hx,hw,ht,hdeg⟩ := reach_dense hG h g hs hk hr hp
  by_contra! hn
  have h1 := degree_bound W ht hn
  have h2 : (15*k/16+1)*X.card ≤ ∑ v ∈ W, degreeOn G W v := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _))
    simpa [mul_comm] using sum_le_sum (s := X) (fun v hv =>
      show 15*k/16+1 ≤ degreeOn G W v from hdeg v hv)
  have h3 := Nat.mul_le_mul_left (2*(2*k/5)) hw
  have h4 := Nat.mul_lt_mul_of_pos_right (show 22*(2*k/5) < 10*(15*k/16 + 1) by omega) hx
  nlinarith only [h1,h2,h3,h4]

lemma radius (hG : simple_graph_is_k_connected G k) (h : Long P) (g : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (hk : 256*(S.card+1) ≤ k)
    (hr : k ≤ R.length + 1) (hp : R.length ≤ P.length) :
    2*k/5+2 ≤ (5*R.length)/k ∧ ∀ L, Circuit G {v | v ∉ R.support} L → L ≤ (5*R.length)/k := by
  have hr' : k ≤ R.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup g.1.support_nodup,length_support]
    exact hr
  have hp' : R.support.toFinset.card ≤ P.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup g.1.support_nodup,List.toFinset_card_of_nodup h.1.support_nodup,
      length_support,length_support]
    omega
  have hb : ∀ L, Circuit G {v | v ∉ R.support} L → 2*k/5+2 ≤ L → L ≤ (5*R.length)/k := by
    intro L hL hl
    have he := circuit_bound hG g hr hL (show 2*k/5+2 ≤ k by omega) hl
    have h1 := Nat.mul_le_mul_right L (show 2*k ≤ 5*(2*k/5+2-1) by omega)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    nlinarith only [he,h1]
  obtain ⟨L,hL,hl⟩ := circuit_dense hG h g hs hk hr' hp'
  have h0 := hl.trans (hb _ hL hl)
  exact ⟨h0,fun n hn => (le_total (2*k/5+2) n).elim (hb _ hn) (fun h => h.trans h0)⟩
end OP3440.Linear

theorem op3440_off_path_cycle_scale {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hG : simple_graph_is_k_connected G k)
    {a b c e : V} (P : G.Walk a b) (hP : P.IsPath)
    (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (R : G.Walk c e) (hR : R.IsPath)
    (hr : ∀ D : G.Walk c e, D.IsPath → D.length ≤ R.length)
    (hk : k ≤ R.length + 1) (hl : R.length ≤ P.length)
    (hs : 256*({v : V | v ∈ P.support ∧ v ∈ R.support}.ncard+1) ≤ k) :
    2*k/5+2 ≤ (5*R.length)/k ∧
    ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → G.Adj y x →
      (∀ v ∈ Q.support, v ∉ R.support) → Q.length+1 ≤ (5*R.length)/k := by
  classical
  rw [Set.ncard_eq_toFinset_card] at hs
  have h := OP3440.Linear.radius (P := P) (R := R) hG ⟨hP,hm⟩ ⟨hR,hr⟩ (by simp) hs hk hl
  exact ⟨h.1,fun x y Q hq ha ht => h.2 _ ⟨x,y,Q,hq,ha,ht,rfl⟩⟩
