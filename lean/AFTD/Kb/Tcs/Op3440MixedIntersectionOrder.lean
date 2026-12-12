import AFTD.Prelude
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
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support

/-!
# op3440_mixed_intersection_order

Topic: graphs   Node: d2c0163d2928

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. Compare the order-dependent estimates for two cycles and for two paths in arXiv:2611.07145. Here a variable deficit in the mixed setting forces a family of order bounds.

In a finite simple k-connected graph G with k ≥ 2 let P be any longest path and C any longest cycle, with lengths in edges maximized over all choices of endpoints and base vertex respectively. Let s be an integer with 1 ≤ s < k. If the number of vertices common to P and C is at most k−s, then C has at least (s+2)(k−s) edges and G has at least (2s+3)(k−s)+1 vertices.
-/

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d : V}
  {P : G.Walk a b} {C : G.Walk c c} {s k : ℕ} {S : Finset V}

lemma blank (h : P.IsPath) (hl : (S.card+1)*(s+1) ≤ P.length+1) :
    ∃ (x y : V) (Q : G.Walk x y), Q.IsPath ∧ Q.length = s ∧
      ∀ v ∈ Q.support, v ∈ P.support ∧ v ∉ S := by
  classical
  have he : ∃ i : Fin (S.card+1),
      ∀ v ∈ S, i.val*(s+1) ≤ pos P v → i.val*(s+1)+s < pos P v := by
    by_contra! hn
    choose f hf hmin hmax using hn
    have hi : Function.Injective f := by
      have hb : ∀ i j, i < j → f i ≠ f j := by
        intro i j hlt h
        have h1 := hmax i
        have h2 := hmin j
        rw [h] at h1
        have := Nat.mul_le_mul_right (s+1) (show i.val + 1 ≤ j.val from hlt)
        rw [Nat.add_mul,one_mul] at this
        omega
      intro i j hij
      exact le_antisymm (not_lt.mp (fun h => hb j i h hij.symm)) (not_lt.mp (fun h => hb i j h hij))
    have hsub : univ.image f ⊆ S := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact hf _
    have := card_le_card hsub
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨i,hi⟩ := he
  have hle := (Nat.mul_le_mul_right (s+1) (show i.val + 1 ≤ S.card+1 from i.isLt)).trans hl
  rw [Nat.add_mul,one_mul] at hle
  let l := i.val*(s+1)
  have hx : pos P (P.getVert l) = l := by rw [pos_get h,min_eq_left (by unfold l; omega)]
  have hy : pos P (P.getVert (l+s)) = l+s := by
    rw [pos_get h,min_eq_left (by unfold l; omega)]
  obtain ⟨q,hq,hl,hsub⟩ := slice h (P.getVert_mem_support l) (P.getVert_mem_support (l+s)) (by omega)
  refine ⟨_,_,q,hq,by omega,?_⟩
  intro v hv
  obtain ⟨h1,h2,h3⟩ := hsub _ hv
  rw [hx] at h2
  rw [hy] at h3
  exact ⟨h1,fun h => (hi _ h h2).not_ge h3⟩

lemma iterate (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : P.IsPath) (hp : C.length ≤ P.length+1)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) (hs' : s ≤ k-S.card) (hl : s < k) :
    (s+2)*(k-s) ≤ C.length := by
  have step : ∀ n : ℕ, n < k → (S.card+1)*(n+1) ≤ P.length+1 → (n+2)*(k-n) ≤ C.length := by
    intro n hn hh
    obtain ⟨x,y,Q,hq,hql,ho⟩ := blank h hh
    have hout : ∀ v ∈ Q.support, v ∉ C.support :=
      fun _ hv hw => (ho _ hv).2 ((hs _).mpr ⟨(ho _ hv).1,hw⟩)
    have hb := op3440_external_path_circumference G k hk hG C hC hmax Q hq hout (by omega)
    rwa [hql] at hb
  induction s with
  | zero =>
    apply step 0 hl
    have := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hmax
    simp only [zero_add,mul_one]
    omega
  | succ s ih =>
    apply step (s+1) hl
    rw [mul_comm]
    apply le_trans _ ((ih (by omega) (by omega)).trans hp)
    exact Nat.mul_le_mul (by omega) (by omega)

lemma union_count (h : P.IsPath) (hC : C.IsCycle)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) :
    P.length+1+C.length ≤ Fintype.card V + S.card := by
  have he : P.support.toFinset ∩ C.dropLast.support.toFinset = S := by
    ext v
    simp [hs,mem_dl hC]
  have hh := card_union_add_card_inter P.support.toFinset C.dropLast.support.toFinset
  have hl := card_le_univ (P.support.toFinset ∪ C.dropLast.support.toFinset)
  rw [he,List.toFinset_card_of_nodup h.support_nodup,
    List.toFinset_card_of_nodup hC.isPath_dropLast.support_nodup,length_support,length_support,
    length_dropLast_add_one hC.not_nil] at hh
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c x y z : V}
  {P : G.Walk a b} {C : G.Walk c c} {k : ℕ} {S : Finset V}

def Detour (P : G.Walk a b) : Prop :=
  P.IsPath ∧ ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length

lemma Detour.rev (h : Detour P) : Detour P.reverse :=
  ⟨h.1.reverse,fun x y q hq => (h.2 x y q hq).trans_eq P.length_reverse.symm⟩

def ClosedAt (P : G.Walk a b) (u : V) := ∀ v, G.Adj u v → v ∈ P.support

lemma Detour.closed (h : Detour P) : ClosedAt P a := by
  intro v hv
  by_contra hn
  have h' := h.2 _ _ _ ((cons_isPath_iff hv.symm P).mpr ⟨h.1,hn⟩)
  rw [length_cons] at h'
  omega

lemma turned {p : G.Walk a x} {q : G.Walk y b} {e : G.Adj x y}
    (h : Detour (p.append (cons e q))) (ha : G.Adj a y) :
    ClosedAt (p.append (cons e q)) x := by
  have hd : p.support.Disjoint q.support := by
    intro v hv hw
    have hn : v ≠ x := fun he =>
      ((cons_isPath_iff e q).mp h.1.of_append_right).2 (he ▸ hw)
    exact h.1.ne_of_mem_support_of_append hn hv (List.mem_cons_of_mem _ hw) rfl
  have hq : (cons ha q).IsPath :=
    (cons_isPath_iff ..).mpr ⟨((cons_isPath_iff e q).mp h.1.of_append_right).1,hd p.start_mem_support⟩
  have ht : (p.reverse.append (cons ha q)).IsPath := by
    apply join h.1.of_append_left.reverse hq
    intro v hv hw
    rw [support_reverse,List.mem_reverse] at hv
    exact (List.mem_cons.mp hw).resolve_right (hd hv)
  have hh : Detour (p.reverse.append (cons ha q)) :=
    ⟨ht,fun _ _ _ h' => (h.2 _ _ _ h').trans_eq (by simp)⟩
  intro v hv
  have h0 := hh.closed _ hv
  rw [mem_support_append_iff,support_reverse,List.mem_reverse,support_cons,List.mem_cons] at h0
  rw [mem_support_append_iff,support_cons,List.mem_cons]
  rcases h0 with h0|rfl|h0
  · exact .inl h0
  · exact .inl p.start_mem_support
  · exact .inr (.inr h0)

def Thin (C : G.Walk c c) :=
  ∀ x, x ∉ C.support → ∀ y, y ∉ C.support → ∀ z, z ∉ C.support →
    G.Adj x y → G.Adj x z → y = z

lemma thin_of_short (hk : 3 ≤ k) (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (hc : C.length < 4*(k-2)) : Thin C := by
  intro x hx y hy z hz hxy hxz
  by_contra hn
  have hq : (cons hxy.symm hxz.toWalk).IsPath := by
    apply (cons_isPath_iff ..).mpr
    simp [hn,hxy.ne.symm,hxz.ne]
  have := op3440_external_path_circumference G k (by omega) hG C hC hmax _ hq
    (by intro v hv; simp at hv; rcases hv with rfl|rfl|rfl <;> assumption)
    (by simp; omega)
  simp at this
  omega

lemma out_of_full (h : P.IsPath) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hl : 3*S.card ≤ P.length) (h3 : ¬ ∃ (x y : V) (Q : G.Walk x y),
      Q.IsPath ∧ Q.length = 2 ∧ ∀ v ∈ Q.support, v ∉ C.support) :
    a ∉ C.support := by
  intro ha
  have has := (hs _).mpr ⟨P.start_mem_support,ha⟩
  have hc := card_erase_add_one has
  have hlen : 0 < P.length := by omega
  have hnil : ¬ P.Nil := by
    intro hn
    cases hn
    simp at hlen
  have he := length_tail_add_one hnil
  obtain ⟨x,y,Q,hq,hq',ht⟩ := blank (S := S.erase a) (s := 2) h.tail (by omega)
  refine h3 ⟨x,y,Q,hq,hq',?_⟩
  intro v hv hvc
  obtain ⟨hvt,hve⟩ := ht v hv
  rw [support_tail_of_not_nil _ hnil] at hvt
  exact hve (mem_erase.mpr ⟨fun e => no_tail h (e ▸ hvt),(hs _).mpr
    ⟨List.mem_of_mem_tail hvt,hvc⟩⟩)

lemma end_adj (hG : simple_graph_is_k_connected G k)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) (hc : Thin C) (ha : a ∉ C.support) :
    ∀ x ∈ S, G.Adj a x := by
  classical
  intro x hx
  by_contra hn
  let D := univ.filter (G.Adj a)
  have hD : k ≤ D.card := Linear.min_deg hG a
  let E := D.filter (fun v => v ∉ C.support)
  have hE : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,hyc⟩ := mem_filter.mp hy
    obtain ⟨hz,hzc⟩ := mem_filter.mp hz
    exact hc _ ha _ hyc _ hzc (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have hsub : D ⊆ S.erase x ∪ E := by
    intro v hv
    by_cases hvc : v ∈ C.support
    · have he := (mem_filter.mp hv).2
      exact mem_union_left _ (mem_erase.mpr ⟨fun e => hn (e ▸ he),
        (hs _).mpr ⟨h.closed _ he,hvc⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,hvc⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := card_erase_add_one hx
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c x y z : V}
  {P : G.Walk a b} {C : G.Walk c c} {k : ℕ} {S : Finset V}

lemma closed_outside (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hc : Thin C) (ha : ∀ x ∈ S, G.Adj a x) (hb : ∀ x ∈ S, G.Adj b x)
    (hx : x ∈ P.support) (hn : x ∉ C.support) : ClosedAt P x := by
  by_cases h1 : x = a
  · subst x
    exact h.closed
  by_cases h2 : x = b
  · subst x
    exact fun v hv => by simpa using h.rev.closed v hv
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hx
  obtain ⟨y,e,q,rfl⟩ := exists_eq_cons_of_ne h2 r
  have hy : y ∈ (l.append (cons e q)).support :=
    support_subset_support_append_right _ _ (List.mem_cons_of_mem _ q.start_mem_support)
  by_cases hyc : y ∈ C.support
  · exact turned h (ha y ((hs _).mpr ⟨hy,hyc⟩))
  obtain ⟨z,f,p,he⟩ := exists_eq_cons_of_ne h1 l.reverse
  have hzl : z ∈ l.support := by
    have hz : z ∈ l.reverse.support := by rw [he]; exact List.mem_cons_of_mem _ p.start_mem_support
    simpa using hz
  have hne := h.1.ne_of_mem_support_of_append e.ne.symm hzl
    (List.mem_cons_of_mem _ q.start_mem_support)
  have hzc : z ∈ C.support := by
    by_contra hzc
    exact hne (hc _ hn _ hzc _ hyc f e)
  have h' := h.rev
  rw [reverse_append,he] at h'
  have hh := turned h' (hb z ((hs _).mpr ⟨support_subset_support_append_left _ _ hzl,hzc⟩))
  rw [← he,← reverse_append] at hh
  exact fun v hv => by simpa only [support_reverse,List.mem_reverse] using hh v hv

lemma leaves (hG : simple_graph_is_k_connected G k) (ht : S.card < k)
    (hx : x ∈ P.support) (hxs : x ∉ S) (hy : y ∉ P.support) (hys : y ∉ S) :
    ∃ v ∈ P.support, v ∉ S ∧ ¬ ClosedAt P v := by
  obtain ⟨q,hq⟩ := within_cut hG ht x hxs y hys
  have hf : ∀ (u v : V) (r : G.Walk u v), (∀ z ∈ r.support, z ∉ S) →
      u ∈ P.support → v ∉ P.support → ∃ v ∈ P.support, v ∉ S ∧ ¬ ClosedAt P v := by
    intro u v r
    induction r with
    | nil => exact fun _ h hn => (hn h).elim
    | @cons u v w e r ih =>
      intro h hu hw
      by_cases hv : v ∈ P.support
      · exact ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')) hv hw
      exact ⟨u,hu,h _ (List.mem_cons_self ..),fun h => hv (h _ e)⟩
  exact hf _ _ q hq hx hy

lemma detour_strict (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) : C.length ≤ P.length := by
  have h1 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hmax
  have h2 := op3440_longest_cycle_length_le_longest_path_length_add_one G P h.2 C hC
  have hex : ∃ x ∈ P.support, x ∉ C.support := by
    by_contra! hn
    have hsub : P.support.toFinset ⊆ S := by
      intro v hv
      have hv := List.mem_toFinset.mp hv
      exact (hs v).mpr ⟨hv,hn v hv⟩
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup h.1.support_nodup,length_support] at this
    omega
  obtain ⟨x,hx,hxc⟩ := hex
  obtain ⟨v,hv,_,hn⟩ := leaves (P := C) (S := ∅) hG (by simp; omega) C.start_mem_support
    (notMem_empty _) hxc (notMem_empty _)
  unfold ClosedAt at hn
  push Not at hn
  obtain ⟨w,e,hw⟩ := hn
  let R := C.rotate v hv
  have hr : R.IsCycle := hC.rotate hv
  have hw' : w ∉ R.dropLast.support := fun h =>
    hw ((mem_support_rotate_iff _ _ _).mp ((mem_dl hr _).mp h))
  have hq := h.2 _ _ _ ((cons_isPath_iff e.symm R.dropLast).mpr ⟨hr.isPath_dropLast,hw'⟩)
  rw [length_cons,length_dropLast_add_one hr.not_nil] at hq
  exact (length_rotate C v hv).symm.le.trans hq

lemma four_factor (hk : 3 ≤ k) (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) : 4*(k-2) ≤ C.length := by
  have hc := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hmax
  have hp := detour_strict (by omega) hG hC hmax h hs ht
  have h1 := iterate (s := 1) (by omega) hG hC hmax h.1 (by omega) hs ht (by omega) (by omega)
  by_contra! hn
  have ht' := thin_of_short hk hG hC hmax hn
  have h3 : ¬ ∃ (x y : V) (Q : G.Walk x y), Q.IsPath ∧ Q.length = 2 ∧
      ∀ v ∈ Q.support, v ∉ C.support := by
    rintro ⟨x,y,Q,hq,hl,ho⟩
    have h0 := op3440_external_path_circumference G k (by omega) hG C hC hmax Q hq ho (by omega)
    rw [hl] at h0
    omega
  have hr : ∀ v, v ∈ S ↔ v ∈ P.reverse.support ∧ v ∈ C.support := by simpa using hs
  have ha := out_of_full h.1 hs (by omega) h3
  have hb := out_of_full h.rev.1 hr (by rw [length_reverse]; omega) h3
  have he : ∃ y ∈ C.support, y ∉ P.support := by
    by_contra! hh
    have hsub : C.dropLast.support.toFinset ⊆ S := by
      intro v hv
      have hv := (mem_dl hC v).mp (List.mem_toFinset.mp hv)
      exact (hs v).mpr ⟨hh _ hv,hv⟩
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup hC.isPath_dropLast.support_nodup,length_support,
      length_dropLast_add_one hC.not_nil] at this
    omega
  obtain ⟨y,hy,hyp⟩ := he
  obtain ⟨x,hx,hxs,hx'⟩ := leaves hG ht P.start_mem_support (fun h => ha ((hs _).mp h).2)
    hyp (fun h => hyp ((hs _).mp h).1)
  exact hx' (closed_outside h hs ht' (end_adj hG h hs ht ht' ha) (end_adj hG h.rev hr ht ht' hb)
    hx (fun h => hxs ((hs _).mpr ⟨hx,h⟩)))
end OP3440.Fans

theorem op3440_mixed_intersection_order {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (s : ℕ) (hs : 1 ≤ s) (hl : s < k)
    (ht : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard ≤ k-s) :
    (s+2)*(k-s) ≤ C.length ∧ (2*s+3)*(k-s)+1 ≤ Fintype.card V := by
  classical
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hS]
  rw [heq] at ht
  have hp := op3440_longest_cycle_length_le_longest_path_length_add_one G P hPmax C hC
  have hp0 := OP3440.Fans.detour_strict (P := P) hk hG hC hCmax ⟨hP,hPmax⟩ hS (by omega)
  have hh := OP3440.Fans.iterate hk hG hC hCmax hP hp hS (by omega) (by omega) hl
  have h0 := OP3440.Fans.union_count hP hC hS
  exact ⟨hh,by nlinarith only [hh,h0,hp0,ht]⟩
