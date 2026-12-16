import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440EqualTourContacts
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op3440_exact_track_charge

Topic: graphs   Node: 5b2ed04bbb53

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Clean links between tracks of complementary tours for op3440_detour_cummerbund_common_vertices.

In a simple path P take distinct sites x and y. The open cyclic interval from x to y is the private body of a track, split into two free tails exactly when x occurs after y. Its charge is the forward length, with c minus the length of P added to the two tail lengths when split. If the last vertex is adjacent to the first, the interval is also realized by a single path using the closing edge when needed, now priced with the length of P plus one.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Cord
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v w x y z : W}
    {P : G.Walk u v} {R : G.Walk x w} {C : G.Walk w w} {Y : Finset W} {j : W → W}
    {p c : ℕ}

lemma exact_slice (hp : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (he : pos P x ≤ pos P y) :
    ∃ q : G.Walk x y, q.IsPath ∧ pos P x + q.length = pos P y ∧
      ∀ z, z ∈ q.support ↔ z ∈ P.support ∧ pos P x ≤ pos P z ∧ pos P z ≤ pos P y := by
  obtain ⟨l,m,r,rfl⟩ := ordered hp hx hy he
  refine ⟨m,hp.of_append_left.of_append_right,pos_middle hp,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨f,g,rfl⟩ := mem_support_iff_exists_append.mp hz
    refine ⟨support_subset_support_append_left _ _
      (support_subset_support_append_right _ _ hz),?_⟩
    rw [append_assoc] at hp ⊢
    have h1 := pos_middle hp
    rw [← append_assoc (l.append f)] at hp ⊢ h1
    have h2 := pos_middle hp
    omega
  rintro ⟨hz,ha,hb⟩
  have h1 := pos_prefix (l.append m) r hp.of_append_left
  have h2 := pos_prefix l (m.append r) hp.of_append_left.of_append_left
  rw [append_assoc] at h2
  have hh := ((l.append m).append r).getVert_support_idxOf hz
  unfold pos at ha hb h1 h2
  rw [getVert_append',if_pos (hb.trans_eq h1),getVert_append,if_neg (not_lt.mpr (h2.symm.trans_le ha))] at hh
  exact hh ▸ m.getVert_mem_support _

lemma straight (hp : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (hl : pos P x < pos P y) (p c : ℕ) (b : Prop) :
    Thread G p c x y (strip P x y) b (due P c x y) := by
  obtain ⟨q,hq,h1,h2⟩ := exact_slice hp hx hy hl.le
  refine .inl ⟨q,hq,?_,by rw [due,if_neg hl.not_ge]; omega⟩
  ext z
  simp only [runSet,strip,Set.mem_setOf_eq,h2]
  by_cases hz : z ∈ P.support
  swap
  · simp [hz]
  have ezx : z = x ↔ pos P z = pos P x := ⟨fun e => congrArg _ e,idx hz hx⟩
  have ezy : z = y ↔ pos P z = pos P y := ⟨fun e => congrArg _ e,idx hz hy⟩
  simp only [ne_eq,ezx,ezy]
  simp only [hz,true_and]
  have := pos_lt P hy
  unfold span
  split_ifs <;> omega

lemma closing (hp : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (hl : pos P y < pos P x) :
    ∃ (l : G.Walk x v) (q : G.Walk u y),
      l.IsPath ∧ q.IsPath ∧ l.support.Disjoint q.support ∧
      tails l q.reverse = strip P x y ∧
      (l.length : ℤ) + q.length = (P.length : ℤ) + pos P y - pos P x := by
  obtain ⟨l,hl',hl1,hl2⟩ := exact_slice hp hx P.end_mem_support
    (by rw [pos_last hp]; have := pos_lt _ hx; omega)
  obtain ⟨q,hq,hq1,hq2⟩ := exact_slice hp P.start_mem_support hy (by rw [pos_first]; omega)
  refine ⟨l,q,hl',hq,?_,?_,?_⟩
  · intro z h h'
    have := ((hl2 _).mp h).2.1
    have := ((hq2 _).mp h').2.2
    omega
  · ext z
    simp only [tails,strip,Set.mem_setOf_eq,support_reverse,List.mem_reverse,hl2,hq2,
      pos_first,pos_last hp]
    by_cases hz : z ∈ P.support
    swap
    · simp [hz]
    have ezx : z = x ↔ pos P z = pos P x := ⟨fun e => congrArg _ e,idx hz hx⟩
    have ezy : z = y ↔ pos P z = pos P y := ⟨fun e => congrArg _ e,idx hz hy⟩
    simp only [ne_eq,ezx,ezy]
    simp only [hz,true_and]
    have := pos_lt P hz
    have := pos_lt P hx
    unfold span
    split_ifs <;> omega
  rw [pos_last hp] at hl1
  rw [pos_first] at hq1
  omega

lemma red_step (hp : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (hne : x ≠ y) (c : ℕ) :
    Thread G P.length c x y (strip P x y) (backwards P x y) (due P c x y) := by
  rcases (show pos P x ≠ pos P y from fun e => hne (idx hx hy e)).lt_or_gt with h|h
  · exact straight hp hx hy h _ _ _
  obtain ⟨l,q,hl,hq,hd,ht,hm⟩ := closing hp hx hy h
  exact .inr ⟨h.le,_,_,l,q.reverse,hl,hq.reverse,by simpa using hd,ht,
    by rw [length_reverse,due,if_pos h.le]; omega⟩

lemma blue_step (hp : P.IsPath) (adj : G.Adj v u) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (hne : x ≠ y) (p : ℕ) :
    Thread G p (P.length+1) x y (strip P x y) False (due P (P.length+1) x y) := by
  rcases (show pos P x ≠ pos P y from fun e => hne (idx hx hy e)).lt_or_gt with h|h
  · exact straight hp hx hy h _ _ _
  obtain ⟨l,q,hl,hq,hd,ht,hm⟩ := closing hp hx hy h
  have hq' : (cons adj q).IsPath :=
    (cons_isPath_iff _ _).mpr ⟨hq,hd l.end_mem_support⟩
  have path : (l.append (cons adj q)).IsPath := by
    apply OP3440.join hl hq'
    intro z hz hz'
    rcases List.mem_cons.mp hz' with hh|hh
    · exact hh
    exact (hd hz hh).elim
  refine .inl ⟨_,path,?_,by rw [length_append,length_cons,due,if_pos h.le]; omega⟩
  rw [← ht]
  ext z
  have ge (hv : z = v) : z ∈ l.support := hv.symm ▸ l.end_mem_support
  have le (hx : z = x) : z ∈ l.support := hx.symm ▸ l.start_mem_support
  have re (hy : z = y) : z ∈ q.support := hy.symm ▸ q.end_mem_support
  have no : z ∈ l.support → z ∈ q.support → False := fun h1 h2 => hd h1 h2
  simp only [tails,runSet,Set.mem_setOf_eq,support_reverse,List.mem_reverse,mem_support_append_iff,
    support_cons,List.mem_cons]
  tauto

end OP3440.Cord

open SimpleGraph OP3440.Cord OP3440.Cover OP3440.Net in
theorem op3440_exact_track_charge {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {u v x y : W} (P : G.Walk u v) (hp : P.IsPath)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hne : x ≠ y) (c : ℕ) :
    Thread G P.length c x y (strip P x y) (backwards P x y) (due P c x y) ∧
    (G.Adj v u → Thread G c (P.length+1) x y (strip P x y) False (due P (P.length+1) x y)) := by
  exact ⟨red_step hp hx hy hne _,fun h => blue_step hp h hx hy hne _⟩
