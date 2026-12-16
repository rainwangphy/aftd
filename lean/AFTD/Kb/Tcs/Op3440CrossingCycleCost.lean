import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ZonePairBlocker

/-!
# op3440_crossing_cycle_cost

Topic: graphs   Node: ed5f23decea1

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Complementary arc version of OP3440.Rect.turn for two disjoint exterior paths.

Let c bound the lengths of simple cycles. Four vertices x,y,z,w occur in that order on a simple path P. Take vertex-disjoint simple paths L from x to z and M from y to w, each meeting P only at its own endpoints. Then the lengths of L and M plus the two path distances xy and zw sum to at most c.
-/

open SimpleGraph.Walk OP3440

open SimpleGraph OP3440.Rect in
theorem op3440_crossing_cycle_cost {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b x y z w : V} (P : G.Walk a b) (h : P.IsPath)
    (c : ℕ) (hc : ∀ i, ∀ C : G.Walk i i, C.IsCycle → C.length ≤ c)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hz : z ∈ P.support) (hw : w ∈ P.support)
    (hxy : pos P x < pos P y) (hyz : pos P y < pos P z) (hzw : pos P z < pos P w)
    {L : G.Walk x z} {M : G.Walk y w}
    (hL : Shortcut P L) (hM : Shortcut P M) (hd : L.support.Disjoint M.support) :
    L.length + M.length + (pos P y - pos P x) + (pos P w - pos P z) ≤ c := by
  
  obtain ⟨l,hl,hl',hlv⟩ := slice h hx hy hxy.le
  obtain ⟨r,hr,hr',hrv⟩ := slice h hz hw hzw.le
  have ha : (l.append M).IsPath := by
    apply join hl hM.1
    intro v hv hv'
    obtain ⟨hp,-,hle⟩ := hlv v hv
    rcases hM.2 v hv' hp with he|rfl
    · exact he
    · omega
  have hb : (r.reverse.append L.reverse).IsPath := by
    apply join hr.reverse hL.1.reverse
    intro v hv hv'
    rw [support_reverse,List.mem_reverse] at hv hv'
    obtain ⟨hp,hge,-⟩ := hrv v hv
    rcases hL.2 v hv' hp with rfl|he
    · omega
    · exact he
  have dis : (l.append M).support.tail.Disjoint (r.reverse.append L.reverse).support.tail := by
    intro v hv hw'
    have h1 := List.mem_of_mem_tail hv
    have h2 := List.mem_of_mem_tail hw'
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at h1 h2
    rcases h1 with hi|hi <;> rcases h2 with hj|hj
    · have := (hlv _ hi).2.2
      have := (hrv _ hj).2.1
      omega
    · obtain ⟨hp,-,hle⟩ := hlv v hi
      rcases hL.2 v hj hp with e|rfl
      · have hn := ha.support_nodup
        rw [← (l.append M).cons_tail_support,List.nodup_cons] at hn
        exact hn.1 (e ▸ hv)
      · omega
    · obtain ⟨hp,hge,-⟩ := hrv v hj
      rcases hM.2 v hi hp with rfl|e
      · omega
      · have hn := hb.support_nodup
        rw [← (r.reverse.append L.reverse).cons_tail_support,List.nodup_cons] at hn
        exact hn.1 (e ▸ hw')
    · exact hd hj hi
  have hp : 0 < M.length := by
    have hne : y ≠ w := by intro he; subst w; omega
    exact Nat.pos_of_ne_zero (fun e => hne (eq_of_length_eq_zero e))
  have ht := hc _ _ (ha.isCycle_append hb dis (.inl (by rw [length_append]; omega)))
  simp only [length_append,length_reverse] at ht
  omega
