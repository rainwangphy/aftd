import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op3440_exterior_tree_budget

Topic: graphs   Node: e7984c60f6f5

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Count cycle edges in a connected region outside a longest path by averaging cuts of a spanning forest.

Let P be a simple path longest for its ends. Let c bound all cycle lengths and be at most one plus the length of P. Each of at least two marks Y on P has two chosen neighbors outside P, possibly equal. Take a subgraph T on the vertex type with no edge touching P and with all chosen neighbors mutually reachable. For each of a finite set E of bridges of T, each end can reach a chosen neighbor in T after deletion of that edge. Then |E|+2|Y| ≤ c.
-/

set_option maxHeartbeats 3000000

open SimpleGraph SimpleGraph.Walk Finset OP3440.Forest in
theorem op3440_exterior_tree_budget {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (P : G.Walk u v) (hp : P.IsPath)
    (hmax : ∀ Q : G.Walk u v, Q.IsPath → Q.length ≤ P.length)
    (c : ℕ) (hcap : c ≤ P.length + 1)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ c)
    (Y : Finset V) (hY : ∀ x ∈ Y, x ∈ P.support) (hcard : 2 ≤ Y.card)
    (T : SimpleGraph V) (ht : T ≤ G) (ho : ∀ a b, T.Adj a b → a ∉ P.support)
    (A B : V → V)
    (hA : ∀ x ∈ Y, ∀ a, a = A x ∨ a = B x → G.Adj x a ∧ a ∉ P.support)
    (hR : ∀ x ∈ Y, ∀ y ∈ Y, ∀ a b, (a = A x ∨ a = B x) → (b = A y ∨ b = B y) → T.Reachable a b)
    (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ∃ a b, e = s(a,b) ∧ T.IsBridge e ∧
      (∀ z, z = a ∨ z = b → ∃ x ∈ Y, ∃ w, (w = A x ∨ w = B x) ∧ (T.deleteEdges {e}).Reachable z w)) :
    E.card + 2 * Y.card ≤ c := by
  classical
  have label (e : Sym2 V) : ∃ L : V → Bool, e ∈ E →
      (∀ b, ∃ x ∈ Y, L (A x) = b ∨ L (B x) = b) ∧
      ∀ a b, (T.deleteEdges {e}).Reachable a b → L a = L b := by
    by_cases he : e ∈ E
    swap
    · exact ⟨fun _ => true,fun h => (he h).elim⟩
    obtain ⟨a,b,rfl,hbr,hw⟩ := hE e he
    let U := T.deleteEdges {s(a,b)}
    let L (v : V) := decide (U.Reachable a v)
    have eq (u v : V) (h : U.Reachable u v) : L u = L v := by
      have hh : U.Reachable a u ↔ U.Reachable a v :=
        ⟨fun ha => ha.trans h,fun ha => ha.trans h.symm⟩
      simp only [L,hh]
    refine ⟨L,fun _ => ⟨?_,eq⟩⟩
    have hit (z : V) (h : z = a ∨ z = b) : ∃ x ∈ Y, L (A x) = L z ∨ L (B x) = L z := by
      obtain ⟨x,hx,w,h1,h2⟩ := hw z h
      refine ⟨x,hx,?_⟩
      rcases h1 with rfl|rfl
      · exact .inl (eq _ _ h2).symm
      exact .inr (eq _ _ h2).symm
    rintro (_|_)
    · have hh : ¬ U.Reachable a b := isBridge_iff.mp hbr
      simpa only [show L b = false by simp [L,hh]] using hit b (.inr rfl)
    · simpa only [show L a = true by simp [L]] using hit a (.inl rfl)
  choose L hL using label
  apply op3440_binary_cut_budget P hp hmax c hcap hm Y hY hcard E
    (fun e x => L e (A x)) (fun e x => L e (B x)) (fun e he => (hL e he).1)
  intro a ha b hb x hx y hy hxy
  obtain ⟨d,hd,hd'⟩ : ∃ d, (d = A x ∨ d = B x) ∧ ∀ e, a e x = L e d := by
    rcases ha with rfl|rfl
    · exact ⟨_,.inl rfl,fun _ => rfl⟩
    exact ⟨_,.inr rfl,fun _ => rfl⟩
  obtain ⟨r,hr,hr'⟩ : ∃ r, (r = A y ∨ r = B y) ∧ ∀ e, b e y = L e r := by
    rcases hb with rfl|rfl
    · exact ⟨_,.inl rfl,fun _ => rfl⟩
    exact ⟨_,.inr rfl,fun _ => rfl⟩
  obtain ⟨Q,hQ⟩ := (hR x hx y hy d r hd hr).exists_isPath
  have hl : OP3440.Forest.cross a b E x y ≤ Q.length := by
    have sub : (E.filter fun e => a e x ≠ b e y) ⊆ Q.edges.toFinset := by
      intro e he
      obtain ⟨he,hn⟩ := mem_filter.mp he
      rw [List.mem_toFinset]
      by_contra h
      apply hn
      rw [hd',hr']
      apply (hL e he).2
      obtain ⟨m,n⟩ := e
      exact reachable_deleteEdges_iff_exists_walk.mpr ⟨Q,h⟩
    have he := (card_le_card sub).trans (List.toFinset_card_le _)
    have hh : OP3440.Forest.cross a b E x y = (E.filter fun e => a e x ≠ b e y).card := by
      unfold OP3440.Forest.cross OP3440.Forest.bit
      trans ∑ e ∈ E, if a e x ≠ b e y then 1 else 0
      · apply sum_congr rfl
        intro e _
        by_cases h : a e x = b e y <;> simp [h]
      · rw [sum_boole,Nat.cast_id]
    rw [hh]
    simpa using he
  obtain ⟨hxd,hd0⟩ := hA x hx d hd
  obtain ⟨hyr,hr0⟩ := hA y hy r hr
  have hout : ∀ z ∈ (Q.mapLe ht).support, z ∉ P.support := by
    rw [support_mapLe_eq_support]
    intro z hz
    rcases mem_support_iff_exists_mem_edges.mp hz with rfl|⟨e,he,hz'⟩
    · exact hr0
    obtain ⟨i,j⟩ := e
    have hij : T.Adj i j := Q.edges_subset_edgeSet he
    rcases Sym2.mem_iff.mp hz' with rfl|rfl
    · exact ho _ _ hij
    exact ho _ _ hij.symm
  have h1 : (cons hxd (Q.mapLe ht)).IsPath := (cons_isPath_iff _ _).mpr (show (Q.mapLe ht).IsPath ∧ x ∉ (Q.mapLe ht).support from
    ⟨by simpa only [isPath_def,support_mapLe_eq_support] using hQ.support_nodup,fun h => hout x h (hY _ hx)⟩)
  have h2 : (cons hyr (cons hxd (Q.mapLe ht)).reverse).IsPath := by
    apply (cons_isPath_iff _ _).mpr
    refine ⟨h1.reverse,?_⟩
    rw [support_reverse,List.mem_reverse,support_cons,List.mem_cons]
    exact fun h => h.elim (Ne.symm hxy) (fun h => hout y h (hY _ hy))
  refine ⟨_,h2.reverse,by simp only [length_reverse,length_cons,length_mapLe]; omega,?_⟩
  intro z hz hz'
  simp only [support_reverse,List.mem_reverse,support_cons,List.mem_cons] at hz
  exact Or.symm (hz.imp_right (fun h => h.resolve_right (fun h => hout z h hz')))
