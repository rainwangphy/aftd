import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphAdjInlInr
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphNotAdjSameSide
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphTwoGirthEqSix
import AFTD.Kb.Tcs.C

/-!
# lu_edge_six_cycle_count_dimension_two

Topic: graphs   Node: b47d122caebb

Provenance: original. Related work: OP-3535, a question raised here on the count of girth cycles through an edge of D(k,q) (https://doi.org/10.3390/axioms15080626, Problem 1, asks for the edge-girth-regular parameter; the paper does not pose this uniform form). This is the smallest case k = 2 (n = 3, length 6) as an exact count in every characteristic; the count is elementary (triangles of the affine plane without vertical lines through a flag) and is not claimed as new.

For every finite field F in any universe (`F : Type*`, `[Field F] [Finite F]`), with q = Nat.card F, and every ordered pair of adjacent vertices x, y of the graph `lazebnik_ustimenko_lambda_graph F 2` (the model Lambda_{2,F} of D(2,q)), the number `simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F 2) x y 6` of cycles of length 6 from x to x whose second vertex is y equals (q - 1)^2 * (q - 2), with truncated natural-number subtraction (so it is 0 when q = 2). No hypothesis on the characteristic.
-/

namespace In1904
open SimpleGraph

theorem nodup6 {α : Type*} {a b c d e f : α} :
    [a, b, c, d, e, f].Nodup ↔ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
      (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ne_eq]

theorem chain_isCycle {V : Type*} (G : SimpleGraph V) {a b c d e f : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f)
    (hfa : G.Adj f a) (hnd : [a, b, c, d, e, f].Nodup) :
    (Walk.cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  constructor
  · rw [SimpleGraph.Walk.isPath_def]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or, Sym2.eq_iff]
    grind

theorem chain_nodup {V : Type*} (G : SimpleGraph V) {a b c d e f : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f)
    (hfa : G.Adj f a)
    (hc : (Walk.cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))).IsCycle) :
    [b, c, d, e, f, a].Nodup := by
  have := hc.support_nodup
  simpa only [Walk.support_cons, Walk.support_nil, List.tail_cons] using this

theorem uncons {V : Type*} (G : SimpleGraph V) {u v : V} (w : G.Walk u v) {n : ℕ} (hl : w.length = n + 1) :
    ∃ z, ∃ (h : G.Adj u z) (p : G.Walk z v), w = .cons h p ∧ p.length = n := by
  cases w with
  | nil => simp at hl
  | cons h p => exact ⟨_, h, p, rfl, by simpa using hl⟩

theorem walk_six {V : Type*} (G : SimpleGraph V) {a : V} (w : G.Walk a a) (hl : w.length = 6) :
    ∃ b c d e f, ∃ (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
      (hef : G.Adj e f) (hfa : G.Adj f a),
      w = Walk.cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil))))) := by
  obtain ⟨b, hab, p1, rfl, h1⟩ := uncons G w hl
  obtain ⟨c, hbc, p2, rfl, h2⟩ := uncons G p1 h1
  obtain ⟨d, hcd, p3, rfl, h3⟩ := uncons G p2 h2
  obtain ⟨e, hde, p4, rfl, h4⟩ := uncons G p3 h3
  obtain ⟨f, hef, p5, rfl, h5⟩ := uncons G p4 h4
  obtain ⟨g', hfg, p6, rfl, h6⟩ := uncons G p5 h5
  cases p6 with
  | nil => exact ⟨b, c, d, e, f, hab, hbc, hcd, hde, hef, hfg, rfl⟩
  | cons h p => simp at h6

theorem bool3 : ∀ a b c : Bool, a ≠ b → c ≠ b → a = c := by decide

theorem six_cycles_count {V : Type*} {F : Type*} [Fintype F] [DecidableEq F] (G : SimpleGraph V)
    (φ : V → F) (col : V → Bool) (nb : V → F → V)
    (hcol : ∀ a b, G.Adj a b → col a ≠ col b)
    (hnb : ∀ v t, G.Adj v (nb v t) ∧ φ (nb v t) = t)
    (hno : ∀ u u' w, u ≠ u' → G.Adj u w → G.Adj u' w → φ u ≠ φ u')
    (hcm : ∀ u u', col u = col u' → φ u ≠ φ u' → ∃ w, G.Adj u w ∧ G.Adj u' w)
    (hc4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b = d)
    (x y : V) (hxy : G.Adj x y) :
    simple_graph_cycles_starting_with_edge G x y 6
      = (Fintype.card F - 1) ^ 2 * (Fintype.card F - 2) := by
  classical
  have huniq : ∀ v w, G.Adj v w → w = nb v (φ w) := by
    intro v w hvw
    by_contra hne
    exact hno w (nb v (φ w)) v hne hvw.symm (hnb v (φ w)).1.symm (hnb v (φ w)).2.symm
  unfold simple_graph_cycles_starting_with_edge
  let T : Finset ((Σ _ : F, F) × F) :=
    ((Finset.univ.erase (φ x)).sigma (fun t1 => (Finset.univ.erase (φ x)).erase t1)) ×ˢ
      (Finset.univ.erase (φ y))
  have hmem : ∀ t1 t3 t2 : F, ((⟨t1, t3⟩ : Σ _ : F, F), t2) ∈ T ↔
      t1 ≠ φ x ∧ t3 ≠ t1 ∧ t3 ≠ φ x ∧ t2 ≠ φ y := by
    intro t1 t3 t2
    simp only [T, Finset.mem_product, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hTcard : T.card = (Fintype.card F - 1) ^ 2 * (Fintype.card F - 2) := by
    simp only [T]
    rw [Finset.card_product, Finset.card_sigma]
    have : ∀ t1 ∈ Finset.univ.erase (φ x),
        ((Finset.univ.erase (φ x)).erase t1).card = Fintype.card F - 2 := by
      intro t1 ht1
      rw [Finset.card_erase_of_mem ht1, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, smul_eq_mul]
    ring
  rw [← hTcard, ← Set.ncard_coe_finset T]
  show Nat.card ↥{w : G.Walk x x | w.IsCycle ∧ w.length = 6 ∧ w.snd = y} = _
  rw [Nat.card_coe_set_eq]
  refine Set.ncard_congr
    (fun w _ => ((⟨φ (w.getVert 2), φ (w.getVert 4)⟩ : Σ _ : F, F), φ (w.getVert 5))) ?_ ?_ ?_
  · rintro w ⟨hc, hl, hs⟩
    obtain ⟨b, c, d, e, f, hab, hbc, hcd, hde, hef, hfa, rfl⟩ := walk_six G w hl
    have hy : b = y := hs
    subst hy
    have hnd := (nodup6.1 (chain_nodup G hab hbc hcd hde hef hfa hc))
    obtain ⟨⟨hbc', hbd, hbe, hbf, hba⟩, ⟨hcd', hce, hcf, hca⟩, ⟨hde', hdf, hda⟩, ⟨hef', hea⟩, hfa'⟩ := hnd
    show ((⟨φ c, φ e⟩ : Σ _ : F, F), φ f) ∈ (T : Set _)
    rw [Finset.mem_coe, hmem]
    exact ⟨hno c x b hca hbc.symm hab, hno e c d (Ne.symm hce) hde.symm hcd,
      hno e x f hea hef hfa.symm, hno f b x (Ne.symm hbf) hfa hab.symm⟩
  · rintro w w' ⟨hc, hl, hs⟩ ⟨hc', hl', hs'⟩ heq
    obtain ⟨b, c, d, e, f, hab, hbc, hcd, hde, hef, hfa, rfl⟩ := walk_six G w hl
    obtain ⟨b', c', d', e', f', hab', hbc', hcd', hde', hef', hfa', rfl⟩ := walk_six G w' hl'
    have hy : b = y := hs
    have hy' : b' = y := hs'
    subst hy
    subst hy'
    have heq' : ((⟨φ c, φ e⟩ : Σ _ : F, F), φ f) = ((⟨φ c', φ e'⟩ : Σ _ : F, F), φ f') := heq
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at heq'
    obtain ⟨⟨e1, e2⟩, e3⟩ := heq'
    have hcc : c = c' := by rw [huniq _ _ hbc, huniq _ _ hbc', e1]
    have hff : f = f' := by rw [huniq _ _ hfa.symm, huniq _ _ hfa'.symm, e3]
    subst hcc
    subst hff
    have hee : e = e' := by rw [huniq _ _ hef.symm, huniq _ _ hef'.symm, e2]
    subst hee
    have hnd := (nodup6.1 (chain_nodup G hab hbc hcd hde hef hfa hc))
    have hdd : d = d' := hc4 c d e d' hcd hde hde'.symm hcd'.symm hnd.2.1.2.1
    subst hdd
    rfl
  · rintro ⟨⟨t1, t3⟩, t2⟩ ht
    rw [Finset.mem_coe, hmem] at ht
    obtain ⟨h1, h31, h3, h2⟩ := ht
    obtain ⟨hyc, hφc⟩ := hnb y t1
    obtain ⟨hxf, hφf⟩ := hnb x t2
    obtain ⟨hfe, hφe⟩ := hnb (nb x t2) t3
    generalize nb y t1 = c at hyc hφc
    generalize nb x t2 = f at hxf hφf hfe hφe
    generalize nb f t3 = e at hfe hφe
    have hcx : col c = col x := bool3 _ _ _ (hcol c y hyc.symm) (hcol x y hxy)
    have hex : col e = col x := bool3 _ _ _ (hcol e f hfe.symm) (hcol x f hxf)
    obtain ⟨d, hcd, hed⟩ := hcm c e (hcx.trans hex.symm) (by rw [hφc, hφe]; exact Ne.symm h31)
    have key : ∀ u v, col u = col x → col v ≠ col x → u ≠ v := by
      rintro u v h1 h2 rfl
      exact h2 h1
    have hyx : col y ≠ col x := hcol y x hxy.symm
    have hdx : col d ≠ col x := fun h => hcol d c hcd.symm (h.trans hcx.symm)
    have hfx : col f ≠ col x := hcol f x hxf.symm
    have nxc : x ≠ c := by rintro rfl; exact h1 hφc.symm
    have nxe : x ≠ e := by rintro rfl; exact h3 hφe.symm
    have nce : c ≠ e := by rintro rfl; exact h31 (hφe.symm.trans hφc)
    have nyf : y ≠ f := by rintro rfl; exact h2 hφf.symm
    have nyd : y ≠ d := by
      rintro rfl
      exact nyf (hc4 x y e f hxy hed.symm hfe.symm hxf.symm nxe)
    have ndf : d ≠ f := by
      rintro rfl
      exact nyf (hc4 x y c d hxy hyc hcd hxf.symm nxc)
    have hnd : [x, y, c, d, e, f].Nodup := nodup6.2
      ⟨⟨key x y rfl hyx, nxc, key x d rfl hdx, nxe, key x f rfl hfx⟩,
       ⟨(key c y hcx hyx).symm, nyd, (key e y hex hyx).symm, nyf⟩,
       ⟨key c d hcx hdx, nce, key c f hcx hfx⟩, ⟨(key e d hex hdx).symm, ndf⟩, key e f hex hfx⟩
    refine ⟨Walk.cons hxy (.cons hyc (.cons hcd (.cons hed.symm (.cons hfe.symm (.cons hxf.symm .nil))))),
      ⟨chain_isCycle G hxy hyc hcd hed.symm hfe.symm hxf.symm hnd, rfl, rfl⟩, ?_⟩
    show ((⟨φ c, φ e⟩ : Σ _ : F, F), φ f) = _
    rw [hφc, hφe, hφf]

end In1904

theorem lu_edge_six_cycle_count_dimension_two (F : Type*) [Field F] [Finite F] (x y : {l : Fin (2 + 1) → F // l 1 = l 2} ⊕ {r : Fin (2 + 1) → F // r 1 = 0}) (h : (lazebnik_ustimenko_lambda_graph F 2).Adj x y) : simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F 2) x y 6 = (Nat.card F - 1) ^ 2 * (Nat.card F - 2) := by
  classical
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  have hs := lazebnik_ustimenko_lambda_graph_not_adj_same_side F 2
  have hL : ∀ l l' : {l : Fin (2 + 1) → F // l 1 = l 2}, l.1 0 = l'.1 0 → l.1 2 = l'.1 2 → l = l' := by
    intro l l' e0 e2
    apply Subtype.ext; funext i; fin_cases i
    · exact e0
    · exact (l.2.trans e2).trans l'.2.symm
    · exact e2
  have hR : ∀ r r' : {r : Fin (2 + 1) → F // r 1 = 0}, r.1 0 = r'.1 0 → r.1 2 = r'.1 2 → r = r' := by
    intro r r' e0 e2
    apply Subtype.ext; funext i; fin_cases i
    · exact e0
    · exact r.2.trans r'.2.symm
    · exact e2
  refine In1904.six_cycles_count (lazebnik_ustimenko_lambda_graph F 2)
    (Sum.elim (fun l => l.1 0) (fun r => r.1 0)) Sum.isLeft
    (Sum.elim (fun l t => Sum.inr (in1835_mkR t (t * l.1 0 - l.1 2)))
      (fun r t => Sum.inl (in1835_mkL t (r.1 0 * t - r.1 2)))) ?_ ?_ ?_ ?_ (in1835_no_c4 F) x y h
  · rintro (l | r) (l' | r') hab
    · exact absurd hab (hs.1 _ _)
    · simp
    · simp
    · exact absurd hab (hs.2 _ _)
  · rintro (l | r) t
    · refine ⟨(in1835_adj_two F _ _).2 ?_, rfl⟩
      show l.1 2 + (t * l.1 0 - l.1 2) = t * l.1 0
      ring
    · refine ⟨((in1835_adj_two F _ _).2 ?_).symm, rfl⟩
      show (r.1 0 * t - r.1 2) + r.1 2 = r.1 0 * t
      ring
  · rintro (l | r) (l' | r') (l'' | r'') hne h1 h2
    all_goals first
      | exact absurd h1 (hs.1 _ _) | exact absurd h1 (hs.2 _ _)
      | exact absurd h2 (hs.1 _ _) | exact absurd h2 (hs.2 _ _)
      | skip
    · have e1 := (in1835_adj_two F _ _).1 h1
      have e2 := (in1835_adj_two F _ _).1 h2
      intro e0
      have e0' : l.1 0 = l'.1 0 := e0
      exact hne (congrArg Sum.inl (hL l l' e0' (by linear_combination e1 - e2 + r''.1 0 * e0')))
    · have e1 := (in1835_adj_two F _ _).1 h1.symm
      have e2 := (in1835_adj_two F _ _).1 h2.symm
      intro e0
      have e0' : r.1 0 = r'.1 0 := e0
      exact hne (congrArg Sum.inr (hR r r' e0' (by linear_combination e1 - e2 + l''.1 0 * e0')))
  · rintro (l | r) (l' | r') hc hne
    · have hne' : l.1 0 - l'.1 0 ≠ 0 := sub_ne_zero.2 hne
      refine ⟨Sum.inr (in1835_mkR ((l.1 2 - l'.1 2) / (l.1 0 - l'.1 0))
        ((l.1 2 - l'.1 2) / (l.1 0 - l'.1 0) * l.1 0 - l.1 2)), (in1835_adj_two F _ _).2 ?_,
        (in1835_adj_two F _ _).2 ?_⟩
      · show l.1 2 + ((l.1 2 - l'.1 2) / (l.1 0 - l'.1 0) * l.1 0 - l.1 2)
          = (l.1 2 - l'.1 2) / (l.1 0 - l'.1 0) * l.1 0
        ring
      · show l'.1 2 + ((l.1 2 - l'.1 2) / (l.1 0 - l'.1 0) * l.1 0 - l.1 2)
          = (l.1 2 - l'.1 2) / (l.1 0 - l'.1 0) * l'.1 0
        field_simp
        ring
    · simp at hc
    · simp at hc
    · have hne' : r.1 0 - r'.1 0 ≠ 0 := sub_ne_zero.2 hne
      refine ⟨Sum.inl (in1835_mkL ((r.1 2 - r'.1 2) / (r.1 0 - r'.1 0))
        (r.1 0 * ((r.1 2 - r'.1 2) / (r.1 0 - r'.1 0)) - r.1 2)), ((in1835_adj_two F _ _).2 ?_).symm,
        ((in1835_adj_two F _ _).2 ?_).symm⟩
      · show (r.1 0 * ((r.1 2 - r'.1 2) / (r.1 0 - r'.1 0)) - r.1 2) + r.1 2
          = r.1 0 * ((r.1 2 - r'.1 2) / (r.1 0 - r'.1 0))
        ring
      · show (r.1 0 * ((r.1 2 - r'.1 2) / (r.1 0 - r'.1 0)) - r.1 2) + r'.1 2
          = r'.1 0 * ((r.1 2 - r'.1 2) / (r.1 0 - r'.1 0))
        field_simp
        ring
