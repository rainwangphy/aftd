import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphAdjInlInr
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphNotAdjSameSide
import AFTD.Kb.Tcs.Support

/-!
# lazebnik_ustimenko_lambda_graph_four_zmod_three_girth_eq_twelve

Topic: graphs   Node: a71e15c8f669

Provenance: original. Related work: Explicit instance behind the restriction q ≥ 4 in Conjecture 1 of arXiv:2612.15984 (Proof of the girth conjecture for D(k,q) in characteristic 2); the literature poses the conjecture only for q ≥ 4, so this is outside the conjecture's range and does not bear on it. Found by the screen (experiments 58251, 58254), reproduced in experiment 58270.

For the field with 3 elements and k = 4 the girth (`SimpleGraph.girth`) of `lazebnik_ustimenko_lambda_graph (ZMod 3) 4` is 12, not g_4 = 8. So the hypothesis q ≥ 4 in the girth conjecture for D(k,q) cannot be dropped: q = 3 is exceptional.
-/

namespace In1835Q3

abbrev C := Bool × ℕ × ℕ × ℕ × ℕ

def code : ({l : Fin (4 + 1) → ZMod 3 // l 1 = l 2} ⊕ {r : Fin (4 + 1) → ZMod 3 // r 1 = 0}) → C
  | Sum.inl l => (false, (l.1 0).val, (l.1 2).val, (l.1 3).val, (l.1 4).val)
  | Sum.inr r => (true, (r.1 0).val, (r.1 2).val, (r.1 3).val, (r.1 4).val)

def cand (c : C) (t : ℕ) : C :=
  match c with
  | (false, l0, l2, l3, l4) =>
    (true, t, (t * l0 + 2 * l2) % 3, (t * l2 + 2 * l3) % 3, (l0 * ((t * l0 + 2 * l2) % 3) + 2 * l4) % 3)
  | (true, r0, r2, r3, r4) =>
    (false, t, (r0 * t + 2 * r2) % 3, (r0 * ((r0 * t + 2 * r2) % 3) + 2 * r3) % 3, (t * r2 + 2 * r4) % 3)

def nbs (c : C) : List C := [cand c 0, cand c 1, cand c 2]

def num (c : C) : ℕ := (if c.1 then 1 else 0) + 2 * (c.2.1 + 3 * (c.2.2.1 + 3 * (c.2.2.2.1 + 3 * c.2.2.2.2)))

def ends : ℕ → C → C → List ℕ
  | 0, _, cur => [num cur]
  | f + 1, prev, cur => (nbs cur).flatMap (fun x => if x != prev then ends f cur x else [])

theorem val_mul_sub : ∀ a b c : ZMod 3, (a * b - c).val = (a.val * b.val + 2 * c.val) % 3 := by decide

theorem val_mul_sub' : ∀ a b c : ZMod 3, (a * b - c).val = (a.val * ((b.val) % 3) + 2 * c.val) % 3 := by decide

theorem mem_nbs (c : C) (t : ℕ) (ht : t < 3) : cand c t ∈ nbs c := by
  interval_cases t <;> simp [nbs]

theorem code_adj {v w} (h : (lazebnik_ustimenko_lambda_graph (ZMod 3) 4).Adj v w) : code w ∈ nbs (code v) := by
  have hs := lazebnik_ustimenko_lambda_graph_not_adj_same_side (ZMod 3) 4
  rcases v with l | r <;> rcases w with l' | r'
  · exact absurd h (hs.1 _ _)
  · rw [lazebnik_ustimenko_lambda_graph_adj_inl_inr] at h
    have h2 : r'.1 2 = r'.1 0 * l.1 0 - l.1 2 := eq_sub_of_add_eq' (h 2 (by decide))
    have h3 : r'.1 3 = r'.1 0 * l.1 1 - l.1 3 := eq_sub_of_add_eq' (h 3 (by decide))
    have h4 : r'.1 4 = l.1 0 * r'.1 2 - l.1 4 := eq_sub_of_add_eq' (h 4 (by decide))
    rw [l.2] at h3
    have e : code (Sum.inr r') = cand (code (Sum.inl l)) (r'.1 0).val := by
      simp only [code, cand, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [h2, val_mul_sub]
      · rw [h3, val_mul_sub]
      · rw [h4, val_mul_sub, h2, val_mul_sub]
    rw [e]; exact mem_nbs _ _ (ZMod.val_lt _)
  · have h := h.symm
    rw [lazebnik_ustimenko_lambda_graph_adj_inl_inr] at h
    have h2 : l'.1 2 = r.1 0 * l'.1 0 - r.1 2 := eq_sub_of_add_eq (h 2 (by decide))
    have h3 : l'.1 3 = r.1 0 * l'.1 1 - r.1 3 := eq_sub_of_add_eq (h 3 (by decide))
    have h4 : l'.1 4 = l'.1 0 * r.1 2 - r.1 4 := eq_sub_of_add_eq (h 4 (by decide))
    rw [l'.2] at h3
    have e : code (Sum.inl l') = cand (code (Sum.inr r)) (l'.1 0).val := by
      simp only [code, cand, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [h2, val_mul_sub]
      · rw [h3, val_mul_sub, h2, val_mul_sub]
      · rw [h4, val_mul_sub]
    rw [e]; exact mem_nbs _ _ (ZMod.val_lt _)
  · exact absurd h (hs.2 _ _)

theorem code_inj {v w} (h : code v = code w) : v = w := by
  rcases v with l | r <;> rcases w with l' | r'
  · simp only [code, Prod.mk.injEq, true_and] at h
    obtain ⟨h0, h2, h3, h4⟩ := h
    have e0 := ZMod.val_injective 3 h0
    have e2 := ZMod.val_injective 3 h2
    have e3 := ZMod.val_injective 3 h3
    have e4 := ZMod.val_injective 3 h4
    congr 1; apply Subtype.ext; funext i; fin_cases i
    · exact e0
    · exact (l.2.trans e2).trans l'.2.symm
    · exact e2
    · exact e3
    · exact e4
  · simp [code] at h
  · simp [code] at h
  · simp only [code, Prod.mk.injEq, true_and] at h
    obtain ⟨h0, h2, h3, h4⟩ := h
    have e0 := ZMod.val_injective 3 h0
    have e2 := ZMod.val_injective 3 h2
    have e3 := ZMod.val_injective 3 h3
    have e4 := ZMod.val_injective 3 h4
    congr 1; apply Subtype.ext; funext i; fin_cases i
    · exact e0
    · exact r.2.trans r'.2.symm
    · exact e2
    · exact e3
    · exact e4

theorem mem_ends_of_path : ∀ {c y} (q : (lazebnik_ustimenko_lambda_graph (ZMod 3) 4).Walk c y) (prev),
    q.IsPath → prev ∉ q.support.tail → num (code y) ∈ ends q.length (code prev) (code c) := by
  intro c y q
  induction q with
  | nil =>
    intro prev _ _
    simp [ends]
  | cons h q' ih =>
    rename_i u1 v1 w1
    intro prev hp hprev
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hprev
    rw [SimpleGraph.Walk.length_cons, ends, List.mem_flatMap]
    refine ⟨code v1, code_adj h, ?_⟩
    have hne : (code v1 != code prev) = true := by
      rw [bne_iff_ne]
      intro e
      exact hprev (code_inj e ▸ q'.start_mem_support)
    rw [if_pos hne]
    exact ih _ hp.1 (fun hm => hp.2 (List.mem_of_mem_tail hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert : ∀ (s : Bool) (i j k m : Fin 3), ∀ f ∈ List.range 5,
    ∀ b ∈ nbs (s, i.val, j.val, k.val, m.val), ∀ b' ∈ nbs (s, i.val, j.val, k.val, m.val), b ≠ b' →
    ∀ y ∈ ends f (s, i.val, j.val, k.val, m.val) b, y ∉ ends f (s, i.val, j.val, k.val, m.val) b' := by
  decide +kernel

theorem code_form (v) : ∃ (s : Bool) (i j k m : Fin 3), code v = (s, i.val, j.val, k.val, m.val) := by
  rcases v with l | r
  · exact ⟨false, l.1 0, l.1 2, l.1 3, l.1 4, rfl⟩
  · exact ⟨true, r.1 0, r.1 2, r.1 3, r.1 4, rfl⟩

theorem split_path {V : Type*} {G : SimpleGraph V} {b a : V} (p : G.Walk b a) (hp : p.IsPath) (k : ℕ)
    (hk : k ≤ p.length) : ∃ (y : V) (q1 : G.Walk b y) (q2 : G.Walk y a), q1.IsPath ∧ q2.IsPath ∧
      q1.length = k ∧ q2.length = p.length - k ∧ ∀ x ∈ q1.support, x ∉ q2.support.tail := by
  refine ⟨p.getVert k, p.take k, p.drop k, hp.take k, hp.drop k, ?_, p.drop_length k, ?_⟩
  · rw [SimpleGraph.Walk.take_length]; omega
  · have h1 := congrArg SimpleGraph.Walk.support (p.append_take_drop_eq k)
    rw [SimpleGraph.Walk.support_append] at h1
    have h2 := hp.support_nodup
    rw [← h1] at h2
    exact fun x hx hx' => (List.disjoint_of_nodup_append h2) hx hx'

theorem exists_cons {V : Type*} {G : SimpleGraph V} {u v : V} (r : G.Walk u v) (h : 0 < r.length) :
    ∃ (b' : V) (h' : G.Adj u b') (q : G.Walk b' v), r = SimpleGraph.Walk.cons h' q := by
  cases r with
  | nil => simp at h
  | cons h' q => exact ⟨_, h', q, rfl⟩

theorem twelve_le_egirth : (12 : ℕ∞) ≤ (lazebnik_ustimenko_lambda_graph (ZMod 3) 4).egirth := by
  let col : (lazebnik_ustimenko_lambda_graph (ZMod 3) 4).Coloring Bool := SimpleGraph.Coloring.mk (fun v => v.isLeft) (by
    intro v w h
    simp only [lazebnik_ustimenko_lambda_graph, SimpleGraph.fromRel_adj] at h
    obtain ⟨-, ⟨l, r, rfl, rfl, -⟩ | ⟨l, r, rfl, rfl, -⟩⟩ := h <;> simp)
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have he : Even w.length := (col.even_length_iff_congr w).2 Iff.rfl
  have h3 := hw.three_le_length
  by_contra hlt
  have hlt' : w.length < 12 := by
    have := not_le.1 hlt
    exact_mod_cast this
  cases w with
  | nil => exact hw.ne_nil rfl
  | cons h p =>
    rename_i b
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hw
    obtain ⟨hp, -⟩ := hw
    rw [SimpleGraph.Walk.length_cons] at he h3 hlt'
    obtain ⟨k, hk⟩ : ∃ k, p.length = 2 * k + 1 := by
      obtain ⟨m, hm⟩ := he
      exact ⟨m - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hk4 : k ≤ 4 := by omega
    obtain ⟨y, q1, q2, hq1, hq2, hl1, hl2, hdisj⟩ := split_path p hp k (by omega)
    have hr := hq2.reverse
    obtain ⟨b', h'', q3, hr3⟩ := exists_cons q2.reverse (by rw [SimpleGraph.Walk.length_reverse]; omega)
    have hl3 : q3.length = k := by
      have := congrArg SimpleGraph.Walk.length hr3
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
      omega
    have hsup : q2.support.reverse = a :: q3.support := by
      rw [← SimpleGraph.Walk.support_reverse, hr3, SimpleGraph.Walk.support_cons]
    rw [hr3, SimpleGraph.Walk.cons_isPath_iff] at hr
    have ha1 : a ∉ q1.support := fun hm =>
      hdisj a hm (q2.end_mem_tail_support (SimpleGraph.Walk.not_nil_iff_lt_length.2 (by omega)))
    have hb2 : b' ∈ q2.support := by
      have : b' ∈ q2.support.reverse := by
        rw [hsup]; exact List.mem_cons_of_mem _ q3.start_mem_support
      exact List.mem_reverse.1 this
    have m1 := mem_ends_of_path q1 a hq1 (fun hm => ha1 (List.mem_of_mem_tail hm))
    have m3 := mem_ends_of_path q3 a hr.1 (fun hm => hr.2 (List.mem_of_mem_tail hm))
    rw [hl1] at m1
    rw [hl3] at m3
    have hbb : code b ≠ code b' := by
      intro e
      have e' := code_inj e
      rw [SimpleGraph.Walk.support_eq_cons] at hb2
      rcases List.mem_cons.1 hb2 with e2 | e2
      · rw [← e'] at e2
        subst e2
        have := SimpleGraph.Walk.isPath_iff_eq_nil.1 hq1
        rw [this] at hl1
        simp at hl1
        omega
      · exact hdisj _ q1.start_mem_support (e' ▸ e2)
    obtain ⟨s, i, j, k', m, hc⟩ := code_form a
    have hcert := cert s i j k' m k (List.mem_range.2 (by omega))
    rw [← hc] at hcert
    exact hcert _ (code_adj h) _ (code_adj h'') hbb _ m1 m3

def lv (a b c d : ZMod 3) : {l : Fin (4 + 1) → ZMod 3 // l 1 = l 2} := ⟨![a, b, b, c, d], rfl⟩
def rv (a b c d : ZMod 3) : {r : Fin (4 + 1) → ZMod 3 // r 1 = 0} := ⟨![a, 0, b, c, d], rfl⟩

theorem lv_rv_adj (a b c d a' b' c' d' : ZMod 3) (h2 : b + b' = a' * a) (h3 : c + c' = a' * b) (h4 : d + d' = a * b') :
    (lazebnik_ustimenko_lambda_graph (ZMod 3) 4).Adj (Sum.inl (lv a b c d)) (Sum.inr (rv a' b' c' d')) := by
  rw [lazebnik_ustimenko_lambda_graph_adj_inl_inr]
  rintro ⟨i, hi'⟩ hi
  have hi2 : 2 ≤ i := hi
  interval_cases i
  · exact h2
  · exact h3
  · have hn : ¬ ((((⟨4, hi'⟩ : Fin (4 + 1)) : ℕ) % 4 = 2) ∨ (((⟨4, hi'⟩ : Fin (4 + 1)) : ℕ) % 4 = 3)) := by simp
    rw [if_neg hn]
    exact h4

theorem egirth_le_twelve_of_cycle {V : Type*} (G : SimpleGraph V) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : V)
    (h0 : G.Adj v0 v1) (h1 : G.Adj v1 v2) (h2 : G.Adj v2 v3) (h3 : G.Adj v3 v4) (h4 : G.Adj v4 v5)
    (h5 : G.Adj v5 v6) (h6 : G.Adj v6 v7) (h7 : G.Adj v7 v8) (h8 : G.Adj v8 v9) (h9 : G.Adj v9 v10)
    (h10 : G.Adj v10 v11) (h11 : G.Adj v11 v0)
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11].Nodup) : G.egirth ≤ 12 := by
  have hc : (SimpleGraph.Walk.cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7
      (.cons h8 (.cons h9 (.cons h10 (.cons h11 .nil)))))))))))).IsCycle := by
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
  have := SimpleGraph.egirth_le_length hc
  exact_mod_cast this

theorem egirth_le_twelve : (lazebnik_ustimenko_lambda_graph (ZMod 3) 4).egirth ≤ 12 := by
  refine egirth_le_twelve_of_cycle _
    (Sum.inl (lv 0 0 0 0)) (Sum.inr (rv 0 0 0 0)) (Sum.inl (lv 1 0 0 0)) (Sum.inr (rv 1 1 0 1))
    (Sum.inl (lv 0 2 2 2)) (Sum.inr (rv 0 1 1 1)) (Sum.inl (lv 1 2 2 0)) (Sum.inr (rv 1 2 0 2))
    (Sum.inl (lv 0 1 1 1)) (Sum.inr (rv 0 2 2 2)) (Sum.inl (lv 1 1 1 0)) (Sum.inr (rv 1 0 0 0))
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide))
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).symm
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide))
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).symm
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide))
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).symm
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide))
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).symm
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide))
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).symm
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide))
    (lv_rv_adj _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).symm ?_
  apply List.Nodup.of_map code
  decide +kernel

end In1835Q3

theorem lazebnik_ustimenko_lambda_graph_four_zmod_three_girth_eq_twelve : (lazebnik_ustimenko_lambda_graph (ZMod 3) 4).girth = 12 := by
  have he : (lazebnik_ustimenko_lambda_graph (ZMod 3) 4).egirth = 12 :=
    le_antisymm In1835Q3.egirth_le_twelve In1835Q3.twelve_le_egirth
  simp [SimpleGraph.girth, he]
