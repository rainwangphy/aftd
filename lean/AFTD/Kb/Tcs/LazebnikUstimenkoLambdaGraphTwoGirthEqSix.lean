import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphAdjInlInr
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphNotAdjSameSide

/-!
# lazebnik_ustimenko_lambda_graph_two_girth_eq_six

Topic: graphs   Node: be75ce2f89d7

Provenance: formalization of a published result. Source: Case k = 2 of Conjecture 1 of arXiv:2612.15984 (Proof of the girth conjecture for D(k,q) in characteristic 2): a known case (Lambda_{2,q} is the incidence graph of the affine plane over F_q with one parallel class of lines removed). The Lean also covers q = 3, outside the conjecture's range q ≥ 4; the proof is direct, not the paper's.

The case k = 2 of the girth conjecture, for every finite field with at least 3 elements. Let F be a finite field in any universe (an explicit `F : Type*` with `Field F` and `Finite F`) with `3 ≤ Nat.card F`. Then the girth (`SimpleGraph.girth`) of `lazebnik_ustimenko_lambda_graph F 2` is 6 (= g_2 = 2 + 4).
-/

theorem in1835_six_le_egirth {V : Type*} (G : SimpleGraph V) (col : G.Coloring Bool)
    (h4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b = d) :
    (6 : ℕ∞) ≤ G.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h3 := hw.three_le_length
  have he : Even w.length := (col.even_length_iff_congr w).2 Iff.rfl
  by_contra hlt
  have hlt' : w.length < 6 := by
    have := not_le.1 hlt
    exact_mod_cast this
  have h4l : w.length = 4 := by
    obtain ⟨m, hm⟩ := he; omega
  cases w with
  | nil => simp at h4l
  | cons h1 p1 =>
    cases p1 with
    | nil => simp at h4l
    | cons h2 p2 =>
      cases p2 with
      | nil => simp at h4l
      | cons h3' p3 =>
        cases p3 with
        | nil => simp at h4l
        | cons h4' p4 =>
          cases p4 with
          | cons h5 p5 => simp at h4l
          | nil =>
            have hs := hw.support_nodup
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
              List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
            have hbd := h4 _ _ _ _ h1 h2 h3' h4' (by grind)
            grind

theorem in1835_egirth_le_six {V : Type*} (G : SimpleGraph V) (a b c d e f : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f)
    (hfa : G.Adj f a) (hnd : [a, b, c, d, e, f].Nodup) : G.egirth ≤ 6 := by
  have hc : (SimpleGraph.Walk.cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))).IsCycle := by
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

theorem in1835_adj_two (F : Type*) [Field F] (l : {l : Fin (2 + 1) → F // l 1 = l 2}) (r : {r : Fin (2 + 1) → F // r 1 = 0}) :
    (lazebnik_ustimenko_lambda_graph F 2).Adj (Sum.inl l) (Sum.inr r) ↔ l.1 2 + r.1 2 = r.1 0 * l.1 0 := by
  rw [lazebnik_ustimenko_lambda_graph_adj_inl_inr]
  constructor
  · intro h
    have h2 := h 2 (by decide)
    rw [if_pos (by decide)] at h2
    exact h2
  · rintro h ⟨i, hi'⟩ hi
    have : i = 2 := by
      have : 2 ≤ i := hi
      omega
    subst this
    rw [if_pos (show (((⟨2, hi'⟩ : Fin (2 + 1)) : ℕ) % 4 = 2 ∨ ((⟨2, hi'⟩ : Fin (2 + 1)) : ℕ) % 4 = 3) from Or.inl rfl)]
    exact h

theorem in1835_core (F : Type*) [Field F] (l l' : {l : Fin (2 + 1) → F // l 1 = l 2}) (r r' : {r : Fin (2 + 1) → F // r 1 = 0})
    (h1 : l.1 2 + r.1 2 = r.1 0 * l.1 0) (h2 : l.1 2 + r'.1 2 = r'.1 0 * l.1 0)
    (h3 : l'.1 2 + r.1 2 = r.1 0 * l'.1 0) (h4 : l'.1 2 + r'.1 2 = r'.1 0 * l'.1 0) : l = l' ∨ r = r' := by
  have key : (r.1 0 - r'.1 0) * (l.1 0 - l'.1 0) = 0 := by linear_combination -h1 + h2 + h3 - h4
  rcases mul_eq_zero.1 key with h | h
  · right
    have e0 : r.1 0 = r'.1 0 := sub_eq_zero.1 h
    have e2 : r.1 2 = r'.1 2 := by linear_combination h1 - h2 + l.1 0 * e0
    apply Subtype.ext; funext i; fin_cases i
    · exact e0
    · exact r.2.trans r'.2.symm
    · exact e2
  · left
    have e0 : l.1 0 = l'.1 0 := sub_eq_zero.1 h
    have e2 : l.1 2 = l'.1 2 := by linear_combination h1 - h3 + r.1 0 * e0
    apply Subtype.ext; funext i; fin_cases i
    · exact e0
    · exact (l.2.trans e2).trans l'.2.symm
    · exact e2

theorem in1835_no_c4 (F : Type*) [Field F] : ∀ a b c d, (lazebnik_ustimenko_lambda_graph F 2).Adj a b →
    (lazebnik_ustimenko_lambda_graph F 2).Adj b c → (lazebnik_ustimenko_lambda_graph F 2).Adj c d →
    (lazebnik_ustimenko_lambda_graph F 2).Adj d a → a ≠ c → b = d := by
  have hs := lazebnik_ustimenko_lambda_graph_not_adj_same_side F 2
  rintro (l | r) (l1 | r1) (l' | r') (l2 | r2) hab hbc hcd hda hne
  all_goals first
    | exact absurd hab (hs.1 _ _) | exact absurd hab (hs.2 _ _)
    | exact absurd hbc (hs.1 _ _) | exact absurd hbc (hs.2 _ _)
    | exact absurd hcd (hs.1 _ _) | exact absurd hcd (hs.2 _ _)
    | skip
  · rcases in1835_core F l l' r1 r2 ((in1835_adj_two F _ _).1 hab) ((in1835_adj_two F _ _).1 hda.symm)
      ((in1835_adj_two F _ _).1 hbc.symm) ((in1835_adj_two F _ _).1 hcd) with h | h
    · exact absurd (congrArg Sum.inl h) hne
    · exact congrArg Sum.inr h
  · rcases in1835_core F l1 l2 r r' ((in1835_adj_two F _ _).1 hab.symm) ((in1835_adj_two F _ _).1 hbc)
      ((in1835_adj_two F _ _).1 hda) ((in1835_adj_two F _ _).1 hcd.symm) with h | h
    · exact congrArg Sum.inl h
    · exact absurd (congrArg Sum.inr h) hne

def in1835_mkL {F : Type*} [Field F] (a t : F) : {l : Fin (2 + 1) → F // l 1 = l 2} := ⟨![a, t, t], rfl⟩
def in1835_mkR {F : Type*} [Field F] (a t : F) : {r : Fin (2 + 1) → F // r 1 = 0} := ⟨![a, 0, t], rfl⟩

theorem in1835_mk_adj {F : Type*} [Field F] (a t b s : F) :
    (lazebnik_ustimenko_lambda_graph F 2).Adj (Sum.inl (in1835_mkL a t)) (Sum.inr (in1835_mkR b s)) ↔ t + s = b * a :=
  in1835_adj_two F _ _

theorem in1835_mkL_ne {F : Type*} [Field F] {a t a' t' : F} (h : a ≠ a') : in1835_mkL a t ≠ in1835_mkL a' t' :=
  fun e => h (congrArg (fun v : {l : Fin (2 + 1) → F // l 1 = l 2} => v.1 0) e)

theorem in1835_mkR_ne {F : Type*} [Field F] {a t a' t' : F} (h : a ≠ a') : in1835_mkR a t ≠ in1835_mkR a' t' :=
  fun e => h (congrArg (fun v : {r : Fin (2 + 1) → F // r 1 = 0} => v.1 0) e)

theorem lazebnik_ustimenko_lambda_graph_two_girth_eq_six (F : Type*) [Field F] [Finite F] (hcard : 3 ≤ Nat.card F) : (lazebnik_ustimenko_lambda_graph F 2).girth = 6 := by
  classical
  obtain ⟨x, hx0, hx1⟩ : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := by
    by_contra hne
    push Not at hne
    have := Fintype.ofFinite F
    have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := by
      intro y _
      by_cases hy : y = 0
      · simp [hy]
      · simp [hne y hy]
    have hle := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    rw [Nat.card_eq_fintype_card] at hcard
    rw [Finset.card_univ] at hle
    omega
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  let col : (lazebnik_ustimenko_lambda_graph F 2).Coloring Bool := SimpleGraph.Coloring.mk (fun v => v.isLeft) (by
    intro v w h
    simp only [lazebnik_ustimenko_lambda_graph, SimpleGraph.fromRel_adj] at h
    obtain ⟨-, ⟨l, r, rfl, rfl, -⟩ | ⟨l, r, rfl, rfl, -⟩⟩ := h <;> simp)
  have hlow := in1835_six_le_egirth _ col (in1835_no_c4 F)
  have a1 : (lazebnik_ustimenko_lambda_graph F 2).Adj (Sum.inl (in1835_mkL 0 0)) (Sum.inr (in1835_mkR 0 0)) :=
    (in1835_mk_adj _ _ _ _).2 (by ring)
  have a2 : (lazebnik_ustimenko_lambda_graph F 2).Adj (Sum.inr (in1835_mkR 0 0)) (Sum.inl (in1835_mkL 1 0)) :=
    ((in1835_mk_adj _ _ _ _).2 (by ring)).symm
  have a3 : (lazebnik_ustimenko_lambda_graph F 2).Adj (Sum.inl (in1835_mkL 1 0)) (Sum.inr (in1835_mkR (x - 1)⁻¹ (x - 1)⁻¹)) :=
    (in1835_mk_adj _ _ _ _).2 (by ring)
  have a4 : (lazebnik_ustimenko_lambda_graph F 2).Adj (Sum.inr (in1835_mkR (x - 1)⁻¹ (x - 1)⁻¹)) (Sum.inl (in1835_mkL x 1)) :=
    ((in1835_mk_adj _ _ _ _).2 (by field_simp; ring)).symm
  have a5 : (lazebnik_ustimenko_lambda_graph F 2).Adj (Sum.inl (in1835_mkL x 1)) (Sum.inr (in1835_mkR x⁻¹ 0)) :=
    (in1835_mk_adj _ _ _ _).2 (by field_simp; ring)
  have a6 : (lazebnik_ustimenko_lambda_graph F 2).Adj (Sum.inr (in1835_mkR x⁻¹ 0)) (Sum.inl (in1835_mkL 0 0)) :=
    ((in1835_mk_adj _ _ _ _).2 (by ring)).symm
  have d1 : in1835_mkL (0 : F) 0 ≠ in1835_mkL 1 0 := in1835_mkL_ne zero_ne_one
  have d2 : in1835_mkL (0 : F) 0 ≠ in1835_mkL x 1 := in1835_mkL_ne (Ne.symm hx0)
  have d3 : in1835_mkL (1 : F) 0 ≠ in1835_mkL x 1 := in1835_mkL_ne (Ne.symm hx1)
  have d4 : in1835_mkR (0 : F) 0 ≠ in1835_mkR (x - 1)⁻¹ (x - 1)⁻¹ := in1835_mkR_ne (Ne.symm (inv_ne_zero hx1'))
  have d5 : in1835_mkR (0 : F) 0 ≠ in1835_mkR x⁻¹ 0 := in1835_mkR_ne (Ne.symm (inv_ne_zero hx0))
  have d6 : in1835_mkR (x - 1)⁻¹ (x - 1)⁻¹ ≠ in1835_mkR x⁻¹ 0 := in1835_mkR_ne (fun e => by
    have := inv_injective e
    simp at this)
  have hup := in1835_egirth_le_six _ _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 (by
    simp [d1, d2, d3, d4, d5, d6])
  have he : (lazebnik_ustimenko_lambda_graph F 2).egirth = 6 := le_antisymm hup hlow
  simp [SimpleGraph.girth, he]
