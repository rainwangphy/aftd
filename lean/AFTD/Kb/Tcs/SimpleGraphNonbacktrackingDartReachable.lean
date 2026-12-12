import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingTransition
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingSubsetHittingTime

/-!
# simple_graph_nonbacktracking_dart_reachable

Topic: graphs   Node: d052da1fc0ba

Provenance: helper lemma. Serves Lemma 3.5 of arXiv:2612.12817: the paper uses throughout that the directed-edge nonbacktracking chain of an admissible graph (connected, minimum degree at least 2, not a cycle) is irreducible (Section 2.1).

Irreducibility of the nonbacktracking chain on darts. Let G be a finite connected simple graph with decidable adjacency in which every vertex has degree at least 2 and some vertex has degree at least 3. Then for all darts e and f of G, f is reachable from e by nonbacktracking steps: Relation.ReflTransGen holds between e and f for the relation on darts in which d₁ steps to d₂ when d₂.fst = d₁.snd and d₂ ≠ d₁.symm.
-/

namespace NbKemenyReach
open Classical Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def Mm (S : Set G.Dart) : Matrix G.Dart G.Dart ℝ :=
  fun d₁ d₂ => if d₁ ∈ S then (if d₁ = d₂ then 1 else 0) else (if d₁ = d₂ then 1 else 0) - simple_graph_nonbacktracking_transition G d₁ d₂

noncomputable def bb (S : Set G.Dart) : G.Dart → ℝ := fun d => if d ∈ S then 0 else 1

noncomputable def hh (S : Set G.Dart) : G.Dart → ℝ := fun e => simple_graph_nonbacktracking_subset_hitting_time G S e

lemma hh_eq (S : Set G.Dart) : hh G S = (Mm G S)⁻¹.mulVec (bb G S) := rfl

lemma P_nonneg (hd : ∀ v : V, 2 ≤ G.degree v) (d d' : G.Dart) :
    0 ≤ simple_graph_nonbacktracking_transition G d d' := by
  unfold simple_graph_nonbacktracking_transition
  have : (2:ℝ) ≤ G.degree d.snd := by exact_mod_cast hd d.snd
  split_ifs
  · apply div_nonneg <;> linarith
  · exact le_rfl

lemma P_pos (hd : ∀ v : V, 2 ≤ G.degree v) (d d' : G.Dart) (h : d'.fst = d.snd ∧ d' ≠ d.symm) :
    0 < simple_graph_nonbacktracking_transition G d d' := by
  unfold simple_graph_nonbacktracking_transition
  have : (2:ℝ) ≤ G.degree d.snd := by exact_mod_cast hd d.snd
  rw [if_pos h]
  apply div_pos <;> linarith

lemma succ_card (d : G.Dart) :
    (univ.filter (fun d' : G.Dart => d'.fst = d.snd ∧ d' ≠ d.symm)).card = G.degree d.snd - 1 := by
  have h1 : univ.filter (fun d' : G.Dart => d'.fst = d.snd ∧ d' ≠ d.symm)
      = (univ.filter (fun d' : G.Dart => d'.fst = d.snd)).erase d.symm := by
    ext x; simp [and_comm]
  have h2 := G.dart_fst_fiber_card_eq_degree d.snd
  rw [h1, card_erase_of_mem (by simp)]
  congr 1

lemma row_sum (hd : ∀ v : V, 2 ≤ G.degree v) (d : G.Dart) :
    ∑ d' : G.Dart, simple_graph_nonbacktracking_transition G d d' = 1 := by
  unfold simple_graph_nonbacktracking_transition
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, succ_card, nsmul_eq_mul]
  have h2 := hd d.snd
  have h3 : (2:ℝ) ≤ G.degree d.snd := by exact_mod_cast h2
  rw [Nat.cast_sub (by omega)]
  have h4 : ((G.degree d.snd : ℝ) - 1) ≠ 0 := by intro h; linarith
  push_cast
  rw [mul_one_div, div_self h4]


lemma col_sum (hd : ∀ v : V, 2 ≤ G.degree v) (d' : G.Dart) :
    ∑ d : G.Dart, simple_graph_nonbacktracking_transition G d d' = 1 := by
  have h : ∀ d : G.Dart, simple_graph_nonbacktracking_transition G d d'
      = simple_graph_nonbacktracking_transition G d'.symm d.symm := by
    intro d
    unfold simple_graph_nonbacktracking_transition
    by_cases hc : d'.fst = d.snd ∧ d' ≠ d.symm
    · have hc' : d.symm.fst = d'.symm.snd ∧ d.symm ≠ d'.symm.symm :=
        ⟨hc.1.symm, fun h => hc.2 (by rw [h, SimpleGraph.Dart.symm_symm])⟩
      rw [if_pos hc, if_pos hc']
      show 1 / ((G.degree d.snd : ℝ) - 1) = 1 / ((G.degree d'.fst : ℝ) - 1)
      rw [hc.1]
    · have hc' : ¬ (d.symm.fst = d'.symm.snd ∧ d.symm ≠ d'.symm.symm) := by
        rintro ⟨h1, h2⟩
        exact hc ⟨h1.symm, fun h => h2 (by rw [h, SimpleGraph.Dart.symm_symm])⟩
      rw [if_neg hc, if_neg hc']
  calc ∑ d : G.Dart, simple_graph_nonbacktracking_transition G d d'
      = ∑ d : G.Dart, simple_graph_nonbacktracking_transition G d'.symm d.symm :=
        Finset.sum_congr rfl (fun d _ => h d)
    _ = ∑ d'' : G.Dart, simple_graph_nonbacktracking_transition G d'.symm d'' :=
        Equiv.sum_comp (Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive)
          (fun d'' => simple_graph_nonbacktracking_transition G d'.symm d'')
    _ = 1 := row_sum G hd d'.symm

def nbs : G.Dart → G.Dart → Prop := fun d₁ d₂ => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm

lemma step_mk {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : c ≠ a) :
    nbs G ⟨(a, b), hab⟩ ⟨(b, c), hbc⟩ :=
  ⟨rfl, fun h => hca (congrArg (fun d : G.Dart => d.snd) h)⟩

lemma pred_closed (hd : ∀ v : V, 2 ≤ G.degree v) (K : Set G.Dart)
    (hs : ∀ a b, a ∈ K → nbs G a b → b ∈ K) : ∀ a b, b ∈ K → nbs G a b → a ∈ K := by
  have S1 : ∑ b ∈ univ.filter (fun d : G.Dart => d ∈ K), ∑ a : G.Dart, simple_graph_nonbacktracking_transition G a b
      = ((univ.filter (fun d : G.Dart => d ∈ K)).card : ℝ) := by
    simp [col_sum G hd]
  have S2 : ∑ a ∈ univ.filter (fun d : G.Dart => d ∈ K), ∑ b ∈ univ.filter (fun d : G.Dart => d ∈ K), simple_graph_nonbacktracking_transition G a b
      = ((univ.filter (fun d : G.Dart => d ∈ K)).card : ℝ) := by
    have h1 : ∀ a ∈ univ.filter (fun d : G.Dart => d ∈ K),
        ∑ b ∈ univ.filter (fun d : G.Dart => d ∈ K), simple_graph_nonbacktracking_transition G a b = 1 := by
      intro a ha
      rw [← row_sum G hd a]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      unfold simple_graph_nonbacktracking_transition
      rw [if_neg]
      intro hst
      exact hb (Finset.mem_filter.mpr ⟨mem_univ _, hs a b (Finset.mem_filter.mp ha).2 hst⟩)
    rw [Finset.sum_congr rfl h1]; simp
  have S3 : ∑ b ∈ univ.filter (fun d : G.Dart => d ∈ K), ∑ a ∈ (univ.filter (fun d : G.Dart => d ∈ K))ᶜ, simple_graph_nonbacktracking_transition G a b = 0 := by
    have h : ∀ b : G.Dart, ∑ a : G.Dart, simple_graph_nonbacktracking_transition G a b
        = ∑ a ∈ univ.filter (fun d : G.Dart => d ∈ K), simple_graph_nonbacktracking_transition G a b
          + ∑ a ∈ (univ.filter (fun d : G.Dart => d ∈ K))ᶜ, simple_graph_nonbacktracking_transition G a b :=
      fun b => (Finset.sum_add_sum_compl _ _).symm
    simp_rw [h, Finset.sum_add_distrib] at S1
    rw [Finset.sum_comm] at S2
    linarith
  intro a b hb hab
  by_contra ha
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Finset.sum_nonneg (fun a _ => P_nonneg G hd a b))).mp S3 b
    (Finset.mem_filter.mpr ⟨mem_univ _, hb⟩)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => P_nonneg G hd a b)).mp h0 a
    (by rw [Finset.mem_compl, Finset.mem_filter]; exact fun h => ha h.2)
  have := P_pos G hd a b hab
  linarith

lemma third (x : V) (h3 : 3 ≤ G.degree x) (a b : V) : ∃ c, G.Adj x c ∧ c ≠ a ∧ c ≠ b := by
  have h : ({a, b} : Finset V).card < (G.neighborFinset x).card := by
    have := Finset.card_le_two (a := a) (b := b)
    rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨c, hc, hnc⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  refine ⟨c, by simpa using hc, ?_, ?_⟩ <;> (rintro rfl; simp at hnc)

lemma full_of_out (K : Set G.Dart) (hs : ∀ a b, a ∈ K → nbs G a b → b ∈ K)
    (hp : ∀ a b, b ∈ K → nbs G a b → a ∈ K) (x : V) (h3 : 3 ≤ G.degree x) (y : V) (hxy : G.Adj x y)
    (hK : (⟨(x, y), hxy⟩ : G.Dart) ∈ K) :
    ∀ z (h : G.Adj x z), (⟨(x, z), h⟩ : G.Dart) ∈ K ∧ (⟨(z, x), h.symm⟩ : G.Dart) ∈ K := by
  have hout : ∀ t (h : G.Adj x t), (⟨(x, t), h⟩ : G.Dart) ∈ K := by
    intro t ht
    obtain ⟨w, hw, hwy, hwt⟩ := third G x h3 y t
    have h1 : (⟨(w, x), hw.symm⟩ : G.Dart) ∈ K := hp _ _ hK (step_mk G hw.symm hxy (Ne.symm hwy))
    exact hs _ _ h1 (step_mk G hw.symm ht (Ne.symm hwt))
  intro z hz
  refine ⟨hout z hz, ?_⟩
  obtain ⟨t, ht, htz, -⟩ := third G x h3 z z
  exact hp _ _ (hout t ht) (step_mk G hz.symm ht htz)

theorem reach (hc : G.Connected) (hd : ∀ v : V, 2 ≤ G.degree v) (h3 : ∃ v : V, 3 ≤ G.degree v) (e f : G.Dart) :
    Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) e f := by
  have hs : ∀ a b, a ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d} → nbs G a b →
      b ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d} :=
    fun a b ha hab => Relation.ReflTransGen.tail ha hab
  have hp := pred_closed G hd _ hs
  have htouch : ∀ {a b : V} (w : G.Walk a b),
      (∃ y, ∃ h : G.Adj a y, (⟨(a, y), h⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d}
        ∨ (⟨(y, a), h.symm⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d}) →
      (∃ y, ∃ h : G.Adj b y, (⟨(b, y), h⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d}
        ∨ (⟨(y, b), h.symm⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d}) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons x z _ hadj p ih =>
      intro hx
      apply ih
      obtain ⟨y, hy, hK'⟩ := hx
      by_cases hyz : y = z
      · subst hyz; exact ⟨x, hy.symm, hK'.symm⟩
      · rcases hK' with h1 | h1
        · exact ⟨x, hadj.symm, Or.inl (hp _ _ h1 (step_mk G hadj.symm hy hyz))⟩
        · exact ⟨x, hadj.symm, Or.inr (hs _ _ h1 (step_mk G hy.symm hadj (Ne.symm hyz)))⟩
  have hfull : ∀ {a b : V} (w : G.Walk a b),
      (∀ y (h : G.Adj a y), (⟨(a, y), h⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d}
        ∧ (⟨(y, a), h.symm⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d}) →
      (∀ y (h : G.Adj b y), (⟨(b, y), h⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d}
        ∧ (⟨(y, b), h.symm⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d}) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons x z _ hadj p ih =>
      intro hx
      apply ih
      intro t ht
      by_cases htx : t = x
      · subst htx; exact ⟨(hx z hadj).2, (hx z hadj).1⟩
      · exact ⟨hs _ _ (hx z hadj).1 (step_mk G hadj ht htx),
          hp _ _ (hx z hadj).2 (step_mk G ht.symm hadj.symm (Ne.symm htx))⟩
  obtain ⟨w, hw3⟩ := h3
  obtain ⟨p⟩ := hc.preconnected e.fst w
  obtain ⟨y, hy, hKy⟩ := htouch p ⟨e.snd, e.adj, Or.inl (Relation.ReflTransGen.refl : Relation.ReflTransGen (nbs G) e e)⟩
  have hfw : ∀ y (h : G.Adj w y), (⟨(w, y), h⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d}
        ∧ (⟨(y, w), h.symm⟩ : G.Dart) ∈ {d : G.Dart | Relation.ReflTransGen (nbs G) e d} := by
    rcases hKy with h1 | h1
    · exact full_of_out G _ hs hp w hw3 y hy h1
    · obtain ⟨t, ht, hty, -⟩ := third G w hw3 y y
      exact full_of_out G _ hs hp w hw3 t ht (hs _ _ h1 (step_mk G hy.symm ht hty))
  obtain ⟨q⟩ := hc.preconnected w f.fst
  exact (hfull q hfw f.snd f.adj).1

end NbKemenyReach

theorem simple_graph_nonbacktracking_dart_reachable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ v : V, 2 ≤ G.degree v) (h3 : ∃ v : V, 3 ≤ G.degree v) (e f : G.Dart) :
    Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) e f := by
  exact NbKemenyReach.reach G hc hd h3 e f
