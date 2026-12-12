import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingVertexHittingKemenyConstant
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingEdgeKemenyConstant
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingHittingTime
import AFTD.Kb.Tcs.SimpleGraphVertexNonbacktrackingHittingMatrix
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingTransition
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingSubsetHittingTime
import AFTD.Kb.Tcs.C

/-!
# simple_graph_nonbacktracking_vertex_hitting_kemeny_le_one_add_edge_kemeny_of_reachable

Topic: graphs   Node: effe971f3219

Provenance: helper lemma. Conditional form of Lemma 3.5 of arXiv:2612.12817; with simple_graph_nonbacktracking_dart_reachable it gives the lemma.

Lemma 3.5 of arXiv:2612.12817 with irreducibility as a hypothesis. Let G be a finite simple graph with decidable adjacency in which every vertex has degree at least 2, and suppose every dart f is reachable from every dart e by nonbacktracking steps (Relation.ReflTransGen for the relation in which d₁ steps to d₂ when d₂.fst = d₁.snd and d₂ ≠ d₁.symm). Then simple_graph_nonbacktracking_vertex_hitting_kemeny_constant G ≤ 1 + simple_graph_nonbacktracking_edge_kemeny_constant G.
-/

namespace NbKemenyMaxp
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

lemma maxp (hd : ∀ v : V, 2 ≤ G.degree v) (S : Set G.Dart) (f : G.Dart) (hf : f ∈ S)
    (hr : ∀ e : G.Dart, Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) e f)
    (x : G.Dart → ℝ) (hS : ∀ d ∈ S, x d ≤ 0)
    (hsub : ∀ d, d ∉ S → x d ≤ ∑ d' : G.Dart, simple_graph_nonbacktracking_transition G d d' * x d')
    (d : G.Dart) : x d ≤ 0 := by
  obtain ⟨d0, -, hmax⟩ := Finset.exists_max_image (univ : Finset G.Dart) x ⟨f, mem_univ _⟩
  have hmax' : ∀ d, x d ≤ x d0 := fun d => hmax d (mem_univ _)
  by_contra hcon
  have hm : 0 < x d0 := lt_of_lt_of_le (not_le.mp hcon) (hmax' d)
  have key : ∀ c, Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) d0 c → x c = x d0 := by
    intro c hc
    induction hc with
    | refl => rfl
    | @tail b c _ hbc ih =>
      by_contra hne
      have hlt : x c < x d0 := lt_of_le_of_ne (hmax' c) hne
      have hbS : b ∉ S := fun hb => by have := hS b hb; linarith
      have h1 := hsub b hbS
      have h2 : ∑ d' : G.Dart, simple_graph_nonbacktracking_transition G b d' * x d'
          < ∑ d' : G.Dart, simple_graph_nonbacktracking_transition G b d' * x d0 := by
        apply Finset.sum_lt_sum
        · intro i _; exact mul_le_mul_of_nonneg_left (hmax' i) (P_nonneg G hd b i)
        · exact ⟨c, mem_univ _, mul_lt_mul_of_pos_left hlt (P_pos G hd b c hbc)⟩
      rw [← Finset.sum_mul, row_sum G hd b, one_mul] at h2
      linarith
  have h1 := key f (hr d0)
  have h2 := hS f hf
  linarith

lemma Mm_mulVec (S : Set G.Dart) (x : G.Dart → ℝ) (d : G.Dart) :
    (Mm G S).mulVec x d = if d ∈ S then x d else x d - ∑ d' : G.Dart, simple_graph_nonbacktracking_transition G d d' * x d' := by
  unfold Mm
  simp only [Matrix.mulVec, dotProduct]
  split_ifs with h
  · simp
  · simp [sub_mul, Finset.sum_sub_distrib]

lemma Mm_det (hd : ∀ v : V, 2 ≤ G.degree v) (S : Set G.Dart) (f : G.Dart) (hf : f ∈ S)
    (hr : ∀ e : G.Dart, Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) e f) :
    IsUnit (Mm G S).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hx
  funext d
  have hrow : ∀ d, (if d ∈ S then x d else x d - ∑ d' : G.Dart, simple_graph_nonbacktracking_transition G d d' * x d') = 0 := by
    intro d; rw [← Mm_mulVec, hMx]; rfl
  have a1 := maxp G hd S f hf hr x
    (fun d hd' => by have := hrow d; rw [if_pos hd'] at this; linarith)
    (fun d hd' => by have := hrow d; rw [if_neg hd'] at this; linarith) d
  have a2 := maxp G hd S f hf hr (fun d => - x d)
    (fun d hd' => by have := hrow d; rw [if_pos hd'] at this; linarith)
    (fun d hd' => by
      have := hrow d; rw [if_neg hd'] at this
      simp only [mul_neg, Finset.sum_neg_distrib]; linarith) d
  simp only [Pi.zero_apply] at a2 ⊢
  linarith

lemma hh_spec (hd : ∀ v : V, 2 ≤ G.degree v) (S : Set G.Dart) (f : G.Dart) (hf : f ∈ S)
    (hr : ∀ e : G.Dart, Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) e f)
    (d : G.Dart) :
    (if d ∈ S then hh G S d else hh G S d - ∑ d' : G.Dart, simple_graph_nonbacktracking_transition G d d' * hh G S d')
      = (if d ∈ S then 0 else 1) := by
  have hu := Mm_det G hd S f hf hr
  have h1 : (Mm G S).mulVec ((Mm G S)⁻¹.mulVec (bb G S)) = bb G S := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := congrFun h1 d
  rw [Mm_mulVec, ← hh_eq] at h2
  exact h2

lemma hh_nonneg (hd : ∀ v : V, 2 ≤ G.degree v) (S : Set G.Dart) (f : G.Dart) (hf : f ∈ S)
    (hr : ∀ e : G.Dart, Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) e f)
    (d : G.Dart) : 0 ≤ hh G S d := by
  have a := maxp G hd S f hf hr (fun d => - hh G S d)
    (fun d hd' => by have := hh_spec G hd S f hf hr d; rw [if_pos hd', if_pos hd'] at this; linarith)
    (fun d hd' => by
      have := hh_spec G hd S f hf hr d; rw [if_neg hd', if_neg hd'] at this
      simp only [mul_neg, Finset.sum_neg_distrib]; linarith) d
  linarith

lemma hh_mono (hd : ∀ v : V, 2 ≤ G.degree v) (S : Set G.Dart) (f : G.Dart) (hf : f ∈ S)
    (hr : ∀ e : G.Dart, Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) e f)
    (d : G.Dart) : hh G S d ≤ hh G {f} d := by
  have a := maxp G hd S f hf hr (fun d => hh G S d - hh G {f} d)
    (fun d hd' => by
      have h1 := hh_spec G hd S f hf hr d; rw [if_pos hd', if_pos hd'] at h1
      have h2 := hh_nonneg G hd {f} f rfl hr d
      linarith)
    (fun d hd' => by
      have h1 := hh_spec G hd S f hf hr d; rw [if_neg hd', if_neg hd'] at h1
      have hdf : d ∉ ({f} : Set G.Dart) := fun h => hd' (by rw [Set.mem_singleton_iff] at h; rw [h]; exact hf)
      have h2 := hh_spec G hd {f} f rfl hr d; rw [if_neg hdf, if_neg hdf] at h2
      simp only [mul_sub, Finset.sum_sub_distrib]; linarith) d
  linarith

theorem main (hd : ∀ v : V, 2 ≤ G.degree v)
    (hr : ∀ e f : G.Dart, Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) e f) :
    simple_graph_nonbacktracking_vertex_hitting_kemeny_constant G ≤ 1 + simple_graph_nonbacktracking_edge_kemeny_constant G := by
  set D : ℝ := (Fintype.card G.Dart : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hsumdeg : ∑ u : V, (G.degree u : ℝ) = D := by
    rw [hD, G.dart_card_eq_sum_degrees]; push_cast; rfl
  have hInn : ∀ (v : V) (e : G.Dart), 0 ≤ hh G {d : G.Dart | d.snd = v} e := by
    intro v e
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by have := hd v; omega)
    exact hh_nonneg G hd {d : G.Dart | d.snd = v} ⟨(w, v), hw.symm⟩ rfl (fun e => hr e _) e
  have hA : ∀ u v : V, 0 ≤ ∑ e : G.Dart, (if e.fst = u then hh G {d : G.Dart | d.snd = v} e else 0) :=
    fun u v => Finset.sum_nonneg (fun e _ => by split_ifs; exact hInn v e; exact le_rfl)
  have hterm : ∀ u v : V, ((G.degree u : ℝ) / D) * simple_graph_vertex_nonbacktracking_hitting_matrix G u v * ((G.degree v : ℝ) / D)
      ≤ ((G.degree u : ℝ) + ∑ e : G.Dart, (if e.fst = u then hh G {d : G.Dart | d.snd = v} e else 0)) * ((G.degree v : ℝ) / D ^ 2) := by
    intro u v
    have hdu : (2:ℝ) ≤ G.degree u := by exact_mod_cast hd u
    have h1 : (G.degree u : ℝ) * simple_graph_vertex_nonbacktracking_hitting_matrix G u v
        ≤ (G.degree u : ℝ) + ∑ e : G.Dart, (if e.fst = u then hh G {d : G.Dart | d.snd = v} e else 0) := by
      unfold simple_graph_vertex_nonbacktracking_hitting_matrix
      split_ifs with huv
      · rw [mul_zero]; linarith [hA u v]
      · have hne : (G.degree u : ℝ) ≠ 0 := by intro h; linarith
        apply le_of_eq
        simp only [hh]
        field_simp
    have h2 : 0 ≤ (G.degree v : ℝ) / D ^ 2 := by positivity
    calc ((G.degree u : ℝ) / D) * simple_graph_vertex_nonbacktracking_hitting_matrix G u v * ((G.degree v : ℝ) / D)
        = ((G.degree u : ℝ) * simple_graph_vertex_nonbacktracking_hitting_matrix G u v) * ((G.degree v : ℝ) / D ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2
  have hkey : ∀ (e : G.Dart) (v : V), (G.degree v : ℝ) * hh G {d : G.Dart | d.snd = v} e
      ≤ ∑ f : G.Dart, (if f.snd = v then simple_graph_nonbacktracking_hitting_time G e f else 0) := by
    intro e v
    have hc : (univ.filter (fun f : G.Dart => f.snd = v)).card = G.degree v := by
      have h2 := G.dart_fst_fiber_card_eq_degree v
      rw [← h2]
      refine Finset.card_bij (fun d _ => d.symm) ?_ ?_ ?_
      · intro a ha; simpa using ha
      · intro a _ b _ h; exact SimpleGraph.Dart.symm_involutive.injective h
      · intro b hb; exact ⟨b.symm, by simpa using hb, by simp⟩
    calc (G.degree v : ℝ) * hh G {d : G.Dart | d.snd = v} e
        = ∑ f : G.Dart, (if f.snd = v then hh G {d : G.Dart | d.snd = v} e else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hc, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun f _ => by
          split_ifs with hfv
          · exact hh_mono G hd _ f hfv (fun e => hr e f) e
          · exact le_rfl)
  have e1 : ∑ u : V, ∑ v : V, (G.degree u : ℝ) * ((G.degree v : ℝ) / D ^ 2) ≤ 1 := by
    rw [← Finset.sum_mul_sum, ← Finset.sum_div, hsumdeg, ← mul_div_assoc, ← sq]
    exact div_self_le_one _
  have hAsum : ∀ v : V, ∑ u : V, ∑ e : G.Dart, (if e.fst = u then hh G {d : G.Dart | d.snd = v} e else 0)
      = ∑ e : G.Dart, hh G {d : G.Dart | d.snd = v} e := by
    intro v; rw [Finset.sum_comm]; simp
  have e2 : ∑ u : V, ∑ v : V, (∑ e : G.Dart, (if e.fst = u then hh G {d : G.Dart | d.snd = v} e else 0)) * ((G.degree v : ℝ) / D ^ 2)
      ≤ simple_graph_nonbacktracking_edge_kemeny_constant G := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hAsum, Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold simple_graph_nonbacktracking_edge_kemeny_constant
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have h3 : ∑ v : V, ∑ f : G.Dart, (if f.snd = v then simple_graph_nonbacktracking_hitting_time G e f else 0)
        = ∑ f : G.Dart, simple_graph_nonbacktracking_hitting_time G e f := by
      rw [Finset.sum_comm]; simp
    rw [← h3, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have h4 := hkey e v
    have h5 : (0:ℝ) ≤ 1 / D ^ 2 := by positivity
    calc hh G {d : G.Dart | d.snd = v} e * ((G.degree v : ℝ) / D ^ 2)
        = 1 / D ^ 2 * ((G.degree v : ℝ) * hh G {d : G.Dart | d.snd = v} e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 h5
  unfold simple_graph_nonbacktracking_vertex_hitting_kemeny_constant
  calc _ ≤ ∑ u : V, ∑ v : V, ((G.degree u : ℝ) + ∑ e : G.Dart, (if e.fst = u then hh G {d : G.Dart | d.snd = v} e else 0)) * ((G.degree v : ℝ) / D ^ 2) :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hterm u v))
    _ = ∑ u : V, ∑ v : V, (G.degree u : ℝ) * ((G.degree v : ℝ) / D ^ 2)
        + ∑ u : V, ∑ v : V, (∑ e : G.Dart, (if e.fst = u then hh G {d : G.Dart | d.snd = v} e else 0)) * ((G.degree v : ℝ) / D ^ 2) := by
        simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add e1 e2

end NbKemenyMaxp

theorem simple_graph_nonbacktracking_vertex_hitting_kemeny_le_one_add_edge_kemeny_of_reachable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ v : V, 2 ≤ G.degree v)
    (hr : ∀ e f : G.Dart, Relation.ReflTransGen (fun d₁ d₂ : G.Dart => d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm) e f) :
    simple_graph_nonbacktracking_vertex_hitting_kemeny_constant G ≤ 1 + simple_graph_nonbacktracking_edge_kemeny_constant G := by
  exact NbKemenyMaxp.main G hd hr
