import AFTD.Prelude
import AFTD.Kb.Tcs.GraphDCutForcingStep
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.C

/-!
# d_cut_forcing_merges_sharp_edge_bound

Topic: graphs   Node: 01ae1dbefdfe

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384. For prior propagation rules see https://doi.org/10.4230/LIPIcs.IPEC.2019.19, Observation 2 and Reduction Rule 3. The closed-neighborhood version also accounts for adjacent centers. The unrestricted d=1 density bound is known from https://doi.org/10.1002/jgt.20576.

Let d be a positive integer. In a finite simple graph with m edges, take any sequence of vertex labelings starting from the identity. If its first k transitions are bounded-cut forcing steps, then (d+1)(2d+1)k ≤ (3d+1)m.
-/

open Finset
open scoped Classical
noncomputable section
namespace ImmuneMerge2092
variable {V : Type*} [Fintype V] [DecidableEq V]
def merge (a b v : V) := if v = a then b else v
abbrev closed (G : SimpleGraph V) (x : V) := insert x (G.neighborFinset x)
def colors (G : SimpleGraph V) (f : V → V) (x : V) := (closed G x).image f
def cross (G : SimpleGraph V) (f : V → V) (x : V) := (G.neighborFinset x).filter (fun y => f y ≠ f x)
def visible (G : SimpleGraph V) (f : V → V) := ∑ x, (colors G f x).card
def crossing (G : SimpleGraph V) (f : V → V) := ∑ x, (cross G f x).card
def weight (G : SimpleGraph V) (d : ℕ) (f : V → V) :=
  (d-1)*crossing G f + 2*(d+1)*visible G f

theorem closed_sym (G : SimpleGraph V) (x y : V) : x ∈ closed G y ↔ y ∈ closed G x := by
  simp only [closed,Finset.mem_insert,SimpleGraph.mem_neighborFinset]; grind [G.adj_comm]
theorem color_hit (G : SimpleGraph V) (f : V → V) {x y : V} (h : x ∈ closed G y) : f y ∈ colors G f x :=
  Finset.mem_image_of_mem _ ((closed_sym G x y).mp h)

omit [Fintype V] in
theorem cardinal_drop (A : Finset V) (a b : V) (ab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    (A.image (merge a b)).card + 1 ≤ A.card := by
  have le := Finset.card_image_le (s := A) (f := merge a b)
  by_contra! fail
  have inj := Finset.injOn_of_card_image_eq (by omega : (A.image (merge a b)).card = A.card)
  exact ab (inj ha hb (by simp [merge]))
theorem charge (P Q : V → ℕ) (T : Finset V) (weak : ∀ u, Q u ≤ P u)
    (drop : ∀ u ∈ T, Q u + 1 ≤ P u) : (∑ u, Q u) + T.card ≤ ∑ u, P u := by
  have b := Finset.sum_le_sum (s := Finset.univ) (f := fun u => Q u + (if u ∈ T then 1 else 0))
    (g := P) (by
      intro u _
      by_cases hu : u ∈ T
      · simpa [hu] using drop u hu
      · simpa [hu] using weak u)
  simpa [Finset.sum_add_distrib] using b

theorem vis_gain (G : SimpleGraph V) (f : V → V) (a b : V) (ab : a ≠ b) (T : Finset V)
    (hit : ∀ u ∈ T, a ∈ colors G f u ∧ b ∈ colors G f u) :
    visible G (merge a b ∘ f) + T.card ≤ visible G f := by
  have eq (u : V) : colors G (merge a b ∘ f) u = (colors G f u).image (merge a b) := by
    simp [colors,Finset.image_image,Function.comp_def]
  exact charge _ _ T (fun u => by rw [eq]; exact Finset.card_image_le)
    (fun u hu => by rw [eq]; exact cardinal_drop _ a b ab (hit u hu).1 (hit u hu).2)

theorem cross_sub (G : SimpleGraph V) (f g : V → V) (x : V) : cross G (g ∘ f) x ⊆ cross G f x := by
  intro y h
  obtain ⟨adj,ne⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨adj,fun e => ne (congrArg g e)⟩

theorem direct_gain (G : SimpleGraph V) (f : V → V) (a b : V) (ab : a ≠ b)
    (x : V) (hx : f x = a) (T : Finset V)
    (hit : ∀ y ∈ T, G.Adj x y ∧ f y = b) (tn : T.Nonempty) :
    crossing G (merge a b ∘ f) + 2*T.card ≤ crossing G f ∧
    visible G (merge a b ∘ f) + (T.card+1) ≤ visible G f := by
  classical
  let g := merge a b ∘ f
  have miss : x ∉ T := fun h => (hit x h).1.ne rfl
  let D := fun u => cross G f u \ cross G g u
  have crossLost {u v : V} (uv : G.Adj u v) (diff : f v ≠ f u) (same : g v = g u) : v ∈ D u := by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,diff⟩,
      fun h => (Finset.mem_filter.mp h).2 same⟩
  have sg (u : V) (hu : u ∈ T) : g u = g x := by simp [g,Function.comp_def,merge,hx,(hit u hu).2]
  have df (u : V) (hu : u ∈ T) : f u ≠ f x := by rw [hx,(hit u hu).2]; exact ab.symm
  have tx : T ⊆ D x := fun u hu => crossLost (hit u hu).1 (df u hu) (sg u hu)
  have dt (u : V) (hu : u ∈ T) : 1 ≤ (D u).card :=
    Finset.card_pos.mpr ⟨x,crossLost (hit u hu).1.symm (df u hu).symm (sg u hu).symm⟩
  have sumT := Finset.sum_le_sum (s := T) (f := fun _ => 1) (g := fun u => (D u).card) dt
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at sumT
  have sub := Finset.sum_le_sum_of_subset (Finset.subset_univ (insert x T)) (f := fun u => (D u).card)
  rw [Finset.sum_insert miss] at sub
  have dsum (u : V) : (D u).card + (cross G g u).card = (cross G f u).card := by
    exact (Finset.card_sdiff_add_card_eq_card (cross_sub G f (merge a b) u))
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => dsum u)
  rw [Finset.sum_add_distrib] at total
  have dx := Finset.card_le_card tx
  refine ⟨?_,?_⟩
  · change (∑ u, (cross G g u).card) + _ ≤ ∑ u, (cross G f u).card
    omega
  · rw [← Finset.card_insert_of_notMem miss]
    apply vis_gain G f a b ab
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|ut
    · obtain ⟨y,yt⟩ := tn
      exact ⟨hx ▸ Finset.mem_image_of_mem f (Finset.mem_insert_self _ _),
        (hit y yt).2 ▸ Finset.mem_image_of_mem f (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr (hit y yt).1))⟩
    · exact ⟨hx ▸ color_hit G f (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr (hit u ut).1)),
        (hit u ut).2 ▸ Finset.mem_image_of_mem f (Finset.mem_insert_self _ _)⟩


theorem drop (G : SimpleGraph V) (d : ℕ) (hd : 1 ≤ d) {f g : V → V} (h : graph_d_cut_forcing_step G d f g) :
    weight G d g + 2*(d+1)*(2*d+1) ≤ weight G d f := by
  change ∃ a b, a ≠ b ∧ g = merge a b ∘ f ∧ _ at h
  obtain ⟨a,b,ab,rfl,h⟩ := h
  rcases h with ⟨x,hx,large⟩ | ⟨x,y,hx,hy,large⟩
  · let T := (G.neighborFinset x).filter (fun y => f y = b)
    have hT : d+1 ≤ T.card := large
    obtain ⟨c,v⟩ := direct_gain G f a b ab x hx T
      (fun y hy => ⟨(G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩)
      (Finset.card_pos.mp (by omega))
    have cx : crossing G (merge a b ∘ f) + 2*(d+1) ≤ crossing G f := by omega
    have vx : visible G (merge a b ∘ f) + (d+2) ≤ visible G f := by omega
    have w1 := Nat.mul_le_mul_left (d-1) cx
    have w2 := Nat.mul_le_mul_left (2*(d+1)) vx
    have eq : (d-1)*(2*(d+1)) + 2*(d+1)*(d+2) = 2*(d+1)*(2*d+1) := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
    rw [Nat.mul_add] at w1 w2
    unfold weight
    omega
  · change 2*d+1 ≤ (closed G x ∩ closed G y).card at large
    have v := vis_gain G f a b ab (closed G x ∩ closed G y) (by
      intro u hu
      exact ⟨hx ▸ color_hit G f (Finset.mem_inter.mp hu).1,hy ▸ color_hit G f (Finset.mem_inter.mp hu).2⟩)
    have c := Finset.sum_le_sum (s := Finset.univ)
      (fun u _ => Finset.card_le_card (cross_sub G f (merge a b) u))
    have cx := Nat.mul_le_mul_left (d-1) c
    have vx := Nat.mul_le_mul_left (2*(d+1)) (show visible G (merge a b ∘ f) + (2*d+1) ≤ visible G f by omega)
    rw [Nat.mul_add] at vx
    unfold weight crossing at *; omega

theorem initial (G : SimpleGraph V) (d : ℕ) (hd : 1 ≤ d) :
    weight G d id = 2*(3*d+1)*G.edgeFinset.card + 2*(d+1)*Fintype.card V := by
  have cr (u : V) : cross G id u = G.neighborFinset u := Finset.filter_true_of_mem (fun v hv => ((G.mem_neighborFinset _ _).mp hv).ne.symm)
  have vi (u : V) : (colors G id u).card = G.degree u + 1 := by
    simp [colors,closed,SimpleGraph.card_neighborFinset_eq_degree]
  unfold weight crossing visible
  simp_rw [cr,SimpleGraph.card_neighborFinset_eq_degree,vi]
  rw [Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]; ring

theorem floor_weight (G : SimpleGraph V) (d : ℕ) (f : V → V) :
    2*(d+1)*Fintype.card V ≤ weight G d f := by
  have pos (u : V) : 1 ≤ (colors G f u).card := Finset.card_pos.mpr
    ⟨f u,Finset.mem_image_of_mem f (Finset.mem_insert_self _ _)⟩
  have l := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1) (g := fun u => (colors G f u).card)
    (fun u _ => pos u)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at l
  exact (Nat.mul_le_mul_left (2*(d+1)) l).trans (Nat.le_add_left _ _)
end ImmuneMerge2092
end

open scoped Classical in
theorem d_cut_forcing_merges_sharp_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (f : ℕ → V → V)
    (initial : f 0 = id) (steps : ∀ i < k, graph_d_cut_forcing_step G d (f i) (f (i+1))) :
    (d+1)*(2*d+1)*k ≤ (3*d+1)*G.edgeFinset.card := by
  have decrease (i : ℕ) (hi : i ≤ k) :
      ImmuneMerge2092.weight G d (f i) + (2*(d+1)*(2*d+1))*i ≤ ImmuneMerge2092.weight G d (f 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih (by omega)
      have l := ImmuneMerge2092.drop G d hd (steps i (by omega))
      rw [Nat.mul_succ]; omega
  have top := decrease k (by omega)
  have bot := ImmuneMerge2092.floor_weight G d (f k)
  rw [initial,ImmuneMerge2092.initial G d hd] at top
  have e : 2*(d+1)*(2*d+1)*k = 2*((d+1)*(2*d+1)*k) := by ring
  have m : 2*(3*d+1)*G.edgeFinset.card = 2*((3*d+1)*G.edgeFinset.card) := by ring
  rw [e,m] at top; omega
