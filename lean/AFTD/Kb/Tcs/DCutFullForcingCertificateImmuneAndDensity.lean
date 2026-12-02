import AFTD.Prelude
import AFTD.Kb.Tcs.GraphDCutForcingStep
import AFTD.Kb.Tcs.DCutForcingMergesSharpEdgeBound
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphHasDCut

/-!
# d_cut_full_forcing_certificate_immune_and_density

Topic: graphs   Node: 663f26b9e7ba

Provenance: original. Related work: OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384. For prior propagation rules see https://doi.org/10.4230/LIPIcs.IPEC.2019.19, Observation 2 and Reduction Rule 3. The closed-neighborhood version also accounts for adjacent centers. The unrestricted d=1 density bound is known from https://doi.org/10.1002/jgt.20576.

Let V be a finite vertex type with decidable equality, G a simple graph on V, and d a positive integer. Suppose a natural-number-indexed sequence of vertex labelings starts from the identity, each of its first k transitions merges two distinct labels according to graph_d_cut_forcing_step, and at step k all vertices have the same label. Then G has no degree-d cut and (d+1)(2d+1)(|V|−1) ≤ (3d+1)|E(G)|, using natural subtraction.
-/

open Finset
open scoped Classical
noncomputable section
namespace ImmuneMerge2092
variable {V : Type*} [Fintype V] [DecidableEq V]
def opposite (G : SimpleGraph V) (S : Finset V) (x : V) :=
  (G.neighborFinset x).filter (fun u => ¬(u ∈ S ↔ x ∈ S))

theorem oppBound {G : SimpleGraph V} {d : ℕ} {S : Finset V} (cut : graph_is_d_cut G d S) (x : V) :
    (opposite G S x).card ≤ d := by
  by_cases h : x ∈ S
  · have eq : opposite G S x = G.neighborFinset x \ S := by ext u; simp [opposite,h]
    rw [eq]; exact cut.2.2.1 x h
  · have eq : opposite G S x = G.neighborFinset x ∩ S := by ext u; simp [opposite,h]
    rw [eq]; exact cut.2.2.2 x (Finset.mem_compl.mpr h)

theorem closed_opp_bound {G : SimpleGraph V} {d : ℕ} {S : Finset V}
    (cut : graph_is_d_cut G d S) {x y : V} (bad : ¬(x ∈ S ↔ y ∈ S)) :
    (closed G x ∩ closed G y).card ≤ 2*d := by
  have sub : closed G x ∩ closed G y ⊆ opposite G S x ∪ opposite G S y := by
    intro u hu
    obtain ⟨ux,uy⟩ := Finset.mem_inter.mp hu
    by_cases hx : u ∈ S ↔ x ∈ S
    · have hy : ¬(u ∈ S ↔ y ∈ S) := fun h => bad (hx.symm.trans h)
      have ne : u ≠ y := fun eq => hy (eq ▸ Iff.rfl)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp uy).resolve_left ne,hy⟩)
    · have ne : u ≠ x := fun eq => hx (eq ▸ Iff.rfl)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp ux).resolve_left ne,hx⟩)
  have l := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have e := oppBound cut x; have f := oppBound cut y
  omega

def respects (S : Finset V) (f : V → V) := ∀ x y, f x = f y → (x ∈ S ↔ y ∈ S)
theorem preserve {G : SimpleGraph V} {d : ℕ} {S : Finset V} (cut : graph_is_d_cut G d S)
    {f g : V → V} (ok : respects S f) (move : graph_d_cut_forcing_step G d f g) : respects S g := by
  classical
  change ∃ a b, a ≠ b ∧ g = ImmuneMerge2092.merge a b ∘ f ∧ _ at move
  obtain ⟨a,b,ab,rfl,reason⟩ := move
  have glue (u v : V) (hu : f u = a) (hv : f v = b) : u ∈ S ↔ v ∈ S := by
    rcases reason with ⟨x,hx,large⟩ | ⟨x,y,hx,hy,large⟩
    · have ux := ok u x (hu.trans hx.symm)
      apply ux.trans
      by_contra bad
      have sub : (G.neighborFinset x).filter (fun i => f i = b) ⊆ opposite G S x := by
        intro j hj
        obtain ⟨jn,jb⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨jn,fun e => bad (e.symm.trans (ok j v (jb.trans hv.symm)))⟩
      have l := large.trans ((Finset.card_le_card sub).trans (oppBound cut x))
      omega
    · apply (ok u x (hu.trans hx.symm)).trans
      apply Iff.trans _ (ok y v (hy.trans hv.symm))
      by_contra bad
      have e := closed_opp_bound cut bad
      change 2*d+1 ≤ (closed G x ∩ closed G y).card at large
      omega
  intro u v h
  by_cases ua : f u = a <;> by_cases va : f v = a
  · exact ok u v (ua.trans va.symm)
  · have vb : f v = b := by simpa [merge,Function.comp_def,ua,va] using h.symm
    exact glue _ _ ua vb
  · have ub : f u = b := by simpa [merge,Function.comp_def,ua,va] using h
    exact (glue _ _ va ub).symm
  · apply ok u v; simpa [merge,Function.comp_def,ua,va] using h

theorem labels (f : V → V) (a b : V) :
    (Finset.univ.image f).card ≤ (Finset.univ.image (merge a b ∘ f)).card + 1 := by
  let I := Finset.univ.image f
  have sub : I ⊆ insert a (Finset.univ.image (merge a b ∘ f)) := by
    intro t ht
    by_cases ta : t = a
    · simp [ta]
    · obtain ⟨u,_,hu⟩ := Finset.mem_image.mp ht
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,by simp [merge,hu,ta]⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
end ImmuneMerge2092
end

open scoped Classical in
theorem d_cut_full_forcing_certificate_immune_and_density {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (f : ℕ → V → V)
    (initial : f 0 = id) (steps : ∀ i < k, graph_d_cut_forcing_step G d (f i) (f (i+1)))
    (final : ∃ v, ∀ x, f k x = v) :
    graph_is_d_immune G d ∧ (d+1)*(2*d+1)*(Fintype.card V - 1) ≤ (3*d+1)*G.edgeFinset.card := by
  classical
  obtain ⟨v,hv⟩ := final
  constructor
  · rintro ⟨S,cut⟩
    have keep (i : ℕ) (hi : i ≤ k) : ImmuneMerge2092.respects S (f i) := by
      induction i with
      | zero => rw [initial]; intro x y eq; change x = y at eq; rw [eq]
      | succ i ih => exact ImmuneMerge2092.preserve cut (ih (by omega)) (steps i (by omega))
    obtain ⟨x,hx⟩ := cut.1
    obtain ⟨y,hy⟩ := cut.2.1
    exact (Finset.mem_compl.mp hy) ((keep k (by omega) x y ((hv x).trans (hv y).symm)).mp hx)
  · have count (i : ℕ) (hi : i ≤ k) : Fintype.card V ≤ (Finset.univ.image (f i)).card + i := by
      induction i with
      | zero => simp [initial]
      | succ i ih =>
        have h := ih (by omega)
        obtain ⟨a,b,_,eq,_⟩ := steps i (by omega)
        change f (i+1) = ImmuneMerge2092.merge a b ∘ f i at eq
        rw [eq]; have := ImmuneMerge2092.labels (f i) a b; omega
    have sub : Finset.univ.image (f k) ⊆ {v} := by
      intro x hx; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      simp [hv]
    have c := Finset.card_le_card sub
    simp only [Finset.card_singleton] at c
    have m := count k (by omega)
    exact (Nat.mul_le_mul_left ((d+1)*(2*d+1)) (by omega : Fintype.card V - 1 ≤ k)).trans
      (d_cut_forcing_merges_sharp_edge_bound G d hd k f initial steps)
