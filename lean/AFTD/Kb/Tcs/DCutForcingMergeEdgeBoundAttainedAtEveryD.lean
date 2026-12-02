import AFTD.Prelude
import AFTD.Kb.Tcs.DCutFullForcingCertificateImmuneAndDensity
import AFTD.Kb.Tcs.GraphDCutForcingStep
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V

/-!
# d_cut_forcing_merge_edge_bound_attained_at_every_d

Topic: graphs   Node: 074d153a62fb

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384. For prior propagation rules see https://doi.org/10.4230/LIPIcs.IPEC.2019.19, Observation 2 and Reduction Rule 3. The closed-neighborhood version also accounts for adjacent centers. The unrestricted d=1 density bound is known from https://doi.org/10.1002/jgt.20576.

For each positive integer d there is a simple d-immune graph on 3d+2 vertices with exactly (d+1)(2d+1) edges, with a sequence of 3d+1 valid bounded-cut forcing steps from the identity labeling to a constant labeling.
-/

open Finset
open scoped Classical
noncomputable section
namespace ImmuneSharp2092
abbrev V (d : ℕ) := Fin (3*d+2)
def zero (d : ℕ) : V d := ⟨0,by omega⟩
def left (d : ℕ) : Finset (V d) := Finset.Iic (⟨d,by omega⟩ : V d)
theorem mem_left {d : ℕ} (x : V d) : x ∈ left d ↔ x.val ≤ d := Finset.mem_Iic
def graph (d : ℕ) : SimpleGraph (V d) where
  Adj x y := (x.val ≤ d ∧ d < y.val) ∨ (y.val ≤ d ∧ d < x.val)
  symm := ⟨by intro x y h; exact h.symm⟩
  loopless := ⟨by intro x; omega⟩
theorem nc (d : ℕ) : (left d).card = d+1 := Fin.card_Iic _
theorem ny (d : ℕ) : (left d)ᶜ.card = 2*d+1 := by
  have e := Finset.card_add_card_compl (left d)
  rw [nc,Fintype.card_fin] at e; omega
theorem neighbors (d : ℕ) (u : V d) :
    (graph d).neighborFinset u = if u ∈ left d then (left d)ᶜ else left d := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  by_cases h : u ∈ left d
  · rw [if_pos h,Finset.mem_compl,mem_left]
    have l := (mem_left u).mp h
    change ((u.val ≤ d ∧ d < y.val) ∨ (y.val ≤ d ∧ d < u.val)) ↔ ¬y.val ≤ d
    omega
  · rw [if_neg h,mem_left]
    have l : ¬u.val ≤ d := fun e => h ((mem_left u).mpr e)
    change ((u.val ≤ d ∧ d < y.val) ∨ (y.val ≤ d ∧ d < u.val)) ↔ y.val ≤ d
    omega
theorem edges (d : ℕ) : (graph d).edgeFinset.card = (d+1)*(2*d+1) := by
  have dl (x : V d) (hx : x ∈ left d) : (graph d).degree x = 2*d+1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,neighbors,if_pos hx,ny]
  have dr (x : V d) (hx : x ∈ (left d)ᶜ) : (graph d).degree x = d+1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,neighbors,if_neg (Finset.mem_compl.mp hx),nc]
  have e := (graph d).sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl (left d),Finset.sum_congr rfl dl,Finset.sum_congr rfl dr] at e
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,nc,ny] at e
  rw [Nat.mul_comm (2*d+1) (d+1)] at e; omega

def label (d i : ℕ) (x : V d) := if x.val ≤ i then zero d else x
theorem initial (d : ℕ) : label d 0 = id := by
  funext x; by_cases h : x.val ≤ 0
  · rw [label,if_pos h]; apply Fin.ext; change 0 = x.val; omega
  · simp [label,h]
theorem run (d i : ℕ) (hi : i < 3*d+1) : graph_d_cut_forcing_step (graph d) d (label d i) (label d (i+1)) := by
  let x : V d := ⟨i+1,by omega⟩
  let z := zero d
  have xz : x ≠ z := fun e => by have := congrArg Fin.val e; change i+1 = 0 at this; omega
  have own : label d i x = x := if_neg (by change ¬ i+1 ≤ i; omega)
  have root : label d i z = z := if_pos (Nat.zero_le i)
  refine ⟨x,z,xz,?_,?_⟩
  · funext u
    by_cases h : u.val ≤ i
    · have h' : u.val ≤ i+1 := by omega
      simp [label,h,h',z,Ne.symm xz]
    by_cases eq : u.val = i+1
    · have ux : u=x := Fin.ext eq
      subst u; simp [label,x,z]
    · have h' : ¬u.val ≤ i+1 := by omega
      have ux : u ≠ x := fun he => eq (congrArg Fin.val he)
      simp [label,h,h',ux]
  · by_cases xl : x ∈ left d
    · right
      have zl : z ∈ left d := (mem_left z).mpr (Nat.zero_le d)
      have sub : (left d)ᶜ ⊆ ImmuneMerge2092.closed (graph d) x ∩ ImmuneMerge2092.closed (graph d) z := by
        intro u hu
        rw [ImmuneMerge2092.closed,ImmuneMerge2092.closed,neighbors,neighbors,if_pos xl,if_pos zl]
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu,Finset.mem_insert_of_mem hu⟩
      exact ⟨x,z,own,root,(ny d).symm.le.trans (Finset.card_le_card sub)⟩
    · left
      have di : d ≤ i := by have nv := (mem_left x).not.mp xl; change ¬i+1 ≤ d at nv; omega
      have sub : left d ⊆ ((graph d).neighborFinset x).filter (fun u => label d i u = z) := by
        intro u hu
        rw [neighbors,if_neg xl]
        exact Finset.mem_filter.mpr ⟨hu,if_pos (((mem_left u).mp hu).trans di)⟩
      exact ⟨x,own,(nc d).symm.le.trans (Finset.card_le_card sub)⟩
end ImmuneSharp2092
end

open scoped Classical in
theorem d_cut_forcing_merge_edge_bound_attained_at_every_d (d : ℕ) (hd : 1 ≤ d) :
    ∃ (G : SimpleGraph (Fin (3*d+2))) (f : ℕ → Fin (3*d+2) → Fin (3*d+2)),
      G.edgeFinset.card = (d+1)*(2*d+1) ∧ graph_is_d_immune G d ∧
      f 0 = id ∧ (∀ i < 3*d+1, graph_d_cut_forcing_step G d (f i) (f (i+1))) ∧
      ∃ v, ∀ x, f (3*d+1) x = v := by
  have last : ∃ v, ∀ x, ImmuneSharp2092.label d (3*d+1) x = v :=
    ⟨ImmuneSharp2092.zero d,fun x => if_pos (by have := x.isLt; omega)⟩
  have established := d_cut_full_forcing_certificate_immune_and_density (ImmuneSharp2092.graph d) d hd
    (3*d+1) (ImmuneSharp2092.label d) (ImmuneSharp2092.initial d) (ImmuneSharp2092.run d) last
  exact ⟨_,_,ImmuneSharp2092.edges d,established.1,ImmuneSharp2092.initial d,ImmuneSharp2092.run d,last⟩
