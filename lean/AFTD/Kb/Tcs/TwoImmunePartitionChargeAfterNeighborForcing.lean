import AFTD.Prelude
import AFTD.Kb.Tcs.DCutForcingMergesSharpEdgeBound
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphIsDCut

/-!
# two_immune_partition_charge_after_neighbor_forcing

Topic: graphs   Node: 1c824dfb57c7

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384.

For a 2-immune finite simple graph partitioned into at least two occupied labels, suppose no vertex sees three neighbors in any one foreign label. Its charge, the number of ordered crossings plus six times the total number of labels seen in the closed neighborhoods, is at least six times the number of vertices plus twenty-one times the number of occupied labels.
-/

open Finset
open scoped Classical
noncomputable section
namespace ImmuneResidual2092
open ImmuneMerge2092
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem representative (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (f : V → V)
    (many : 2 ≤ (Finset.univ.image f).card)
    (sat : ∀ x c, f x ≠ c → ((G.neighborFinset x).filter (fun j => f j = c)).card ≤ 2)
    {c : V} (hc : c ∈ Finset.univ.image f) : ∃ x, f x = c ∧ 3 ≤ (cross G f x).card := by
  classical
  by_contra! fail
  let T := Finset.univ.filter (fun u => f u = c)
  obtain ⟨v,_,vc⟩ := Finset.mem_image.mp hc
  have diff : ¬Finset.univ.image f ⊆ {c} := by
    intro h; have l := Finset.card_le_card h; simp only [Finset.card_singleton] at l; omega
  obtain ⟨b,bc,bn⟩ := Finset.not_subset.mp diff
  obtain ⟨w,_,wb⟩ := Finset.mem_image.mp bc
  apply imm
  refine ⟨T,⟨v,by simp [T,vc]⟩,⟨w,by simpa [T,wb] using bn⟩,?_,?_⟩
  · intro x hx
    have eq : f x = c := (Finset.mem_filter.mp hx).2
    have e : G.neighborFinset x \ T = cross G f x := by ext j; simp [T,cross,eq]
    rw [e]; have := fail x eq; omega
  · intro x hx
    have ne : f x ≠ c := by simpa [T] using hx
    have e : G.neighborFinset x ∩ T = (G.neighborFinset x).filter (fun j => f j = c) := by
      ext j; simp [T]
    rw [e]; exact sat x c ne
end ImmuneResidual2092
end

open scoped Classical in
theorem two_immune_partition_charge_after_neighbor_forcing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (f : V → V)
    (many : 2 ≤ (Finset.univ.image f).card)
    (sat : ∀ x c, f x ≠ c → ((G.neighborFinset x).filter (fun j => f j = c)).card ≤ 2) :
    6*Fintype.card V + 21*(Finset.univ.image f).card ≤ ImmuneMerge2092.weight G 2 f := by
  classical
  let C := Finset.univ.image f
  let r (c : V) : V := if hc : c ∈ C then (ImmuneResidual2092.representative G imm f many sat hc).choose else c
  have good (c : V) (hc : c ∈ C) : f (r c) = c ∧ 3 ≤ (ImmuneMerge2092.cross G f (r c)).card := by
    simpa only [r,dif_pos hc] using (ImmuneResidual2092.representative G imm f many sat hc).choose_spec
  let X := fun c => ImmuneMerge2092.cross G f (r c)
  have lb := Finset.sum_le_sum (s := C) (f := fun _ => 3) (g := fun c => (X c).card) (fun c hc => (good c hc).2)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at lb
  have inj : Set.InjOn r (C : Set V) := by
    intro i hi j hj eq; exact (good i hi).1.symm.trans ((congrArg f eq).trans (good j hj).1)
  have crossle : (∑ c ∈ C, (X c).card) ≤ ImmuneMerge2092.crossing G f := by
    have l := Finset.sum_le_sum_of_subset (Finset.subset_univ (C.image r)) (f := fun u => (ImmuneMerge2092.cross G f u).card)
    rw [Finset.sum_image (fun a ha b hb eq => inj ha hb eq)] at l
    exact l
  let A := fun u => (ImmuneMerge2092.colors G f u).erase (f u)
  have col (u : V) : (∑ c ∈ C, (if u ∈ X c then 1 else 0 : ℕ)) ≤ (A u).card := by
    rw [Finset.sum_boole]
    apply Finset.card_le_card
    intro c hc
    obtain ⟨cc,ux⟩ := Finset.mem_filter.mp hc
    have ue := Finset.mem_filter.mp ux
    have eq := (good c cc).1
    refine Finset.mem_erase.mpr ⟨?_,?_⟩
    · intro bad; exact ue.2 (bad.symm.trans eq.symm)
    · rw [← eq]
      exact ImmuneMerge2092.color_hit G f (Finset.mem_insert_of_mem ue.1)
  have visiblele : (∑ c ∈ C, (X c).card) ≤ ∑ u, (A u).card := by
    have l := Finset.sum_le_sum (s := Finset.univ) (fun u _ => col u)
    rw [Finset.sum_comm] at l
    simpa only [Finset.sum_boole,Nat.cast_id,Finset.filter_mem_eq_inter,Finset.univ_inter] using l
  have vl (u : V) : (A u).card+1 = (ImmuneMerge2092.colors G f u).card :=
    Finset.card_erase_add_one (Finset.mem_image_of_mem f (Finset.mem_insert_self _ _))
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => vl u)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at e
  change (∑ u, (A u).card) + Fintype.card V = ImmuneMerge2092.visible G f at e
  change 6*Fintype.card V + 21*C.card ≤ (2-1)*ImmuneMerge2092.crossing G f + 2*(2+1)*ImmuneMerge2092.visible G f
  omega
