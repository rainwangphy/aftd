import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_diamond_with_one_distinct_cubic_exit_has_three_equal_exits

Topic: graphs   Node: 87b72bdba2eb

Provenance: helper lemma. Original partial work toward Question 1 of arXiv:2611.26556 (OP-2092).

In a 2-immune simple graph, suppose two adjacent vertices of degree at most four share two cubic neighbors. Each of these four vertices has a specified remaining neighbor. If the remaining neighbor at one cubic vertex differs from the other three exits, all three of those exits coincide.
-/

open Finset
open scoped Classical
noncomputable section
namespace DiamondPorts2092
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem external_three (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (n : 5≤Fintype.card V)
    {v w x y : V} (vw : G.Adj v w) (vx : G.Adj v x) (vy : G.Adj v y) (wx : G.Adj w x) (wy : G.Adj w y)
    (xy : x≠y) (dv : G.degree v≤5) (dw : G.degree w≤5) (dx : G.degree x≤4) (dy : G.degree y≤4) :
    ∃ z∉({v,w,x,y} : Finset V), 3≤(G.neighborFinset z ∩ {v,w,x,y}).card := by
  classical
  let A : Finset V := {v,w,x,y}
  have sz : A.card=4 := by simp [A,vw.ne,vx.ne,vy.ne,wx.ne,wy.ne,xy]
  by_contra! no
  apply imm
  refine ⟨A,ImmuneShore2092.small_side G ⟨v,by simp [A]⟩ (by omega) ?_ (fun z h => Nat.le_of_lt_succ (no z h))⟩
  intro i hi
  have all : i=v ∨ i=w ∨ i=x ∨ i=y := by simpa [A] using hi
  have bound {u : V} {B : Finset V} (cover : ∀ t∈B,G.Adj u t ∧ t∈A) :
      B.card ≤ (G.neighborFinset u ∩ A).card := Finset.card_le_card (by
    intro t ht; obtain ⟨adj,mem⟩ := cover t ht
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,mem⟩)
  rcases all with rfl|rfl|rfl|rfl
  · have cover := bound (u := i) (B := {w,x,y}) (by
      intro t ht; simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> simp_all [A])
    simp [wx.ne,wy.ne,xy] at cover; omega
  · have cover := bound (u := i) (B := {v,x,y}) (by
      intro t ht; simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> simp_all [A,vw.symm])
    simp [vx.ne,vy.ne,xy] at cover; omega
  · have cover := bound (u := i) (B := {v,w}) (by
      intro t ht; simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp_all [A,vx.symm,wx.symm])
    simp [vw.ne] at cover; omega
  · have cover := bound (u := i) (B := {v,w}) (by
      intro t ht; simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp_all [A,vy.symm,wy.symm])
    simp [vw.ne] at cover; omega

end DiamondPorts2092
end

set_option maxHeartbeats 800000 in
open scoped Classical in
theorem two_immune_diamond_with_one_distinct_cubic_exit_has_three_equal_exits {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (n : 5≤Fintype.card V)
    {v w x y p q r t : V} (vw : G.Adj v w) (vx : G.Adj v x) (vy : G.Adj v y) (wx : G.Adj w x) (wy : G.Adj w y)
    (xy : x≠y) (a : G.neighborFinset v={w,x,y,p}) (b : G.neighborFinset w={v,x,y,q})
    (c : G.neighborFinset x={v,w,r}) (d : G.neighborFinset y={v,w,t})
    (tp : t≠p) (tq : t≠q) (tr : t≠r) : p=q ∧ p=r := by
  classical
  have four (a b c d : V) : ({a,b,c,d} : Finset V).card≤4 := by
    have h1 := Finset.card_insert_le a ({b,c,d} : Finset V)
    have h2 := Finset.card_insert_le b ({c,d} : Finset V)
    have h3 := Finset.card_insert_le c ({d} : Finset V)
    simp only [Finset.card_singleton] at h3; omega
  have s3 (a b c : V) : ({a,b,c} : Finset V).card≤3 := by
    have h1 := Finset.card_insert_le a ({b,c} : Finset V)
    have h2 := Finset.card_insert_le b ({c} : Finset V)
    simp only [Finset.card_singleton] at h2; omega
  have dv := four w x y p; have dw := four v x y q; have dx := s3 v w r; have dy := s3 v w t
  rw [← a,G.card_neighborFinset_eq_degree] at dv
  rw [← b,G.card_neighborFinset_eq_degree] at dw
  rw [← c,G.card_neighborFinset_eq_degree] at dx
  rw [← d,G.card_neighborFinset_eq_degree] at dy
  obtain ⟨z,zo,high⟩ := DiamondPorts2092.external_three G imm n vw vx vy wx wy xy (by omega) (by omega) (by omega) (by omega)
  have away : z≠v ∧ z≠w ∧ z≠x ∧ z≠y := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using zo
  have zv (h : G.Adj z v) : z=p := by
    have k := (G.mem_neighborFinset _ _).mpr h.symm; rw [a] at k; simpa [away.2.1,away.2.2.1,away.2.2.2] using k
  have zw (h : G.Adj z w) : z=q := by
    have k := (G.mem_neighborFinset _ _).mpr h.symm; rw [b] at k; simpa [away.1,away.2.2.1,away.2.2.2] using k
  have zx (h : G.Adj z x) : z=r := by
    have k := (G.mem_neighborFinset _ _).mpr h.symm; rw [c] at k; simpa [away.1,away.2.1] using k
  have zy (h : G.Adj z y) : z=t := by
    have k := (G.mem_neighborFinset _ _).mpr h.symm; rw [d] at k; simpa [away.1,away.2.1] using k
  have distinct (i j k l : V) (ne : k≠l) (az : G.Adj z i → False) (bz : G.Adj z j → False)
      (eq : ({v,w,x,y} : Finset V)={i,j,k,l}) : False := by
    rw [eq] at high
    have sub : G.neighborFinset z ∩ {i,j,k,l} ⊆ {k,l} := by
      intro u hu; obtain ⟨adj,h⟩ := Finset.mem_inter.mp hu
      have au := (G.mem_neighborFinset _ _).mp adj
      simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
      rcases h with rfl|rfl|h; exact False.elim (az au); exact False.elim (bz au); exact h
    have lo := Finset.card_le_card sub; simp [ne] at lo; omega
  by_cases zt : z=t
  · exact False.elim (distinct v w x y xy (fun h => tp (zt.symm.trans (zv h))) (fun h => tq (zt.symm.trans (zw h))) rfl)
  have ny : ¬G.Adj z y := fun h => zt (zy h)
  have av : G.Adj z v := by by_contra h; exact distinct v y w x wx.ne h ny (by ext u; simp; tauto)
  have aw : G.Adj z w := by by_contra h; exact distinct w y v x vx.ne h ny (by ext u; simp; tauto)
  have ax : G.Adj z x := by by_contra h; exact distinct x y v w vw.ne h ny (by ext u; simp; tauto)
  exact ⟨(zv av).symm.trans (zw aw),(zv av).symm.trans (zx ax)⟩
