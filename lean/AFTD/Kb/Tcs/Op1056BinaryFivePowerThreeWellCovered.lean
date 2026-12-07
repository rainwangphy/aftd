import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056EdistEqHammingDist
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.V

/-!
# op1056_binary_five_power_three_well_covered

Topic: combinatorics   Node: 99f6c9d0d1b6

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; finite counterexample to an earlier-failure power strengthening.

The third power of the Cartesian product of five two-vertex complete graphs is well-covered.
-/

namespace WCPBinaryFive
abbrev V := Fin 5 → Fin 2

def shift (a x : V) : V := fun i => a i + x i

theorem shift_injective (a : V) : Function.Injective (shift a) := by
  intro x y h
  funext i
  have e := congrFun h i
  dsimp [shift] at e
  have ha := a i
  have hx := x i
  have hy := y i
  fin_cases ha <;> fin_cases hx <;> fin_cases hy <;> simp_all

theorem shift_self (x : V) : shift x x = 0 := by
  funext i
  apply Fin.ext
  change ((x i).val+(x i).val)%2=0
  have hx := (x i).isLt
  omega

theorem shift_dist (a x y : V) : hammingDist (shift a x) (shift a y) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [shift]
  have ha := a i
  have hx := x i
  have hy := y i
  fin_cases ha <;> fin_cases hx <;> fin_cases hy <;> simp_all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem zero_three : ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y →
    hammingDist x 0 ≤ 3 ∨ hammingDist y 0 ≤ 3 ∨ hammingDist x y ≤ 3 := by
  decide

theorem triple (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    hammingDist x y ≤ 3 ∨ hammingDist x z ≤ 3 ∨ hammingDist y z ≤ 3 := by
  have sx : shift x y ≠ 0 := by
    rw [← shift_self x]
    exact (shift_injective x).ne hxy.symm
  have sz : shift x z ≠ 0 := by
    rw [← shift_self x]
    exact (shift_injective x).ne hxz.symm
  have sne : shift x y ≠ shift x z := (shift_injective x).ne hyz
  have h := zero_three (shift x y) (shift x z) sx sz sne
  rw [← shift_self x, shift_dist, shift_dist, shift_dist] at h
  simpa only [hammingDist_comm] using h

end WCPBinaryFive

namespace WCPBinaryFive

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem antipode_dist : ∀ x : V, hammingDist x (fun i => x i+1) = 5 := by
  decide

end WCPBinaryFive
open WCPBinaryFive

theorem op1056_binary_five_power_three_well_covered :
    simple_graph_is_well_covered
      (simple_graph_power (cartesian_product_complete_graphs (fun _ : Fin 5 => 2)) 3) := by
  classical
  let G := simple_graph_power (cartesian_product_complete_graphs (fun _ : Fin 5 => 2)) 3
  have adj (x y : V) : G.Adj x y ↔ x ≠ y ∧ hammingDist x y ≤ 3 := by
    change (x ≠ y ∧ (cartesian_product_complete_graphs (fun _ : Fin 5 => 2)).edist x y ≤ ((3:ℕ):ℕ∞)) ↔ _
    rw [op1056_edist_eq_hamming_dist, ENat.natCast_le_natCast]
  have size (S : Finset V) (max : Maximal (fun T : Finset V => G.IsIndepSet (T : Set V)) S) : S.card=2 := by
    have upper : S.card ≤ 2 := by
      by_contra! h
      obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := Finset.two_lt_card.mp h
      have huv : 3 < hammingDist u v := by
        by_contra! d
        exact max.1 hu hv uv ((adj u v).mpr ⟨uv,d⟩)
      have huw : 3 < hammingDist u w := by
        by_contra! d
        exact max.1 hu hw uw ((adj u w).mpr ⟨uw,d⟩)
      have hvw : 3 < hammingDist v w := by
        by_contra! d
        exact max.1 hv hw vw ((adj v w).mpr ⟨vw,d⟩)
      rcases triple u v w uv uw vw with d|d|d <;> omega
    have nonempty : S.Nonempty := by
      by_contra hn
      have empty : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      let z : V := 0
      have ind : G.IsIndepSet (({z} : Finset V) : Set V) := by
        intro u hu v hv ne edge
        have eu : u=z := by simpa using hu
        have ev : v=z := by simpa using hv
        exact ne (eu.trans ev.symm)
      have sub : S ⊆ ({z} : Finset V) := by simp [empty]
      have mem := max.2 ind sub (by simp : z ∈ ({z} : Finset V))
      simpa [empty] using mem
    have lower : 2 ≤ S.card := by
      by_contra! h
      have positive := Finset.card_pos.mpr nonempty
      have eq : S.card=1 := by omega
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp eq
      let y : V := fun i => x i+1
      have dist : hammingDist x y = 5 := antipode_dist x
      have notadj : ¬G.Adj x y := by
        intro e
        have h := ((adj x y).mp e).2
        omega
      have ind : G.IsIndepSet (({x,y} : Finset V) : Set V) := by
        intro u hu v hv ne edge
        have eu : u=x ∨ u=y := by simpa using hu
        have ev : v=x ∨ v=y := by simpa using hv
        rcases eu with rfl | rfl <;> rcases ev with rfl | rfl
        · exact ne rfl
        · exact notadj edge
        · exact notadj edge.symm
        · exact ne rfl
      have sub : S ⊆ ({x,y} : Finset V) := by rw [hx]; simp
      have mem := max.2 ind sub (by simp : y ∈ ({x,y} : Finset V))
      have yx : y=x := by simpa [hx] using mem
      rw [yx,hammingDist_self] at dist
      omega
    omega
  intro S T hS hT
  exact (size S hS).trans (size T hT).symm
