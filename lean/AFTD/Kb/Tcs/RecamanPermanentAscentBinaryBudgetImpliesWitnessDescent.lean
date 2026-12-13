import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanPermanentAscentBinaryBudget
import AFTD.Kb.Tcs.RecamanAscendingBridgeTestIffWitnessDescent
import AFTD.Kb.Tcs.RecamanHeightStripAscendingBridgeReduction
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_permanent_ascent_binary_budget_implies_witness_descent

Topic: combinatorics   Node: cb3e1a9cf751

Provenance: helper lemma. OP-2872, arXiv:2612.03291v1 §7. AFTD permanent-ascent decomposition.

If every consecutive pair of permanent ascending edges satisfies the multiplicative boundary inequality, then every finite sign walk has at most as many witnessed rises as descents.
-/

namespace RecamanCutProduct
open Classical
theorem mono {N : Nat} (set : Finset (Fin N)) : Monotone (through set) := by
  intro a b ab
  exact Finset.card_le_card (fun x h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.trans ab⟩)

theorem join {n m a b x y : Nat} (ax : a ≤ x) (by' : b ≤ y)
    (prior : (n+1)*2^a ≤ 2^b) (localStep : (m+1)*2^(x-a) ≤ (n+1)*2^(y-b)) :
    (m+1)*2^x ≤ 2^y := by
  calc
    (m+1)*2^x = ((m+1)*2^(x-a))*2^a := by rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel ax]
    _ ≤ ((n+1)*2^(y-b))*2^a := Nat.mul_le_mul_right _ localStep
    _ = ((n+1)*2^a)*2^(y-b) := by ring
    _ ≤ 2^b*2^(y-b) := Nat.mul_le_mul_right _ prior
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le by']

theorem propagate {N : Nat} (u : Fin (N+1) → Int) (first : Fin N) (pfirst : permanent u first)
    (base : (roof u first+1)*2^(through (finite_walk_witnessed_up_steps u) first) ≤
       2^(through (finite_walk_down_steps u) first))
    (steps : ∀ c d, permanent u c → permanent u d → c < d →
      (∀ k, c < k → k < d → ¬permanent u k) → rule u c d)
    (d : Fin N) (pd : permanent u d) (fd : first ≤ d) :
    (roof u d+1)*2^(through (finite_walk_witnessed_up_steps u) d) ≤ 2^(through (finite_walk_down_steps u) d) := by
  classical
  induction d using Fin.strong_induction_on with
  | h d ih =>
    by_cases eq : first=d
    · exact eq ▸ base
    let P:=Finset.univ.filter (fun c : Fin N => first ≤ c ∧ c < d ∧ permanent u c)
    have ne : P.Nonempty := ⟨first,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,lt_of_le_of_ne fd eq,pfirst⟩⟩
    let c:=P.max' ne
    have mem : c∈P := Finset.max'_mem P ne
    obtain ⟨fc,cd,pc⟩:=(Finset.mem_filter.mp mem).2
    have adjacent (k : Fin N) (ck : c < k) (kd : k < d) : ¬permanent u k := by
      intro pk
      have km : k∈P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fc.trans ck.le,kd,pk⟩
      exact ck.not_ge (Finset.le_max' P k km)
    exact join (mono _ cd.le) (mono _ cd.le) (ih c cd pc fc) (steps c d pc pd cd adjacent)

theorem first_empty {N : Nat} (u : Fin (N+2) → Int) (up : u (0:Fin (N+1)).succ=u 0+1) :
    roof u 0=0 ∧ through (finite_walk_witnessed_up_steps u) 0=0 ∧ through (finite_walk_down_steps u) 0=0 := by
  classical
  have noW : (0:Fin (N+1))∉finite_walk_witnessed_up_steps u := by
    intro mem
    obtain ⟨_,s,w⟩:=(Finset.mem_filter.mp mem).2
    exact (Fin.not_lt_zero s) w.1
  have noD : (0:Fin (N+1))∉finite_walk_down_steps u := by
    intro mem
    have d:=(Finset.mem_filter.mp mem).2
    change u (0:Fin (N+1)).succ=u 0-1 at d
    omega
  simp [roof,through,noW,noD]

theorem last_all {N : Nat} (S : Finset (Fin (N+1))) : through S (Fin.last N)=S.card := by
  simp [through,Fin.le_last]
end RecamanCutProduct


namespace RecamanCutProduct
open RecamanNormalizedWalk

theorem sentinels {N : Nat} (u : Fin (N+1) → Int) (lo : ∀ i, u 0 ≤ u i)
    (hi : ∀ i, u i ≤ u (Fin.last N)) :
    permanent (back (front u)) 0 ∧ permanent (back (front u)) (Fin.last (N+1)) := by
  let v:=back (front u)
  have f0 : v (0:Fin (N+3))=u 0-1 := (back_c (front u) 0).trans (front_z u)
  have f1 : v (0:Fin (N+2)).succ=u 0 := (back_c (front u) (0:Fin (N+1)).succ).trans (front_s u 0)
  have final : v (Fin.last (N+1)).succ=u (Fin.last N)+1 := by
    change back (front u) (Fin.last (N+2))=_
    rw [back_l];rfl
  have prev : v (Fin.last (N+1)).castSucc=u (Fin.last N) :=
    (back_c (front u) (Fin.last (N+1))).trans (front_s u (Fin.last N))
  change permanent v 0 ∧ permanent v (Fin.last (N+1))
  constructor
  · refine ⟨?_,?_,?_⟩
    · change v (0:Fin (N+2)).succ=v 0+1;rw [f0,f1];omega
    · intro i le
      have eq : i=0 := le_antisymm le (Fin.zero_le i)
      subst i;exact le_rfl
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro _
        change v (0:Fin (N+2)).succ ≤ v (Fin.last (N+1)).succ
        rw [f1,final];have :=lo (Fin.last N);omega
      · intro le
        rw [f1];change u 0 ≤ back (front u) j.castSucc
        rw [back_c]
        refine Fin.cases (motive:=fun z => (0:Fin (N+2)).succ ≤ z.castSucc → u 0 ≤ front u z) ?_
          (fun z _ => lo z) j le
        intro h
        have impossible : (1:Nat) ≤ 0 := h
        omega
  · refine ⟨by rw [prev,final],?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j h => ?_) i
      · intro h
        have a : N+2 ≤ N+1 := h
        omega
      · rw [prev];change back (front u) j.castSucc ≤ u (Fin.last N)
        rw [back_c]
        refine Fin.cases ?_ (fun z => hi z) j
        change u 0-1 ≤ u (Fin.last N);have :=hi 0;omega
    · intro i le
      have same : i=(Fin.last (N+1)).succ :=
        le_antisymm (Fin.le_last i) le
      rw [same]

end RecamanCutProduct

theorem recaman_permanent_ascent_binary_budget_implies_witness_descent
    (hyp : recaman_permanent_ascent_binary_budget) {N : Nat} (u : Fin (N+1) → Int) (walk : finite_walk N u) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card := by
  let test : ∀ (H M : Nat) (v : Fin (M+1) → Int), finite_walk M v →
       v 0=0 → v (Fin.last M)=H → (∀ i, 0 ≤ v i ∧ v i ≤ H) →
       (finite_walk_witnessed_up_steps v).card ≤ (finite_walk_down_steps v).card := by
    intro H M v hv start finish bd
    let w:=RecamanNormalizedWalk.back (RecamanNormalizedWalk.front v)
    have hw:=RecamanNormalizedWalk.back_walk _ (RecamanNormalizedWalk.front_walk _ hv)
    obtain ⟨first,last⟩:=RecamanCutProduct.sentinels v
      (fun i => by rw [start];exact (bd i).1) (fun i => by rw [finish];exact (bd i).2)
    obtain ⟨r,z,d⟩:=RecamanCutProduct.first_empty w first.1
    have base : (RecamanCutProduct.roof w 0+1)*2^(RecamanCutProduct.through (finite_walk_witnessed_up_steps w) 0) ≤
        2^(RecamanCutProduct.through (finite_walk_down_steps w) 0) := by rw [r,z,d];decide
    have lastBudget:=RecamanCutProduct.propagate w 0 first base (hyp (M+2) w hw)
      (Fin.last (M+1)) last (Fin.zero_le _)
    rw [RecamanCutProduct.last_all,RecamanCutProduct.last_all] at lastBudget
    have raw : 2^(finite_walk_witnessed_up_steps w).card ≤ 2^(finite_walk_down_steps w).card := by
      nlinarith only [lastBudget,Nat.zero_le ((RecamanCutProduct.roof w (Fin.last (M+1)))*2^(finite_walk_witnessed_up_steps w).card)]
    have count : (finite_walk_witnessed_up_steps w).card ≤ (finite_walk_down_steps w).card := by
      by_contra! bad
      have no:=Nat.pow_lt_pow_right (by decide : 1 < 2) bad
      omega
    have marks:=(RecamanNormalizedWalk.front_marks v).trans (RecamanNormalizedWalk.back_marks (RecamanNormalizedWalk.front v))
    have ds:=(RecamanNormalizedWalk.back_down (RecamanNormalizedWalk.front v)).trans (RecamanNormalizedWalk.front_down v)
    exact marks.trans (count.trans_eq ds)
  exact recaman_ascending_bridge_test_iff_witness_descent.mpr test N u walk
