import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_manna_transfer_cycle

Topic: fair_division   Node: 7c5a8bac24c9

Provenance: original. Related work: OP-13, arXiv:1807.10684, Theorem 2 uses a transfer sequence for two agents. IN-3241, experiments 87151, 87153, 87156–87157 and 87160. Adapt the cyclic assignment idea of mixed_manna_strict_cycle_box to make every Pareto repair of either possible improving transfer forced.

On seven items there are three additive real rows with weakly common signs, a complete EF1 Pareto-efficient assignment, and three complete Pareto-efficient assignments A indexed by i modulo 3 with the following properties. At A(i) utilities are −2 for i and zero for i+1 and i+2. The only failure of EF1 after all single deletions is i toward i+1. Agent i+1 has no items and i has two, each worth −1 to i and −2 to i+1. Every Pareto-efficient assignment giving i strictly more than −2, i+1 at least −2 and i+2 at least zero equals A(i+1).
-/

namespace MannaRelay
open Finset MannaCycle MannaSplit MixedManna
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000
abbrev I := Fin 3
abbrev G := Fin 7
abbrev Alloc := G → I

def u : I → G → ℤ :=
  ![![-1,-1,-20,-20,-2,-2,6],![-2,-2,-1,-1,-20,-20,6],![-20,-20,-2,-2,-1,-1,6]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def a : I → Alloc := ![![0,0,2,2,2,2,2],![0,0,1,1,0,0,0],![1,1,1,1,2,2,1]]
def E : Alloc := ![0,0,1,1,2,2,0]
def z (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (B : Alloc) (i : I) := z B i i
def bad (B : Alloc) (i j : I) : Prop :=
  w B i < z B i j ∧ ∀ t ∈ allocation_bundle B i ∪ allocation_bundle B j,
    (∑ y ∈ (allocation_bundle B i).erase t, u i y) <
      ∑ y ∈ (allocation_bundle B j).erase t, u i y
theorem cz (B : Alloc) (i j : I) : value v B i j = (z B i j : ℝ) := by
  simp [value,v,z]
theorem cw (B : Alloc) (i : I) : value v B i i = (w B i : ℝ) := cz _ _ _
theorem vf (B : Alloc) (i j : I) : fails v B i j ↔ bad B i j := by
  simp only [fails,bad,w,z,value,v,← Int.cast_sum,Int.cast_lt]

def opt (p q r s t f : Bool) (g : I) : Alloc :=
  ![if p then 1 else 0, if q then 1 else 0, if r then 2 else 1, if s then 2 else 1,
    if t then 0 else 2, if f then 0 else 2, g]
def bound (i : I) (B : Alloc) : Prop :=
  -2 < w B i → -2 ≤ w B (i+1) → 0 ≤ w B (i+2) →
    (∀ j, w B j ≤ w (a (i+1)) j) ∧
    ((∀ j, w (a (i+1)) j ≤ w B j) → ∀ x, B x = a (i+1) x)
theorem restricted (B : Alloc) (h : ∀ i, -2 ≤ w B i) :
    ∃ p q r s t f, B = opt p q r s t f (B 6) := by
  have low (x : G) : -8 ≤ u (B x) x := by
    have hx : x ∈ allocation_bundle B (B x) := by simp [allocation_bundle]
    have hh := h (B x)
    rw [w,z,← add_sum_erase _ _ hx] at hh
    have ub : (∑ t ∈ (allocation_bundle B (B x)).erase x, u (B x) t) ≤
        ∑ t, max (u (B x) t) 0 :=
      le_trans (sum_le_sum fun t _ => le_max_left (u (B x) t) 0)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _)
    have six : ∀ i, (∑ t, max (u i t) 0) = 6 := by decide +kernel
    rw [six] at ub
    omega
  have pair : ∀ (x : G), x ≠ 6 → ∀ i, -8 ≤ u i x → ∃ b : Bool,
      (if b then (![1,1,2,2,0,0,0] : G → I) x else (![0,0,1,1,2,2,0] : G → I) x) = i := by
    decide +kernel
  obtain ⟨p,hp⟩ := pair 0 (by decide) _ (low 0)
  obtain ⟨q,hq⟩ := pair 1 (by decide) _ (low 1)
  obtain ⟨r,hr⟩ := pair 2 (by decide) _ (low 2)
  obtain ⟨s,hs⟩ := pair 3 (by decide) _ (low 3)
  obtain ⟨t,ht⟩ := pair 4 (by decide) _ (low 4)
  obtain ⟨f,hf⟩ := pair 5 (by decide) _ (low 5)
  refine ⟨p,q,r,s,t,f,?_⟩
  funext j
  fin_cases j
  · exact hp.symm
  · exact hq.symm
  · exact hr.symm
  · exact hs.symm
  · exact ht.symm
  · exact hf.symm
  · rfl

theorem classify (i : I) (B : Alloc) : bound i B := by
  have check0 : ∀ p q r s t f i, bound i (opt p q r s t f 0) := by unfold bound; decide +kernel
  have check1 : ∀ p q r s t f i, bound i (opt p q r s t f 1) := by unfold bound; decide +kernel
  have check2 : ∀ p q r s t f i, bound i (opt p q r s t f 2) := by unfold bound; decide +kernel
  intro l r t
  have all (j : I) : -2 ≤ w B j := by
    have tr : ∀ x y : I, y = x ∨ y = x+1 ∨ y = x+2 := by decide
    rcases tr i j with hj|hj|hj <;> rw [hj] <;> omega
  obtain ⟨p,q,r',s,t',f,e⟩ := restricted B all
  have c : bound i B := by
    rw [e]
    generalize B 6 = k
    fin_cases k
    · exact check0 _ _ _ _ _ _ _
    · exact check1 _ _ _ _ _ _ _
    · exact check2 _ _ _ _ _ _ _
  exact c l r t

theorem rotate_bound (i : I) (B : Alloc) (l : -2 < value v B i i)
    (r : -2 ≤ value v B (i+1) (i+1)) (t : 0 ≤ value v B (i+2) (i+2)) :
    (∀ j, value v B j j ≤ value v (a (i+1)) j j) ∧
    ((∀ j, value v (a (i+1)) j j ≤ value v B j j) → B = a (i+1)) := by
  simp only [cw] at l r t ⊢
  norm_cast at l r t ⊢
  have c := classify i B l r t
  exact ⟨c.1,fun h => funext (c.2 h)⟩

theorem row (i : I) :
    value v (a i) i i = -2 ∧ value v (a i) (i+1) (i+1) = 0 ∧
      value v (a i) (i+2) (i+2) = 0 := by
  simp only [cw]
  norm_cast
  revert i
  decide +kernel

theorem po (i : I) : efficient v (a i) := by
  have e : ∀ i : I, i+2+1=i ∧ i+2+2=i+1 := by decide
  rintro ⟨B,h,j,hj⟩
  obtain ⟨lo,hi,hu⟩ := row i
  have n := rotate_bound (i+2) B (by linarith only [hu,h (i+2)])
    (by rw [(e i).1]; exact lo.ge.trans (h i)) (by rw [(e i).2]; exact hi.ge.trans (h _))
  rw [(e i).1] at n
  exact (n.1 j).not_gt hj

theorem fairE : fair v E := by
  intro i j
  by_contra! hn
  have h := (vf _ _ _).mp (show fails v E i j from hn)
  have no : ∀ i j, ¬ bad E i j := by unfold bad; decide +kernel
  exact no i j h

theorem poE : efficient v E := by
  apply mixed_manna_supported_is_efficient
  refine ⟨fun _ => 1,fun _ => zero_lt_one,?_⟩
  have h : ∀ x i, u i x ≤ u (E x) x := by decide +kernel
  simpa only [one_mul,v,Int.cast_le] using h

end MannaRelay

open MannaRelay

theorem mixed_manna_transfer_cycle :
    ∃ (w : Fin 3 → Fin 7 → ℝ) (A : Fin 3 → Fin 7 → Fin 3),
      MannaCycle.same w ∧ (∃ E, MixedManna.fair w E ∧ MixedManna.efficient w E) ∧
      ∀ i : Fin 3, MixedManna.efficient w (A i) ∧
        MixedManna.value w (A i) i i = -2 ∧
        MixedManna.value w (A i) (i+1) (i+1) = 0 ∧
        MixedManna.value w (A i) (i+2) (i+2) = 0 ∧
        (∀ j k, MannaSplit.fails w (A i) j k ↔ j = i ∧ k = i+1) ∧
        (∀ t, A i t ≠ i+1) ∧ (allocation_bundle (A i) i).card = 2 ∧
        (∀ t, A i t = i → w i t = -1 ∧ w (i+1) t = -2) ∧
        ∀ B, MixedManna.efficient w B → -2 < MixedManna.value w B i i →
          -2 ≤ MixedManna.value w B (i+1) (i+1) → 0 ≤ MixedManna.value w B (i+2) (i+2) →
          B = A (i+1) := by
  refine ⟨v,a,?_,⟨E,fairE,poE⟩,?_⟩
  · refine ⟨fun x => decide (x = 6),?_⟩
    have h : ∀ i x, if decide (x = 6) then 0 ≤ u i x else u i x ≤ 0 := by decide +kernel
    intro i x
    split <;> rename_i hx <;> specialize h i x <;> simp [v,hx] at h ⊢ <;> exact h
  intro i
  obtain ⟨l,r,t⟩ := row i
  refine ⟨po i,l,r,t,?_,?_,?_,?_,?_⟩
  · simp only [vf]
    clear l r t
    revert i
    unfold bad
    decide +kernel
  · have c : ∀ i x, a i x ≠ i+1 := by decide +kernel
    exact c i
  · have c : ∀ i, (allocation_bundle (a i) i).card = 2 := by decide +kernel
    exact c i
  · have c : ∀ i t, a i t = i → u i t = -1 ∧ u (i+1) t = -2 := by decide +kernel
    intro x hx
    simp only [v]
    norm_cast
    exact c i x hx
  intro B hp h0 h1 h2
  obtain ⟨le,eq⟩ := MannaRelay.rotate_bound i B h0 h1 h2
  apply eq
  intro j
  exact le_of_not_gt (fun gt => hp ⟨a (i+1),le,j,gt⟩)
