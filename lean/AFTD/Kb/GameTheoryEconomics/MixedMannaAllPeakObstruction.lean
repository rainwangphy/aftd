import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mixed_manna_all_peak_obstruction

Topic: fair_division   Node: 037c3f8248f4

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3241, experiment 87250. The natural simultaneous source-level strengthening fails in the presence of nonpositive items with a free recipient. Compare experiment 87252 with strictly negative items.

There exist three nonpositive additive real utility rows on ten items. For each agent i modulo 3 there is a complete assignment A(i) with own utility −2 for i, where i fails EF1 toward i+1. Every assignment where i+2 fails EF1 toward i+1 and i has utility strictly above −2 gives i+2 strictly less than in A(i). There exists an EF1 Pareto-efficient allocation. In every such allocation each agent has own utility at most −10.
-/

namespace MannaTen
open Finset MannaCycle MannaSplit MixedManna
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000
abbrev I := Fin 3
abbrev G := Fin 10
abbrev Alloc := G → I

open MannaBoundary MannaSweep
def u : I → G → ℤ :=
  ![![-1,-1,-100,-100,0,0,-10,-10,-10,-10],
    ![0,0,-1,-1,-100,-100,-10,-10,-10,-10],
    ![-100,-100,0,0,-1,-1,-10,-10,-10,-10]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def a : I → Alloc := ![![0,0,2,2,2,2,2,2,2,2],![0,0,1,1,0,0,0,0,0,0],![1,1,1,1,2,2,1,1,1,1]]
def b (p q r s : I) : Alloc := ![1,1,2,2,0,0,p,q,r,s]
def E := b 0 0 1 2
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

theorem cheap (i : I) (x : G) : u i x ≤ 0 :=
  (show ∀ i x, u i x ≤ 0 by decide +kernel) i x

theorem single (D : Alloc) (i : I) (x : G) : z D i (D x) ≤ u i x := by
  have h : x ∈ allocation_bundle D (D x) := by simp [allocation_bundle]
  rw [z,← add_sum_erase _ _ h]
  exact add_le_of_nonpos_right (sum_nonpos fun y _ => cheap i y)

theorem low (D : Alloc) (i : I) (x y : G) (xy : x ≠ y)
    (hx : D x = i) (hy : D y = i) : w D i ≤ u i x + u i y := by
  have h : x ∈ allocation_bundle D i := by simp [allocation_bundle,hx]
  have g : y ∈ (allocation_bundle D i).erase x := by simp [allocation_bundle,hy,xy.symm]
  rw [w,z,← add_sum_erase _ _ h,← add_sum_erase _ _ g]
  exact add_le_add le_rfl (add_le_of_nonpos_right (sum_nonpos fun t _ => cheap i t))

theorem seed (i : I) : qual v i (i+1) (i+2) (a i) ∧ own v i (a i) = -2 := by
  have h : ∀ i : I, bad (a i) i (i+1) ∧ w (a i) i = -2 ∧ w (a i) (i+2) = -42 := by
    unfold bad
    decide +kernel
  simp only [qual,own,cw,vf]
  norm_cast
  obtain ⟨f,g,b⟩ := h i
  refine ⟨⟨f,fun D d l => ?_⟩,g⟩
  rw [g] at l
  rw [b]
  by_contra! ge
  have must (x : G) (c : u (i+2) x = -100) : D x = i := by
    have tr : ∀ i j : I, j = i ∨ j = i+1 ∨ j = i+2 := by decide
    have le := single D (i+2) x
    rw [c] at le
    rcases tr i (D x) with hx|hx|hx
    · exact hx
    · rw [hx] at le
      have lt := d.1
      omega
    · rw [hx] at le
      change w D (i+2) ≤ -100 at le
      omega
  obtain ⟨x,y,ne,r,s,t⟩ := (show ∀ i : I, ∃ x y, x ≠ y ∧ u (i+2) x = -100 ∧
    u (i+2) y = -100 ∧ u i x + u i y = -2 by decide +kernel) i
  exact l.not_ge ((low D i x y ne (must x r) (must y s)).trans_eq t)

set_option maxHeartbeats 240000 in
theorem force (B : Alloc) (p : efficient v B) (x : G) (ix : x.val < 6) : B x = E x := by
    by_contra hn
    have g : ∀ x : G, x.val < 6 → ∀ i, i ≠ E x → u (E x) x = 0 ∧ u i x < 0 := by decide +kernel
    obtain ⟨s,t⟩ := g x ix (B x) hn
    obtain ⟨C,h1,h2,h3⟩ := MixedManna.transfer v B (E x) (B x) (Ne.symm hn) {x}
      (by simp [allocation_bundle])
    have n : v (B x) x < 0 := by simpa only [v,Int.cast_lt_zero] using t
    have o : v (E x) x = 0 := by simp [v,s]
    rw [sum_singleton,o,add_zero] at h1
    rw [sum_singleton] at h2
    have inc : value v B (B x) (B x) < value v C (B x) (B x) := by
      rw [h2]; linarith only [n]
    refine p ⟨C,fun k => ?_,B x,inc⟩
    by_cases e : k = E x
    · rw [e]; exact h1.symm.le
    by_cases d : k = B x
    · rw [d]; exact inc.le
    exact (h3 k e d).symm.le

set_option maxHeartbeats 240000 in
theorem fixed (B : Alloc) (p : efficient v B) :
    B = b (B 6) (B 7) (B 8) (B 9) := by
  have head : ∀ l r t s (x : G), x.val < 6 → b l r t s x = E x := by decide +kernel
  have tail : ∀ l r t s, b l r t s 6 = l ∧ b l r t s 7 = r ∧
      b l r t s 8 = t ∧ b l r t s 9 = s := by decide +kernel
  have sh : ∀ x : G, x.val < 6 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by decide
  obtain ⟨a₀,a₁,a₂,a₃⟩ := tail (B 6) (B 7) (B 8) (B 9)
  funext x
  rcases sh x with h|rfl|rfl|rfl|rfl
  · exact (force B p x h).trans (head _ _ _ _ x h).symm
  · exact a₀.symm
  · exact a₁.symm
  · exact a₂.symm
  · exact a₃.symm

theorem ff (B : Alloc) : fair v B ↔ ∀ i j, ¬ bad B i j := by
  constructor
  · intro h i j g
    have f := (vf B i j).mpr g
    rcases h i j with le|⟨x,m,l⟩
    · exact f.1.not_ge le
    · exact (f.2 x m).not_ge l
  intro p i j
  by_contra! h
  exact p i j ((vf B i j).mp h)

theorem poE : efficient v E := by
  apply mixed_manna_supported_is_efficient
  refine ⟨fun _ => 1,fun _ => zero_lt_one,?_⟩
  have h : ∀ x i, u i x ≤ u (E x) x := by decide +kernel
  simpa only [one_mul,v,Int.cast_le] using h

theorem guard (B : Alloc) (h : fair v B) (p : efficient v B) (i : I) : own v i B ≤ -10 := by
  have c : ∀ l r t s, (∀ i j, ¬ bad (b l r t s) i j) → ∀ i, w (b l r t s) i ≤ -10 := by
    unfold bad
    decide +kernel
  have f := (ff B).mp h
  simp only [own,cw]
  norm_cast
  have bd := fixed B p
  rw [bd] at f ⊢
  exact c _ _ _ _ f i

end MannaTen

open MannaTen

theorem mixed_manna_all_peak_obstruction :
    ∃ (v : Fin 3 → Fin 10 → ℝ) (A : Fin 3 → Fin 10 → Fin 3),
      (∀ i x, v i x ≤ 0) ∧
      (∀ i, MannaSweep.qual v i (i+1) (i+2) (A i) ∧ MannaBoundary.own v i (A i) = -2) ∧
      (∃ E, MixedManna.fair v E ∧ MixedManna.efficient v E) ∧
      ∀ B, MixedManna.fair v B → MixedManna.efficient v B → ∀ i, MannaBoundary.own v i B ≤ -10 := by
  refine ⟨v,a,?_,seed,⟨E,?_,poE⟩,guard⟩
  · simpa only [v,Int.cast_nonpos] using cheap
  · rw [ff]; unfold bad; decide +kernel
