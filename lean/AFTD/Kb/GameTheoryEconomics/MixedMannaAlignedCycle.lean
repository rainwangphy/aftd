import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_aligned_cycle

Topic: fair_division   Node: 3d178025010b

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. Internal step in the analysis of tied levels for mixed_manna_stage_triangle. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

For three additive rows of arbitrary real utilities, use the usual EF1 convention of erasing at most one item in total from the compared bundles. Consider three allocations A, B and C failing EF1 respectively from i to j, j to k and k to i. Let q be the three source utilities. Assume the i bundle at A and B is the same, the j bundle at B and C is the same and the k bundle at C and A is the same. There is an allocation meeting all three q levels and strictly beating at least two.
-/

namespace MannaEqual
open MannaBoundary MannaSplit MannaGuarantee MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C : Assignment m} {q : Fin 3 → ℝ}
set_option maxHeartbeats 1200000

def rise (v : Profile m) (q : Fin 3 → ℝ) :=
  ∃ D : Assignment m, (∀ l, q l ≤ own v l D) ∧
    ∃ u w, u ≠ w ∧ q u < own v u D ∧ q w < own v w D

def aligned (v : Profile m) (q : Fin 3 → ℝ) (i j k : Fin 3) (A B C : Assignment m) :=
  fails v A i j ∧ fails v B j k ∧ fails v C k i ∧
  own v i A = q i ∧ own v j B = q j ∧ own v k C = q k ∧
  allocation_bundle B i = allocation_bundle A i ∧
  allocation_bundle C j = allocation_bundle B j ∧
  allocation_bundle A k = allocation_bundle C k

lemma turn (h : aligned v q i j k A B C) : aligned v q j k i B C A := by
  obtain ⟨a,b,c,x,y,z,l,s,t⟩ := h
  exact ⟨b,c,a,y,z,x,s,t,l⟩

lemma rotate (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : aligned v q i j k A B C) (jup : q j < value v C j k) (kup : q k < value v A k i) :
    rise v q := by
  obtain ⟨a,b,c,x,y,z,l,s,t⟩ := h
  let e : Equiv.Perm (Fin 3) := (Equiv.swap i k).trans (Equiv.swap i j)
  have ei : e i = k := by simp [e, Equiv.swap_apply_of_ne_of_ne ki jk.symm]
  have ej : e j = i := by simp [e, Equiv.swap_apply_of_ne_of_ne ij.symm jk]
  have ek : e k = j := by simp [e]
  let D := e ∘ A
  have ui : q i < own v i D := by
    have d : allocation_bundle D i = allocation_bundle A j := ej ▸ bundle_relabel e A j
    simpa only [← x,own,value,d] using a.1
  have uj : q j < own v j D := by
    have d : allocation_bundle D j = allocation_bundle A k := ek ▸ bundle_relabel e A k
    simpa only [own,value,d,t] using jup
  have uk : q k < own v k D := by
    have d : allocation_bundle D k = allocation_bundle A i := ei ▸ bundle_relabel e A i
    simpa only [own,value,d] using kup
  refine ⟨D,?_,i,j,ij,ui,uj⟩
  intro r
  rcases MannaGuards.cover i j k r ij jk ki with w|w|w <;> subst r
  · exact ui.le
  · exact uj.le
  · exact uk.le

lemma inside (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : aligned v q i j k A B C) : allocation_bundle B j ⊆ allocation_bundle A j := by
  obtain ⟨_,_,_,_,_,_,l,s,t⟩ := h
  intro x hx
  have nx : x ∉ allocation_bundle A i := by
    rw [← l]
    simp only [allocation_bundle,mem_filter] at hx ⊢
    exact fun h => ij (h.2.symm.trans hx.2)
  have ny : x ∉ allocation_bundle A k := by
    rw [t]
    rw [← s] at hx
    simp only [allocation_bundle,mem_filter] at hx ⊢
    exact fun h => jk (hx.2.symm.trans h.2)
  simp only [allocation_bundle,mem_filter,mem_univ,true_and] at nx ny ⊢
  exact ((MannaGuards.cover i j k (A x) ij jk ki).resolve_left nx).resolve_right ny

lemma split (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : aligned v q i j k A B C) (i0 : value v B i j ≤ q i) (j0 : value v C j k ≤ q j) :
    rise v q := by
  have sb := inside ij jk ki h
  have sc := inside jk ki ij (turn h)
  obtain ⟨a,b,c,qi,qj,qk,l,s,t⟩ := h
  have pos : ∃ x ∈ allocation_bundle B k \ allocation_bundle C k, 0 < v j x := by
    by_contra! nh
    have low := Finset.sum_nonpos nh
    have u := Finset.sum_sdiff sc (f := v j)
    have high : value v C j k < value v B j k := j0.trans_lt (qj.symm.trans_lt b.1)
    unfold value at high
    linarith only [low,u,high]
  obtain ⟨x,hx,vx⟩ := pos
  obtain ⟨xb,xc⟩ := mem_sdiff.mp hx
  have xj : x ∉ allocation_bundle B j := by
    simp only [allocation_bundle,mem_filter] at xb ⊢
    exact fun w => jk (w.2.symm.trans xb.2)
  have xi : x ∉ allocation_bundle A i := by
    rw [← l]
    simp only [allocation_bundle,mem_filter] at xb ⊢
    exact fun w => ki (xb.2.symm.trans w.2)
  have xk : x ∉ allocation_bundle A k := by rwa [t]
  have xa : x ∈ allocation_bundle A j := by
    simp only [allocation_bundle,mem_filter,mem_univ,true_and] at xi xk ⊢
    exact ((MannaGuards.cover i j k (A x) ij jk ki).resolve_left xi).resolve_right xk
  let S := insert x (allocation_bundle B j)
  have sub : S ⊆ allocation_bundle A j := insert_subset xa sb
  let D : Assignment m := fun r => if r ∈ S then j else if A r = k then k else i
  have dj : allocation_bundle D j = S := by
    ext r
    by_cases hr : r ∈ S
    · simp [allocation_bundle,D,hr]
    simp only [allocation_bundle,mem_filter,mem_univ,true_and,D,if_neg hr]
    split <;> simp [jk.symm,ij,hr]
  have dk : allocation_bundle D k = allocation_bundle A k := by
    ext r
    by_cases hr : r ∈ S
    · have u : A r = j := (mem_filter.mp (sub hr)).2
      simp [allocation_bundle,D,u,hr,jk]
    by_cases u : A r = k <;> simp [allocation_bundle,D,hr,u,ki.symm]
  have djv (u : Fin 3) : value v D u j = v u x + value v B u j := by
    rw [value,dj]
    exact sum_insert xj
  have ui : q i < own v i D := by
    have eq : value v D i k = value v A i k := by rw [value,dk,value]
    have high := a.2 x (mem_union_right _ xa)
    rw [erase_eq_of_notMem xi,Finset.sum_erase_eq_sub xa] at high
    have bal := total v i j k ij jk ki D
    have old := total v i j k ij jk ki A
    have sc := djv i
    change value v A i i = q i at qi
    change q i < value v D i i
    change value v A i i < value v A i j - v i x at high
    linarith only [bal,old,sc,high,eq,i0,qi]
  have uj : q j < own v j D := by
    change value v B j j = q j at qj
    change q j < value v D j j
    rw [djv,qj]
    exact lt_add_of_pos_left _ vx
  have uk : own v k D = q k := by
    simp only [← qk,own,value,dk,t]
  refine ⟨D,?_,i,j,ij,ui,uj⟩
  intro r
  rcases MannaGuards.cover i j k r ij jk ki with w|w|w <;> subst r
  · exact ui.le
  · exact uj.le
  · exact uk.ge

end MannaEqual

open MannaEqual MixedManna

theorem mixed_manna_aligned_cycle (m : ℕ) (v : Fin 3 → Fin m → ℝ) (q : Fin 3 → ℝ)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A B C : Fin m → Fin 3) (h : MannaEqual.aligned v q i j k A B C) :
    MannaEqual.rise v q := by
  have s := MannaEqual.turn h
  have t := MannaEqual.turn s
  rcases lt_or_ge (q i) (value v B i j) with ui|li
  · rcases lt_or_ge (q j) (value v C j k) with uj|lj
    · exact MannaEqual.rotate ki ij jk t ui uj
    rcases lt_or_ge (q k) (value v A k i) with uk|lk
    · exact MannaEqual.rotate jk ki ij s uk ui
    · exact MannaEqual.split jk ki ij s lj lk
  rcases lt_or_ge (q j) (value v C j k) with uj|lj
  · rcases lt_or_ge (q k) (value v A k i) with uk|lk
    · exact MannaEqual.rotate ij jk ki h uj uk
    · exact MannaEqual.split ki ij jk t lk li
  · exact MannaEqual.split ij jk ki h li lj
