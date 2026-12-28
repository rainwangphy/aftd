import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_qualified_endpoint

Topic: fair_division   Node: cce9240e6fd4

Provenance: original. Related work: OP-13, arXiv:1807.10684 (two-agent transfers). IN-3241, experiments 87199, 87204, 87208. Reuse the crossing of mixed_manna_opposite_violations at a third agent's utility floor. Filter failures by the other possible failure toward that same target before maximizing the source.

For three agents with additive real utilities of weakly common signs on each item, consider all complete assignments. Write U_i for own utility. For distinct agents i,j,k call a failure of EF1 i toward j at A qualified if every failure k toward j with U_i strictly above U_i(A) has U_k strictly below U_k(A). A peak is a qualified failure i toward j maximizing U_i among all qualified failures from i to either other agent. Given such a peak, form a region by requiring U_i strictly above U_i(A) and U_k strictly above the source utility in every failure k toward j with U_i strictly above U_i(A). An endpoint is an integrally Pareto-efficient allocation in this region maximizing U_j over the whole region and then U_k on ties. For each peak there exists an endpoint. At every such endpoint B the sole possible EF1 failure is k toward i. If this failure occurs it is qualified, and i values each other bundle of B at most U_i(A).
-/

namespace MannaSweep
open MannaBoundary MannaSplit MixedManna
set_option maxHeartbeats 1700000
variable {m : ℕ}

def qual (v : Profile m) (i j k : Agent) (A : Assignment m) : Prop :=
  fails v A i j ∧ ∀ D, fails v D k j → own v i A < own v i D → own v k D < own v k A

def peak (v : Profile m) (i j k : Agent) (A : Assignment m) : Prop :=
  qual v i j k A ∧ ∀ D, qual v i j k D ∨ qual v i k j D → own v i D ≤ own v i A

def region (v : Profile m) (i j k : Agent) (A B : Assignment m) : Prop :=
  own v i A < own v i B ∧ ∀ D, fails v D k j → own v i A < own v i D → own v k D < own v k B

def endpoint (v : Profile m) (i j k : Agent) (A B : Assignment m) : Prop :=
  region v i j k A B ∧ efficient v B ∧
    ∀ D, region v i j k A D → own v j D ≤ own v j B ∧
      (own v j B ≤ own v j D → own v k D ≤ own v k B)

def escape (v : Profile m) : Prop :=
  (∀ j, ∃ i k A, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ qual v i j k A) →
   ∃ i j k A B, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ peak v i j k A ∧
     endpoint v i j k A B ∧ ¬ fails v B k i

variable {v : Profile m} {i j k : Agent} {A B : Assignment m}

theorem existsEnd (jk : j ≠ k) (ki : k ≠ i) (p : qual v i j k A) :
    ∃ B, endpoint v i j k A B := by
  obtain ⟨C,ci,ck⟩ := raise_own v A i j k ki.symm jk p.1
  have rc : region v i j k A C := ⟨ci,fun D f l => (p.2 D f l).trans_eq ck⟩
  obtain ⟨D,rd,tj⟩ := chooseMax (region v i j k A) (own v j) ⟨C,rc⟩
  obtain ⟨E,⟨re,ej⟩,tk⟩ := chooseMax (fun E => region v i j k A E ∧ own v j D ≤ own v j E)
    (own v k) ⟨D,rd,le_rfl⟩
  obtain ⟨F,hf,le⟩ := improve v E
  have r : region v i j k A F := ⟨re.1.trans_le (le i),fun H f l => (re.2 H f l).trans_le (le k)⟩
  refine ⟨F,r,hf,fun H h => ⟨(tj H h).trans (ej.trans (le j)),fun e => ?_⟩⟩
  exact (tk H ⟨h,ej.trans ((le j).trans e)⟩).trans (le k)

theorem jHigh (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (e : endpoint v i j k A B) (D : Assignment m) (d : fails v D j k)
    (di : own v i A < own v i D) : own v j D < own v j B := by
  by_cases hn : ∃ X, fails v X k j ∧ own v i A < own v i X
  · obtain ⟨X,⟨f,xi⟩,top⟩ := chooseMax (fun X => fails v X k j ∧ own v i A < own v i X)
      (own v k) hn
    obtain ⟨Y,yj,yk,yi⟩ := MannaCycle.crossing v hs j k i jk ki ij D X d f
    exact yj.trans_le (e.2.2 Y ⟨(lt_min di xi).trans_le yi,
      fun H g hi => (top H ⟨g,hi⟩).trans_lt yk⟩).1
  obtain ⟨Y,yj,yi⟩ := raise_own v D j k i ij.symm ki d
  exact yj.trans_le (e.2.2 Y ⟨di.trans_eq yi,fun H g hi => (hn ⟨H,g,hi⟩).elim⟩).1

theorem above (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : qual v i j k A) (e : endpoint v i j k A B)
    (D : Assignment m) (d : fails v D j i) (dk : own v k B ≤ own v k D) :
    own v j D < own v j B := by
  obtain ⟨C,ci,cj,ck⟩ := MannaCycle.crossing v hs i j k ij jk ki A D p.1 d
  exact cj.trans_le (e.2.2 C ⟨ci,fun H h hi =>
    (lt_min (p.2 H h hi) ((e.1.2 H h hi).trans_le dk)).trans_le ck⟩).1

theorem critical (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : peak v i j k A) (e : endpoint v i j k A B) :
    (∀ x y, fails v B x y → x = k ∧ y = i) ∧
    (fails v B k i → qual v k i j B ∧ value v B i j ≤ own v i A ∧ value v B i k ≤ own v i A) := by
  have h1 : ¬ fails v B i j := fun h => e.1.1.not_ge (p.2 B (Or.inl ⟨h,fun D f gt => e.1.2 D f (e.1.1.trans gt)⟩))
  have h2 : ¬ fails v B i k := fun h =>
    e.1.1.not_ge (p.2 B (Or.inr ⟨h,fun D f gt => jHigh hs ij jk ki e D f (e.1.1.trans gt)⟩))
  have h3 : ¬ fails v B j i := fun h => (lt_irrefl _) (above hs ij jk ki p.1 e B h le_rfl)
  have h4 : ¬ fails v B j k := fun h => (lt_irrefl _) (jHigh hs ij jk ki e B h e.1.1)
  have h5 : ¬ fails v B k j := fun h => (lt_irrefl _) (e.1.2 B h e.1.1)
  constructor
  · have cases3 : ∀ i j k x : Fin 3, i ≠ j → j ≠ k → k ≠ i → x=i ∨ x=j ∨ x=k := by decide
    intro x y f
    have xy : x ≠ y := by rintro rfl; exact lt_irrefl _ f.1
    rcases cases3 i j k x ij jk ki with hx|hx|hx <;>
      rcases cases3 i j k y ij jk ki with hy|hy|hy <;> subst x <;> subst y <;> simp_all only [not_true_eq_false,ne_eq,not_false_eq_true,and_self]
  intro f
  refine ⟨⟨f,fun D g l => above hs ij jk ki p.1 e D g l.le⟩,?_,?_⟩
  · by_contra! gt
    let C := Equiv.swap i j ∘ B
    have ci : allocation_bundle C i = allocation_bundle B j := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i j) B j
    have cj : allocation_bundle C j = allocation_bundle B i := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i j) B i
    have ck : allocation_bundle C k = allocation_bundle B k := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ki jk.symm] using bundle_relabel (Equiv.swap i j) B k
    have fc : fails v C k j := by simpa only [fails,value,cj,ck] using f
    have ic : own v i A < own v i C := by simpa only [own,value,ci] using gt
    have l := e.1.2 C fc ic
    simp only [own,value,ck,lt_self_iff_false] at l
  · by_contra! gt
    let C := Equiv.swap i k ∘ B
    have ci : allocation_bundle C i = allocation_bundle B k := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i k) B k
    have ck : allocation_bundle C k = allocation_bundle B i := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i k) B i
    have cj : allocation_bundle C j = allocation_bundle B j := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ij.symm jk] using bundle_relabel (Equiv.swap i k) B j
    have ic : own v i A < own v i C := by simpa only [own,value,ci] using gt
    have kc : own v k B < own v k C := by simpa only [own,value,ck] using f.1
    have jc : own v j B ≤ own v j C := by simp only [own,value,cj,le_refl]
    exact kc.not_ge ((e.2.2 C ⟨ic,fun D g l => (e.1.2 D g l).trans kc⟩).2 jc)

theorem incoming (hn : ¬ ∃ A, fair v A ∧ efficient v A) (j : Agent) :
    ∃ i k A, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ qual v i j k A := by
  obtain ⟨i,k,ij,jk,ki⟩ := (show ∀ j : Agent, ∃ i k : Agent, i ≠ j ∧ j ≠ k ∧ k ≠ i by decide) j
  obtain ⟨A,⟨s,f⟩,top⟩ := chooseMax (receives v j) (fun D => own v i D + own v k D) (hit v hn j)
  have sj : s ≠ j := by rintro rfl; exact lt_irrefl _ f.1
  have c : ∀ i j k s : Agent, i ≠ j → j ≠ k → k ≠ i → s ≠ j → s=i ∨ s=k := by decide
  rcases c i j k s ij jk ki sj with rfl|rfl
  · refine ⟨_,k,A,ij,jk,ki,?_⟩
    exact ⟨f, fun D g h => by have q := top D ⟨k,g⟩; linarith only [q,h]⟩
  · refine ⟨_,i,A,jk.symm,ij.symm,ki.symm,?_⟩
    exact ⟨f, fun D g h => by have q := top D ⟨i,g⟩; linarith only [q,h]⟩
end MannaSweep

open MannaSweep MannaBoundary MannaSplit MixedManna

theorem mixed_manna_qualified_endpoint {m : ℕ} (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A : Fin m → Fin 3) (p : MannaSweep.peak v i j k A) :
    (∃ B, MannaSweep.endpoint v i j k A B) ∧
    ∀ B, MannaSweep.endpoint v i j k A B →
      (∀ x y, MannaSplit.fails v B x y → x = k ∧ y = i) ∧
      (MannaSplit.fails v B k i → MannaSweep.qual v k i j B ∧
        MixedManna.value v B i j ≤ MannaBoundary.own v i A ∧
        MixedManna.value v B i k ≤ MannaBoundary.own v i A) := by
  exact ⟨existsEnd jk ki p.1, fun _ e => critical hs ij jk ki p e⟩
