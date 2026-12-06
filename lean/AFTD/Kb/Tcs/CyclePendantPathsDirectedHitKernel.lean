import AFTD.Prelude
import AFTD.Kb.Tcs.CycleWithPendantPaths
import AFTD.Kb.Tcs.SimpleWalkPendantAllCoreLoadFormula
import AFTD.Kb.Tcs.SimpleWalkCycleMeanHitQuadratic
import AFTD.Kb.Tcs.SimpleWalkPendantArmCommute
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.SimpleWalkPendantResistancePotentialExtension
import AFTD.Kb.Tcs.CycleResistanceTriangleAndDiscreteRadius
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.SimpleWalkArbitraryTwoPathIndexBlocks
import AFTD.Kb.Tcs.TreeAttachPendantPathEdgeCountPositive
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHitIso
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Potential

/-!
# cycle_pendant_paths_directed_hit_kernel

Topic: graphs   Node: 65a23c9c43eb

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

For a cycle with arbitrarily many pendant paths, including coincident roots, the mean hitting time from x to y is the number of edges times their effective resistance plus the endpoint potential difference. The potential is the length-weighted cyclic resistance at the root of the vertex plus d(M−2L+d) at depth d of its arm.
-/

namespace CycleMany
abbrev V (g k : ℕ) (L : Fin k → ℕ) := (Σ i, Fin (L i)) ⊕ Fin g

def tail {k : ℕ} {α : Type*} (f : Fin (k+1) → α) := fun i : Fin k => f i.succ

def push {g k : ℕ} (L : Fin (k+1) → ℕ) : Fin (L 0) ⊕ V g k (tail L) → V g (k+1) L
  | .inl d => .inl ⟨0,d⟩
  | .inr (.inl ⟨i,d⟩) => .inl ⟨i.succ,d⟩
  | .inr (.inr v) => .inr v

def pop {g k : ℕ} (L : Fin (k+1) → ℕ) : V g (k+1) L → Fin (L 0) ⊕ V g k (tail L)
  | .inl ⟨i,d⟩ => Fin.cases (motive:=fun j => Fin (L j) → _) Sum.inl
      (fun j x => Sum.inr (.inl ⟨j,x⟩)) i d
  | .inr v => .inr (.inr v)

def baseIso (g : ℕ) (L : Fin 0 → ℕ) (r : Fin 0 → Fin g) :
    SimpleGraph.cycleGraph g ≃g cycle_with_pendant_paths g 0 L r where
  toEquiv := {
    toFun := Sum.inr
    invFun := Sum.elim (fun p => p.1.elim0) id
    left_inv := fun _ => rfl
    right_inv := by rintro (⟨i,d⟩|v); exacts [Fin.elim0 i,rfl] }
  map_rel_iff' := by intros; rfl

def stepIso (g k : ℕ) (L : Fin (k+1) → ℕ) (r : Fin (k+1) → Fin g) :
    tree_attach_pendant_path (L 0) (cycle_with_pendant_paths g k (tail L) (tail r)) (.inr (r 0)) ≃g
      cycle_with_pendant_paths g (k+1) L r where
  toEquiv := {
    toFun := push L
    invFun := pop L
    left_inv := by rintro (d|(⟨i,d⟩|v)) <;> rfl
    right_inv := by
      rintro (⟨i,d⟩|v)
      · cases i using Fin.cases <;> rfl
      · rfl }
  map_rel_iff' := by
    intro x y
    change (cycle_with_pendant_paths g (k+1) L r).Adj (push L x) (push L y) ↔
      (tree_attach_pendant_path (L 0) (cycle_with_pendant_paths g k (tail L) (tail r)) (.inr (r 0))).Adj x y
    rcases x with d|(⟨i,d⟩|v) <;> rcases y with e|(⟨j,e⟩|w) <;>
      simp [Equiv.coe_fn_mk,push,tail,tree_attach_pendant_path,cycle_with_pendant_paths,Ne.symm (Fin.succ_ne_zero _)]
end CycleMany

open Finset
namespace CycleMany

def root {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) : V g k L → Fin g
  | .inl p => r p.1
  | .inr v => v

def depth {g k : ℕ} (L : Fin k → ℕ) : V g k L → ℚ
  | .inl p => (p.2.val:ℚ)+1
  | .inr _ => 0

def edges {k : ℕ} (g : ℕ) (L : Fin k → ℕ) := g+∑ i,L i

def P {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) (v : Fin g) : ℚ :=
  ∑ j,(L j:ℚ)*CycleMetric.R g v (r j)

def localTerm {g k : ℕ} (L : Fin k → ℕ) (M : ℚ) : V g k L → ℚ
  | .inl ⟨i,j⟩ => ((j.val:ℚ)+1)*(M-2*(L i:ℚ)+((j.val:ℚ)+1))
  | .inr _ => 0

def potential {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) (v : V g k L) : ℚ :=
  P L r (root L r v)+localTerm L (edges g L) v

def resistance {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) (x y : V g k L) : ℚ :=
  match x,y with
  | .inl i,.inl j => if i.1=j.1 then |depth L x-depth L y| else
       depth L x+depth L y+CycleMetric.R g (root L r x) (root L r y)
  | _,_ => depth L x+depth L y+CycleMetric.R g (root L r x) (root L r y)

theorem diagR {g : ℕ} (hg : 0<g) (v : Fin g) : CycleMetric.R g v v=0 := by
  letI : NeZero g := ⟨hg.ne'⟩
  simp [CycleMetric.R]

theorem edges_succ {g k : ℕ} (L : Fin (k+1) → ℕ) : edges g L=edges g (tail L)+L 0 := by
  unfold edges tail; rw [Fin.sum_univ_succ]; omega

theorem P_succ {g k : ℕ} (L : Fin (k+1) → ℕ) (r : Fin (k+1) → Fin g) (v : Fin g) :
    P L r v=(L 0:ℚ)*CycleMetric.R g v (r 0)+P (tail L) (tail r) v := by
  unfold P tail;rw [Fin.sum_univ_succ]

theorem step_F {g k : ℕ} (hg : 0<g) (L : Fin (k+1) → ℕ) (r : Fin (k+1) → Fin g)
    (x : Fin (L 0) ⊕ V g k (tail L)) :
    potential L r (push L x) =
      CycleArmKernel.extendF (L 0) (edges g L) (.inr (r 0)) (resistance (tail L) (tail r))
        (potential (tail L) (tail r)) x := by
  rcases x with i|(⟨j,i⟩|v) <;>
    simp only [potential,push,root,localTerm,CycleArmKernel.extendF,P_succ,tail,
      resistance,depth,SplitArmBlocks.Q,SplitArmBlocks.Depth,diagR hg,Nat.cast_add,Nat.cast_one,
      mul_zero,add_zero,zero_add]
  all_goals try simp only [edges_succ (g:=g) L,Nat.cast_add]
  all_goals ring

theorem step_R {g k : ℕ} (hg : 0<g) (L : Fin (k+1) → ℕ) (r : Fin (k+1) → Fin g)
    (x y : Fin (L 0) ⊕ V g k (tail L)) :
    resistance L r (push L x) (push L y) =
      CycleArmKernel.extendR (L 0) (.inr (r 0)) (resistance (tail L) (tail r)) x y := by
  rcases x with i|(⟨j,i⟩|v) <;> rcases y with m|(⟨n,m⟩|w) <;>
    simp [resistance,push,root,depth,tail,CycleArmKernel.extendR,SplitArmBlocks.Depth,
      diagR hg,Ne.symm (Fin.succ_ne_zero _),Fin.succ_inj,abs_sub_comm,add_assoc,add_comm,add_left_comm]

theorem edgeCardIso {U W : Type*} (G : SimpleGraph U) (H : SimpleGraph W)
    [Fintype G.edgeSet] [Fintype H.edgeSet] (e : G ≃g H) :
    G.edgeFinset.card=H.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card,SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr e.mapEdgeSet

end CycleMany

open Finset SimpleGraph
namespace CycleMany

theorem bare {g : ℕ} (hg : 3≤g) :
    Nat.card (cycleGraph g).edgeSet=g ∧ ∀ x y : Fin g,
      simple_walk_mean_hit (cycleGraph g) x y=(g:ℚ)*CycleMetric.R g x y := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hg
  have he : g=k+3 := by omega
  clear hk;subst g
  constructor
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,CycleHit.edge_count]
  · intro x y; rw [simple_walk_cycle_mean_hit_quadratic]
    simp only [CycleMetric.R,CycleHit.R,CycleHit.height,Nat.cast_add,Nat.cast_ofNat]

theorem all (g : ℕ) (hg : 3≤g) (k : ℕ) (L : Fin k → ℕ) (r : Fin k → Fin g) :
    let G := cycle_with_pendant_paths g k L r
    G.Connected ∧ Nat.card G.edgeSet=edges g L ∧ ∀ x y : V g k L,
      simple_walk_mean_hit G x y=(edges g L:ℚ)*resistance L r x y+potential L r y-potential L r x := by
  classical
  induction k with
  | zero =>
    let e := baseIso g L r
    letI : Nonempty (Fin g) := ⟨⟨0,by omega⟩⟩
    have hcycle : (cycleGraph g).Connected := { preconnected := cycleGraph_preconnected }
    refine ⟨e.connected_iff.mp hcycle,?_,?_⟩
    · rw [←Nat.card_congr e.mapEdgeSet,(bare hg).1];simp [edges]
    · intro x y
      obtain ⟨u,rfl⟩ := e.surjective x
      obtain ⟨v,rfl⟩ := e.surjective y
      rw [← simple_walk_mean_hit_iso _ _ e,(bare hg).2]
      change _=(edges g L:ℚ)*resistance L r (.inr u) (.inr v)+potential L r (.inr v)-potential L r (.inr u)
      simp [edges,resistance,depth,root,potential,localTerm,P]
  | succ k ih =>
    let C := cycle_with_pendant_paths g k (tail L) (tail r)
    let o : V g k (tail L) := .inr (r 0)
    let A := tree_attach_pendant_path (L 0) C o
    let G := cycle_with_pendant_paths g (k+1) L r
    let e : A ≃g G := stepIso g k L r
    obtain ⟨hc,he,hH⟩ := ih (tail L) (tail r)
    change C.Connected at hc
    change Nat.card C.edgeSet=edges g (tail L) at he
    have cc : C.edgeFinset.card=edges g (tail L) := by
      rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card];exact he
    have hm : 0<C.edgeFinset.card := by rw [cc];unfold edges;omega
    have cs : A.Connected := (tree_attach_pendant_path_geometry _ C hc o).1
    refine ⟨e.connected_iff.mp cs,?_,?_⟩
    · rw [←Nat.card_congr e.mapEdgeSet,edges_succ]
      by_cases hz : L 0=0
      · change Nat.card (tree_attach_pendant_path (L 0) C o).edgeSet=_
        rw [hz,Nat.add_zero,←Nat.card_congr (CycleArmKernel.zeroIso C o).mapEdgeSet,he]
      · change Nat.card (tree_attach_pendant_path (L 0) C o).edgeSet=_
        rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,tree_attach_pendant_path_edge_count_positive _ C o (by omega),cc]
    · intro x y
      obtain ⟨u,rfl⟩ := e.surjective x
      obtain ⟨v,rfl⟩ := e.surjective y
      rw [← simple_walk_mean_hit_iso _ _ e]
      have hh (x y) : simple_walk_mean_hit C x y=
          (C.edgeFinset.card:ℚ)*resistance (tail L) (tail r) x y+potential (tail L) (tail r) y-potential (tail L) (tail r) x := by
        rw [cc];exact hH _ _
      have step := simple_walk_pendant_resistance_potential_extension C hc o (L 0) hm
        (resistance (tail L) (tail r)) (potential (tail L) (tail r)) hh u v
      change simple_walk_mean_hit A u v=(edges g L:ℚ)*resistance L r (push L u) (push L v)+
        potential L r (push L v)-potential L r (push L u)
      rw [step_R (by omega),step_F (by omega),step_F (by omega),edges_succ]
      simpa only [cc] using step
end CycleMany

open Finset

open Finset in
theorem cycle_pendant_paths_directed_hit_kernel (g k : ℕ) (hg : 3≤g)
    (L : Fin k → ℕ) (r : Fin k → Fin g)
    (x y : (Σ i, Fin (L i)) ⊕ Fin g) :
    let T : ℚ := ∑ i,(L i:ℚ)
    let M : ℚ := (g:ℚ)+T
    let R := fun v w : Fin g =>
      let d : ℚ := (v-w).val
      d*((g:ℚ)-d)/g
    let root : ((Σ i, Fin (L i)) ⊕ Fin g) → Fin g := Sum.elim (fun p => r p.1) id
    let depth : ((Σ i, Fin (L i)) ⊕ Fin g) → ℚ := Sum.elim (fun p => (p.2.val:ℚ)+1) (fun _ => 0)
    let P := fun v => ∑ j, (L j:ℚ)*R v (r j)
    let F := fun v => P (root v) + Sum.elim (fun p => depth v*(M-2*(L p.1:ℚ)+depth v)) (fun _ => 0) v
    let K := match x,y with
      | .inl i,.inl j => if i.1=j.1 then |depth x-depth y| else depth x+depth y+R (root x) (root y)
      | _,_ => depth x+depth y+R (root x) (root y)
    simple_walk_mean_hit (cycle_with_pendant_paths g k L r) x y = M*K + F y-F x := by
  have e := (CycleMany.all g hg k L r).2.2 x y
  have hM : (CycleMany.edges g L:ℚ)=(g:ℚ)+∑ i,(L i:ℚ) := by simp [CycleMany.edges]
  rcases x with ⟨i,d⟩|v <;> rcases y with ⟨j,t⟩|w <;>
    simpa [CycleMany.resistance,CycleMany.potential,CycleMany.localTerm,CycleMany.root,
      CycleMany.depth,CycleMany.P,CycleMetric.R,hM] using e
