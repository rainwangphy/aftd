import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440CompressedIntervalBudget
import AFTD.Kb.Tcs.Op3440EmptyStepSeparator
import AFTD.Kb.Tcs.Op3440PrivateCircuitReduction
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440ExactTrackCharge
import AFTD.Kb.Tcs.Op3440MixedIntersectionConnectedCycleRemainder
import AFTD.Kb.Tcs.Op3440MixedIntersectionExteriorCycles
import AFTD.Kb.Tcs.Op3440TwoFixedPathsSeventyFour
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ShortCyclesTwoVertexCut
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Support

/-!
# op3440_mixed_intersection_parity_rank

Topic: graphs   Node: 5ec6335dda91

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. Uses the parity of pinned decompositions in Cycles and edge colourings, Theorem 2.1, https://www.dpmms.cam.ac.uk/~agt2/HC.pdf. Compare parity computations for edge decompositions https://arxiv.org/abs/1005.2281. Adapts the argument of arXiv:2609.20724, Theorem 4.2, via op3440_two_fixed_paths_seventy_four and uses op3440_mixed_intersection_exterior_cycles. Experiments 63524, 63531, 63533, 63537 and 63538.

Let W be a finite type with decidable equality. Take a simple graph G on W and a natural k ≥ 8 with simple_graph_is_k_connected G k. For u,v,a,b in W take a simple path P from u to v, an edge e from b to a and a walk Q from a to b for which Walk.cons e Q is a cycle. Assume that every simple path in G has length at most P.length and every cycle has length at most (Walk.cons e Q). Let X be a finset of W such that each w belongs to X if and only if w is in both P.support and Q.support. Assume m = X.card is less than k.
Use the definitions in OP3440.GapRank. For arbitrary functions j and jump from W to W, take witnesses rp of Steps P X j and tq of Steps Q X jump. Thus X is nonempty and each function sends every site to a distinct next site, minimizing positive cyclic distance among X, injectively on X. Use one step for the wrap from the end of either walk to its beginning. Let A = (emptySteps P X j).card and B = (emptySteps Q X jump).card count cyclic distances of one.
For any reference track z in Bool × ↥X let h = parityRank (nextSite rp tq) z. This is the dimension over the field of two elements of the span of the rows defined above. At a site w select two incident tracks indexed by color. For each track the row counts modulo two the colorings giving that track a different color from z, respecting both pins, with two incident tracks per color at every site and injective test map. The test map sends binary weights to sums in each color at each site other than w and the weights of the two pins.
For all the given choices the six simultaneous bounds are h ≤ A, h ≤ B, h+2 ≤ m, 2k+h ≤ 2m+2(m−h+1)², k ≤ 128 max(m−A,m−B), and k ≤ 128(m−h).
-/

set_option maxHeartbeats 3000000
namespace OP3440.GapRank
open Finset SimpleGraph
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v a b : W}
  {P : G.Walk u v} {Q : G.Walk a b} {X : Finset W} {j jump : W → W}

def distance (P : G.Walk u v) (x y : W) : ℕ :=
  let i := P.support.idxOf x
  let l := P.support.idxOf y
  if i < l then l - i else l + (P.length+1) - i

structure Steps (P : G.Walk u v) (X : Finset W) (j : W → W) : Prop where
  mem : ∀ x ∈ X, x ∈ P.support
  pos : X.Nonempty
  into : ∀ x ∈ X, j x ∈ X
  inj : Set.InjOn j ↑X
  ne : ∀ x ∈ X, x ≠ j x
  step : ∀ x ∈ X, ∀ y ∈ X, distance P x (j x) ≤ distance P x y

def emptySteps (P : G.Walk u v) (X : Finset W) (j : W → W) : Finset ↥X :=
  univ.filter fun i => distance P i.val (j i) = 1

def nextSite (r : Steps P X j) (t : Steps Q X jump) (d : Bool) : ↥X → ↥X :=
  if d then fun i => ⟨jump i,t.into i i.property⟩ else fun i => ⟨j i,r.into i i.property⟩

variable {U D : Type*} [Fintype U] [Fintype D] [DecidableEq U] [DecidableEq D]

def incident (s : Bool → U → U) (w : U) : Finset (Bool × U) :=
  univ.filter fun e => e.2 = w ∨ s e.1 e.2 = w

def colored (I : U → Finset D) (A : D → Bool) (w : U) (d : Bool) :=
  (I w).filter fun e => A e = d

def pinned (I : U → Finset D) (p : Bool → D) (A : D → Bool) : Prop :=
  (∀ d, A (p d) = d) ∧ ∀ w d, (colored I A w d).card = 2

def test (I : U → Finset D) (w : U) (p : Bool → D) (A : D → Bool)
    (B : D → ZMod 2) : ({v : U // v ≠ w} × Bool) ⊕ Bool → ZMod 2
  | .inl (v,d) => ∑ e ∈ colored I A v d, B e
  | .inr d => B (p d)

def admissible (I : U → Finset D) (w : U) (p : Bool → D) (A : D → Bool) : Prop :=
  pinned I p A ∧ Function.Injective (test I w p A)

open scoped Classical in
noncomputable def row (I : U → Finset D) (w : U) (p : Bool → D) (z e : D) : ZMod 2 :=
  ∑ A : D → Bool, if admissible I w p A ∧ A e ≠ A z
    then 1 else 0

noncomputable def rowSpace (I : U → Finset D) (z : D) : Submodule (ZMod 2) (D → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ w p, (∀ d, p d ∈ I w) ∧ row I w p z = f}

noncomputable def parityRank (s : Bool → U → U) (z : Bool × U) : ℕ :=
  Module.finrank (ZMod 2) (rowSpace (incident s) z)

end OP3440.GapRank

open Finset SimpleGraph OP3440.Trace OP3440.Cord OP3440.Cover OP3440.GapRank in
theorem op3440_mixed_intersection_parity_rank {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (k : ℕ) (hk : 8 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v a b : W} (P : G.Walk u v) (hp : P.IsPath)
    (hP : ∀ x y, ∀ R : G.Walk x y, R.IsPath → R.length ≤ P.length)
    (e : G.Adj b a) (Q : G.Walk a b) (hc : (Q.cons e).IsCycle)
    (hC : ∀ x, ∀ R : G.Walk x x, R.IsCycle → R.length ≤ (Q.cons e).length)
    (X : Finset W) (sites : ∀ z, z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support)
    (hdef : X.card < k) {j jump : W → W} (rp : Steps P X j) (tq : Steps Q X jump) (z : Bool × ↥X) :
    let h := parityRank (nextSite rp tq) z
    h ≤ (emptySteps P X j).card ∧ h ≤ (emptySteps Q X jump).card ∧ h + 2 ≤ X.card ∧
      2*k + h ≤ 2*X.card + 2*(X.card - h + 1)^2 ∧
      k ≤ 128 * max (X.card - (emptySteps P X j).card) (X.card - (emptySteps Q X jump).card) ∧
      k ≤ 128 * (X.card - h) := by
  classical
  have r : Rim P X j := ⟨rp.mem,rp.pos,rp.into,rp.inj,rp.ne,rp.step⟩
  have t : Rim Q X jump := ⟨tq.mem,tq.pos,tq.into,tq.inj,tq.ne,tq.step⟩
  change let h := dimension (successors r t) z;
    h ≤ (blanks P X j).card ∧ h ≤ (blanks Q X jump).card ∧ h + 2 ≤ X.card ∧
      2*k + h ≤ 2*X.card + 2*(X.card - h + 1)^2 ∧
      k ≤ 128 * max (X.card - (blanks P X j).card) (X.card - (blanks Q X jump).card) ∧
      k ≤ 128 * (X.card - h)
  have h2 : 2 ≤ k := by omega
  have hq := ((SimpleGraph.Walk.cons_isCycle_iff Q e).mp hc).1
  have hc2 : 2 ≤ Q.length+1 := (show 2 ≤ 3 by decide).trans hc.three_le_length
  obtain ⟨N,hI,hbody,hroom,active,join⟩ := OP3440.Trace.expose G k hk hG P hp hP e Q hc hC
    X sites hdef r t z
  have test := op3440_incident_parity_space hc2 hP hC N (orders r t) hI active join z
  have red := test false (blanks P X j) (by rw [hbody]; exact OP3440.Trace.full hp r)
  have blue := test true (blanks Q X jump) (by rw [hbody]; exact OP3440.Trace.full hq t)
  refine ⟨red,blue,(Nat.add_le_add_right blue 2).trans (misses h2 hG hp hP e hc hC sites hdef t),?_⟩
  have bigger : Q.length+1 ≤ P.length+1 :=
    op3440_longest_cycle_length_le_longest_path_length_add_one G P hP _ hc
  obtain ⟨i,x,hx⟩ := active false
  rw [hbody] at hx
  have hxp : x ∈ P.support := (show x ∈ OP3440.Cover.strip P i (j i) from hx).1
  have hxo : x ∉ (Q.cons e).support := by
    intro he
    rw [SimpleGraph.Walk.support_cons,List.mem_cons] at he
    have hxq : x ∈ Q.support := he.elim (fun h => h.symm ▸ Q.end_mem_support) id
    exact (clear r t _ _ hx).1 ((sites _).mpr ⟨hxp,hxq⟩)
  have long : 2*k ≤ Q.length+1 := by
    have hh := op3440_external_path_circumference G k h2 hG _ hc hC
      (SimpleGraph.Walk.nil : G.Walk x x) (by simp) (by simpa using hxo) (by simp; omega)
    simpa using hh
  have estimate := op3440_empty_step_separator (P := P) (Q := Q) hG ⟨hp,hP _ _⟩
    ⟨hq,OP3440.edge_max e rfl hc.three_le_length hC⟩ (long.trans bigger) long hC
    (fun z q h => (hC z q h).trans bigger) sites hdef r t
  let h := dimension (successors r t) z
  have ba : X.card - (blanks P X j).card + 1 ≤ X.card - h + 1 := by unfold h; omega
  have bb : X.card - (blanks Q X jump).card + 1 ≤ X.card - h + 1 := by unfold h; omega
  have hh := Nat.mul_le_mul ba bb
  constructor
  · change 2*k + h ≤ 2*X.card + 2*(X.card - h + 1)^2
    rw [sq]
    dsimp only at estimate
    change h ≤ _ at red
    omega
  let d := (2*Q.length)/(k-1)-4
  have hmax : OP3440.Long Q := ⟨hq,OP3440.edge_max e rfl hc.three_le_length hC⟩
  have hlow : 4 ≤ (2*Q.length)/(k-1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
    omega
  have hi : (k-1)*(d+4) ≤ 2*Q.length := by
    rw [Nat.mul_comm,show d+4 = (2*Q.length)/(k-1) from Nat.sub_add_cancel hlow]
    exact Nat.div_mul_le_self _ _
  have hd : OP3440.Linear.Short G {v | v ∉ Q.support} d := by
    intro L hL
    have hle : L+4 ≤ (2*Q.length)/(k-1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
      rw [Nat.mul_comm]
      exact OP3440.Fans.Strong.fixed_circuit hG h2 hmax (by omega) hL
    unfold d
    omega
  have lo : k < 480*d + 3010 := by
    by_contra! he
    have hs := op3440_mixed_intersection_exterior_cycles G k hG P hp hP _ hc hC d he
      (fun x D hD ho => hd _ ⟨_,_,D.dropLast,hD.isPath_dropLast,
        SimpleGraph.Walk.adj_penultimate hD.not_nil,fun v hv hv' =>
        (ho v ((OP3440.mem_dl hD _).mp hv)).2
          (List.mem_cons_of_mem b hv'),SimpleGraph.Walk.length_dropLast_add_one hD.not_nil⟩)
    have eq : {z : W | z ∈ P.support ∧ z ∈ (Q.cons e).support} = (X : Set W) := by
      ext l
      change l ∈ P.support ∧ l ∈ (Q.cons e).support ↔ l ∈ X
      rw [sites,SimpleGraph.Walk.support_cons,List.mem_cons]
      have he : l = b → l ∈ Q.support := fun he => he.symm ▸ Q.end_mem_support
      tauto
    rw [eq,Set.ncard_coe_finset] at hs
    omega
  have bound := op3440_compressed_interval_budget hG ⟨hp,hP _ _⟩ hmax (by omega) long
    hC sites hdef r t (misses h2 hG hp hP e hc hC sites hdef t) d hd lo hi
  exact ⟨bound,by omega⟩
