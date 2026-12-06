import AFTD.Prelude
import AFTD.Kb.Tcs.CycleWithPendantPaths
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceSharpDensityDichotomy
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndexIso
import AFTD.Kb.Tcs.CyclePendantPathsDirectedHitKernel
import AFTD.Kb.Tcs.SimpleWalkPendantResistancePotentialExtension
import AFTD.Kb.Tcs.TreeAttachPendantPathUnicyclicGirth
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapIso
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.IsUnicyclic
import AFTD.Kb.Tcs.V

/-!
# cycle_common_root_compress_within_two_groups

Topic: graphs   Node: 1a40bc2c391c

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

For any partition of co-located cycle arms, independently replacing each group by a single arm of its total length weakly increases the index.
-/

open SimpleGraph
namespace UnicyclicLeaf

def attachCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (q : ℕ)
    (e : G ≃g H) (r : V) :
    tree_attach_pendant_path q G r ≃g tree_attach_pendant_path q H (e r) where
  toEquiv := Equiv.sumCongr (Equiv.refl _) e.toEquiv
  map_rel_iff' := by
    rintro (i|u) (j|v) <;> simp [Equiv.sumCongr_apply,tree_attach_pendant_path,e.map_rel_iff]

def translate (g : ℕ) (hg : 0<g) (s : Fin g) : cycleGraph g ≃g cycleGraph g := by
  letI : NeZero g := ⟨hg.ne'⟩
  refine ⟨Equiv.addRight s,?_⟩
  intro u v
  simp only [Equiv.coe_addRight,cycleGraph_adj',add_sub_add_right_eq_sub]

theorem translate_root {g : ℕ} (hg : 0<g) (r s : Fin g) :
    translate g hg (s-r) r=s := by
  letI : NeZero g := ⟨hg.ne'⟩
  change r+(s-r)=s;abel

theorem root_independent (g q : ℕ) (hg : 0<g) (r s : Fin g) :
    Nonempty (tree_attach_pendant_path q (cycleGraph g) r ≃g tree_attach_pendant_path q (cycleGraph g) s) := by
  have e := attachCongr q (translate g hg (s-r)) r
  rw [translate_root hg r s] at e;exact ⟨e⟩

theorem uniIso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : is_unicyclic G) : is_unicyclic H := by
  classical
  refine ⟨e.connected_iff.mp h.1,?_⟩
  rw [SimpleGraph.edgeFinset_card,←Fintype.card_congr e.mapEdgeSet,←Fintype.card_congr e.toEquiv]
  simpa only [SimpleGraph.edgeFinset_card] using h.2

end UnicyclicLeaf

open Finset SimpleGraph
namespace CycleCompress
structure Marked where
  V : Type
  fin : Fintype V
  G : SimpleGraph V
  r : V
attribute [local instance] Marked.fin

def arm (q : ℕ) (X : Marked) : Marked :=
  ⟨Fin q ⊕ X.V,inferInstance,tree_attach_pendant_path q X.G X.r,.inr X.r⟩
noncomputable def index (X : Marked) := simple_walk_hitting_time_index X.G
def good (X : Marked) := is_unicyclic X.G ∧ 2 ≤ Fintype.card X.V

structure Map (X Y : Marked) where
  e : X.G ≃g Y.G
  root : e X.r=Y.r

def Map.sym {X Y : Marked} (f : Map X Y) : Map Y X :=
  ⟨f.e.symm,by rw [←f.root];exact f.e.left_inv _⟩
def Map.trans {X Y Z : Marked} (f : Map X Y) (h : Map Y Z) : Map X Z :=
  ⟨f.e.trans h.e,by change h.e (f.e X.r)=_;rw [f.root,h.root]⟩
def Map.lift {X Y : Marked} (f : Map X Y) (q : ℕ) : Map (arm q X) (arm q Y) := by
  refine ⟨{ toEquiv := Equiv.sumCongr (Equiv.refl _) f.e.toEquiv, map_rel_iff' := ?_ },?_⟩
  · intro x y
    change (tree_attach_pendant_path q Y.G Y.r).Adj
      ((Equiv.sumCongr (Equiv.refl _) f.e.toEquiv) x) ((Equiv.sumCongr (Equiv.refl _) f.e.toEquiv) y) ↔ _
    rw [←f.root]
    exact (UnicyclicLeaf.attachCongr q f.e X.r).map_rel_iff
  · change Sum.inr (f.e X.r)=Sum.inr Y.r;rw [f.root]
theorem Map.value {X Y : Marked} (f : Map X Y) : index X=index Y :=
  simple_walk_hitting_time_index_iso _ _ f.e

def zero (X : Marked) : Map X (arm 0 X) := ⟨CycleArmKernel.zeroIso X.G X.r,rfl⟩
def swap (X : Marked) (p q : ℕ) : Map (arm p (arm q X)) (arm q (arm p X)) :=
  ⟨tree_attach_pendant_paths_swap_iso p q X.G X.r,rfl⟩

theorem good_arm (X : Marked) (h : good X) (q : ℕ) : good (arm q X) := by
  refine ⟨(tree_attach_pendant_path_unicyclic_girth q X.G h.1 X.r).1,?_⟩
  change 2 ≤ Fintype.card (Fin q ⊕ X.V)
  rw [Fintype.card_sum,Fintype.card_fin];have := h.2;omega

theorem count {V : Type*} [Fintype V] (G : SimpleGraph V) (h : is_unicyclic G) :
    Nat.card G.edgeSet=Fintype.card V := by
  classical
  rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
  exact h.2

theorem ordered (X : Marked) (h : good X) (a b : ℕ) (ha : 1≤a) (hab : a≤b) :
    index (arm a (arm b X)) ≤ index (arm (a+b) X) := by
  classical
  let p := Fintype.card X.V
  let f := Fintype.equivFin X.V
  let H := X.G.map f
  let Y : Marked := ⟨Fin p,inferInstance,H,f X.r⟩
  let e : Map X Y := ⟨SimpleGraph.Iso.map f X.G,rfl⟩
  have hy := UnicyclicLeaf.uniIso e.e h.1
  change is_unicyclic H at hy
  have he : H.edgeFinset.card=p := by
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card,count H hy,Fintype.card_fin]
  have hd : H.edgeFinset.card≤4*(p-1) := by have := h.2;change 2≤p at this;omega
  have hp := (simple_walk_rooted_splice_sharp_density_dichotomy p h.2 H hy.1 Y.r).1 hd a b ha hab
  rw [((e.lift b).lift a).value,(e.lift (a+b)).value]
  exact (sub_pos.mp hp).le

theorem merge (X : Marked) (hx : good X) (a b : ℕ) :
    index (arm a (arm b X)) ≤ index (arm (a+b) X) := by
  rcases Nat.eq_zero_or_pos a with h|ha
  · subst a;rw [Nat.zero_add,←(zero (arm b X)).value]
  rcases Nat.eq_zero_or_pos b with h|hb
  · subst b;rw [Nat.add_zero,←((zero X).lift a).value]
  rcases le_total a b with h|h
  · exact ordered X hx a b ha h
  · rw [(swap X a b).value,Nat.add_comm a b];exact ordered X hx b a hb h

def bouquet (g k : ℕ) (L : Fin k → ℕ) (o : Fin g) : Marked :=
  ⟨CycleMany.V g k L,inferInstance,cycle_with_pendant_paths g k L (fun _ => o),.inr o⟩
def bare (g : ℕ) (o : Fin g) : Marked := ⟨Fin g,inferInstance,cycleGraph g,o⟩

def peel (g k : ℕ) (L : Fin (k+1) → ℕ) (o : Fin g) :
    Map (arm (L 0) (bouquet g k (CycleMany.tail L) o)) (bouquet g (k+1) L o) :=
  ⟨CycleMany.stepIso g k L (fun _ => o),rfl⟩
def empty (g : ℕ) (L : Fin 0 → ℕ) (o : Fin g) : Map (bare g o) (bouquet g 0 L o) :=
  ⟨CycleMany.baseIso g L (fun _ => o),rfl⟩

theorem good_bouquet (g k : ℕ) (hg : 3≤g) (L : Fin k → ℕ) (o : Fin g) : good (bouquet g k L o) := by
  classical
  have all := CycleMany.all g hg k L (fun _ => o)
  have card : Fintype.card (CycleMany.V g k L)=CycleMany.edges g L := by simp [CycleMany.V,CycleMany.edges,add_comm]
  refine ⟨⟨all.1,?_⟩,?_⟩
  · change (cycle_with_pendant_paths g k L (fun _ => o)).edgeFinset.card=Fintype.card (CycleMany.V g k L)
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card,all.2.1,card]
  · change 2≤Fintype.card (CycleMany.V g k L);rw [card];unfold CycleMany.edges;omega
end CycleCompress

open Finset SimpleGraph
namespace CycleCompress
attribute [local instance] Marked.fin

def pile {k : ℕ} (L : Fin k → ℕ) (f : Fin k → Bool) (v : Bool) := ∑ i,if f i=v then L i else 0

theorem pile_succ {k : ℕ} (L : Fin (k+1) → ℕ) (f : Fin (k+1) → Bool) (v : Bool) :
    pile L f v=(if f 0=v then L 0 else 0)+pile (CycleMany.tail L) (CycleMany.tail f) v := by
  unfold pile CycleMany.tail;rw [Fin.sum_univ_succ]

theorem compress (g : ℕ) (hg : 3≤g) (o : Fin g) (k : ℕ) (L : Fin k → ℕ)
    (f : Fin k → Bool) (a b : ℕ) :
    index (arm a (arm b (bouquet g k L o))) ≤
      index (arm (a+pile L f true) (arm (b+pile L f false) (bare g o))) := by
  induction k generalizing a b with
  | zero =>
    simpa [pile] using
      (((empty g L o).lift b).lift a).value.symm.le
  | succ k ih =>
    let X := bouquet g k (CycleMany.tail L) o
    let t := L 0
    have goodX : good X := good_bouquet g k hg _ o
    have start : index (arm a (arm b (bouquet g (k+1) L o)))=index (arm a (arm b (arm t X))) :=
      (((peel g k L o).lift b).lift a).value.symm
    rw [start,pile_succ,pile_succ]
    cases hf : f 0 with
    | true =>
      simp only [if_true,Bool.true_eq_false,if_false,Nat.zero_add,Nat.add_zero]
      have e := merge (arm b X) (good_arm X goodX b) a t
      rw [((swap X b t).lift a).value]
      exact e.trans (by simpa only [Nat.add_assoc,t] using ih (CycleMany.tail L) (CycleMany.tail f) (a+t) b)
    | false =>
      simp only [if_true,Bool.false_eq_true,if_false,Nat.zero_add,Nat.add_zero]
      rw [(swap (arm t X) a b).value,((swap X a t).lift b).value]
      have e := merge (arm a X) (good_arm X goodX a) b t
      have s := (swap X (b+t) a).value
      exact (e.trans_eq s).trans (by simpa only [Nat.add_assoc,t] using ih (CycleMany.tail L) (CycleMany.tail f) a (b+t))

end CycleCompress

open CycleCompress

open Finset in
theorem cycle_common_root_compress_within_two_groups (g k : ℕ) (hg : 3≤g)
    (L : Fin k → ℕ) (hL : ∀ i, 0<L i) (r : Fin g) (I : Finset (Fin k)) :
    let a := ∑ i ∈ I,L i
    let b := ∑ i ∈ univ \ I,L i
    simple_walk_hitting_time_index (cycle_with_pendant_paths g k L (fun _ => r)) ≤
      simple_walk_hitting_time_index (tree_attach_pendant_path a
        (tree_attach_pendant_path b (SimpleGraph.cycleGraph g) r) (.inr r)) := by
  classical
  let f := fun i => decide (i∈I)
  have hA : pile L f true=∑ i ∈ I,L i := by
    simp [pile,f,←sum_filter]
  have hB : pile L f false=∑ i ∈ univ \ I,L i := by
    have e : univ.filter (fun i : Fin k => i∉I)=univ \ I := by ext i;simp
    unfold pile; simp only [f,decide_eq_false_iff_not]; rw [←sum_filter,e]
  have h := compress g hg r k L f 0 0
  rw [hA,hB,Nat.zero_add,Nat.zero_add] at h
  let X := bouquet g k L r
  exact ((zero X).value.trans (zero (arm 0 X)).value).le.trans h
