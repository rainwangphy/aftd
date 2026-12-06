import AFTD.Prelude
import AFTD.Kb.Tcs.CycleWithPendantPaths
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.IsUnicyclic
import AFTD.Kb.Tcs.UnicyclicGraphInductionFromCycleByLeafAdditions
import AFTD.Kb.Tcs.CycleCommonRootCompressWithinTwoGroups
import AFTD.Kb.Tcs.CyclePendantPathsDirectedHitKernel
import AFTD.Kb.Tcs.TreeAttachPendantPathUnicyclicGirth
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapRootsIso
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapIso
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.V

/-!
# unicyclic_pendant_arm_normal_form_or_common_branch

Topic: graphs   Node: 1ec1c2a15e97

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

Every fixed-girth unicyclic graph is either a cycle with at most one positive path per cycle vertex, or it has two pendant arms at one common parent whose deletion leaves a unicyclic core of the same girth.
-/

open SimpleGraph Finset
namespace UnicyclicForest

def tip (p : ℕ) (hp : 0 < p) : Fin p := ⟨p-1,by omega⟩

def concat {V : Type*} (p b : ℕ) (hp : 0 < p) (G : SimpleGraph V) (r : V) :
    tree_attach_pendant_path b (tree_attach_pendant_path p G r) (.inl (tip p hp)) ≃g
      tree_attach_pendant_path (p+b) G r where
  toEquiv := (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
    ((Equiv.sumComm _ _).trans finSumFinEquiv) (Equiv.refl _))
  map_rel_iff' := by
    rintro (i|(j|u)) (k|(l|v))
    · change (p+i.val+1=p+k.val ∨ p+k.val+1=p+i.val) ↔ i.val+1=k.val ∨ k.val+1=i.val
      omega
    · change (p+i.val+1=l.val ∨ l.val+1=p+i.val) ↔ i.val=0 ∧ (Sum.inl l : Fin p ⊕ V)=Sum.inl (tip p hp)
      simp only [Sum.inl.injEq,Fin.ext_iff,tip];have := l.isLt;omega
    · change (p+i.val=0 ∧ v=r) ↔ i.val=0 ∧ Sum.inr v=Sum.inl (tip p hp)
      simp;omega
    · change (j.val+1=p+k.val ∨ p+k.val+1=j.val) ↔ k.val=0 ∧ (Sum.inl j : Fin p ⊕ V)=Sum.inl (tip p hp)
      simp only [Sum.inl.injEq,Fin.ext_iff,tip];have := j.isLt;omega
    · rfl
    · rfl
    · change (p+k.val=0 ∧ u=r) ↔ k.val=0 ∧ Sum.inr u=Sum.inl (tip p hp)
      simp;omega
    · rfl
    · rfl

def permute {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) (e : Fin k ≃ Fin k) :
    cycle_with_pendant_paths g k (L ∘ e) (r ∘ e) ≃g cycle_with_pendant_paths g k L r where
  toEquiv := Equiv.sumCongr (Equiv.sigmaCongrLeft (β:=fun j => Fin (L j)) e) (Equiv.refl _)
  map_rel_iff' := by
    rintro (⟨i,x⟩|u) (⟨j,y⟩|v)
    · change ((e i=e j) ∧ _) ↔ i=j ∧ _;rw [e.injective.eq_iff];rfl
    · rfl
    · rfl
    · rfl

def insert {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) (q : ℕ) (s : Fin g) :
    tree_attach_pendant_path q (cycle_with_pendant_paths g k L r) (.inr s) ≃g
      cycle_with_pendant_paths g (k+1) (Fin.cons q L) (Fin.cons s r) :=
  CycleMany.stepIso g k (Fin.cons q L) (Fin.cons s r)

def isolate {g k : ℕ} (L : Fin (k+1) → ℕ) (r : Fin (k+1) → Fin g) (e : Fin (k+1) ≃ Fin (k+1)) :
    tree_attach_pendant_path (L (e 0)) (cycle_with_pendant_paths g k
      (fun j => L (e j.succ)) (fun j => r (e j.succ))) (.inr (r (e 0))) ≃g
      cycle_with_pendant_paths g (k+1) L r :=
  (CycleMany.stepIso g k (L ∘ e) (r ∘ e)).trans (permute L r e)

def castAttach {V : Type*} (G : SimpleGraph V) (r : V) {p q : ℕ} (h : p=q) :
    tree_attach_pendant_path p G r ≃g tree_attach_pendant_path q G r := by
  subst q;exact SimpleGraph.Iso.refl

def liftEq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (q : ℕ) {s : V} {r : W} (he : e s=r) :
    tree_attach_pendant_path q G s ≃g tree_attach_pendant_path q H r := by
  have a := UnicyclicLeaf.attachCongr q e s
  rwa [he] at a

end UnicyclicForest

open SimpleGraph Finset CycleCompress
namespace UnicyclicForest
attribute [local instance] Marked.fin

def Bouquet {V : Type} (g : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (L : Fin k → ℕ) (r : Fin k → Fin g), (∀ i,0 < L i) ∧
    Function.Injective r ∧ Nonempty (G ≃g cycle_with_pendant_paths g k L r)

def Fork {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (X : Marked) (a b : ℕ), good X ∧ 0 < a ∧ 0 < b ∧
    Nonempty (G ≃g (arm a (arm b X)).G)

def Shape {V : Type} (g : ℕ) (G : SimpleGraph V) := Bouquet g G ∨ Fork G

theorem move {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {g : ℕ}
    (e : G ≃g H) (h : Shape g H) : Shape g G := by
  rcases h with ⟨k,L,r,hl,hi,⟨t⟩⟩|⟨X,a,b,hX,ha,hb,⟨t⟩⟩
  · exact Or.inl ⟨k,L,r,hl,hi,⟨e.trans t⟩⟩
  · exact Or.inr ⟨X,a,b,hX,ha,hb,⟨e.trans t⟩⟩

def remark {V : Type} [Fintype V] (G : SimpleGraph V) (r : V) : Marked :=
  ⟨V,inferInstance,G,r⟩

theorem good_any_bouquet {g k : ℕ} (hg : 3 ≤ g) (L : Fin k → ℕ) (r : Fin k → Fin g)
    (v : CycleMany.V g k L) : good (remark (cycle_with_pendant_paths g k L r) v) := by
  classical
  have all := CycleMany.all g hg k L r
  have card : Fintype.card (CycleMany.V g k L)=CycleMany.edges g L := by simp [CycleMany.V,CycleMany.edges,add_comm]
  refine ⟨⟨all.1,?_⟩,?_⟩
  · change (cycle_with_pendant_paths g k L r).edgeFinset.card=Fintype.card (CycleMany.V g k L)
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card,all.2.1,card]
  · change 2≤Fintype.card (CycleMany.V g k L);rw [card];unfold CycleMany.edges;omega

theorem good_remark (X : Marked) (h : good X) (r : X.V) : good (remark X.G r) := h

theorem castAttach_left {V : Type} (G : SimpleGraph V) (r : V) {p q : ℕ} (h : p=q) (i : Fin p) :
    castAttach G r h (.inl i)=.inl (Fin.cast h i) := by subst q;rfl

def splitAt (X : Marked) {q : ℕ} (i : Fin q) :
    tree_attach_pendant_path (q-(i.val+1)) (arm (i.val+1) X).G (.inl (tip (i.val+1) (by omega))) ≃g
      (arm q X).G :=
  (concat (i.val+1) (q-(i.val+1)) (by omega) X.G X.r).trans
    (castAttach X.G X.r (by have := i.isLt;omega))

theorem splitAt_joint (X : Marked) {q : ℕ} (i : Fin q) :
    splitAt X i (.inr (.inl (tip (i.val+1) (by omega))))=.inl i := by
  change castAttach X.G X.r _ (.inl _) = _
  rw [castAttach_left]
  congr 1

theorem add_inside (X : Marked) (hX : good X) {q : ℕ} (i : Fin q) (h : i.val+1 < q) :
    Fork (tree_attach_pendant_path 1 (arm q X).G (.inl i)) := by
  let Y := arm (i.val+1) X
  let u : Y.V := .inl (tip (i.val+1) (by omega))
  let Z := remark Y.G u
  have ez := liftEq (splitAt X i) 1 (splitAt_joint X i)
  exact ⟨Z,1,q-(i.val+1),good_remark Y (good_arm X hX _) u,by decide,by omega,⟨ez.symm⟩⟩

def add_tip (X : Marked) {q : ℕ} (i : Fin q) (h : i.val+1=q) :
    tree_attach_pendant_path 1 (arm q X).G (.inl i) ≃g (arm (q+1) X).G := by
  have hq : 0 < q := by omega
  have hi : i=tip q hq := by apply Fin.ext;change i.val=q-1;omega
  rw [hi]
  exact concat q 1 hq X.G X.r

end UnicyclicForest

open Finset SimpleGraph CycleCompress
namespace UnicyclicForest
attribute [local instance] Marked.fin

theorem fork_outer (g : ℕ) (X : Marked) (hx : good X) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : Fin a) : Shape g (tree_attach_pendant_path 1 (arm a (arm b X)).G (.inl i)) := by
  by_cases last : i.val+1=a
  · exact Or.inr ⟨X,a+1,b,hx,by omega,hb,⟨add_tip (arm b X) i last⟩⟩
  · exact Or.inr (add_inside (arm b X) (good_arm X hx b) i (by have := i.isLt;omega))

theorem fork_step (g : ℕ) (X : Marked) (hx : good X) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (u : (arm a (arm b X)).V) : Shape g (tree_attach_pendant_path 1 (arm a (arm b X)).G u) := by
  rcases u with i|(j|v)
  · exact fork_outer g X hx a b ha hb i
  · have e := liftEq (tree_attach_pendant_paths_swap_iso a b X.G X.r) 1
        (show (tree_attach_pendant_paths_swap_iso a b X.G X.r) (.inr (.inl j))=.inl j from rfl)
    exact move e (fork_outer g X hx b a hb ha j)
  · let Y := remark X.G v
    let Z := remark (arm 1 Y).G (.inr X.r)
    have e := tree_attach_pendant_paths_swap_roots_iso 1 a (arm b X).G (.inr v) (.inr X.r)
    let f := tree_attach_pendant_paths_swap_roots_iso 1 b X.G v X.r
    have ef := liftEq f a (show f (.inr (.inr X.r))=.inr (.inr X.r) from rfl)
    exact Or.inr ⟨Z,a,b,good_remark _ (good_arm Y (good_remark X hx v) 1) _,ha,hb,⟨e.trans ef⟩⟩

theorem fresh_root {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) (hl : ∀ i,0 < L i)
    (hr : Function.Injective r) (v : Fin g) (hv : v ∉ Set.range r) :
    Shape g (tree_attach_pendant_path 1 (cycle_with_pendant_paths g k L r) (.inr v)) := by
  exact Or.inl ⟨k+1,Fin.cons 1 L,Fin.cons v r,fun i => Fin.cases (by change 0 < (1:ℕ);decide) hl i,
    Fin.cons_injective_of_injective hv hr,⟨insert L r 1 v⟩⟩

theorem used_root {g k : ℕ} (hg : 3 ≤ g) (L : Fin (k+1) → ℕ) (r : Fin (k+1) → Fin g)
    (hl : ∀ i,0 < L i) (i : Fin (k+1)) :
    Shape g (tree_attach_pendant_path 1 (cycle_with_pendant_paths g (k+1) L r) (.inr (r i))) := by
  classical
  let e := Equiv.swap 0 i
  have e0 : e 0=i := Equiv.swap_apply_left _ _
  rw [←e0]
  let X := remark (cycle_with_pendant_paths g k (fun j => L (e j.succ)) (fun j => r (e j.succ))) (.inr (r (e 0)))
  let f := isolate L r e
  have t := liftEq f 1 (show f (.inr (.inr (r (e 0))))=.inr (r (e 0)) from rfl)
  exact Or.inr ⟨X,1,L (e 0),good_any_bouquet hg _ _ _,by decide,hl _,⟨t.symm⟩⟩

theorem on_selected_arm {g k : ℕ} (hg : 3 ≤ g) (L : Fin (k+1) → ℕ) (r : Fin (k+1) → Fin g)
    (hl : ∀ i,0 < L i) (hr : Function.Injective r) (e : Fin (k+1) ≃ Fin (k+1)) (d : Fin (L (e 0))) :
    Shape g (tree_attach_pendant_path 1 (cycle_with_pendant_paths g (k+1) L r) (.inl ⟨e 0,d⟩)) := by
  let ls := fun j : Fin k => L (e j.succ)
  let rs := fun j : Fin k => r (e j.succ)
  let s := r (e 0)
  let q := L (e 0)
  let X := remark (cycle_with_pendant_paths g k ls rs) (.inr s)
  let f := isolate L r e
  have hx : good X := good_any_bouquet hg _ _ _
  have t := liftEq f 1 (show f (.inl d)=.inl ⟨e 0,d⟩ from rfl)
  apply move t.symm
  by_cases last : d.val+1=q
  · have t' := add_tip X d last
    have rs_inj : Function.Injective rs := fun _ _ h => Fin.succ_injective _ (e.injective (hr h))
    have fresh : s ∉ Set.range rs := by
      rintro ⟨j,h⟩
      exact (Fin.succ_ne_zero j) (e.injective (hr h))
    exact Or.inl ⟨k+1,Fin.cons (q+1) ls,Fin.cons s rs,
      fun i => Fin.cases (by omega : 0 < q+1) (fun j => hl (e j.succ)) i,
      Fin.cons_injective_of_injective fresh rs_inj,⟨t'.trans (insert ls rs (q+1) s)⟩⟩
  · exact Or.inr (add_inside X hx d (by have := d.isLt;change d.val+1 < L (e 0);change d.val+1≠L (e 0) at last;omega))

theorem bouquet_step {g k : ℕ} (hg : 3 ≤ g) (L : Fin k → ℕ) (r : Fin k → Fin g)
    (hl : ∀ i,0 < L i) (hr : Function.Injective r) (u : CycleMany.V g k L) :
    Shape g (tree_attach_pendant_path 1 (cycle_with_pendant_paths g k L r) u) := by
  classical
  rcases u with ⟨i,d⟩|v
  · cases k with
    | zero => exact i.elim0
    | succ k =>
      let e := Equiv.swap (0 : Fin (k+1)) i
      have h : e 0=i := Equiv.swap_apply_left _ _
      have selected (j : Fin (k+1)) (x : Fin (L j)) (he : j=e 0) :
          Shape g (tree_attach_pendant_path 1 (cycle_with_pendant_paths g (k+1) L r) (.inl ⟨j,x⟩)) := by
        subst j;exact on_selected_arm hg L r hl hr e x
      exact selected i d h.symm
  · by_cases hv : v ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      cases k with
      | zero => exact i.elim0
      | succ k => exact used_root hg L r hl i
    · exact fresh_root L r hl hr v hv

end UnicyclicForest

open SimpleGraph Finset CycleCompress
namespace UnicyclicForest
attribute [local instance] Marked.fin

theorem shape_exists {n g : ℕ} (hg : 3 ≤ g) (G : SimpleGraph (Fin n)) (hG : is_unicyclic G)
    (hc : G.girth=g) : Shape g G := by
  have base : Shape g (cycleGraph g) := Or.inl ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,
    (by intro i j h;exact i.elim0),⟨CycleMany.baseIso g Fin.elim0 Fin.elim0⟩⟩
  have step (p : ℕ) (H : SimpleGraph (Fin p)) (r : Fin p) (J : SimpleGraph (Fin (p+1)))
      (h : Shape g H) (f : Nonempty (J ≃g tree_attach_pendant_path 1 H r)) : Shape g J := by
    obtain ⟨e⟩ := f
    rcases h with ⟨k,L,rt,hl,hr,⟨f⟩⟩|⟨X,a,b,hx,ha,hb,⟨f⟩⟩
    · exact move (e.trans (UnicyclicLeaf.attachCongr 1 f r)) (bouquet_step hg L rt hl hr (f r))
    · exact move (e.trans (UnicyclicLeaf.attachCongr 1 f r)) (fork_step g X hx a b ha hb (f r))
  obtain ⟨J,hJ,⟨f⟩⟩ := unicyclic_graph_induction_from_cycle_by_leaf_additions n g hg G hG hc
    (fun _ J => Shape g J) base step
  exact move f.symm hJ

theorem label_fork {n g : ℕ} {G : SimpleGraph (Fin n)} (hc : G.girth=g) (h : Fork G) :
    ∃ (p a b : ℕ) (C : SimpleGraph (Fin p)) (r : Fin p),
      2 ≤ p ∧ 1 ≤ a ∧ a ≤ b ∧ is_unicyclic C ∧ C.girth=g ∧
      Nonempty (G ≃g tree_attach_pendant_path a (tree_attach_pendant_path b C r) (.inr r)) := by
  classical
  obtain ⟨X,a,b,hX,ha,hb,⟨e⟩⟩ := h
  let p := Fintype.card X.V
  let f := Fintype.equivFin X.V
  let C := X.G.map f
  let Y : Marked := ⟨Fin p,inferInstance,C,f X.r⟩
  let t : Map X Y := ⟨SimpleGraph.Iso.map f X.G,rfl⟩
  let d := e.trans ((t.lift b).lift a).e
  have hy : is_unicyclic C := UnicyclicLeaf.uniIso t.e hX.1
  have cg : C.girth=g := by
    have he := (SimpleGraph.Iso.girth_eq d).symm.trans hc
    change (tree_attach_pendant_path a (tree_attach_pendant_path b C (f X.r)) (.inr (f X.r))).girth=g at he
    rwa [PendantCycle.girth,PendantCycle.girth] at he
  by_cases h : a≤b
  · exact ⟨p,a,b,C,f X.r,hX.2,ha,h,hy,cg,⟨d⟩⟩
  · exact ⟨p,b,a,C,f X.r,hX.2,hb,by omega,hy,cg,⟨d.trans (swap Y a b).e⟩⟩

end UnicyclicForest

theorem unicyclic_pendant_arm_normal_form_or_common_branch
    (n g : ℕ) (hg : 3 ≤ g) (G : SimpleGraph (Fin n)) (hc : is_unicyclic G) (hG : G.girth=g) :
    (∃ (k : ℕ) (L : Fin k → ℕ) (r : Fin k → Fin g),
      (∀ i, 0 < L i) ∧ Function.Injective r ∧ Nonempty (G ≃g cycle_with_pendant_paths g k L r)) ∨
    ∃ (p a b : ℕ) (C : SimpleGraph (Fin p)) (r : Fin p),
      2 ≤ p ∧ 1 ≤ a ∧ a ≤ b ∧ is_unicyclic C ∧ C.girth=g ∧
      Nonempty (G ≃g tree_attach_pendant_path a (tree_attach_pendant_path b C r) (.inr r)) := by
  rcases UnicyclicForest.shape_exists hg G hc hG with b|f
  · exact Or.inl b
  · exact Or.inr (UnicyclicForest.label_fork hG f)
