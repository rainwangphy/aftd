import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopBoundIffMiddleHoleStates
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.C

/-!
# p7_free_four_cop_bound

Topic: graphs   Node: 23c82356d7af

Provenance: original. Related work: OP-606, arXiv:2610.36290, Conjecture 1.1 at k = 7. Verified pursuit certificate for a centered robber on an induced seven-cycle. Experiment 69314.

Four cops have a winning strategy on every finite connected simple graph with no induced path on seven vertices.
-/

namespace SevenCycleMiddle
open Op606Tableau (Mem Real see put)
set_option maxRecDepth 10000
set_option maxHeartbeats 25000000

structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Four.atSite (t : Four) : Fin 4 → Nat
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c
  | _ => t.d

set_option synthInstance.maxSize 8192 in
theorem forbid {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 7) (u : Fin 7 → V)
    (rel : ∀ i j, G.Adj (u i) (u j) ↔ (SimpleGraph.pathGraph 7).Adj i j) : False := by
  apply hp
  refine ⟨{toFun:=u,inj':=?_,map_rel_iff':=fun {i j} => rel i j}⟩
  have unique : ∀ i j : Fin 7, (∀ t, (SimpleGraph.pathGraph 7).Adj i t ↔ (SimpleGraph.pathGraph 7).Adj j t) → i=j := by
    simp only [SimpleGraph.pathGraph_adj]
    decide
  intro i j eq
  exact unique i j (fun t => (rel i t).symm.trans (eq ▸ rel j t))


def pathOK (m : Mem) (a b c d e f g : Nat) : Bool :=
    see m a b true &&
    see m a c false &&
    see m a d false &&
    see m a e false &&
    see m a f false &&
    see m a g false &&
    see m b c true &&
    see m b d false &&
    see m b e false &&
    see m b f false &&
    see m b g false &&
    see m c d true &&
    see m c e false &&
    see m c f false &&
    see m c g false &&
    see m d e true &&
    see m d f false &&
    see m d g false &&
    see m e f true &&
    see m e g false &&
    see m f g true

theorem path_false {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m a b c d e f g}
    (hp : IsPkFree G 7) (h : Real G x n m) (hit : pathOK m a b c d e f g=true) : False := by
  simp only [pathOK,Bool.and_eq_true] at hit
  rcases hit with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ab,ac⟩,ad⟩,ae⟩,af⟩,ag⟩,bc⟩,bd⟩,be⟩,bf⟩,bg⟩,cd⟩,ce⟩,cf⟩,cg⟩,de⟩,df⟩,dg⟩,ef⟩,eg⟩,fg⟩
  have Pab := h.edge ab
  have Pac := h.nonedge ac
  have Pad := h.nonedge ad
  have Pae := h.nonedge ae
  have Paf := h.nonedge af
  have Pag := h.nonedge ag
  have Pbc := h.edge bc
  have Pbd := h.nonedge bd
  have Pbe := h.nonedge be
  have Pbf := h.nonedge bf
  have Pbg := h.nonedge bg
  have Pcd := h.edge cd
  have Pce := h.nonedge ce
  have Pcf := h.nonedge cf
  have Pcg := h.nonedge cg
  have Pde := h.edge de
  have Pdf := h.nonedge df
  have Pdg := h.nonedge dg
  have Pef := h.edge ef
  have Peg := h.nonedge eg
  have Pfg := h.edge fg
  apply forbid G hp ![x a,x b,x c,x d,x e,x f,x g]
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj,G.adj_comm]

def legal (m : Mem) (c d : Four) : Bool :=
  decide (∀ i : Fin 4, c.atSite i=d.atSite i ∨ m (c.atSite i) (d.atSite i)=some true)

def touches (m : Mem) (c : Four) (r : Nat) : Bool :=
  decide (∃ i : Fin 4, m (c.atSite i) r=some true)

def small (n : Nat) (d : Four) : Bool := decide (d.a<n ∧ d.b<n ∧ d.c<n ∧ d.d<n)

def after (m : Mem) (n r : Nat) (d : Four) : Mem :=
  put (put (put (put (put m n r true) n d.a false) n d.b false) n d.c false) n d.d false

def Lost {V : Type*} (G : SimpleGraph V) (x : Nat → V) (c : Four) (r : Nat) :=
  ¬CopsCanWinFrom G 4 (fun i => x (c.atSite i)) (x r)

theorem advance {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m r c d}
    (h : Real G x n m) (hr : r<n) (hd : small n d=true)
    (lose : Lost G x c r) (go : legal m c d=true) (cover : touches m d r=true) :
    ∃ y : V, let x' := Function.update x n y
             Real G x' (n+1) (after m n r d) ∧ Lost G x' d n := by
  classical
  simp only [small,decide_eq_true_eq] at hd
  have bd (i : Fin 4) : d.atSite i<n := by
    fin_cases i <;> first | exact hd.1 | exact hd.2.1 | exact hd.2.2.1 | exact hd.2.2.2
  have valid (i : Fin 4) : x (d.atSite i)=x (c.atSite i) ∨ G.Adj (x (c.atSite i)) (x (d.atSite i)) := by
    rcases (of_decide_eq_true go) i with eq|edge
    · exact Or.inl (congrArg x eq.symm)
    · exact Or.inr (h.edge (by simpa [see] using edge))
  have ex : ∃ y, (y=x r ∨ G.Adj (x r) y) ∧ ¬CopsCanWinFrom G 4 (fun i => x (d.atSite i)) y := by
    by_contra! none
    exact lose (.step _ _ _ valid none)
  obtain ⟨y,mv,lost⟩:=ex
  have safe (i : Fin 4) : ¬G.Adj (x (d.atSite i)) y :=
    fun e => lost (Op606Rotation.covered_win ⟨i,Or.inr e⟩)
  obtain ⟨j,cover⟩:=of_decide_eq_true cover
  have xy := mv.resolve_left (fun eq => safe j (eq ▸ h.edge (by simpa [see] using cover)))
  let x' := Function.update x n y
  have same (i : Nat) (hi : i<n) : x' i=x i := Function.update_of_ne (ne_of_lt hi) ..
  have fresh : x' n=y := Function.update_self ..
  have rel : G.Adj (x' n) (x' r) ↔ true=true := by simp [fresh,same r hr,xy.symm]
  have miss (i : Fin 4) : G.Adj (x' n) (x' (d.atSite i)) ↔ false=true := by
    rw [fresh,same _ (bd i)]
    exact iff_of_false (fun e => safe i e.symm) (by decide)
  have h1 := (h.extend y).set (i:=n) (j:=r) (by omega) (by omega) rel
  have h2 := h1.set (i:=n) (j:=d.a) (by omega) (by omega) (miss 0)
  have h3 := h2.set (i:=n) (j:=d.b) (by omega) (by omega) (miss 1)
  have h4 := h3.set (i:=n) (j:=d.c) (by omega) (by omega) (miss 2)
  have h5 := h4.set (i:=n) (j:=d.d) (by omega) (by omega) (miss 3)
  refine ⟨y,h5,?_⟩
  change ¬CopsCanWinFrom G 4 (fun i => x' (d.atSite i)) (x' n)
  simpa only [fresh,same _ (bd _)] using lost

inductive Cert where
  | branch (i j : Nat) (yes no : Cert)
  | path (a b c d e f g : Nat)
  | next (dest : Four) (child : Cert)

def check (t : Cert) (m : Mem) (n : Nat) (c : Four) (r : Nat) : Bool :=
  match t with
  | .path a b c d e f g => pathOK m a b c d e f g
  | .branch i j yes no => decide (i<n ∧ j<n) && check yes (put m i j true) n c r &&
      check no (put m i j false) n c r
  | .next d k => decide (r<n) && small n d && legal m c d && touches m d r &&
      check k (after m n r d) (n+1) d n

theorem sound (t : Cert) {V : Type*} {G : SimpleGraph V} {x : Nat → V} {m n c r}
    (hp : IsPkFree G 7) (h : Real G x n m) (l : Lost G x c r)
    (ok : check t m n c r=true) : False := by
  induction t generalizing x m n c r with
  | path => exact path_false hp h ok
  | branch i j yes no ihY ihN =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases e : G.Adj (x i) (x j)
    · exact ihY (h.set ok.1.1.1 ok.1.1.2 (by simp [e])) l ok.1.2
    · exact ihN (h.set ok.1.1.1 ok.1.1.2 (by simp [e])) l ok.2
  | next d k ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨y,h',l'⟩:=advance h ok.1.1.1.1 ok.1.1.1.2 l ok.1.1.2 ok.1.2
    exact ih h' l' ok.2


def site (i : Nat) : Fin 7 := ⟨i%7, Nat.mod_lt _ (by decide)⟩

def initial : Mem := fun i j =>
  if i<7 ∧ j<7 then some (decide ((site i - site j).val=1 ∨ (site j - site i).val=1)) else none

theorem represent {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 7 ↪g G) :
    Real G (fun i => f (site i)) 7 initial := by
  intro i j b h
  unfold initial at h
  split at h
  next bounds =>
    cases Option.some.inj h
    exact ⟨bounds.1,bounds.2,f.map_rel_iff.trans (SimpleGraph.cycleGraph_adj'.trans decide_eq_true_iff.symm)⟩
  next => contradiction

def sub0 : Cert := (.branch 12 7 (.path 2 9 11 12 7 0 6) (.branch 12 5 (.branch 12 3 (.path 2 3 12 5 6 0 7) (.path 0 6 5 12 11 3 2)) (.path 7 0 6 5 9 11 12)))
def sub1 : Cert := (.branch 11 1 (.branch 11 3 (.branch 11 7 (.path 2 3 11 7 0 6 5) (.branch 11 9 (.next ⟨0,6,9,2⟩ sub0) (.path 7 0 6 5 9 3 11))) (.path 5 6 0 1 11 10 3)) (.path 5 6 0 1 2 10 11))
def sub2 : Cert := (.branch 12 7 (.path 2 9 11 12 7 0 6) (.branch 12 5 (.branch 12 10 (.path 2 10 12 5 6 0 7) (.path 0 6 5 12 11 10 2)) (.path 7 0 6 5 9 11 12)))
def sub3 : Cert := (.branch 11 7 (.path 2 10 11 7 0 6 5) (.branch 11 9 (.next ⟨0,6,9,2⟩ sub2) (.path 7 0 6 5 9 10 11)))
def sub4 : Cert := (.branch 13 1 (.branch 13 3 (.branch 13 10 (.branch 13 7 (.branch 13 11 (.path 2 9 11 13 7 0 6) (.path 11 9 3 13 7 0 6)) (.path 2 3 13 10 7 0 6)) (.path 6 0 1 13 3 9 10)) (.path 6 0 1 13 12 9 3)) (.path 6 0 1 2 9 12 13))
def sub5 : Cert := (.branch 12 3 (.path 3 12 11 1 0 6 5) (.branch 12 2 (.branch 12 7 (.path 3 2 12 7 0 6 5) (.branch 12 10 (.path 5 6 0 1 2 12 10) (.path 0 7 10 11 12 2 3))) (.branch 12 9 (.next ⟨0,9,6,2⟩ sub4) (.branch 12 7 (.path 2 9 5 6 0 7 12) (.path 7 0 6 5 9 11 12)))))
def sub6 : Cert := (.branch 12 1 (.branch 12 3 (.path 6 0 1 12 3 9 10) (.path 6 0 1 12 11 9 3)) (.branch 12 5 (.path 1 0 6 5 12 11 10) (.path 1 0 6 5 9 11 12)))
def sub7 : Cert := (.branch 11 2 (.path 2 11 10 7 0 6 5) (.branch 11 3 (.path 2 3 11 10 7 0 6) (.branch 11 1 (.branch 11 9 (.next ⟨0,5,6,1⟩ sub5) (.path 3 9 5 6 0 1 11)) (.branch 11 9 (.next ⟨0,6,9,10⟩ sub6) (.path 6 0 1 2 9 10 11)))))
def sub8 : Cert := (.branch 11 1 (.branch 11 7 (.path 2 9 10 11 7 0 6) (.branch 11 5 (.branch 11 3 (.path 2 3 11 5 6 0 7) (.path 6 0 1 11 10 9 3)) (.path 7 0 6 5 9 10 11))) (.path 6 0 1 2 9 10 11))
def sub9 : Cert := (.branch 10 2 (.branch 10 3 (.next ⟨0,6,5,2⟩ sub1) (.branch 10 7 (.path 3 2 10 7 0 6 5) (.next ⟨0,6,5,2⟩ sub3))) (.branch 10 3 (.path 5 6 0 1 2 3 10) (.branch 10 7 (.next ⟨0,6,5,7⟩ sub7) (.next ⟨0,6,9,2⟩ sub8))))
def sub10 : Cert := (.branch 13 7 (.path 2 1 7 13 12 10 6) (.branch 13 3 (.branch 13 5 (.path 7 1 2 3 13 5 6) (.path 1 2 3 13 12 5 6)) (.path 7 1 2 3 10 12 13)))
def sub11 : Cert := (.branch 12 0 (.branch 12 5 (.branch 12 7 (.path 3 2 1 7 12 5 6) (.branch 12 10 (.next ⟨1,10,6,2⟩ sub10) (.path 7 0 12 5 10 3 2))) (.path 3 2 1 0 12 11 5)) (.path 3 2 1 0 6 11 12))
def sub12 : Cert := (.branch 13 7 (.path 2 1 7 13 12 10 5) (.branch 13 3 (.branch 13 6 (.path 7 1 2 3 13 6 5) (.branch 13 11 (.path 1 2 3 13 11 6 5) (.path 1 2 3 13 12 11 6))) (.path 7 1 2 3 10 12 13)))
def sub13 : Cert := (.branch 12 7 (.path 3 2 1 7 12 11 6) (.branch 12 10 (.branch 12 5 (.next ⟨1,10,6,2⟩ sub10) (.next ⟨1,10,5,2⟩ sub12)) (.path 7 1 2 3 10 11 12)))
def sub14 : Cert := (.branch 14 0 (.branch 14 5 (.branch 14 11 (.branch 14 7 (.branch 14 12 (.path 2 1 7 14 12 10 6) (.path 2 1 7 14 5 10 12)) (.path 2 1 7 11 14 5 6)) (.path 2 1 0 14 5 10 11)) (.path 2 1 0 14 13 10 5)) (.path 2 1 0 6 10 13 14))
def sub15 : Cert := (.branch 13 5 (.path 3 2 1 0 12 13 5) (.branch 13 6 (.branch 13 7 (.path 3 2 1 7 13 6 5) (.branch 13 11 (.path 3 2 1 0 6 13 11) (.path 3 2 1 7 11 12 13))) (.branch 13 10 (.next ⟨6,1,2,10⟩ sub14) (.branch 13 7 (.path 2 3 10 6 0 7 13) (.path 7 1 2 3 10 12 13)))))
def sub16 : Cert := (.branch 13 2 (.branch 13 5 (.path 0 1 2 13 5 10 11) (.path 0 1 2 13 12 10 5)) (.branch 13 6 (.path 2 1 0 6 13 12 11) (.path 2 1 0 6 10 12 13)))
def sub17 : Cert := (.branch 12 6 (.path 3 2 1 7 11 12 6) (.branch 12 5 (.path 3 2 1 7 11 12 5) (.branch 12 0 (.branch 12 10 (.next ⟨0,2,1,3⟩ sub15) (.path 5 10 3 2 1 0 12)) (.branch 12 10 (.next ⟨0,10,11,1⟩ sub16) (.path 0 1 2 3 10 11 12)))))
def sub18 : Cert := (.branch 12 0 (.branch 12 7 (.path 2 1 7 12 11 10 6) (.branch 12 3 (.branch 12 5 (.path 7 1 2 3 12 5 6) (.path 2 1 0 12 11 10 5)) (.path 7 0 12 11 10 3 2))) (.path 2 1 0 6 10 11 12))
def sub19 : Cert := (.branch 11 6 (.branch 11 5 (.next ⟨1,3,6,2⟩ sub11) (.branch 11 7 (.path 3 2 1 7 11 6 5) (.next ⟨1,3,6,2⟩ sub13))) (.branch 11 5 (.path 3 2 1 0 6 5 11) (.branch 11 7 (.next ⟨1,3,7,2⟩ sub17) (.next ⟨1,10,6,2⟩ sub18))))
def sub20 : Cert := (.branch 13 2 (.path 0 1 2 13 12 4 5) (.branch 13 3 (.branch 13 10 (.path 0 1 2 3 13 10 5) (.path 0 1 2 3 13 12 10)) (.path 0 1 2 3 4 12 13)))
def sub21 : Cert := (.branch 12 3 (.path 7 1 2 3 12 11 5) (.branch 12 9 (.path 5 11 12 9 2 1 7) (.branch 12 10 (.branch 12 0 (.path 3 2 1 0 12 10 5) (.branch 12 4 (.next ⟨0,1,5,4⟩ sub20) (.path 0 1 2 3 4 10 12))) (.path 7 1 2 9 10 11 12))))
def sub22 : Cert := (.branch 11 3 (.path 7 1 2 3 11 10 6) (.branch 11 0 (.branch 11 5 (.branch 11 9 (.path 6 5 11 9 2 1 7) (.next ⟨1,2,5,7⟩ sub21)) (.path 3 2 1 0 11 10 5)) (.path 3 2 1 0 6 10 11)))
def sub23 : Cert := (.branch 10 6 (.branch 10 5 (.branch 10 3 (.next ⟨2,3,0,1⟩ sub19) (.branch 10 4 (.next ⟨1,2,6,7⟩ sub22) (.path 0 1 2 3 4 5 10))) (.path 5 6 10 9 2 1 7)) (.branch 10 5 (.path 2 9 10 5 6 0 7) (.path 5 6 0 1 2 9 10)))
def sub24 : Cert := (.branch 9 2 (.branch 9 5 (.branch 9 3 (.next ⟨6,0,5,1⟩ sub9) (.path 3 2 9 5 6 0 7)) (.next ⟨1,2,0,7⟩ sub23)) (.branch 9 5 (.branch 9 3 (.path 2 3 9 5 6 0 7) (.path 3 2 1 0 6 5 9)) (.path 2 1 0 6 5 8 9)))
def sub25 : Cert := (.branch 14 2 (.branch 14 0 (.branch 14 5 (.path 8 7 0 14 5 12 3) (.path 8 7 0 14 2 12 5)) (.branch 14 6 (.path 3 2 14 6 0 7 8) (.path 8 7 0 6 12 2 14))) (.branch 14 4 (.path 2 12 13 14 4 7 8) (.branch 14 9 (.path 2 3 4 7 8 9 14) (.branch 14 0 (.path 9 12 3 4 7 0 14) (.branch 14 5 (.path 0 7 8 9 12 5 14) (.path 8 7 4 5 12 13 14))))))
def sub26 : Cert := (.branch 14 4 (.branch 14 6 (.branch 14 2 (.branch 14 0 (.branch 14 5 (.path 8 7 0 14 5 12 3) (.path 8 7 0 14 2 12 5)) (.path 3 2 14 6 0 7 8)) (.path 2 12 6 14 4 7 8)) (.path 8 7 4 14 13 12 6)) (.branch 14 6 (.path 8 7 4 3 12 6 14) (.branch 14 5 (.branch 14 2 (.branch 14 0 (.path 8 7 0 14 5 12 3) (.path 6 0 7 4 3 2 14)) (.path 2 13 14 5 4 7 8)) (.path 8 7 4 5 12 13 14))))
def sub27 : Cert := (.branch 14 8 (.branch 14 11 (.path 0 7 8 14 11 12 3) (.path 0 7 8 14 13 12 11)) (.branch 14 6 (.branch 14 4 (.branch 14 2 (.path 3 2 14 6 0 7 8) (.path 2 12 6 14 4 7 8)) (.path 8 7 4 3 12 6 14)) (.path 8 7 0 6 12 13 14)))
def sub28 : Cert := (.branch 13 9 (.branch 13 2 (.path 2 13 9 8 7 4 5) (.branch 13 3 (.next ⟨3,12,7,8⟩ sub25) (.path 2 3 4 7 8 9 13))) (.branch 13 6 (.path 9 8 7 4 5 6 13) (.branch 13 0 (.branch 13 2 (.branch 13 3 (.next ⟨3,12,7,8⟩ sub26) (.path 9 8 7 0 13 2 3)) (.branch 13 3 (.path 9 8 7 0 13 3 2) (.path 2 3 4 5 6 0 13))) (.branch 13 11 (.path 8 7 0 6 5 11 13) (.next ⟨3,12,0,7⟩ sub27)))))
def sub29 : Cert := (.branch 12 6 (.branch 12 3 (.branch 12 9 (.branch 12 2 (.branch 12 5 (.next ⟨4,5,7,8⟩ sub28) (.path 2 12 6 5 4 7 8)) (.path 2 3 12 6 0 7 8)) (.path 3 12 6 0 7 8 9)) (.branch 12 2 (.path 3 2 12 6 0 7 8) (.path 2 3 4 7 0 6 12))) (.branch 12 9 (.branch 12 2 (.path 2 12 11 4 7 0 6) (.branch 12 3 (.path 6 0 7 4 3 12 9) (.path 2 3 4 7 8 9 12))) (.path 6 0 7 8 9 11 12)))
def sub30 : Cert := (.branch 12 2 (.branch 12 6 (.path 2 12 6 0 7 10 9) (.path 2 12 11 10 7 0 6)) (.branch 12 3 (.path 0 7 10 11 12 3 2) (.branch 12 1 (.path 3 2 1 12 11 10 9) (.path 3 2 1 7 10 11 12))))
def sub31 : Cert := (.branch 11 9 (.branch 11 5 (.branch 11 2 (.path 2 11 5 6 0 7 8) (.branch 11 3 (.path 2 3 11 5 6 0 7) (.branch 11 4 (.next ⟨7,4,0,8⟩ sub29) (.path 2 3 4 5 11 9 8)))) (.path 5 6 0 7 8 9 11)) (.branch 11 1 (.path 6 0 1 11 10 9 8) (.branch 11 2 (.path 6 0 1 2 11 10 9) (.branch 11 3 (.path 6 0 1 2 3 11 10) (.next ⟨7,10,0,9⟩ sub30)))))
def sub32 : Cert := (.branch 10 2 (.path 6 0 1 2 10 9 8) (.branch 10 3 (.path 6 0 1 2 3 10 9) (.branch 10 7 (.next ⟨0,7,6,8⟩ sub31) (.path 3 2 1 7 8 9 10))))
def sub33 : Cert := (.branch 9 2 (.branch 9 5 (.branch 9 3 (.next ⟨6,0,5,1⟩ sub9) (.path 3 2 9 5 6 0 7)) (.path 5 6 0 1 2 9 8)) (.branch 9 3 (.path 6 0 1 2 3 9 8) (.branch 9 5 (.path 3 2 1 0 6 5 9) (.branch 9 4 (.path 6 0 1 2 3 4 9) (.next ⟨0,1,6,8⟩ sub32)))))
def sub34 : Cert := (.branch 8 5 (.next ⟨0,1,6,7⟩ sub24) (.branch 8 3 (.path 5 6 0 1 2 3 8) (.branch 8 4 (.path 6 0 1 2 3 4 8) (.next ⟨0,1,6,7⟩ sub33))))
def sub35 : Cert := (.branch 14 0 (.branch 14 9 (.branch 14 5 (.branch 14 7 (.branch 14 10 (.path 2 1 7 14 10 12 6) (.path 2 1 7 14 5 12 10)) (.path 2 1 7 9 14 5 6)) (.path 2 1 0 14 9 12 5)) (.path 2 1 0 14 13 12 9)) (.branch 14 3 (.branch 14 5 (.branch 14 10 (.branch 14 7 (.path 2 1 7 14 10 12 6) (.path 3 14 5 6 0 1 7)) (.path 10 0 1 2 3 14 5)) (.path 5 6 0 1 2 3 14)) (.path 0 1 2 3 12 13 14)))
def sub36 : Cert := (.branch 14 3 (.branch 14 5 (.branch 14 7 (.branch 14 10 (.path 2 1 7 14 10 12 6) (.path 2 1 7 14 5 12 10)) (.path 7 1 2 3 14 5 6)) (.branch 14 0 (.path 2 1 0 14 13 12 5) (.path 5 6 0 1 2 3 14))) (.branch 14 0 (.branch 14 7 (.path 2 3 12 6 0 14 7) (.branch 14 5 (.path 7 1 0 14 5 12 3) (.path 5 12 3 2 1 0 14))) (.path 0 1 2 3 12 13 14)))
def sub37 : Cert := (.branch 13 6 (.branch 13 9 (.path 3 2 1 0 6 13 9) (.next ⟨6,12,1,2⟩ sub35)) (.branch 13 5 (.path 3 2 1 0 6 5 13) (.next ⟨6,12,1,2⟩ sub36)))
def sub38 : Cert := (.branch 12 5 (.branch 12 3 (.branch 12 9 (.branch 12 6 (.branch 12 10 (.next ⟨0,3,1,2⟩ sub37) (.path 10 0 1 2 3 12 5)) (.path 6 0 1 2 3 12 9)) (.path 9 7 1 2 3 12 5)) (.path 5 12 11 3 2 1 7)) (.branch 12 4 (.path 2 1 0 11 12 4 5) (.path 5 4 7 1 0 11 12)))
def sub39 : Cert := (.branch 11 6 (.path 2 1 7 4 10 11 6) (.branch 11 3 (.branch 11 0 (.branch 11 5 (.path 7 1 2 3 11 5 6) (.next ⟨0,2,7,1⟩ sub38)) (.path 6 0 1 7 4 3 11)) (.branch 11 9 (.branch 11 0 (.path 4 3 2 1 0 11 9) (.branch 11 5 (.path 0 1 2 3 4 5 11) (.path 5 6 0 1 7 9 11))) (.path 3 2 1 7 9 10 11))))
def sub40 : Cert := (.branch 10 6 (.path 3 2 1 7 9 10 6) (.branch 10 5 (.path 3 2 1 7 9 10 5) (.branch 10 0 (.branch 10 4 (.next ⟨1,2,4,7⟩ sub39) (.path 5 4 3 2 1 0 10)) (.path 5 6 0 1 7 9 10))))
def sub41 : Cert := (.branch 14 10 (.path 4 7 1 12 13 14 10) (.branch 14 6 (.path 4 7 1 12 13 14 6) (.branch 14 2 (.branch 14 8 (.path 6 10 2 14 8 7 4) (.path 2 14 13 12 8 7 4)) (.path 6 10 2 1 12 13 14))))
def sub42 : Cert := (.branch 13 6 (.branch 13 10 (.branch 13 9 (.path 4 7 1 0 6 13 9) (.path 4 7 1 12 13 10 9)) (.path 4 7 1 12 13 6 10)) (.branch 13 10 (.path 4 7 1 12 13 10 6) (.branch 13 3 (.path 6 0 1 7 4 3 13) (.branch 13 8 (.path 4 3 10 0 1 8 13) (.branch 13 2 (.path 0 10 2 13 12 8 7) (.next ⟨12,4,7,1⟩ sub41))))))
def sub43 : Cert := (.branch 13 8 (.path 0 10 3 12 13 8 7) (.branch 13 9 (.branch 13 2 (.branch 13 4 (.path 0 10 2 13 4 7 8) (.branch 13 6 (.path 0 6 13 2 3 4 7) (.branch 13 1 (.path 6 10 3 4 7 1 13) (.path 4 7 1 0 10 9 13)))) (.path 2 3 12 13 9 8 7)) (.path 7 8 9 10 3 12 13)))
def sub44 : Cert := (.branch 12 3 (.branch 12 6 (.branch 12 8 (.branch 12 2 (.path 0 10 2 12 8 7 4) (.path 2 10 6 12 8 7 4)) (.path 0 6 12 3 4 7 8)) (.branch 12 1 (.branch 12 9 (.path 4 7 1 12 9 10 6) (.branch 12 2 (.branch 12 8 (.path 0 10 2 12 8 7 4) (.path 4 7 8 9 10 2 12)) (.branch 12 8 (.next ⟨1,4,7,0⟩ sub42) (.next ⟨0,3,7,10⟩ sub43)))) (.path 6 0 1 7 4 3 12))) (.branch 12 8 (.path 0 10 3 4 7 8 12) (.branch 12 6 (.path 8 7 4 3 10 6 12) (.branch 12 1 (.path 6 10 3 4 7 1 12) (.branch 12 9 (.path 4 7 1 0 10 9 12) (.branch 12 2 (.path 9 8 7 4 3 2 12) (.branch 12 5 (.path 0 1 2 3 4 5 12) (.path 1 8 5 4 3 11 12))))))))
def sub45 : Cert := (.branch 12 3 (.branch 12 6 (.branch 12 8 (.branch 12 2 (.path 0 10 2 12 8 7 4) (.path 2 10 6 12 8 7 4)) (.path 0 6 12 3 4 7 8)) (.branch 12 1 (.branch 12 9 (.path 4 7 1 12 9 10 6) (.branch 12 2 (.branch 12 8 (.path 0 10 2 12 8 7 4) (.path 4 7 8 9 10 2 12)) (.branch 12 8 (.next ⟨1,4,7,0⟩ sub42) (.next ⟨0,3,7,10⟩ sub43)))) (.path 6 0 1 7 4 3 12))) (.branch 12 8 (.path 0 10 3 4 7 8 12) (.branch 12 1 (.path 8 1 12 11 10 3 4) (.branch 12 9 (.path 4 7 1 0 10 9 12) (.branch 12 2 (.path 9 8 7 4 3 2 12) (.branch 12 5 (.path 0 1 2 3 4 5 12) (.path 3 4 5 8 9 11 12)))))))
def sub46 : Cert := (.branch 12 6 (.branch 12 8 (.branch 12 2 (.path 0 10 2 12 8 7 4) (.path 2 10 6 12 8 7 4)) (.branch 12 3 (.path 0 6 12 3 4 7 8) (.path 8 7 4 3 10 6 12))) (.branch 12 5 (.branch 12 1 (.branch 12 3 (.branch 12 9 (.path 4 7 1 12 9 10 6) (.branch 12 2 (.branch 12 8 (.path 0 10 2 12 8 7 4) (.path 4 7 8 9 10 2 12)) (.branch 12 8 (.next ⟨1,4,7,0⟩ sub42) (.next ⟨0,3,7,10⟩ sub43)))) (.path 6 10 3 4 7 1 12)) (.branch 12 9 (.path 0 1 7 4 5 12 9) (.branch 12 3 (.path 6 0 1 7 4 3 12) (.branch 12 8 (.path 4 3 10 0 1 8 12) (.branch 12 2 (.path 9 8 7 4 3 2 12) (.path 0 1 2 3 4 5 12)))))) (.path 0 6 5 4 7 11 12)))
def sub47 : Cert := (.branch 12 1 (.branch 12 6 (.branch 12 9 (.branch 12 8 (.branch 12 2 (.path 0 10 2 12 8 7 4) (.path 2 10 6 12 8 7 4)) (.path 0 6 12 9 8 7 4)) (.path 4 7 1 12 6 10 9)) (.path 4 7 1 12 11 10 6)) (.branch 12 2 (.branch 12 8 (.path 0 10 2 12 8 7 4) (.branch 12 9 (.path 4 7 1 0 10 9 12) (.path 4 7 8 9 10 2 12))) (.path 4 7 1 2 10 11 12)))
def sub48 : Cert := (.branch 11 3 (.branch 11 0 (.branch 11 9 (.branch 11 7 (.next ⟨0,4,7,10⟩ sub44) (.path 5 4 7 1 0 11 9)) (.path 9 8 1 0 11 3 4)) (.path 0 1 8 5 4 3 11)) (.branch 11 0 (.path 3 4 5 8 1 0 11) (.branch 11 2 (.branch 11 9 (.next ⟨0,4,7,10⟩ sub45) (.path 9 8 5 4 3 2 11)) (.branch 11 6 (.path 4 3 2 1 0 6 11) (.branch 11 7 (.next ⟨0,4,7,10⟩ sub46) (.next ⟨0,4,7,10⟩ sub47))))))
def sub49 : Cert := (.branch 10 0 (.branch 10 3 (.branch 10 6 (.branch 10 5 (.branch 10 2 (.next ⟨1,4,8,5⟩ sub48) (.path 2 1 7 4 5 10 9)) (.path 5 4 7 1 0 10 9)) (.path 6 0 10 3 4 7 8)) (.path 3 4 7 1 0 10 9)) (.branch 10 3 (.path 0 1 7 4 3 10 9) (.branch 10 2 (.branch 10 5 (.path 0 1 7 4 5 10 9) (.path 5 4 7 1 2 10 9)) (.path 4 3 2 1 8 9 10))))
def sub50 : Cert := (.branch 9 6 (.path 4 3 2 1 8 9 6) (.branch 9 0 (.branch 9 7 (.path 6 0 9 7 4 3 2) (.path 0 9 8 7 4 3 2)) (.branch 9 5 (.path 0 1 2 3 4 5 9) (.branch 9 7 (.next ⟨1,2,3,7⟩ sub40) (.next ⟨1,4,7,8⟩ sub49)))))
def sub51 : Cert := (.branch 13 0 (.branch 13 8 (.branch 13 5 (.branch 13 7 (.branch 13 9 (.path 2 1 7 13 9 11 6) (.path 2 1 7 13 5 11 9)) (.path 2 1 7 8 13 5 6)) (.path 2 1 0 13 8 11 5)) (.path 2 1 0 13 12 11 8)) (.branch 13 3 (.branch 13 5 (.branch 13 7 (.branch 13 9 (.path 2 1 7 13 9 11 6) (.path 9 0 1 2 3 13 5)) (.path 3 13 5 6 0 1 7)) (.path 5 6 0 1 2 3 13)) (.path 0 1 2 3 11 12 13)))
def sub52 : Cert := (.branch 13 7 (.branch 13 9 (.path 2 1 7 13 9 11 6) (.branch 13 5 (.path 2 1 7 13 5 11 9) (.branch 13 0 (.path 2 1 0 13 12 11 5) (.path 5 11 9 0 1 7 13)))) (.branch 13 0 (.branch 13 5 (.branch 13 8 (.path 2 1 7 8 13 5 6) (.path 2 1 0 13 5 11 8)) (.path 2 1 0 13 12 11 5)) (.branch 13 3 (.path 7 1 0 6 11 3 13) (.path 0 1 2 3 11 12 13))))
def sub53 : Cert := (.branch 12 6 (.branch 12 8 (.path 3 2 1 0 6 12 8) (.next ⟨6,11,1,2⟩ sub51)) (.branch 12 5 (.path 3 2 1 0 6 5 12) (.next ⟨6,11,1,2⟩ sub52)))
def sub54 : Cert := (.branch 11 5 (.branch 11 3 (.branch 11 8 (.branch 11 6 (.branch 11 9 (.next ⟨0,3,1,2⟩ sub53) (.path 9 0 1 2 3 11 5)) (.path 6 0 1 2 3 11 8)) (.path 8 7 1 2 3 11 5)) (.path 5 11 10 3 2 1 7)) (.branch 11 4 (.path 2 1 0 10 11 4 5) (.path 5 4 7 1 0 10 11)))
def sub55 : Cert := (.branch 10 6 (.path 2 1 7 4 9 10 6) (.branch 10 5 (.branch 10 8 (.path 2 1 7 8 10 5 6) (.path 2 1 7 8 9 10 5)) (.branch 10 0 (.branch 10 3 (.next ⟨0,2,7,1⟩ sub54) (.path 5 4 3 2 1 0 10)) (.branch 10 3 (.path 5 6 0 1 2 3 10) (.branch 10 8 (.path 5 6 0 1 7 8 10) (.path 3 2 1 7 8 9 10))))))
def sub56 : Cert := (.branch 9 6 (.path 3 2 1 7 8 9 6) (.branch 9 5 (.path 3 2 1 7 8 9 5) (.branch 9 0 (.branch 9 4 (.next ⟨1,2,4,7⟩ sub55) (.path 5 4 3 2 1 0 9)) (.path 5 6 0 1 7 8 9))))
def sub57 : Cert := (.branch 8 6 (.path 0 6 8 7 4 3 2) (.branch 8 1 (.branch 8 5 (.next ⟨2,3,4,1⟩ sub50) (.path 3 4 5 6 0 1 8)) (.branch 8 5 (.path 0 1 2 3 4 5 8) (.next ⟨2,3,7,1⟩ sub56))))
def sub58 : Cert := (.branch 7 4 (.branch 7 0 (.next ⟨1,2,6,0⟩ sub34) (.next ⟨2,3,4,0⟩ sub57)) (.path 6 5 4 3 2 1 7))
def tree : Cert := (.next ⟨2,3,5,6⟩ sub58)

theorem verified : check tree initial 7 ⟨3,4,5,6⟩ 1 = true := by decide +kernel

end SevenCycleMiddle


theorem pk_free_seven_middle_hole_capture {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 7)
    (f : SimpleGraph.cycleGraph 7 ↪g G) :
    CopsCanWinFrom G 4 ![f 3,f 4,f 5,f 6] (f 1) := by
  have win : CopsCanWinFrom G 4 (fun i =>
      f (SevenCycleMiddle.site ((⟨3,4,5,6⟩ : SevenCycleMiddle.Four).atSite i))) (f 1) := by
    by_contra lose
    exact SevenCycleMiddle.sound SevenCycleMiddle.tree hp (SevenCycleMiddle.represent f)
      lose SevenCycleMiddle.verified
  have e : (fun i => f (SevenCycleMiddle.site ((⟨3,4,5,6⟩ : SevenCycleMiddle.Four).atSite i))) =
      ![f 3,f 4,f 5,f 6] := by funext i; fin_cases i <;> rfl
  rwa [e] at win

theorem p7_free_four_cop_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (hp : IsPkFree G 7) : HasCopWinStrategy G 4 := by
  refine (pk_free_cop_bound_iff_middle_hole_states 7 (by decide)).mpr ?_ V G hc hp
  intro W _ H _ hf f s hs C hC
  have es : s = (1:Fin 7) := Fin.ext hs
  subst s
  let pos : Fin 4 → Fin 7 := ![3,4,5,6]
  have hpos : ∀ i, 3 ≤ (pos i).val := by decide
  choose a ha using fun i => hC (pos i) (hpos i)
  have hi : Function.Injective a := by
    intro i j e
    have eq : pos i = pos j := f.injective ((ha i).symm.trans ((congrArg C e).trans (ha j)))
    exact (show ∀ i j, pos i = pos j → i=j by decide) i j eq
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective a hi.bijective_of_finite
  have arrange : ![f 3,f 4,f 5,f 6] = fun i => C (e i) := by
    funext i
    change ![f 3,f 4,f 5,f 6] i = C (a i)
    rw [ha]
    fin_cases i <;> rfl
  have w := pk_free_seven_middle_hole_capture H hf f
  rw [arrange] at w
  simpa only [Equiv.apply_symm_apply] using Op606Triangle.reindex e.symm w
