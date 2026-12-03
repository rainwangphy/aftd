import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneAdjacentDominatingPairSharpBoundInThreeResidueClasses
import AFTD.Kb.Tcs.TwoImmuneAdjacentDominatingPairHasAtMostFourUnitsOfDensityDeficit
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromEnumeratedCubicIncidenceData
import AFTD.Kb.Tcs.ValidTwoRootIncidenceDataSatisfyTheEnumeratedIntegerEquations
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheExplicitIncidenceCertificateLibrary
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheSixteenReducedOrders
import AFTD.Kb.Tcs.CheckedIntegerCutBoxesCertifyTwoRootIncidenceColorings
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerRealizesValidFiniteIncidenceData
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerHasEnumeratedOwnerProfile
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.CheapTwoRootDominatedGraphReducesToSixteenOrdersOrExactAttachment
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CubicNeighborMultiplicityBoundsCertifyCutsWithPrescribedLoads
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.Tcs.Support
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# two_immune_adjacent_dominating_pair_has_at_most_two_units_of_density_deficit

Topic: graphs   Node: 84b6650d9a5a

Provenance: original. Related work: Original partial result on Question 1 of arXiv:2611.26556 (OP-2092).

At every order n ≥ 5, seven times the edge count of a 2-immune graph whose adjacent roots jointly dominate every other noncubic vertex is at least 15(n−1)−2.
-/

namespace RootCount2092
def bits (s : System) (r : ℕ) : List (ℕ×ℕ) :=
  (row s r).terms.flatMap fun i => (List.range (upper s i)).map fun j => (i,j+1)
def on (x : ℕ→ℕ) (p : ℕ×ℕ) : Bool := decide (p.2≤x p.1)
def digit (x : ℕ→ℕ) (neg : Bool) (p : ℕ×ℕ) : Bool := if neg then !on x p else on x p
theorem count_range (n a : ℕ) : ((List.range n).countP (fun j => decide (j+1≤a)))=min n a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih,List.countP_singleton]
    change min n a+(if decide (n+1≤a) then 1 else 0)=min (n+1) a
    split <;> rename_i z <;> simp only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not] at z <;> omega

theorem ones (s : System) (x : ℕ→ℕ) (bound : ∀i,x i≤upper s i) (r : ℕ) :
    (bits s r).countP (on x) = ((row s r).terms.map x).sum := by
  unfold bits
  generalize (row s r).terms=ls
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.flatMap_cons,List.countP_append,ih,List.map_cons,List.sum_cons,List.countP_map]
    congr 1
    change (List.range (upper s i)).countP (fun j => decide (j+1≤x i))=x i
    rw [count_range,Nat.min_eq_right (bound i)]

theorem total (s : System) (x : ℕ→ℕ) (model : fits s x) (r : ℕ) (neg : Bool) :
    (bits s r).countP (digit x neg) =
    (if neg then (bits s r).length-(row s r).target else (row s r).target) := by
  have pos := (ones s x (fun i => (model.1 i).2) r).trans (model.2 r)
  cases neg
  · exact pos
  · have both (ls : List (ℕ×ℕ)) : ls.countP (digit x true)+ls.countP (on x)=ls.length := by
      induction ls with
      | nil => rfl
      | cons a l ih => cases h : on x a <;> simp [List.countP_cons,digit,h] <;> omega
    have z := both (bits s r); simp only [if_true]; omega

end RootCount2092

section
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace RootPair2092
open RootLayout2092 RootChildren2092 RootModel2092 RootGrid2092 RootFibers2092 ImmuneMixed2092 RootLift2092

def incident {cs : List ℕ} (s : Data cs) (i : Index cs) (t : Finset (Core cs)) := if Sum.inr i∈t then s.mass t else 0

theorem total {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (i : Index cs) (h : B i ≤ L i) :
    ∑t,incident s i t=L i := by
  classical
  have a := v.row_sums i true
  have b := v.row_sums i false
  have eq : (∑t,incident s i t)=(∑t : Finset (Core cs),if Sum.inr i∈t ∧ (hit (frameIx cs) t ↔ true=true) then s.mass t else 0) +
      ∑t : Finset (Core cs),if Sum.inr i∈t ∧ (hit (frameIx cs) t ↔ false=true) then s.mass t else 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _
    by_cases m : Sum.inr i∈t <;> by_cases rt : hit (frameIx cs) t <;> simp [incident,m,rt]
  rw [eq,a,b]; simp; omega

theorem direct_symm {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) {i j : Index cs} (h : s.direct i j) : s.direct j i := by
  cases i <;> cases j <;> simp [Data.direct,contact] at h ⊢ <;> first | exact h | exact h.symm | exact (v.symm _ _).trans h | contradiction

theorem only_neighbor {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (i j : Index cs)
    (d : D i=1) (ij : s.direct i j) (k : Index cs) (e : s.direct i k) : k=j := by
  have cnt := (v.direct_degree i).trans d
  obtain ⟨w,eq⟩ := Finset.card_eq_one.mp cnt
  have one (x) (edge : s.direct i x) : x=w := Finset.mem_singleton.mp
    (eq ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ x,edge⟩ : x∈Finset.univ.filter (s.direct i)))
  exact (one k e).trans (one j ij).symm

theorem pair_cut {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (u w : Index cs)
    (uw : u≠w) (edge : s.direct u w) (du : D u=1) (dw : D w=1)
    (ju : J u ≤ 1) (jw : J w ≤ 2) (lu : L u ≤ 3) (bu : B u ≤ L u) (lw : L w=2) (bw : B w=0)
    (shared : ∀t,0<s.mass t → Sum.inr w∈t → Sum.inr u∈t) : Good s := by
  classical
  let C : Finset (Core cs) := {.inr u,.inr w}
  let red := incident s w
  let blue := fun t => if Sum.inr w∈t then 0 else s.mass t
  have iu : (Sum.inr u : Core cs)∈C := by simp [C]
  have iw : (Sum.inr w : Core cs)∈C := by simp [C]
  have blank (r : Bool) : (Sum.inl r : Core cs)∉C := by simp [C]
  have clr (i : Core cs) : cap C i=2 := by simp [cap,blank]
  have nr := (total s v w (by omega)).trans lw
  change ∑t, red t=2 at nr
  have nu := total s v u bu
  have back := direct_symm s v edge
  have degree (i j : Index cs) (ii : Sum.inr i∈C) (jj : Sum.inr j∈C) (deg : D i=1) (e : s.direct i j) :
      (opp (neighbors s (.inr i)) (C:Set (Core cs)) (.inr i)).card ≤ J i := by
    rw [← v.root_degree i,← Finset.card_map (f:=(Function.Embedding.inl : Bool ↪ Core cs))]
    apply Finset.card_le_card
    intro t m
    obtain ⟨mem,opp⟩ := (mem_opp ..).mp m
    have re := (Finset.mem_filter.mp mem).2
    cases t with
    | inl r => exact Finset.mem_map.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ r,re⟩,rfl⟩
    | inr k =>
      have eq := only_neighbor s v i j deg e k re
      subst k; exact False.elim (opp ⟨fun _ => ii,fun _ => jj⟩)
  refine ⟨C,red,blue,⟨_,iu⟩,blank true,?_,?_⟩
  · intro t _; by_cases m : Sum.inr w∈t <;> simp [red,blue,incident,m]
  intro i
  rw [clr]
  cases i with
  | inl r =>
    have sub : opp (neighbors s (.inl r)) (C:Set _) (.inl r)⊆C := by
      intro j m; have op := ((mem_opp ..).mp m).2
      by_contra nh; exact op (iff_of_false nh (blank r))
    have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have cards : ({Sum.inr w} : Finset (Core cs)).card=1 := Finset.card_singleton _
    have zero : ∑t : Finset (Core cs),paid C red blue (.inl r) t=0 := by
      apply Finset.sum_eq_zero; intro t _
      by_cases mr : Sum.inl r∈t
      · by_cases mw : Sum.inr w∈t
        · have one := individual s v t w mw
          have root : rootHit t=true := by cases r <;> simp_all [rootHit]
          simp [allowance,root,bw] at one
          simp [paid,red,incident,one,blank]
        · simp [paid,red,incident,mw,blank]
      · simp [paid,mr]
    rw [zero]; change _  ≤  _ at bound; omega
  | inr i =>
    by_cases hi : i=u
    · subst i
      have d := degree u w iu iw du edge
      have res : (∑t : Finset (Core cs), paid C red blue (.inr u) t)+∑t,red t ≤ ∑t,incident s u t := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro t _
        by_cases mw : Sum.inr w∈t
        · by_cases pos : 0<s.mass t
          · have mu := shared t pos mw; simp [paid,iu,red,blue,incident,mw,mu]
          · have e : s.mass t=0 := by omega
            simp [paid,iu,red,blue,incident,mw,e]
        · by_cases mu : Sum.inr u∈t <;> by_cases mix : GroupedCut2092.mixed t C <;> simp [paid,red,blue,incident,mw,mu,mix,iu]
      omega
    by_cases hw : i=w
    · subst i
      have d := degree w u iw iu dw back
      have zero : (∑t : Finset (Core cs),paid C red blue (.inr w) t)=0 := by
        apply Finset.sum_eq_zero; intro t _
        by_cases m : Sum.inr w∈t <;> simp [paid,blue,m,iw]
      omega
    have out : (Sum.inr i : Core cs)∉C := by simp [C,hi,hw]
    have zero : opp (neighbors s (.inr i)) (C:Set _) (.inr i)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j m; obtain ⟨mem,op⟩ := (mem_opp ..).mp m
      have jc : j∈C := by by_contra nj; exact op (iff_of_false nj out)
      have rel' := (Finset.mem_filter.mp mem).2
      rcases (show j=Sum.inr u ∨ j=Sum.inr w from by simpa [C] using jc) with rfl|rfl
      · exact hw (only_neighbor s v u w du edge i (direct_symm s v rel'))
      · exact hi (only_neighbor s v w u dw back i (direct_symm s v rel'))
    have bound : ∑t : Finset (Core cs),paid C red blue (.inr i) t ≤ ∑t,red t := by
      apply Finset.sum_le_sum; intro t _; unfold paid; split <;> simp [out]
    simp only [zero,Finset.card_empty,Nat.zero_add]; omega

theorem needy_pair {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (p : Fin cs.length)
    (child : Fin (N cs p)) (du : D (.owner p : Index cs)=1) (ju : J (.owner p : Index cs) ≤ 1)
    (lu : L (.owner p : Index cs) ≤ 3) (bu : B (.owner p : Index cs) ≤ L (.owner p : Index cs)) : Good s := by
  apply pair_cut s v (.owner p) (.needy p child) (by simp) (show p=p from rfl) du rfl ju (by change 1 ≤ 2; decide) lu bu rfl rfl
  intro t pos; exact (v.triple t pos).2.1 p child
end RootPair2092
end
end

section
set_option autoImplicit false
namespace RootDynamic2092
open RootLayout2092 RootModel2092 RootGrid2092 RootBox2092 RootAtlas2092 RootCount2092

structure Policy where
  red : ℕ
  pattern : Array ℕ
deriving Inhabited,Repr

def picked (mask h : ℕ) := (List.range h).countP mask.testBit

def build {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (x : ℕ→ℕ) (a : Policy) : Box :=
  let ts := masks ed
  let k := fun t => (coords ed).idxOf (.leaf t)
  let heights := ts.map (fun t => x (k t))
  let choices := (switches cs).map fun i => if x ((coords ed).idxOf (.switch i))=0 then 1 else 2
  let slots := ts.map fun t => picked (a.pattern[ts.idxOf t]?.getD 0) (x (k t))
  ⟨a.red,heights.toArray,slots.toArray,choices.toArray⟩

theorem at_leaf {cs : List ℕ} (s : Data cs) (t : Finset (Core cs)) (m : t∈masks s.links) :
    assignment s ((coords s.links).idxOf (.leaf t))=s.mass t :=
  at_var s (List.mem_append_left _ (List.mem_map.mpr ⟨t,m,rfl⟩))

theorem switch_exact {cs : List ℕ} (s : Data cs) (i : Index cs) (m : i∈switches cs) :
    assignment s ((coords s.links).idxOf (.switch i))=(if s.attach false i then 1 else 0) :=
  at_var s (List.mem_append_right _ (List.mem_map.mpr ⟨i,m,rfl⟩))

theorem built_match {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Valid s z) (a : Policy) :
    Match s (build s.links (assignment s) a) := by
  constructor
  · intro t
    by_cases m : t∈masks s.links
    · simp [high,build,List.getElem?_map,List.getElem?_idxOf m,at_leaf s t m]
    · have no := mt (positive_in s ok) m; omega
  · intro i r mark
    by_cases ji : J i=1
    swap
    · simp [permitted,ji]
    have sm : i∈switches cs := List.mem_filter.mpr ⟨mem_satellites _,by simp [ji]⟩
    have val : choice (build s.links (assignment s) a) i=(if s.attach false i then 2 else 1) := by
      cases eq : s.attach false i <;>
        simp [choice,build,List.getElem?_map,List.getElem?_idxOf sm,switch_exact s i sm,eq]
    unfold permitted; rw [if_pos ji,val]
    cases r
    · change s.attach false i=true at mark; simp [mark] <;> decide
    · change s.attach true i=true at mark
      have off : s.attach false i=false := by
        cases e : s.attach false i
        · rfl
        · exact False.elim (marks_exclusive s ok i ji ⟨e,mark⟩)
      simp [off]

def OrientedCell (c : Cell) := ∀s : Data c.profile,s.links=c.edges → Valid s c.shared → oriented s → Good s

theorem of_policies (c : Cell) (as : Array Policy)
    (cov : ∀x : ℕ→ℕ,fits (system c.edges c.shared #[]) x →
      ∃a∈as,checked c.edges (build c.edges x a)=true) : OrientedCell c := by
  intro s eq valid left
  have h := fits_assignment s valid left #[]
  rw [eq] at h
  obtain ⟨a,_,pass⟩ := cov _ h
  apply pays s valid _ (built_match s valid a)
  rw [eq]; exact pass

theorem of_settled (c : Cell) (settled : Settled c) : OrientedCell c := by
  intro s eq valid left
  obtain ⟨bs,bgood,cv⟩ := settled
  apply good_of_cover s valid left bs
  · rw [eq]; exact bgood
  · rw [eq]; exact cv

theorem from_cells (all : ∀c∈library,OrientedCell c) : RootFinite2092.finite_incidence_cases := by
  intro cs z n ord cap bag adm s ok
  have zmem : z∈([0,1,2]:List ℕ) := by simp; omega
  let c : Cell := ⟨cs,z,RootEnum2092.words s⟩
  have mem : c∈library := List.mem_flatMap.mpr ⟨z,zmem,List.mem_flatMap.mpr
    ⟨cs,bag,by simp only [sheet,allowed_of adm ord,if_true]; exact List.mem_map.mpr ⟨_,RootEnum2092.words_in_walk s ok,rfl⟩⟩⟩
  have eq : s.links=c.edges := by
    funext i j
    have h := (RootEnum2092.prefix_row s ok cs.length i j i.isLt).symm
    have l : cs.length=(RootEnum2092.words s).length := by simp [RootEnum2092.words]
    rw [show List.take cs.length (RootEnum2092.words s)=RootEnum2092.words s by rw [l,List.take_length]] at h
    exact h
  apply RootFlip2092.of_oriented s ok
  intro u e v l
  exact all c mem u (e.trans eq) v l
end RootDynamic2092
end

section
set_option autoImplicit false
namespace RootSelected2092
open RootAtlas2092 RootEnum2092 RootModel2092 RootEqualCases2092 RootDynamic2092
theorem from_walk (cs : List ℕ) (z : ℕ)
    (all : ∀p∈walk cs cs.length [],OrientedCell ⟨cs,z,p⟩) : ProfileOK cs z := by
  intro s good
  have found := words_in_walk s good
  let c : Cell := ⟨cs,z,words s⟩
  have eq : s.links=c.edges := by
    funext i j
    have h := (prefix_row s good cs.length i j i.isLt).symm
    have length : cs.length=(words s).length := by simp [words]
    rw [show List.take cs.length (words s)=words s by rw [length,List.take_length]] at h
    exact h
  apply RootFlip2092.of_oriented s good
  intro u eu valid left
  exact all _ found u (eu.trans eq) valid left
theorem from_one (cs : List ℕ) (z : ℕ) (p : List ℕ)
    (unique : walk cs cs.length []=[p]) (cell : OrientedCell ⟨cs,z,p⟩) : ProfileOK cs z := by
  apply from_walk; intro q mem
  rw [unique,List.mem_singleton] at mem
  exact mem.symm ▸ cell
end RootSelected2092
end

section
set_option autoImplicit false
namespace RootDual2092
abbrev Key := ℕ × ℕ
abbrev Lit := Key × Bool
abbrev Values := Key → Bool
structure Demand where
  ls : List Lit
  goal : ℕ
deriving Inhabited,Repr,DecidableEq

def score (x : Values) (ls : List Lit) := ls.countP (fun p => x p.1==p.2)
def Demand.sat (d : Demand) (x : Values) := d.goal ≤ score x d.ls
def bound (ls : List Lit) := ∑ i∈(ls.map Prod.fst).toFinset,max (ls.count (i,true)) (ls.count (i,false))

theorem split (x : Values) (ls : List Lit) (K : Finset Key) (subset : ∀p∈ls,p.1∈K) :
    score x ls = ∑ i∈K,ls.count (i,x i) := by
  induction ls with
  | nil => simp [score]
  | cons p ls ih =>
    obtain ⟨j,v⟩ := p
    have mem : j∈K := subset (j,v) (by simp)
    have tail := ih (fun p m => subset p (List.mem_cons_of_mem _ m))
    have eq (i : Key) : (((j,v)::ls).count (i,x i)) =
        (if i=j then (if x j=v then 1 else 0) else 0)+ls.count (i,x i) := by
      by_cases same : i=j
      · subst i; by_cases h : x j=v
        · rw [h]; simp [Nat.add_comm]
        · have neq : (j,v)≠(j,x j) := fun e => h (congrArg Prod.snd e).symm
          rw [List.count_cons_of_ne neq]; simp [h]
      · have ne : j≠i := Ne.symm same
        simp [List.count_cons,same,ne]
    simp only [eq,Finset.sum_add_distrib]
    rw [← tail,Finset.sum_ite_eq' _ _ _]
    by_cases h : x j=v <;> simp [score,List.countP_cons,mem,h] <;> omega

theorem maximum (x : Values) (ls : List Lit) : score x ls ≤ bound ls := by
  unfold bound
  rw [split x ls (ls.map Prod.fst).toFinset (fun p h => List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,h,rfl⟩))]
  apply Finset.sum_le_sum; intro j _
  cases x j
  · exact le_max_right _ _
  · exact le_max_left _ _

abbrev W := ℕ × Demand
def repeated (k : ℕ) (ls : List Lit) := (List.replicate k ls).flatten
theorem score_rep (x : Values) (k : ℕ) (ls : List Lit) :
    score x (repeated k ls)=k*score x ls := by
  induction k with
  | zero => simp [repeated,score]
  | succ k ih =>
    change score x (ls++repeated k ls)=_
    rw [show score x (ls++repeated k ls)=score x ls+score x (repeated k ls) by simp [score],ih,Nat.succ_mul]; omega

def allLits (ws : List W) := ws.flatMap (fun w => repeated w.1 w.2.ls)
def total (ws : List W) := (ws.map (fun w => w.1*w.2.goal)).sum
def impossible (ws : List W) := decide (bound (allLits ws)<total ws)

theorem dual (ws : List W) (yes : impossible ws=true) (x : Values) (known : ∀w∈ws,w.2.sat x) : False := by
  have lower (ds : List W) (h : ∀w∈ds,w.2.sat x) : total ds ≤ score x (allLits ds) := by
    induction ds with
    | nil => simp [total,allLits,score]
    | cons d ds ih =>
      change d.1*d.2.goal+total ds ≤ score x (repeated d.1 d.2.ls++allLits ds)
      rw [show score x (repeated d.1 d.2.ls++allLits ds)=score x (repeated d.1 d.2.ls)+score x (allLits ds) by simp [score],score_rep]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (h d (by simp))) (ih (fun k m => h k (List.mem_cons_of_mem _ m)))
  exact (Nat.not_lt_of_ge ((lower ws known).trans (maximum x _))) (of_decide_eq_true yes)

structure Problem where
  given : Array Demand
  cuts : Array (Array Demand)
deriving Inhabited,Repr,DecidableEq

inductive Ref where
  | base (i : ℕ)
  | excess (i j : ℕ)
  | bit (j : Key) (v : Bool)
deriving Inhabited,Repr,DecidableEq
def empty : Demand := ⟨[],0⟩
def get (P : Problem) : Ref → Demand
  | .base i => P.given[i]?.getD empty
  | .excess i j => (P.cuts[i]?.getD #[])[j]?.getD empty
  | .bit j v => ⟨[(j,v)],1⟩
def Base (P : Problem) (x : Values) := ∀r∈P.given,r.sat x
def NoCut (P : Problem) (x : Values) := ∀ds∈P.cuts,∃r∈ds,r.sat x
def Assumed (P : Problem) (x : Values) (rs : List Ref) := ∀r∈rs,(get P r).sat x
def extend (P : Problem) (x : Values) (rs : List Ref) (r : Ref) := (get P r).sat x ∧ Assumed P x rs
def permitted (scope : List Ref) : Ref→Bool
  | .base _ => true
  | r => scope.contains r

theorem baseSat (P : Problem) (x : Values) (ok : Base P x) (i : ℕ) : (get P (.base i)).sat x := by
  cases h : P.given[i]? with
  | none => simp [get,h,empty,Demand.sat]
  | some d => simpa [get,h] using ok d (Array.mem_of_getElem? h)

theorem allowed (P : Problem) (x : Values) (base : Base P x) (rs : List Ref) (ctx : Assumed P x rs)
    (r : Ref) (yes : permitted rs r=true) : (get P r).sat x := by
  cases r with
  | base i => exact baseSat P x base i
  | excess i j => exact ctx _ (List.contains_iff_mem.mp yes)
  | bit j v => exact ctx _ (List.contains_iff_mem.mp yes)

theorem dead (P : Problem) (scope : List Ref) (ws : List (Ref×ℕ))
    (checked : ws.all (fun k => permitted scope k.1)=true ∧ impossible (ws.map (fun k => (k.2,get P k.1)))=true)
    (x : Values) (base : Base P x) (ctx : Assumed P x scope) : False := by
  apply dual _ checked.2 x
  intro w m
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp m
  exact allowed P x base scope ctx v.1 (List.all_eq_true.mp checked.1 v vm)
theorem inherit (P : Problem) (x : Values) (base : Base P x) (p q : List Ref)
    (sub : p.all (permitted q)=true) (known : Assumed P x q) : Assumed P x p :=
  fun t ht => allowed P x base q known t (List.all_eq_true.mp sub t ht)
theorem insert (P : Problem) (x : Values) (rs : List Ref) (ctx : Assumed P x rs) (r : Ref)
    (ok : (get P r).sat x) : Assumed P x (r::rs) := by
  intro t h; rcases List.mem_cons.mp h with rfl|tail
  · exact ok
  · exact ctx t tail

theorem badVertex (P : Problem) (x : Values) (no : NoCut P x) (i : ℕ) (inside : i<P.cuts.size) :
    ∃ j< P.cuts[i].size,(get P (.excess i j)).sat x := by
  obtain ⟨r,rm,ok⟩ := no P.cuts[i] (Array.getElem_mem ..)
  obtain ⟨j,hj,eq⟩ := Array.mem_iff_getElem.mp rm
  exact ⟨j,hj,by simpa [get,Array.getElem?_eq_getElem inside,Array.getElem?_eq_getElem hj,eq] using ok⟩

theorem bit_cases (P : Problem) (x : Values) (j : Key) :
    (get P (.bit j false)).sat x ∨ (get P (.bit j true)).sat x := by
  cases h : x j <;> simp [get,Demand.sat,score,List.countP_cons,h]
end RootDual2092
end

section
set_option autoImplicit false
namespace RootFlat2092
open RootLayout2092 RootModel2092 RootGrid2092 RootBox2092 RootAtlas2092 RootCount2092

inductive Gate where
  | never
  | always
  | choice (index bit : ℕ)
deriving DecidableEq,Repr,Inhabited
def Gate.on (b : Box) : Gate → Bool
  | .never => false
  | .always => true
  | .choice k bit => (b.choices[k]?.getD 0).testBit bit
def entry {cs : List ℕ} (r : Bool) (i : Index cs) : Gate :=
  if J i=1 then .choice ((switches cs).idxOf i) (if r then 0 else 1) else .always
def gate {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) : Core cs → Core cs → Gate
  | .inl _,.inl _ => .never
  | .inl r,.inr i | .inr i,.inl r => entry r i
  | .inr i,.inr j => if link ed i j then .always else .never
theorem gate_ok {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) (i j : Core cs) :
    (gate ed i j).on b=possible ed b i j := by
  have en (r) (u : Index cs) : (entry r u).on b=permitted b u r := by
    by_cases e : J u=1 <;> simp [entry,Gate.on,permitted,e,RootBox2092.choice]
  cases i with
  | inl r => cases j with | inl _ => rfl | inr u => exact en r u
  | inr u => cases j with
    | inl r => exact en r u
    | inr v => cases e : link ed u v <;> simp [gate,possible,e,Gate.on]

structure Node where
  k : ℕ
  isRoot : Bool
  single : Bool
  external : List (ℕ × Gate)
  contacts : List (ℕ × Gate)
  slots : List ℕ
deriving DecidableEq,Repr,Inhabited
def vnum {cs : List ℕ} (i : Core cs) := (vertices cs).idxOf i
def fromNode {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (i : Core cs) : Node :=
  let port := fun j => (vnum j,gate ed i j)
  ⟨vnum i,(match i with | .inl _ => true | .inr _ => false),
    (match i with | .inl _ => false | .inr j => J j==1),
    (satellites cs).map (fun j => port (.inr j)),[port (.inl false),port (.inl true)],
    ((masks ed).filter (fun t => decide (i∈t))).map ((masks ed).idxOf ·)⟩
def crossing (b : Box) (id : ℕ) (p : ℕ × Gate) := p.2.on b && (b.red.testBit id != b.red.testBit p.1)
def charged (b : Box) (id k : ℕ) :=
  let r := b.redSlots[k]?.getD 0
  if b.red.testBit id then b.heights[k]?.getD 0-r else r
def acceptNode (b : Box) (r0 : ℕ) (n : Node) : Bool :=
  let roots := n.contacts.countP (crossing b n.k)
  let localEdges := n.external.countP (crossing b n.k) + (if n.isRoot then 0 else if n.single then min 1 roots else roots)
  decide (localEdges + (n.slots.map (charged b n.k)).sum ≤ (if b.red.testBit r0 && n.isRoot then 1 else 2))

theorem list_filter_sum {A : Type*} (ls : List A) (pred : A→Bool) (f : A→ℕ) :
    ((ls.filter pred).map f).sum=(ls.map (fun a => if pred a then f a else 0)).sum := by
  induction ls with
  | nil => rfl
  | cons a l ih => cases h : pred a <;> simp [h,ih]
theorem node_ok {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) (i : Core cs) :
    acceptNode b (vnum (.inl false : Core cs)) (fromNode ed i)=
      decide (directBill ed b i+cubeBill ed b i≤budget b i) := by
  let port := fun j => (vnum j,gate ed i j)
  have cr (j : Core cs) : crossing b (vnum i) (port j)=(possible ed b i j && crossed b i j) := by
    unfold crossing port; rw [gate_ok]; rfl
  have outer : ((satellites cs).map (fun j => port (.inr j))).countP (crossing b (vnum i))=outside (possible ed b) b i := by
    rw [List.countP_map]; exact List.countP_congr (fun j _ => Bool.eq_iff_iff.mp (cr (.inr j)))
  have inner : [port (.inl false),port (.inl true)].countP (crossing b (vnum i))=roots (possible ed b) b i := by
    unfold roots; simp only [List.countP_cons,List.countP_nil,cr]
  have cubes : ((((masks ed).filter (fun t => decide (i∈t))).map ((masks ed).idxOf ·)).map (charged b (vnum i))).sum=cubeBill ed b i := by
    rw [List.map_map,list_filter_sum]
    unfold cubeBill
    congr 1
    apply List.map_congr_left; intro t _
    by_cases m : i∈t <;> simp only [m,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
    rfl
  let rt := match i with | .inl _ => true | .inr _ => false
  let si := match i with | .inl _ => false | .inr j => J j==1
  have dir : outside (possible ed b) b i+(if rt then 0 else if si then min 1 (roots (possible ed b) b i) else roots (possible ed b) b i)=directBill ed b i := by
    cases i with
    | inl r => rfl
    | inr j => by_cases h : J j=1 <;> simp only [rt,si,directBill,h,beq_self_eq_true,beq_iff_eq,if_true,if_false,Bool.false_eq_true]
  apply Bool.eq_iff_iff.mpr
  simp only [acceptNode,decide_eq_true_eq]
  change (((satellites cs).map (fun j => port (.inr j))).countP (crossing b (vnum i)) +
    (if rt then 0 else if si then min 1 ([port (.inl false),port (.inl true)].countP (crossing b (vnum i)))
      else [port (.inl false),port (.inl true)].countP (crossing b (vnum i))))+
    ((((masks ed).filter (fun t => decide (i∈t))).map ((masks ed).idxOf ·)).map (charged b (vnum i))).sum ≤
    (if b.red.testBit (vnum (.inl false : Core cs)) && rt then 1 else 2) ↔ _
  rw [outer,inner,cubes,dir]
  rfl

inductive Var where
  | leaf (index slot maxHeight : ℕ)
  | switch (index slot : ℕ)
deriving DecidableEq,Repr,Inhabited
def lims (b : Box) : Var → List Limit
  | .leaf i j cap => let h := b.heights[j]?.getD 0
                      if h<cap then [⟨i,h,false⟩] else []
  | .switch i j => let s := b.choices[j]?.getD 0
                   if s=1 then [⟨i,0,false⟩] else if s=2 then [⟨i,1,true⟩] else []
def fromVar {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (a : Coord cs) : Var :=
  let k := (coords ed).idxOf a
  match a with
  | .leaf t => .leaf k ((masks ed).idxOf t) (height t)
  | .switch i => .switch k ((switches cs).idxOf i)
theorem lim_ok {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (a : Coord cs) (b : Box) :
    lims b (fromVar ed a)=trim ed b a := by cases a <;> rfl

structure View where
  left : ℕ
  right : ℕ
  switches : List ℕ
  nodes : List Node
  vars : List Var
  lo : Array ℕ
  hi : Array ℕ
  rows : Array Equation
deriving Inhabited
def compile (c : Cell) : View :=
  let ed := c.edges; let base := system ed c.shared #[]
  ⟨vnum (.inl false : Core c.profile),vnum (.inl true : Core c.profile),
    (RootGrid2092.switches c.profile).map ((RootGrid2092.switches c.profile).idxOf ·),
    (vertices c.profile).map (fromNode ed),(coords ed).map (fromVar ed),
    base.lo,base.hi,base.rows⟩
def validBox (v : View) (b : Box) :=
  v.switches.all (fun i => 1≤b.choices[i]?.getD 0 && b.choices[i]?.getD 0≤3) &&
  v.nodes.any (fun n => b.red.testBit n.k) && !b.red.testBit v.right &&
  v.nodes.all (acceptNode b v.left)
def numeric (v : View) (bs : Array Box) : System :=
  ⟨v.lo,v.hi,v.rows,bs.map (fun b => v.vars.flatMap (lims b))⟩
theorem check_eq (c : Cell) (b : Box) : validBox (compile c) b=checked c.edges b := by
  simp only [validBox,compile,checked,rangeChoices,List.all_map,List.any_map,Function.comp_def,
    node_ok,RootBox2092.choice,colored]
  rfl
theorem numeric_eq (c : Cell) (bs : Array Box) :
    numeric (compile c) bs=system c.edges c.shared (bs.map (limits c.edges)) := by
  unfold numeric compile system
  congr 1
  apply Array.map_congr_left; intro b mem
  simp [limits,List.flatMap_map,Function.comp_def,lim_ok]

theorem settled (c : Cell) (v : View) (tab : compile c=v) (bs : Array Box)
    (colors : bs.all (validBox v)=true)
    (cover : ∀x,fits (numeric v bs) x → covered (numeric v bs) x) : Settled c := by
  subst v
  refine ⟨bs,?_,?_⟩
  · simpa only [funext (check_eq c)] using colors
  · simpa only [numeric_eq] using cover
end RootFlat2092
end

section
namespace RootUnit2092
abbrev Lit := ℕ × Bool
abbrev Clause := List Lit
abbrev DB := ℕ → Option Clause
def opp (x : Lit) : Lit := (x.1,!x.2)
def holds (a : ℕ→Bool) (l : Lit) := a l.1=l.2
def sat (a : ℕ→Bool) (c : Clause) := ∃l∈c, holds a l
def good (a : ℕ→Bool) (db : DB) := ∀i c,db i=some c → sat a c
def falseLits (a : ℕ→Bool) (s : Clause) := ∀l∈s,¬holds a l
theorem flip_false {a : ℕ→Bool} {l : Lit} (yes : holds a l) : ¬holds a (opp l) := by
  obtain ⟨k,b⟩ := l
  cases b <;> simp_all [holds,opp]

def propagate (db : DB) (f : Clause) : List ℕ→Bool
  | [] => false
  | i::hs => match db i with
    | none => false
    | some c => match c.filter (fun l => !(f.contains l)) with
      | [] => true
      | [l] => propagate db (opp l::f) hs
      | _::_::_ => false

theorem no_clash (a : ℕ→Bool) (db : DB) (model : good a db) (hs : List ℕ) (f : Clause) (bounds : falseLits a f) :
    propagate db f hs=false := by
  induction hs generalizing f with
  | nil => rfl
  | cons i hs ih =>
    simp only [propagate]
    cases z : db i with
    | none => rfl
    | some c =>
      obtain ⟨l,lc,yes⟩ := model i c z
      have nf : l∉f := fun h => bounds _ h yes
      have left : l ∈ c.filter (fun l => !(f.contains l)) := by simp [lc,nf]
      dsimp only
      cases e : c.filter (fun l => !(f.contains l)) with
      | nil => rw [e] at left; exact False.elim (List.not_mem_nil left)
      | cons k ks =>
        cases ks with
        | nil =>
          have lk : l=k := by rw [e] at left; simpa only [List.mem_singleton] using left
          apply ih
          intro m hm; rcases List.mem_cons.mp hm with rfl|h
          · exact flip_false (lk ▸ yes)
          · exact bounds m h
        | cons j js => rfl
structure Step where
  id : ℕ
  clause : Clause
  hints : List ℕ

def replay (db : DB) : List Step→Bool
  | [] => false
  | s::ss => if propagate db s.clause s.hints then
      if s.clause.isEmpty then true else replay (Function.update db s.id (some s.clause)) ss
    else false

theorem replay_sound (a : ℕ→Bool) (ss : List Step) (db : DB) (model : good a db) : replay db ss=false := by
  induction ss generalizing db with
  | nil => rfl
  | cons s ss ih =>
    by_cases cert : propagate db s.clause s.hints=true
    · have yes : sat a s.clause := by
        by_contra no
        have all : falseLits a s.clause := fun l h y => no ⟨l,h,y⟩
        have q := no_clash a db model s.hints s.clause all
        simp [q] at cert
      have ne : s.clause.isEmpty=false := by
        obtain ⟨l,h,_⟩ := yes
        cases e : s.clause with
        | nil => simp [e] at h
        | cons k ks => rfl
      simp only [replay,cert,ne,if_true,Bool.false_eq_true,if_false]
      apply ih
      intro i c eq
      by_cases v : i=s.id
      · subst i; simp only [Function.update_self,Option.some.injEq] at eq
        exact eq ▸ yes
      · exact model i c (by simpa [Function.update_of_ne v] using eq)
    · simp [replay,cert]

def initial (cs : Array Clause) (i : ℕ) : Option Clause := if i=0 then none else cs[i-1]?
def unsat (cs : Array Clause) := ∀a : ℕ→Bool,¬∀c∈cs,sat a c

theorem checked_unsat (cs : Array Clause) (ss : List Step) (ok : replay (initial cs) ss=true) : unsat cs := by
  intro a model
  have init : good a (initial cs) := by
    intro i c h
    unfold initial at h
    split at h
    · simp at h
    · exact model c (Array.mem_of_getElem? h)
  have h := replay_sound a ss _ init
  simp [h] at ok
end RootUnit2092
end

section
set_option autoImplicit false
namespace RootAffine2092
open RootLayout2092 RootModel2092 RootGrid2092 RootBox2092 RootAtlas2092 RootCount2092 RootFlat2092 RootDynamic2092 RootDual2092

structure Leaf where
  coord : ℕ
  slot : ℕ
  cap : ℕ
deriving Repr,DecidableEq,Inhabited
structure Shape where
  leaves : List Leaf
  sw : List ℕ
deriving Repr,DecidableEq,Inhabited

def layout {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) : Shape :=
  ⟨(masks ed).map (fun t => ⟨(coords ed).idxOf (.leaf t),(masks ed).idxOf t,height t⟩),
   (RootGrid2092.switches cs).map (fun i => (coords ed).idxOf (.switch i))⟩
def make (s : Shape) (x : ℕ→ℕ) (p : Policy) : Box :=
  ⟨p.red,(s.leaves.map (fun t => x t.coord)).toArray,
   (s.leaves.map (fun t => picked (p.pattern[t.slot]?.getD 0) (x t.coord))).toArray,
   (s.sw.map (fun k => if x k=0 then 1 else 2)).toArray⟩
theorem make_eq {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (x : ℕ→ℕ) (p : Policy) :
    make (layout ed) x p=build ed x p := by simp [make,layout,build,List.map_map,Function.comp_def]

def digits (x : ℕ→ℕ) (k : Key) := decide (k.2 ≤ x k.1)
abbrev Load := ℕ × List Lit
def Load.val (q : Load) (x : ℕ→ℕ) := q.1+score (digits x) q.2
def plus (a b : Load) : Load := (a.1+b.1,a.2++b.2)
def aggregate (ls : List Load) : Load := ls.foldr plus (0,[])
theorem plus_val (u v : Load) (x : ℕ→ℕ) : (plus u v).val x=u.val x+v.val x := by
  simp [plus,Load.val,score]; omega
theorem agg_val (ls : List Load) (x : ℕ→ℕ) :
    (aggregate ls).val x=(ls.map (fun q => q.val x)).sum := by
  induction ls with
  | nil => simp [aggregate,Load.val,score]
  | cons a l ih => change (plus a (aggregate l)).val x=_; simp [plus_val,ih]
def gateLoad (s : Shape) : Gate → Load
  | .never => (0,[])
  | .always => (1,[])
  | .choice i b => match s.sw[i]? with
    | none => (0,[])
    | some j => if b=0 then (0,[((j,1),false)]) else if b=1 then (0,[((j,1),true)]) else (0,[])
theorem gate_val (s : Shape) (p : Policy) (x : ℕ→ℕ) (g : Gate) :
    (gateLoad s g).val x=(if g.on (make s x p) then 1 else 0) := by
  cases g with
  | never => rfl
  | always => rfl
  | choice i b =>
    cases h : s.sw[i]? with
    | none => simp [gateLoad,h,Load.val,score,Gate.on,make,List.getElem?_map]
    | some j =>
      have oneBit (k : ℕ) : (1:ℕ).testBit k=decide (0=k) := Nat.testBit_two_pow (n:=0)
      have twoBit (k : ℕ) : (2:ℕ).testBit k=decide (1=k) := Nat.testBit_two_pow (n:=1)
      by_cases zero : x j=0 <;> by_cases b0 : b=0 <;> by_cases b1 : b=1 <;>
        simp [gateLoad,h,Load.val,score,digits,Gate.on,make,List.getElem?_map,zero,b0,b1,List.countP_cons,
          oneBit,twoBit,show (0=b ↔ b=0) from eq_comm,show (1=b ↔ b=1) from eq_comm] <;> omega

def portLoad (s : Shape) (p : Policy) (id : ℕ) (port : ℕ×Gate) :=
  if p.red.testBit id != p.red.testBit port.1 then gateLoad s port.2 else (0,[])
theorem port_val (s : Shape) (p : Policy) (id : ℕ) (x : ℕ→ℕ) (ps : List (ℕ×Gate)) :
    (aggregate (ps.map (portLoad s p id))).val x=ps.countP (crossing (make s x p) id) := by
  have each (a : ℕ×Gate) : (portLoad s p id a).val x=if crossing (make s x p) id a then 1 else 0 := by
    have m : (make s x p).red=p.red := rfl
    unfold portLoad crossing
    rw [m]
    cases h : p.red.testBit id != p.red.testBit a.1
    · simp [Load.val,score]
    · simp only [Bool.and_true,if_true]; exact gate_val s p x a.2
  rw [agg_val,List.map_map]
  induction ps with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,Function.comp_apply,each,ih]; omega

theorem mask_range (h n : ℕ) (p : ℕ→Bool) :
    ((List.range h).filter p).countP (fun k => decide (k+1 ≤ n))=(List.range (min h n)).countP p := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ,List.filter_append,List.countP_append,ih]
    by_cases le : h<n
    · rw [Nat.min_eq_left (by omega : h ≤ n),Nat.min_eq_left (by omega : h+1 ≤ n),List.range_succ,List.countP_append]
      cases hp : p h <;> simp [hp,show h+1 ≤ n from le,List.countP_cons] <;> omega
    · rw [Nat.min_eq_right (by omega : n ≤ h),Nat.min_eq_right (by omega : n ≤ h+1)]
      cases hp : p h <;> simp [hp,show ¬h+1 ≤ n by omega,List.countP_cons] <;> omega

theorem complement (n : ℕ) (p : ℕ→Bool) :
    (List.range n).countP (fun k => !p k)+(List.range n).countP p=n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.countP_append,List.countP_append]; cases h : p n <;> simp [h,List.countP_cons] <;> omega

def leafLoad (s : Shape) (p : Policy) (id j : ℕ) : Load :=
  match s.leaves[j]? with
  | none => (0,[])
  | some t =>
    let sel := fun k => (p.pattern[t.slot]?.getD 0).testBit k != p.red.testBit id
    (0,((List.range t.cap).filter sel).map (fun k => ((t.coord,k+1),true)))
theorem leaf_val (s : Shape) (p : Policy) (id j : ℕ) (x : ℕ→ℕ) (bound : ∀t∈s.leaves,x t.coord ≤ t.cap) :
    (leafLoad s p id j).val x=charged (make s x p) id j := by
  cases h : s.leaves[j]? with
  | none => simp [leafLoad,h,Load.val,score,charged,make,List.getElem?_map]
  | some t =>
    have cap := bound t (List.mem_of_getElem? h)
    let pattern := (p.pattern[t.slot]?.getD 0).testBit
    simp only [leafLoad,h,Load.val,score,Nat.zero_add,List.countP_map,Function.comp_def,digits,beq_true,
      charged,make,List.getElem?_toArray,List.getElem?_map,Option.map_some,Option.getD_some]
    change (((List.range t.cap).filter (fun k => pattern k != p.red.testBit id)).countP
        (fun k => decide (k+1 ≤ x t.coord)))=_
    rw [mask_range,Nat.min_eq_right cap]
    cases col : p.red.testBit id
    · simp [pattern,picked]
    · have eq := complement (x t.coord) pattern
      have flip (k : ℕ) : (pattern k != true)= !pattern k := by cases pattern k <;> decide
      simp only [flip,if_true,picked]; change _=x t.coord-(List.range (x t.coord)).countP pattern; omega

def nodeLoad (s : Shape) (p : Policy) (n : Node) :=
  plus (aggregate ((n.external++n.contacts).map (portLoad s p n.k))) (aggregate (n.slots.map (leafLoad s p n.k)))
def capacity (left : ℕ) (p : Policy) (n : Node) := if p.red.testBit left && n.isRoot then 1 else 2
def exceeds (s : Shape) (left : ℕ) (p : Policy) (n : Node) : Demand :=
  let q := nodeLoad s p n
  ⟨q.2,capacity left p n+1-q.1⟩
theorem accept_of_safe (s : Shape) (p : Policy) (left : ℕ) (n : Node) (x : ℕ→ℕ)
    (bound : ∀t∈s.leaves,x t.coord ≤ t.cap) (safe : ¬(exceeds s left p n).sat (digits x)) :
    acceptNode (make s x p) left n=true := by
  have lim : (nodeLoad s p n).val x ≤ capacity left p n := by
    change ¬capacity left p n+1-(nodeLoad s p n).1 ≤ score (digits x) (nodeLoad s p n).2 at safe
    unfold Load.val; omega
  rw [nodeLoad,plus_val,port_val s p n.k x, List.countP_append,agg_val,List.map_map] at lim
  have each (j : ℕ) : (fun q => Load.val q x) (leafLoad s p n.k j) = charged (make s x p) n.k j := leaf_val s p n.k j x bound
  simp only [Function.comp_def,each] at lim
  let b := make s x p
  change n.external.countP (crossing b n.k)+n.contacts.countP (crossing b n.k)+(n.slots.map (charged b n.k)).sum ≤ capacity left p n at lim
  apply decide_eq_true
  change _+(n.slots.map (charged b n.k)).sum ≤ capacity left p n
  apply le_trans _ lim
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  change (if n.isRoot then 0 else if n.single then min 1 (n.contacts.countP (crossing b n.k)) else n.contacts.countP (crossing b n.k)) ≤ n.contacts.countP (crossing b n.k)
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.min_le_right _ _
    · exact le_rfl
end RootAffine2092

set_option autoImplicit false
namespace RootAffProof2092
open RootLayout2092 RootModel2092 RootGrid2092 RootBox2092 RootAtlas2092 RootCount2092 RootFlat2092 RootDynamic2092 RootDual2092 RootAffine2092

def atCoord (s : System) (i : ℕ) : List RootDual2092.Demand :=
  let lowerRow : List RootDual2092.Demand := if lower s i=0 then [] else [⟨[((i,lower s i),true)],1⟩]
  lowerRow ++ (List.range (upper s i-1)).map (fun k => ⟨[((i,k+1),true),((i,k+2),false)],1⟩)
def atEq (s : System) (r : ℕ) : List RootDual2092.Demand :=
  let bs := bits s r
  [⟨bs.map (fun k => (k,true)),(row s r).target⟩,⟨bs.map (fun k => (k,false)),bs.length-(row s r).target⟩]
def assumptions (s : System) : Array RootDual2092.Demand :=
  ((List.range s.hi.size).flatMap (atCoord s) ++ (List.range s.rows.size).flatMap (atEq s)).toArray
theorem coord_ok (s : System) (x : ℕ→ℕ) (f : fits s x) (i : ℕ) (d : RootDual2092.Demand) (mem : d∈atCoord s i) :
    d.sat (digits x) := by
  rcases List.mem_append.mp mem with a|b
  · by_cases eq : lower s i=0
    · simp [eq] at a
    · simp only [eq,if_false,List.mem_singleton] at a; subst d
      simp [Demand.sat,score,digits,List.countP_cons,(f.1 i).1]
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp b
    by_cases high : k+2 ≤ x i
    · have low : k+1 ≤ x i := by omega
      simp [Demand.sat,score,digits,List.countP_cons,high,low]
    · simp [Demand.sat,score,digits,List.countP_cons,high]
theorem eq_ok (s : System) (x : ℕ→ℕ) (f : fits s x) (r : ℕ) (d : RootDual2092.Demand) (mem : d∈atEq s r) :
    d.sat (digits x) := by
  simp only [atEq,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · have h := RootCount2092.total s x f r false
    change _  ≤  ((bits s r).map (fun k => (k,true))).countP _; rw [List.countP_map]
    have eta : RootCount2092.digit x false = (fun j => decide (j.2 ≤ x j.1)) := by funext j; rfl
    rw [eta] at h
    simpa [digits,Function.comp_def] using h.ge
  · have h := RootCount2092.total s x f r true
    change _  ≤  ((bits s r).map (fun k => (k,false))).countP _; rw [List.countP_map]
    have eta : RootCount2092.digit x true = (fun j => !decide (j.2 ≤ x j.1)) := by funext j; rfl
    rw [eta] at h
    simpa [digits,Function.comp_def] using h.ge
theorem assumptions_ok (s : System) (x : ℕ→ℕ) (f : fits s x) (d : RootDual2092.Demand) (mem : d∈assumptions s) :
    d.sat (digits x) := by
  change d∈(_ : List RootDual2092.Demand).toArray at mem
  simp only [assumptions,Array.mem_toArray,List.mem_append,List.mem_flatMap,List.mem_range] at mem
  rcases mem with ⟨i,_,h⟩|⟨i,_,h⟩
  · exact coord_ok s x f i d h
  · exact eq_ok s x f i d h

def problem (v : View) (s : Shape) (pol : Array Policy) : Problem :=
  ⟨assumptions ⟨v.lo,v.hi,v.rows,#[]⟩,pol.map (fun p => (v.nodes.map (exceeds s v.left p)).toArray)⟩
def wellPlaced (v : View) (s : Shape) (p : Policy) := v.switches.all (fun i => decide (i<s.sw.length)) &&
  v.nodes.any (fun n => p.red.testBit n.k) && !p.red.testBit v.right
theorem safePolicy (v : View) (s : Shape) (p : Policy) (x : ℕ→ℕ)
    (bounds : ∀t∈s.leaves,x t.coord ≤ t.cap) (ok : wellPlaced v s p=true)
    (safe : ∀d∈v.nodes.map (exceeds s v.left p),¬d.sat (digits x)) :
    validBox v (make s x p)=true := by
  obtain ⟨⟨sw,col⟩,blue⟩ := show (_ ∧ _) ∧ _ from by simpa only [wellPlaced,Bool.and_eq_true] using ok
  have rs : v.switches.all (fun j => 1 ≤ (make s x p).choices[j]?.getD 0 && (make s x p).choices[j]?.getD 0 ≤ 3)=true := by
    apply List.all_eq_true.mpr; intro i m
    have inside := of_decide_eq_true (List.all_eq_true.mp sw i m)
    simp only [make,List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some,Option.getD_some]
    split <;> decide
  apply Bool.and_eq_true_iff.mpr; refine ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rs,col⟩,blue⟩,?_⟩
  apply List.all_eq_true.mpr
  exact fun n h => accept_of_safe s p v.left n x bounds (safe _ (List.mem_map.mpr ⟨n,h,rfl⟩))

theorem from_problem (c : Cell) (v : View) (s : Shape) (ps : Array Policy)
    (viewEq : compile c=v) (shapeEq : layout c.edges=s)
    (placed : ps.all (wellPlaced v s)=true)
    (proved : ∀y : Values,Base (problem v s ps) y → ¬NoCut (problem v s ps) y) : OrientedCell c := by
  classical
  intro data edge valid left
  let x := assignment data
  have base := fits_assignment data valid left #[]
  rw [edge] at base
  have sys : (⟨v.lo,v.hi,v.rows,#[]⟩ : System)=system c.edges c.shared #[] := by
    subst v; rfl
  have digitsOk : Base (problem v s ps) (digits x) := by
    intro d m
    apply assumptions_ok _ _ _ d m
    rw [sys]; exact base
  have fail := proved _ digitsOk
  simp only [NoCut,not_forall,not_exists,not_and] at fail
  obtain ⟨ds,existsD,none⟩ := fail
  obtain ⟨p,pm,eq⟩ := Array.mem_map.mp existsD
  subst ds
  have hbound : ∀t∈s.leaves,x t.coord ≤ t.cap := by
    subst s
    intro t mem; obtain ⟨l,ml,rfl⟩ := List.mem_map.mp mem
    change x ((coords c.edges).idxOf (.leaf l)) ≤ height l
    rw [← edge] at ml ⊢; change assignment data _ ≤ height l
    rw [at_leaf data l ml]; exact le_height data valid l
  have box := safePolicy v s p x hbound (Array.all_eq_true_iff_forall_mem.mp placed p pm)
    (fun d dm => none d (by simpa using dm))
  rw [←viewEq,←shapeEq,make_eq,check_eq] at box
  apply pays data valid _ (built_match data valid p)
  rw [edge]; exact box
end RootAffProof2092

set_option autoImplicit false
namespace RootThresh2092
open RootDual2092
abbrev Clause := RootUnit2092.Clause
def negLit (l : RootDual2092.Lit) : RootDual2092.Lit := (l.1,!l.2)
def opposite (d : Demand) : Demand := ⟨d.ls.map negLit,d.ls.length+1-d.goal⟩
theorem complementary (x : Values) (ls : List RootDual2092.Lit) :
    score x (ls.map negLit)+score x ls=ls.length := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    obtain ⟨k,b⟩ := p
    cases b <;> cases e : x k <;>
      simp [List.map_cons,List.length_cons,score,List.countP_cons,negLit,e] at ih ⊢ <;> omega
theorem opposite_sat (x : Values) (d : Demand) : (opposite d).sat x ↔ ¬d.sat x := by
  have h := complementary x d.ls
  simp only [opposite,Demand.sat]; omega
def world (atoms : Array Demand) (x : Values) (i : ℕ) : Bool :=
  decide ((atoms[i]?.getD empty).goal ≤ score x (atoms[i]?.getD empty).ls)
def denied (atoms : Array Demand) (l : RootUnit2092.Lit) :=
  let d := atoms[l.1]?.getD empty
  if l.2 then opposite d else d
theorem denied_sat (a : Array Demand) (x : Values) (l : RootUnit2092.Lit) :
    (denied a l).sat x ↔ ¬RootUnit2092.holds (world a x) l := by
  rcases l with ⟨j,b⟩; cases b
  · simp [denied,RootUnit2092.holds,world,Demand.sat]
  · change (opposite (a[j]?.getD empty)).sat x ↔ _
    rw [opposite_sat]; simp [RootUnit2092.holds,world,Demand.sat]
inductive Addr where
  | base (i : ℕ)
  | reject (i : ℕ)
  | extra
deriving Repr,DecidableEq,Inhabited
abbrev Witness := List (Addr × ℕ)
def read (P : Problem) (atoms : Array Demand) (cl : Clause) (extra : Demand) : Addr → Demand
  | .base i => get P (.base i)
  | .reject i => (cl[i]?.map (denied atoms)).getD empty
  | .extra => extra
def cert (P : Problem) (atoms : Array Demand) (cl : Clause) (extra : Demand) (w : Witness) :=
  impossible (w.map (fun t => (t.2,read P atoms cl extra t.1)))
theorem clause_of_cert (P : Problem) (a : Array Demand) (cl : Clause) (extra : Demand) (w : Witness)
    (ok : cert P a cl extra w=true) (x : Values) (base : Base P x) (e : extra.sat x) :
    RootUnit2092.sat (world a x) cl := by
  by_contra no
  apply dual _ ok x
  intro t mem
  obtain ⟨⟨addr,k⟩,_,rfl⟩ := List.mem_map.mp mem
  cases addr with
  | base i => exact baseSat P x base i
  | extra => exact e
  | reject i =>
    cases h : cl[i]? with
    | none => simp [read,h,empty,Demand.sat]
    | some l =>
      simp only [read,h,Option.map_some,Option.getD_some]
      apply (denied_sat a x l).mpr
      exact fun yes => no ⟨l,List.mem_of_getElem? h,yes⟩
inductive Origin where
  | base (w : Witness)
  | cut (i : ℕ) (ws : Array Witness)
deriving Repr,Inhabited
def explains (P : Problem) (a : Array Demand) (cl : Clause) : Origin → Bool
  | .base w => cert P a cl empty w
  | .cut i ws =>
    decide (i<P.cuts.size) && (List.range (P.cuts[i]?.getD #[]).size).all
      (fun j => cert P a cl (get P (.excess i j)) (ws[j]?.getD []))
theorem origin_sound (P : Problem) (a : Array Demand) (cl : Clause) (o : Origin)
    (pass : explains P a cl o=true) (x : Values) (base : Base P x) (bad : NoCut P x) :
    RootUnit2092.sat (world a x) cl := by
  cases o with
  | base w => exact clause_of_cert P a cl empty w pass x base (by simp [empty,Demand.sat])
  | cut i ws =>
    obtain ⟨inside,all⟩ := Bool.and_eq_true_iff.mp pass
    have hi : i<P.cuts.size := of_decide_eq_true inside
    obtain ⟨j,hj,excessLoad⟩ := badVertex P x bad i hi
    have jt : j<(P.cuts[i]?.getD #[]).size := by simpa [Array.getElem?_eq_getElem hi] using hj
    exact clause_of_cert P a cl _ _ (List.all_eq_true.mp all j (List.mem_range.mpr jt)) x base excessLoad
def grounded (P : Problem) (a : Array Demand) (source : Array (Clause×Origin)) :=
  source.all (fun q => explains P a q.1 q.2)
theorem replay (P : Problem) (a : Array Demand) (source : Array (Clause×Origin)) (ss : List RootUnit2092.Step)
    (input : grounded P a source=true)
    (refutation : RootUnit2092.replay (RootUnit2092.initial (source.map Prod.fst)) ss=true)
    (x : Values) (base : Base P x) : ¬NoCut P x := by
  intro bad
  apply RootUnit2092.checked_unsat _ ss refutation (world a x)
  intro cl mem
  obtain ⟨q,inside,rfl⟩ := Array.mem_map.mp mem
  exact origin_sound P a _ q.2 (Array.all_eq_true_iff_forall_mem.mp input q inside) x base bad
end RootThresh2092
end

section
set_option autoImplicit false
namespace RootFast2092
open RootData2092 RootAtlas2092
/-- Length of the prefix of the cost-sorted table affordable at each remaining doubled price. -/
def ends : Array ℕ := #[0,1,5,7,14,17,26,30,40,45,59,67,87,96,117]
def last (b : ℕ) := ends[b]?.getD table.length
def menu (first budget : ℕ) := List.range' first (last budget-first)
theorem endpoint_check : (List.range 15).all (fun b => (List.range table.length).all
    (fun j => decide (costIndex j ≤ b → j<last b)))=true := by decide +kernel
theorem affordable {j b start : ℕ} (small : b ≤ 14) (jRange : j<table.length) (low : start ≤ j) (pay : costIndex j ≤ b) :
    j∈menu start b := by
  have h := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp endpoint_check b (List.mem_range.mpr (by omega))) j (List.mem_range.mpr jRange))
  have hi := h pay
  simp only [menu,List.mem_range'_1]; omega
def fastBags : ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_ => [[]]
  | f+1,a,b => []::(menu a b).flatMap (fun i => (fastBags f i (b-costIndex i)).map (i::·))
theorem fast {f a b : ℕ} (le : b ≤ 14) (cs : List ℕ) (h : cs∈bags f a b) : cs∈fastBags f a b := by
  induction f generalizing a b cs with
  | zero => exact h
  | succ f ih =>
    rcases List.mem_cons.mp h with rfl|child
    · simp [fastBags]
    obtain ⟨i,legal,ls⟩ := List.mem_flatMap.mp child
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp ls
    obtain ⟨index,test⟩ := List.mem_filter.mp legal
    obtain ⟨low,pay⟩ := of_decide_eq_true test
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,affordable le (List.mem_range.mp index) low pay,
      List.mem_map.mpr ⟨l,ih (by omega) l inside,rfl⟩⟩)
structure Totals where
  price : ℕ
  deg : ℕ
  size : ℕ
  leaves : ℕ
  visible : ℕ
deriving Inhabited,Repr,DecidableEq
def tally (cs : List ℕ) : Totals :=
  ⟨sumField cs Row.cost,sumField cs Row.allDegrees,sumField cs Row.size,sumField cs Row.allLeaves,sumField cs Row.seen⟩
def extend (c : Totals) (r : Totals) : Totals := ⟨c.price+r.price,c.deg+r.deg,c.size+r.size,c.leaves+r.leaves,c.visible+r.visible⟩
def parameters := ((List.range table.length).map (fun j => tally [j])).toArray
def value (i : ℕ) := parameters[i]?.getD (tally [i])
theorem value_exact (i : ℕ) : value i=tally [i] := by
  by_cases h : i<table.length <;> simp [value,parameters,List.getElem?_map,h]
theorem append (cs : List ℕ) (i : ℕ) : tally (cs++[i])=extend (tally cs) (value i) := by
  simp [tally,value_exact,extend,sumField]
def possible (t : Totals) (z : ℕ) : Bool := t.price%2==0 && t.deg%2==0 && decide (z ≤ t.visible) &&
  (t.visible-z)%2==0 && (t.leaves-t.visible)%3==0 &&
  [2,3,4,5,6,7,9,10,11,12,13,16,17,18,23,24].contains
    (2+t.size+(t.leaves-t.visible)/3+(t.visible-z)/2+z)
theorem possible_exact (cs : List ℕ) (z : ℕ) : possible (tally cs) z=allowed cs z := rfl

def scan (z : ℕ) : ℕ→ℕ→ℕ→List ℕ→Totals→List (List ℕ)
  | 0,_,_,p,t => if possible t z then [p] else []
  | f+1,a,b,p,t =>
    (if possible t z then [p] else [])++(menu a b).flatMap
      (fun i => scan z f i (b-costIndex i) (p++[i]) (extend t (value i)))
theorem found (z f a b : ℕ) (p l : List ℕ) (h : l∈fastBags f a b) (ad : allowed (p++l) z=true) :
    p++l∈scan z f a b p (tally p) := by
  induction f generalizing a b p l with
  | zero =>
    have emp : l=[] := by simpa [fastBags] using h
    subst l; simp only [List.append_nil] at ad ⊢; simp [scan,possible_exact,ad]
  | succ f ih =>
    rcases List.mem_cons.mp h with rfl|rest
    · apply List.mem_append_left; simp only [List.append_nil] at ad ⊢; simp [possible_exact,ad]
    · obtain ⟨i,ok,tail⟩ := List.mem_flatMap.mp rest
      obtain ⟨l,inside,rfl⟩ := List.mem_map.mp tail
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨i,ok,?_⟩
      rw [←append]
      simpa using ih i (b-costIndex i) (p++[i]) l inside (by simpa using ad)
end RootFast2092
end

section
set_option autoImplicit false
open Finset
open scoped Classical
namespace RootRelax2092
open RootAtlas2092 RootLayout2092 RootChildren2092 RootModel2092 RootGrid2092 RootEnum2092 RootCount2092 RootFibers2092
structure Consistent {cs : List ℕ} (s : Data cs) (shared : ℕ) : Prop where
  support : ∀t,0<s.mass t → t∈masks s.links
  bound : ∀t,s.mass t ≤ height t
  row_sums : ∀i (vis : Bool),
    (∑ t : Finset (Core cs),if Sum.inr i∈t ∧ (hit (frameIx cs) t ↔ vis=true) then s.mass t else 0)=
      (if vis then B i else L i-B i)
  both : (∑ t : Finset (Core cs),if (t∩frameIx cs).card=2 then s.mass t else 0)=shared
theorem row_ok {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Consistent s z) (r : Demand cs) :
    (((equation s.links z r).terms).map (assignment s)).sum=need z r := by
  classical
  let ts := (masks s.links).filter (fun t => wanted t r)
  have get (t) (m : t∈ts) : assignment s ((coords s.links).idxOf (.leaf t))=s.mass t :=
    at_var s (List.mem_append_left _ (List.mem_map.mpr ⟨t,(List.mem_filter.mp m).1,rfl⟩))
  have one : (((equation s.links z r).terms).map (assignment s))=ts.map s.mass := by
    simp only [equation,List.map_map]; exact List.map_congr_left get
  rw [one]
  let f := fun t => if wanted t r then s.mass t else 0
  have set : ts.map s.mass=ts.map f := by
    apply List.map_congr_left; intro t m; simp [f,(List.mem_filter.mp m).2]
  rw [set,sum_over_list ts ((List.nodup_dedup _).filter _) f (by
    intro t pos; by_cases h : wanted t r=true
    · exact List.mem_filter.mpr ⟨ok.support _ (by simpa [f,h] using pos),h⟩
    · simp [f,h] at pos)]
  cases r with
  | localRow i v =>
    have conv (t : Finset (Core cs)) : wanted t (.localRow i v)=true ↔
        Sum.inr i∈t ∧ (hit (frameIx cs) t ↔ v=true) := by
      rw [hitting]; cases v <;> cases e : rootHit t <;> simp [wanted,e]
    simpa only [f,conv,need] using ok.row_sums i v
  | shared =>
    have conv (t : Finset (Core cs)) : wanted t .shared=true ↔ (t∩frameIx cs).card=2 := by simp [wanted,double]
    simpa only [f,conv,need] using ok.both
theorem fits_assignment {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Consistent s z) (left : oriented s)
    (boxes : Array (List Limit)) : fits (system s.links z boxes) (assignment s) := by
  constructor
  · intro j
    have bound (a : Coord cs) : floor a≤value s a ∧ value s a≤ceiling a := by
      cases a with
      | leaf t => exact ⟨Nat.zero_le _,ok.bound t⟩
      | switch i =>
        by_cases m : (switches cs).head?=some i
        · simp [floor,value,ceiling,m,left i m]
        · cases e : s.attach false i <;> simp [floor,value,ceiling,m,e]
    unfold RootCount2092.lower RootCount2092.upper system assignment
    simp only [List.getElem?_toArray,List.getElem?_map]
    cases h : (coords s.links)[j]? with
    | none => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | some a => exact bound a
  · intro r
    unfold row system
    simp only [List.getElem?_toArray,List.getElem?_map]
    cases h : (demands cs)[r]? with
    | none => rfl
    | some d => exact row_ok s ok d

def restrict {cs : List ℕ} (s : Data cs) (ed : Fin cs.length→Fin cs.length→Bool) : Data cs :=
  ⟨ed,fun _ _ => true,s.mass⟩
theorem consistent {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Valid s z)
    (ed : Fin cs.length→Fin cs.length→Bool) (sub : ∀i j,ed i j=true → s.links i j=true) :
    Consistent (restrict s ed) z := by
  let u := restrict s ed
  have inclusion (i j : Index cs) (h : u.direct i j) : s.direct i j := by
    cases i <;> cases j <;> first | exact sub _ _ h | exact h
  refine ⟨?_,fun t => le_height s ok t,ok.row_sums,ok.both⟩
  intro t pos
  have prev := positive_in s ok pos
  simp only [masks,List.mem_dedup,List.mem_filter,Bool.and_eq_true] at prev ⊢
  refine ⟨prev.1,?_,prev.2.2⟩
  obtain ⟨_,a,b,c⟩ := ok.triple t pos
  exact respects_true u t ⟨a,b,fun i m e f g h j adj => c i m e f g h j (inclusion i j adj)⟩
theorem viable {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Valid s z)
    (ed : Fin cs.length→Fin cs.length→Bool) (sub : ∀i j,ed i j=true → s.links i j=true) :
    ∃x : ℕ→ℕ,fits (system ed z #[]) x := by
  let u := restrict s ed
  exact ⟨assignment u,RootRelax2092.fits_assignment u (consistent s ok ed sub) (fun _ _ => rfl) #[]⟩

theorem matrix_increases {n : ℕ} (p q : List ℕ) (initialRows : p <+: q) (i j : Fin n)
    (yes : matrix p i j=true) : matrix q i j=true := by
  obtain ⟨t,rfl⟩ := initialRows
  have bit (a b : ℕ) (live : (p[a]?.getD 0).testBit b=true) :
      ((p++t)[a]?.getD 0).testBit b=true := by
    by_cases h : a<p.length
    · simpa [List.getElem?_append_left h] using live
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)] at live
  unfold matrix at *
  split_ifs at * <;> first | exact bit _ _ yes | exact yes
theorem impossible_prefix {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Valid s z)
    (p : List ℕ) (pre : p <+: words s) (cert : RootLinear2092.Proof)
    (checked : RootLinear2092.check (system (matrix p (n:=cs.length)) z #[]) cert=true) : False := by
  obtain ⟨x,h⟩ := viable s ok (matrix p) (by
    intro i j ij
    have got := matrix_increases p (words s) pre i j ij
    have eq := prefix_row s ok cs.length i j i.isLt
    have len : cs.length=(words s).length := by simp [words]
    rw [show List.take cs.length (words s)=words s by rw [len,List.take_length]] at eq
    exact eq ▸ got)
  exact RootLinear2092.impossible _ cert checked x h
end RootRelax2092

set_option autoImplicit false
open Finset
namespace RootShort2092
open RootLayout2092 RootChildren2092 RootModel2092 RootGrid2092 RootEnum2092 RootCount2092 RootFibers2092
open RootAtlas2092 RootRelax2092
/-- Only triples incident to this equation need an ownership or visibility test. -/
def terms {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (r : Demand cs) :=
  (((vertices cs).sublistsLen 3).filterMap (fun xs =>
    let t := xs.toFinset
    if wanted t r && bounded t && respects ed t then some t else none)).dedup
def maximum {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (r : Demand cs) :=
  ((terms ed r).map height).sum
theorem reachable {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Consistent s z) (r : Demand cs)
    (t : Finset (Core cs)) (pos : 0<s.mass t) (yes : wanted t r=true) : t∈terms s.links r := by
  have live := ok.support t pos
  simp only [masks,List.mem_dedup,List.mem_filter,List.mem_map,List.mem_reverse,Bool.and_eq_true] at live
  obtain ⟨⟨xs,hx,rfl⟩,respect,bound⟩ := live
  exact List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨xs,hx,by simp [yes,respect,bound]⟩)
theorem covers {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Consistent s z) (r : Demand cs) :
    need z r ≤ maximum s.links r := by
  classical
  let f := fun t => if wanted t r then s.mass t else 0
  have sum : (∑t,f t)=need z r := by
    cases r with
    | localRow i v =>
      have e (t : Finset (Core cs)) : wanted t (.localRow i v)=true ↔
          Sum.inr i∈t ∧ (hit (frameIx cs) t ↔ v=true) := by
        rw [hitting]; cases v <;> cases h : rootHit t <;> simp [wanted,h]
      simpa only [f,e,need] using ok.row_sums i v
    | shared =>
      have e (t : Finset (Core cs)) : wanted t .shared=true ↔ (t∩frameIx cs).card=2 := by simp [wanted,double]
      simpa only [f,e,need] using ok.both
  rw [←sum,←sum_over_list (terms s.links r) (List.nodup_dedup _) f (by
    intro t pos; by_cases y : wanted t r=true
    · exact reachable s ok r t (by simpa [f,y] using pos) y
    · simp [f,y] at pos)]
  have upper (ls : List (Finset (Core cs))) : (ls.map f).sum ≤ (ls.map height).sum := by
    induction ls with
    | nil => exact Nat.le_refl _
    | cons t ls ih =>
      simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (by unfold f; split <;> first | exact ok.bound _ | exact Nat.zero_le _) ih
  exact upper _
theorem impossible {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z)
    (ed : Fin cs.length→Fin cs.length→Bool) (sub : ∀i j,ed i j=true → s.links i j=true)
    (r : Demand cs) (short : maximum ed r < need z r) : False :=
  (Nat.not_lt_of_ge (covers (restrict s ed) (consistent s v ed sub) r)) short
theorem empty_profile (cs : List ℕ) (z : ℕ) (r : Demand cs)
    (short : maximum (matrix [] (n:=cs.length)) r < need z r) : ∀s : Data cs,Valid s z → Good s := by
  intro s v; exfalso; apply impossible s v (matrix []) _ r short
  intro i j h; simp [matrix] at h
theorem empty_cell (c : Cell) (r : Demand c.profile) (short : maximum c.edges r < need c.shared r) :
    ∀s : Data c.profile,s.links=c.edges → Valid s c.shared → Good s := by
  intro s e v; exact False.elim (impossible s v c.edges (fun _ _ h => e ▸ h) r short)
end RootShort2092

set_option autoImplicit false
namespace RootPrefix2092
open RootLayout2092 RootModel2092 RootGrid2092 RootRelax2092 RootAtlas2092 RootDynamic2092 RootEnum2092 RootCount2092
def ext (cs : List ℕ) (z : ℕ) (p : List ℕ) :=
  ∀s : Data cs,Valid s z → (∀i j,matrix p i j=true → s.links i j=true) → False
theorem from_linear (cs : List ℕ) (z : ℕ) (p : List ℕ) (cert : RootLinear2092.Proof)
    (checked : RootLinear2092.check (system (matrix p (n:=cs.length)) z #[]) cert=true) : ext cs z p := by
  intro s v sub
  obtain ⟨x,fit⟩ := viable s v (matrix p) sub
  exact RootLinear2092.impossible _ cert checked x fit
theorem from_short (cs : List ℕ) (z : ℕ) (p : List ℕ) (r : Demand cs)
    (short : RootShort2092.maximum (matrix p (n:=cs.length)) r < need z r) : ext cs z p :=
  fun s v sub => RootShort2092.impossible s v _ sub r short
theorem no_profile {cs : List ℕ} {z : ℕ} (e : ext cs z []) : ∀s : Data cs,Valid s z → Good s := by
  intro s v; exfalso; apply e s v
  intro i j b; simp [matrix] at b
theorem no_cell (c : Cell) (p : List ℕ) (initialRows : p <+: c.upperRows) (e : ext c.profile c.shared p) :
    OrientedCell c := by
  intro s eq v _; exfalso; apply e s v
  intro i j yes; rw [eq]; exact matrix_increases _ _ initialRows i j yes
end RootPrefix2092

set_option autoImplicit false
namespace RootSingle2092
open RootCount2092 RootLinear2092 RootAtlas2092 RootGrid2092 RootBox2092
def extra (s : System) (w : Weights) (i d j : ℕ) : ℤ :=
  (if j=i then (d:ℤ) else 0)-coefficient s w j
def heightBound (s : System) (w : Weights) (i d : ℕ) : ℤ :=
  target s w + ∑ j∈Finset.range s.hi.size, max 0 (extra s w i d j)*(upper s j : ℤ)
theorem controls (s : System) (x : ℕ→ℕ) (h : fits s x) (i d : ℕ) (w : Weights) :
    (d:ℤ)*x i ≤ heightBound s w i d := by
  by_cases inside : i<s.hi.size
  · have id : (d:ℤ)*x i=∑ j∈Finset.range s.hi.size,(if j=i then (d:ℤ) else 0)*(x j : ℤ) := by
      simp [ite_mul,inside]
    rw [id,heightBound,weighted s x h,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    have m : extra s w i d j*(x j:ℤ) ≤ max 0 (extra s w i d j)*(upper s j:ℤ) := calc
      _ ≤ max 0 (extra s w i d j)*(x j:ℤ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (h.1 j).2) (le_max_left _ _)
    unfold extra at m ⊢
    linear_combination m
  · have xz := RootLinear2092.outside s x h inside
    rw [xz,Nat.cast_zero,mul_zero,heightBound,weighted s x h,←Finset.sum_add_distrib]
    apply Finset.sum_nonneg; intro j hj
    have different : j≠i := fun eq => inside (eq ▸ Finset.mem_range.mp hj)
    simp only [extra,different,if_false,zero_sub]
    have lb : -(coefficient s w j)*(x j:ℤ) ≤ max 0 (-(coefficient s w j))*(upper s j:ℤ) := calc
      _ ≤ max 0 (-(coefficient s w j))*(x j:ℤ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (h.1 j).2) (le_max_left _ _)
    linarith
inductive Proof where
  | simple
  | bound (d : ℕ) (w : Weights)
deriving Repr,Inhabited
def verifies (s : System) (lim : Limit) : Proof→Bool
  | .simple => if lim.lower then decide (lim.k ≤ lower s lim.i) else decide (upper s lim.i ≤ lim.k)
  | .bound d w => !lim.lower && decide (heightBound s w lim.i d < (d:ℤ)*(lim.k+1))
theorem sound (s : System) (lim : Limit) (p : Proof) (ok : verifies s lim p=true)
    (x : ℕ→ℕ) (fit : fits s x) : lim.holds x := by
  cases p with
  | simple =>
    cases h : lim.lower
    · have b : upper s lim.i ≤ lim.k := by simpa [verifies,h] using ok
      simpa [Limit.holds,h] using (fit.1 lim.i).2.trans b
    · have b : lim.k ≤ lower s lim.i := by simpa [verifies,h] using ok
      simpa [Limit.holds,h] using b.trans (fit.1 lim.i).1
  | bound d w =>
    obtain ⟨off,chk⟩ := Bool.and_eq_true_iff.mp ok
    have negative : lim.lower=false := by simpa using off
    simp only [Limit.holds,negative,Bool.false_eq_true,if_false]
    have strict := (controls s x fit lim.i d w).trans_lt (of_decide_eq_true chk)
    by_contra! bad
    have le : (d:ℤ)*(lim.k+1) ≤ (d:ℤ)*x lim.i := mul_le_mul_of_nonneg_left (by exact_mod_cast bad) (by positivity)
    exact (not_lt_of_ge le) strict
def passes (s : System) (ls : List Limit) (ps : Array Proof) :=
  (List.range ls.length).all (fun i => verifies s (ls[i]?.getD ⟨0,0,true⟩) (ps[i]?.getD .simple))
theorem all_limits (s : System) (ls : List Limit) (ps : Array Proof) (ok : passes s ls ps=true)
    (x : ℕ→ℕ) (fit : fits s x) : ∀u∈ls,u.holds x := by
  intro u mem; obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have test := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  rw [List.getElem?_eq_getElem hi,Option.getD_some,eq] at test
  exact sound s u _ test x fit
theorem one_box (c : Cell) (b : Box) (ps : Array Proof)
    (color : checked c.edges b=true)
    (forced : passes (system c.edges c.shared #[limits c.edges b]) (limits c.edges b) ps=true) :
    Settled c := by
  refine ⟨#[b],by simpa using color,?_⟩
  intro x h; refine ⟨limits c.edges b,by simp [system],?_⟩
  exact all_limits _ _ ps forced x h
end RootSingle2092

set_option autoImplicit false
namespace RootTickets2092
open RootData2092 RootAtlas2092 RootFast2092 RootEquality2092

structure Ticket where
  cost : ℕ
  defect : ℕ
  shared : ℕ
deriving Inhabited,DecidableEq,Repr
def tickets (n : ℕ) :=
  (List.range 8).flatMap fun p => (List.range 3).flatMap fun z =>
    let loss := 6*(n-2)+63*z
    if 6*z ≤ 2*p ∧ loss ≤ 22*p ∧ (22*p-loss)%7=0 then [(⟨2*p-6*z,(22*p-loss)/7,z⟩ : Ticket)] else []
theorem has_ticket {cs : List ℕ} {z n : ℕ} (cap : z ≤ 2) (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z n) :
    (⟨(cs.map costIndex).sum,(cs.map gap).sum,z⟩:Ticket)∈tickets n := by
  obtain ⟨spent,range⟩ := bagFacts bag
  change sumField cs Row.cost ≤ 14-6*z at spent
  obtain ⟨sum,seen⟩ := totals cs range
  obtain ⟨even,_,sz,d2,d3,ord⟩ := adm
  let p := (sumField cs Row.cost+6*z)/2
  have count : 2*p=sumField cs Row.cost+6*z := by dsimp [p]; omega
  have tally : 6*(n-2)=6*sumField cs Row.size+2*sumField cs Row.allLeaves+sumField cs Row.seen+3*z := by omega
  have id : 6*(n-2)+63*z+7*(cs.map gap).sum=22*p := by omega
  have possible : 6*z ≤ 2*p ∧ 6*(n-2)+63*z ≤ 22*p ∧ (22*p-(6*(n-2)+63*z))%7=0 := by omega
  apply List.mem_flatMap.mpr
  refine ⟨p,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨z,List.mem_range.mpr (by omega),?_⟩⟩
  rw [if_pos possible,List.mem_singleton]
  congr 1
  · change sumField cs Row.cost=_; omega
  · omega

def exactBags : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,c,g => if c=0 ∧ g=0 then [[]] else []
  | f+1,a,c,g =>
    (if c=0 ∧ g=0 then [[]] else [])++((menu a c).filter (fun i => decide (gap i ≤ g))).flatMap
      (fun i => (exactBags f i (c-costIndex i) (g-gap i)).map (i::·))
theorem in_exact {f a b : ℕ} {cs : List ℕ} (small : b ≤ 14) (bag : cs∈bags f a b) :
    cs∈exactBags f a (cs.map costIndex).sum (cs.map gap).sum := by
  induction f generalizing cs a b with
  | zero =>
    have e : cs=[] := by simpa [bags] using bag
    simp [e,exactBags]
  | succ f ih =>
    rcases List.mem_cons.mp bag with rfl|child
    · simp [exactBags]
    obtain ⟨i,legal,inMap⟩ := List.mem_flatMap.mp child
    obtain ⟨tail,mem,rfl⟩ := List.mem_map.mp inMap
    obtain ⟨tableRange,accept⟩ := List.mem_filter.mp legal
    obtain ⟨lower,upper⟩ := of_decide_eq_true accept
    have bnd := (bagFacts mem).1
    have h := ih (by omega : b-costIndex i ≤ 14) mem
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_filter.mpr ⟨affordable (by simp only [List.map_cons,List.sum_cons]; omega) (List.mem_range.mp tableRange) lower (by simp),by simp⟩,?_⟩
    apply List.mem_map.mpr
    exact ⟨tail,by simpa using h,rfl⟩

def candidates (n : ℕ) := (tickets n).flatMap fun t =>
  ((exactBags 14 0 t.cost t.defect).filter (fun cs => allowed cs t.shared && orderOf cs t.shared==n)).map
    (fun cs => (cs,t.shared))
theorem in_candidates {cs : List ℕ} {z n : ℕ} (ord : n∈RootFinite2092.orders)
    (cap : z ≤ 2) (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z n) :
    (cs,z)∈candidates n := by
  refine List.mem_flatMap.mpr ⟨_,has_ticket cap bag adm,List.mem_map.mpr ⟨cs,List.mem_filter.mpr ⟨in_exact (by omega) bag,?_⟩,rfl⟩⟩
  apply Bool.and_eq_true_iff.mpr
  exact ⟨allowed_of adm ord,beq_iff_eq.mpr adm.2.2.2.2.2.symm⟩
end RootTickets2092

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace RootModulo2092
open RootFinite2092 RootPeel2092 ImmuneMixed2092
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem tiny_cut (K : SimpleGraph V) (n : 2≤Fintype.card V) (max : Fintype.card V≤4) : ¬graph_is_d_immune K 2 := by
  classical
  obtain ⟨C,_,size⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset V)) (n:=Fintype.card V/2) (by rw [Finset.card_univ]; exact Nat.div_le_self _ _)
  have complement : Cᶜ.card=Fintype.card V-Fintype.card V/2 := by rw [Finset.card_compl, size]
  intro immune; apply immune
  refine ⟨C,(cut_cross K C).mpr ⟨Finset.card_pos.mp (by omega),Finset.card_pos.mp (by omega),?_⟩⟩
  intro v; by_cases h : v∈C
  · have sub : opp (K.neighborFinset v) (C:Set V) v ⊆ Cᶜ := by
      intro j m; exact Finset.mem_compl.mpr (fun jm => ((mem_opp ..).mp m).2 (iff_of_true jm h))
    exact (Finset.card_le_card sub).trans (by omega)
  · have sub : opp (K.neighborFinset v) (C:Set V) v ⊆ C := by
      intro j m; by_contra jm; exact ((mem_opp ..).mp m).2 (iff_of_false jm h)
    exact (Finset.card_le_card sub).trans (by omega)
theorem up_to_eight (G : SimpleGraph V) (a b : V) (ab : a≠b) (bare : ¬G.Adj a b) (lock : locked G a b)
    (cost : cheap G) (n : 2≤Fintype.card V) (max : Fintype.card V≤8) : splitRoot G a b := by
  by_cases small : Fintype.card V≤4
  · exact augmented_cut a b ab bare lock (tiny_cut _ n small)
  · exact small_split G a b (by omega) max ab bare lock cost
end RootModulo2092
end

deriving instance DecidableEq for RootFlat2092.View
end

section
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace RootSeen2092
open RootLayout2092 RootModel2092 RootPair2092 ImmuneMixed2092 GroupedCut2092 RootLift2092 RootGrid2092
variable {cs : List ℕ}
theorem two_items {A : Type*} [Fintype A] [DecidableEq A] (f : A→ℕ) (three : ∑t,f t=3)
    (first : A) (pos : 0<f first) :
    ∃second : A,∀t,(if t=first then 1 else 0)+(if t=second then 1 else 0) ≤ f t := by
  classical
  let rem := fun t => f t-(if t=first then 1 else 0)
  have eq (t) : rem t+(if t=first then 1 else 0)=f t := by by_cases h : t=first <;> simp [rem,h] <;> omega
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun t _ => eq t)
  rw [Finset.sum_add_distrib,three] at sum
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at sum
  obtain ⟨second,live⟩ : ∃j,0<rem j := by
    by_contra! no
    have zero : (∑t,rem t)=0 := Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (no j))
    omega
  refine ⟨second,fun t => ?_⟩
  have := eq t
  by_cases h : t=second
  · subst t; simp only [if_true]; omega
  · simp only [h,if_false,Nat.add_zero]; omega

theorem visible_only (s : Data cs) (ok : Valid s 0)
    (single : ∀i : Index cs,J i=1) (noDirect : ∀i : Index cs,D i=0)
    (three : ∀i : Index cs,L i=3) (visible : ∀i : Index cs,B i=3) : Good s := by
  classical
  have unique (i : Index cs) : ∃!r,s.mark r i := by
    obtain ⟨r,eq⟩ := Finset.card_eq_one.mp ((ok.root_degree i).trans (single i))
    have mem (q) : s.mark q i ↔ q=r := by
      have h := Finset.ext_iff.mp eq q; simpa using h
    exact ⟨r,(mem r).mpr rfl,fun q h => (mem q).mp h⟩
  let color (i : Index cs) := (unique i).choose
  have root (r i) : s.mark r i ↔ r=color i :=
    ⟨fun h => (unique i).choose_spec.2 _ h,fun e => by subst r; exact (unique i).choose_spec.1⟩
  have absent (i j : Index cs) : ¬s.direct i j := by
    intro h; have pos := Finset.card_pos.mpr (show (Finset.univ.filter (s.direct i)).Nonempty from ⟨j,by simp [h]⟩)
    rw [ok.direct_degree,noDirect] at pos; omega
  have row (i : Index cs) : neighbors s (.inr i)={.inl (color i)} := by
    ext v; cases v with
    | inl r => simp [neighbors,rel,root]
    | inr j => simp [neighbors,rel,absent]
  have oneRoot (t : Finset (Core cs)) (pos : 0<s.mass t) : ∃!r : Bool,Sum.inl r∈t := by
    have hb : ¬(Sum.inl false∈t ∧ Sum.inl true∈t) := by
      intro both
      have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun q : Finset (Core cs) => if (q∩frameIx cs).card=2 then s.mass q else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      rw [if_pos ((double t).mpr both),ok.both] at le
      omega
    have has : Sum.inl false∈t ∨ Sum.inl true∈t := by
      by_contra! no
      have ex : ∃i : Index cs,Sum.inr i∈t := by
        by_contra! noSat
        have emp : t=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
          intro j; cases j with
          | inl r => cases r <;> tauto
          | inr i => exact noSat i)
        have size := (ok.triple t pos).1; simp [emp] at size
      obtain ⟨i,mem⟩ := ex
      have limit := individual s ok t i mem
      simp [allowance,rootHit,no.1,no.2,three,visible] at limit
      omega
    rcases has with a|b
    · refine ⟨false,a,?_⟩; intro x h; cases x
      · rfl
      · exact False.elim (hb ⟨a,h⟩)
    · refine ⟨true,b,?_⟩; intro r h; cases r
      · exact False.elim (hb ⟨h,b⟩)
      · rfl
  let tag : Core cs→Bool := Sum.elim id color
  by_cases aligned : ∀t,0<s.mass t → ∀i : Index cs,Sum.inr i∈t → Sum.inl (color i)∈t
  · let C := Finset.univ.filter (fun j => tag j=false)
    have inC (j) : j∈C ↔ tag j=false := by simp [C]
    have red : Sum.inl false∈C := (inC _).mpr rfl
    have blue : Sum.inl true∉C := by simp [C,tag]
    have same (i j : Core cs) (e : rel s i j) : tag i=tag j := by
      cases i with
      | inl r => cases j with | inl _ => exact False.elim e | inr u => exact (root r u).mp e
      | inr u => cases j with | inl r => exact ((root r u).mp e).symm | inr v => exact False.elim (absent u v e)
    refine ⟨C,fun _ => 0,fun _ => 0,⟨_,red⟩,blue,?_,?_⟩
    · intro t mix; by_contra! live
      obtain ⟨r,_,only⟩ := oneRoot t (by omega)
      have forced (j) (jt : j∈t) : tag j=r := by
        cases j with | inl v => exact only v jt | inr u => exact only _ (aligned t (by omega) u jt)
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := mix
      obtain ⟨at',ac⟩ := Finset.mem_inter.mp ha; obtain ⟨bt,bc⟩ := Finset.mem_sdiff.mp hb
      exact bc ((inC b).mpr ((forced b bt).trans ((forced a at').symm.trans ((inC a).mp ac))))
    · intro i
      have zero : opp (neighbors s i) (C:Set _) i=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j m; obtain ⟨mem,ne⟩ := (mem_opp ..).mp m
        have h := same i j (Finset.mem_filter.mp mem).2
        exact ne ((inC j).trans ((show tag j=false ↔ tag i=false by rw [h]).trans (inC i).symm))
      simp [zero,paid]
  · push_neg at aligned
    obtain ⟨t₀,pos,u,um,miss⟩ := aligned
    let k := incident s u
    have totalK : ∑t,k t=3 := (total s ok u (by rw [visible,three])).trans (three u)
    have kp : 0<k t₀ := by simpa [k,incident,um] using pos
    obtain ⟨t₁,two⟩ := two_items k totalK t₀ kp
    let p := fun t : Finset (Core cs) => (if t=t₀ then 1 else 0)+(if t=t₁ then 1 else 0)
    let q := fun t => s.mass t-p t
    have tall : (∑t,p t)=2 := by simp [p,Finset.sum_add_distrib]
    have rem : (∑ t, (k t-p t))=1 := by
      have plus (t) : (k t-p t)+p t=k t := Nat.sub_add_cancel (two t)
      have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun t _ => plus t)
      rw [Finset.sum_add_distrib,tall,totalK] at eq; omega
    let C : Finset (Core cs) := {.inr u}
    have rootOut (r : Bool) : Sum.inl r∉C := by simp [C]
    have bound (i) (out : i∉C) : (∑t : Finset (Core cs),paid C p q i t) ≤ 2 := by
      rw [←tall]; apply Finset.sum_le_sum; intro t _; unfold paid; split <;> simp [out]
    refine ⟨C,p,q,⟨_,Finset.mem_singleton_self _⟩,rootOut true,fun t _ => by dsimp [q]; omega,?_⟩
    intro i
    have cap2 : cap C i=2 := by simp [cap,rootOut]
    rw [cap2]
    cases i with
    | inr j =>
      rw [row]
      by_cases h : j=u
      · subst j
        have b : (∑t : Finset (Core cs),paid C p q (.inr u) t) ≤ 1 := by
          rw [←rem]; apply Finset.sum_le_sum; intro t _
          by_cases m : Sum.inr u∈t <;> by_cases mix : mixed t C <;> simp [paid,k,q,incident,m,mix,C]
        have subset : opp ({Sum.inl (color u)} : Finset (Core cs)) (C:Set (Core cs)) (Sum.inr u) ⊆ {Sum.inl (color u)} :=
          fun j m => ((mem_opp ..).mp m).1
        have d := Finset.card_le_card subset
        rw [Finset.card_singleton] at d
        omega
      · have out : Sum.inr j∉C := by simpa [C] using h
        have zero : opp ({.inl (color j)} : Finset (Core cs)) (C:Set _) (.inr j)=∅ := by simp [opp,C,h]
        rw [zero,Finset.card_empty,Nat.zero_add]; exact bound _ out
    | inl r =>
      have sub : opp (neighbors s (.inl r)) (C:Set _) (.inl r) ⊆ C := by
        intro j m; obtain ⟨_,ne⟩ := (mem_opp ..).mp m
        by_contra out; exact ne (iff_of_false out (rootOut r))
      have one := Finset.card_le_card sub
      have card : C.card=1 := Finset.card_singleton _
      by_cases h : r=color u
      · subst r
        have b : (∑t : Finset (Core cs),paid C p q (.inl (color u)) t) ≤ 1 := by
          calc _ ≤ ∑t : Finset (Core cs),(if t=t₁ then 1 else 0) := by
                 apply Finset.sum_le_sum; intro t _
                 by_cases e : t=t₀
                 · subst t; simp [paid,miss]
                 · unfold paid; split <;> simp [p,e,rootOut]
               _ = 1 := by simp
        omega
      · have zero : opp (neighbors s (.inl r)) (C:Set _) (.inl r)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr; intro j m
          have eq : j=.inr u := Finset.mem_singleton.mp (sub m)
          obtain ⟨mem,_⟩ := (mem_opp ..).mp m
          subst j; exact h ((root r u).mp (Finset.mem_filter.mp mem).2)
        rw [zero,Finset.card_empty,Nat.zero_add]; exact bound _ (rootOut r)
theorem checked (cs : List ℕ) (pass : (satellites cs).all (fun i => J i==1 && D i==0 && L i==3 && B i==3)=true) :
    ∀s : Data cs,Valid s 0 → Good s := by
  intro s v
  have row (i : Index cs) : ((J i=1 ∧ D i=0) ∧ L i=3) ∧ B i=3 := by
    simpa only [Bool.and_eq_true,beq_iff_eq] using List.all_eq_true.mp pass i (mem_satellites i)
  exact visible_only s v (fun i => (row i).1.1.1) (fun i => (row i).1.1.2) (fun i => (row i).1.2) (fun i => (row i).2)
end RootSeen2092
end
end

section
open RootTickets2092 RootEqualCases2092 RootData2092
namespace RootTable12Census2092
set_option maxRecDepth 90000
set_option maxHeartbeats 55000000
def entries : List (List ℕ × ℕ) := [([0,0,0,0,4,4],0),([0,0,0,0,7],0),([0,0,0,0,8],0),([0,0,0,1,5],0),([0,0,0,1,6],0),([0,0,0,2,5],0),([0,0,0,2,6],0),([0,0,1,1,4],0),([0,0,1,2,4],0),([0,0,1,11],0),([0,0,2,2,4],0),([0,0,2,11],0),([0,0,3,4,4],0),([0,0,3,7],0),([0,0,3,8],0),([0,0,4,9],0),([0,0,4,13],0),([0,0,22],0),([0,1,3,5],0),([0,1,3,6],0),([0,2,3,5],0),([0,2,3,6],0),([1,1,1,1],0),([1,1,1,2],0),([1,1,2,2],0),([1,1,3,4],0),([1,1,9],0),([1,1,13],0),([1,2,2,2],0),([1,2,3,4],0),([1,2,9],0),([1,2,13],0),([1,3,11],0),([1,20],0),([2,2,2,2],0),([2,2,3,4],0),([2,2,9],0),([2,2,13],0),([2,3,11],0),([2,20],0),([3,3,4,4],0),([3,3,7],0),([3,3,8],0),([3,4,9],0),([3,4,13],0),([3,22],0),([4,4,10],0),([4,23],0),([7,10],0),([8,10],0),([9,9],0),([9,13],0),([13,13],0),([35],0)]
theorem equal : candidates 12=entries := by decide +kernel
theorem holds : (candidates 12).all entries.contains=true := by
  rw [equal]
  exact List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr hx)
end RootTable12Census2092

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable12P0Cases2092
def cs : List ℕ := [0,0,0,0,4,4]
def g0 : Cell := ⟨cs,0,[16,32,32,16,0,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[16,32,16,32,0,0]⟩
theorem cell1 : OrientedCell g1 := no_cell g1 [16] (by decide +kernel) obstruct0
def g2 : Cell := ⟨cs,0,[16,32,8,0,32,0]⟩
theorem cell2 : OrientedCell g2 := no_cell g2 [16] (by decide +kernel) obstruct0
def g3 : Cell := ⟨cs,0,[16,16,32,32,0,0]⟩
theorem cell3 : OrientedCell g3 := no_cell g3 [16] (by decide +kernel) obstruct0
def g4 : Cell := ⟨cs,0,[16,4,0,32,32,0]⟩
theorem cell4 : OrientedCell g4 := no_cell g4 [16] (by decide +kernel) obstruct0
def g5 : Cell := ⟨cs,0,[2,0,16,32,32,0]⟩
theorem obstruct1 : ext cs 0 [2,0,16] := from_short cs 0 [2,0,16] (.localRow ((satellites cs)[2]'(by decide +kernel)) true) (by decide +kernel)
theorem cell5 : OrientedCell g5 := no_cell g5 [2,0,16] (by decide +kernel) obstruct1
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,32,32,16,0,0],[16,32,16,32,0,0],[16,32,8,0,32,0],[16,16,32,32,0,0],[16,4,0,32,32,0],[2,0,16,32,32,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
end RootTable12P0Cases2092

namespace RootTable12P1Cases2092
def cs : List ℕ := [0,0,0,0,7]
def g0 : Cell := ⟨cs,0,[2,0,8,0,0]⟩
theorem obstruct0 : ext cs 0 [2,0,8] := from_linear cs 0 [2,0,8] (.modulo 3 [(8,2),(10,1)]) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2,0,8] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P1Cases2092

namespace RootTable12P2Cases2092
def cs : List ℕ := [0,0,0,0,8]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,-1),(5,-1),(7,-1),(8,-2),(9,2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P2Cases2092

namespace RootTable12P3Cases2092
def cs : List ℕ := [0,0,0,1,5]
def g0 : Cell := ⟨cs,0,[16,4,0,0,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[2,0,16,0,0]⟩
theorem obstruct1 : ext cs 0 [2,0,16] := from_short cs 0 [2,0,16] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem cell1 : OrientedCell g1 := no_cell g1 [2,0,16] (by decide +kernel) obstruct1
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,4,0,0,0],[2,0,16,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl
  · exact cell0
  · exact cell1
end RootTable12P3Cases2092

namespace RootTable12P4Cases2092
def cs : List ℕ := [0,0,0,1,6]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,-1),(5,-1),(7,-2),(8,-2),(9,2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P4Cases2092

namespace RootTable12P5Cases2092
def cs : List ℕ := [0,0,0,2,5]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,-1),(5,-1),(7,2),(9,-2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P5Cases2092

namespace RootTable12P6Cases2092
def cs : List ℕ := [0,0,0,2,6]
def g0 : Cell := ⟨cs,0,[16,4,0,0,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[2,0,16,0,0]⟩
theorem obstruct1 : ext cs 0 [2] := from_short cs 0 [2] (.localRow ((satellites cs)[3]'(by decide +kernel)) false) (by decide +kernel)
theorem cell1 : OrientedCell g1 := no_cell g1 [2] (by decide +kernel) obstruct1
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,4,0,0,0],[2,0,16,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl
  · exact cell0
  · exact cell1
end RootTable12P6Cases2092

namespace RootTable12P7Cases2092
def cs : List ℕ := [0,0,1,1,4]
def g0 : Cell := ⟨cs,0,[16,16,0,0,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,16,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P7Cases2092

namespace RootTable12P8Cases2092
def cs : List ℕ := [0,0,1,2,4]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,-1),(5,-2),(7,2),(8,-2),(9,-1),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P8Cases2092

namespace RootTable12P9Cases2092
def cs : List ℕ := [0,0,1,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨3,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P9Cases2092

namespace RootTable12P10Cases2092
def cs : List ℕ := [0,0,2,2,4]
def g0 : Cell := ⟨cs,0,[16,16,0,0,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,16,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P10Cases2092

namespace RootTable12P11Cases2092
def cs : List ℕ := [0,0,2,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨3,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P11Cases2092

namespace RootTable12Group02092
def entries : List (List ℕ × ℕ) := [([0,0,0,0,4,4],0),([0,0,0,0,7],0),([0,0,0,0,8],0),([0,0,0,1,5],0),([0,0,0,1,6],0),([0,0,0,2,5],0),([0,0,0,2,6],0),([0,0,1,1,4],0),([0,0,1,2,4],0),([0,0,1,11],0),([0,0,2,2,4],0),([0,0,2,11],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable12P0Cases2092.verified
  · exact RootTable12P1Cases2092.verified
  · exact RootTable12P2Cases2092.verified
  · exact RootTable12P3Cases2092.verified
  · exact RootTable12P4Cases2092.verified
  · exact RootTable12P5Cases2092.verified
  · exact RootTable12P6Cases2092.verified
  · exact RootTable12P7Cases2092.verified
  · exact RootTable12P8Cases2092.verified
  · exact RootTable12P9Cases2092.verified
  · exact RootTable12P10Cases2092.verified
  · exact RootTable12P11Cases2092.verified
end RootTable12Group02092

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable12P12Cases2092
def cs : List ℕ := [0,0,3,4,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P12Cases2092

namespace RootTable12P13Cases2092
def cs : List ℕ := [0,0,3,7]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P13Cases2092

namespace RootTable12P14Cases2092
def cs : List ℕ := [0,0,3,8]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P14Cases2092

namespace RootTable12P15Cases2092
def cs : List ℕ := [0,0,4,9]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[4]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P15Cases2092

namespace RootTable12P16Cases2092
def cs : List ℕ := [0,0,4,13]
def g0 : Cell := ⟨cs,0,[4,4,0,0]⟩
theorem obstruct0 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [4] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[4,4,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P16Cases2092

namespace RootTable12P17Cases2092
def cs : List ℕ := [0,0,22]
def g0 : Cell := ⟨cs,0,[2,0,0]⟩
theorem obstruct0 : ext cs 0 [2] := from_short cs 0 [2] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P17Cases2092

namespace RootTable12P18Cases2092
def cs : List ℕ := [0,1,3,5]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P18Cases2092

namespace RootTable12P19Cases2092
def cs : List ℕ := [0,1,3,6]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P19Cases2092

namespace RootTable12P20Cases2092
def cs : List ℕ := [0,2,3,5]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P20Cases2092

namespace RootTable12P21Cases2092
def cs : List ℕ := [0,2,3,6]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P21Cases2092

namespace RootTable12P22Cases2092
def cs : List ℕ := [1,1,1,1]
theorem verified : ProfileOK cs 0 := RootSeen2092.checked cs (by decide +kernel)
end RootTable12P22Cases2092

namespace RootTable12P23Cases2092
def cs : List ℕ := [1,1,1,2]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[3]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P23Cases2092

namespace RootTable12Group12092
def entries : List (List ℕ × ℕ) := [([0,0,3,4,4],0),([0,0,3,7],0),([0,0,3,8],0),([0,0,4,9],0),([0,0,4,13],0),([0,0,22],0),([0,1,3,5],0),([0,1,3,6],0),([0,2,3,5],0),([0,2,3,6],0),([1,1,1,1],0),([1,1,1,2],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable12P12Cases2092.verified
  · exact RootTable12P13Cases2092.verified
  · exact RootTable12P14Cases2092.verified
  · exact RootTable12P15Cases2092.verified
  · exact RootTable12P16Cases2092.verified
  · exact RootTable12P17Cases2092.verified
  · exact RootTable12P18Cases2092.verified
  · exact RootTable12P19Cases2092.verified
  · exact RootTable12P20Cases2092.verified
  · exact RootTable12P21Cases2092.verified
  · exact RootTable12P22Cases2092.verified
  · exact RootTable12P23Cases2092.verified
end RootTable12Group12092

namespace RootGround2092.E12P27G0
open RootAtlas2092 RootDynamic2092 RootDual2092 RootAffine2092 RootAffProof2092
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
def concrete : Problem := ⟨#[⟨[((0,1),true),((0,2),false)],1⟩,⟨[((0,2),true),((0,3),false)],1⟩,⟨[((1,1),true),((1,2),false)],1⟩,⟨[((1,2),true),((1,3),false)],1⟩,⟨[((2,1),true),((2,2),false)],1⟩,⟨[((2,2),true),((2,3),false)],1⟩,⟨[((3,1),true),((3,2),false)],1⟩,⟨[((3,2),true),((3,3),false)],1⟩,⟨[((4,1),true),((4,2),false)],1⟩,⟨[((5,1),true)],1⟩,⟨[((0,1),true),((0,2),true),((0,3),true),((2,1),true),((2,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)],3⟩,⟨[((0,1),false),((0,2),false),((0,3),false),((2,1),false),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((3,3),false)],6⟩,⟨[],0⟩,⟨[],0⟩,⟨[((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)],3⟩,⟨[((1,1),false),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((3,3),false)],6⟩,⟨[],0⟩,⟨[],0⟩,⟨[],0⟩,⟨[],0⟩,⟨[((4,1),true),((4,2),true)],2⟩,⟨[((4,1),false),((4,2),false)],0⟩,⟨[],0⟩,⟨[],0⟩,⟨[((4,1),true),((4,2),true)],2⟩,⟨[((4,1),false),((4,2),false)],0⟩,⟨[],0⟩,⟨[],0⟩,⟨[((4,1),true),((4,2),true)],2⟩,⟨[((4,1),false),((4,2),false)],0⟩,⟨[((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((1,3),true)],0⟩,⟨[((0,1),false),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((1,3),false)],6⟩],#[#[⟨[((5,1),true)],3⟩,⟨[((5,1),false),((3,1),true),((3,2),true)],3⟩,⟨[((5,1),true),((5,1),false),((0,1),true),((0,2),true),((0,3),true),((2,1),true),((2,2),true),((2,3),true),((3,3),true)],3⟩,⟨[((3,1),true),((3,2),true)],3⟩,⟨[],3⟩,⟨[],3⟩,⟨[],3⟩],#[⟨[((6,1),true),((2,1),true),((2,2),true)],3⟩,⟨[((6,1),false)],3⟩,⟨[((2,1),true),((2,2),true)],3⟩,⟨[((6,1),true),((6,1),false),((1,1),true),((1,2),true),((1,3),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)],3⟩,⟨[],3⟩,⟨[],3⟩,⟨[],3⟩],#[⟨[((7,1),true),((8,1),true),((9,1),true)],3⟩,⟨[((7,1),false),((8,1),false),((9,1),false)],3⟩,⟨[],3⟩,⟨[],3⟩,⟨[((7,1),true),((7,1),false)],3⟩,⟨[((8,1),true),((8,1),false)],3⟩,⟨[((9,1),true),((9,1),false)],3⟩],#[⟨[((7,1),true),((8,1),true),((9,1),true)],2⟩,⟨[((5,1),false),((6,1),false),((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((1,3),true),((3,1),true),((3,2),true),((3,3),true)],2⟩,⟨[((5,1),false)],3⟩,⟨[((6,1),false)],3⟩,⟨[((7,1),true)],3⟩,⟨[((8,1),true)],3⟩,⟨[((9,1),true)],3⟩],#[⟨[],2⟩,⟨[((5,1),false),((6,1),false),((7,1),false),((8,1),false),((9,1),false),((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((1,3),true),((3,1),true),((3,2),true),((3,3),true)],2⟩,⟨[((5,1),false)],3⟩,⟨[((6,1),false)],3⟩,⟨[((7,1),false)],3⟩,⟨[((8,1),false)],3⟩,⟨[((9,1),false)],3⟩]]⟩
def s0 : List Ref := [(.excess 4 0)]
theorem step0 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s0) : False := by
  exact dead concrete s0 [((.excess 4 0),1)] (by decide +kernel) x base ctx
def s1 : List Ref := [(.excess 1 0),(.excess 2 0),(.excess 4 1)]
theorem step1 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s1) : False := by
  exact dead concrete s1 [((.base 9),2),((.base 11),1),((.base 15),1),((.base 31),1),((.excess 1 0),2),((.excess 2 0),2),((.excess 4 1),2)] (by decide +kernel) x base ctx
def s2 : List Ref := [(.excess 2 1),(.excess 3 0)]
theorem step2 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s2) : False := by
  exact dead concrete s2 [((.excess 2 1),1),((.excess 3 0),1)] (by decide +kernel) x base ctx
def s3 : List Ref := [(.excess 2 2)]
theorem step3 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s3) : False := by
  exact dead concrete s3 [((.excess 2 2),1)] (by decide +kernel) x base ctx
def s4 : List Ref := [(.excess 2 3)]
theorem step4 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s4) : False := by
  exact dead concrete s4 [((.excess 2 3),1)] (by decide +kernel) x base ctx
def s5 : List Ref := [(.excess 2 4)]
theorem step5 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s5) : False := by
  exact dead concrete s5 [((.excess 2 4),1)] (by decide +kernel) x base ctx
def s6 : List Ref := [(.excess 2 5)]
theorem step6 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s6) : False := by
  exact dead concrete s6 [((.excess 2 5),1)] (by decide +kernel) x base ctx
def s7 : List Ref := [(.excess 2 6)]
theorem step7 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s7) : False := by
  exact dead concrete s7 [((.excess 2 6),1)] (by decide +kernel) x base ctx
def s8 : List Ref := [(.excess 1 0),(.excess 3 0),(.excess 4 1)]
theorem step8 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s8) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 2 (by decide)
  change j<7 at h
  interval_cases j
  · exact step1 x base contrary (inherit concrete x base s1 ((.excess 2 0)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 0) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 2 1)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 1) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 2 2)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 2) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 2 3)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 3) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 2 4)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 4) excessLoad))
  · exact step6 x base contrary (inherit concrete x base s6 ((.excess 2 5)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 5) excessLoad))
  · exact step7 x base contrary (inherit concrete x base s7 ((.excess 2 6)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 6) excessLoad))
def s9 : List Ref := [(.excess 4 2)]
theorem step9 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s9) : False := by
  exact dead concrete s9 [((.excess 4 2),1)] (by decide +kernel) x base ctx
def s10 : List Ref := [(.excess 4 3)]
theorem step10 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s10) : False := by
  exact dead concrete s10 [((.excess 4 3),1)] (by decide +kernel) x base ctx
def s11 : List Ref := [(.excess 4 4)]
theorem step11 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s11) : False := by
  exact dead concrete s11 [((.excess 4 4),1)] (by decide +kernel) x base ctx
def s12 : List Ref := [(.excess 4 5)]
theorem step12 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s12) : False := by
  exact dead concrete s12 [((.excess 4 5),1)] (by decide +kernel) x base ctx
def s13 : List Ref := [(.excess 4 6)]
theorem step13 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s13) : False := by
  exact dead concrete s13 [((.excess 4 6),1)] (by decide +kernel) x base ctx
def s14 : List Ref := [(.excess 1 0),(.excess 3 0)]
theorem step14 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s14) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 4 (by decide)
  change j<7 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 4 0)::s14) (by decide +kernel) (insert concrete x s14 ctx (.excess 4 0) excessLoad))
  · exact step8 x base contrary (inherit concrete x base s8 ((.excess 4 1)::s14) (by decide +kernel) (insert concrete x s14 ctx (.excess 4 1) excessLoad))
  · exact step9 x base contrary (inherit concrete x base s9 ((.excess 4 2)::s14) (by decide +kernel) (insert concrete x s14 ctx (.excess 4 2) excessLoad))
  · exact step10 x base contrary (inherit concrete x base s10 ((.excess 4 3)::s14) (by decide +kernel) (insert concrete x s14 ctx (.excess 4 3) excessLoad))
  · exact step11 x base contrary (inherit concrete x base s11 ((.excess 4 4)::s14) (by decide +kernel) (insert concrete x s14 ctx (.excess 4 4) excessLoad))
  · exact step12 x base contrary (inherit concrete x base s12 ((.excess 4 5)::s14) (by decide +kernel) (insert concrete x s14 ctx (.excess 4 5) excessLoad))
  · exact step13 x base contrary (inherit concrete x base s13 ((.excess 4 6)::s14) (by decide +kernel) (insert concrete x s14 ctx (.excess 4 6) excessLoad))
def s15 : List Ref := [(.excess 1 0),(.excess 3 1)]
theorem step15 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s15) : False := by
  exact dead concrete s15 [((.base 9),2),((.base 11),1),((.base 15),1),((.base 31),1),((.excess 1 0),2),((.excess 3 1),2)] (by decide +kernel) x base ctx
def s16 : List Ref := [(.excess 3 2)]
theorem step16 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s16) : False := by
  exact dead concrete s16 [((.excess 3 2),1)] (by decide +kernel) x base ctx
def s17 : List Ref := [(.excess 3 3)]
theorem step17 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s17) : False := by
  exact dead concrete s17 [((.excess 3 3),1)] (by decide +kernel) x base ctx
def s18 : List Ref := [(.excess 3 4)]
theorem step18 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s18) : False := by
  exact dead concrete s18 [((.excess 3 4),1)] (by decide +kernel) x base ctx
def s19 : List Ref := [(.excess 3 5)]
theorem step19 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s19) : False := by
  exact dead concrete s19 [((.excess 3 5),1)] (by decide +kernel) x base ctx
def s20 : List Ref := [(.excess 3 6)]
theorem step20 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s20) : False := by
  exact dead concrete s20 [((.excess 3 6),1)] (by decide +kernel) x base ctx
def s21 : List Ref := [(.excess 1 0)]
theorem step21 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s21) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 3 (by decide)
  change j<7 at h
  interval_cases j
  · exact step14 x base contrary (inherit concrete x base s14 ((.excess 3 0)::s21) (by decide +kernel) (insert concrete x s21 ctx (.excess 3 0) excessLoad))
  · exact step15 x base contrary (inherit concrete x base s15 ((.excess 3 1)::s21) (by decide +kernel) (insert concrete x s21 ctx (.excess 3 1) excessLoad))
  · exact step16 x base contrary (inherit concrete x base s16 ((.excess 3 2)::s21) (by decide +kernel) (insert concrete x s21 ctx (.excess 3 2) excessLoad))
  · exact step17 x base contrary (inherit concrete x base s17 ((.excess 3 3)::s21) (by decide +kernel) (insert concrete x s21 ctx (.excess 3 3) excessLoad))
  · exact step18 x base contrary (inherit concrete x base s18 ((.excess 3 4)::s21) (by decide +kernel) (insert concrete x s21 ctx (.excess 3 4) excessLoad))
  · exact step19 x base contrary (inherit concrete x base s19 ((.excess 3 5)::s21) (by decide +kernel) (insert concrete x s21 ctx (.excess 3 5) excessLoad))
  · exact step20 x base contrary (inherit concrete x base s20 ((.excess 3 6)::s21) (by decide +kernel) (insert concrete x s21 ctx (.excess 3 6) excessLoad))
def s22 : List Ref := [(.excess 1 1)]
theorem step22 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s22) : False := by
  exact dead concrete s22 [((.excess 1 1),1)] (by decide +kernel) x base ctx
def s23 : List Ref := [(.excess 1 2)]
theorem step23 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s23) : False := by
  exact dead concrete s23 [((.excess 1 2),1)] (by decide +kernel) x base ctx
def s24 : List Ref := [(.excess 0 0)]
theorem step24 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s24) : False := by
  exact dead concrete s24 [((.excess 0 0),1)] (by decide +kernel) x base ctx
def s25 : List Ref := [(.excess 0 1)]
theorem step25 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s25) : False := by
  exact dead concrete s25 [((.base 9),1),((.excess 0 1),1)] (by decide +kernel) x base ctx
def s26 : List Ref := [(.excess 0 2),(.bit (2,1) false)]
theorem step26 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s26) : False := by
  exact dead concrete s26 [((.base 4),4),((.base 5),2),((.base 6),1),((.base 7),2),((.base 11),1),((.base 31),2),((.excess 0 2),3),((.bit (2,1) false),6)] (by decide +kernel) x base ctx
def s27 : List Ref := [(.excess 0 2),(.excess 1 3),(.bit (2,1) true)]
theorem step27 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s27) : False := by
  exact dead concrete s27 [((.base 5),2),((.base 6),1),((.base 7),2),((.base 11),2),((.base 15),3),((.base 31),1),((.excess 0 2),3),((.excess 1 3),4),((.bit (2,1) true),2)] (by decide +kernel) x base ctx
def s28 : List Ref := [(.excess 0 2),(.excess 1 3)]
theorem step28 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s28) : False := by
  rcases bit_cases concrete x (2,1) with excessLoad|excessLoad
  · exact step26 x base contrary (inherit concrete x base s26 ((.bit (2,1) false)::s28) (by decide +kernel) (insert concrete x s28 ctx (.bit (2,1) false) excessLoad))
  · exact step27 x base contrary (inherit concrete x base s27 ((.bit (2,1) true)::s28) (by decide +kernel) (insert concrete x s28 ctx (.bit (2,1) true) excessLoad))
def s29 : List Ref := [(.excess 0 3)]
theorem step29 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s29) : False := by
  exact dead concrete s29 [((.excess 0 3),1)] (by decide +kernel) x base ctx
def s30 : List Ref := [(.excess 0 4)]
theorem step30 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s30) : False := by
  exact dead concrete s30 [((.excess 0 4),1)] (by decide +kernel) x base ctx
def s31 : List Ref := [(.excess 0 5)]
theorem step31 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s31) : False := by
  exact dead concrete s31 [((.excess 0 5),1)] (by decide +kernel) x base ctx
def s32 : List Ref := [(.excess 0 6)]
theorem step32 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s32) : False := by
  exact dead concrete s32 [((.excess 0 6),1)] (by decide +kernel) x base ctx
def s33 : List Ref := [(.excess 1 3)]
theorem step33 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s33) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<7 at h
  interval_cases j
  · exact step24 x base contrary (inherit concrete x base s24 ((.excess 0 0)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 0) excessLoad))
  · exact step25 x base contrary (inherit concrete x base s25 ((.excess 0 1)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 1) excessLoad))
  · exact step28 x base contrary (inherit concrete x base s28 ((.excess 0 2)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 2) excessLoad))
  · exact step29 x base contrary (inherit concrete x base s29 ((.excess 0 3)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 3) excessLoad))
  · exact step30 x base contrary (inherit concrete x base s30 ((.excess 0 4)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 4) excessLoad))
  · exact step31 x base contrary (inherit concrete x base s31 ((.excess 0 5)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 5) excessLoad))
  · exact step32 x base contrary (inherit concrete x base s32 ((.excess 0 6)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 6) excessLoad))
def s34 : List Ref := [(.excess 1 4)]
theorem step34 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s34) : False := by
  exact dead concrete s34 [((.excess 1 4),1)] (by decide +kernel) x base ctx
def s35 : List Ref := [(.excess 1 5)]
theorem step35 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s35) : False := by
  exact dead concrete s35 [((.excess 1 5),1)] (by decide +kernel) x base ctx
def s36 : List Ref := [(.excess 1 6)]
theorem step36 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s36) : False := by
  exact dead concrete s36 [((.excess 1 6),1)] (by decide +kernel) x base ctx
def s37 : List Ref := []
theorem step37 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s37) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 1 (by decide)
  change j<7 at h
  interval_cases j
  · exact step21 x base contrary (inherit concrete x base s21 ((.excess 1 0)::s37) (by decide +kernel) (insert concrete x s37 ctx (.excess 1 0) excessLoad))
  · exact step22 x base contrary (inherit concrete x base s22 ((.excess 1 1)::s37) (by decide +kernel) (insert concrete x s37 ctx (.excess 1 1) excessLoad))
  · exact step23 x base contrary (inherit concrete x base s23 ((.excess 1 2)::s37) (by decide +kernel) (insert concrete x s37 ctx (.excess 1 2) excessLoad))
  · exact step33 x base contrary (inherit concrete x base s33 ((.excess 1 3)::s37) (by decide +kernel) (insert concrete x s37 ctx (.excess 1 3) excessLoad))
  · exact step34 x base contrary (inherit concrete x base s34 ((.excess 1 4)::s37) (by decide +kernel) (insert concrete x s37 ctx (.excess 1 4) excessLoad))
  · exact step35 x base contrary (inherit concrete x base s35 ((.excess 1 5)::s37) (by decide +kernel) (insert concrete x s37 ctx (.excess 1 5) excessLoad))
  · exact step36 x base contrary (inherit concrete x base s36 ((.excess 1 6)::s37) (by decide +kernel) (insert concrete x s37 ctx (.excess 1 6) excessLoad))
theorem closed (x : Values) (base : Base concrete x) : ¬NoCut concrete x := fun no => step37 x base no (by simp [Assumed,s37])
def cell : Cell := ⟨[1,1,13],0,[0,0,0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3,4],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1)),(6,(.choice 4 1))],[(0,.never),(1,.never)],[0,1,2]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0)),(6,(.choice 4 0))],[(0,.never),(1,.never)],[0,1,3]⟩,⟨2,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,2,3]⟩,⟨3,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[1,2,3]⟩,⟨4,false,true,[(2,.never),(3,.never),(4,.never),(5,.always),(6,.always)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[4]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.always),(5,.never),(6,.never)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[4]⟩,⟨6,false,true,[(2,.never),(3,.never),(4,.always),(5,.never),(6,.never)],[(0,(.choice 4 1)),(1,(.choice 4 0))],[4]⟩],[(.leaf 0 0 3),(.leaf 1 1 3),(.leaf 2 2 3),(.leaf 3 3 3),(.leaf 4 4 2),(.switch 5 0),(.switch 6 1),(.switch 7 2),(.switch 8 3),(.switch 9 4)],#[0,0,0,0,0,1,0,0,0,0],#[3,3,3,3,2,1,1,1,1,1],#[⟨[0,2,3],3⟩,⟨[],0⟩,⟨[1,2,3],3⟩,⟨[],0⟩,⟨[],0⟩,⟨[4],2⟩,⟨[],0⟩,⟨[4],2⟩,⟨[],0⟩,⟨[4],2⟩,⟨[0,1],0⟩]⟩
def structureData : Shape := ⟨[⟨0,0,3⟩,⟨1,1,3⟩,⟨2,2,3⟩,⟨3,3,3⟩,⟨4,4,2⟩],[5,6,7,8,9]⟩
def colors : Array Policy := #[⟨4,#[0,0,0,3,0]⟩,⟨8,#[0,0,3,0,0]⟩,⟨112,#[0,0,0,0,3]⟩,⟨13,#[7,7,7,7,0]⟩,⟨125,#[7,7,7,7,3]⟩]
theorem eliminated : OrientedCell cell := by
  apply from_problem cell view structureData colors (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq : problem view structureData colors=concrete := by decide +kernel
  rw [eq]; exact closed
end RootGround2092.E12P27G0

namespace RootStatic2092.E12P28G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[1,2,2,2],0,[0,0,0,0]⟩
def cut : Box := ⟨8,#[0,0,0,0,1,1,1,0,0,0,1,1,1,0,0,0,3],#[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,2],#[2,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[(.bound 1 [(8,1)]),(.bound 1 [(8,1)]),(.bound 1 [(8,1)]),(.bound 1 [(8,1)]),(.bound 2 [(0,-1),(2,1),(4,1),(6,1),(8,1)]),(.bound 2 [(0,-1),(2,1),(4,1),(6,1),(8,1)]),(.bound 2 [(0,-1),(2,1),(4,1),(6,1),(8,1)]),(.bound 2 [(0,-1),(2,1),(4,1),(6,1),(8,1)]),(.bound 2 [(0,-1),(2,1),(4,1),(6,1),(8,1)]),(.bound 2 [(0,-1),(2,1),(4,1),(6,1),(8,1)]),.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E12P28G0

namespace RootGround2092.E12P34G0
open RootAtlas2092 RootDynamic2092 RootDual2092 RootAffine2092 RootAffProof2092
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
def concrete : Problem := ⟨#[⟨[((16,1),true),((16,2),false)],1⟩,⟨[((16,2),true),((16,3),false)],1⟩,⟨[((17,1),true),((17,2),false)],1⟩,⟨[((17,2),true),((17,3),false)],1⟩,⟨[((18,1),true),((18,2),false)],1⟩,⟨[((18,2),true),((18,3),false)],1⟩,⟨[((19,1),true),((19,2),false)],1⟩,⟨[((19,2),true),((19,3),false)],1⟩,⟨[((20,1),true)],1⟩,⟨[((0,1),true),((4,1),true),((5,1),true),((6,1),true),((10,1),true),((11,1),true),((12,1),true)],1⟩,⟨[((0,1),false),((4,1),false),((5,1),false),((6,1),false),((10,1),false),((11,1),false),((12,1),false)],6⟩,⟨[((16,1),true),((16,2),true),((16,3),true),((17,1),true),((17,2),true),((17,3),true),((18,1),true),((18,2),true),((18,3),true)],3⟩,⟨[((16,1),false),((16,2),false),((16,3),false),((17,1),false),((17,2),false),((17,3),false),((18,1),false),((18,2),false),((18,3),false)],6⟩,⟨[((1,1),true),((4,1),true),((7,1),true),((8,1),true),((10,1),true),((13,1),true),((14,1),true)],1⟩,⟨[((1,1),false),((4,1),false),((7,1),false),((8,1),false),((10,1),false),((13,1),false),((14,1),false)],6⟩,⟨[((16,1),true),((16,2),true),((16,3),true),((17,1),true),((17,2),true),((17,3),true),((19,1),true),((19,2),true),((19,3),true)],3⟩,⟨[((16,1),false),((16,2),false),((16,3),false),((17,1),false),((17,2),false),((17,3),false),((19,1),false),((19,2),false),((19,3),false)],6⟩,⟨[((2,1),true),((5,1),true),((7,1),true),((9,1),true),((11,1),true),((13,1),true),((15,1),true)],1⟩,⟨[((2,1),false),((5,1),false),((7,1),false),((9,1),false),((11,1),false),((13,1),false),((15,1),false)],6⟩,⟨[((16,1),true),((16,2),true),((16,3),true),((18,1),true),((18,2),true),((18,3),true),((19,1),true),((19,2),true),((19,3),true)],3⟩,⟨[((16,1),false),((16,2),false),((16,3),false),((18,1),false),((18,2),false),((18,3),false),((19,1),false),((19,2),false),((19,3),false)],6⟩,⟨[((3,1),true),((6,1),true),((8,1),true),((9,1),true),((12,1),true),((14,1),true),((15,1),true)],1⟩,⟨[((3,1),false),((6,1),false),((8,1),false),((9,1),false),((12,1),false),((14,1),false),((15,1),false)],6⟩,⟨[((17,1),true),((17,2),true),((17,3),true),((18,1),true),((18,2),true),((18,3),true),((19,1),true),((19,2),true),((19,3),true)],3⟩,⟨[((17,1),false),((17,2),false),((17,3),false),((18,1),false),((18,2),false),((18,3),false),((19,1),false),((19,2),false),((19,3),false)],6⟩,⟨[((0,1),true),((1,1),true),((2,1),true),((3,1),true)],0⟩,⟨[((0,1),false),((1,1),false),((2,1),false),((3,1),false)],4⟩],#[#[⟨[((21,1),true)],3⟩,⟨[((21,1),false)],3⟩,⟨[((16,1),true),((17,1),true)],3⟩,⟨[((21,1),true),((21,1),false),((1,1),true),((4,1),true),((7,1),true),((8,1),true),((10,1),true),((13,1),true),((14,1),true),((16,2),true),((16,3),true),((17,2),true),((17,3),true),((19,2),true),((19,3),true)],3⟩,⟨[((16,1),true),((19,1),true)],3⟩,⟨[((17,1),true),((19,1),true)],3⟩]]⟩
def s0 : List Ref := [(.bit (16,1) false)]
theorem step0 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s0) : False := by
  exact dead concrete s0 [((.base 0),6),((.base 1),3),((.base 11),1),((.base 15),1),((.base 19),1),((.base 24),2),((.bit (16,1) false),9)] (by decide +kernel) x base ctx
def s1 : List Ref := [(.excess 0 0)]
theorem step1 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s1) : False := by
  exact dead concrete s1 [((.excess 0 0),1)] (by decide +kernel) x base ctx
def s2 : List Ref := [(.excess 0 1)]
theorem step2 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s2) : False := by
  exact dead concrete s2 [((.excess 0 1),1)] (by decide +kernel) x base ctx
def s3 : List Ref := [(.excess 0 2)]
theorem step3 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s3) : False := by
  exact dead concrete s3 [((.excess 0 2),1)] (by decide +kernel) x base ctx
def s4 : List Ref := [(.bit (19,1) false)]
theorem step4 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s4) : False := by
  exact dead concrete s4 [((.base 6),6),((.base 7),3),((.base 12),2),((.base 15),1),((.base 19),1),((.base 23),1),((.bit (19,1) false),9)] (by decide +kernel) x base ctx
def s5 : List Ref := [(.excess 0 3),(.bit (16,1) true),(.bit (19,1) true)]
theorem step5 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s5) : False := by
  exact dead concrete s5 [((.base 2),6),((.base 3),3),((.base 11),1),((.base 14),9),((.base 16),8),((.base 20),2),((.base 23),1),((.excess 0 3),9),((.bit (16,1) true),9),((.bit (19,1) true),9)] (by decide +kernel) x base ctx
def s6 : List Ref := [(.excess 0 3),(.bit (16,1) true)]
theorem step6 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s6) : False := by
  rcases bit_cases concrete x (19,1) with excessLoad|excessLoad
  · exact step4 x base contrary (inherit concrete x base s4 ((.bit (19,1) false)::s6) (by decide +kernel) (insert concrete x s6 ctx (.bit (19,1) false) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.bit (19,1) true)::s6) (by decide +kernel) (insert concrete x s6 ctx (.bit (19,1) true) excessLoad))
def s7 : List Ref := [(.excess 0 4)]
theorem step7 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s7) : False := by
  exact dead concrete s7 [((.excess 0 4),1)] (by decide +kernel) x base ctx
def s8 : List Ref := [(.excess 0 5)]
theorem step8 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s8) : False := by
  exact dead concrete s8 [((.excess 0 5),1)] (by decide +kernel) x base ctx
def s9 : List Ref := [(.bit (16,1) true)]
theorem step9 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s9) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<6 at h
  interval_cases j
  · exact step1 x base contrary (inherit concrete x base s1 ((.excess 0 0)::s9) (by decide +kernel) (insert concrete x s9 ctx (.excess 0 0) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 0 1)::s9) (by decide +kernel) (insert concrete x s9 ctx (.excess 0 1) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 0 2)::s9) (by decide +kernel) (insert concrete x s9 ctx (.excess 0 2) excessLoad))
  · exact step6 x base contrary (inherit concrete x base s6 ((.excess 0 3)::s9) (by decide +kernel) (insert concrete x s9 ctx (.excess 0 3) excessLoad))
  · exact step7 x base contrary (inherit concrete x base s7 ((.excess 0 4)::s9) (by decide +kernel) (insert concrete x s9 ctx (.excess 0 4) excessLoad))
  · exact step8 x base contrary (inherit concrete x base s8 ((.excess 0 5)::s9) (by decide +kernel) (insert concrete x s9 ctx (.excess 0 5) excessLoad))
def s10 : List Ref := []
theorem step10 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s10) : False := by
  rcases bit_cases concrete x (16,1) with excessLoad|excessLoad
  · exact step0 x base contrary (inherit concrete x base s0 ((.bit (16,1) false)::s10) (by decide +kernel) (insert concrete x s10 ctx (.bit (16,1) false) excessLoad))
  · exact step9 x base contrary (inherit concrete x base s9 ((.bit (16,1) true)::s10) (by decide +kernel) (insert concrete x s10 ctx (.bit (16,1) true) excessLoad))
theorem closed (x : Values) (base : Base concrete x) : ¬NoCut concrete x := fun no => step10 x base no (by simp [Assumed,s10])
def cell : Cell := ⟨[2,2,2,2],0,[0,0,0,0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1))],[(0,.never),(1,.never)],[0,1,2,3,4,5,6,7,8,9]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0))],[(0,.never),(1,.never)],[0,1,2,3,10,11,12,13,14,15]⟩,⟨2,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,4,5,6,10,11,12,16,17,18]⟩,⟨3,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[1,4,7,8,10,13,14,16,17,19]⟩,⟨4,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[2,5,7,9,11,13,15,16,18,19]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[3,6,8,9,12,14,15,17,18,19]⟩],[(.leaf 0 0 1),(.leaf 1 1 1),(.leaf 2 2 1),(.leaf 3 3 1),(.leaf 4 4 1),(.leaf 5 5 1),(.leaf 6 6 1),(.leaf 7 7 1),(.leaf 8 8 1),(.leaf 9 9 1),(.leaf 10 10 1),(.leaf 11 11 1),(.leaf 12 12 1),(.leaf 13 13 1),(.leaf 14 14 1),(.leaf 15 15 1),(.leaf 16 16 3),(.leaf 17 17 3),(.leaf 18 18 3),(.leaf 19 19 3),(.switch 20 0),(.switch 21 1),(.switch 22 2),(.switch 23 3)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,1,1,1,1],#[⟨[0,4,5,6,10,11,12],1⟩,⟨[16,17,18],3⟩,⟨[1,4,7,8,10,13,14],1⟩,⟨[16,17,19],3⟩,⟨[2,5,7,9,11,13,15],1⟩,⟨[16,18,19],3⟩,⟨[3,6,8,9,12,14,15],1⟩,⟨[17,18,19],3⟩,⟨[0,1,2,3],0⟩]⟩
def structureData : Shape := ⟨[⟨0,0,1⟩,⟨1,1,1⟩,⟨2,2,1⟩,⟨3,3,1⟩,⟨4,4,1⟩,⟨5,5,1⟩,⟨6,6,1⟩,⟨7,7,1⟩,⟨8,8,1⟩,⟨9,9,1⟩,⟨10,10,1⟩,⟨11,11,1⟩,⟨12,12,1⟩,⟨13,13,1⟩,⟨14,14,1⟩,⟨15,15,1⟩,⟨16,16,3⟩,⟨17,17,3⟩,⟨18,18,3⟩,⟨19,19,3⟩],[20,21,22,23]⟩
def colors : Array Policy := #[⟨8,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1]⟩]
theorem eliminated : OrientedCell cell := by
  apply from_problem cell view structureData colors (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq : problem view structureData colors=concrete := by decide +kernel
  rw [eq]; exact closed
end RootGround2092.E12P34G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable12P24Cases2092
def cs : List ℕ := [1,1,2,2]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P24Cases2092

namespace RootTable12P25Cases2092
def cs : List ℕ := [1,1,3,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P25Cases2092

namespace RootTable12P26Cases2092
def cs : List ℕ := [1,1,9]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P26Cases2092

namespace RootTable12P27Cases2092
def cs : List ℕ := [1,1,13]
def g0 : Cell := ⟨cs,0,[0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootGround2092.E12P27G0.eliminated
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P27Cases2092

namespace RootTable12P28Cases2092
def cs : List ℕ := [1,2,2,2]
def g0 : Cell := ⟨cs,0,[0,0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E12P28G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P28Cases2092

namespace RootTable12P29Cases2092
def cs : List ℕ := [1,2,3,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P29Cases2092

namespace RootTable12P30Cases2092
def cs : List ℕ := [1,2,9]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P30Cases2092

namespace RootTable12P31Cases2092
def cs : List ℕ := [1,2,13]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(3,1),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P31Cases2092

namespace RootTable12P32Cases2092
def cs : List ℕ := [1,3,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P32Cases2092

namespace RootTable12P33Cases2092
def cs : List ℕ := [1,20]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,1),(1,-1),(2,-1),(3,1),(4,-1),(5,1),(6,-1),(7,1),(8,-1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P33Cases2092

namespace RootTable12P34Cases2092
def cs : List ℕ := [2,2,2,2]
def g0 : Cell := ⟨cs,0,[0,0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootGround2092.E12P34G0.eliminated
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P34Cases2092

namespace RootTable12P35Cases2092
def cs : List ℕ := [2,2,3,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P35Cases2092

namespace RootTable12Group22092
def entries : List (List ℕ × ℕ) := [([1,1,2,2],0),([1,1,3,4],0),([1,1,9],0),([1,1,13],0),([1,2,2,2],0),([1,2,3,4],0),([1,2,9],0),([1,2,13],0),([1,3,11],0),([1,20],0),([2,2,2,2],0),([2,2,3,4],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable12P24Cases2092.verified
  · exact RootTable12P25Cases2092.verified
  · exact RootTable12P26Cases2092.verified
  · exact RootTable12P27Cases2092.verified
  · exact RootTable12P28Cases2092.verified
  · exact RootTable12P29Cases2092.verified
  · exact RootTable12P30Cases2092.verified
  · exact RootTable12P31Cases2092.verified
  · exact RootTable12P32Cases2092.verified
  · exact RootTable12P33Cases2092.verified
  · exact RootTable12P34Cases2092.verified
  · exact RootTable12P35Cases2092.verified
end RootTable12Group22092

namespace RootStatic2092.E12P36G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[2,2,9],0,[0,0,0]⟩
def cut : Box := ⟨48,#[0,0,1,1,1,2,2],#[0,0,0,0,0,2,2],#[2,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[(.bound 1 [(8,1)]),(.bound 1 [(8,1)]),(.bound 1 [(1,1),(3,1),(5,-1)]),(.bound 1 [(3,-1),(5,1)]),(.bound 1 [(1,-1),(5,1)]),.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E12P36G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable12P36Cases2092
def cs : List ℕ := [2,2,9]
def g0 : Cell := ⟨cs,0,[0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E12P36G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P36Cases2092

namespace RootTable12P37Cases2092
def cs : List ℕ := [2,2,13]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 5 [(1,1),(3,1),(5,3),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P37Cases2092

namespace RootTable12P38Cases2092
def cs : List ℕ := [2,3,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P38Cases2092

namespace RootTable12P39Cases2092
def cs : List ℕ := [2,20]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(5,1),(7,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P39Cases2092

namespace RootTable12P40Cases2092
def cs : List ℕ := [3,3,4,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P40Cases2092

namespace RootTable12P41Cases2092
def cs : List ℕ := [3,3,7]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P41Cases2092

namespace RootTable12P42Cases2092
def cs : List ℕ := [3,3,8]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P42Cases2092

namespace RootTable12P43Cases2092
def cs : List ℕ := [3,4,9]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P43Cases2092

namespace RootTable12P44Cases2092
def cs : List ℕ := [3,4,13]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P44Cases2092

namespace RootTable12P45Cases2092
def cs : List ℕ := [3,22]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable12P45Cases2092

namespace RootTable12P46Cases2092
def cs : List ℕ := [4,4,10]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable12P46Cases2092

namespace RootTable12P47Cases2092
def cs : List ℕ := [4,23]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(5,1),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P47Cases2092

namespace RootTable12Group32092
def entries : List (List ℕ × ℕ) := [([2,2,9],0),([2,2,13],0),([2,3,11],0),([2,20],0),([3,3,4,4],0),([3,3,7],0),([3,3,8],0),([3,4,9],0),([3,4,13],0),([3,22],0),([4,4,10],0),([4,23],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable12P36Cases2092.verified
  · exact RootTable12P37Cases2092.verified
  · exact RootTable12P38Cases2092.verified
  · exact RootTable12P39Cases2092.verified
  · exact RootTable12P40Cases2092.verified
  · exact RootTable12P41Cases2092.verified
  · exact RootTable12P42Cases2092.verified
  · exact RootTable12P43Cases2092.verified
  · exact RootTable12P44Cases2092.verified
  · exact RootTable12P45Cases2092.verified
  · exact RootTable12P46Cases2092.verified
  · exact RootTable12P47Cases2092.verified
end RootTable12Group32092

namespace RootGround2092.E12P52G0
open RootAtlas2092 RootDynamic2092 RootDual2092 RootAffine2092 RootAffProof2092
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
def concrete : Problem := ⟨#[⟨[((0,1),true),((0,2),false)],1⟩,⟨[((1,1),true),((1,2),false)],1⟩,⟨[((2,1),true),((2,2),false)],1⟩,⟨[((3,1),true),((3,2),false)],1⟩,⟨[((4,1),true),((4,2),false)],1⟩,⟨[((5,1),true),((5,2),false)],1⟩,⟨[((6,1),true)],1⟩,⟨[],0⟩,⟨[],0⟩,⟨[((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)],2⟩,⟨[((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)],8⟩,⟨[],0⟩,⟨[],0⟩,⟨[((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((5,1),true),((5,2),true)],2⟩,⟨[((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((5,1),false),((5,2),false)],8⟩,⟨[],0⟩,⟨[],0⟩,⟨[((0,1),true),((0,2),true),((4,1),true),((4,2),true)],2⟩,⟨[((0,1),false),((0,2),false),((4,1),false),((4,2),false)],2⟩,⟨[],0⟩,⟨[],0⟩,⟨[((1,1),true),((1,2),true),((4,1),true),((4,2),true)],2⟩,⟨[((1,1),false),((1,2),false),((4,1),false),((4,2),false)],2⟩,⟨[],0⟩,⟨[],0⟩,⟨[((2,1),true),((2,2),true),((5,1),true),((5,2),true)],2⟩,⟨[((2,1),false),((2,2),false),((5,1),false),((5,2),false)],2⟩,⟨[],0⟩,⟨[],0⟩,⟨[((3,1),true),((3,2),true),((5,1),true),((5,2),true)],2⟩,⟨[((3,1),false),((3,2),false),((5,1),false),((5,2),false)],2⟩,⟨[],0⟩,⟨[],0⟩],#[#[⟨[((6,1),true),((8,1),true),((9,1),true)],3⟩,⟨[((6,1),false),((8,1),false),((9,1),false)],3⟩,⟨[((6,1),true),((6,1),false)],3⟩,⟨[((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true)],3⟩,⟨[((8,1),true),((8,1),false)],3⟩,⟨[((9,1),true),((9,1),false)],3⟩,⟨[((2,1),true),((2,2),true)],3⟩,⟨[((3,1),true),((3,2),true)],3⟩],#[⟨[((7,1),true),((10,1),true),((11,1),true)],2⟩,⟨[((6,1),false),((8,1),false),((9,1),false)],2⟩,⟨[((6,1),false),((2,1),true),((2,2),true),((3,1),true),((3,2),true)],3⟩,⟨[((7,1),true),((0,1),true),((0,2),true),((1,1),true),((1,2),true)],3⟩,⟨[((8,1),false)],3⟩,⟨[((9,1),false)],3⟩,⟨[((10,1),true)],3⟩,⟨[((11,1),true)],3⟩],#[⟨[],2⟩,⟨[((6,1),false),((7,1),false),((8,1),false),((9,1),false),((10,1),false),((11,1),false)],2⟩,⟨[((6,1),false)],3⟩,⟨[((7,1),false)],3⟩,⟨[((8,1),false)],3⟩,⟨[((9,1),false)],3⟩,⟨[((10,1),false)],3⟩,⟨[((11,1),false)],3⟩]]⟩
def s0 : List Ref := [(.excess 2 0)]
theorem step0 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s0) : False := by
  exact dead concrete s0 [((.excess 2 0),1)] (by decide +kernel) x base ctx
def s1 : List Ref := [(.excess 0 0),(.excess 1 0),(.excess 2 1)]
theorem step1 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s1) : False := by
  exact dead concrete s1 [((.excess 0 0),1),((.excess 1 0),1),((.excess 2 1),1)] (by decide +kernel) x base ctx
def s2 : List Ref := [(.excess 2 2)]
theorem step2 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s2) : False := by
  exact dead concrete s2 [((.excess 2 2),1)] (by decide +kernel) x base ctx
def s3 : List Ref := [(.excess 2 3)]
theorem step3 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s3) : False := by
  exact dead concrete s3 [((.excess 2 3),1)] (by decide +kernel) x base ctx
def s4 : List Ref := [(.excess 2 4)]
theorem step4 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s4) : False := by
  exact dead concrete s4 [((.excess 2 4),1)] (by decide +kernel) x base ctx
def s5 : List Ref := [(.excess 2 5)]
theorem step5 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s5) : False := by
  exact dead concrete s5 [((.excess 2 5),1)] (by decide +kernel) x base ctx
def s6 : List Ref := [(.excess 2 6)]
theorem step6 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s6) : False := by
  exact dead concrete s6 [((.excess 2 6),1)] (by decide +kernel) x base ctx
def s7 : List Ref := [(.excess 2 7)]
theorem step7 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s7) : False := by
  exact dead concrete s7 [((.excess 2 7),1)] (by decide +kernel) x base ctx
def s8 : List Ref := [(.excess 0 0),(.excess 1 0)]
theorem step8 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s8) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 2 (by decide)
  change j<8 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 2 0)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 0) excessLoad))
  · exact step1 x base contrary (inherit concrete x base s1 ((.excess 2 1)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 1) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 2 2)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 2) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 2 3)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 3) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 2 4)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 4) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 2 5)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 5) excessLoad))
  · exact step6 x base contrary (inherit concrete x base s6 ((.excess 2 6)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 6) excessLoad))
  · exact step7 x base contrary (inherit concrete x base s7 ((.excess 2 7)::s8) (by decide +kernel) (insert concrete x s8 ctx (.excess 2 7) excessLoad))
def s9 : List Ref := [(.excess 0 0),(.excess 1 1)]
theorem step9 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s9) : False := by
  exact dead concrete s9 [((.excess 0 0),1),((.excess 1 1),1)] (by decide +kernel) x base ctx
def s10 : List Ref := [(.excess 1 2)]
theorem step10 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s10) : False := by
  exact dead concrete s10 [((.base 6),1),((.base 10),1),((.base 17),1),((.excess 1 2),1)] (by decide +kernel) x base ctx
def s11 : List Ref := [(.excess 1 3)]
theorem step11 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s11) : False := by
  exact dead concrete s11 [((.base 14),1),((.base 29),1),((.excess 1 3),1)] (by decide +kernel) x base ctx
def s12 : List Ref := [(.excess 1 4)]
theorem step12 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s12) : False := by
  exact dead concrete s12 [((.excess 1 4),1)] (by decide +kernel) x base ctx
def s13 : List Ref := [(.excess 1 5)]
theorem step13 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s13) : False := by
  exact dead concrete s13 [((.excess 1 5),1)] (by decide +kernel) x base ctx
def s14 : List Ref := [(.excess 1 6)]
theorem step14 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s14) : False := by
  exact dead concrete s14 [((.excess 1 6),1)] (by decide +kernel) x base ctx
def s15 : List Ref := [(.excess 1 7)]
theorem step15 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s15) : False := by
  exact dead concrete s15 [((.excess 1 7),1)] (by decide +kernel) x base ctx
def s16 : List Ref := [(.excess 0 0)]
theorem step16 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s16) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 1 (by decide)
  change j<8 at h
  interval_cases j
  · exact step8 x base contrary (inherit concrete x base s8 ((.excess 1 0)::s16) (by decide +kernel) (insert concrete x s16 ctx (.excess 1 0) excessLoad))
  · exact step9 x base contrary (inherit concrete x base s9 ((.excess 1 1)::s16) (by decide +kernel) (insert concrete x s16 ctx (.excess 1 1) excessLoad))
  · exact step10 x base contrary (inherit concrete x base s10 ((.excess 1 2)::s16) (by decide +kernel) (insert concrete x s16 ctx (.excess 1 2) excessLoad))
  · exact step11 x base contrary (inherit concrete x base s11 ((.excess 1 3)::s16) (by decide +kernel) (insert concrete x s16 ctx (.excess 1 3) excessLoad))
  · exact step12 x base contrary (inherit concrete x base s12 ((.excess 1 4)::s16) (by decide +kernel) (insert concrete x s16 ctx (.excess 1 4) excessLoad))
  · exact step13 x base contrary (inherit concrete x base s13 ((.excess 1 5)::s16) (by decide +kernel) (insert concrete x s16 ctx (.excess 1 5) excessLoad))
  · exact step14 x base contrary (inherit concrete x base s14 ((.excess 1 6)::s16) (by decide +kernel) (insert concrete x s16 ctx (.excess 1 6) excessLoad))
  · exact step15 x base contrary (inherit concrete x base s15 ((.excess 1 7)::s16) (by decide +kernel) (insert concrete x s16 ctx (.excess 1 7) excessLoad))
def s17 : List Ref := [(.excess 0 1)]
theorem step17 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s17) : False := by
  exact dead concrete s17 [((.base 6),1),((.excess 0 1),1)] (by decide +kernel) x base ctx
def s18 : List Ref := [(.excess 0 2)]
theorem step18 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s18) : False := by
  exact dead concrete s18 [((.excess 0 2),1)] (by decide +kernel) x base ctx
def s19 : List Ref := [(.excess 0 3)]
theorem step19 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s19) : False := by
  exact dead concrete s19 [((.base 10),2),((.base 14),2),((.base 17),1),((.base 21),1),((.base 25),1),((.base 29),1),((.excess 0 3),3)] (by decide +kernel) x base ctx
def s20 : List Ref := [(.excess 0 4)]
theorem step20 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s20) : False := by
  exact dead concrete s20 [((.excess 0 4),1)] (by decide +kernel) x base ctx
def s21 : List Ref := [(.excess 0 5)]
theorem step21 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s21) : False := by
  exact dead concrete s21 [((.excess 0 5),1)] (by decide +kernel) x base ctx
def s22 : List Ref := [(.excess 0 6)]
theorem step22 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s22) : False := by
  exact dead concrete s22 [((.excess 0 6),1)] (by decide +kernel) x base ctx
def s23 : List Ref := [(.excess 0 7)]
theorem step23 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s23) : False := by
  exact dead concrete s23 [((.excess 0 7),1)] (by decide +kernel) x base ctx
def s24 : List Ref := []
theorem step24 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s24) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<8 at h
  interval_cases j
  · exact step16 x base contrary (inherit concrete x base s16 ((.excess 0 0)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 0 0) excessLoad))
  · exact step17 x base contrary (inherit concrete x base s17 ((.excess 0 1)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 0 1) excessLoad))
  · exact step18 x base contrary (inherit concrete x base s18 ((.excess 0 2)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 0 2) excessLoad))
  · exact step19 x base contrary (inherit concrete x base s19 ((.excess 0 3)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 0 3) excessLoad))
  · exact step20 x base contrary (inherit concrete x base s20 ((.excess 0 4)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 0 4) excessLoad))
  · exact step21 x base contrary (inherit concrete x base s21 ((.excess 0 5)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 0 5) excessLoad))
  · exact step22 x base contrary (inherit concrete x base s22 ((.excess 0 6)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 0 6) excessLoad))
  · exact step23 x base contrary (inherit concrete x base s23 ((.excess 0 7)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 0 7) excessLoad))
theorem closed (x : Values) (base : Base concrete x) : ¬NoCut concrete x := fun no => step24 x base no (by simp [Assumed,s24])
def cell : Cell := ⟨[13,13],0,[0,0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3,4,5],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1)),(6,(.choice 4 1)),(7,(.choice 5 1))],[(0,.never),(1,.never)],[]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0)),(6,(.choice 4 0)),(7,(.choice 5 0))],[(0,.never),(1,.never)],[]⟩,⟨2,false,true,[(2,.never),(3,.never),(4,.always),(5,.always),(6,.never),(7,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,1,2,3,4]⟩,⟨3,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.always),(7,.always)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[0,1,2,3,5]⟩,⟨4,false,true,[(2,.always),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[0,4]⟩,⟨5,false,true,[(2,.always),(3,.never),(4,.never),(5,.never),(6,.never),(7,.never)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[1,4]⟩,⟨6,false,true,[(2,.never),(3,.always),(4,.never),(5,.never),(6,.never),(7,.never)],[(0,(.choice 4 1)),(1,(.choice 4 0))],[2,5]⟩,⟨7,false,true,[(2,.never),(3,.always),(4,.never),(5,.never),(6,.never),(7,.never)],[(0,(.choice 5 1)),(1,(.choice 5 0))],[3,5]⟩],[(.leaf 0 0 2),(.leaf 1 1 2),(.leaf 2 2 2),(.leaf 3 3 2),(.leaf 4 4 2),(.leaf 5 5 2),(.switch 6 0),(.switch 7 1),(.switch 8 2),(.switch 9 3),(.switch 10 4),(.switch 11 5)],#[0,0,0,0,0,0,1,0,0,0,0,0],#[2,2,2,2,2,2,1,1,1,1,1,1],#[⟨[],0⟩,⟨[0,1,2,3,4],2⟩,⟨[],0⟩,⟨[0,1,2,3,5],2⟩,⟨[],0⟩,⟨[0,4],2⟩,⟨[],0⟩,⟨[1,4],2⟩,⟨[],0⟩,⟨[2,5],2⟩,⟨[],0⟩,⟨[3,5],2⟩,⟨[],0⟩]⟩
def structureData : Shape := ⟨[⟨0,0,2⟩,⟨1,1,2⟩,⟨2,2,2⟩,⟨3,3,2⟩,⟨4,4,2⟩,⟨5,5,2⟩],[6,7,8,9,10,11]⟩
def colors : Array Policy := #[⟨52,#[3,3,3,3,3,0]⟩,⟨53,#[3,3,0,0,3,0]⟩,⟨253,#[3,3,3,3,3,3]⟩]
theorem eliminated : OrientedCell cell := by
  apply from_problem cell view structureData colors (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq : problem view structureData colors=concrete := by decide +kernel
  rw [eq]; exact closed
end RootGround2092.E12P52G0

namespace RootGround2092.E12P53G0
open RootAtlas2092 RootDynamic2092 RootDual2092 RootAffine2092 RootAffProof2092
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
def concrete : Problem := ⟨#[⟨[((0,1),true),((0,2),false)],1⟩,⟨[((0,2),true),((0,3),false)],1⟩,⟨[((0,3),true),((0,4),false)],1⟩,⟨[((1,1),true),((1,2),false)],1⟩,⟨[((1,2),true),((1,3),false)],1⟩,⟨[((1,3),true),((1,4),false)],1⟩,⟨[((2,1),true),((2,2),false)],1⟩,⟨[((2,2),true),((2,3),false)],1⟩,⟨[((2,3),true),((2,4),false)],1⟩,⟨[((3,1),true)],1⟩,⟨[],0⟩,⟨[],0⟩,⟨[((0,1),true),((0,2),true),((0,3),true),((0,4),true),((1,1),true),((1,2),true),((1,3),true),((1,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true)],6⟩,⟨[((0,1),false),((0,2),false),((0,3),false),((0,4),false),((1,1),false),((1,2),false),((1,3),false),((1,4),false),((2,1),false),((2,2),false),((2,3),false),((2,4),false)],6⟩,⟨[],0⟩,⟨[],0⟩,⟨[((0,1),true),((0,2),true),((0,3),true),((0,4),true),((1,1),true),((1,2),true),((1,3),true),((1,4),true)],4⟩,⟨[((0,1),false),((0,2),false),((0,3),false),((0,4),false),((1,1),false),((1,2),false),((1,3),false),((1,4),false)],4⟩,⟨[],0⟩,⟨[],0⟩,⟨[((0,1),true),((0,2),true),((0,3),true),((0,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true)],4⟩,⟨[((0,1),false),((0,2),false),((0,3),false),((0,4),false),((2,1),false),((2,2),false),((2,3),false),((2,4),false)],4⟩,⟨[],0⟩,⟨[],0⟩,⟨[((1,1),true),((1,2),true),((1,3),true),((1,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true)],4⟩,⟨[((1,1),false),((1,2),false),((1,3),false),((1,4),false),((2,1),false),((2,2),false),((2,3),false),((2,4),false)],4⟩,⟨[],0⟩,⟨[],0⟩],#[#[⟨[],2⟩,⟨[((3,1),false),((4,1),false),((5,1),false),((6,1),false)],2⟩,⟨[((3,1),false)],3⟩,⟨[((4,1),false)],3⟩,⟨[((5,1),false)],3⟩,⟨[((6,1),false)],3⟩],#[⟨[((4,1),true),((5,1),true)],2⟩,⟨[((3,1),false),((6,1),false)],2⟩,⟨[((3,1),false),((0,1),true),((0,2),true)],3⟩,⟨[((4,1),true),((0,3),true),((0,4),true),((1,1),true),((1,2),true),((1,3),true),((1,4),true)],3⟩,⟨[((5,1),true),((0,3),true),((0,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true)],3⟩,⟨[((6,1),false)],3⟩],#[⟨[((4,1),true),((6,1),true)],2⟩,⟨[((3,1),false),((5,1),false)],2⟩,⟨[((3,1),false),((1,1),true),((1,2),true)],3⟩,⟨[((4,1),true),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((1,3),true),((1,4),true)],3⟩,⟨[((5,1),false)],3⟩,⟨[((6,1),true),((1,3),true),((1,4),true),((2,1),true),((2,2),true),((2,3),true),((2,4),true)],3⟩],#[⟨[((5,1),true),((6,1),true)],2⟩,⟨[((3,1),false),((4,1),false)],2⟩,⟨[((3,1),false),((2,1),true),((2,2),true)],3⟩,⟨[((4,1),false)],3⟩,⟨[((5,1),true),((0,1),true),((0,2),true),((0,3),true),((0,4),true),((2,3),true),((2,4),true)],3⟩,⟨[((6,1),true),((1,1),true),((1,2),true),((1,3),true),((1,4),true),((2,3),true),((2,4),true)],3⟩]]⟩
def s0 : List Ref := [(.excess 0 0)]
theorem step0 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s0) : False := by
  exact dead concrete s0 [((.excess 0 0),1)] (by decide +kernel) x base ctx
def s1 : List Ref := [(.excess 0 1),(.excess 1 0)]
theorem step1 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s1) : False := by
  exact dead concrete s1 [((.base 9),1),((.excess 0 1),1),((.excess 1 0),1)] (by decide +kernel) x base ctx
def s2 : List Ref := [(.excess 0 2)]
theorem step2 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s2) : False := by
  exact dead concrete s2 [((.excess 0 2),1)] (by decide +kernel) x base ctx
def s3 : List Ref := [(.excess 0 3)]
theorem step3 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s3) : False := by
  exact dead concrete s3 [((.excess 0 3),1)] (by decide +kernel) x base ctx
def s4 : List Ref := [(.excess 0 4)]
theorem step4 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s4) : False := by
  exact dead concrete s4 [((.excess 0 4),1)] (by decide +kernel) x base ctx
def s5 : List Ref := [(.excess 0 5)]
theorem step5 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s5) : False := by
  exact dead concrete s5 [((.excess 0 5),1)] (by decide +kernel) x base ctx
def s6 : List Ref := [(.excess 1 0)]
theorem step6 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s6) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<6 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 0 0)::s6) (by decide +kernel) (insert concrete x s6 ctx (.excess 0 0) excessLoad))
  · exact step1 x base contrary (inherit concrete x base s1 ((.excess 0 1)::s6) (by decide +kernel) (insert concrete x s6 ctx (.excess 0 1) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 0 2)::s6) (by decide +kernel) (insert concrete x s6 ctx (.excess 0 2) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 0 3)::s6) (by decide +kernel) (insert concrete x s6 ctx (.excess 0 3) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 0 4)::s6) (by decide +kernel) (insert concrete x s6 ctx (.excess 0 4) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 0 5)::s6) (by decide +kernel) (insert concrete x s6 ctx (.excess 0 5) excessLoad))
def s7 : List Ref := [(.excess 1 1)]
theorem step7 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s7) : False := by
  exact dead concrete s7 [((.base 9),1),((.excess 1 1),1)] (by decide +kernel) x base ctx
def s8 : List Ref := [(.excess 1 2)]
theorem step8 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s8) : False := by
  exact dead concrete s8 [((.base 9),1),((.excess 1 2),1)] (by decide +kernel) x base ctx
def s9 : List Ref := [(.excess 0 1),(.excess 3 0)]
theorem step9 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s9) : False := by
  exact dead concrete s9 [((.base 9),1),((.excess 0 1),1),((.excess 3 0),1)] (by decide +kernel) x base ctx
def s10 : List Ref := [(.excess 3 0)]
theorem step10 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s10) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<6 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 0 0)::s10) (by decide +kernel) (insert concrete x s10 ctx (.excess 0 0) excessLoad))
  · exact step9 x base contrary (inherit concrete x base s9 ((.excess 0 1)::s10) (by decide +kernel) (insert concrete x s10 ctx (.excess 0 1) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 0 2)::s10) (by decide +kernel) (insert concrete x s10 ctx (.excess 0 2) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 0 3)::s10) (by decide +kernel) (insert concrete x s10 ctx (.excess 0 3) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 0 4)::s10) (by decide +kernel) (insert concrete x s10 ctx (.excess 0 4) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 0 5)::s10) (by decide +kernel) (insert concrete x s10 ctx (.excess 0 5) excessLoad))
def s11 : List Ref := [(.excess 3 1)]
theorem step11 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s11) : False := by
  exact dead concrete s11 [((.base 9),1),((.excess 3 1),1)] (by decide +kernel) x base ctx
def s12 : List Ref := [(.excess 3 2)]
theorem step12 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s12) : False := by
  exact dead concrete s12 [((.base 9),1),((.excess 3 2),1)] (by decide +kernel) x base ctx
def s13 : List Ref := [(.excess 3 3)]
theorem step13 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s13) : False := by
  exact dead concrete s13 [((.excess 3 3),1)] (by decide +kernel) x base ctx
def s14 : List Ref := [(.bit (0,1) false)]
theorem step14 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s14) : False := by
  exact dead concrete s14 [((.base 0),6),((.base 1),4),((.base 2),2),((.base 16),1),((.base 20),1),((.base 25),1),((.bit (0,1) false),8)] (by decide +kernel) x base ctx
def s15 : List Ref := [(.bit (2,2) false)]
theorem step15 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s15) : False := by
  exact dead concrete s15 [((.base 7),4),((.base 8),2),((.base 17),1),((.base 20),1),((.base 24),1),((.bit (2,2) false),6)] (by decide +kernel) x base ctx
def s16 : List Ref := [(.excess 0 1),(.excess 1 3),(.excess 3 4),(.bit (0,1) true),(.bit (2,2) true)]
theorem step16 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s16) : False := by
  exact dead concrete s16 [((.base 1),2),((.base 2),1),((.base 6),3),((.base 9),3),((.base 13),1),((.base 17),2),((.base 21),2),((.excess 0 1),3),((.excess 1 3),3),((.excess 3 4),3),((.bit (0,1) true),2),((.bit (2,2) true),6)] (by decide +kernel) x base ctx
def s17 : List Ref := [(.excess 0 1),(.excess 1 3),(.excess 3 4),(.bit (0,1) true)]
theorem step17 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s17) : False := by
  rcases bit_cases concrete x (2,2) with excessLoad|excessLoad
  · exact step15 x base contrary (inherit concrete x base s15 ((.bit (2,2) false)::s17) (by decide +kernel) (insert concrete x s17 ctx (.bit (2,2) false) excessLoad))
  · exact step16 x base contrary (inherit concrete x base s16 ((.bit (2,2) true)::s17) (by decide +kernel) (insert concrete x s17 ctx (.bit (2,2) true) excessLoad))
def s18 : List Ref := [(.excess 0 1),(.excess 1 3),(.excess 3 4)]
theorem step18 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s18) : False := by
  rcases bit_cases concrete x (0,1) with excessLoad|excessLoad
  · exact step14 x base contrary (inherit concrete x base s14 ((.bit (0,1) false)::s18) (by decide +kernel) (insert concrete x s18 ctx (.bit (0,1) false) excessLoad))
  · exact step17 x base contrary (inherit concrete x base s17 ((.bit (0,1) true)::s18) (by decide +kernel) (insert concrete x s18 ctx (.bit (0,1) true) excessLoad))
def s19 : List Ref := [(.excess 1 3),(.excess 3 4)]
theorem step19 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s19) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<6 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 0 0)::s19) (by decide +kernel) (insert concrete x s19 ctx (.excess 0 0) excessLoad))
  · exact step18 x base contrary (inherit concrete x base s18 ((.excess 0 1)::s19) (by decide +kernel) (insert concrete x s19 ctx (.excess 0 1) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 0 2)::s19) (by decide +kernel) (insert concrete x s19 ctx (.excess 0 2) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 0 3)::s19) (by decide +kernel) (insert concrete x s19 ctx (.excess 0 3) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 0 4)::s19) (by decide +kernel) (insert concrete x s19 ctx (.excess 0 4) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 0 5)::s19) (by decide +kernel) (insert concrete x s19 ctx (.excess 0 5) excessLoad))
def s20 : List Ref := [(.excess 0 1),(.excess 1 3),(.excess 3 5),(.bit (0,1) true),(.bit (2,2) true)]
theorem step20 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s20) : False := by
  exact dead concrete s20 [((.base 1),4),((.base 2),2),((.base 6),6),((.base 9),6),((.base 17),5),((.base 20),1),((.base 25),7),((.excess 0 1),6),((.excess 1 3),6),((.excess 3 5),6),((.bit (0,1) true),4),((.bit (2,2) true),12)] (by decide +kernel) x base ctx
def s21 : List Ref := [(.excess 0 1),(.excess 1 3),(.excess 3 5),(.bit (0,1) true)]
theorem step21 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s21) : False := by
  rcases bit_cases concrete x (2,2) with excessLoad|excessLoad
  · exact step15 x base contrary (inherit concrete x base s15 ((.bit (2,2) false)::s21) (by decide +kernel) (insert concrete x s21 ctx (.bit (2,2) false) excessLoad))
  · exact step20 x base contrary (inherit concrete x base s20 ((.bit (2,2) true)::s21) (by decide +kernel) (insert concrete x s21 ctx (.bit (2,2) true) excessLoad))
def s22 : List Ref := [(.excess 0 1),(.excess 1 3),(.excess 3 5)]
theorem step22 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s22) : False := by
  rcases bit_cases concrete x (0,1) with excessLoad|excessLoad
  · exact step14 x base contrary (inherit concrete x base s14 ((.bit (0,1) false)::s22) (by decide +kernel) (insert concrete x s22 ctx (.bit (0,1) false) excessLoad))
  · exact step21 x base contrary (inherit concrete x base s21 ((.bit (0,1) true)::s22) (by decide +kernel) (insert concrete x s22 ctx (.bit (0,1) true) excessLoad))
def s23 : List Ref := [(.excess 1 3),(.excess 3 5)]
theorem step23 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s23) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<6 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 0 0)::s23) (by decide +kernel) (insert concrete x s23 ctx (.excess 0 0) excessLoad))
  · exact step22 x base contrary (inherit concrete x base s22 ((.excess 0 1)::s23) (by decide +kernel) (insert concrete x s23 ctx (.excess 0 1) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 0 2)::s23) (by decide +kernel) (insert concrete x s23 ctx (.excess 0 2) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 0 3)::s23) (by decide +kernel) (insert concrete x s23 ctx (.excess 0 3) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 0 4)::s23) (by decide +kernel) (insert concrete x s23 ctx (.excess 0 4) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 0 5)::s23) (by decide +kernel) (insert concrete x s23 ctx (.excess 0 5) excessLoad))
def s24 : List Ref := [(.excess 1 3)]
theorem step24 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s24) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 3 (by decide)
  change j<6 at h
  interval_cases j
  · exact step10 x base contrary (inherit concrete x base s10 ((.excess 3 0)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 3 0) excessLoad))
  · exact step11 x base contrary (inherit concrete x base s11 ((.excess 3 1)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 3 1) excessLoad))
  · exact step12 x base contrary (inherit concrete x base s12 ((.excess 3 2)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 3 2) excessLoad))
  · exact step13 x base contrary (inherit concrete x base s13 ((.excess 3 3)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 3 3) excessLoad))
  · exact step19 x base contrary (inherit concrete x base s19 ((.excess 3 4)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 3 4) excessLoad))
  · exact step23 x base contrary (inherit concrete x base s23 ((.excess 3 5)::s24) (by decide +kernel) (insert concrete x s24 ctx (.excess 3 5) excessLoad))
def s25 : List Ref := [(.excess 0 1),(.excess 2 0)]
theorem step25 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s25) : False := by
  exact dead concrete s25 [((.base 9),1),((.excess 0 1),1),((.excess 2 0),1)] (by decide +kernel) x base ctx
def s26 : List Ref := [(.excess 2 0)]
theorem step26 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s26) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<6 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 0 0)::s26) (by decide +kernel) (insert concrete x s26 ctx (.excess 0 0) excessLoad))
  · exact step25 x base contrary (inherit concrete x base s25 ((.excess 0 1)::s26) (by decide +kernel) (insert concrete x s26 ctx (.excess 0 1) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 0 2)::s26) (by decide +kernel) (insert concrete x s26 ctx (.excess 0 2) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 0 3)::s26) (by decide +kernel) (insert concrete x s26 ctx (.excess 0 3) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 0 4)::s26) (by decide +kernel) (insert concrete x s26 ctx (.excess 0 4) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 0 5)::s26) (by decide +kernel) (insert concrete x s26 ctx (.excess 0 5) excessLoad))
def s27 : List Ref := [(.excess 2 1)]
theorem step27 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s27) : False := by
  exact dead concrete s27 [((.base 9),1),((.excess 2 1),1)] (by decide +kernel) x base ctx
def s28 : List Ref := [(.excess 2 2)]
theorem step28 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s28) : False := by
  exact dead concrete s28 [((.base 9),1),((.excess 2 2),1)] (by decide +kernel) x base ctx
def s29 : List Ref := [(.bit (1,2) false)]
theorem step29 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s29) : False := by
  exact dead concrete s29 [((.base 4),4),((.base 5),2),((.base 16),1),((.base 21),1),((.base 24),1),((.bit (1,2) false),6)] (by decide +kernel) x base ctx
def s30 : List Ref := [(.excess 0 1),(.excess 1 4),(.excess 2 3),(.bit (0,1) true),(.bit (1,2) true)]
theorem step30 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s30) : False := by
  exact dead concrete s30 [((.base 1),2),((.base 2),1),((.base 3),3),((.base 9),3),((.base 13),1),((.base 17),2),((.base 21),2),((.excess 0 1),3),((.excess 1 4),3),((.excess 2 3),3),((.bit (0,1) true),2),((.bit (1,2) true),6)] (by decide +kernel) x base ctx
def s31 : List Ref := [(.excess 0 1),(.excess 1 4),(.excess 2 3),(.bit (0,1) true)]
theorem step31 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s31) : False := by
  rcases bit_cases concrete x (1,2) with excessLoad|excessLoad
  · exact step29 x base contrary (inherit concrete x base s29 ((.bit (1,2) false)::s31) (by decide +kernel) (insert concrete x s31 ctx (.bit (1,2) false) excessLoad))
  · exact step30 x base contrary (inherit concrete x base s30 ((.bit (1,2) true)::s31) (by decide +kernel) (insert concrete x s31 ctx (.bit (1,2) true) excessLoad))
def s32 : List Ref := [(.excess 0 1),(.excess 1 4),(.excess 2 3)]
theorem step32 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s32) : False := by
  rcases bit_cases concrete x (0,1) with excessLoad|excessLoad
  · exact step14 x base contrary (inherit concrete x base s14 ((.bit (0,1) false)::s32) (by decide +kernel) (insert concrete x s32 ctx (.bit (0,1) false) excessLoad))
  · exact step31 x base contrary (inherit concrete x base s31 ((.bit (0,1) true)::s32) (by decide +kernel) (insert concrete x s32 ctx (.bit (0,1) true) excessLoad))
def s33 : List Ref := [(.excess 1 4),(.excess 2 3)]
theorem step33 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s33) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<6 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 0 0)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 0) excessLoad))
  · exact step32 x base contrary (inherit concrete x base s32 ((.excess 0 1)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 1) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 0 2)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 2) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 0 3)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 3) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 0 4)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 4) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 0 5)::s33) (by decide +kernel) (insert concrete x s33 ctx (.excess 0 5) excessLoad))
def s34 : List Ref := [(.excess 2 4)]
theorem step34 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s34) : False := by
  exact dead concrete s34 [((.excess 2 4),1)] (by decide +kernel) x base ctx
def s35 : List Ref := [(.bit (1,1) false)]
theorem step35 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s35) : False := by
  exact dead concrete s35 [((.base 3),6),((.base 4),4),((.base 5),2),((.base 16),1),((.base 21),1),((.base 24),1),((.bit (1,1) false),8)] (by decide +kernel) x base ctx
def s36 : List Ref := [(.bit (2,1) false)]
theorem step36 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s36) : False := by
  exact dead concrete s36 [((.base 6),6),((.base 7),4),((.base 8),2),((.base 17),1),((.base 20),1),((.base 24),1),((.bit (2,1) false),8)] (by decide +kernel) x base ctx
def s37 : List Ref := [(.excess 0 1),(.excess 2 5),(.excess 3 4),(.bit (1,1) true),(.bit (2,1) true),(.bit (2,2) true)]
theorem step37 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s37) : False := by
  exact dead concrete s37 [((.base 4),4),((.base 5),2),((.base 9),6),((.base 16),1),((.base 21),7),((.base 25),5),((.excess 0 1),6),((.excess 2 5),6),((.excess 3 4),6),((.bit (2,2) true),6),((.bit (1,1) true),4),((.bit (2,1) true),6)] (by decide +kernel) x base ctx
def s38 : List Ref := [(.excess 0 1),(.excess 2 5),(.excess 3 4),(.bit (1,1) true),(.bit (2,1) true)]
theorem step38 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s38) : False := by
  rcases bit_cases concrete x (2,2) with excessLoad|excessLoad
  · exact step15 x base contrary (inherit concrete x base s15 ((.bit (2,2) false)::s38) (by decide +kernel) (insert concrete x s38 ctx (.bit (2,2) false) excessLoad))
  · exact step37 x base contrary (inherit concrete x base s37 ((.bit (2,2) true)::s38) (by decide +kernel) (insert concrete x s38 ctx (.bit (2,2) true) excessLoad))
def s39 : List Ref := [(.excess 0 1),(.excess 2 5),(.excess 3 4),(.bit (1,1) true)]
theorem step39 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s39) : False := by
  rcases bit_cases concrete x (2,1) with excessLoad|excessLoad
  · exact step36 x base contrary (inherit concrete x base s36 ((.bit (2,1) false)::s39) (by decide +kernel) (insert concrete x s39 ctx (.bit (2,1) false) excessLoad))
  · exact step38 x base contrary (inherit concrete x base s38 ((.bit (2,1) true)::s39) (by decide +kernel) (insert concrete x s39 ctx (.bit (2,1) true) excessLoad))
def s40 : List Ref := [(.bit (0,2) false)]
theorem step40 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s40) : False := by
  exact dead concrete s40 [((.base 1),4),((.base 2),2),((.base 16),1),((.base 20),1),((.base 25),1),((.bit (0,2) false),6)] (by decide +kernel) x base ctx
def s41 : List Ref := [(.excess 0 1),(.excess 1 4),(.excess 3 5),(.bit (0,1) true),(.bit (0,2) true),(.bit (2,1) true)]
theorem step41 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s41) : False := by
  exact dead concrete s41 [((.base 7),2),((.base 8),1),((.base 9),3),((.base 13),1),((.base 21),2),((.base 25),2),((.excess 0 1),3),((.excess 1 4),3),((.excess 3 5),3),((.bit (0,1) true),3),((.bit (2,1) true),2),((.bit (0,2) true),3)] (by decide +kernel) x base ctx
def s42 : List Ref := [(.excess 0 1),(.excess 1 4),(.excess 3 5),(.bit (0,1) true),(.bit (2,1) true)]
theorem step42 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s42) : False := by
  rcases bit_cases concrete x (0,2) with excessLoad|excessLoad
  · exact step40 x base contrary (inherit concrete x base s40 ((.bit (0,2) false)::s42) (by decide +kernel) (insert concrete x s42 ctx (.bit (0,2) false) excessLoad))
  · exact step41 x base contrary (inherit concrete x base s41 ((.bit (0,2) true)::s42) (by decide +kernel) (insert concrete x s42 ctx (.bit (0,2) true) excessLoad))
def s43 : List Ref := [(.excess 0 1),(.excess 1 4),(.excess 3 5),(.bit (0,1) true)]
theorem step43 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s43) : False := by
  rcases bit_cases concrete x (2,1) with excessLoad|excessLoad
  · exact step36 x base contrary (inherit concrete x base s36 ((.bit (2,1) false)::s43) (by decide +kernel) (insert concrete x s43 ctx (.bit (2,1) false) excessLoad))
  · exact step42 x base contrary (inherit concrete x base s42 ((.bit (2,1) true)::s43) (by decide +kernel) (insert concrete x s43 ctx (.bit (2,1) true) excessLoad))
def s44 : List Ref := [(.excess 0 1),(.excess 1 4),(.excess 2 5),(.bit (0,1) true),(.bit (1,1) true)]
theorem step44 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s44) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 3 (by decide)
  change j<6 at h
  interval_cases j
  · exact step9 x base contrary (inherit concrete x base s9 ((.excess 3 0)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 0) excessLoad))
  · exact step11 x base contrary (inherit concrete x base s11 ((.excess 3 1)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 1) excessLoad))
  · exact step12 x base contrary (inherit concrete x base s12 ((.excess 3 2)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 2) excessLoad))
  · exact step13 x base contrary (inherit concrete x base s13 ((.excess 3 3)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 3) excessLoad))
  · exact step39 x base contrary (inherit concrete x base s39 ((.excess 3 4)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 4) excessLoad))
  · exact step43 x base contrary (inherit concrete x base s43 ((.excess 3 5)::s44) (by decide +kernel) (insert concrete x s44 ctx (.excess 3 5) excessLoad))
def s45 : List Ref := [(.excess 0 1),(.excess 1 4),(.excess 2 5),(.bit (0,1) true)]
theorem step45 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s45) : False := by
  rcases bit_cases concrete x (1,1) with excessLoad|excessLoad
  · exact step35 x base contrary (inherit concrete x base s35 ((.bit (1,1) false)::s45) (by decide +kernel) (insert concrete x s45 ctx (.bit (1,1) false) excessLoad))
  · exact step44 x base contrary (inherit concrete x base s44 ((.bit (1,1) true)::s45) (by decide +kernel) (insert concrete x s45 ctx (.bit (1,1) true) excessLoad))
def s46 : List Ref := [(.excess 0 1),(.excess 1 4),(.excess 2 5)]
theorem step46 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s46) : False := by
  rcases bit_cases concrete x (0,1) with excessLoad|excessLoad
  · exact step14 x base contrary (inherit concrete x base s14 ((.bit (0,1) false)::s46) (by decide +kernel) (insert concrete x s46 ctx (.bit (0,1) false) excessLoad))
  · exact step45 x base contrary (inherit concrete x base s45 ((.bit (0,1) true)::s46) (by decide +kernel) (insert concrete x s46 ctx (.bit (0,1) true) excessLoad))
def s47 : List Ref := [(.excess 1 4),(.excess 2 5)]
theorem step47 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s47) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 0 (by decide)
  change j<6 at h
  interval_cases j
  · exact step0 x base contrary (inherit concrete x base s0 ((.excess 0 0)::s47) (by decide +kernel) (insert concrete x s47 ctx (.excess 0 0) excessLoad))
  · exact step46 x base contrary (inherit concrete x base s46 ((.excess 0 1)::s47) (by decide +kernel) (insert concrete x s47 ctx (.excess 0 1) excessLoad))
  · exact step2 x base contrary (inherit concrete x base s2 ((.excess 0 2)::s47) (by decide +kernel) (insert concrete x s47 ctx (.excess 0 2) excessLoad))
  · exact step3 x base contrary (inherit concrete x base s3 ((.excess 0 3)::s47) (by decide +kernel) (insert concrete x s47 ctx (.excess 0 3) excessLoad))
  · exact step4 x base contrary (inherit concrete x base s4 ((.excess 0 4)::s47) (by decide +kernel) (insert concrete x s47 ctx (.excess 0 4) excessLoad))
  · exact step5 x base contrary (inherit concrete x base s5 ((.excess 0 5)::s47) (by decide +kernel) (insert concrete x s47 ctx (.excess 0 5) excessLoad))
def s48 : List Ref := [(.excess 1 4)]
theorem step48 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s48) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 2 (by decide)
  change j<6 at h
  interval_cases j
  · exact step26 x base contrary (inherit concrete x base s26 ((.excess 2 0)::s48) (by decide +kernel) (insert concrete x s48 ctx (.excess 2 0) excessLoad))
  · exact step27 x base contrary (inherit concrete x base s27 ((.excess 2 1)::s48) (by decide +kernel) (insert concrete x s48 ctx (.excess 2 1) excessLoad))
  · exact step28 x base contrary (inherit concrete x base s28 ((.excess 2 2)::s48) (by decide +kernel) (insert concrete x s48 ctx (.excess 2 2) excessLoad))
  · exact step33 x base contrary (inherit concrete x base s33 ((.excess 2 3)::s48) (by decide +kernel) (insert concrete x s48 ctx (.excess 2 3) excessLoad))
  · exact step34 x base contrary (inherit concrete x base s34 ((.excess 2 4)::s48) (by decide +kernel) (insert concrete x s48 ctx (.excess 2 4) excessLoad))
  · exact step47 x base contrary (inherit concrete x base s47 ((.excess 2 5)::s48) (by decide +kernel) (insert concrete x s48 ctx (.excess 2 5) excessLoad))
def s49 : List Ref := [(.excess 1 5)]
theorem step49 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s49) : False := by
  exact dead concrete s49 [((.excess 1 5),1)] (by decide +kernel) x base ctx
def s50 : List Ref := []
theorem step50 (x : Values) (base : Base concrete x) (contrary : NoCut concrete x) (ctx : Assumed concrete x s50) : False := by
  obtain ⟨j,h,excessLoad⟩ := badVertex concrete x contrary 1 (by decide)
  change j<6 at h
  interval_cases j
  · exact step6 x base contrary (inherit concrete x base s6 ((.excess 1 0)::s50) (by decide +kernel) (insert concrete x s50 ctx (.excess 1 0) excessLoad))
  · exact step7 x base contrary (inherit concrete x base s7 ((.excess 1 1)::s50) (by decide +kernel) (insert concrete x s50 ctx (.excess 1 1) excessLoad))
  · exact step8 x base contrary (inherit concrete x base s8 ((.excess 1 2)::s50) (by decide +kernel) (insert concrete x s50 ctx (.excess 1 2) excessLoad))
  · exact step24 x base contrary (inherit concrete x base s24 ((.excess 1 3)::s50) (by decide +kernel) (insert concrete x s50 ctx (.excess 1 3) excessLoad))
  · exact step48 x base contrary (inherit concrete x base s48 ((.excess 1 4)::s50) (by decide +kernel) (insert concrete x s50 ctx (.excess 1 4) excessLoad))
  · exact step49 x base contrary (inherit concrete x base s49 ((.excess 1 5)::s50) (by decide +kernel) (insert concrete x s50 ctx (.excess 1 5) excessLoad))
theorem closed (x : Values) (base : Base concrete x) : ¬NoCut concrete x := fun no => step50 x base no (by simp [Assumed,s50])
def cell : Cell := ⟨[35],0,[0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1))],[(0,.never),(1,.never)],[]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0))],[(0,.never),(1,.never)],[]⟩,⟨2,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,1,2]⟩,⟨3,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[0,1]⟩,⟨4,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[0,2]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[1,2]⟩],[(.leaf 0 0 4),(.leaf 1 1 4),(.leaf 2 2 4),(.switch 3 0),(.switch 4 1),(.switch 5 2),(.switch 6 3)],#[0,0,0,1,0,0,0],#[4,4,4,1,1,1,1],#[⟨[],0⟩,⟨[0,1,2],6⟩,⟨[],0⟩,⟨[0,1],4⟩,⟨[],0⟩,⟨[0,2],4⟩,⟨[],0⟩,⟨[1,2],4⟩,⟨[],0⟩]⟩
def structureData : Shape := ⟨[⟨0,0,4⟩,⟨1,1,4⟩,⟨2,2,4⟩],[3,4,5,6]⟩
def colors : Array Policy := #[⟨61,#[15,15,15]⟩,⟨37,#[12,15,15]⟩,⟨21,#[15,12,15]⟩,⟨13,#[15,15,12]⟩]
theorem eliminated : OrientedCell cell := by
  apply from_problem cell view structureData colors (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq : problem view structureData colors=concrete := by decide +kernel
  rw [eq]; exact closed
end RootGround2092.E12P53G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable12P48Cases2092
def cs : List ℕ := [7,10]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 3 [(0,2),(8,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P48Cases2092

namespace RootTable12P49Cases2092
def cs : List ℕ := [8,10]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(5,1),(7,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P49Cases2092

namespace RootTable12P50Cases2092
def cs : List ℕ := [9,9]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(5,1),(7,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P50Cases2092

namespace RootTable12P51Cases2092
def cs : List ℕ := [9,13]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable12P51Cases2092

namespace RootTable12P52Cases2092
def cs : List ℕ := [13,13]
def g0 : Cell := ⟨cs,0,[0,0]⟩
theorem cell0 : OrientedCell g0 := RootGround2092.E12P52G0.eliminated
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P52Cases2092

namespace RootTable12P53Cases2092
def cs : List ℕ := [35]
def g0 : Cell := ⟨cs,0,[0]⟩
theorem cell0 : OrientedCell g0 := RootGround2092.E12P53G0.eliminated
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable12P53Cases2092

namespace RootTable12Group42092
def entries : List (List ℕ × ℕ) := [([7,10],0),([8,10],0),([9,9],0),([9,13],0),([13,13],0),([35],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable12P48Cases2092.verified
  · exact RootTable12P49Cases2092.verified
  · exact RootTable12P50Cases2092.verified
  · exact RootTable12P51Cases2092.verified
  · exact RootTable12P52Cases2092.verified
  · exact RootTable12P53Cases2092.verified
end RootTable12Group42092

namespace RootAllTable2092
open RootTickets2092 RootEqualCases2092 RootData2092
set_option maxRecDepth 90000
set_option maxHeartbeats 50000000
theorem order12 (cs : List ℕ) (z : ℕ) (cap : z≤2) (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z 12) : ProfileOK cs z := by
  have mem := in_candidates (by decide : 12∈RootFinite2092.orders) cap bag adm
  have found := List.contains_iff_mem.mp (List.all_eq_true.mp RootTable12Census2092.holds _ mem)
  have join {l r : List (List ℕ × ℕ)}
      (left : ∀ q∈l,ProfileOK q.1 q.2) (right : ∀ q∈r,ProfileOK q.1 q.2) :
      ∀ q∈l++r,ProfileOK q.1 q.2 := by
    intro q h
    exact (List.mem_append.mp h).elim (left q) (right q)
  exact (join RootTable12Group02092.verified (join RootTable12Group12092.verified (join RootTable12Group22092.verified (join RootTable12Group32092.verified RootTable12Group42092.verified)))) (cs,z) found
end RootAllTable2092

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace RootTerminal2092
open RootFinite2092 RootPeel2092 RootEqualCases2092 RootModulo2092
theorem split5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V)
    (res : Fintype.card V%7=5) (ab : a≠b) (bare : ¬G.Adj a b) (dom : dominated G a b)
    (lock : locked G a b) (cost : cheap G) : splitRoot G a b := by
  apply by_residue 5 _ (Fintype.card V) res G a b rfl ab bare dom lock cost
  intro W _ _ K u w residue small none ne non reach pinned price
  have options : (2≤Fintype.card W ∧ Fintype.card W≤8) ∨ Fintype.card W=12 := by
    simp only [orders,Finset.mem_insert,Finset.mem_singleton] at small
    omega
  rcases options with first|h
  · exact up_to_eight K u w ne non pinned price first.1 first.2
  · apply bare_from_cases K u w none ne non reach pinned price
    intro cs z cap bag adm
    rw [h] at adm
    exact RootAllTable2092.order12 cs z cap bag adm
theorem bound5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (ord : 5≤Fintype.card V) (a b : V) (edge : G.Adj a b)
    (dom : dominated G a b) (res : Fintype.card V%7=5) : 15*(Fintype.card V-1)≤7*G.edgeFinset.card := by
  exact charge_of_split G imm ord a b edge dom (fun K u w => split5 K u w res)
end RootTerminal2092
end
end

section
open RootTickets2092 RootEqualCases2092 RootData2092
namespace RootTable18Census2092
set_option maxRecDepth 90000
set_option maxHeartbeats 55000000
def entries : List (List ℕ × ℕ) := [([0,0,0,0,0,0,0,0,4],0),([0,0,0,0,0,0,1,1],0),([0,0,0,0,0,0,1,2],0),([0,0,0,0,0,0,2,2],0),([0,0,0,0,0,0,3,4],0),([0,0,0,0,0,0,9],0),([0,0,0,0,0,0,13],0),([0,0,0,0,1,1,3],0),([0,0,0,0,1,2,3],0),([0,0,0,0,2,2,3],0),([0,0,0,0,3,3,4],0),([0,0,0,0,3,9],0),([0,0,0,0,3,13],0),([0,0,0,0,4,10],0),([0,0,0,0,23],0),([0,0,1,1,3,3],0),([0,0,1,1,10],0),([0,0,1,2,3,3],0),([0,0,1,2,10],0),([0,0,2,2,3,3],0),([0,0,2,2,10],0),([0,0,3,3,3,4],0),([0,0,3,3,9],0),([0,0,3,3,13],0),([0,0,3,4,10],0),([0,0,3,23],0),([0,0,9,10],0),([0,0,10,13],0),([1,1,3,3,3],0),([1,1,3,10],0),([1,2,3,3,3],0),([1,2,3,10],0),([2,2,3,3,3],0),([2,2,3,10],0),([3,3,3,3,4],0),([3,3,3,9],0),([3,3,3,13],0),([3,3,4,10],0),([3,3,23],0),([3,9,10],0),([3,10,13],0),([4,10,10],0),([10,23],0)]
theorem equal : candidates 18=entries := by decide +kernel
theorem holds : (candidates 18).all entries.contains=true := by
  rw [equal]
  exact List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr hx)
end RootTable18Census2092

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable18P0Cases2092
def cs : List ℕ := [0,0,0,0,0,0,0,0,4]
def g0 : Cell := ⟨cs,0,[256,256,8,0,32,0,128,0,0]⟩
theorem obstruct0 : ext cs 0 [256] := from_short cs 0 [256] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [256] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[256,4,0,256,32,0,128,0,0]⟩
theorem cell1 : OrientedCell g1 := no_cell g1 [256] (by decide +kernel) obstruct0
def g2 : Cell := ⟨cs,0,[256,4,0,16,0,256,128,0,0]⟩
theorem cell2 : OrientedCell g2 := no_cell g2 [256] (by decide +kernel) obstruct0
def g3 : Cell := ⟨cs,0,[256,4,0,16,0,64,0,256,0]⟩
theorem cell3 : OrientedCell g3 := no_cell g3 [256] (by decide +kernel) obstruct0
def g4 : Cell := ⟨cs,0,[2,0,256,256,32,0,128,0,0]⟩
theorem obstruct1 : ext cs 0 [2,0,256] := from_short cs 0 [2,0,256] (.localRow ((satellites cs)[2]'(by decide +kernel)) true) (by decide +kernel)
theorem cell4 : OrientedCell g4 := no_cell g4 [2,0,256] (by decide +kernel) obstruct1
def g5 : Cell := ⟨cs,0,[2,0,256,16,0,256,128,0,0]⟩
theorem cell5 : OrientedCell g5 := no_cell g5 [2,0,256] (by decide +kernel) obstruct1
def g6 : Cell := ⟨cs,0,[2,0,256,16,0,64,0,256,0]⟩
theorem cell6 : OrientedCell g6 := no_cell g6 [2,0,256] (by decide +kernel) obstruct1
def g7 : Cell := ⟨cs,0,[2,0,8,0,256,256,128,0,0]⟩
theorem obstruct2 : ext cs 0 [2,0,8,0,256] := from_short cs 0 [2,0,8,0,256] (.localRow ((satellites cs)[4]'(by decide +kernel)) true) (by decide +kernel)
theorem cell7 : OrientedCell g7 := no_cell g7 [2,0,8,0,256] (by decide +kernel) obstruct2
def g8 : Cell := ⟨cs,0,[2,0,8,0,256,64,0,256,0]⟩
theorem cell8 : OrientedCell g8 := no_cell g8 [2,0,8,0,256] (by decide +kernel) obstruct2
def g9 : Cell := ⟨cs,0,[2,0,8,0,32,0,256,256,0]⟩
theorem obstruct3 : ext cs 0 [2,0,8,0,32,0,256] := from_short cs 0 [2,0,8,0,32,0,256] (.localRow ((satellites cs)[6]'(by decide +kernel)) true) (by decide +kernel)
theorem cell9 : OrientedCell g9 := no_cell g9 [2,0,8,0,32,0,256] (by decide +kernel) obstruct3
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[256,256,8,0,32,0,128,0,0],[256,4,0,256,32,0,128,0,0],[256,4,0,16,0,256,128,0,0],[256,4,0,16,0,64,0,256,0],[2,0,256,256,32,0,128,0,0],[2,0,256,16,0,256,128,0,0],[2,0,256,16,0,64,0,256,0],[2,0,8,0,256,256,128,0,0],[2,0,8,0,256,64,0,256,0],[2,0,8,0,32,0,256,256,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
  · exact cell6
  · exact cell7
  · exact cell8
  · exact cell9
end RootTable18P0Cases2092

namespace RootTable18P1Cases2092
def cs : List ℕ := [0,0,0,0,0,0,1,1]
def g0 : Cell := ⟨cs,0,[2,0,8,0,32,0,0,0]⟩
theorem obstruct0 : ext cs 0 [2,0,8,0,32] := from_short cs 0 [2,0,8,0,32] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2,0,8,0,32] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,32,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable18P1Cases2092

namespace RootTable18P2Cases2092
def cs : List ℕ := [0,0,0,0,0,0,1,2]
def g0 : Cell := ⟨cs,0,[2,0,8,0,32,0,0,0]⟩
theorem obstruct0 : ext cs 0 [2,0,8,0,32] := from_linear cs 0 [2,0,8,0,32] (.bound [(0,-1),(1,1),(2,1),(3,1),(4,-1),(5,1),(6,1),(7,1),(8,-1),(9,1),(10,1),(11,1),(12,1),(13,-1),(14,-1),(15,1),(16,-1)]) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2,0,8,0,32] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,32,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable18P2Cases2092

namespace RootTable18P3Cases2092
def cs : List ℕ := [0,0,0,0,0,0,2,2]
def g0 : Cell := ⟨cs,0,[2,0,8,0,32,0,0,0]⟩
theorem obstruct0 : ext cs 0 [2,0,8,0,32] := from_linear cs 0 [2,0,8,0,32] (.modulo 2 [(1,1),(5,1),(9,1),(13,1),(15,1)]) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2,0,8,0,32] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,32,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable18P3Cases2092

namespace RootTable18P4Cases2092
def cs : List ℕ := [0,0,0,0,0,0,3,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨6,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P4Cases2092

namespace RootTable18P5Cases2092
def cs : List ℕ := [0,0,0,0,0,0,9]
def g0 : Cell := ⟨cs,0,[2,0,8,0,32,0,0]⟩
theorem obstruct0 : ext cs 0 [2,0,8] := from_short cs 0 [2,0,8] (.localRow ((satellites cs)[7]'(by decide +kernel)) false) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2,0,8] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,32,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable18P5Cases2092

namespace RootTable18P6Cases2092
def cs : List ℕ := [0,0,0,0,0,0,13]
def g0 : Cell := ⟨cs,0,[2,0,8,0,32,0,0]⟩
theorem obstruct0 : ext cs 0 [2,0,8,0,32] := from_linear cs 0 [2,0,8,0,32] (.modulo 2 [(1,1),(5,1),(9,1),(13,1),(15,1)]) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2,0,8,0,32] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,32,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable18P6Cases2092

namespace RootTable18P7Cases2092
def cs : List ℕ := [0,0,0,0,1,1,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨6,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P7Cases2092

namespace RootTable18P8Cases2092
def cs : List ℕ := [0,0,0,0,1,2,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨6,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P8Cases2092

namespace RootTable18P9Cases2092
def cs : List ℕ := [0,0,0,0,2,2,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨6,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P9Cases2092

namespace RootTable18P10Cases2092
def cs : List ℕ := [0,0,0,0,3,3,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨4,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P10Cases2092

namespace RootTable18P11Cases2092
def cs : List ℕ := [0,0,0,0,3,9]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨4,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P11Cases2092

namespace RootTable18Group02092
def entries : List (List ℕ × ℕ) := [([0,0,0,0,0,0,0,0,4],0),([0,0,0,0,0,0,1,1],0),([0,0,0,0,0,0,1,2],0),([0,0,0,0,0,0,2,2],0),([0,0,0,0,0,0,3,4],0),([0,0,0,0,0,0,9],0),([0,0,0,0,0,0,13],0),([0,0,0,0,1,1,3],0),([0,0,0,0,1,2,3],0),([0,0,0,0,2,2,3],0),([0,0,0,0,3,3,4],0),([0,0,0,0,3,9],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable18P0Cases2092.verified
  · exact RootTable18P1Cases2092.verified
  · exact RootTable18P2Cases2092.verified
  · exact RootTable18P3Cases2092.verified
  · exact RootTable18P4Cases2092.verified
  · exact RootTable18P5Cases2092.verified
  · exact RootTable18P6Cases2092.verified
  · exact RootTable18P7Cases2092.verified
  · exact RootTable18P8Cases2092.verified
  · exact RootTable18P9Cases2092.verified
  · exact RootTable18P10Cases2092.verified
  · exact RootTable18P11Cases2092.verified
end RootTable18Group02092

namespace RootStatic2092.E18P16G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[0,0,1,1,10],0,[2,0,0,0,0]⟩
def cut : Box := ⟨12,#[3,3,1,3,1,3,1,4],#[0,0,0,0,1,0,1,0],#[2,3,3,3,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E18P16G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable18P12Cases2092
def cs : List ℕ := [0,0,0,0,3,13]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨4,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P12Cases2092

namespace RootTable18P13Cases2092
def cs : List ℕ := [0,0,0,0,4,10]
def g0 : Cell := ⟨cs,0,[16,16,8,0,0,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[16,4,0,16,0,0]⟩
theorem cell1 : OrientedCell g1 := no_cell g1 [16] (by decide +kernel) obstruct0
def g2 : Cell := ⟨cs,0,[2,0,16,16,0,0]⟩
theorem obstruct1 : ext cs 0 [2,0,16] := from_short cs 0 [2,0,16] (.localRow ((satellites cs)[2]'(by decide +kernel)) true) (by decide +kernel)
theorem cell2 : OrientedCell g2 := no_cell g2 [2,0,16] (by decide +kernel) obstruct1
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,16,8,0,0,0],[16,4,0,16,0,0],[2,0,16,16,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
end RootTable18P13Cases2092

namespace RootTable18P14Cases2092
def cs : List ℕ := [0,0,0,0,23]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(8,-2),(9,-2),(10,-2),(11,1),(12,-2),(13,1),(14,-2),(15,1),(16,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable18P14Cases2092

namespace RootTable18P15Cases2092
def cs : List ℕ := [0,0,1,1,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨4,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P15Cases2092

namespace RootTable18P16Cases2092
def cs : List ℕ := [0,0,1,1,10]
def g0 : Cell := ⟨cs,0,[2,0,0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E18P16G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable18P16Cases2092

namespace RootTable18P17Cases2092
def cs : List ℕ := [0,0,1,2,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨4,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P17Cases2092

namespace RootTable18P18Cases2092
def cs : List ℕ := [0,0,1,2,10]
def g0 : Cell := ⟨cs,0,[2,0,0,0,0]⟩
theorem obstruct0 : ext cs 0 [2] := from_linear cs 0 [2] (.bound [(0,-2),(1,-2),(2,2),(3,1),(4,2),(5,-2),(6,-2),(7,1),(8,-2),(9,-2),(10,-2),(11,1),(12,-2),(13,1),(14,-2)]) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable18P18Cases2092

namespace RootTable18P19Cases2092
def cs : List ℕ := [0,0,2,2,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨4,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P19Cases2092

namespace RootTable18P20Cases2092
def cs : List ℕ := [0,0,2,2,10]
def g0 : Cell := ⟨cs,0,[2,0,0,0,0]⟩
theorem obstruct0 : ext cs 0 [2] := from_linear cs 0 [2] (.bound [(0,-2),(1,-2),(2,2),(3,1),(4,-2),(5,1),(6,2),(7,1),(8,-2),(9,-2),(10,-2),(11,1),(12,-2),(13,1),(14,-2)]) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable18P20Cases2092

namespace RootTable18P21Cases2092
def cs : List ℕ := [0,0,3,3,3,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P21Cases2092

namespace RootTable18P22Cases2092
def cs : List ℕ := [0,0,3,3,9]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P22Cases2092

namespace RootTable18P23Cases2092
def cs : List ℕ := [0,0,3,3,13]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P23Cases2092

namespace RootTable18Group12092
def entries : List (List ℕ × ℕ) := [([0,0,0,0,3,13],0),([0,0,0,0,4,10],0),([0,0,0,0,23],0),([0,0,1,1,3,3],0),([0,0,1,1,10],0),([0,0,1,2,3,3],0),([0,0,1,2,10],0),([0,0,2,2,3,3],0),([0,0,2,2,10],0),([0,0,3,3,3,4],0),([0,0,3,3,9],0),([0,0,3,3,13],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable18P12Cases2092.verified
  · exact RootTable18P13Cases2092.verified
  · exact RootTable18P14Cases2092.verified
  · exact RootTable18P15Cases2092.verified
  · exact RootTable18P16Cases2092.verified
  · exact RootTable18P17Cases2092.verified
  · exact RootTable18P18Cases2092.verified
  · exact RootTable18P19Cases2092.verified
  · exact RootTable18P20Cases2092.verified
  · exact RootTable18P21Cases2092.verified
  · exact RootTable18P22Cases2092.verified
  · exact RootTable18P23Cases2092.verified
end RootTable18Group12092

namespace RootStatic2092.E18P27G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[0,0,10,13],0,[2,0,0,0]⟩
def cut : Box := ⟨12,#[1,1,1,1,2,2,2,2,4,2],#[0,1,1,1,0,0,0,0,0,0],#[2,3,3,3,3,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E18P27G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable18P24Cases2092
def cs : List ℕ := [0,0,3,4,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P24Cases2092

namespace RootTable18P25Cases2092
def cs : List ℕ := [0,0,3,23]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P25Cases2092

namespace RootTable18P26Cases2092
def cs : List ℕ := [0,0,9,10]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,-2),(2,2),(3,1),(4,-2),(5,1),(6,-2),(7,-2),(8,-2),(9,1),(10,-2),(11,1),(12,-2),(13,1),(14,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable18P26Cases2092

namespace RootTable18P27Cases2092
def cs : List ℕ := [0,0,10,13]
def g0 : Cell := ⟨cs,0,[2,0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E18P27G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable18P27Cases2092

namespace RootTable18P28Cases2092
def cs : List ℕ := [1,1,3,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P28Cases2092

namespace RootTable18P29Cases2092
def cs : List ℕ := [1,1,3,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P29Cases2092

namespace RootTable18P30Cases2092
def cs : List ℕ := [1,2,3,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P30Cases2092

namespace RootTable18P31Cases2092
def cs : List ℕ := [1,2,3,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P31Cases2092

namespace RootTable18P32Cases2092
def cs : List ℕ := [2,2,3,3,3]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P32Cases2092

namespace RootTable18P33Cases2092
def cs : List ℕ := [2,2,3,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P33Cases2092

namespace RootTable18P34Cases2092
def cs : List ℕ := [3,3,3,3,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P34Cases2092

namespace RootTable18P35Cases2092
def cs : List ℕ := [3,3,3,9]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P35Cases2092

namespace RootTable18Group22092
def entries : List (List ℕ × ℕ) := [([0,0,3,4,10],0),([0,0,3,23],0),([0,0,9,10],0),([0,0,10,13],0),([1,1,3,3,3],0),([1,1,3,10],0),([1,2,3,3,3],0),([1,2,3,10],0),([2,2,3,3,3],0),([2,2,3,10],0),([3,3,3,3,4],0),([3,3,3,9],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable18P24Cases2092.verified
  · exact RootTable18P25Cases2092.verified
  · exact RootTable18P26Cases2092.verified
  · exact RootTable18P27Cases2092.verified
  · exact RootTable18P28Cases2092.verified
  · exact RootTable18P29Cases2092.verified
  · exact RootTable18P30Cases2092.verified
  · exact RootTable18P31Cases2092.verified
  · exact RootTable18P32Cases2092.verified
  · exact RootTable18P33Cases2092.verified
  · exact RootTable18P34Cases2092.verified
  · exact RootTable18P35Cases2092.verified
end RootTable18Group22092

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable18P36Cases2092
def cs : List ℕ := [3,3,3,13]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P36Cases2092

namespace RootTable18P37Cases2092
def cs : List ℕ := [3,3,4,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P37Cases2092

namespace RootTable18P38Cases2092
def cs : List ℕ := [3,3,23]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P38Cases2092

namespace RootTable18P39Cases2092
def cs : List ℕ := [3,9,10]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P39Cases2092

namespace RootTable18P40Cases2092
def cs : List ℕ := [3,10,13]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable18P40Cases2092

namespace RootTable18P41Cases2092
def cs : List ℕ := [4,10,10]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable18P41Cases2092

namespace RootTable18P42Cases2092
def cs : List ℕ := [10,23]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,1),(2,-2),(3,-2),(4,-2),(5,-2),(6,-2),(7,1),(8,-2),(9,1),(10,-2),(11,1),(12,-2),(13,1),(14,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable18P42Cases2092

namespace RootTable18Group32092
def entries : List (List ℕ × ℕ) := [([3,3,3,13],0),([3,3,4,10],0),([3,3,23],0),([3,9,10],0),([3,10,13],0),([4,10,10],0),([10,23],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable18P36Cases2092.verified
  · exact RootTable18P37Cases2092.verified
  · exact RootTable18P38Cases2092.verified
  · exact RootTable18P39Cases2092.verified
  · exact RootTable18P40Cases2092.verified
  · exact RootTable18P41Cases2092.verified
  · exact RootTable18P42Cases2092.verified
end RootTable18Group32092

namespace RootAllTable2092
open RootTickets2092 RootEqualCases2092 RootData2092
set_option maxRecDepth 90000
set_option maxHeartbeats 50000000
theorem order18 (cs : List ℕ) (z : ℕ) (cap : z≤2) (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z 18) : ProfileOK cs z := by
  have mem := in_candidates (by decide : 18∈RootFinite2092.orders) cap bag adm
  have found := List.contains_iff_mem.mp (List.all_eq_true.mp RootTable18Census2092.holds _ mem)
  have join {l r : List (List ℕ × ℕ)}
      (left : ∀ q∈l,ProfileOK q.1 q.2) (right : ∀ q∈r,ProfileOK q.1 q.2) :
      ∀ q∈l++r,ProfileOK q.1 q.2 := by
    intro q h
    exact (List.mem_append.mp h).elim (left q) (right q)
  exact (join RootTable18Group02092.verified (join RootTable18Group12092.verified (join RootTable18Group22092.verified RootTable18Group32092.verified))) (cs,z) found
end RootAllTable2092
end

section
set_option autoImplicit false
namespace RootWindow2092
open RootCount2092 RootBox2092 RootAtlas2092 RootGrid2092
abbrev Window := Array (ℕ × ℕ)
abbrev Reasons := Array (Option ℕ × Option ℕ)
structure Range where
  low : ℕ → ℕ
  high : ℕ → ℕ
def Range.valid (r : Range) (x : ℕ→ℕ) := ∀ i, r.low i≤x i ∧ x i≤r.high i
def initial (s : System) : Range := ⟨lower s, upper s⟩
def load (s : System) (w : Window) : Range :=
  ⟨fun i => (w[i]?.getD (lower s i,upper s i)).1, fun i => (w[i]?.getD (lower s i,upper s i)).2⟩
def boundSum (f : ℕ→ℕ) (xs : List ℕ) := (xs.map f).sum
theorem sum_le {f g : ℕ→ℕ} (le : ∀i,f i≤g i) (xs : List ℕ) : boundSum f xs≤boundSum g xs := by
  induction xs with
  | nil => rfl
  | cons j ls ih => exact Nat.add_le_add (le j) ih
theorem remove_term (s : System) (x : ℕ→ℕ) (fit : fits s x) (r i : ℕ) (m : i∈(row s r).terms) :
    x i+boundSum x ((row s r).terms.erase i)=(row s r).target := by
  have eq := ((List.perm_cons_erase m).map x).sum_eq
  exact eq.symm.trans (fit.2 r)

def useLow (s : System) (b : Range) (i v : ℕ) : Option ℕ → Bool
  | none => decide (v ≤ b.low i)
  | some r => (row s r).terms.contains i &&
      decide (v ≤ (row s r).target-boundSum b.high ((row s r).terms.erase i))
def useHigh (s : System) (b : Range) (i v : ℕ) : Option ℕ → Bool
  | none => decide (b.high i ≤ v)
  | some r => (row s r).terms.contains i &&
      decide ((row s r).target ≤ v+boundSum b.low ((row s r).terms.erase i))
theorem low_sound (s : System) (b : Range) (x : ℕ→ℕ) (fit : fits s x) (vld : b.valid x)
    (i v : ℕ) (r : Option ℕ) (pass : useLow s b i v r=true) : v≤x i := by
  cases r with
  | none => exact (of_decide_eq_true pass).trans (vld i).1
  | some j =>
    obtain ⟨mem,check⟩ := Bool.and_eq_true_iff.mp pass
    have eq := remove_term s x fit j i (List.contains_iff_mem.mp mem)
    have le := sum_le (fun k => (vld k).2) ((row s j).terms.erase i)
    have cap := of_decide_eq_true check
    omega
theorem high_sound (s : System) (b : Range) (x : ℕ→ℕ) (fit : fits s x) (vld : b.valid x)
    (i v : ℕ) (r : Option ℕ) (pass : useHigh s b i v r=true) : x i≤v := by
  cases r with
  | none => exact (vld i).2.trans (of_decide_eq_true pass)
  | some j =>
    obtain ⟨mem,check⟩ := Bool.and_eq_true_iff.mp pass
    have eq := remove_term s x fit j i (List.contains_iff_mem.mp mem)
    have le := sum_le (fun k => (vld k).1) ((row s j).terms.erase i)
    have cap := of_decide_eq_true check
    omega

def refineCheck (s : System) (b : Range) (w : Window) (rs : Reasons) :=
  (List.range w.size).all (fun i =>
    let c := rs[i]?.getD (none,none)
    useLow s b i ((load s w).low i) c.1 && useHigh s b i ((load s w).high i) c.2)
theorem refine_sound (s : System) (b : Range) (w : Window) (rs : Reasons) (x : ℕ→ℕ)
    (fit : fits s x) (vld : b.valid x) (pass : refineCheck s b w rs=true) : (load s w).valid x := by
  intro i; by_cases inside : i < w.size
  · obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass i (List.mem_range.mpr inside))
    exact ⟨low_sound s b x fit vld _ _ _ l,high_sound s b x fit vld _ _ _ h⟩
  · simpa only [load,Array.getElem?_eq_none (Nat.le_of_not_gt inside),Option.getD_none] using fit.1 i

def closer (b : Range) (i v : ℕ) (above : Bool) : Range :=
  if above then ⟨fun j => if i=j then max (b.low j) (v+1) else b.low j,b.high⟩
  else ⟨b.low,fun j => if i=j then min (b.high j) v else b.high j⟩
def closeLimit (b : Range) (lim : Limit) := if lim.lower then decide (lim.k≤b.low lim.i) else decide (b.high lim.i≤lim.k)
def emptyAt (s : System) (b : Range) (r : ℕ) :=
  decide ((row s r).target < boundSum b.low (row s r).terms ∨ boundSum b.high (row s r).terms < (row s r).target)
inductive Tree where
  | box (id : ℕ)
  | empty (row : ℕ)
  | tighten (w : Window) (rs : Reasons) (rest : Tree)
  | branch (i k : ℕ) (left right : Tree)
deriving Inhabited,Repr
def passes (s : System) (b : Range) : Tree→Bool
  | .box i => decide (i < s.boxes.size) && (box s i).all (closeLimit b)
  | .empty r => emptyAt s b r
  | .tighten w rs rest => refineCheck s b w rs && passes s (load s w) rest
  | .branch i k left right => passes s (closer b i k false) left && passes s (closer b i k true) right
theorem sound (s : System) (x : ℕ→ℕ) (fit : fits s x) (tr : Tree) (b : Range)
    (vld : b.valid x) (pass : passes s b tr=true) : covered s x := by
  induction tr generalizing b with
  | box i =>
    obtain ⟨within,all⟩ := Bool.and_eq_true_iff.mp pass
    have hi : i < s.boxes.size := of_decide_eq_true within
    have mem : box s i∈s.boxes := by simpa [box,Array.getElem?_eq_getElem hi] using Array.getElem_mem (xs:=s.boxes) hi
    refine ⟨_,mem,fun l h => ?_⟩
    have c := List.all_eq_true.mp all l h
    cases z : l.lower
    · have le : b.high l.i≤l.k := by simpa [closeLimit,z] using c
      simpa [Limit.holds,z] using (vld l.i).2.trans le
    · have le : l.k≤b.low l.i := by simpa [closeLimit,z] using c
      simpa [Limit.holds,z] using le.trans (vld l.i).1
  | empty r =>
    have below := sum_le (fun j => (vld j).1) (row s r).terms
    have above := sum_le (fun j => (vld j).2) (row s r).terms
    have eq : boundSum x (row s r).terms=(row s r).target := fit.2 r
    have contradiction : (row s r).target < boundSum b.low (row s r).terms ∨ boundSum b.high (row s r).terms < (row s r).target := of_decide_eq_true pass
    omega
  | tighten w rs rest ih =>
    obtain ⟨r,t⟩ := Bool.and_eq_true_iff.mp pass
    exact ih _ (refine_sound s b w rs x fit vld r) t
  | branch i k left right l r =>
    obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp pass
    by_cases h : x i≤k
    · apply l _ _ lc; intro j; by_cases eq : i=j
      · subst j; simpa [closer] using And.intro (vld i).1 (le_min (vld i).2 h)
      · simpa [closer,eq] using vld j
    · apply r _ _ rc; intro j; by_cases eq : i=j
      · subst j; simpa [closer] using And.intro (max_le (vld i).1 (show k+1≤x i from by omega)) (vld i).2
      · simpa [closer,eq] using vld j
end RootWindow2092
end

section
open RootTickets2092 RootEqualCases2092 RootData2092
namespace RootTable11Census2092
set_option maxRecDepth 90000
set_option maxHeartbeats 55000000
def entries : List (List ℕ × ℕ) := [([0,0,0,0,24],0),([0,0,0,0,25],0),([0,0,0,1,16],0),([0,0,0,2,16],0),([0,0,0,4,14],0),([0,0,0,5,12],0),([0,0,0,6,12],0),([0,0,1,4,12],0),([0,0,1,17],0),([0,0,1,18],0),([0,0,2,4,12],0),([0,0,2,17],0),([0,0,2,18],0),([0,0,3,24],0),([0,0,3,25],0),([0,0,4,4,4,4],0),([0,0,4,4,7],0),([0,0,4,4,8],0),([0,0,4,5,5],0),([0,0,4,5,6],0),([0,0,4,6,6],0),([0,0,4,21],0),([0,0,5,15],0),([0,0,6,15],0),([0,0,7,7],0),([0,0,7,8],0),([0,0,8,8],0),([0,0,11,12],0),([0,0,33],0),([0,0,38],0),([0,1,1,14],0),([0,1,2,14],0),([0,1,3,16],0),([0,1,4,4,5],0),([0,1,4,4,6],0),([0,1,4,15],0),([0,1,5,7],0),([0,1,5,8],0),([0,1,6,7],0),([0,1,6,8],0),([0,1,28],0),([0,2,2,14],0),([0,2,3,16],0),([0,2,4,4,5],0),([0,2,4,4,6],0),([0,2,4,15],0),([0,2,5,7],0),([0,2,5,8],0),([0,2,6,7],0),([0,2,6,8],0),([0,2,28],0),([0,3,4,14],0),([0,3,5,12],0),([0,3,6,12],0),([0,4,5,11],0),([0,4,6,11],0),([0,5,19],0),([0,6,19],0),([0,9,14],0),([0,11,15],0),([0,13,14],0),([1,1,1,12],0),([1,1,2,12],0),([1,1,4,4,4],0),([1,1,4,7],0),([1,1,4,8],0),([1,1,5,5],0),([1,1,5,6],0),([1,1,6,6],0),([1,1,21],0),([1,2,2,12],0),([1,2,4,4,4],0),([1,2,4,7],0),([1,2,4,8],0),([1,2,5,5],0),([1,2,5,6],0),([1,2,6,6],0),([1,2,21],0),([1,3,4,12],0),([1,3,17],0),([1,3,18],0),([1,4,4,11],0),([1,4,19],0),([1,7,11],0),([1,8,11],0),([1,9,12],0),([1,12,13],0),([2,2,2,12],0),([2,2,4,4,4],0),([2,2,4,7],0),([2,2,4,8],0),([2,2,5,5],0),([2,2,5,6],0),([2,2,6,6],0),([2,2,21],0),([2,3,4,12],0),([2,3,17],0),([2,3,18],0),([2,4,4,11],0),([2,4,19],0),([2,7,11],0),([2,8,11],0),([2,9,12],0),([2,12,13],0),([3,3,24],0),([3,3,25],0),([3,4,4,4,4],0),([3,4,4,7],0),([3,4,4,8],0),([3,4,5,5],0),([3,4,5,6],0),([3,4,6,6],0),([3,4,21],0),([3,5,15],0),([3,6,15],0),([3,7,7],0),([3,7,8],0),([3,8,8],0),([3,11,12],0),([3,33],0),([3,38],0),([4,4,4,9],0),([4,4,4,13],0),([4,4,22],0),([4,7,9],0),([4,7,13],0),([4,8,9],0),([4,8,13],0),([4,11,11],0),([4,34],0),([5,5,9],0),([5,5,13],0),([5,6,9],0),([5,6,13],0),([5,29],0),([6,6,9],0),([6,6,13],0),([6,29],0),([7,22],0),([8,22],0),([9,21],0),([10,24],0),([10,25],0),([11,19],0),([12,20],0),([13,21],0),([52],0)]
theorem equal : candidates 11=entries := by decide +kernel
theorem holds : (candidates 11).all entries.contains=true := by
  rw [equal]
  exact List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr hx)
end RootTable11Census2092

namespace RootStatic2092.E11P1G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[0,0,0,0,25],0,[2,0,8,0,0]⟩
def cut : Box := ⟨64,#[1,1,1,1,1,1],#[0,0,0,0,1,1],#[2,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P1G0

namespace RootStatic2092.E11P8G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[0,0,1,17],0,[2,0,0,0]⟩
def cut : Box := ⟨12,#[3,3,1,3,1,3,1],#[0,0,0,0,1,0,1],#[2,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P8G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P0Cases2092
def cs : List ℕ := [0,0,0,0,24]
def g0 : Cell := ⟨cs,0,[16,16,8,0,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[16,4,0,16,0]⟩
theorem cell1 : OrientedCell g1 := no_cell g1 [16] (by decide +kernel) obstruct0
def g2 : Cell := ⟨cs,0,[2,0,16,16,0]⟩
theorem obstruct1 : ext cs 0 [2,0,16] := from_short cs 0 [2,0,16] (.localRow ((satellites cs)[2]'(by decide +kernel)) true) (by decide +kernel)
theorem cell2 : OrientedCell g2 := no_cell g2 [2,0,16] (by decide +kernel) obstruct1
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,16,8,0,0],[16,4,0,16,0],[2,0,16,16,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
end RootTable11P0Cases2092

namespace RootTable11P1Cases2092
def cs : List ℕ := [0,0,0,0,25]
def g0 : Cell := ⟨cs,0,[2,0,8,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E11P1G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,8,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P1Cases2092

namespace RootTable11P2Cases2092
def cs : List ℕ := [0,0,0,1,16]
def g0 : Cell := ⟨cs,0,[16,16,16,0,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,16,16,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P2Cases2092

namespace RootTable11P3Cases2092
def cs : List ℕ := [0,0,0,2,16]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,-1),(5,-1),(7,2),(8,-2),(9,-2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P3Cases2092

namespace RootTable11P4Cases2092
def cs : List ℕ := [0,0,0,4,14]
def g0 : Cell := ⟨cs,0,[16,8,8,0,0]⟩
theorem obstruct0 : ext cs 0 [16,8] := from_short cs 0 [16,8] (.localRow ((satellites cs)[1]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16,8] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[8,16,8,0,0]⟩
theorem obstruct1 : ext cs 0 [8] := from_short cs 0 [8] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell1 : OrientedCell g1 := no_cell g1 [8] (by decide +kernel) obstruct1
def g2 : Cell := ⟨cs,0,[8,8,16,0,0]⟩
theorem cell2 : OrientedCell g2 := no_cell g2 [8] (by decide +kernel) obstruct1
def g3 : Cell := ⟨cs,0,[8,4,0,16,0]⟩
theorem cell3 : OrientedCell g3 := no_cell g3 [8] (by decide +kernel) obstruct1
def g4 : Cell := ⟨cs,0,[2,0,8,16,0]⟩
theorem obstruct2 : ext cs 0 [2,0,8] := from_short cs 0 [2,0,8] (.localRow ((satellites cs)[2]'(by decide +kernel)) true) (by decide +kernel)
theorem cell4 : OrientedCell g4 := no_cell g4 [2,0,8] (by decide +kernel) obstruct2
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,8,8,0,0],[8,16,8,0,0],[8,8,16,0,0],[8,4,0,16,0],[2,0,8,16,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
end RootTable11P4Cases2092

namespace RootTable11P5Cases2092
def cs : List ℕ := [0,0,0,5,12]
def g0 : Cell := ⟨cs,0,[16,16,8,0,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[16,8,16,0,0]⟩
theorem cell1 : OrientedCell g1 := no_cell g1 [16] (by decide +kernel) obstruct0
def g2 : Cell := ⟨cs,0,[16,4,0,16,0]⟩
theorem cell2 : OrientedCell g2 := no_cell g2 [16] (by decide +kernel) obstruct0
def g3 : Cell := ⟨cs,0,[8,16,16,0,0]⟩
theorem obstruct1 : ext cs 0 [8] := from_short cs 0 [8] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem cell3 : OrientedCell g3 := no_cell g3 [8] (by decide +kernel) obstruct1
def g4 : Cell := ⟨cs,0,[2,0,16,16,0]⟩
theorem obstruct2 : ext cs 0 [2,0,16] := from_short cs 0 [2,0,16] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem cell4 : OrientedCell g4 := no_cell g4 [2,0,16] (by decide +kernel) obstruct2
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,16,8,0,0],[16,8,16,0,0],[16,4,0,16,0],[8,16,16,0,0],[2,0,16,16,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
end RootTable11P5Cases2092

namespace RootTable11P6Cases2092
def cs : List ℕ := [0,0,0,6,12]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,-1),(5,-1),(6,-2),(7,2),(9,-2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P6Cases2092

namespace RootTable11P7Cases2092
def cs : List ℕ := [0,0,1,4,12]
def g0 : Cell := ⟨cs,0,[16,8,0,16,0]⟩
theorem obstruct0 : ext cs 0 [16] := from_short cs 0 [16] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [16] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[8,16,0,16,0]⟩
theorem obstruct1 : ext cs 0 [8] := from_short cs 0 [8] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell1 : OrientedCell g1 := no_cell g1 [8] (by decide +kernel) obstruct1
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[16,8,0,16,0],[8,16,0,16,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl
  · exact cell0
  · exact cell1
end RootTable11P7Cases2092

namespace RootTable11P8Cases2092
def cs : List ℕ := [0,0,1,17]
def g0 : Cell := ⟨cs,0,[2,0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E11P8G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P8Cases2092

namespace RootTable11P9Cases2092
def cs : List ℕ := [0,0,1,18]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[3]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P9Cases2092

namespace RootTable11P10Cases2092
def cs : List ℕ := [0,0,2,4,12]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,-1),(5,2),(6,-2),(7,-1),(9,-2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P10Cases2092

namespace RootTable11P11Cases2092
def cs : List ℕ := [0,0,2,17]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,-1),(5,2),(7,-1),(8,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P11Cases2092

namespace RootTable11Group02092
def entries : List (List ℕ × ℕ) := [([0,0,0,0,24],0),([0,0,0,0,25],0),([0,0,0,1,16],0),([0,0,0,2,16],0),([0,0,0,4,14],0),([0,0,0,5,12],0),([0,0,0,6,12],0),([0,0,1,4,12],0),([0,0,1,17],0),([0,0,1,18],0),([0,0,2,4,12],0),([0,0,2,17],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P0Cases2092.verified
  · exact RootTable11P1Cases2092.verified
  · exact RootTable11P2Cases2092.verified
  · exact RootTable11P3Cases2092.verified
  · exact RootTable11P4Cases2092.verified
  · exact RootTable11P5Cases2092.verified
  · exact RootTable11P6Cases2092.verified
  · exact RootTable11P7Cases2092.verified
  · exact RootTable11P8Cases2092.verified
  · exact RootTable11P9Cases2092.verified
  · exact RootTable11P10Cases2092.verified
  · exact RootTable11P11Cases2092.verified
end RootTable11Group02092

namespace RootStatic2092.E11P15G2
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[0,0,4,4,4,4],0,[2,0,24,32,32,0]⟩
def cut : Box := ⟨12,#[1,1,1,1,1,1,1,1,1,1],#[0,1,1,1,1,1,0,0,0,0],#[2,3,3,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P15G2

namespace RootStatic2092.E11P18G3
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[0,0,4,5,5],0,[2,0,24,0,0]⟩
def cut : Box := ⟨12,#[2,2,1,2,1,2,1],#[0,0,0,0,1,0,1],#[2,3,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P18G3

namespace RootStatic2092.E11P23G2
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[0,0,6,15],0,[2,0,8,0]⟩
def cut : Box := ⟨12,#[1,1,1,1,2],#[0,1,1,1,0],#[2,3,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P23G2

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P12Cases2092
def cs : List ℕ := [0,0,2,18]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[3]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P12Cases2092

namespace RootTable11P13Cases2092
def cs : List ℕ := [0,0,3,24]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P13Cases2092

namespace RootTable11P14Cases2092
def cs : List ℕ := [0,0,3,25]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P14Cases2092

namespace RootTable11P15Cases2092
def cs : List ℕ := [0,0,4,4,4,4]
def g0 : Cell := ⟨cs,0,[4,8,16,32,32,0]⟩
theorem obstruct0 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [4] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[4,4,0,48,32,0]⟩
theorem cell1 : OrientedCell g1 := no_cell g1 [4] (by decide +kernel) obstruct0
def g2 : Cell := ⟨cs,0,[2,0,24,32,32,0]⟩
theorem cell2 : OrientedCell g2 := RootStatic2092.E11P15G2.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[4,8,16,32,32,0],[4,4,0,48,32,0],[2,0,24,32,32,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
end RootTable11P15Cases2092

namespace RootTable11P16Cases2092
def cs : List ℕ := [0,0,4,4,7]
def g0 : Cell := ⟨cs,0,[4,8,8,0,0]⟩
theorem obstruct0 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [4] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[4,8,8,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P16Cases2092

namespace RootTable11P17Cases2092
def cs : List ℕ := [0,0,4,4,8]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,-1),(2,2),(3,-1),(4,-2),(5,-1),(6,-2),(7,-1),(8,-2),(9,2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P17Cases2092

namespace RootTable11P18Cases2092
def cs : List ℕ := [0,0,4,5,5]
def g0 : Cell := ⟨cs,0,[8,4,16,0,0]⟩
theorem obstruct0 : ext cs 0 [8] := from_short cs 0 [8] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [8] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[4,8,16,0,0]⟩
theorem obstruct1 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell1 : OrientedCell g1 := no_cell g1 [4] (by decide +kernel) obstruct1
def g2 : Cell := ⟨cs,0,[4,4,0,16,0]⟩
theorem cell2 : OrientedCell g2 := no_cell g2 [4] (by decide +kernel) obstruct1
def g3 : Cell := ⟨cs,0,[2,0,24,0,0]⟩
theorem cell3 : OrientedCell g3 := RootStatic2092.E11P18G3.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[8,4,16,0,0],[4,8,16,0,0],[4,4,0,16,0],[2,0,24,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
end RootTable11P18Cases2092

namespace RootTable11P19Cases2092
def cs : List ℕ := [0,0,4,5,6]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,-1),(4,-2),(5,-1),(7,-2),(8,-2),(9,2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P19Cases2092

namespace RootTable11P20Cases2092
def cs : List ℕ := [0,0,4,6,6]
def g0 : Cell := ⟨cs,0,[8,4,16,0,0]⟩
theorem obstruct0 : ext cs 0 [8] := from_short cs 0 [8] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [8] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[4,8,16,0,0]⟩
theorem obstruct1 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell1 : OrientedCell g1 := no_cell g1 [4] (by decide +kernel) obstruct1
def g2 : Cell := ⟨cs,0,[4,4,0,16,0]⟩
theorem cell2 : OrientedCell g2 := no_cell g2 [4] (by decide +kernel) obstruct1
def g3 : Cell := ⟨cs,0,[2,0,24,0,0]⟩
theorem obstruct2 : ext cs 0 [2] := from_short cs 0 [2] (.localRow ((satellites cs)[3]'(by decide +kernel)) false) (by decide +kernel)
theorem cell3 : OrientedCell g3 := no_cell g3 [2] (by decide +kernel) obstruct2
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[8,4,16,0,0],[4,8,16,0,0],[4,4,0,16,0],[2,0,24,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
end RootTable11P20Cases2092

namespace RootTable11P21Cases2092
def cs : List ℕ := [0,0,4,21]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,-1),(2,2),(3,-1),(4,-2),(5,-1),(6,-2),(7,2),(8,-2),(9,-1),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P21Cases2092

namespace RootTable11P22Cases2092
def cs : List ℕ := [0,0,5,15]
def g0 : Cell := ⟨cs,0,[8,4,0,0]⟩
theorem obstruct0 : ext cs 0 [8] := from_short cs 0 [8] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [8] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[4,8,0,0]⟩
theorem obstruct1 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem cell1 : OrientedCell g1 := no_cell g1 [4] (by decide +kernel) obstruct1
def g2 : Cell := ⟨cs,0,[2,0,8,0]⟩
theorem obstruct2 : ext cs 0 [2] := from_short cs 0 [2] (.localRow ((satellites cs)[3]'(by decide +kernel)) false) (by decide +kernel)
theorem cell2 : OrientedCell g2 := no_cell g2 [2] (by decide +kernel) obstruct2
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[8,4,0,0],[4,8,0,0],[2,0,8,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
end RootTable11P22Cases2092

namespace RootTable11P23Cases2092
def cs : List ℕ := [0,0,6,15]
def g0 : Cell := ⟨cs,0,[8,4,0,0]⟩
theorem obstruct0 : ext cs 0 [8] := from_short cs 0 [8] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [8] (by decide +kernel) obstruct0
def g1 : Cell := ⟨cs,0,[4,8,0,0]⟩
theorem obstruct1 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell1 : OrientedCell g1 := no_cell g1 [4] (by decide +kernel) obstruct1
def g2 : Cell := ⟨cs,0,[2,0,8,0]⟩
theorem cell2 : OrientedCell g2 := RootStatic2092.E11P23G2.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[8,4,0,0],[4,8,0,0],[2,0,8,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
end RootTable11P23Cases2092

namespace RootTable11Group12092
def entries : List (List ℕ × ℕ) := [([0,0,2,18],0),([0,0,3,24],0),([0,0,3,25],0),([0,0,4,4,4,4],0),([0,0,4,4,7],0),([0,0,4,4,8],0),([0,0,4,5,5],0),([0,0,4,5,6],0),([0,0,4,6,6],0),([0,0,4,21],0),([0,0,5,15],0),([0,0,6,15],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P12Cases2092.verified
  · exact RootTable11P13Cases2092.verified
  · exact RootTable11P14Cases2092.verified
  · exact RootTable11P15Cases2092.verified
  · exact RootTable11P16Cases2092.verified
  · exact RootTable11P17Cases2092.verified
  · exact RootTable11P18Cases2092.verified
  · exact RootTable11P19Cases2092.verified
  · exact RootTable11P20Cases2092.verified
  · exact RootTable11P21Cases2092.verified
  · exact RootTable11P22Cases2092.verified
  · exact RootTable11P23Cases2092.verified
end RootTable11Group12092

namespace RootStatic2092.E11P29G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[0,0,38],0,[2,0,0]⟩
def cut : Box := ⟨12,#[1,1,1,2],#[0,1,1,0],#[2,3,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P29G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P24Cases2092
def cs : List ℕ := [0,0,7,7]
def g0 : Cell := ⟨cs,0,[2,0,0,0]⟩
theorem obstruct0 : ext cs 0 [2] := from_short cs 0 [2] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P24Cases2092

namespace RootTable11P25Cases2092
def cs : List ℕ := [0,0,7,8]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[3]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P25Cases2092

namespace RootTable11P26Cases2092
def cs : List ℕ := [0,0,8,8]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P26Cases2092

namespace RootTable11P27Cases2092
def cs : List ℕ := [0,0,11,12]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P27Cases2092

namespace RootTable11P28Cases2092
def cs : List ℕ := [0,0,33]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P28Cases2092

namespace RootTable11P29Cases2092
def cs : List ℕ := [0,0,38]
def g0 : Cell := ⟨cs,0,[2,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E11P29G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P29Cases2092

namespace RootTable11P30Cases2092
def cs : List ℕ := [0,1,1,14]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P30Cases2092

namespace RootTable11P31Cases2092
def cs : List ℕ := [0,1,2,14]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P31Cases2092

namespace RootTable11P32Cases2092
def cs : List ℕ := [0,1,3,16]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P32Cases2092

namespace RootTable11P33Cases2092
def cs : List ℕ := [0,1,4,4,5]
def g0 : Cell := ⟨cs,0,[4,0,8,16,0]⟩
theorem obstruct0 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [4] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[4,0,8,16,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P33Cases2092

namespace RootTable11P34Cases2092
def cs : List ℕ := [0,1,4,4,6]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,-1),(2,2),(3,-2),(4,-2),(5,-1),(6,-2),(7,-1),(8,-2),(9,2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P34Cases2092

namespace RootTable11P35Cases2092
def cs : List ℕ := [0,1,4,15]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-1),(2,1),(3,-1),(4,-1),(6,-1),(7,-1),(8,-1),(9,1),(10,-1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P35Cases2092

namespace RootTable11Group22092
def entries : List (List ℕ × ℕ) := [([0,0,7,7],0),([0,0,7,8],0),([0,0,8,8],0),([0,0,11,12],0),([0,0,33],0),([0,0,38],0),([0,1,1,14],0),([0,1,2,14],0),([0,1,3,16],0),([0,1,4,4,5],0),([0,1,4,4,6],0),([0,1,4,15],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P24Cases2092.verified
  · exact RootTable11P25Cases2092.verified
  · exact RootTable11P26Cases2092.verified
  · exact RootTable11P27Cases2092.verified
  · exact RootTable11P28Cases2092.verified
  · exact RootTable11P29Cases2092.verified
  · exact RootTable11P30Cases2092.verified
  · exact RootTable11P31Cases2092.verified
  · exact RootTable11P32Cases2092.verified
  · exact RootTable11P33Cases2092.verified
  · exact RootTable11P34Cases2092.verified
  · exact RootTable11P35Cases2092.verified
end RootTable11Group22092

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P36Cases2092
def cs : List ℕ := [0,1,5,7]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P36Cases2092

namespace RootTable11P37Cases2092
def cs : List ℕ := [0,1,5,8]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P37Cases2092

namespace RootTable11P38Cases2092
def cs : List ℕ := [0,1,6,7]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P38Cases2092

namespace RootTable11P39Cases2092
def cs : List ℕ := [0,1,6,8]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P39Cases2092

namespace RootTable11P40Cases2092
def cs : List ℕ := [0,1,28]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P40Cases2092

namespace RootTable11P41Cases2092
def cs : List ℕ := [0,2,2,14]
def g0 : Cell := ⟨cs,0,[8,0,0,0]⟩
theorem obstruct0 : ext cs 0 [8] := from_linear cs 0 [8] (.modulo 2 [(1,1),(3,1),(5,1)]) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [8] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[8,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P41Cases2092

namespace RootTable11P42Cases2092
def cs : List ℕ := [0,2,3,16]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P42Cases2092

namespace RootTable11P43Cases2092
def cs : List ℕ := [0,2,4,4,5]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(1,-1),(3,2),(4,-2),(5,-1),(6,-2),(7,-1),(9,-2),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P43Cases2092

namespace RootTable11P44Cases2092
def cs : List ℕ := [0,2,4,4,6]
def g0 : Cell := ⟨cs,0,[4,0,8,16,0]⟩
theorem obstruct0 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [4] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[4,0,8,16,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P44Cases2092

namespace RootTable11P45Cases2092
def cs : List ℕ := [0,2,4,15]
def g0 : Cell := ⟨cs,0,[4,0,8,0]⟩
theorem obstruct0 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [4] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[4,0,8,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P45Cases2092

namespace RootTable11P46Cases2092
def cs : List ℕ := [0,2,5,7]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P46Cases2092

namespace RootTable11P47Cases2092
def cs : List ℕ := [0,2,5,8]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P47Cases2092

namespace RootTable11Group32092
def entries : List (List ℕ × ℕ) := [([0,1,5,7],0),([0,1,5,8],0),([0,1,6,7],0),([0,1,6,8],0),([0,1,28],0),([0,2,2,14],0),([0,2,3,16],0),([0,2,4,4,5],0),([0,2,4,4,6],0),([0,2,4,15],0),([0,2,5,7],0),([0,2,5,8],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P36Cases2092.verified
  · exact RootTable11P37Cases2092.verified
  · exact RootTable11P38Cases2092.verified
  · exact RootTable11P39Cases2092.verified
  · exact RootTable11P40Cases2092.verified
  · exact RootTable11P41Cases2092.verified
  · exact RootTable11P42Cases2092.verified
  · exact RootTable11P43Cases2092.verified
  · exact RootTable11P44Cases2092.verified
  · exact RootTable11P45Cases2092.verified
  · exact RootTable11P46Cases2092.verified
  · exact RootTable11P47Cases2092.verified
end RootTable11Group32092

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P48Cases2092
def cs : List ℕ := [0,2,6,7]
def g0 : Cell := ⟨cs,0,[4,0,0,0]⟩
theorem obstruct0 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [4] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[4,0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P48Cases2092

namespace RootTable11P49Cases2092
def cs : List ℕ := [0,2,6,8]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,-1),(2,2),(3,-1),(4,-2),(5,-1),(6,-2),(7,2),(8,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P49Cases2092

namespace RootTable11P50Cases2092
def cs : List ℕ := [0,2,28]
def g0 : Cell := ⟨cs,0,[4,0,0]⟩
theorem obstruct0 : ext cs 0 [4] := from_short cs 0 [4] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [4] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[4,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P50Cases2092

namespace RootTable11P51Cases2092
def cs : List ℕ := [0,3,4,14]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P51Cases2092

namespace RootTable11P52Cases2092
def cs : List ℕ := [0,3,5,12]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P52Cases2092

namespace RootTable11P53Cases2092
def cs : List ℕ := [0,3,6,12]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P53Cases2092

namespace RootTable11P54Cases2092
def cs : List ℕ := [0,4,5,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨3,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P54Cases2092

namespace RootTable11P55Cases2092
def cs : List ℕ := [0,4,6,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨3,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P55Cases2092

namespace RootTable11P56Cases2092
def cs : List ℕ := [0,5,19]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P56Cases2092

namespace RootTable11P57Cases2092
def cs : List ℕ := [0,6,19]
def g0 : Cell := ⟨cs,0,[2,0,0]⟩
theorem obstruct0 : ext cs 0 [2] := from_short cs 0 [2] (.localRow ((satellites cs)[0]'(by decide +kernel)) true) (by decide +kernel)
theorem cell0 : OrientedCell g0 := no_cell g0 [2] (by decide +kernel) obstruct0
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P57Cases2092

namespace RootTable11P58Cases2092
def cs : List ℕ := [0,9,14]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P58Cases2092

namespace RootTable11P59Cases2092
def cs : List ℕ := [0,11,15]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P59Cases2092

namespace RootTable11Group42092
def entries : List (List ℕ × ℕ) := [([0,2,6,7],0),([0,2,6,8],0),([0,2,28],0),([0,3,4,14],0),([0,3,5,12],0),([0,3,6,12],0),([0,4,5,11],0),([0,4,6,11],0),([0,5,19],0),([0,6,19],0),([0,9,14],0),([0,11,15],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P48Cases2092.verified
  · exact RootTable11P49Cases2092.verified
  · exact RootTable11P50Cases2092.verified
  · exact RootTable11P51Cases2092.verified
  · exact RootTable11P52Cases2092.verified
  · exact RootTable11P53Cases2092.verified
  · exact RootTable11P54Cases2092.verified
  · exact RootTable11P55Cases2092.verified
  · exact RootTable11P56Cases2092.verified
  · exact RootTable11P57Cases2092.verified
  · exact RootTable11P58Cases2092.verified
  · exact RootTable11P59Cases2092.verified
end RootTable11Group42092

namespace RootWindowCases2092.E11P63G0
open RootWindow2092 RootAtlas2092 RootBox2092 RootFlat2092 RootCount2092 RootDynamic2092
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
def cell : Cell := ⟨[1,1,4,4,4],0,[0,0,24,16,0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3,4],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1)),(6,(.choice 4 1))],[(0,.never),(1,.never)],[0,1,2]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0)),(6,(.choice 4 0))],[(0,.never),(1,.never)],[0,1,3]⟩,⟨2,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,2,3]⟩,⟨3,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[1,2,3]⟩,⟨4,false,true,[(2,.never),(3,.never),(4,.never),(5,.always),(6,.always)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[4]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.always),(5,.never),(6,.always)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[4]⟩,⟨6,false,true,[(2,.never),(3,.never),(4,.always),(5,.always),(6,.never)],[(0,(.choice 4 1)),(1,(.choice 4 0))],[4]⟩],[(.leaf 0 0 3),(.leaf 1 1 3),(.leaf 2 2 3),(.leaf 3 3 3),(.leaf 4 4 1),(.switch 5 0),(.switch 6 1),(.switch 7 2),(.switch 8 3),(.switch 9 4)],#[0,0,0,0,0,1,0,0,0,0],#[3,3,3,3,1,1,1,1,1,1],#[⟨[0,2,3],3⟩,⟨[],0⟩,⟨[1,2,3],3⟩,⟨[],0⟩,⟨[],0⟩,⟨[4],1⟩,⟨[],0⟩,⟨[4],1⟩,⟨[],0⟩,⟨[4],1⟩,⟨[0,1],0⟩]⟩
def cuts : Array Box := #[⟨4,#[0,0,0,3,1],#[0,0,0,2,0],#[2,3,3,3,3]⟩,⟨4,#[0,0,1,2,1],#[0,0,1,1,0],#[2,3,3,3,3]⟩,⟨4,#[0,0,2,1,1],#[0,0,1,1,0],#[2,3,3,3,3]⟩,⟨8,#[0,0,3,0,1],#[0,0,2,0,0],#[2,1,3,3,3]⟩,⟨13,#[0,0,3,0,1],#[0,0,3,0,0],#[2,2,1,1,3]⟩,⟨112,#[0,0,3,0,1],#[0,0,0,0,1],#[2,2,1,2,3]⟩,⟨112,#[0,0,3,0,1],#[0,0,0,0,1],#[2,2,2,1,3]⟩,⟨125,#[0,0,3,0,1],#[0,0,3,0,1],#[2,2,2,2,3]⟩]
def sys := numeric view cuts
def data0 : Window := #[(0,0),(0,0),(0,0),(3,3),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data1 : Reasons := #[(none,none),(none,none),(none,none),((some 0),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data2 : Tree := (.tighten data0 data1 (.box 0))
def data3 : Window := #[(0,0),(0,0),(1,1),(2,2),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data4 : Reasons := #[(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data5 : Tree := (.tighten data3 data4 (.box 1))
def data6 : Window := #[(0,0),(0,0),(0,1),(2,3),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data7 : Tree := (.tighten data6 data1 (.branch 2 0 data2 data5))
def data8 : Window := #[(0,0),(0,0),(2,2),(1,1),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data9 : Tree := (.tighten data8 data1 (.box 2))
def data10 : Tree := (.box 3)
def data11 : Tree := (.box 4)
def data12 : Tree := (.box 5)
def data13 : Tree := (.branch 8 0 data11 data12)
def data14 : Tree := (.box 6)
def data15 : Tree := (.box 7)
def data16 : Tree := (.branch 8 0 data14 data15)
def data17 : Tree := (.branch 7 0 data13 data16)
def data18 : Window := #[(0,0),(0,0),(3,3),(0,0),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data19 : Tree := (.tighten data18 data4 (.branch 6 0 data10 data17))
def data20 : Window := #[(0,0),(0,0),(2,3),(0,1),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data21 : Tree := (.tighten data20 data4 (.branch 2 2 data9 data19))
def data22 : Window := #[(0,0),(0,0),(0,3),(0,3),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data23 : Reasons := #[(none,(some 10)),(none,(some 10)),(none,none),(none,none),((some 5),none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data24 : Tree := (.tighten data22 data23 (.branch 2 1 data7 data21))
theorem good : OrientedCell cell := by
  apply of_settled cell
  apply RootFlat2092.settled cell view (by decide +kernel) cuts (by decide +kernel)
  intro x h
  exact RootWindow2092.sound sys x h data24 (initial sys) h.1 (by decide +kernel)
end RootWindowCases2092.E11P63G0

namespace RootWindowCases2092.E11P66G0
open RootWindow2092 RootAtlas2092 RootBox2092 RootFlat2092 RootCount2092 RootDynamic2092
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
def cell : Cell := ⟨[1,1,5,5],0,[0,0,8,0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1))],[(0,.never),(1,.never)],[0,1,2,3,4,5,6,7,8,9]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0))],[(0,.never),(1,.never)],[0,1,2,3,10,11,12,13,14,15]⟩,⟨2,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,4,5,6,10,11,12]⟩,⟨3,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[1,4,7,8,10,13,14]⟩,⟨4,false,true,[(2,.never),(3,.never),(4,.never),(5,.always)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[2,5,7,9,11,13,15]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.always),(5,.never)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[3,6,8,9,12,14,15]⟩],[(.leaf 0 0 3),(.leaf 1 1 3),(.leaf 2 2 2),(.leaf 3 3 2),(.leaf 4 4 3),(.leaf 5 5 2),(.leaf 6 6 2),(.leaf 7 7 2),(.leaf 8 8 2),(.leaf 9 9 2),(.leaf 10 10 3),(.leaf 11 11 2),(.leaf 12 12 2),(.leaf 13 13 2),(.leaf 14 14 2),(.leaf 15 15 2),(.switch 16 0),(.switch 17 1),(.switch 18 2),(.switch 19 3)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],#[3,3,2,2,3,2,2,2,2,2,3,2,2,2,2,2,1,1,1,1],#[⟨[0,4,5,6,10,11,12],3⟩,⟨[],0⟩,⟨[1,4,7,8,10,13,14],3⟩,⟨[],0⟩,⟨[2,5,7,9,11,13,15],2⟩,⟨[],0⟩,⟨[3,6,8,9,12,14,15],2⟩,⟨[],0⟩,⟨[0,1,2,3],0⟩]⟩
def cuts : Array Box := #[⟨4,#[0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1],#[0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,1,1,1,1,0,1,0,1,1,1,0],#[0,0,0,0,0,0,1,0,0,0,1,0,1,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,1,0,0,1,0,1,1,0,0,1,0],#[0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,0,1,1,1,1,1,1,1,1,1],#[0,0,0,0,1,0,0,0,0,0,0,1,1,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,1,1,1,1,1,1,0,1,1,1],#[0,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0],#[0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,1,0,0,1,1,1,0,1,1,1,1],#[0,0,0,0,0,1,0,0,0,0,1,0,1,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,1,1,0,0,0,0,0,0,1,1,0],#[0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,1,1,0,1,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,1,0,1,1,0,0,0,1,0,1,0],#[0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,1,1,1,0,0,0,0,0,0,1,0],#[0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,1,1,1,1,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,1,1,1,1,1,0,0,0,0,0,0,0],#[0,0,0,0,1,0,1,1,1,0,0,0,0,0,0,0],#[2,2,1,1]⟩,⟨61,#[0,0,0,0,1,1,1,1,1,0,0,0,0,0,0,0],#[0,0,0,0,1,1,1,1,1,0,0,0,0,0,0,0],#[2,2,1,2]⟩,⟨61,#[0,0,0,0,1,1,1,1,1,0,0,0,0,0,0,0],#[0,0,0,0,1,1,1,1,1,0,0,0,0,0,0,0],#[2,2,2,3]⟩,⟨4,#[0,0,0,0,1,1,0,0,1,0,0,1,0,0,1,0],#[0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,0,0,0,1,1,2,0,1,1,1,1],#[0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,0,0,0,1,1,2,1,0,1,1,1],#[0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,0,1,0,1,1,2,0,0,1,1,1],#[0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,0,0,1,1,0,1,2,1,1,0,0,1],#[0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,1,0,1,1,1,2,0,0,1,1,1],#[0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,0,0,0,0,1,3,0,0,0,0,1],#[0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,0,0,0,1,2,0,0,0,0,1],#[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,1,0,1,0,1,0,1,2,1,0],#[0,0,0,0,0,0,1,0,0,0,1,0,1,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,0,1,0,0,1,0,2,2,0,0],#[0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,0,1,2,0,0,1,0,2,0,0,0],#[0,0,0,0,0,0,1,0,0,0,1,0,1,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,1,2,0,0,0,0,2,0,0,0],#[0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,0,2,1,0,0,1,0,0,2,0,0],#[0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,0,2,0,0,0,0,0,0,2,0,0],#[0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,0,2,1,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,0,2,2,0,0,1,0,0,0,0,0],#[0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,0,2,2,0,0,0,0,0,0,0,0],#[0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,1,0,2,2,0,0,0,0,0,0,0,0],#[0,0,0,0,1,0,1,2,0,0,0,0,0,0,0,0],#[2,2,1,1]⟩,⟨61,#[0,0,0,0,1,0,2,2,0,0,0,0,0,0,0,0],#[0,0,0,0,1,0,2,2,0,0,0,0,0,0,0,0],#[2,2,1,2]⟩,⟨61,#[0,0,0,0,1,0,2,2,0,0,0,0,0,0,0,0],#[0,0,0,0,1,0,2,2,0,0,0,0,0,0,0,0],#[2,2,2,3]⟩,⟨4,#[0,0,0,0,1,1,0,1,0,0,1,1,0,1,2,0],#[0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,0,0,1,0,1,2,0,0,2,0],#[0,0,0,0,1,0,0,0,0,0,1,1,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,1,0,0,2,0,1,2,0,0,0,0],#[0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,1,0,0,2,0,0,2,0,0,0,0],#[0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,2,0,0,1,0,1,0,0,0,2,0],#[0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,2,0,0,0,0,0,0,0,0,2,0],#[0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,2,0,0,1,0,0,0,0,0,1,0],#[0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,0,2,0,0,2,0,1,0,0,0,0,0],#[0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,1,2,0,0,2,0,0,0,0,0,0,0],#[0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,1,2,0,0,2,0,0,0,0,0,0,0],#[0,0,0,0,1,1,0,0,2,0,0,0,0,0,0,0],#[2,2,1,1]⟩,⟨61,#[0,0,0,0,1,2,0,0,2,0,0,0,0,0,0,0],#[0,0,0,0,1,2,0,0,2,0,0,0,0,0,0,0],#[2,2,1,2]⟩,⟨61,#[0,0,0,0,1,2,0,0,2,0,0,0,0,0,0,0],#[0,0,0,0,1,2,0,0,2,0,0,0,0,0,0,0],#[2,2,2,3]⟩,⟨4,#[0,0,0,0,2,0,0,0,1,1,0,1,1,1,1,1],#[0,0,0,0,1,0,0,0,0,0,0,1,1,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,2,0,1,0,0,1,0,0,0,1,0,1],#[0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,2,0,0,1,0,1,0,0,1,0,0,1],#[0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,2,0,1,1,0,0,0,0,0,0,0,1],#[0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,2,0,1,1,0,0,0,0,0,0,0,1],#[0,0,0,0,2,0,1,1,0,0,0,0,0,0,0,0],#[2,2,1,3]⟩,⟨61,#[0,0,0,0,2,0,1,1,0,0,0,0,0,0,0,1],#[0,0,0,0,2,0,1,1,0,0,0,0,0,0,0,0],#[2,2,2,3]⟩,⟨8,#[0,0,0,0,2,0,1,1,0,1,0,0,0,0,0,0],#[0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,2,0,1,1,0,1,0,0,0,0,0,0],#[0,0,0,0,2,0,0,1,0,1,0,0,0,0,0,0],#[2,2,1,1]⟩,⟨61,#[0,0,0,0,2,0,1,1,0,1,0,0,0,0,0,0],#[0,0,0,0,2,0,1,1,0,1,0,0,0,0,0,0],#[2,2,1,2]⟩,⟨61,#[0,0,0,0,2,0,1,1,0,1,0,0,0,0,0,0],#[0,0,0,0,2,0,1,1,0,1,0,0,0,0,0,0],#[2,2,2,3]⟩,⟨8,#[0,0,0,0,2,1,0,0,0,1,0,0,0,0,1,1],#[0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,2,1,0,0,1,0,0,0,0,0,0,1],#[0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,2,1,0,0,1,0,0,0,0,0,0,1],#[0,0,0,0,2,1,0,0,1,0,0,0,0,0,0,0],#[2,2,1,3]⟩,⟨61,#[0,0,0,0,2,1,0,0,1,0,0,0,0,0,0,1],#[0,0,0,0,2,1,0,0,1,0,0,0,0,0,0,0],#[2,2,2,3]⟩,⟨8,#[0,0,0,0,2,1,0,0,1,1,0,0,0,0,0,0],#[0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,2,1,0,0,1,1,0,0,0,0,0,0],#[0,0,0,0,2,0,0,0,1,1,0,0,0,0,0,0],#[2,2,1,1]⟩,⟨61,#[0,0,0,0,2,1,0,0,1,1,0,0,0,0,0,0],#[0,0,0,0,2,1,0,0,1,1,0,0,0,0,0,0],#[2,2,1,2]⟩,⟨61,#[0,0,0,0,2,1,0,0,1,1,0,0,0,0,0,0],#[0,0,0,0,2,1,0,0,1,1,0,0,0,0,0,0],#[2,2,2,3]⟩,⟨4,#[0,0,0,0,2,0,0,0,0,1,1,0,0,0,0,1],#[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,1],#[0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,1],#[0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,0],#[2,2,1,3]⟩,⟨61,#[0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,1],#[0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,0],#[2,2,2,3]⟩,⟨4,#[0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,2],#[0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,2],#[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,2],#[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,2],#[0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,2],#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0],#[2,2,1,3]⟩,⟨13,#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,2],#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0],#[2,2,2,1]⟩,⟨61,#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,2],#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0],#[2,2,2,2]⟩,⟨4,#[0,0,0,0,0,0,0,0,0,2,3,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,1,0,0,0,0,2,2,0,0,0,0,0],#[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨4,#[0,0,0,0,2,0,0,0,0,2,1,0,0,0,0,0],#[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0],#[2,3,3,3]⟩,⟨8,#[0,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0],#[0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],#[2,1,3,3]⟩,⟨13,#[0,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0],#[0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,0],#[2,2,1,1]⟩,⟨61,#[0,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0],#[0,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0],#[2,2,1,2]⟩,⟨61,#[0,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0],#[0,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0],#[2,2,2,3]⟩]
def sys := numeric view cuts
def data0 : Tree := (.box 0)
def data1 : Tree := (.box 1)
def data2 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(1,1),(0,0),(1,1),(1,1),(0,0),(0,0),(1,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data3 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data4 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0),(1,1),(0,0),(1,1),(1,1),(0,1),(0,0),(1,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data5 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 2),none),(none,none),((some 2),none),(none,none),(none,none),(none,none),((some 2),none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data6 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0),(0,1),(0,0),(0,1),(1,1),(0,1),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data7 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data8 : Tree := (.tighten data6 data7 (.tighten data4 data5 (.tighten data2 data3 (.box 2))))
def data9 : Tree := (.branch 11 0 data1 data8)
def data10 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0),(1,1),(0,0),(1,1),(0,0),(0,1),(0,0),(1,1),(1,1),(1,1),(0,1),(0,1),(0,1)]
def data11 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0),(0,1),(0,0),(0,1),(0,0),(0,1),(0,0),(0,1),(1,1),(1,1),(0,1),(0,1),(0,1)]
def data12 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data13 : Tree := (.tighten data11 data12 (.tighten data10 data5 (.empty 6)))
def data14 : Tree := (.branch 15 0 data9 data13)
def data15 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0),(1,1),(1,1),(1,1),(0,0),(0,1),(0,0),(1,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data16 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0),(0,1),(1,1),(0,1),(0,0),(0,1),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data17 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data18 : Tree := (.tighten data16 data17 (.tighten data15 data5 (.empty 6)))
def data19 : Tree := (.branch 9 0 data14 data18)
def data20 : Tree := (.branch 5 0 data0 data19)
def data21 : Tree := (.box 3)
def data22 : Tree := (.box 4)
def data23 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(1,1),(1,1),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data24 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 2),none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 2),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data25 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(1,1),(0,1),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data26 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 6)),(none,(some 6)),(none,(some 0)),(none,(some 0)),(none,none),(none,none),(none,(some 6)),(none,(some 6)),(none,none),(none,none),(none,none),(none,none)]
def data27 : Tree := (.tighten data25 data26 (.tighten data23 data24 (.box 5)))
def data28 : Tree := (.branch 12 0 data22 data27)
def data29 : Tree := (.branch 6 0 data21 data28)
def data30 : Tree := (.box 6)
def data31 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(0,0),(1,1),(0,1),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data32 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 2),none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 2),none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data33 : Tree := (.tighten data31 data32 (.empty 6))
def data34 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data35 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 2),none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data36 : Tree := (.tighten data34 data35 (.box 7))
def data37 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data38 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data39 : Tree := (.tighten data37 data38 (.box 8))
def data40 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data41 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data42 : Tree := (.tighten data40 data41 (.branch 8 0 data36 data39))
def data43 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(0,0),(0,1),(0,1),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data44 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data45 : Tree := (.tighten data43 data44 (.branch 13 0 data33 data42))
def data46 : Tree := (.branch 6 0 data30 data45)
def data47 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,0),(1,1),(0,1),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data48 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 0),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data49 : Tree := (.tighten data47 data48 (.box 9))
def data50 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data51 : Tree := (.tighten data50 data35 (.box 10))
def data52 : Tree := (.box 11)
def data53 : Tree := (.box 12)
def data54 : Tree := (.box 13)
def data55 : Tree := (.branch 19 0 data53 data54)
def data56 : Tree := (.box 14)
def data57 : Tree := (.branch 18 0 data55 data56)
def data58 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data59 : Tree := (.tighten data58 data38 (.branch 17 0 data52 data57))
def data60 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data61 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data62 : Tree := (.tighten data60 data61 (.branch 8 0 data51 data59))
def data63 : Tree := (.branch 6 0 data49 data62)
def data64 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,0),(1,1),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data65 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data66 : Tree := (.tighten data64 data65 (.empty 6))
def data67 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,1),(1,1),(0,1),(0,0),(0,1),(0,0),(0,1),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data68 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data69 : Tree := (.tighten data67 data68 (.branch 10 0 data63 data66))
def data70 : Tree := (.branch 7 0 data46 data69)
def data71 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,0),(0,0),(1,1),(0,0),(0,0),(1,1),(0,0),(0,0),(1,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data72 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,0),(0,0),(0,1),(0,0),(0,0),(1,1),(0,0),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data73 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,(some 4)),(none,none),(none,(some 4)),(none,(some 0)),(none,none),(none,(some 0)),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data74 : Tree := (.tighten data72 data73 (.tighten data71 data32 (.box 15)))
def data75 : Tree := (.branch 11 0 data70 data74)
def data76 : Tree := (.branch 5 0 data29 data75)
def data77 : Tree := (.branch 4 0 data20 data76)
def data78 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(2,2),(0,0),(1,1),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data79 : Tree := (.tighten data78 data48 (.box 16))
def data80 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(2,2),(1,1),(0,0),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data81 : Tree := (.tighten data80 data61 (.box 17))
def data82 : Tree := (.branch 11 0 data79 data81)
def data83 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(0,1),(2,2),(0,0),(0,0),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data84 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data85 : Tree := (.tighten data83 data84 (.box 18))
def data86 : Tree := (.branch 6 0 data82 data85)
def data87 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(0,0),(0,1),(2,2),(0,1),(0,1),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data88 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data89 : Tree := (.tighten data87 data88 (.box 19))
def data90 : Tree := (.branch 7 0 data86 data89)
def data91 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(0,1),(0,1),(2,2),(0,0),(0,0),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data92 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data93 : Tree := (.tighten data91 data92 (.box 20))
def data94 : Tree := (.branch 5 0 data90 data93)
def data95 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(3,3),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,1),(0,1),(0,1)]
def data96 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 4),none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 4),none),(none,none),(none,none),(none,none),(none,none)]
def data97 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(3,3),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data98 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,(some 0)),(none,(some 2)),(none,(some 2)),(none,none),(none,none),(none,(some 0)),(none,(some 0)),(none,(some 2)),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data99 : Tree := (.tighten data97 data98 (.tighten data95 data96 (.box 21)))
def data100 : Tree := (.branch 10 2 data94 data99)
def data101 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(1,1),(2,2),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,1),(0,1),(0,1)]
def data102 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,1),(2,2),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data103 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,(some 0)),(none,(some 2)),(none,(some 2)),(none,none),(none,(some 0)),(none,(some 0)),(none,(some 0)),(none,(some 2)),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data104 : Tree := (.tighten data102 data103 (.tighten data101 data96 (.box 22)))
def data105 : Tree := (.branch 4 0 data100 data104)
def data106 : Tree := (.branch 10 1 data77 data105)
def data107 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,1),(0,0),(0,1),(0,0),(0,1),(0,0),(0,1),(2,2),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data108 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,(some 4)),(none,(some 2)),(none,(some 4)),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data109 : Tree := (.tighten data107 data108 (.box 23))
def data110 : Tree := (.branch 13 1 data106 data109)
def data111 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,1),(0,0),(0,0),(0,1),(0,0),(2,2),(1,2),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data112 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 4),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data113 : Tree := (.tighten data111 data112 (.box 24))
def data114 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(1,1),(2,2),(0,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data115 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data116 : Tree := (.tighten data114 data115 (.empty 2))
def data117 : Tree := (.branch 11 0 data113 data116)
def data118 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(2,2),(0,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data119 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,(some 0)),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data120 : Tree := (.tighten data118 data119 (.empty 2))
def data121 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,0),(0,1),(0,0),(0,0),(0,1),(0,1),(2,2),(0,2),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data122 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 6)),(none,none),(none,(some 6)),(none,(some 6)),(none,(some 0)),(none,none),(none,none),(none,none),(none,(some 6)),(none,(some 6)),(none,none),(none,none),(none,none),(none,none)]
def data123 : Tree := (.tighten data121 data122 (.branch 5 0 data117 data120))
def data124 : Tree := (.branch 12 1 data110 data123)
def data125 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(2,2),(0,0),(0,0),(1,1),(0,0),(1,2),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data126 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 2),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data127 : Tree := (.tighten data125 data126 (.box 25))
def data128 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(2,2),(0,0),(0,0),(0,0),(0,0),(1,2),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data129 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data130 : Tree := (.tighten data128 data129 (.box 26))
def data131 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,1),(2,2),(0,0),(0,0),(0,1),(0,0),(1,2),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data132 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 6),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data133 : Tree := (.tighten data131 data132 (.branch 4 0 data127 data130))
def data134 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(2,2),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(1,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data135 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,(some 6)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data136 : Tree := (.tighten data134 data135 (.empty 0))
def data137 : Tree := (.branch 14 0 data133 data136)
def data138 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(2,2),(1,1),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data139 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,(some 6)),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data140 : Tree := (.tighten data138 data139 (.empty 0))
def data141 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,1),(2,2),(0,1),(0,0),(0,1),(0,0),(0,2),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data142 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,(some 4)),(none,(some 2)),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data143 : Tree := (.tighten data141 data142 (.branch 8 0 data137 data140))
def data144 : Tree := (.branch 7 1 data124 data143)
def data145 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(0,1),(0,0),(0,0),(1,1),(0,0),(0,0),(1,2),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data146 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 0),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data147 : Tree := (.tighten data145 data146 (.box 27))
def data148 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(2,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data149 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 2),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data150 : Tree := (.tighten data148 data149 (.box 28))
def data151 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(2,2),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data152 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data153 : Tree := (.tighten data151 data152 (.box 29))
def data154 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(2,2),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data155 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data156 : Tree := (.tighten data154 data155 (.branch 7 0 data150 data153))
def data157 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(2,2),(0,1),(0,0),(0,0),(0,1),(0,0),(0,0),(1,2),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data158 : Tree := (.tighten data157 data112 (.branch 4 0 data147 data156))
def data159 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(2,2),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data160 : Tree := (.tighten data159 data146 (.box 30))
def data161 : Tree := (.box 31)
def data162 : Tree := (.box 32)
def data163 : Tree := (.box 33)
def data164 : Tree := (.branch 19 0 data162 data163)
def data165 : Tree := (.box 34)
def data166 : Tree := (.branch 18 0 data164 data165)
def data167 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(2,2),(2,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data168 : Tree := (.tighten data167 data155 (.branch 17 0 data161 data166))
def data169 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(2,2),(2,2),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data170 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data171 : Tree := (.tighten data169 data170 (.branch 4 0 data160 data168))
def data172 : Tree := (.branch 7 1 data158 data171)
def data173 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(0,1),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data174 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data175 : Tree := (.tighten data173 data174 (.empty 2))
def data176 : Tree := (.branch 11 0 data172 data175)
def data177 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(2,2),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data178 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,(some 0)),(none,(some 0)),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data179 : Tree := (.tighten data177 data178 (.empty 2))
def data180 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(2,2),(0,2),(0,0),(0,0),(0,1),(0,1),(0,0),(0,2),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data181 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 6)),(none,(some 6)),(none,(some 0)),(none,none),(none,(some 6)),(none,none),(none,(some 6)),(none,(some 6)),(none,none),(none,none),(none,none),(none,none)]
def data182 : Tree := (.tighten data180 data181 (.branch 5 0 data176 data179))
def data183 : Tree := (.branch 6 1 data144 data182)
def data184 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,0),(0,1),(0,0),(0,0),(0,1),(0,1),(0,0),(0,1),(2,2),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data185 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 6)),(none,(some 2)),(none,(some 6)),(none,(some 6)),(none,(some 2)),(none,none),(none,(some 6)),(none,(some 2)),(none,none),(none,(some 6)),(none,none),(none,none),(none,none),(none,none)]
def data186 : Tree := (.tighten data184 data185 (.box 35))
def data187 : Tree := (.branch 14 1 data183 data186)
def data188 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,1),(0,0),(0,1),(2,2),(0,0),(0,0),(1,2),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data189 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 6),none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data190 : Tree := (.tighten data188 data189 (.box 36))
def data191 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(2,2),(1,1),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data192 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,(some 6)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data193 : Tree := (.tighten data191 data192 (.empty 2))
def data194 : Tree := (.branch 12 0 data190 data193)
def data195 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(0,0),(0,0),(2,2),(0,0),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data196 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,(some 0)),(none,none),(none,(some 6)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data197 : Tree := (.tighten data195 data196 (.empty 2))
def data198 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,1),(0,0),(0,1),(0,0),(0,1),(2,2),(0,1),(0,0),(0,2),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data199 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,(some 0)),(none,(some 4)),(none,none),(none,(some 4)),(none,(some 0)),(none,none),(none,(some 0)),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data200 : Tree := (.tighten data198 data199 (.branch 6 0 data194 data197))
def data201 : Tree := (.branch 11 1 data187 data200)
def data202 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(2,2),(0,0),(1,1),(1,2),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data203 : Tree := (.tighten data202 data126 (.box 37))
def data204 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0),(0,0),(2,2),(0,0),(0,0),(1,2),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data205 : Tree := (.tighten data204 data129 (.box 38))
def data206 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,0),(0,0),(2,2),(0,0),(0,1),(1,2),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data207 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 4),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data208 : Tree := (.tighten data206 data207 (.branch 4 0 data203 data205))
def data209 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(2,2),(0,0),(0,0),(0,1),(0,0),(1,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data210 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data211 : Tree := (.tighten data209 data210 (.empty 0))
def data212 : Tree := (.branch 13 0 data208 data211)
def data213 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(1,1),(2,2),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data214 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,(some 4)),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data215 : Tree := (.tighten data213 data214 (.empty 0))
def data216 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,0),(0,1),(2,2),(0,0),(0,1),(0,2),(0,0),(0,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data217 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 6)),(none,(some 2)),(none,none),(none,(some 6)),(none,(some 2)),(none,none),(none,(some 6)),(none,(some 2)),(none,(some 6)),(none,(some 6)),(none,none),(none,none),(none,none),(none,none)]
def data218 : Tree := (.tighten data216 data217 (.branch 7 0 data212 data215))
def data219 : Tree := (.branch 8 1 data201 data218)
def data220 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(0,1),(0,0),(1,1),(0,0),(0,0),(0,0),(1,2),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data221 : Tree := (.tighten data220 data146 (.box 39))
def data222 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(2,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data223 : Tree := (.tighten data222 data35 (.box 40))
def data224 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(2,2),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data225 : Tree := (.tighten data224 data38 (.box 41))
def data226 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(2,2),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data227 : Tree := (.tighten data226 data155 (.branch 8 0 data223 data225))
def data228 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(2,2),(0,0),(0,0),(0,1),(0,0),(0,1),(0,0),(0,0),(0,0),(1,2),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data229 : Tree := (.tighten data228 data189 (.branch 4 0 data221 data227))
def data230 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(2,2),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data231 : Tree := (.tighten data230 data146 (.box 42))
def data232 : Tree := (.box 43)
def data233 : Tree := (.box 44)
def data234 : Tree := (.box 45)
def data235 : Tree := (.branch 19 0 data233 data234)
def data236 : Tree := (.box 46)
def data237 : Tree := (.branch 18 0 data235 data236)
def data238 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(2,2),(0,0),(0,0),(2,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data239 : Tree := (.tighten data238 data155 (.branch 17 0 data232 data237))
def data240 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(2,2),(0,0),(0,0),(2,2),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data241 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 6)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data242 : Tree := (.tighten data240 data241 (.branch 4 0 data231 data239))
def data243 : Tree := (.branch 8 1 data229 data242)
def data244 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data245 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,(some 6)),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,(some 6)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data246 : Tree := (.tighten data244 data245 (.empty 2))
def data247 : Tree := (.branch 12 0 data243 data246)
def data248 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data249 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,(some 6)),(none,none),(none,(some 0)),(none,none),(none,(some 0)),(none,none),(none,(some 6)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data250 : Tree := (.tighten data248 data249 (.empty 2))
def data251 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(2,2),(0,1),(0,0),(0,2),(0,0),(0,1),(0,0),(0,1),(0,0),(0,2),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data252 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,(some 4)),(none,none),(none,(some 4)),(none,(some 0)),(none,(some 4)),(none,(some 0)),(none,(some 4)),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data253 : Tree := (.tighten data251 data252 (.branch 6 0 data247 data250))
def data254 : Tree := (.branch 5 1 data219 data253)
def data255 : Tree := (.box 47)
def data256 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(1,1),(0,0),(0,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(1,1),(0,1),(0,1),(0,1)]
def data257 : Tree := (.tighten data256 data96 (.empty 6))
def data258 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(1,1),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data259 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data260 : Tree := (.tighten data258 data259 (.box 48))
def data261 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(1,1),(0,0),(0,1),(0,1),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data262 : Tree := (.tighten data261 data84 (.branch 13 0 data257 data260))
def data263 : Tree := (.branch 6 0 data255 data262)
def data264 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(1,1),(0,0),(0,1),(0,0),(0,0),(1,1),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data265 : Tree := (.tighten data264 data48 (.box 49))
def data266 : Tree := (.box 50)
def data267 : Tree := (.box 51)
def data268 : Tree := (.box 52)
def data269 : Tree := (.branch 18 0 data267 data268)
def data270 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(1,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,1),(0,1),(0,1)]
def data271 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 4),none),(none,none),(none,none),(none,none),(none,none)]
def data272 : Tree := (.tighten data270 data271 (.branch 17 0 data266 data269))
def data273 : Tree := (.box 53)
def data274 : Tree := (.box 54)
def data275 : Tree := (.box 55)
def data276 : Tree := (.branch 19 0 data274 data275)
def data277 : Tree := (.box 56)
def data278 : Tree := (.branch 18 0 data276 data277)
def data279 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(1,1),(1,1),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data280 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data281 : Tree := (.tighten data279 data280 (.branch 17 0 data273 data278))
def data282 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(1,1),(1,1),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data283 : Tree := (.tighten data282 data61 (.branch 9 0 data272 data281))
def data284 : Tree := (.branch 6 0 data265 data283)
def data285 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data286 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data287 : Tree := (.tighten data285 data286 (.empty 6))
def data288 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,1),(1,1),(0,0),(0,1),(0,0),(0,1),(0,1),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data289 : Tree := (.tighten data288 data88 (.branch 11 0 data284 data287))
def data290 : Tree := (.branch 7 0 data263 data289)
def data291 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data292 : Tree := (.tighten data291 data35 (.box 57))
def data293 : Tree := (.box 58)
def data294 : Tree := (.box 59)
def data295 : Tree := (.box 60)
def data296 : Tree := (.branch 18 0 data294 data295)
def data297 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,1),(0,1),(0,1)]
def data298 : Tree := (.tighten data297 data271 (.branch 17 0 data293 data296))
def data299 : Tree := (.box 61)
def data300 : Tree := (.box 62)
def data301 : Tree := (.box 63)
def data302 : Tree := (.branch 19 0 data300 data301)
def data303 : Tree := (.box 64)
def data304 : Tree := (.branch 18 0 data302 data303)
def data305 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,0),(0,0),(1,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data306 : Tree := (.tighten data305 data280 (.branch 17 0 data299 data304))
def data307 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,0),(0,0),(1,1),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data308 : Tree := (.tighten data307 data38 (.branch 9 0 data298 data306))
def data309 : Tree := (.branch 8 0 data292 data308)
def data310 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data311 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,(some 4)),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data312 : Tree := (.tighten data310 data311 (.empty 6))
def data313 : Tree := (.branch 13 0 data309 data312)
def data314 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data315 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 2)),(none,(some 4)),(none,none),(none,none),(none,none),(none,(some 2)),(none,(some 2)),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data316 : Tree := (.tighten data314 data315 (.empty 6))
def data317 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,0),(0,1),(0,1),(0,1),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data318 : Tree := (.tighten data317 data92 (.branch 7 0 data313 data316))
def data319 : Tree := (.branch 5 0 data290 data318)
def data320 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,1),(0,1),(0,1)]
def data321 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data322 : Tree := (.tighten data321 data98 (.tighten data320 data96 (.box 65)))
def data323 : Tree := (.branch 10 0 data319 data322)
def data324 : Tree := (.box 66)
def data325 : Tree := (.box 67)
def data326 : Tree := (.box 68)
def data327 : Tree := (.branch 18 0 data325 data326)
def data328 : Window := #[(0,0),(0,0),(0,0),(0,0),(3,3),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,1),(0,1),(0,1)]
def data329 : Window := #[(0,0),(0,0),(0,0),(0,0),(3,3),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data330 : Tree := (.tighten data329 data103 (.tighten data328 data96 (.branch 17 0 data324 data327)))
def data331 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,3),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1)]
def data332 : Tree := (.tighten data331 data103 (.branch 4 2 data323 data330))
def data333 : Tree := (.branch 4 1 data254 data332)
def data334 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(3,3),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1)]
def data335 : Tree := (.tighten data334 data146 (.box 69))
def data336 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1)]
def data337 : Tree := (.tighten data336 data155 (.box 70))
def data338 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(2,3),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1)]
def data339 : Tree := (.tighten data338 data146 (.branch 4 0 data335 data337))
def data340 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1)]
def data341 : Tree := (.tighten data340 data146 (.box 71))
def data342 : Tree := (.box 72)
def data343 : Tree := (.box 73)
def data344 : Tree := (.box 74)
def data345 : Tree := (.box 75)
def data346 : Tree := (.branch 19 0 data344 data345)
def data347 : Tree := (.branch 18 0 data343 data346)
def data348 : Window := #[(0,0),(0,0),(0,0),(0,0),(3,3),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1)]
def data349 : Tree := (.tighten data348 data155 (.branch 17 0 data342 data347))
def data350 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,3),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1)]
def data351 : Tree := (.tighten data350 data155 (.branch 4 2 data341 data349))
def data352 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1)]
def data353 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,(some 6)),(none,(some 4)),(none,(some 6)),(none,(some 4)),(none,none),(none,(some 4)),(none,(some 6)),(none,(some 4)),(none,(some 6)),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data354 : Tree := (.tighten data352 data353 (.branch 4 1 data339 data351))
def data355 : Tree := (.branch 15 1 data333 data354)
def data356 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(3,3),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data357 : Tree := (.tighten data356 data146 (.box 76))
def data358 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(2,2),(2,2),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data359 : Tree := (.tighten data358 data155 (.box 77))
def data360 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(2,2),(2,3),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data361 : Tree := (.tighten data360 data146 (.branch 4 0 data357 data359))
def data362 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data363 : Tree := (.tighten data362 data146 (.box 78))
def data364 : Tree := (.box 79)
def data365 : Tree := (.box 80)
def data366 : Tree := (.box 81)
def data367 : Tree := (.branch 19 0 data365 data366)
def data368 : Tree := (.box 82)
def data369 : Tree := (.branch 18 0 data367 data368)
def data370 : Window := #[(0,0),(0,0),(0,0),(0,0),(3,3),(0,0),(0,0),(0,0),(0,0),(2,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data371 : Tree := (.tighten data370 data155 (.branch 17 0 data364 data369))
def data372 : Window := #[(0,0),(0,0),(0,0),(0,0),(2,3),(0,0),(0,0),(0,0),(0,0),(2,2),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data373 : Tree := (.tighten data372 data155 (.branch 4 2 data363 data371))
def data374 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,0),(0,0),(2,2),(0,3),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1)]
def data375 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 4)),(none,(some 6)),(none,(some 4)),(none,(some 6)),(none,none),(none,none),(none,(some 4)),(none,(some 6)),(none,(some 4)),(none,(some 6)),(none,(some 4)),(none,none),(none,none),(none,none),(none,none)]
def data376 : Tree := (.tighten data374 data375 (.branch 4 1 data361 data373))
def data377 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,3),(0,2),(0,2),(0,2),(0,2),(0,2),(0,3),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(0,1),(0,1),(0,1)]
def data378 : Reasons := #[(none,(some 8)),(none,(some 8)),(none,(some 8)),(none,(some 8)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data379 : Tree := (.tighten data377 data378 (.branch 9 1 data355 data376))
theorem good : OrientedCell cell := by
  apply of_settled cell
  apply RootFlat2092.settled cell view (by decide +kernel) cuts (by decide +kernel)
  intro x h
  exact RootWindow2092.sound sys x h data379 (initial sys) h.1 (by decide +kernel)
end RootWindowCases2092.E11P66G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P60Cases2092
def cs : List ℕ := [0,13,14]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(5,1),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P60Cases2092

namespace RootTable11P61Cases2092
def cs : List ℕ := [1,1,1,12]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable11P61Cases2092

namespace RootTable11P62Cases2092
def cs : List ℕ := [1,1,2,12]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P62Cases2092

namespace RootTable11P63Cases2092
def cs : List ℕ := [1,1,4,4,4]
def g0 : Cell := ⟨cs,0,[0,0,24,16,0]⟩
theorem cell0 : OrientedCell g0 := RootWindowCases2092.E11P63G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,24,16,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P63Cases2092

namespace RootTable11P64Cases2092
def cs : List ℕ := [1,1,4,7]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P64Cases2092

namespace RootTable11P65Cases2092
def cs : List ℕ := [1,1,4,8]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P65Cases2092

namespace RootTable11P66Cases2092
def cs : List ℕ := [1,1,5,5]
def g0 : Cell := ⟨cs,0,[0,0,8,0]⟩
theorem cell0 : OrientedCell g0 := RootWindowCases2092.E11P66G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,8,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P66Cases2092

namespace RootTable11P67Cases2092
def cs : List ℕ := [1,1,5,6]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[3]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P67Cases2092

namespace RootTable11P68Cases2092
def cs : List ℕ := [1,1,6,6]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P68Cases2092

namespace RootTable11P69Cases2092
def cs : List ℕ := [1,1,21]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P69Cases2092

namespace RootTable11P70Cases2092
def cs : List ℕ := [1,2,2,12]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P70Cases2092

namespace RootTable11P71Cases2092
def cs : List ℕ := [1,2,4,4,4]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,2),(1,-2),(2,-2),(3,2),(4,-2),(5,-1),(6,-2),(7,-1),(8,-2),(9,-1),(10,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P71Cases2092

namespace RootTable11Group52092
def entries : List (List ℕ × ℕ) := [([0,13,14],0),([1,1,1,12],0),([1,1,2,12],0),([1,1,4,4,4],0),([1,1,4,7],0),([1,1,4,8],0),([1,1,5,5],0),([1,1,5,6],0),([1,1,6,6],0),([1,1,21],0),([1,2,2,12],0),([1,2,4,4,4],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P60Cases2092.verified
  · exact RootTable11P61Cases2092.verified
  · exact RootTable11P62Cases2092.verified
  · exact RootTable11P63Cases2092.verified
  · exact RootTable11P64Cases2092.verified
  · exact RootTable11P65Cases2092.verified
  · exact RootTable11P66Cases2092.verified
  · exact RootTable11P67Cases2092.verified
  · exact RootTable11P68Cases2092.verified
  · exact RootTable11P69Cases2092.verified
  · exact RootTable11P70Cases2092.verified
  · exact RootTable11P71Cases2092.verified
end RootTable11Group52092

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P72Cases2092
def cs : List ℕ := [1,2,4,7]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P72Cases2092

namespace RootTable11P73Cases2092
def cs : List ℕ := [1,2,4,8]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P73Cases2092

namespace RootTable11P74Cases2092
def cs : List ℕ := [1,2,5,5]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P74Cases2092

namespace RootTable11P75Cases2092
def cs : List ℕ := [1,2,5,6]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P75Cases2092

namespace RootTable11P76Cases2092
def cs : List ℕ := [1,2,6,6]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,1),(1,-1),(2,-1),(3,1),(4,-1),(5,1),(6,-1),(7,1),(8,-1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P76Cases2092

namespace RootTable11P77Cases2092
def cs : List ℕ := [1,2,21]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P77Cases2092

namespace RootTable11P78Cases2092
def cs : List ℕ := [1,3,4,12]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P78Cases2092

namespace RootTable11P79Cases2092
def cs : List ℕ := [1,3,17]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P79Cases2092

namespace RootTable11P80Cases2092
def cs : List ℕ := [1,3,18]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P80Cases2092

namespace RootTable11P81Cases2092
def cs : List ℕ := [1,4,4,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨3,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P81Cases2092

namespace RootTable11P82Cases2092
def cs : List ℕ := [1,4,19]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P82Cases2092

namespace RootTable11P83Cases2092
def cs : List ℕ := [1,7,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P83Cases2092

namespace RootTable11Group62092
def entries : List (List ℕ × ℕ) := [([1,2,4,7],0),([1,2,4,8],0),([1,2,5,5],0),([1,2,5,6],0),([1,2,6,6],0),([1,2,21],0),([1,3,4,12],0),([1,3,17],0),([1,3,18],0),([1,4,4,11],0),([1,4,19],0),([1,7,11],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P72Cases2092.verified
  · exact RootTable11P73Cases2092.verified
  · exact RootTable11P74Cases2092.verified
  · exact RootTable11P75Cases2092.verified
  · exact RootTable11P76Cases2092.verified
  · exact RootTable11P77Cases2092.verified
  · exact RootTable11P78Cases2092.verified
  · exact RootTable11P79Cases2092.verified
  · exact RootTable11P80Cases2092.verified
  · exact RootTable11P81Cases2092.verified
  · exact RootTable11P82Cases2092.verified
  · exact RootTable11P83Cases2092.verified
end RootTable11Group62092

namespace RootStatic2092.E11P88G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[2,2,4,4,4],0,[0,0,24,16,0]⟩
def cut : Box := ⟨80,#[0,0,1,1,1,1,1,0,0,0,0,0,0,0],#[0,0,0,0,1,0,1,0,0,0,0,0,0,0],#[2,3,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[(.bound 1 [(10,1)]),(.bound 1 [(10,1)]),(.bound 1 [(3,-1),(7,1),(9,1)]),(.bound 3 [(1,1),(3,-2),(5,1),(7,1),(9,1)]),(.bound 2 [(3,-1),(7,1),(9,1)]),(.bound 1 [(1,-1),(7,1),(9,1)]),(.bound 2 [(1,-1),(5,1),(9,1)]),(.bound 2 [(1,-1),(7,1),(9,1)]),(.bound 2 [(1,-1),(7,1),(9,1)]),.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P88G0

namespace RootStatic2092.E11P92G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[2,2,5,6],0,[0,0,8,0]⟩
def cut : Box := ⟨4,#[0,0,0,0,1,1,0,1,1,3],#[0,0,0,0,1,0,0,1,0,2],#[2,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[(.bound 1 [(8,1)]),(.bound 1 [(8,1)]),(.bound 1 [(8,1)]),(.bound 2 [(0,1),(2,1),(4,-1),(8,1)]),(.bound 2 [(0,1),(2,1),(4,-1),(8,1)]),.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P92G0

namespace RootStatic2092.E11P93G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[2,2,6,6],0,[0,0,8,0]⟩
def cut : Box := ⟨48,#[0,0,1,1,1,1,1,1],#[0,0,0,0,0,0,1,1],#[2,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[(.bound 1 [(8,1)]),(.bound 1 [(8,1)]),(.bound 3 [(1,1),(3,1),(5,1),(7,-2)]),(.bound 3 [(1,1),(3,1),(5,-2),(7,1)]),(.bound 3 [(1,1),(3,-2),(5,1),(7,1)]),(.bound 3 [(1,-2),(3,1),(5,1),(7,1)]),.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P93G0

namespace RootStatic2092.E11P94G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[2,2,21],0,[0,0,0]⟩
def cut : Box := ⟨48,#[0,0,1,1,2,1,1],#[0,0,0,0,1,1,1],#[2,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[(.bound 1 [(8,1)]),(.bound 1 [(8,1)]),(.bound 1 [(1,1),(3,1),(5,-1)]),(.bound 1 [(3,-1),(5,1)]),(.bound 1 [(1,-1),(5,1)]),.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P94G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P84Cases2092
def cs : List ℕ := [1,8,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P84Cases2092

namespace RootTable11P85Cases2092
def cs : List ℕ := [1,9,12]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P85Cases2092

namespace RootTable11P86Cases2092
def cs : List ℕ := [1,12,13]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,1),(1,-1),(2,-1),(3,-1),(4,-1),(5,1),(6,-1),(7,1),(8,-1),(9,1),(10,-1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P86Cases2092

namespace RootTable11P87Cases2092
def cs : List ℕ := [2,2,2,12]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable11P87Cases2092

namespace RootTable11P88Cases2092
def cs : List ℕ := [2,2,4,4,4]
def g0 : Cell := ⟨cs,0,[0,0,24,16,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E11P88G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,24,16,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P88Cases2092

namespace RootTable11P89Cases2092
def cs : List ℕ := [2,2,4,7]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable11P89Cases2092

namespace RootTable11P90Cases2092
def cs : List ℕ := [2,2,4,8]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.bound [(0,-2),(1,-1),(2,2),(3,-1),(4,-2),(5,-1),(6,-2),(7,2),(8,-2)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P90Cases2092

namespace RootTable11P91Cases2092
def cs : List ℕ := [2,2,5,5]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[0]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P91Cases2092

namespace RootTable11P92Cases2092
def cs : List ℕ := [2,2,5,6]
def g0 : Cell := ⟨cs,0,[0,0,8,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E11P92G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,8,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P92Cases2092

namespace RootTable11P93Cases2092
def cs : List ℕ := [2,2,6,6]
def g0 : Cell := ⟨cs,0,[0,0,8,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E11P93G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,8,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P93Cases2092

namespace RootTable11P94Cases2092
def cs : List ℕ := [2,2,21]
def g0 : Cell := ⟨cs,0,[0,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E11P94G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P94Cases2092

namespace RootTable11P95Cases2092
def cs : List ℕ := [2,3,4,12]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P95Cases2092

namespace RootTable11Group72092
def entries : List (List ℕ × ℕ) := [([1,8,11],0),([1,9,12],0),([1,12,13],0),([2,2,2,12],0),([2,2,4,4,4],0),([2,2,4,7],0),([2,2,4,8],0),([2,2,5,5],0),([2,2,5,6],0),([2,2,6,6],0),([2,2,21],0),([2,3,4,12],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P84Cases2092.verified
  · exact RootTable11P85Cases2092.verified
  · exact RootTable11P86Cases2092.verified
  · exact RootTable11P87Cases2092.verified
  · exact RootTable11P88Cases2092.verified
  · exact RootTable11P89Cases2092.verified
  · exact RootTable11P90Cases2092.verified
  · exact RootTable11P91Cases2092.verified
  · exact RootTable11P92Cases2092.verified
  · exact RootTable11P93Cases2092.verified
  · exact RootTable11P94Cases2092.verified
  · exact RootTable11P95Cases2092.verified
end RootTable11Group72092

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P96Cases2092
def cs : List ℕ := [2,3,17]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P96Cases2092

namespace RootTable11P97Cases2092
def cs : List ℕ := [2,3,18]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P97Cases2092

namespace RootTable11P98Cases2092
def cs : List ℕ := [2,4,4,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨3,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P98Cases2092

namespace RootTable11P99Cases2092
def cs : List ℕ := [2,4,19]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable11P99Cases2092

namespace RootTable11P100Cases2092
def cs : List ℕ := [2,7,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P100Cases2092

namespace RootTable11P101Cases2092
def cs : List ℕ := [2,8,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨2,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P101Cases2092

namespace RootTable11P102Cases2092
def cs : List ℕ := [2,9,12]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[1]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P102Cases2092

namespace RootTable11P103Cases2092
def cs : List ℕ := [2,12,13]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P103Cases2092

namespace RootTable11P104Cases2092
def cs : List ℕ := [3,3,24]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P104Cases2092

namespace RootTable11P105Cases2092
def cs : List ℕ := [3,3,25]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P105Cases2092

namespace RootTable11P106Cases2092
def cs : List ℕ := [3,4,4,4,4]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P106Cases2092

namespace RootTable11P107Cases2092
def cs : List ℕ := [3,4,4,7]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P107Cases2092

namespace RootTable11Group82092
def entries : List (List ℕ × ℕ) := [([2,3,17],0),([2,3,18],0),([2,4,4,11],0),([2,4,19],0),([2,7,11],0),([2,8,11],0),([2,9,12],0),([2,12,13],0),([3,3,24],0),([3,3,25],0),([3,4,4,4,4],0),([3,4,4,7],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P96Cases2092.verified
  · exact RootTable11P97Cases2092.verified
  · exact RootTable11P98Cases2092.verified
  · exact RootTable11P99Cases2092.verified
  · exact RootTable11P100Cases2092.verified
  · exact RootTable11P101Cases2092.verified
  · exact RootTable11P102Cases2092.verified
  · exact RootTable11P103Cases2092.verified
  · exact RootTable11P104Cases2092.verified
  · exact RootTable11P105Cases2092.verified
  · exact RootTable11P106Cases2092.verified
  · exact RootTable11P107Cases2092.verified
end RootTable11Group82092

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P108Cases2092
def cs : List ℕ := [3,4,4,8]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P108Cases2092

namespace RootTable11P109Cases2092
def cs : List ℕ := [3,4,5,5]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P109Cases2092

namespace RootTable11P110Cases2092
def cs : List ℕ := [3,4,5,6]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P110Cases2092

namespace RootTable11P111Cases2092
def cs : List ℕ := [3,4,6,6]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P111Cases2092

namespace RootTable11P112Cases2092
def cs : List ℕ := [3,4,21]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P112Cases2092

namespace RootTable11P113Cases2092
def cs : List ℕ := [3,5,15]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P113Cases2092

namespace RootTable11P114Cases2092
def cs : List ℕ := [3,6,15]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P114Cases2092

namespace RootTable11P115Cases2092
def cs : List ℕ := [3,7,7]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P115Cases2092

namespace RootTable11P116Cases2092
def cs : List ℕ := [3,7,8]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P116Cases2092

namespace RootTable11P117Cases2092
def cs : List ℕ := [3,8,8]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P117Cases2092

namespace RootTable11P118Cases2092
def cs : List ℕ := [3,11,12]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P118Cases2092

namespace RootTable11P119Cases2092
def cs : List ℕ := [3,33]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P119Cases2092

namespace RootTable11Group92092
def entries : List (List ℕ × ℕ) := [([3,4,4,8],0),([3,4,5,5],0),([3,4,5,6],0),([3,4,6,6],0),([3,4,21],0),([3,5,15],0),([3,6,15],0),([3,7,7],0),([3,7,8],0),([3,8,8],0),([3,11,12],0),([3,33],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P108Cases2092.verified
  · exact RootTable11P109Cases2092.verified
  · exact RootTable11P110Cases2092.verified
  · exact RootTable11P111Cases2092.verified
  · exact RootTable11P112Cases2092.verified
  · exact RootTable11P113Cases2092.verified
  · exact RootTable11P114Cases2092.verified
  · exact RootTable11P115Cases2092.verified
  · exact RootTable11P116Cases2092.verified
  · exact RootTable11P117Cases2092.verified
  · exact RootTable11P118Cases2092.verified
  · exact RootTable11P119Cases2092.verified
end RootTable11Group92092

namespace RootWindowCases2092.E11P122G0
open RootWindow2092 RootAtlas2092 RootBox2092 RootFlat2092 RootCount2092 RootDynamic2092
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
def cell : Cell := ⟨[4,4,4,13],0,[6,4,0,0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3,4,5],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1)),(6,(.choice 4 1)),(7,(.choice 5 1))],[(0,.never),(1,.never)],[]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0)),(6,(.choice 4 0)),(7,(.choice 5 0))],[(0,.never),(1,.never)],[]⟩,⟨2,false,true,[(2,.never),(3,.always),(4,.always),(5,.never),(6,.never),(7,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,1,2,3,4]⟩,⟨3,false,true,[(2,.always),(3,.never),(4,.always),(5,.never),(6,.never),(7,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[0,1,5,6,7]⟩,⟨4,false,true,[(2,.always),(3,.always),(4,.never),(5,.never),(6,.never),(7,.never)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[0,2,5,8,9]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.never),(5,.never),(6,.always),(7,.always)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[1,2,3,4,5,6,7,8,9,10]⟩,⟨6,false,true,[(2,.never),(3,.never),(4,.never),(5,.always),(6,.never),(7,.never)],[(0,(.choice 4 1)),(1,(.choice 4 0))],[3,6,8,10]⟩,⟨7,false,true,[(2,.never),(3,.never),(4,.never),(5,.always),(6,.never),(7,.never)],[(0,(.choice 5 1)),(1,(.choice 5 0))],[4,7,9,10]⟩],[(.leaf 0 0 1),(.leaf 1 1 1),(.leaf 2 2 1),(.leaf 3 3 1),(.leaf 4 4 1),(.leaf 5 5 1),(.leaf 6 6 1),(.leaf 7 7 1),(.leaf 8 8 1),(.leaf 9 9 1),(.leaf 10 10 2),(.switch 11 0),(.switch 12 1),(.switch 13 2),(.switch 14 3),(.switch 15 4),(.switch 16 5)],#[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1],#[⟨[],0⟩,⟨[0,1,2,3,4],1⟩,⟨[],0⟩,⟨[0,1,5,6,7],1⟩,⟨[],0⟩,⟨[0,2,5,8,9],1⟩,⟨[],0⟩,⟨[1,2,3,4,5,6,7,8,9,10],2⟩,⟨[],0⟩,⟨[3,6,8,10],2⟩,⟨[],0⟩,⟨[4,7,9,10],2⟩,⟨[],0⟩]⟩
def cuts : Array Box := #[⟨28,#[1,0,0,0,0,0,0,0,0,0,2],#[1,0,0,0,0,0,0,0,0,0,0],#[2,1,3,3,3,3]⟩,⟨28,#[1,0,0,0,0,0,0,0,0,0,2],#[1,0,0,0,0,0,0,0,0,0,0],#[2,2,1,3,3,3]⟩,⟨29,#[1,0,0,0,0,0,0,0,0,0,2],#[1,0,0,0,0,0,0,0,0,0,0],#[2,2,2,1,1,3]⟩,⟨29,#[1,0,0,0,0,0,0,0,0,0,2],#[1,0,0,0,0,0,0,0,0,0,0],#[2,2,2,1,2,1]⟩,⟨253,#[1,0,0,0,0,0,0,0,0,0,2],#[1,0,0,0,0,0,0,0,0,0,2],#[2,2,2,1,2,2]⟩,⟨29,#[1,0,0,0,0,0,0,0,0,0,2],#[1,0,0,0,0,0,0,0,0,0,0],#[2,2,2,2,1,1]⟩,⟨253,#[1,0,0,0,0,0,0,0,0,0,2],#[1,0,0,0,0,0,0,0,0,0,2],#[2,2,2,2,1,2]⟩,⟨253,#[1,0,0,0,0,0,0,0,0,0,2],#[1,0,0,0,0,0,0,0,0,0,2],#[2,2,2,2,2,3]⟩]
def sys := numeric view cuts
def data0 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(1,1),(1,1),(0,1),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data1 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 3),none),((some 9),none),(none,none),((some 9),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data2 : Tree := (.tighten data0 data1 (.empty 7))
def data3 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data4 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 3)),(none,(some 7)),(none,(some 7)),(none,(some 7)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data5 : Tree := (.tighten data3 data4 (.empty 5))
def data6 : Window := #[(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data7 : Reasons := #[(none,none),(none,none),(none,none),(none,none),((some 1),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data8 : Tree := (.tighten data6 data7 (.branch 6 0 data2 data5))
def data9 : Window := #[(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data10 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 7)),(none,(some 7)),(none,(some 7)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data11 : Window := #[(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data12 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 3),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data13 : Tree := (.tighten data11 data12 (.tighten data9 data10 (.empty 5)))
def data14 : Window := #[(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data15 : Tree := (.tighten data14 data4 (.empty 5))
def data16 : Window := #[(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data17 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,(some 1)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data18 : Tree := (.tighten data16 data17 (.branch 6 0 data13 data15))
def data19 : Tree := (.branch 3 0 data8 data18)
def data20 : Window := #[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data21 : Reasons := #[(none,none),(none,none),(none,none),(none,(some 7)),(none,(some 7)),(none,none),(none,(some 7)),(none,(some 7)),(none,(some 7)),(none,(some 7)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data22 : Tree := (.tighten data20 data21 (.empty 1))
def data23 : Tree := (.branch 10 1 data19 data22)
def data24 : Tree := (.box 0)
def data25 : Tree := (.box 1)
def data26 : Tree := (.box 2)
def data27 : Tree := (.box 3)
def data28 : Tree := (.box 4)
def data29 : Tree := (.branch 16 0 data27 data28)
def data30 : Tree := (.branch 15 0 data26 data29)
def data31 : Tree := (.box 5)
def data32 : Tree := (.box 6)
def data33 : Tree := (.branch 16 0 data31 data32)
def data34 : Tree := (.box 7)
def data35 : Tree := (.branch 15 0 data33 data34)
def data36 : Tree := (.branch 14 0 data30 data35)
def data37 : Tree := (.branch 13 0 data25 data36)
def data38 : Window := #[(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data39 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 7),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data40 : Window := #[(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data41 : Reasons := #[(none,none),(none,none),(none,none),(none,(some 1)),(none,(some 1)),(none,none),(none,(some 3)),(none,(some 3)),(none,(some 5)),(none,(some 5)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data42 : Tree := (.tighten data40 data41 (.tighten data38 data39 (.branch 12 0 data24 data37)))
def data43 : Tree := (.branch 0 0 data23 data42)
def data44 : Window := #[(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data45 : Reasons := #[(none,none),(none,none),(none,none),((some 9),none),((some 11),none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 9),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data46 : Window := #[(0,0),(0,0),(0,0),(0,1),(0,1),(1,1),(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data47 : Reasons := #[(none,(some 3)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,(some 3)),(none,(some 3)),(none,(some 5)),(none,(some 5)),(none,(some 7)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data48 : Tree := (.tighten data46 data47 (.tighten data44 data45 (.empty 1)))
def data49 : Tree := (.branch 5 0 data43 data48)
def data50 : Window := #[(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(1,1),(1,1),(0,0),(0,0),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data51 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 9),none),((some 11),none),(none,none),(none,none),((some 9),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data52 : Window := #[(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,1),(0,1),(0,0),(0,0),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data53 : Reasons := #[(none,(some 1)),(none,none),(none,none),(none,(some 1)),(none,(some 1)),(none,(some 5)),(none,none),(none,none),(none,(some 5)),(none,(some 5)),(none,(some 7)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data54 : Tree := (.tighten data52 data53 (.tighten data50 data51 (.empty 3)))
def data55 : Tree := (.branch 2 0 data49 data54)
def data56 : Window := #[(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data57 : Reasons := #[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),((some 9),none),((some 11),none),((some 9),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data58 : Window := #[(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def data59 : Reasons := #[(none,(some 1)),(none,none),(none,(some 1)),(none,(some 1)),(none,(some 1)),(none,(some 3)),(none,(some 3)),(none,(some 3)),(none,none),(none,none),(none,(some 7)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data60 : Tree := (.tighten data58 data59 (.tighten data56 data57 (.empty 5)))
def data61 : Tree := (.branch 1 0 data55 data60)
theorem good : OrientedCell cell := by
  apply of_settled cell
  apply RootFlat2092.settled cell view (by decide +kernel) cuts (by decide +kernel)
  intro x h
  exact RootWindow2092.sound sys x h data61 (initial sys) h.1 (by decide +kernel)
end RootWindowCases2092.E11P122G0

namespace RootWindowCases2092.E11P131G0
open RootWindow2092 RootAtlas2092 RootBox2092 RootFlat2092 RootCount2092 RootDynamic2092
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
def cell : Cell := ⟨[5,5,13],0,[2,0,0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3,4],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1)),(6,(.choice 4 1))],[(0,.never),(1,.never)],[0,1,2]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0)),(6,(.choice 4 0))],[(0,.never),(1,.never)],[0,1,3]⟩,⟨2,false,true,[(2,.never),(3,.always),(4,.never),(5,.never),(6,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,2,3]⟩,⟨3,false,true,[(2,.always),(3,.never),(4,.never),(5,.never),(6,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[1,2,3]⟩,⟨4,false,true,[(2,.never),(3,.never),(4,.never),(5,.always),(6,.always)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[4]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.always),(5,.never),(6,.never)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[4]⟩,⟨6,false,true,[(2,.never),(3,.never),(4,.always),(5,.never),(6,.never)],[(0,(.choice 4 1)),(1,(.choice 4 0))],[4]⟩],[(.leaf 0 0 2),(.leaf 1 1 2),(.leaf 2 2 2),(.leaf 3 3 2),(.leaf 4 4 2),(.switch 5 0),(.switch 6 1),(.switch 7 2),(.switch 8 3),(.switch 9 4)],#[0,0,0,0,0,1,0,0,0,0],#[2,2,2,2,2,1,1,1,1,1],#[⟨[0,2,3],2⟩,⟨[],0⟩,⟨[1,2,3],2⟩,⟨[],0⟩,⟨[],0⟩,⟨[4],2⟩,⟨[],0⟩,⟨[4],2⟩,⟨[],0⟩,⟨[4],2⟩,⟨[0,1],0⟩]⟩
def cuts : Array Box := #[⟨12,#[0,0,0,2,2],#[0,0,0,1,0],#[2,3,3,3,3]⟩,⟨12,#[0,0,1,1,2],#[0,0,0,1,0],#[2,3,3,3,3]⟩,⟨12,#[0,0,2,0,2],#[0,0,1,0,0],#[2,1,3,3,3]⟩,⟨13,#[0,0,2,0,2],#[0,0,2,0,0],#[2,2,1,1,3]⟩,⟨112,#[0,0,2,0,2],#[0,0,0,0,2],#[2,2,1,2,3]⟩,⟨112,#[0,0,2,0,2],#[0,0,0,0,2],#[2,2,2,1,3]⟩,⟨125,#[0,0,2,0,2],#[0,0,2,0,2],#[2,2,2,2,3]⟩]
def sys := numeric view cuts
def data0 : Window := #[(0,0),(0,0),(0,0),(2,2),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data1 : Reasons := #[(none,none),(none,none),(none,none),((some 0),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data2 : Tree := (.tighten data0 data1 (.box 0))
def data3 : Window := #[(0,0),(0,0),(1,1),(1,1),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data4 : Reasons := #[(none,none),(none,none),(none,none),(none,(some 0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data5 : Tree := (.tighten data3 data4 (.box 1))
def data6 : Window := #[(0,0),(0,0),(0,1),(1,2),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data7 : Tree := (.tighten data6 data1 (.branch 2 0 data2 data5))
def data8 : Tree := (.box 2)
def data9 : Tree := (.box 3)
def data10 : Tree := (.box 4)
def data11 : Tree := (.branch 8 0 data9 data10)
def data12 : Tree := (.box 5)
def data13 : Tree := (.box 6)
def data14 : Tree := (.branch 8 0 data12 data13)
def data15 : Tree := (.branch 7 0 data11 data14)
def data16 : Window := #[(0,0),(0,0),(2,2),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data17 : Tree := (.tighten data16 data4 (.branch 6 0 data8 data15))
def data18 : Window := #[(0,0),(0,0),(0,2),(0,2),(2,2),(1,1),(0,1),(0,1),(0,1),(0,1)]
def data19 : Reasons := #[(none,(some 10)),(none,(some 10)),(none,none),(none,none),((some 5),none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data20 : Tree := (.tighten data18 data19 (.branch 2 1 data7 data17))
theorem good : OrientedCell cell := by
  apply of_settled cell
  apply RootFlat2092.settled cell view (by decide +kernel) cuts (by decide +kernel)
  intro x h
  exact RootWindow2092.sound sys x h data20 (initial sys) h.1 (by decide +kernel)
end RootWindowCases2092.E11P131G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P120Cases2092
def cs : List ℕ := [3,38]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P120Cases2092

namespace RootTable11P121Cases2092
def cs : List ℕ := [4,4,4,9]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[4]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P121Cases2092

namespace RootTable11P122Cases2092
def cs : List ℕ := [4,4,4,13]
def g0 : Cell := ⟨cs,0,[6,4,0,0]⟩
theorem cell0 : OrientedCell g0 := RootWindowCases2092.E11P122G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[6,4,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P122Cases2092

namespace RootTable11P123Cases2092
def cs : List ℕ := [4,4,22]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable11P123Cases2092

namespace RootTable11P124Cases2092
def cs : List ℕ := [4,7,9]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P124Cases2092

namespace RootTable11P125Cases2092
def cs : List ℕ := [4,7,13]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(3,1),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P125Cases2092

namespace RootTable11P126Cases2092
def cs : List ℕ := [4,8,9]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable11P126Cases2092

namespace RootTable11P127Cases2092
def cs : List ℕ := [4,8,13]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 5 [(1,1),(3,1),(5,3),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P127Cases2092

namespace RootTable11P128Cases2092
def cs : List ℕ := [4,11,11]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨1,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P128Cases2092

namespace RootTable11P129Cases2092
def cs : List ℕ := [4,34]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(5,1),(7,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P129Cases2092

namespace RootTable11P130Cases2092
def cs : List ℕ := [5,5,9]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P130Cases2092

namespace RootTable11P131Cases2092
def cs : List ℕ := [5,5,13]
def g0 : Cell := ⟨cs,0,[2,0,0]⟩
theorem cell0 : OrientedCell g0 := RootWindowCases2092.E11P131G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P131Cases2092

namespace RootTable11Group102092
def entries : List (List ℕ × ℕ) := [([3,38],0),([4,4,4,9],0),([4,4,4,13],0),([4,4,22],0),([4,7,9],0),([4,7,13],0),([4,8,9],0),([4,8,13],0),([4,11,11],0),([4,34],0),([5,5,9],0),([5,5,13],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P120Cases2092.verified
  · exact RootTable11P121Cases2092.verified
  · exact RootTable11P122Cases2092.verified
  · exact RootTable11P123Cases2092.verified
  · exact RootTable11P124Cases2092.verified
  · exact RootTable11P125Cases2092.verified
  · exact RootTable11P126Cases2092.verified
  · exact RootTable11P127Cases2092.verified
  · exact RootTable11P128Cases2092.verified
  · exact RootTable11P129Cases2092.verified
  · exact RootTable11P130Cases2092.verified
  · exact RootTable11P131Cases2092.verified
end RootTable11Group102092

namespace RootStatic2092.E11P135G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[6,6,9],0,[2,0,0]⟩
def cut : Box := ⟨48,#[1,2,2],#[0,2,2],#[2,3,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[(.bound 1 [(1,1),(3,1),(5,-1)]),(.bound 1 [(3,-1),(5,1)]),(.bound 1 [(1,-1),(5,1)]),.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P135G0

namespace RootStatic2092.E11P142G0
open RootAtlas2092 RootBox2092 RootSingle2092 RootDynamic2092
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def cell : Cell := ⟨[10,25],0,[0,0]⟩
def cut : Box := ⟨8,#[1,1,3],#[1,1,0],#[2,3,3]⟩
theorem good : OrientedCell cell := of_settled cell
  (one_box cell cut #[(.bound 1 [(1,1),(7,-1)]),(.bound 1 [(1,-1),(3,1),(7,1)]),(.bound 1 [(1,1),(3,-1)]),.simple] (by decide +kernel) (by decide +kernel))
end RootStatic2092.E11P142G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P132Cases2092
def cs : List ℕ := [5,6,9]
theorem dead : ext cs 0 [] := from_short cs 0 [] (.localRow ((satellites cs)[2]'(by decide +kernel)) false) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P132Cases2092

namespace RootTable11P133Cases2092
def cs : List ℕ := [5,6,13]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(3,1),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P133Cases2092

namespace RootTable11P134Cases2092
def cs : List ℕ := [5,29]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 3 [(0,2),(8,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P134Cases2092

namespace RootTable11P135Cases2092
def cs : List ℕ := [6,6,9]
def g0 : Cell := ⟨cs,0,[2,0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E11P135G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[2,0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P135Cases2092

namespace RootTable11P136Cases2092
def cs : List ℕ := [6,6,13]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 5 [(1,1),(3,1),(5,3),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P136Cases2092

namespace RootTable11P137Cases2092
def cs : List ℕ := [6,29]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(5,1),(7,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P137Cases2092

namespace RootTable11P138Cases2092
def cs : List ℕ := [7,22]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 3 [(0,2),(8,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P138Cases2092

namespace RootTable11P139Cases2092
def cs : List ℕ := [8,22]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(5,1),(7,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P139Cases2092

namespace RootTable11P140Cases2092
def cs : List ℕ := [9,21]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 2 [(1,1),(3,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P140Cases2092

namespace RootTable11P141Cases2092
def cs : List ℕ := [10,24]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable11P141Cases2092

namespace RootTable11P142Cases2092
def cs : List ℕ := [10,25]
def g0 : Cell := ⟨cs,0,[0,0]⟩
theorem cell0 : OrientedCell g0 := RootStatic2092.E11P142G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0,0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P142Cases2092

namespace RootTable11P143Cases2092
def cs : List ℕ := [11,19]
theorem verified : ProfileOK cs 0 := by
  intro s v
  apply RootPair2092.needy_pair s v (⟨0,by decide⟩ : Fin cs.length) ⟨0,by decide +kernel⟩ <;> decide +kernel
end RootTable11P143Cases2092

namespace RootTable11Group112092
def entries : List (List ℕ × ℕ) := [([5,6,9],0),([5,6,13],0),([5,29],0),([6,6,9],0),([6,6,13],0),([6,29],0),([7,22],0),([8,22],0),([9,21],0),([10,24],0),([10,25],0),([11,19],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RootTable11P132Cases2092.verified
  · exact RootTable11P133Cases2092.verified
  · exact RootTable11P134Cases2092.verified
  · exact RootTable11P135Cases2092.verified
  · exact RootTable11P136Cases2092.verified
  · exact RootTable11P137Cases2092.verified
  · exact RootTable11P138Cases2092.verified
  · exact RootTable11P139Cases2092.verified
  · exact RootTable11P140Cases2092.verified
  · exact RootTable11P141Cases2092.verified
  · exact RootTable11P142Cases2092.verified
  · exact RootTable11P143Cases2092.verified
end RootTable11Group112092





namespace RootWindowCases2092.E11P146G0
open RootWindow2092 RootAtlas2092 RootBox2092 RootFlat2092 RootCount2092 RootDynamic2092
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
def cell : Cell := ⟨[52],0,[0]⟩
def view : RootFlat2092.View := ⟨0,1,[0,1,2,3],[⟨0,true,false,[(2,(.choice 0 1)),(3,(.choice 1 1)),(4,(.choice 2 1)),(5,(.choice 3 1))],[(0,.never),(1,.never)],[]⟩,⟨1,true,false,[(2,(.choice 0 0)),(3,(.choice 1 0)),(4,(.choice 2 0)),(5,(.choice 3 0))],[(0,.never),(1,.never)],[]⟩,⟨2,false,true,[(2,.never),(3,.always),(4,.never),(5,.never)],[(0,(.choice 0 1)),(1,(.choice 0 0))],[0,1,2]⟩,⟨3,false,true,[(2,.always),(3,.never),(4,.never),(5,.never)],[(0,(.choice 1 1)),(1,(.choice 1 0))],[0,1]⟩,⟨4,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 2 1)),(1,(.choice 2 0))],[0,2]⟩,⟨5,false,true,[(2,.never),(3,.never),(4,.never),(5,.never)],[(0,(.choice 3 1)),(1,(.choice 3 0))],[1,2]⟩],[(.leaf 0 0 2),(.leaf 1 1 2),(.leaf 2 2 4),(.switch 3 0),(.switch 4 1),(.switch 5 2),(.switch 6 3)],#[0,0,0,1,0,0,0],#[2,2,4,1,1,1,1],#[⟨[],0⟩,⟨[0,1,2],5⟩,⟨[],0⟩,⟨[0,1],2⟩,⟨[],0⟩,⟨[0,2],4⟩,⟨[],0⟩,⟨[1,2],4⟩,⟨[],0⟩]⟩
def cuts : Array Box := #[⟨13,#[1,1,3],#[1,1,1],#[2,1,1,1]⟩,⟨53,#[1,1,3],#[0,1,3],#[2,1,1,2]⟩,⟨53,#[1,1,3],#[0,1,3],#[2,1,2,3]⟩,⟨13,#[1,1,3],#[1,1,1],#[2,2,1,1]⟩,⟨61,#[1,1,3],#[1,1,3],#[2,2,1,2]⟩,⟨61,#[1,1,3],#[1,1,3],#[2,2,2,3]⟩]
def sys := numeric view cuts
def data0 : Tree := (.box 0)
def data1 : Tree := (.box 1)
def data2 : Tree := (.branch 6 0 data0 data1)
def data3 : Tree := (.box 2)
def data4 : Tree := (.branch 5 0 data2 data3)
def data5 : Tree := (.box 3)
def data6 : Tree := (.box 4)
def data7 : Tree := (.branch 6 0 data5 data6)
def data8 : Tree := (.box 5)
def data9 : Tree := (.branch 5 0 data7 data8)
def data10 : Window := #[(1,1),(1,1),(3,3),(1,1),(0,1),(0,1),(0,1)]
def data11 : Reasons := #[((some 1),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]
def data12 : Window := #[(0,1),(1,1),(3,3),(1,1),(0,1),(0,1),(0,1)]
def data13 : Reasons := #[(none,none),(none,(some 7)),(none,(some 7)),(none,none),(none,none),(none,none),(none,none)]
def data14 : Window := #[(0,1),(1,2),(3,4),(1,1),(0,1),(0,1),(0,1)]
def data15 : Reasons := #[(none,none),((some 3),none),((some 5),none),(none,none),(none,none),(none,none),(none,none)]
def data16 : Tree := (.tighten data14 data15 (.tighten data12 data13 (.tighten data10 data11 (.branch 4 0 data4 data9))))
def data17 : Window := #[(2,2),(0,0),(2,2),(1,1),(0,1),(0,1),(0,1)]
def data18 : Reasons := #[(none,none),(none,(some 3)),(none,(some 5)),(none,none),(none,none),(none,none),(none,none)]
def data19 : Tree := (.tighten data17 data18 (.empty 1))
def data20 : Window := #[(0,2),(0,2),(2,4),(1,1),(0,1),(0,1),(0,1)]
def data21 : Reasons := #[(none,none),(none,none),((some 5),none),(none,none),(none,none),(none,none),(none,none)]
def data22 : Tree := (.tighten data20 data21 (.branch 0 1 data16 data19))
theorem good : OrientedCell cell := by
  apply of_settled cell
  apply RootFlat2092.settled cell view (by decide +kernel) cuts (by decide +kernel)
  intro x h
  exact RootWindow2092.sound sys x h data22 (initial sys) h.1 (by decide +kernel)
end RootWindowCases2092.E11P146G0

open RootSelected2092 RootEqualCases2092 RootDynamic2092 RootAtlas2092 RootCount2092 RootGrid2092 RootEnum2092 RootPrefix2092
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

namespace RootTable11P144Cases2092
def cs : List ℕ := [12,20]
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp at listed
end RootTable11P144Cases2092

namespace RootTable11P145Cases2092
def cs : List ℕ := [13,21]
theorem dead : ext cs 0 [] := from_linear cs 0 [] (.modulo 5 [(1,3),(3,1),(5,1),(7,1),(9,1)]) (by decide +kernel)
theorem verified : ProfileOK cs 0 := no_profile dead
end RootTable11P145Cases2092

namespace RootTable11P146Cases2092
def cs : List ℕ := [52]
def g0 : Cell := ⟨cs,0,[0]⟩
theorem cell0 : OrientedCell g0 := RootWindowCases2092.E11P146G0.good
theorem verified : ProfileOK cs 0 := by
  apply from_walk
  intro mat h
  have incl : (walk cs cs.length []).all (([[0]] : List (List ℕ)).contains)=true := by decide +kernel
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp incl mat h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl
  · exact cell0
end RootTable11P146Cases2092

namespace RootTable11Group122092
def entries : List (List ℕ × ℕ) := [([12,20],0),([13,21],0),([52],0)]
theorem verified : ∀q∈entries,ProfileOK q.1 q.2 := by
  intro q h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact RootTable11P144Cases2092.verified
  · exact RootTable11P145Cases2092.verified
  · exact RootTable11P146Cases2092.verified
end RootTable11Group122092



namespace RootAllTable2092
open RootTickets2092 RootEqualCases2092 RootData2092
set_option maxRecDepth 90000
set_option maxHeartbeats 50000000
theorem order11 (cs : List ℕ) (z : ℕ) (cap : z≤2) (bag : cs∈bags 14 0 (14-6*z)) (adm : admitted cs z 11) : ProfileOK cs z := by
  have mem := in_candidates (by decide : 11∈RootFinite2092.orders) cap bag adm
  have found := List.contains_iff_mem.mp (List.all_eq_true.mp RootTable11Census2092.holds _ mem)
  have join {l r : List (List ℕ × ℕ)}
      (left : ∀ q∈l,ProfileOK q.1 q.2) (right : ∀ q∈r,ProfileOK q.1 q.2) :
      ∀ q∈l++r,ProfileOK q.1 q.2 := by
    intro q h
    exact (List.mem_append.mp h).elim (left q) (right q)
  exact (join RootTable11Group02092.verified (join RootTable11Group12092.verified (join RootTable11Group22092.verified (join RootTable11Group32092.verified (join RootTable11Group42092.verified (join RootTable11Group52092.verified (join RootTable11Group62092.verified (join RootTable11Group72092.verified (join RootTable11Group82092.verified (join RootTable11Group92092.verified (join RootTable11Group102092.verified (join RootTable11Group112092.verified RootTable11Group122092.verified)))))))))))) (cs,z) found
end RootAllTable2092




set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace RootTerminal2092
open RootFinite2092 RootPeel2092 RootEqualCases2092 RootModulo2092
theorem split4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V)
    (res : Fintype.card V%7=4) (ab : a≠b) (bare : ¬G.Adj a b) (dom : dominated G a b)
    (lock : locked G a b) (cost : cheap G) : splitRoot G a b := by
  apply by_residue 4 _ (Fintype.card V) res G a b rfl ab bare dom lock cost
  intro W _ _ K u w residue small none ne non reach pinned price
  have options : (2≤Fintype.card W ∧ Fintype.card W≤8) ∨ Fintype.card W=11 ∨ Fintype.card W=18 := by
    simp only [orders,Finset.mem_insert,Finset.mem_singleton] at small
    omega
  rcases options with first|h|h
  · exact up_to_eight K u w ne non pinned price first.1 first.2
  · apply bare_from_cases K u w none ne non reach pinned price
    intro cs z cap bag adm
    rw [h] at adm
    exact RootAllTable2092.order11 cs z cap bag adm
  · apply bare_from_cases K u w none ne non reach pinned price
    intro cs z cap bag adm
    rw [h] at adm
    exact RootAllTable2092.order18 cs z cap bag adm
theorem bound4 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (ord : 5≤Fintype.card V) (a b : V) (edge : G.Adj a b)
    (dom : dominated G a b) (res : Fintype.card V%7=4) : 15*(Fintype.card V-1)≤7*G.edgeFinset.card := by
  exact charge_of_split G imm ord a b edge dom (fun K u w => split4 K u w res)
end RootTerminal2092
end
end

open scoped Classical in
theorem two_immune_adjacent_dominating_pair_has_at_most_two_units_of_density_deficit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (immune : graph_is_d_immune G 2) (order : 5 ≤ Fintype.card V) (a b : V) (edge : G.Adj a b)
    (dominate : ∀ v, v ≠ a → v ≠ b → G.degree v ≠ 3 → G.Adj v a ∨ G.Adj v b) : 15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card+2 := by
  have old := two_immune_adjacent_dominating_pair_has_at_most_four_units_of_density_deficit G immune order a b edge dominate
  by_cases h5 : Fintype.card V%7=5
  · have stronger := RootTerminal2092.bound5 G immune order a b edge dominate h5
    omega
  by_cases h4 : Fintype.card V%7=4
  · have stronger := RootTerminal2092.bound4 G immune order a b edge dominate h4
    omega
  have div := Nat.mod_add_div (Fintype.card V) 7
  have small := Nat.mod_lt (Fintype.card V) (by decide : 0<7)
  have cases' : Fintype.card V%7=0 ∨ Fintype.card V%7=1 ∨ Fintype.card V%7=2 ∨ Fintype.card V%7=3 ∨ Fintype.card V%7=6 := by omega
  rcases cases' with eq|eq|eq|eq|eq <;> omega
