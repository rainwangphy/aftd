import AFTD.Prelude
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerRealizesValidFiniteIncidenceData
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.Tcs.C

/-!
# valid_two_root_incidence_data_satisfy_the_enumerated_integer_equations

Topic: graphs   Node: b150f500b219

Provenance: helper lemma. Original certificate method for Question 1 of arXiv:2611.26556, OP-2092.

Every valid incidence model with the first singly attached satellite oriented to the left root provides an integer solution of the bounded row system. The variables count admissible cubic neighbor triples and encode the root choices. The rows prescribe visible and unseen multiplicities at each satellite and the total number of triples containing both roots.
-/

namespace RootCount2092
structure Equation where
  terms : List ℕ
  target : ℕ
deriving Inhabited, Repr
structure Limit where
  i : ℕ
  k : ℕ
  lower : Bool
deriving Inhabited, Repr
structure System where
  lo : Array ℕ
  hi : Array ℕ
  rows : Array Equation
  boxes : Array (List Limit)
deriving Inhabited, Repr

def lower (s : System) (i : ℕ) := s.lo[i]?.getD 0
def upper (s : System) (i : ℕ) := s.hi[i]?.getD 0
def row (s : System) (i : ℕ) := s.rows[i]?.getD ⟨[],0⟩
def box (s : System) (i : ℕ) := s.boxes[i]?.getD []
def Limit.holds (p : Limit) (x : ℕ→ℕ) := if p.lower then p.k ≤ x p.i else x p.i ≤ p.k
def fits (s : System) (x : ℕ→ℕ) := (∀i,lower s i≤x i ∧ x i≤upper s i) ∧
  (∀ r,((row s r).terms.map x).sum=(row s r).target)
def covered (s : System) (x : ℕ→ℕ) := ∃ b∈s.boxes,∀p∈b,p.holds x

end RootCount2092
open Finset
namespace RootGrid2092
open RootLayout2092 RootChildren2092 RootModel2092 RootFibers2092 RootLabel2092

def satellites (cs : List ℕ) : List (Index cs) :=
  (((List.finRange cs.length).map (Kind.owner (d:=N cs) (g:=R cs))) ++ (List.finRange cs.length).flatMap (fun p =>
    (List.finRange (N cs p)).map (Kind.needy (g:=R cs) p) ++ (List.finRange (R cs p)).map (Kind.regular (d:=N cs) p))).dedup
def vertices (cs : List ℕ) : List (Core cs) :=
  .inl false :: .inl true :: (satellites cs).map .inr

theorem mem_satellites {cs : List ℕ} (v : Index cs) : v∈satellites cs := by
  cases v <;> simp [satellites]
theorem mem_vertices {cs : List ℕ} (v : Core cs) : v∈vertices cs := by
  cases v with
  | inl r => cases r <;> simp [vertices]
  | inr i => simp [vertices,mem_satellites]
theorem distinct (cs : List ℕ) : (vertices cs).Nodup := by
  simp [vertices,satellites,List.nodup_dedup,List.nodup_map_iff Sum.inr_injective]

def rootHit {cs : List ℕ} (t : Finset (Core cs)) : Bool :=
  decide (Sum.inl false∈t ∨ Sum.inl true∈t)
theorem hitting {cs : List ℕ} (t : Finset (Core cs)) : hit (frameIx cs) t ↔ rootHit t=true := by
  simp only [hit,Finset.Nonempty,Finset.mem_inter,frameIx,Finset.mem_insert,Finset.mem_singleton,rootHit,decide_eq_true_eq]
  constructor
  · rintro ⟨v,h,rfl|rfl⟩ <;> tauto
  · rintro (h|h)
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
def link {cs : List ℕ} (edges : Fin cs.length→Fin cs.length→Bool) : Index cs → Index cs → Bool
  | .owner p,.owner q => edges p q
  | .owner p,.needy q _ | .needy q _,.owner p => decide (p=q)
  | _,_ => false
theorem link_iff {cs : List ℕ} (s : Data cs) (i j : Index cs) : link s.links i j=true ↔ s.direct i j := by
  cases i <;> cases j <;> simp [link,Data.direct,contact]

def parent {cs : List ℕ} : Index cs → Option (Index cs)
  | .owner _ => none
  | .needy p _ | .regular p _ => some (.owner p)
def respects {cs : List ℕ} (edges : Fin cs.length→Fin cs.length→Bool) (t : Finset (Core cs)) : Bool :=
  (satellites cs).all fun i => !(decide (Sum.inr i∈t)) ||
    ((parent i).all (fun j => decide (Sum.inr j∈t)) &&
      (!(J i==1 && D i==1 && L i==2 && decide (B i<2)) ||
        (satellites cs).all (fun j => !(link edges i j) || decide (Sum.inr j∈t))))
theorem respects_true {cs : List ℕ} (s : Data cs) (t : Finset (Core cs)) (h : required s t) :
    respects s.links t=true := by
  apply List.all_eq_true.mpr
  intro i _
  by_cases mem : Sum.inr i∈t
  · have hp : (parent i).all (fun j => decide (Sum.inr j∈t))=true := by
      cases i with
      | owner _ => rfl
      | needy p k => simpa [parent] using h.1 p k mem
      | regular p k => simpa [parent] using h.2.1 p k mem
    simp only [decide_eq_true mem,Bool.not_true,Bool.false_or] at *
    apply Bool.and_eq_true_iff.mpr
    refine ⟨hp,?_⟩
    by_cases cond : J i=1 ∧ D i=1 ∧ L i=2 ∧ B i<2
    · obtain ⟨a,b,c,d⟩ := cond
      simp only [a,b,c,beq_self_eq_true,Bool.true_and,decide_eq_true d,Bool.not_true,Bool.false_or]
      apply List.all_eq_true.mpr; intro j _
      cases e : link s.links i j with
      | false => rfl
      | true => simpa using h.2.2 i mem a b c d j ((link_iff s i j).mp e)
    · by_cases a : J i=1 <;> by_cases b : D i=1 <;> by_cases c : L i=2 <;> by_cases d : B i<2 <;>
        simp_all
  · simp [mem]
def allowance {cs : List ℕ} (t : Finset (Core cs)) (i : Index cs) : ℕ :=
  if rootHit t then B i else L i-B i
def bounded {cs : List ℕ} (t : Finset (Core cs)) : Bool :=
  (satellites cs).all fun i => !(decide (Sum.inr i∈t)) || decide (0<allowance t i)

theorem individual {cs : List ℕ} (s : Data cs) {z : ℕ} (h : Valid s z) (t : Finset (Core cs))
    (i : Index cs) (mem : Sum.inr i∈t) : s.mass t≤allowance t i := by
  classical
  let v := rootHit t
  have eq := h.row_sums i v
  have hv : hit (frameIx cs) t ↔ v=true := hitting t
  rw [show allowance t i=(if v then B i else L i-B i) from rfl,←eq]
  exact (show s.mass t=(if Sum.inr i∈t ∧ (hit (frameIx cs) t ↔ v=true) then s.mass t else 0) from
    (if_pos ⟨mem,hv⟩).symm).trans_le (Finset.single_le_sum (f:=fun q : Finset (Core cs) =>
    if Sum.inr i∈q ∧ (hit (frameIx cs) q ↔ v=true) then s.mass q else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))

def masks {cs : List ℕ} (edges : Fin cs.length→Fin cs.length→Bool) : List (Finset (Core cs)) :=
  ((((vertices cs).sublistsLen 3).reverse.map List.toFinset).filter (fun t => respects edges t && bounded t)).dedup

theorem positive_in {cs : List ℕ} (s : Data cs) {z : ℕ} (h : Valid s z) {t : Finset (Core cs)}
    (pos : 0<s.mass t) : t∈masks s.links := by
  classical
  obtain ⟨three,req⟩ := h.triple t pos
  let xs := (vertices cs).filter (fun i => decide (i∈t))
  have set : xs.toFinset=t := by ext j; simp [xs,mem_vertices]
  have nd : xs.Nodup := (distinct cs).filter _
  have len : xs.length=3 := by rw [← List.toFinset_card_of_nodup nd,set,three]
  have inside : xs∈(vertices cs).sublistsLen 3 := List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩
  have bh : bounded t=true := by
    apply List.all_eq_true.mpr; intro i _
    by_cases m : Sum.inr i∈t
    · simpa [m] using pos.trans_le (individual s h t i m)
    · simp [m]
  simp only [masks,List.mem_dedup,List.mem_filter,List.mem_map,List.mem_reverse,Bool.and_eq_true]
  exact ⟨⟨xs,inside,set⟩,respects_true s t req,bh⟩
end RootGrid2092
open Finset
namespace RootGrid2092
open RootLayout2092 RootChildren2092 RootModel2092 RootFibers2092 RootCount2092

def betas {cs : List ℕ} (t : Finset (Core cs)) :=
  ((satellites cs).filter (fun i => decide (Sum.inr i∈t))).map (allowance t)
def min0 : List ℕ → ℕ
  | [] => 0
  | a::xs => xs.foldr min a
def height {cs : List ℕ} (t : Finset (Core cs)) := min0 (betas t)

theorem le_height {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (t : Finset (Core cs)) :
    s.mass t≤height t := by
  classical
  by_cases pos : 0<s.mass t
  swap
  · omega
  have sat : ∃i : Index cs,Sum.inr i∈t := by
    by_contra! no
    have incl : t⊆frameIx cs := by
      rintro (r|i) h
      · cases r <;> simp [frameIx]
      · exact False.elim (no i h)
    have h := Finset.card_le_card incl
    have three := (v.triple t pos).1
    simp [frameIx,three] at h
  have non : betas t≠[] := by obtain ⟨i,m⟩ := sat; exact List.ne_nil_of_mem (show allowance t i∈betas t from
      List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨mem_satellites _,decide_eq_true m⟩,rfl⟩)
  have every : ∀y∈betas t,s.mass t≤y := by
    intro y m; obtain ⟨i,k,rfl⟩ := List.mem_map.mp m
    exact individual s v t i (of_decide_eq_true (List.mem_filter.mp k).2)
  have lowerFold (ls : List ℕ) (a : ℕ) (ha : s.mass t≤a) (h : ∀y∈ls,s.mass t≤y) :
      s.mass t≤ls.foldr min a := by
    induction ls with
    | nil => exact ha
    | cons i l ih => exact le_min (h i (by simp)) (ih (fun j m => h j (List.mem_cons_of_mem _ m)))
  unfold height; cases eq : betas t with
  | nil => contradiction
  | cons a ls =>
    rw [eq] at every
    exact lowerFold _ _ (every a (by simp)) (fun j h => every j (List.mem_cons_of_mem _ h))

inductive Coord (cs : List ℕ) where
  | leaf (t : Finset (Core cs))
  | switch (i : Index cs)
deriving DecidableEq

def switches (cs : List ℕ) := (satellites cs).filter (fun i => J i==1)
def coords {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) : List (Coord cs) :=
  (masks ed).map Coord.leaf ++ (switches cs).map Coord.switch

theorem unique_vars {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) : (coords ed).Nodup := by
  rw [coords,List.nodup_append']
  refine ⟨(List.nodup_dedup _).map (fun _ _ e => Coord.leaf.inj e),
    ((List.nodup_dedup _).filter _).map (fun _ _ e => Coord.switch.inj e),?_⟩
  intro a ha hb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,e⟩ := List.mem_map.mp hb
  contradiction

def ceiling {cs : List ℕ} : Coord cs → ℕ
  | .leaf t => height t
  | .switch _ => 1
def floor {cs : List ℕ} : Coord cs → ℕ
  | .leaf _ => 0
  | .switch i => if (switches cs).head?=some i then 1 else 0
def value {cs : List ℕ} (s : Data cs) : Coord cs → ℕ
  | .leaf t => s.mass t
  | .switch i => if s.attach false i then 1 else 0
def oriented {cs : List ℕ} (s : Data cs) := ∀i,(switches cs).head?=some i → s.attach false i=true
def assignment {cs : List ℕ} (s : Data cs) (j : ℕ) :=
  (((coords s.links).map (value s))[j]?).getD 0

inductive Demand (cs : List ℕ) where
  | localRow (i : Index cs) (visible : Bool)
  | shared
def demands (cs : List ℕ) : List (Demand cs) :=
  (satellites cs).flatMap (fun i => [Demand.localRow i true, Demand.localRow i false]) ++ [.shared]
def wanted {cs : List ℕ} (t : Finset (Core cs)) : Demand cs→Bool
  | .localRow i v => decide (Sum.inr i∈t) && (rootHit t==v)
  | .shared => decide (Sum.inl false∈t ∧ Sum.inl true∈t)
def need {cs : List ℕ} (z : ℕ) : Demand cs→ℕ
  | .localRow i v => if v then B i else L i-B i
  | .shared => z
def equation {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (z : ℕ) (r : Demand cs) : Equation :=
  ⟨((masks ed).filter (fun t => wanted t r)).map (fun t => (coords ed).idxOf (.leaf t)),need z r⟩
def system {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (z : ℕ) (boxes : Array (List Limit)) : System :=
  ⟨((coords ed).map floor).toArray,((coords ed).map ceiling).toArray,
    ((demands cs).map (equation ed z)).toArray,boxes⟩

theorem at_var {cs : List ℕ} (s : Data cs) {a : Coord cs} (m : a∈coords s.links) :
    assignment s ((coords s.links).idxOf a)=value s a := by
  simp [assignment,List.getElem?_map,List.getElem?_idxOf m]

theorem sum_over_list {A : Type*} [DecidableEq A] [Fintype A] (ls : List A) (nd : ls.Nodup)
    (f : A→ℕ) (used : ∀a,0<f a → a∈ls) : (ls.map f).sum=∑a,f a := by
  classical
  have eq (l : List A) (d : l.Nodup) : (l.map f).sum=∑a∈l.toFinset,f a := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨out,d⟩ := List.nodup_cons.mp d
      simp [ih d,out]
  rw [eq ls nd]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ no => by
    by_contra! pos; exact no (List.mem_toFinset.mpr (used _ (by omega))))

theorem double {cs : List ℕ} (t : Finset (Core cs)) :
    (t∩frameIx cs).card=2 ↔ Sum.inl false∈t ∧ Sum.inl true∈t := by
  classical
  have eq : t∩frameIx cs=(frameIx cs).filter (·∈t) := by ext j; simp; tauto
  rw [eq]; by_cases a : Sum.inl false∈t <;> by_cases b : Sum.inl true∈t <;> simp [frameIx,Finset.filter_insert,Finset.filter_singleton,a,b]

theorem row_ok {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Valid s z) (r : Demand cs) :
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
    · exact List.mem_filter.mpr ⟨positive_in s ok (by simpa [f,h] using pos),h⟩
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
theorem fits_assignment {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Valid s z) (left : oriented s)
    (boxes : Array (List Limit)) : fits (system s.links z boxes) (assignment s) := by
  constructor
  · intro j
    have bound (a : Coord cs) : floor a≤value s a ∧ value s a≤ceiling a := by
      cases a with
      | leaf t => exact ⟨Nat.zero_le _,le_height s ok t⟩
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

end RootGrid2092

open RootModel2092 RootGrid2092 RootCount2092 in
theorem valid_two_root_incidence_data_satisfy_the_enumerated_integer_equations {cs : List ℕ} (s : Data cs) {z : ℕ} (ok : Valid s z) (left : oriented s)
    (boxes : Array (List Limit)) : fits (system s.links z boxes) (assignment s) := by exact fits_assignment s ok left boxes
