import AFTD.Prelude
import AFTD.Kb.Tcs.CheckedIntegerCutBoxesCertifyTwoRootIncidenceColorings
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromEnumeratedCubicIncidenceData
import AFTD.Kb.Tcs.ValidTwoRootIncidenceDataSatisfyTheEnumeratedIntegerEquations
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerHasEnumeratedOwnerProfile
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerRealizesValidFiniteIncidenceData
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheSixteenReducedOrders
import AFTD.Kb.Tcs.Bit

/-!
# two_root_balanced_split_follows_from_the_explicit_incidence_certificate_library

Topic: graphs   Node: ba104a06b36a

Provenance: helper lemma. Original certificate method for Question 1 of arXiv:2611.26556, OP-2092.

If every cell in the explicitly enumerated library has a checked covering collection of cut boxes, any cheap locked finite graph layer dominated by two distinct nonadjacent roots has a balanced separating 2-cut. Each cell specifies an owner profile, a shared cubic count, and a canonical direct adjacency matrix. Cell verification involves only bounded integers and explicit cut allocations.
-/

open Finset
namespace RootEnum2092
open RootLabel2092 RootLayout2092 RootModel2092 RootChildren2092 RootGrid2092

def encode {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | i::ls => 2^i.val ||| encode ls
theorem encoded {n : ℕ} (xs : List (Fin n)) (j : Fin n) : (encode xs).testBit j.val=true ↔ j∈xs := by
  induction xs with
  | nil => simp [encode]
  | cons i l ih =>
    simp only [encode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      Fin.val_inj,List.mem_cons,ih]
    tauto

def later {n : ℕ} (i : Fin n) := (List.finRange n).filter (fun j => decide (i < j))
def future {cs : List ℕ} (s : Data cs) (i : Fin cs.length) := (later i).filter (s.links i)
def words {cs : List ℕ} (s : Data cs) := (List.finRange cs.length).map fun i => encode (future s i)

def matrix {n : ℕ} (p : List ℕ) (i j : Fin n) :=
  if i < j then (p[i.val]?.getD 0).testBit j.val else if j < i then (p[j.val]?.getD 0).testBit i.val else false

theorem prefix_row {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (d : ℕ) (i j : Fin cs.length)
    (hi : i.val < d) : matrix ((words s).take d) i j=s.links i j := by
  have atRow (a : Fin cs.length) (ha : a.val < d) : (((words s).take d)[a.val]?).getD 0=encode (future s a) := by
    simp [words,List.getElem?_take,ha,List.getElem?_map]
  have bit (a b : Fin cs.length) (ab : a < b) : (encode (future s a)).testBit b.val=s.links a b := by
    apply Bool.eq_iff_iff.mpr
    simp [encoded,future,later,ab]
  unfold matrix
  split_ifs with a b
  · exact (congrArg (fun (q : ℕ) => q.testBit j.val) (atRow i hi)).trans (bit i j a)
  · exact ((congrArg (fun (q : ℕ) => q.testBit i.val) (atRow j (lt_trans b hi))).trans (bit j i b)).trans (v.symm j i)
  · have e : i=j := le_antisymm (le_of_not_gt b) (le_of_not_gt a); subst j; exact (v.loopless i).symm

def degrees {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (i : Fin cs.length) :=
  (satellites cs).countP (link ed (.owner i))
theorem actual_degrees {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (i : Fin cs.length) :
    degrees s.links i=D (.owner i) := by
  classical
  have eq : ((satellites cs).filter (link s.links (.owner i))).toFinset=
      Finset.univ.filter (s.direct (.owner i)) := by ext j; simp [mem_satellites,link_iff]
  have nd : (satellites cs).Nodup := List.nodup_dedup _
  rw [degrees,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nd.filter _),eq,v.direct_degree]

theorem bound_future {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (i : Fin cs.length) :
    (future s i).length≤D (.owner i) := by
  classical
  let e : Fin cs.length ↪ Index cs := ⟨Kind.owner, fun _ _ h => Kind.owner.inj h⟩
  let l := future s i
  have nd : l.Nodup := ((List.nodup_finRange _).filter _).filter _
  have incl : l.toFinset.map e ⊆ Finset.univ.filter (s.direct (.owner i)) := by
    intro j mem; obtain ⟨k,km,rfl⟩ := Finset.mem_map.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(List.mem_filter.mp (List.mem_toFinset.mp km)).2⟩
  simpa only [Finset.card_map,List.toFinset_card_of_nodup nd,v.direct_degree] using Finset.card_le_card incl

def options {cs : List ℕ} (i : Fin cs.length) : List ℕ :=
  (List.range (D (.owner i)+1)).flatMap (fun k => ((later i).sublistsLen k).map encode)
theorem option_mem {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (i : Fin cs.length) :
    encode (future s i)∈options i := by
  exact List.mem_flatMap.mpr ⟨(future s i).length,List.mem_range.mpr (Nat.lt_succ_of_le (bound_future s v i)),
    List.mem_map.mpr ⟨future s i,List.mem_sublistsLen_self List.filter_sublist,rfl⟩⟩

def rowNormal {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (i : Fin cs.length) : Bool :=
  (later i).all fun k => !ed i k || (later i).all fun j =>
    !(j < k && readRow cs j==readRow cs k && !ed i j) ||
    (List.finRange cs.length).any (fun h => h < i && ed h j != ed h k)
def accepts {cs : List ℕ} (p : List ℕ) (i : Fin cs.length) :=
  degrees (matrix p) i==D (.owner i) && rowNormal (matrix p) i

theorem accepts_prefix {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (i : Fin cs.length) :
    accepts ((words s).take (i.val+1)) i=true := by
  let ed := matrix ((words s).take (i.val+1)) (n:=cs.length)
  have same (j) : ed i j=s.links i j := prefix_row s v _ i j (by omega)
  have earlier (h : Fin cs.length) (lt : h < i) (j) : ed h j=s.links h j := prefix_row s v _ h j (by omega)
  apply Bool.and_eq_true_iff.mpr; constructor
  · apply beq_iff_eq.mpr; rw [← actual_degrees s v i]
    change (satellites cs).countP (link ed (.owner i))=_
    have e : link ed (.owner i)=link s.links (.owner i) := by
      funext j; cases j with | owner k => exact same k | needy _ _ => rfl | regular _ _ => rfl
    rw [e]; rfl
  · change rowNormal ed i=true
    apply List.all_eq_true.mpr; intro k laterK
    have ik : i < k := of_decide_eq_true (List.mem_filter.mp laterK).2
    cases val : ed i k with
    | false => rfl
    | true =>
      simp only [Bool.not_true,Bool.false_or]
      apply List.all_eq_true.mpr; intro j laterJ
      have ij : i < j := of_decide_eq_true (List.mem_filter.mp laterJ).2
      by_cases cond : j < k ∧ readRow cs j=readRow cs k ∧ ed i j=false
      swap
      · by_cases a : j < k <;> by_cases b : readRow cs j=readRow cs k <;> cases c : ed i j <;> simp_all
      obtain ⟨jk,tag,abs⟩ := cond
      have diff : ∃ h : Fin cs.length,h < i ∧ ed h j≠ed h k := by
        by_contra! no
        have one := v.normal i j k ij jk tag (fun h lt => by
          change s.links h j=true ↔ s.links h k=true
          rw [← earlier h lt j,← earlier h lt k,no h lt]) ((same k).symm.trans val)
        simp [← same j,abs] at one
      obtain ⟨h,lt,neq⟩ := diff
      apply Bool.or_eq_true_iff.mpr; right
      exact List.any_eq_true.mpr ⟨h,by simp,by simp [lt,neq]⟩

def walk (cs : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0,p => [p]
  | fuel+1,p =>
    if h : p.length < cs.length then
      let i : Fin cs.length := ⟨p.length,h⟩
      (options i).flatMap (fun m =>
        let q := p++[m]
        if accepts q i then walk cs fuel q else [])
    else []

theorem words_in_walk {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) :
    words s∈walk cs cs.length [] := by
  have len : (words s).length=cs.length := by simp [words]
  have go (fuel d : ℕ) (tot : d+fuel=cs.length) : words s∈walk cs fuel ((words s).take d) := by
    induction fuel generalizing d with
    | zero => simp_all [walk]
    | succ fuel ih =>
      have lt : d < cs.length := by omega
      let i : Fin cs.length := ⟨d,lt⟩
      have get : (words s)[d]'(by omega)=encode (future s i) := by simp [words,i]
      have plen : ((words s).take d).length=d := by simp [len,Nat.le_of_lt lt]
      have q : (words s).take d ++ [encode (future s i)]=(words s).take (d+1) := by
        rw [List.take_succ_eq_append_getElem (by omega),get]
      rw [walk,dif_pos (show ((words s).take d).length < cs.length by omega)]
      have ident : (⟨((words s).take d).length,by omega⟩:Fin cs.length)=i := Fin.ext plen
      simp only [ident]
      apply List.mem_flatMap.mpr; refine ⟨_,option_mem s v i,?_⟩
      rw [q,if_pos (accepts_prefix s v i)]
      exact ih (d+1) (by omega)
  simpa using go cs.length 0 (by omega)
end RootEnum2092
namespace RootAtlas2092
open RootData2092 RootModel2092 RootGrid2092 RootBox2092 RootFinite2092 RootEnum2092 RootCount2092

structure Cell where
  profile : List ℕ
  shared : ℕ
  upperRows : List ℕ
deriving DecidableEq,Repr,Inhabited
def Cell.edges (c : Cell) : Fin c.profile.length→Fin c.profile.length→Bool := matrix c.upperRows
def Settled (c : Cell) := ∃b : Array Box,b.all (checked c.edges)=true ∧
    ∀ x : ℕ→ℕ, fits (system c.edges c.shared (b.map (limits c.edges))) x →
      covered (system c.edges c.shared (b.map (limits c.edges))) x

def orderOf (cs : List ℕ) (shared : ℕ) :=
  let labels := sumField cs Row.allLeaves; let visible := sumField cs Row.seen
  2+sumField cs Row.size+(labels-visible)/3+(visible-shared)/2+shared
def allowed (cs : List ℕ) (shared : ℕ) : Bool :=
  let visible := sumField cs Row.seen
  sumField cs Row.cost % 2==0 && sumField cs Row.allDegrees % 2==0 &&
  decide (shared≤visible) && (visible-shared)%2==0 && (sumField cs Row.allLeaves-visible)%3==0 &&
  [2,3,4,5,6,7,9,10,11,12,13,16,17,18,23,24].contains (orderOf cs shared)
theorem allowed_of {cs : List ℕ} {z n : ℕ} (h : admitted cs z n) (ord : n∈orders) : allowed cs z=true := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have same : n=orderOf cs z := f
  have ol : n∈([2,3,4,5,6,7,9,10,11,12,13,16,17,18,23,24]:List ℕ) := by
    simpa [orders] using ord
  simp [allowed,a,b,c,d,e,← same,ol]
def sheet (cs : List ℕ) (z : ℕ) : List Cell :=
  if allowed cs z then (walk cs cs.length []).map (fun p => ⟨cs,z,p⟩) else []
def library : List Cell := [0,1,2].flatMap fun z => (bags 14 0 (14-6*z)).flatMap (fun cs => sheet cs z)

theorem from_library (all : ∀c∈library,Settled c) : finite_incidence_cases := by
  intro cs z n ord cap bag adm s ok
  have zmem : z∈([0,1,2]:List ℕ) := by simp; omega
  let c : Cell := ⟨cs,z,words s⟩
  have mem : c∈library := List.mem_flatMap.mpr ⟨z,zmem,List.mem_flatMap.mpr
    ⟨cs,bag,by simp only [sheet,allowed_of adm ord,if_true]; exact List.mem_map.mpr ⟨_,words_in_walk s ok,rfl⟩⟩⟩
  obtain ⟨b,verified,closed⟩ := all c mem
  have eq : s.links=c.edges := by
    funext i j
    have h := (prefix_row s ok cs.length i j i.isLt).symm
    have l : cs.length=(words s).length := by simp [words]
    rw [show List.take cs.length (words s)=words s by rw [l,List.take_length]] at h
    exact h
  refine RootFlip2092.of_oriented s ok (fun u ue uv ul => ?_)
  apply RootBox2092.good_of_cover u uv ul b
  · rw [ue,eq]; exact verified
  · rw [ue,eq]; exact closed
end RootAtlas2092

open scoped Classical in
open RootAtlas2092 RootFinite2092 in
theorem two_root_balanced_split_follows_from_the_explicit_incidence_certificate_library (verified : ∀c∈library,Settled c)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V)
    (ab : a≠b) (bare : ¬G.Adj a b) (dom : dominated G a b) (lock : locked G a b)
    (price : cheap G) : splitRoot G a b := by exact from_incidence_models (from_library verified) G a b ab bare dom lock price
