import AFTD.Prelude
import AFTD.Kb.Tcs.ValidTwoRootIncidenceDataSatisfyTheEnumeratedIntegerEquations
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromEnumeratedCubicIncidenceData
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerRealizesValidFiniteIncidenceData
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.CubicNeighborMultiplicityBoundsCertifyCutsWithPrescribedLoads
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.Tcs.C

/-!
# checked_integer_cut_boxes_certify_two_root_incidence_colorings

Topic: graphs   Node: c13e86750954

Provenance: helper lemma. Original certificate method for Question 1 of arXiv:2611.26556, OP-2092.

If a collection of checked cut boxes covers all integer solutions of the enumerated system for a valid two-root incidence model, the model admits a cut satisfying every vertex budget. The conclusion holds for either orientation of the first root switch.
-/

open Finset
namespace RootBox2092
open RootLayout2092 RootChildren2092 RootModel2092 RootFibers2092 RootCount2092 RootGrid2092

structure Box where
  red : ℕ
  heights : Array ℕ
  redSlots : Array ℕ
  choices : Array ℕ
deriving Inhabited,Repr

def colored {cs : List ℕ} (b : Box) (i : Core cs) := b.red.testBit ((vertices cs).idxOf i)
def shore (cs : List ℕ) (b : Box) := ((vertices cs).filter (colored b)).toFinset
theorem onshore {cs : List ℕ} (b : Box) (i : Core cs) : i∈shore cs b ↔ colored b i=true := by
  simp [shore,mem_vertices]

def high {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) (t : Finset (Core cs)) :=
  b.heights[(masks ed).idxOf t]?.getD 0
def redNum {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) (t : Finset (Core cs)) :=
  b.redSlots[(masks ed).idxOf t]?.getD 0
def choice {cs : List ℕ} (b : Box) (i : Index cs) := b.choices[(switches cs).idxOf i]?.getD 0

def trim {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) (a : Coord cs) : List Limit :=
  let j := (coords ed).idxOf a
  match a with
  | .leaf t => if high ed b t<height t then [⟨j,high ed b t,false⟩] else []
  | .switch i =>
    if choice b i=1 then [⟨j,0,false⟩] else if choice b i=2 then [⟨j,1,true⟩] else []
def limits {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) :=
  (coords ed).flatMap (trim ed b)
def permitted {cs : List ℕ} (b : Box) (i : Index cs) (r : Bool) : Bool :=
  if J i=1 then (choice b i).testBit (if r then 0 else 1) else true
def rangeChoices (cs : List ℕ) (b : Box) := (switches cs).all (fun i => 1≤choice b i && choice b i≤3)
def Match {cs : List ℕ} (s : Data cs) (b : Box) :=
  (∀t,s.mass t≤high s.links b t) ∧ (∀i r,s.mark r i → permitted b i r=true)

theorem marks_exclusive {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (i : Index cs) (ji : J i=1) :
    ¬(s.attach false i=true ∧ s.attach true i=true) := by
  classical
  rintro ⟨a,b⟩
  have cnt := v.root_degree i
  have eq : Finset.univ.filter (fun r : Bool => s.mark r i)=Finset.univ := by
    ext r; simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]; cases r <;> assumption
  rw [eq,ji] at cnt
  have h : (Finset.univ : Finset Bool).card=2 := by decide
  omega

theorem matched {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (b : Box)
    (legal : rangeChoices cs b=true)
    (good : ∀p∈limits s.links b,p.holds (assignment s)) : Match s b := by
  have piece (a) (mem : a∈coords s.links) (p) (pm : p∈trim s.links b a) :=
    good p (List.mem_flatMap.mpr ⟨a,mem,pm⟩)
  constructor
  · intro t
    by_cases m : t∈masks s.links
    swap
    · have h := mt (positive_in s v) m; omega
    have mem : Coord.leaf t∈coords s.links := List.mem_append_left _ (List.mem_map.mpr ⟨t,m,rfl⟩)
    by_cases h : high s.links b t<height t
    · have hit := piece _ mem ⟨(coords s.links).idxOf (.leaf t),high s.links b t,false⟩ (by simp [trim,h])
      change assignment s ((coords s.links).idxOf (.leaf t))≤high s.links b t at hit
      rw [at_var s mem] at hit; exact hit
    · exact (le_height s v t).trans (Nat.le_of_not_gt h)
  · intro i r mark
    by_cases ji : J i=1
    swap
    · simp [permitted,ji]
    have sw : i∈switches cs := List.mem_filter.mpr ⟨mem_satellites _,by simp [ji]⟩
    have mem : Coord.switch i∈coords s.links := List.mem_append_right _ (List.mem_map.mpr ⟨i,sw,rfl⟩)
    have bnd := List.all_eq_true.mp legal i sw
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bnd
    have h1 (one : choice b i=1) : s.attach false i=false := by
      have hit := piece _ mem ⟨(coords s.links).idxOf (.switch i),0,false⟩ (by simp [trim,one])
      change assignment s ((coords s.links).idxOf (.switch i))≤0 at hit
      rw [at_var s mem] at hit; cases e : s.attach false i <;> simp_all [value]
    have h2 (two : choice b i=2) : s.attach false i=true := by
      have hit := piece _ mem ⟨(coords s.links).idxOf (.switch i),1,true⟩ (by simp [trim,two])
      change 1≤assignment s ((coords s.links).idxOf (.switch i)) at hit
      rw [at_var s mem] at hit; cases e : s.attach false i <;> simp_all [value]
    change s.attach r i=true at mark
    rcases (show choice b i=1 ∨ choice b i=2 ∨ choice b i=3 by omega) with one|two|three
    · cases r
      · simp [h1 one] at mark
      · simp [permitted,ji,one]
    · cases r
      · simp [permitted,ji,two] <;> decide
      · exact False.elim (marks_exclusive s v i ji ⟨h2 two,mark⟩)
    · cases r <;> simp [permitted,ji,three] <;> decide

def actual {cs : List ℕ} (s : Data cs) : Core cs → Core cs → Bool
  | .inl _,.inl _ => false
  | .inl r,.inr i | .inr i,.inl r => s.attach r i
  | .inr i,.inr j => link s.links i j
theorem actual_rel {cs : List ℕ} (s : Data cs) (i j : Core cs) : actual s i j=true ↔ rel s i j := by
  cases i <;> cases j <;> simp [actual,rel,Data.mark,link_iff]
def possible {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) : Core cs → Core cs → Bool
  | .inl _,.inl _ => false
  | .inl r,.inr i | .inr i,.inl r => permitted b i r
  | .inr i,.inr j => link ed i j
theorem maybe {cs : List ℕ} (s : Data cs) (b : Box) (m : Match s b) (i j : Core cs) :
    actual s i j=true → possible s.links b i j=true := by
  cases i with
  | inl r => cases j with
    | inl _ => exact id
    | inr i => exact m.2 i r
  | inr i => cases j with
    | inl r => exact m.2 i r
    | inr _ => exact id

def crossed {cs : List ℕ} (b : Box) (i j : Core cs) := colored b i != colored b j
def outside {cs : List ℕ} (p : Core cs → Core cs → Bool) (b : Box) (i : Core cs) :=
  (satellites cs).countP (fun j => p i (.inr j) && crossed b i (.inr j))
def roots {cs : List ℕ} (p : Core cs → Core cs → Bool) (b : Box) (i : Core cs) :=
  [false,true].countP (fun r => p i (.inl r) && crossed b i (.inl r))
def directBill {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) (i : Core cs) :=
  let p := possible ed b
  outside p b i + (match i with
    | .inl _ => 0
    | .inr j => if J j=1 then min 1 (roots p b i) else roots p b i)
end RootBox2092
open Finset
namespace RootBox2092
open RootLayout2092 RootChildren2092 RootModel2092 RootFibers2092 RootCount2092 RootGrid2092
open ImmuneMixed2092 RootLift2092 GroupedCut2092

theorem crosses {cs : List ℕ} (b : Box) (i j : Core cs) :
    crossed b i j=true ↔ ¬(j∈shore cs b ↔ i∈shore cs b) := by
  rw [onshore,onshore]
  cases e : colored b i <;> cases f : colored b j <;> simp [crossed,e,f]

theorem actualBill {cs : List ℕ} (s : Data cs) (b : Box) (i : Core cs) :
    (opp (neighbors s i) (shore cs b:Set (Core cs)) i).card=outside (actual s) b i+roots (actual s) b i := by
  classical
  let test := fun j => actual s i j && crossed b i j
  have eq : opp (neighbors s i) (shore cs b:Set (Core cs)) i = ((vertices cs).filter test).toFinset := by
    ext j; simp [opp,neighbors,test,mem_vertices,actual_rel,crosses]
  rw [eq,List.toFinset_card_of_nodup ((distinct cs).filter _),← List.countP_eq_length_filter]
  change ([Sum.inl false,Sum.inl true] ++ (satellites cs).map Sum.inr).countP test=_
  rw [List.countP_append,List.countP_map,Nat.add_comm]
  rfl

theorem count_mono {α : Type*} (xs : List α) (p q : α→Bool) (inc : ∀j,p j=true → q j=true) :
    xs.countP p≤xs.countP q := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    cases v : p a <;> cases w : q a <;> simp_all [List.countP_cons] <;>
      first | omega | exact False.elim (Bool.noConfusion ((inc a v).symm.trans w))

theorem direct_le {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (b : Box) (m : Match s b) (i : Core cs) :
    (opp (neighbors s i) (shore cs b:Set (Core cs)) i).card≤directBill s.links b i := by
  rw [actualBill]
  have inc (j : Core cs) : (actual s i j && crossed b i j)=true → (possible s.links b i j && crossed b i j)=true := by
    simp only [Bool.and_eq_true]
    exact fun h => ⟨maybe s b m i j h.1,h.2⟩
  have out : outside (actual s) b i≤outside (possible s.links b) b i := count_mono _ _ _ (fun j => inc (.inr j))
  have rt : roots (actual s) b i≤roots (possible s.links b) b i := count_mono _ _ _ (fun r => inc (.inl r))
  apply Nat.add_le_add out
  cases i with
  | inl r => simp [roots,actual,List.countP_cons]
  | inr j =>
    by_cases eq : J j=1
    swap
    · simpa [eq] using rt
    simp only [eq,if_true,le_min_iff]
    refine ⟨?_,rt⟩
    have ex := marks_exclusive s v j eq
    have cmp := count_mono [false,true] (fun r => actual s (.inr j) (.inl r) && crossed b (.inr j) (.inl r))
      (fun r => s.attach r j) (fun r h => (Bool.and_eq_true_iff.mp h).1)
    apply cmp.trans
    cases a : s.attach false j <;> cases d : s.attach true j <;> simp_all [List.countP_cons]

def cubeBill {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) (i : Core cs) :=
  ((masks ed).map (fun t => if i∈t then if colored b i then high ed b t-redNum ed b t else redNum ed b t else 0)).sum
def budget {cs : List ℕ} (b : Box) (i : Core cs) : ℕ :=
  if colored b (.inl false : Core cs) && (match i with | .inl _ => true | .inr _ => false) then 1 else 2
def checked {cs : List ℕ} (ed : Fin cs.length→Fin cs.length→Bool) (b : Box) :=
  rangeChoices cs b && (vertices cs).any (colored b) && !(colored b (.inl true : Core cs)) &&
    (vertices cs).all (fun i => decide (directBill ed b i + cubeBill ed b i ≤ budget b i))

theorem pays {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (b : Box) (m : Match s b)
    (pass : checked s.links b=true) : Good s := by
  classical
  obtain ⟨⟨⟨_,non⟩,blue⟩,limit⟩ := show
    ((rangeChoices cs b=true ∧ (vertices cs).any (colored b)=true) ∧ colored b (.inl true : Core cs)=false) ∧
    (vertices cs).all (fun i => decide (directBill s.links b i+cubeBill s.links b i≤budget b i))=true by
    simpa only [checked,Bool.and_eq_true,Bool.not_eq_true'] using pass
  let ts := masks s.links
  let p := fun t => if t∈ts then redNum s.links b t else 0
  let q := fun t => if t∈ts then high s.links b t-redNum s.links b t else 0
  obtain ⟨j,_,red⟩ := List.any_eq_true.mp non
  refine ⟨shore cs b,p,q,⟨j,(onshore ..).mpr red⟩,by simp [onshore,blue],?_,?_⟩
  · intro t _
    by_cases hit : t∈ts
    · have le := m.1 t
      simp only [p,q,hit,if_true]; omega
    · have no := mt (positive_in s v) hit; omega
  · intro i
    let amt := fun t => paid (shore cs b) p q i t
    have domain := sum_over_list ts (List.nodup_dedup _) amt (by
      intro t pos; by_contra no; simp [amt,paid,p,q,no] at pos)
    have upper : (ts.map amt).sum≤cubeBill s.links b i := by
      unfold cubeBill
      change (ts.map amt).sum≤(ts.map _).sum
      have rows (ys : List (Finset (Core cs))) (inside : ∀t∈ys,t∈ts) :
          (ys.map amt).sum≤(ys.map (fun t => if i∈t then if colored b i then high s.links b t-redNum s.links b t else redNum s.links b t else 0)).sum := by
        induction ys with
        | nil => rfl
        | cons t ys ih =>
          apply Nat.add_le_add _ (ih (fun j h => inside j (List.mem_cons_of_mem _ h)))
          have h := inside t (by simp)
          by_cases mem : i∈t <;> by_cases mix : mixed t (shore cs b) <;>
            simp [amt,paid,p,q,h,mem,mix,onshore]
      exact rows ts (fun _ h => h)
    have lim := of_decide_eq_true (List.all_eq_true.mp limit i (mem_vertices _))
    have bEq : budget b i=cap (shore cs b) i := by
      cases i with
      | inl r => cases r <;> simp [budget,cap,frameIx,onshore]
      | inr j => simp [budget,cap,frameIx,onshore]
    rw [← bEq]
    exact (Nat.add_le_add (direct_le s v b m i) (domain ▸ upper)).trans lim

theorem good_of_cover {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (left : oriented s)
    (bs : Array Box) (ok : bs.all (checked s.links)=true)
    (proof : ∀x,fits (system s.links z (bs.map (limits s.links))) x →
      covered (system s.links z (bs.map (limits s.links))) x) : Good s := by
  obtain ⟨ls,mem,hit⟩ := proof _ (fits_assignment s v left _)
  change ls∈bs.map (limits s.links) at mem
  obtain ⟨b,bm,rfl⟩ := Array.mem_map.mp mem
  have yes := Array.all_eq_true_iff_forall_mem.mp ok b bm
  have legal : rangeChoices cs b=true := by
    simp only [checked,Bool.and_eq_true] at yes
    exact yes.1.1.1
  exact pays s v b (matched s v b legal hit) yes
end RootBox2092
open Finset
open scoped Classical
noncomputable section
namespace RootFlip2092
open RootLayout2092 RootModel2092 RootFibers2092 RootGrid2092 RootBox2092
open ImmuneMixed2092 GroupedCut2092 RootLift2092

def turn {cs : List ℕ} : Core cs → Core cs
  | .inl r => .inl (!r)
  | .inr i => .inr i
@[simp] theorem turn_turn {cs : List ℕ} (i : Core cs) : turn (turn i)=i := by
  cases i with | inl r => cases r <;> rfl | inr _ => rfl
def flip (cs : List ℕ) : Core cs ≃ Core cs := ⟨turn,turn,turn_turn,turn_turn⟩
def sh {cs : List ℕ} (t : Finset (Core cs)) := t.map (flip cs).toEmbedding
@[simp] theorem mem_sh {cs : List ℕ} (t : Finset (Core cs)) (i : Core cs) :
    i∈sh t ↔ turn i∈t := by
  constructor
  · rintro m; obtain ⟨j,jm,rfl⟩ := Finset.mem_map.mp m; simpa [flip] using jm
  · intro h; exact Finset.mem_map.mpr ⟨turn i,h,turn_turn i⟩
@[simp] theorem sh_sh {cs : List ℕ} (t : Finset (Core cs)) : sh (sh t)=t := by ext; simp
@[simp] theorem card_sh {cs : List ℕ} (t : Finset (Core cs)) : (sh t).card=t.card := Finset.card_map _
def blocks (cs : List ℕ) : Finset (Core cs) ≃ Finset (Core cs) := ⟨sh,sh,sh_sh,sh_sh⟩
theorem sum_sh {cs : List ℕ} (F : Finset (Core cs)→ℕ) : (∑t,F (sh t))=∑t,F t := (blocks cs).sum_comp F

def swap {cs : List ℕ} (s : Data cs) : Data cs := ⟨s.links,fun r i => s.attach (!r) i,fun t => s.mass (sh t)⟩
theorem hit_sh {cs : List ℕ} (t : Finset (Core cs)) : hit (frameIx cs) (sh t) ↔ hit (frameIx cs) t := by
  simp only [hitting,rootHit,decide_eq_true_eq,mem_sh,turn,Bool.not_false,Bool.not_true]
  tauto
theorem valid {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) : Valid (swap s) z := by
  refine ⟨v.symm,v.loopless,v.normal,?_,v.direct_degree,?_,?_,?_⟩
  · intro i
    let e : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
    have eq : (Finset.univ.filter (fun r : Bool => (swap s).mark r i)).map e.toEmbedding=
        Finset.univ.filter (fun r : Bool => s.mark r i) := by
      ext r; simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,m,rfl⟩; exact m
      · intro m; exact ⟨!r,by simpa [Data.mark,swap] using m,Bool.not_not r⟩
    rw [← v.root_degree i,← eq,Finset.card_map]
  · intro t pos
    obtain ⟨card,req⟩ := v.triple (sh t) pos
    refine ⟨(card_sh t).symm.trans card,?_,?_,?_⟩
    · intro p j mem; simpa [turn] using req.1 p j (by simpa [turn] using mem)
    · intro p j mem; simpa [turn] using req.2.1 p j (by simpa [turn] using mem)
    · intro i mem a b c d j m; simpa [turn] using req.2.2 i (by simpa [turn] using mem) a b c d j m
  · intro i vis
    let f := fun t : Finset (Core cs) => if Sum.inr i∈t ∧ (hit (frameIx cs) t ↔ vis=true) then s.mass t else 0
    calc _ = ∑t,f (sh t) := by simp only [f,swap,mem_sh,turn,hit_sh]
         _ = _ := (sum_sh f).trans (v.row_sums i vis)
  · let f := fun t : Finset (Core cs) => if (t∩frameIx cs).card=2 then s.mass t else 0
    calc _ = ∑t,f (sh t) := by simp only [f,swap,double,mem_sh,turn,Bool.not_true,Bool.not_false,and_comm]
         _ = _ := (sum_sh f).trans v.both

theorem access {cs : List ℕ} (s : Data cs) (i j : Core cs) :
    rel (swap s) (turn i) (turn j) ↔ rel s i j := by
  cases i with
  | inl r => cases j with | inl t => rfl | inr u => simp [turn,rel,Data.mark,swap]
  | inr i => cases j with | inl t => simp [turn,rel,Data.mark,swap] | inr u => rfl

theorem mixed_sh {cs : List ℕ} (t C : Finset (Core cs)) : mixed (sh t) (sh C) ↔ mixed t C := by
  simp only [mixed,sh,← Finset.map_inter,← Finset.map_sdiff,Finset.map_nonempty]
theorem mixed_comp {cs : List ℕ} (t C : Finset (Core cs)) : mixed t Cᶜ ↔ mixed t C := by
  have a : t∩Cᶜ=t \ C := by ext; simp
  have b : t \ Cᶜ=t∩C := by ext; simp
  simp [mixed,a,b,and_comm]

theorem load_sh {cs : List ℕ} (s : Data cs) (i : Core cs) (C : Finset (Core cs)) :
    (opp (neighbors s i) (sh C:Set (Core cs)) i).card=(opp (neighbors (swap s) (turn i)) (C:Set (Core cs)) (turn i)).card := by
  have eq : opp (neighbors s i) (sh C:Set (Core cs)) i = sh (opp (neighbors (swap s) (turn i)) (C:Set (Core cs)) (turn i)) := by
    ext j; simp [opp,neighbors,access]
  rw [eq,card_sh]
theorem load_comp {cs : List ℕ} (s : Data cs) (i : Core cs) (C : Finset (Core cs)) :
    opp (neighbors s i) ((Cᶜ : Finset (Core cs)) : Set (Core cs)) i=opp (neighbors s i) (C:Set (Core cs)) i := by
  ext j; simp [opp]; tauto

theorem undo {cs : List ℕ} (s : Data cs) (g : Good (swap s)) : Good s := by
  obtain ⟨C,p,q,non,blue,cover,bill⟩ := g
  let T := sh C
  let P := fun t => p (sh t); let Q := fun t => q (sh t)
  have lifts (t) (h : mixed t T) : s.mass t≤P t+Q t := by
    have hh : mixed (sh t) C := (sh_sh C) ▸ (mixed_sh t T).mpr h
    have z := cover (sh t) hh
    simpa only [swap,sh_sh] using z
  have cost (i) : (opp (neighbors s i) (T:Set (Core cs)) i).card +
      (∑t : Finset (Core cs),paid T P Q i t) ≤ cap C (turn i) := by
    rw [load_sh]
    have eq (t) : paid T P Q i t = paid C p q (turn i) (sh t) := by
      have hh : mixed (sh t) C ↔ mixed t T := by simpa [T] using mixed_sh t T
      simp only [paid,T,mem_sh,turn_turn,hh,P,Q]
    simpa only [eq,sum_sh] using bill (turn i)
  have aBlue : Sum.inl false∉T := by simpa [T,turn] using blue
  by_cases separated : (Sum.inl false : Core cs)∈C
  · have bRed : Sum.inl true∈T := by simpa [T,turn] using separated
    refine ⟨Tᶜ,Q,P,⟨.inl false,Finset.mem_compl.mpr aBlue⟩,by simpa using bRed,?_,?_⟩
    · intro t h; simpa [Nat.add_comm] using lifts t ((mixed_comp ..).mp h)
    · intro i
      have eq (t) : paid Tᶜ Q P i t=paid T P Q i t := by
        by_cases m : i∈T <;> simp [paid,mixed_comp,m]
      have capEq : cap Tᶜ i=cap C (turn i) := by
        cases i with
        | inl r => cases r <;> simp [cap,frameIx,turn,aBlue,separated]
        | inr j => simp [cap,frameIx,turn,aBlue,separated]
      simpa only [eq,capEq,load_comp] using cost i
  · have bBlue : Sum.inl true∉T := by simpa [T,turn] using separated
    refine ⟨T,P,Q,?_,bBlue,lifts,?_⟩
    · exact Finset.map_nonempty.mpr non
    · intro i; simpa [cap,separated,aBlue] using cost i

theorem of_oriented {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z)
    (cases : ∀u : Data cs, u.links=s.links → Valid u z → oriented u → Good u) : Good s := by
  by_cases ok : oriented s
  · exact cases s rfl v ok
  apply undo s
  apply cases (swap s) rfl (valid s v)
  intro i h
  have notLeft : s.attach false i=false := by
    cases e : s.attach false i
    · rfl
    · exfalso; apply ok; intro j hj; have eq := Option.some.inj (h.symm.trans hj); exact eq ▸ e
  have m : i∈switches cs := List.mem_of_mem_head? (by simpa [h])
  have ji : J i=1 := beq_iff_eq.mp (List.mem_filter.mp m).2
  have cnt := v.root_degree i
  cases right : s.attach true i with
  | true => exact right
  | false =>
    have eq : (Finset.univ.filter (fun r : Bool => s.mark r i))=∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro r _; cases r <;> simp [Data.mark,notLeft,right]
    rw [eq,ji] at cnt; simp at cnt
end RootFlip2092
end

open RootModel2092 RootGrid2092 RootBox2092 RootCount2092 in
theorem checked_integer_cut_boxes_certify_two_root_incidence_colorings {cs : List ℕ} (s : Data cs) {z : ℕ} (v : Valid s z) (bs : Array Box)
    (ok : bs.all (checked s.links)=true)
    (cover : ∀x,fits (system s.links z (bs.map (limits s.links))) x →
      covered (system s.links z (bs.map (limits s.links))) x) : Good s := by
  apply RootFlip2092.of_oriented s v
  intro u edges uv left
  apply good_of_cover u uv left bs
  · rw [edges]; exact ok
  · rw [edges]; exact cover
