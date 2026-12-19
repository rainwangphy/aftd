import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTreeResidueModFour
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticOddOmissionCriterion
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticBoundarySlopeReciprocity
import AFTD.Kb.Tcs.QuarticSingleOmissionSlope
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# quartic_seventeen_separated_slice

Topic: graphs   Node: 8fcf1fb932ee

Provenance: original. Related work: OP-3798, testing the proposed odd omission criterion with a third-moment rank search. Experiments 68608, 68610, 68612, 68614 and 68615. The graph is verified by its incidence data and a complete enumeration in Lean. The general pair flexibility statement remains separate.

There exists a simple graph G on Fin 17 with decidable adjacency, connected and regular of degree four. The number of unordered partitions of the edges of G minus vertex zero into two spanning trees is 2 modulo 4. There are exactly 206 unordered partitions of G into two connected spanning 2-regular graphs. For some edge p and some distinct edges e,f, represent each such partition by the binary indicator x of the part missing p, a pinned even edge set. Exactly 84 such x separate e and f, meaning x(e)+x(f)=1 in the binary field. For every pair of edges j,k, including equal ones, the sum of x(j)x(k) over these 84 x is zero in the binary field.
-/

set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace Q3798Check

abbrev Site := Fin 17
abbrev Idx := Fin 34
abbrev Row := Nat × List Nat

def endsOf (i : Idx) : Site × Site := ([(0, 6), (0, 7), (0, 12), (0, 15), (1, 7), (1, 8), (1, 15), (1, 16), (2, 8), (2, 9), (2, 12), (2, 14), (3, 9), (3, 10), (3, 14), (3, 16), (4, 10), (4, 11), (4, 13), (4, 14), (5, 10), (5, 13), (5, 14), (5, 15), (6, 11), (6, 12), (6, 13), (7, 11), (7, 13), (8, 15), (8, 16), (9, 11), (9, 12), (10, 16)] : List (Site × Site))[i.val]!

def row (v : Site) : Row := ([(15, [3, 5, 9, 6, 10, 12]),
  (240, [48, 80, 144, 96, 160, 192]),
  (3840, [768, 1280, 2304, 1536, 2560, 3072]),
  (61440, [12288, 20480, 36864, 24576, 40960, 49152]),
  (983040, [196608, 327680, 589824, 393216, 655360, 786432]),
  (15728640, [3145728, 5242880, 9437184, 6291456, 10485760, 12582912]),
  (117440513, [16777217, 33554433, 67108865, 50331648, 83886080, 100663296]),
  (402653202, [18, 134217730, 268435458, 134217744, 268435472, 402653184]),
  (1610613024, [288, 536870944, 1073741856, 536871168, 1073742080, 1610612736]),
  (6442455552, [4608, 2147484160, 4294967808, 2147487744, 4294971392, 6442450944]),
  (8591056896, [73728, 1056768, 8589942784, 1114112, 8590000128, 8590983168]),
  (2298609664, [16908288, 134348800, 2147614720, 150994944, 2164260864, 2281701376]),
  (4328522756, [1028, 33554436, 4294967300, 33555456, 4294968320, 4328521728]),
  (337903616, [2359296, 67371008, 268697600, 69206016, 270532608, 335544320]),
  (4737024, [18432, 526336, 4196352, 540672, 4210688, 4718592]),
  (545259592, [72, 8388616, 536870920, 8388672, 536870976, 545259520]),
  (9663709312, [32896, 1073741952, 8589934720, 1073774592, 8589967360, 9663676416])] : List Row)[v.val]!

def orderV : List Site := [0,12,6,2,9,11,7,13,4,14,3,10,5,16,8,1,15]
def slots : List Row := orderV.map row
def full : Nat := 2^34-1
def invM (x : Nat) := full ^^^ x

def extend : List Row → Nat → Nat → List Nat
  | [], _, x => [x]
  | (s,os)::tail, m, x =>
    os.flatMap fun u => if (x &&& s) == (u &&& m) then
      extend tail (m ||| s) (x ||| u) else []

def wave (x r s : Nat) : Nat := if (r &&& s) == 0 then r else r ||| (x &&& s)
def sweep (x : Nat) : Nat → Nat := ((List.finRange 17).map (fun v => (row v).1)).foldl (wave x)
def spanM (x : Nat) := let f := sweep x; f (f (f (f (f (x &&& (row 0).1)))))
def splitM (x r : Nat) := r != 0 && r != x && (r &&& x) == r &&
  slots.all (fun a => (a.1 &&& r) == 0 || (a.1 &&& r) == (a.1 &&& x))
def reject (x : Nat) := splitM x (spanM x)
def survivors := (extend slots 1 0).filter fun x => !reject x && !reject (invM x)
def checks (x : Nat) := slots.all (fun a => a.2.contains (x &&& a.1)) && spanM x == x
def cert (x : Nat) := decide (x < 2^34) && !x.testBit 0 && checks x && checks (invM x)
def tours17 : List Nat := [11371107734, 11907978582, 3586733510, 11102950758, 10290943574, 10288256598, 10028799590, 9357842086, 
  9895163494, 9892877926, 3854919318, 3847603798, 11371136566, 3852232342, 11368449590, 3848054358, 
  3847593046, 3046743206, 9452082118, 9449395142, 11335918486, 11872789334, 3552928710, 11069145958, 
  3550241734, 11066458982, 3006907334, 10257578582, 9456728742, 9993599590, 3819268758, 11335486006, 
  3815090774, 3812403798, 3549809254, 3016075942, 3552946790, 3551111782, 9368196038, 11387954070, 
  11924824918, 11386119062, 3469042630, 2924856262, 10985259878, 3466355654, 10982572902, 2923021254, 
  9372842662, 3868617366, 11384834614, 3865291350, 3465923174, 2932189862, 3467225702, 13516825494, 
  14053696342, 5733835718, 13250052966, 5731148742, 13247365990, 5190099910, 5599749062, 5055562694, 
  13115966310, 5056013254, 5056865222, 13516364182, 14053235030, 14053685590, 5189638598, 5055551942, 
  5597051334, 13113268582, 5053716934, 7613032790, 7073474966, 7610345814, 5993310806, 5196982950, 
  5059758758, 5061061286, 11328574874, 11069117866, 3546035658, 11062252906, 3546887626, 11063104874, 
  9988101738, 9452082858, 9988953706, 9989404266, 9317996202, 9854867050, 9315309226, 11872779322, 
  3008732330, 3006897322, 3543768170, 11380610458, 11381912986, 11119318442, 10982544810, 10985682346, 
  10983396778, 3463001546, 10979218794, 11922990650, 3058943658, 3059394218, 3596265066, 3461727850, 
  3462178410, 2923021994, 2926159530, 3463030378, 11924814906, 11922529338, 11922979898, 3058932906, 
  3595803754, 13478814618, 5691302858, 13207520106, 13080748970, 13213522346, 13216659882, 5691292106, 
  13207509354, 13080287658, 5559892426, 13076109674, 5557205450, 13080738218, 13073422698, 5156285098, 
  5153999530, 5157137066, 5694007914, 5020363434, 5557234282, 13132784554, 5610103754, 13126321002, 
  5607416778, 13130949546, 13123634026, 7083829658, 6824372650, 6821685674, 6687599018, 5609269866, 
  5606984298, 5070564010, 9892025916, 1834759836, 9350977084, 3583624764, 3586762300, 9451230108, 
  9986265948, 9452532636, 9053164460, 1533621196, 9049838444, 3545613148, 9995434556, 1935882908, 
  9452100156, 1933195932, 9993599548, 9449413180, 1532336748, 993630892, 1530501740, 3550259772, 
  9367344028, 9365509020, 9902379868, 9368646556, 9106052012, 9103365036, 1582969804, 9099187052, 
  2924856220, 3461727068, 2660877228, 9911548476, 1851996828, 9368214076, 1849309852, 9365527100, 
  1045666476, 1582537324, 3469060668, 3466373692, 5726520156, 5592433500, 5592884060, 5590598492, 
  5055551900, 5592422748, 5731166780, 5596629564, 5597080124, 5597932092]
def sep (x : Nat) := x.testBit 17 != x.testBit 21
def sparse (j : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (if x.testBit j then x else 0) ^^^ sparse j xs
def checked17 := tours17.all cert && (List.range 34).all (fun j => sparse j (tours17.filter sep) == 0)




theorem checkTable : checked17 = true := by decide +kernel
theorem allFound : survivors = tours17 := by decide +kernel
end Q3798Check
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace Q3798Check
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

def lab (i : Idx) := s((endsOf i).1,(endsOf i).2)
def net : SimpleGraph Site := fromEdgeSet (Set.range lab)
instance netDec : DecidableRel net.Adj := Classical.decRel _

lemma lab_mem (i : Idx) : lab i ∈ net.edgeSet := by
  have h : ∀ j : Idx, (endsOf j).1 ≠ (endsOf j).2 := by decide +kernel
  rw [net,edgeSet_fromEdgeSet]
  exact ⟨⟨i,rfl⟩,by simp [lab,h i]⟩

def key : Idx ≃ net.edgeSet :=
  Equiv.ofBijective (fun i => ⟨lab i,lab_mem i⟩) (by
    constructor
    · have h : ∀ i j : Idx,
          ((endsOf i).1=(endsOf j).1 ∧ (endsOf i).2=(endsOf j).2 ∨
           (endsOf i).1=(endsOf j).2 ∧ (endsOf i).2=(endsOf j).1) → i=j := by decide +kernel
      intro i j e
      exact h i j (Sym2.eq_iff.mp (congrArg Subtype.val e))
    · rintro ⟨e,he⟩
      rw [net,edgeSet_fromEdgeSet] at he
      obtain ⟨i,hi⟩ := he.1
      exact ⟨i,Subtype.ext hi⟩)

lemma flag (v : Site) (i : Idx) : (row v).1.testBit i.val = true ↔ v ∈ (key i).val := by
  have h : ∀ u : Site, ∀ j : Idx, (row u).1.testBit j.val = true ↔
        u=(endsOf j).1 ∨ u=(endsOf j).2 := by decide +kernel
  change _ ↔ v ∈ lab i
  rw [h]
  simp [lab]

def short (x : Nat) := x < 2^34
lemma bounded (v : Site) : short (row v).1 := by
  exact (show ∀ w : Site, (row w).1 < 2^34 by decide +kernel) v

lemma high {x i : Nat} (hx : short x) (hi : 34 ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

def pick (x : Nat) := univ.filter fun e : net.edgeSet => x.testBit (key.symm e).val = true

lemma pick_mem (x : Nat) (i : Idx) : key i ∈ pick x ↔ x.testBit i.val = true := by
  simp [pick]

lemma pick_inj {x y : Nat} (hx : short x) (hy : short y) (eq : pick x=pick y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<34
  · exact Bool.eq_iff_iff.mpr (by rw [←pick_mem x ⟨i,h⟩,←pick_mem y ⟨i,h⟩,eq])
  · rw [high hx (by omega),high hy (by omega)]

lemma hit_all (X : Finset net.edgeSet) : ∃ x, short x ∧ pick x=X := by
  induction X using Finset.induction_on with
  | empty => exact ⟨0,by unfold short; decide,by ext; simp [pick]⟩
  | @insert e S _ ih =>
    obtain ⟨x,hx,rfl⟩ := ih
    obtain ⟨i,rfl⟩ := key.surjective e
    refine ⟨x ||| 2^i.val,?_,?_⟩
    · unfold short
      by_contra! h
      obtain ⟨j,hj,hh⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
      simp [high hx hj,Nat.testBit_two_pow,show i.val≠j by omega] at hh
    · ext f
      obtain ⟨j,rfl⟩ := key.surjective f
      rw [mem_insert,pick_mem,pick_mem]
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,Fin.val_inj,key.injective.eq_iff]
      rw [eq_comm (a:=i),or_comm]

lemma inv_short {x} (hx : short x) : short (invM x) := by
  unfold short
  by_contra! h
  obtain ⟨j,hj,hh⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  rw [invM,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,high hx hj] at hh
  simp [not_lt.mpr hj] at hh

lemma pick_inv (x : Nat) : pick (invM x) = (pick x)ᶜ := by
  ext f
  obtain ⟨j,rfl⟩ := key.surjective f
  rw [mem_compl,pick_mem,pick_mem]
  rw [invM,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [j.isLt]

lemma sites_all (v : Site) : row v ∈ slots :=
  List.mem_map.mpr ⟨v,(show ∀ i : Site, i∈orderV by decide +kernel) v,rfl⟩

lemma slots_sub {q : Row} (h : q∈slots) : ∃ i, row i = q := by
  obtain ⟨v,_,e⟩ := List.mem_map.mp h
  exact ⟨v,e⟩
end
end Q3798Check

set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace Q3798Check
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

def duo (i j : Idx) := 2^i.val ||| 2^j.val
lemma bit_duo (i j : Idx) (k : Nat) :
    (duo i j).testBit k = true ↔ i.val=k ∨ j.val=k := by simp [duo,Nat.testBit_two_pow]

lemma pick_duo (i j : Idx) : pick (duo i j) = {key i,key j} := by
  ext e
  obtain ⟨k,rfl⟩ := key.surjective e
  rw [pick_mem,bit_duo]
  rw [mem_insert,mem_singleton,key.injective.eq_iff,key.injective.eq_iff,Fin.val_inj,Fin.val_inj]
  exact or_congr eq_comm eq_comm

lemma slot_pick (x : Nat) (v : Site) :
    pick (x &&& (row v).1) = (pick x).filter (fun e => v ∈ e.val) := by
  ext e
  obtain ⟨k,rfl⟩ := key.surjective e
  simp only [pick_mem,mem_filter,Nat.testBit_and,Bool.and_eq_true,flag]

lemma slot_deg (x : Nat) (v : Site) :
    (graph net (pick x)).degree v = 2 ↔ x &&& (row v).1 ∈ (row v).2 := by
  rw [graph_degree,←slot_pick,card_eq_two]
  constructor
  · rintro ⟨e,f,ne,eq⟩
    obtain ⟨i,rfl⟩ := key.surjective e
    obtain ⟨j,rfl⟩ := key.surjective f
    have c : ∀ u : Site, ∀ a b : Idx, a≠b →
        (row u).1.testBit a.val=true → (row u).1.testBit b.val=true →
        duo a b ∈ (row u).2 := by decide +kernel
    have h (k : Idx) : (x &&& (row v).1).testBit k.val=true ↔ i=k ∨ j=k := by
      rw [←pick_mem,eq]
      simp [eq_comm]
    have hs : x &&& (row v).1=duo i j := by
      apply Nat.eq_of_testBit_eq
      intro k
      apply Bool.eq_iff_iff.mpr
      rw [bit_duo]
      by_cases hk : k<34
      · simpa only [← Fin.val_inj] using h ⟨k,hk⟩
      simp [high (bounded v) (le_of_not_gt hk),show i.val≠k by omega,show j.val≠k by omega]
    rw [hs]
    apply c v i j (mt (congrArg key) ne)
    · exact (Bool.and_eq_true _ _|>.mp (show (x.testBit i.val && (row v).1.testBit i.val) = true by rw [← Nat.testBit_and]; exact (h i).mpr (Or.inl rfl))).2
    · exact (Bool.and_eq_true _ _|>.mp (show (x.testBit j.val && (row v).1.testBit j.val) = true by rw [← Nat.testBit_and]; exact (h j).mpr (Or.inr rfl))).2
  · intro hu
    have c : ∀ u : Site, ∀ w ∈ (row u).2, ∃ a b : Idx, a≠b ∧ w=duo a b := by decide +kernel
    obtain ⟨i,j,ne,h⟩ := c v _ hu
    exact ⟨key i,key j,key.injective.ne ne,by rw [h,pick_duo]⟩

lemma netReg : net.IsRegularOfDegree 4 := by
  intro v
  rw [←card_star]
  have z : (univ.filter fun i : Idx => (row v).1.testBit i.val=true).card = 4 :=
    (show ∀ u : Site, (univ.filter fun i : Idx => (row u).1.testBit i.val=true).card = 4 by decide +kernel) v
  rw [←z]
  symm
  apply card_bij (fun i _ => key i)
  · intro i hi
    simpa only [Q3798Graph.star,mem_filter,flag,mem_univ] using hi
  · exact fun _ _ _ _ h => key.injective h
  · intro e he
    obtain ⟨i,rfl⟩ := key.surjective e
    exact ⟨i,by simpa only [Q3798Graph.star,mem_filter,flag,mem_univ] using he,rfl⟩
end
end Q3798Check

set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace Q3798Check
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

lemma enumerate_masks (x m : Nat) (ls : List Row)
    (h : ∀ a∈ls, x &&& a.1 ∈ a.2) :
    x &&& ls.foldl (fun y a => y ||| a.1) m ∈ extend ls m (x &&& m) := by
  induction ls generalizing m with
  | nil => simp [extend]
  | cons a ls ih =>
    rcases a with ⟨s,os⟩
    rw [extend,List.mem_flatMap]
    refine ⟨x &&& s,h (s,os) (by simp),?_⟩
    have e : (x &&& m) &&& s = (x &&& s) &&& m := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and]
      cases x.testBit i <;> cases m.testBit i <;> cases s.testBit i <;> rfl
    have f : (x &&& m) ||| (x &&& s) = x &&& (m ||| s) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and,Nat.testBit_or]
      cases x.testBit i <;> cases m.testBit i <;> cases s.testBit i <;> rfl
    rw [if_pos (beq_iff_eq.mpr e),f]
    exact ih (m ||| s) (fun a ha => h a (List.mem_cons_of_mem _ ha))

lemma includes {x : Nat} (hx : short x) (h0 : key 0 ∉ pick x)
    (hr : (graph net (pick x)).IsRegularOfDegree 2) : x ∈ extend slots 1 0 := by
  have t := enumerate_masks x 1 slots (by
    intro a ha
    obtain ⟨v,rfl⟩ := slots_sub ha
    exact (slot_deg x v).mp (hr v))
  have z : x &&& 1=0 := by
    rw [pick_mem] at h0
    have hz : x.testBit 0=false := Bool.eq_false_iff.mpr h0
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,show (1:Nat)=2^0 by decide,Nat.testBit_two_pow]
    by_cases w : 0=i
    · subst i; simp [hz]
    simp [w]
  rw [z,show slots.foldl (fun y a => y ||| a.1) 1 = full by decide +kernel,
    full,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx] at t
  exact t

lemma hit (x : Nat) (v : Site) :
    (x &&& (row v).1)≠0 ↔ ∃ e ∈ pick x, v∈e.val := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and,Bool.and_eq_true] at hi
    have lt : i<34 := by
      by_contra! k
      simp [high (bounded v) k] at hi
    let j : Idx := ⟨i,lt⟩
    exact ⟨key j,(pick_mem x j).mpr hi.1,(flag v j).mp hi.2⟩
  · rintro ⟨e,he,hv⟩ h
    obtain ⟨i,rfl⟩ := key.surjective e
    have one : (x &&& (row v).1).testBit i.val=true := by
      rw [Nat.testBit_and,Bool.and_eq_true,flag,←pick_mem]
      exact ⟨he,hv⟩
    simp [h] at one
end
end Q3798Check

set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace Q3798Check
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

lemma access {x : Nat} {e : net.edgeSet} (he : e∈pick x) {i j : Site}
    (hi : i∈e.val) (hj : j∈e.val) : (graph net (pick x)).Reachable i j := by
  obtain ⟨a,b,hab,_,_⟩ := ends net e
  have h : (graph net (pick x)).Adj a b :=
    (graph_edges net (pick x) s(a,b)).mpr ⟨e,he,hab⟩
  rw [hab,Sym2.mem_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact .refl _
  · exact h.reachable
  · exact h.symm.reachable
  · exact .refl _

def marked (x r : Nat) :=
  ∀ e∈pick r, ∀ v ∈ e.val, (graph net (pick x)).Reachable 0 v

lemma wave_mark {x r : Nat} (h : marked x r) (v : Site) :
    marked x (wave x r (row v).1) := by
  unfold wave
  split
  · exact h
  next he =>
    obtain ⟨e,er,ev⟩ := (hit r v).mp (by simpa using he)
    intro f hf j hj
    obtain ⟨i,rfl⟩ := key.surjective f
    rw [pick_mem,Nat.testBit_or,Bool.or_eq_true,←pick_mem,←pick_mem,slot_pick,mem_filter] at hf
    rcases hf with hi | ⟨hi,hv⟩
    · exact h _ hi j hj
    · exact (h _ er v ev).trans (access hi hv hj)

lemma sweep_mark {x r : Nat} (h : marked x r) : marked x (sweep x r) := by
  suffices ∀ ls : List Site, marked x ((ls.map (fun v => (row v).1)).foldl (wave x) r) from
    this (List.finRange 17)
  intro ls
  induction ls generalizing r with
  | nil => exact h
  | cons v ls ih => exact ih (wave_mark h v)

lemma cert_tour (x : Nat) (h : checks x = true) : tour (graph net (pick x)) := by
  rw [checks,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  have hr : (graph net (pick x)).IsRegularOfDegree 2 :=
    fun v => (slot_deg x v).mpr (List.contains_iff_mem.mp (h.1 _ (sites_all v)))
  refine ⟨?_,hr⟩
  have hm : marked x (x &&& (row 0).1) := by
    intro e he v hv
    rw [slot_pick,mem_filter] at he
    exact access he.1 he.2 hv
  have hspan : marked x (spanM x) := sweep_mark (sweep_mark (sweep_mark (sweep_mark (sweep_mark hm))))
  rw [h.2] at hspan
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨0,fun v => ?_⟩
  have hv := hr v
  rw [graph_degree] at hv
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < _ by rw [hv]; decide)
  exact hspan e (mem_filter.mp he).1 v (mem_filter.mp he).2

lemma survives {x : Nat} (hx : short x) (hc : (graph net (pick x)).Connected) :
    reject x = false := by
  let r := spanM x
  by_contra! h
  have ht : splitM x r = true := Bool.eq_true_of_not_eq_false h
  simp only [splitM,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true,Bool.or_eq_true] at ht
  have clip : r &&& x = r := ht.1.2
  have hr : short r := by
    unfold short
    by_contra! hge
    obtain ⟨i,hi,one⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hge
    rw [←clip,Nat.testBit_and,high hx hi] at one
    simp at one
  have active (i : Site) (hi : (r &&& (row i).1)≠0) :
      (row i).1 &&& r=(row i).1 &&& x :=
    (ht.2 _ (sites_all i)).resolve_left (by rw [Nat.and_comm]; exact hi)
  have nextEdge (i : Site) (hi : (r &&& (row i).1)≠0) (e : net.edgeSet) (he : e∈pick x)
      (ei : i∈e.val) : e∈pick r := by
    obtain ⟨j,rfl⟩ := key.surjective e
    have w := congrArg (fun u : Nat => u.testBit j.val) (active i hi)
    rw [pick_mem] at he ⊢
    simpa only [Nat.testBit_and,(flag i j).mpr ei,Bool.true_and,he] using w
  obtain ⟨k,hk⟩ := Nat.exists_testBit_of_ne_zero ht.1.1.1
  have lt : k<34 := by
    by_contra! hge
    simp [high hr hge] at hk
  let j : Idx := ⟨k,lt⟩
  obtain ⟨a,b,hab,_,_⟩ := ends net (key j)
  have start : (r &&& (row a).1) ≠ 0 :=
    (hit r a).mpr ⟨key j,(pick_mem r j).mpr hk,by simp [hab]⟩
  have reach {v w : Site} (p : (graph net (pick x)).Walk v w) :
      (r &&& (row v).1)≠0 → (r &&& (row w).1)≠0 := by
    induction p with
    | nil => exact id
    | @cons v t u adj _ ih =>
      intro hv
      obtain ⟨e,he,eq⟩ := (graph_edges net (pick x) s(v,t)).mp adj
      apply ih
      exact (hit r t).mpr ⟨e,nextEdge v hv e he (by simp [eq]),by simp [eq]⟩
  apply ht.1.1.2
  apply pick_inj hr hx
  ext f
  constructor
  · obtain ⟨i,rfl⟩ := key.surjective f
    rw [pick_mem,pick_mem]
    intro h1
    rw [←clip,Nat.testBit_and,Bool.and_eq_true] at h1
    exact h1.2
  · intro hf
    obtain ⟨v,w,he,_,_⟩ := ends net f
    obtain ⟨p⟩ := hc a v
    exact nextEdge v (reach p start) f hf (by simp [he])
end
end Q3798Check

set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace Q3798Check
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

abbrev pin := key 0
def cuts := (parts net tour).filter fun X => pin∉X
lemma table_hit (x : Nat) (hx : x ∈ tours17) : short x ∧ pick x ∈ cuts := by
  have h := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp checkTable).1 x hx
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  rw [cuts,mem_filter,parts_mem,←pick_inv]
  refine ⟨h.1.1.1,⟨cert_tour _ h.1.2,cert_tour _ h.2⟩,?_⟩
  rw [pin,pick_mem]
  exact Bool.eq_false_iff.mp h.1.1.2

lemma table_cover (X : Finset net.edgeSet) (hX : X ∈ cuts) :
    ∃ x ∈ tours17, pick x=X := by
  obtain ⟨x,hx,rfl⟩ := hit_all X
  rw [cuts,mem_filter,parts_mem,←pick_inv] at hX
  refine ⟨x,?_,rfl⟩
  rw [←allFound,survivors,List.mem_filter]
  refine ⟨includes hx hX.2 hX.1.1.2,?_⟩
  rw [survives hx hX.1.1.1,survives (inv_short hx) hX.1.2.1]
  rfl

lemma reindex_sum {R : Type} [AddCommMonoid R] (f : Finset net.edgeSet → R) :
    (∑ X∈cuts,f X)=∑ x∈tours17.toFinset, f (pick x) := by
  symm
  apply sum_bij (fun x _ => pick x)
  · intro x h
    exact (table_hit x (List.mem_toFinset.mp h)).2
  · intro x h y g
    exact pick_inj (table_hit x (List.mem_toFinset.mp h)).1 (table_hit y (List.mem_toFinset.mp g)).1
  · intro X h
    obtain ⟨x,hx,e⟩ := table_cover _ h
    exact ⟨x,List.mem_toFinset.mpr hx,e⟩
  · intros; rfl

lemma noDup17 : tours17.Nodup := by decide +kernel

lemma countTour : Nat.card (unord net tour)=206 := by
  rw [←pinned_parts net pin]
  have h := reindex_sum (fun _ => (1:Nat))
  simpa only [cuts,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,List.toFinset_card_of_nodup noDup17,
    show tours17.length=206 by decide +kernel] using h

lemma netConn : net.Connected := by
  have h := (table_hit 10982572902 (by decide +kernel)).2
  have t := ((parts_mem net tour _).mp (mem_filter.mp h).1).1.1
  exact t.mono (le_sup_left.trans (graph_pair net _).2.le)

lemma countTree : Nat.card (unord (drop net 0) SimpleGraph.IsTree)%4=2 := by
  have h := quartic_tree_residue_mod_four 17 (by decide) net netConn netReg 0
  have c := h
  have hT := countTour
  unfold unord tour at hT
  simp only [and_assoc] at hT
  dsimp only at c
  rw [hT,show Nat.choose (17+1) 2=153 by decide] at c
  change Nat.card (unord (drop net 0) SimpleGraph.IsTree) % 4 = 2
  change 206%4 = (153 * Nat.card (unord (drop net 0) SimpleGraph.IsTree))%4 at c
  omega
end
end Q3798Check

set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace Q3798Check
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

open Q3798Fiber

def entry (i : Idx) (x : Nat) : F := if x.testBit i.val then 1 else 0

lemma entry_pick (i : Idx) (x : Nat) : enc (pick x) (key i)=entry i x := by
  simp [enc,pick_mem,entry]

lemma entry_sparse (i j : Idx) (xs : List Nat) :
    entry j (sparse i.val xs) = (xs.map (fun x => entry i x * entry j x)).sum := by
  induction xs with
  | nil => simp [sparse,entry]
  | cons x xs ih =>
    rw [sparse,List.map_cons,List.sum_cons,←ih]
    let t := sparse i.val xs
    change entry j ((if x.testBit i.val then x else 0) ^^^ t) = _ + entry j t
    unfold entry
    rw [Nat.testBit_xor]
    cases h : x.testBit i.val <;> cases g : x.testBit j.val <;> cases w : t.testBit j.val <;>
      simp [h,g,w] <;> decide

lemma sep_spec (x : Nat) : entry 17 x + entry 21 x = 1 ↔ sep x = true := by
  change (if x.testBit 17 then (1:F) else 0) + (if x.testBit 21 then 1 else 0) = 1 ↔
    (x.testBit 17 != x.testBit 21)=true
  cases x.testBit 17 <;> cases x.testBit 21 <;> decide

def partSum (j k : net.edgeSet) (X : Finset net.edgeSet) : F :=
  if enc X (key 17)+enc X (key 21)=1 then enc X j * enc X k else 0

lemma moment_zero (j k : net.edgeSet) : ∑ X∈cuts,partSum j k X = 0 := by
  obtain ⟨a,rfl⟩ := key.surjective j
  obtain ⟨b,rfl⟩ := key.surjective k
  rw [reindex_sum]
  simp only [partSum,entry_pick,sep_spec]
  rw [←sum_filter]
  have f : (tours17.toFinset.filter (fun x => sep x = true))=(tours17.filter sep).toFinset := by
    ext; simp
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp checkTable).2 a.val
    (List.mem_range.mpr a.isLt)
  rw [beq_iff_eq] at h
  rw [f,List.sum_toFinset _ (noDup17.filter _),←entry_sparse,h]
  simp [entry]

lemma no_witness (j k : net.edgeSet) :
    (∑ x : pinned net pin, if dec x.val∈parts net tour ∧
      (bitAt net pin (key 17) + bitAt net pin (key 21)) x = 1 then x.val j*x.val k else 0) = 0 := by
  let f (X : Finset net.edgeSet) := if X∈parts net tour then partSum j k X else 0
  have hs : ((family net).filter (fun X => pin∉X)).filter (fun X => X∈parts net tour)=cuts := by
    ext X
    simp only [cuts,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨tour_mem net _ h.1,h.2⟩,h.1⟩⟩
  have h := pin_sum net pin f
  unfold f at h
  conv_rhs at h => rw [←sum_filter,hs,moment_zero]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro x _
  simp only [partSum,enc_dec,LinearMap.add_apply,bitAt,LinearMap.coe_mk,AddHom.coe_mk]
  split_ifs <;> grind
end
end Q3798Check

set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace Q3798Check
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

lemma countSep :
    (∑ x : pinned net pin, if dec x.val∈parts net tour ∧ x.val (key 17)+x.val (key 21) = 1
      then 1 else (0:Nat)) = 84 := by
  let w (X : Finset net.edgeSet) := if enc X (key 17)+enc X (key 21)=1 then 1 else (0:Nat)
  let f (X : Finset net.edgeSet) := if X∈parts net tour then w X else 0
  have hs : ((family net).filter (fun X => pin∉X)).filter (fun X => X∈parts net tour)=cuts := by
    ext X
    simp only [cuts,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨tour_mem net _ h.1,h.2⟩,h.1⟩⟩
  have h := pin_sum net pin f
  unfold f at h
  conv_rhs at h => rw [←sum_filter,hs,reindex_sum]
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro x _
    simp only [w,enc_dec]
    split_ifs <;> grind
  · simp only [w,entry_pick,sep_spec]
    rw [List.sum_toFinset _ noDup17]
    decide +kernel
end
end Q3798Check

open Q3798Graph Q3798Fourier Q3798Fiber in
open scoped Classical in
theorem quartic_seventeen_separated_slice :
    ∃ (G : SimpleGraph (Fin 17)) (_d : DecidableRel G.Adj), G.Connected ∧ G.IsRegularOfDegree 4 ∧
      Nat.card (unord (drop G 0) SimpleGraph.IsTree)%4=2 ∧ Nat.card (unord G tour)=206 ∧
      ∃ p e f : G.edgeSet, e≠f ∧
        let separates := fun x : pinned G p => dec x.val∈parts G tour ∧ x.val e+x.val f=1
        (∑ x : pinned G p, if separates x then 1 else (0:ℕ)) = 84 ∧
        ∀ j k : G.edgeSet, (∑ x : pinned G p, if separates x then x.val j*x.val k else 0) = 0 := by
  open Q3798Check in
    refine ⟨net,netDec,netConn,netReg,countTree,countTour,pin,key 17,key 21,
      key.injective.ne (by decide),?_⟩
    exact ⟨countSep,no_witness⟩
