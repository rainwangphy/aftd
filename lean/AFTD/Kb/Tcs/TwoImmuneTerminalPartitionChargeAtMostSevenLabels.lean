import AFTD.Prelude
import AFTD.Kb.Tcs.TwoCutEdgeBoundFromTerminalPartitionCharge
import AFTD.Kb.Tcs.TwoImmunePartitionChargeAfterNeighborForcing
import AFTD.Kb.Tcs.TwoImmuneTerminalChargeFromWeightedSimpleGraphBound
import AFTD.Kb.Tcs.DCutForcingMergesSharpEdgeBound
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_terminal_partition_charge_at_most_seven_labels

Topic: graphs   Node: e4e0375f7d2f

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384.

For a finite 2-immune graph partitioned into at most seven occupied classes, suppose merging any two occupied classes saves less than 30 in the charge that counts ordered crossings plus six times the total number of classes visible in each closed neighborhood. Then its charge is at least 6|V|+30(k−1) for k occupied classes, with natural subtraction.
-/

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
abbrev digit (k w i : ℕ) := (k >>> (w*i)) % (2^w)
def edge (c i j : ℕ) : ℕ := if i = j then 0 else ((c.testBit (8*max i j+min i j))).toNat
def ext (n c m i j : ℕ) : ℕ :=
  if i=n then (if j=n then 0 else (m.testBit j).toNat)
  else if j=n then (m.testBit i).toNat else edge c i j

def normalizable (n : ℕ) (C : Array ℕ) : Prop :=
  ∀ (A : Fin n → Fin n → ℕ), (∀ i j, A i j = A j i) → (∀ i j, A i j ≤ 1) → (∀ i, A i i = 0) →
    ∃ (ci : Fin C.size) (e : Equiv.Perm (Fin n)), ∀ i j, A (e i) (e j) = edge C[ci.val]! i.val j.val

theorem mask_exists (n : ℕ) (b : Fin n → Bool) : ∃ m : Fin (2^n), ∀ i, m.val.testBit i.val = b i := by
  induction n with
  | zero => exact ⟨⟨0,by decide⟩,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨m,h⟩ := ih (fun i => b i.succ)
    have bm : (b 0).toNat ≤ 1 := by cases b 0 <;> decide
    let q := 2*m.val+(b 0).toNat
    have hq : q < 2^(n+1) := by dsimp [q]; rw [pow_succ]; omega
    refine ⟨⟨q,hq⟩,?_⟩
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · change q.testBit 0 = b 0
      cases e : b 0 <;> simp [Nat.testBit_zero,q,e]
    · change q.testBit (j.val+1) = b j.succ
      rw [Nat.testBit_add_one,show q/2=m.val by dsimp [q]; omega]
      exact h j

def extendEquiv {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (e.symm i).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem extend_support (n : ℕ) (C : Array ℕ) (old : normalizable n C)
    (A : Fin (n+1) → Fin (n+1) → ℕ) (sym : ∀ i j, A i j = A j i)
    (bits : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i = 0) :
    ∃ (ci : Fin C.size) (m : Fin (2^n)) (e : Equiv.Perm (Fin (n+1))), ∀ i j,
      A (e i) (e j) = ext n C[ci.val]! m.val i.val j.val := by
  obtain ⟨ci,p,hp⟩ := old (fun i j => A i.castSucc j.castSucc)
    (fun _ _ => sym _ _) (fun _ _ => bits _ _) (fun _ => loop _)
  obtain ⟨m,hm⟩ := mask_exists n (fun j => decide (A (p j).castSucc (Fin.last n) = 1))
  have last (j : Fin n) : A (p j).castSucc (Fin.last n) = (m.val.testBit j.val).toNat := by
    rw [hm]
    have l := bits (p j).castSucc (Fin.last n)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp l with e|e <;> simp [e]
  refine ⟨ci,m,extendEquiv p,?_⟩
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [extendEquiv,ext,loop]
  · simpa [extendEquiv,ext,ne_of_lt j.isLt] using (sym (Fin.last n) (p j).castSucc).trans (last j)
  · simpa [extendEquiv,ext,ne_of_lt i.isLt] using last i
  · simpa [extendEquiv,ext,ne_of_lt i.isLt,ne_of_lt j.isLt] using hp i j

abbrev permNum (z i : ℕ) := digit (z >>> 11) 3 i
abbrev canonOK (n c m : ℕ) (N : Array ℕ) (z : ℕ) :=
  z%2048 < N.size ∧ (∀ i : Fin (n+1), permNum z i.val < n+1) ∧
  (∀ i j : Fin (n+1), permNum z i.val = permNum z j.val → i=j) ∧
  ∀ i j : Fin (n+1), ext n c m (permNum z i.val) (permNum z j.val) = edge N[z%2048]! i.val j.val

theorem normal_step (n : ℕ) (C N : Array ℕ) (old : normalizable n C)
    (w : Fin C.size → Fin (2^n) → ℕ) (checked : ∀ i m, canonOK n C[i.val]! m.val N (w i m)) :
    normalizable (n+1) N := by
  classical
  intro A sym bit loop
  obtain ⟨j,m,e,he⟩ := extend_support n C old A sym bit loop
  let z := w j m
  obtain ⟨bound,rng,inj,eq⟩ := checked j m
  let f : Fin (n+1) → Fin (n+1) := fun i => ⟨permNum z i.val,rng i⟩
  have fi : Function.Injective f := fun i j hij => inj i j (congrArg Fin.val hij)
  let p := Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩
  refine ⟨⟨z%2048,bound⟩,p.trans e,?_⟩
  intro i j
  exact (he (p i) (p j)).trans (eq i j)

abbrev shore (z : ℕ) {t n : ℕ} (h : Fin t) (x : Fin n) := (digit (z >>> 8) 8 h.val).testBit x.val
abbrev packOK (n : ℕ) (B : Fin n → Fin n → ℕ) (z : ℕ) :=
  let t := z % 16
  let r := (z >>> 4) % 16
  ((r=0 ∧ 0<t) ∨ 0<r ∧ r*(30*(n-1)) ≤ r*(7*total B)+8*t) ∧
  (∀ h : Fin t, (∃ x : Fin n, shore z h x=true) ∧ (∃ x : Fin n, shore z h x=false)) ∧
  (∀ (h : Fin t) (x : Fin n), load B (shore z h) x ≤ 2) ∧
  ∀ i j : Fin n, (Finset.univ.filter (fun h : Fin t => blocks B (shore z h) i j)).card ≤ r

abbrev certOK (n : ℕ) (B : Fin n → Fin n → ℕ) (z : ℕ) : Prop :=
  if z=0 then 30*(n-1) ≤ 7*total B
  else if z%256=1 then
    let s := fun i : Fin n => (z >>> 8).testBit i.val
    (∃ x, s x=true) ∧ (∃ x, s x=false) ∧ ∀ x, load B s x ≤ 1
  else packOK n B z

theorem apply_cert (n : ℕ) (B D : Fin n → Fin n → ℕ) (le : ∀ i j, D i j ≤ B i j)
    (imm : obstructs B D) (z : ℕ) (check : certOK n B z) : meets n B D := by
  unfold certOK at check
  split at check
  · unfold meets; omega
  · split at check
    · obtain ⟨l,r,one⟩ := check
      obtain ⟨x,h⟩ := imm _ ⟨l,r⟩
      rw [load_add] at h
      have small := one x
      have cap : load D (fun i : Fin n => (z >>> 8).testBit i.val) x ≤
          load B (fun i : Fin n => (z >>> 8).testBit i.val) x := by
        unfold load; apply Finset.sum_le_sum; intro y _; split_ifs
        · exact le _ _
        · rfl
      omega
    · obtain ⟨num,nt,cut,freq⟩ := check
      exact from_packing n B D le imm (z%16) ((z >>> 4)%16) (shore z) nt cut freq num

theorem certified_ext (n : ℕ) (C : Array ℕ) (old : normalizable n C)
    (w : Fin C.size → Fin (2^n) → ℕ)
    (checked : ∀ i m, certOK (n+1) (fun x y => ext n C[i.val]! m.val x.val y.val) (w i m))
    (A D : Fin (n+1) → Fin (n+1) → ℕ) (sym : ∀ i j, A i j = A j i)
    (bits : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i = 0) (le : ∀ i j, D i j ≤ A i j)
    (imm : obstructs A D) : meets (n+1) A D := by
  obtain ⟨ci,m,e,eq⟩ := extend_support n C old A sym bits loop
  let z := w ci m
  let B := fun x y : Fin (n+1) => ext n C[ci.val]! m.val x.val y.val
  let D' := fun i j => D (e i) (e j)
  have he : (fun i j => A (e i) (e j)) = B := funext fun i => funext fun j => eq i j
  have im : obstructs B D' := he ▸ transfer e A D imm
  have l : ∀ i j, D' i j ≤ B i j := fun i j => (le _ _).trans_eq (eq i j)
  have h := apply_cert (n+1) B D' l im z (checked ci m)
  unfold meets at *
  have bsum := total_transfer e A
  rw [he] at bsum
  have dsum := total_transfer e D
  change total D' = total D at dsum
  rwa [bsum,dsum] at h
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def C0 : Array ℕ := #[0]
theorem Norm0 : normalizable 0 C0 := by
  intro _ _ _ _; exact ⟨⟨0,by decide⟩,Equiv.refl _,fun i => i.elim0⟩
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def C1 : Array ℕ := #[0]
def iso1 : Array (Array ℕ) := #[#[0]]
theorem Norm1 : normalizable 1 C1 := by
  apply normal_step 0 C0 C1 Norm0 (fun i m => ((iso1[i.val]!)[m.val]!))
  decide +kernel
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def C2 : Array ℕ := #[0,256]
def iso2 : Array (Array ℕ) := #[#[16384,16385]]
theorem Norm2 : normalizable 2 C2 := by
  apply normal_step 1 C1 C2 Norm1 (fun i m => ((iso2[i.val]!)[m.val]!))
  decide +kernel
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def C3 : Array ℕ := #[0,65536,196608,196864]
def iso3 : Array (Array ℕ) := #[#[278528,278529,264193,278530],#[163841,34818,163842,278531]]
theorem Norm3 : normalizable 3 C3 := by
  apply normal_step 2 C2 C3 Norm2 (fun i m => ((iso3[i.val]!)[m.val]!))
  decide +kernel
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def C4 : Array ℕ := #[0,16777216,50331648,117440512,33619968,50397184,83951616,117506048,50528256,117637120,117637376]
def iso4 : Array (Array ℕ) := #[#[3424256,3424257,3409921,3424258,3280897,3309570,3180546,3424259],#[2506753,184322,3424260,3424261,2277378,3424262,3166213,3424263],#[2506754,2506757,2492421,3424264,2506755,2506759,2492423,3424265],#[2277382,313351,1359879,1101833,2277383,2148361,2277385,3424266]]
theorem Norm4 : normalizable 4 C4 := by
  apply normal_step 3 C3 C4 Norm3 (fun i m => ((iso4[i.val]!)[m.val]!))
  decide +kernel
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def C5 : Array ℕ := #[0,4294967296,12884901888,30064771072,64424509440,8606711808,12901679104,25786580992,30081548288,38671482880,47261417472,64441286656,12935233536,21525168128,30115102720,47294971904,55884906496,64474841088,30182211584,64541949952,21508456448,30098391040,64458129408,25820200960,30115168256,47295037440,64474906624,55918526464,64508461056,30182277120,64542015488,64475037696,64542146560,64542146816]
def iso5 : Array (Array ℕ) := #[#[36978688,36978689,36964353,36978690,36835329,36864002,36734978,36978691,35788801,35831810,35702786,36061187,34656258,35028995,33982467,36978692],#[29638657,2299906,36978693,36978694,36864005,36864006,36978695,36978696,27459586,36978697,33839110,36978698,33724422,36864010,33839112,36978699],#[29638658,29638662,29624326,36978700,29495303,36978701,36964365,36978702,27803651,29638666,29624330,36978703,27402248,36978704,36964368,36978705],#[29638659,29638664,29624328,29638670,29495304,29523982,29394958,36978706,29638660,29638667,29624331,29638673,29495307,29523985,29394961,36978707],#[27803653,3704839,11059207,8822797,20449287,36978708,10887181,36978709,27803655,3432461,36046868,36046869,27402253,34914325,33982485,36978710],#[27803654,1611784,8951821,1382414,20463629,1626133,36978711,36978712,27803656,3432464,27789333,36978713,27459598,33724441,33724440,36978714],#[27803657,3346442,29638676,1511445,20119562,16979983,18284565,16965657,27459594,25366543,26542101,25337881,27459599,36978715,27402265,36978716],#[27803658,3690512,29638677,29638680,20463632,16979993,29380632,36978717,27803659,25366545,29638678,29638682,27459601,29638684,29380634,36978718],#[27803660,1626126,8966158,8966162,20463630,20463640,20449304,8966173,27803662,27803672,27789336,8951837,27803666,27803677,27789341,36978719],#[27803663,27803673,27789337,8851485,20463633,20463642,20449306,21381151,27803665,27803674,27789338,29638687,27803667,27803678,27789342,36978720],#[27459611,3475484,11862044,8851486,20119580,17238046,18284574,17897504,27459612,25495582,26542110,26284064,27459614,27330592,27459616,36978721]]
theorem canon5part0 : ∀ (i : Fin 4) (m : Fin 16), canonOK 4 C4[0+i.val]! m.val C5 ((iso5[0+i.val]!)[m.val]!) := by decide +kernel
theorem canon5part4 : ∀ (i : Fin 4) (m : Fin 16), canonOK 4 C4[4+i.val]! m.val C5 ((iso5[4+i.val]!)[m.val]!) := by decide +kernel
theorem canon5part8 : ∀ (i : Fin 3) (m : Fin 16), canonOK 4 C4[8+i.val]! m.val C5 ((iso5[8+i.val]!)[m.val]!) := by decide +kernel
theorem Norm5 : normalizable 5 C5 := by
  apply normal_step 4 C4 C5 Norm4 (fun i m => ((iso5[i.val]!)[m.val]!))
  intro i m
  have lo := i.isLt
  change i.val < 11 at lo
  by_cases h0 : i.val < 4
  · let t : Fin 4 := ⟨i.val-0,by omega⟩
    have eq : 0+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon5part0 t m
  by_cases h4 : i.val < 8
  · let t : Fin 4 := ⟨i.val-4,by omega⟩
    have eq : 4+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon5part4 t m
  by_cases h8 : i.val < 11
  · let t : Fin 3 := ⟨i.val-8,by omega⟩
    have eq : 8+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon5part8 t m
  omega
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def C6 : Array ℕ := #[0,1099511627776,3298534883328,7696581394432,16492674416640,34084860461056,2203318222848,3302829850624,6601364733952,7700876361728,15397457756160,16496969383936,18695992639488,20895015895040,25293062406144,34089155428352,3311419785216,5510443040768,7709466296320,13207024435200,14306536062976,16505559318528,20903605829632,23102629085184,25301652340736,30799210479616,31898722107392,34097745362944,7726646165504,12124692676608,16522739187712,25318832209920,29716878721024,34114925232128,16557098926080,34149284970496,4406653222912,5506164850688,7705188106240,9904211361792,12103234617344,14302257872896,16501281128448,29695420661760,34093467172864,6609971445760,7709483073536,11008017956864,12107529584640,14306552840192,15406064467968,16505576095744,20903622606848,23102645862400,25301669117952,29699715629056,34097762140160,6622856347648,7722367975424,9921391230976,12120414486528,16518460997632,24215042392064,25314554019840,27513577275392,29712600530944,34110647042048,7726662942720,12124709453824,15423244337152,16522755964928,25318848987136,27517872242688,29716895498240,33015430381568,34114942009344,27526462177280,29725485432832,34123531943936,12141889323008,14340912578560,16539935834112,29734075367424,31933098622976,34132121878528,16557115703296,34149301747712,14306586394624,16505609650176,29699749183488,34097795694592,6618594934784,7718106562560,12116153073664,15414687956992,16514199584768,29708339118080,33006874001408,34106385629184,7726696497152,12124743008256,14323766263808,16522789519360,25318882541568,29716929052672,31915952308224,34114975563776,29734108921856,31933132177408,34132155432960,33041233739776,34140745367552,16557149257728,34149335302144,7726763606016,16522856628224,34115042672640,34149402411008,11016624734208,12116136361984,16514182873088,23111252639744,25310275895296,34106368917504,12124726296576,14323749552128,16522772807680,25318865829888,29716912340992,31915935596544,34114958852096,16557132546048,34149318590464,16518494617600,34110680662016,15423277957120,16522789584896,25318882607104,29716929118208,34114975629312,29734108987392,31933132242944,34132155498496,16557149323264,34149335367680,31941755731968,34140778987520,16557182877696,34149368922112,16522856693760,34115042738176,34149402476544,16557149454336,34149335498752,34149402607616,34149402607872]
def iso6 : Array (Array ℕ) := #[#[372523008,372523009,372508673,372523010,372379649,372408322,372279298,372523011,371333121,371376130,371247106,371605507,370200578,370573315,369526787,372523012,362946561,363003906,362874882,363347971,361828354,362315779,361269251,365182980,353441794,353943555,352897027,356925444,344510467,348553220,340166660,372523013],#[313802753,27484162,372523014,372523015,372408326,372408327,372523016,372523017,371376134,371376135,371605512,371605513,370573320,370573321,372523018,372523019,295911426,372523020,338976775,372523021,338862087,372408333,338976777,372523022,337829895,371376141,338059273,371605518,337027081,370573326,338976779,372523023],#[313802754,313802759,313788423,372523024,313659400,372523025,372508689,372523026,312612872,371605521,371591185,371605522,372523027,372523028,372508692,372523029,296370179,313802765,313788429,372523030,288499721,372523031,372508695,372523032,295839753,371605527,371591191,371605528,372523033,372523034,372508698,372523035],#[313802755,313802761,313788425,313802770,313659401,313688082,313559058,372523036,312612874,312655892,312526868,372523037,311480340,372408349,372279325,372523038,299122692,313802766,313788430,313802776,313659406,313688088,313559064,372523039,295839755,312655898,312526874,372523040,311480346,372408352,372279328,372523041],#[313802756,313802763,313788427,313802773,313659403,313688085,313559061,313802782,312612875,312655893,312526869,312885278,311480341,311853086,310806558,372523042,313802757,313802767,313788431,313802779,313659407,313688091,313559067,313802785,312612879,312655899,312526875,312885281,311480347,311853089,310806561,372523043],#[299122694,36358152,95092744,69789713,372523044,372523045,365168677,372523046,237635592,372523047,94906385,372523048,369383461,372523049,340052006,372523050,296370184,36071441,365168679,365168680,362029093,347406374,365168681,365168682,295839761,347406376,340052008,372523051,344266790,347406378,340052010,372523052],#[299122695,11198473,69918737,10969106,313688101,18309158,372523053,372523054,237649937,13965352,372523055,372523056,336912429,372523057,372523058,372523059,296370185,36071447,299108392,372523060,288571430,372523061,336912433,372523062,295911442,336912436,336912432,372523063,336912430,336912438,336912435,372523064],#[299122696,39225363,299108389,313802797,298979365,313688109,372523065,372523066,295911443,372523067,310663213,372523068,310548525,372408380,369383482,372523069,299122698,270723092,299108393,269805617,298979369,270723121,372523070,372523071,295839764,372523072,294922289,372523073,295839793,372408385,369383487,372523074],#[299122697,39225369,313802790,313802798,313688102,313688110,313802810,372523075,295911444,39082048,310663218,372523076,310548530,372408388,372523077,372523078,299122699,270723098,299108394,313802806,298979370,313688118,313802815,372523079,295911445,372523080,294922291,372523081,295839795,372408393,372523082,372523083],#[299122700,35870733,313802791,12933160,313688103,21190696,313802811,46422080,237191181,203644950,214253608,202713140,222511144,203630644,247742528,247742536,295911437,270751766,280313896,269805620,288571432,270723124,313802816,313802824,295911446,372523084,294922292,372523085,295839796,372408397,310663240,372523086],#[299122701,36329495,313802792,313802800,313688105,313688113,313802812,313802820,237649943,202727476,310663216,372523087,310548529,372523088,310663236,372523089,296370190,270751768,313802795,313802807,288571434,270723126,313802817,313802825,295911448,313802829,310663223,372523090,295839798,372523091,310663241,372523092],#[299122702,270751770,313802794,313802803,313688106,313688115,313802813,313802822,295911450,240402504,310663219,313802833,310548531,313688145,310663238,372523093,299122703,270751771,313802796,313802808,313688108,313688120,313802818,313802827,295911451,313802830,310663224,313802836,310548536,313688148,310663243,372523094],#[299122704,11212818,69933074,69933084,298979385,11069498,69789754,69789763,237649938,240402480,240388144,72685647,237119546,372523095,372508759,372523096,296370194,299122736,299108400,72671311,295839802,365183063,365168727,365183064,296370204,299122767,299108431,372523097,295839811,344266840,336926808,372523098],#[299122705,18552870,299108397,11198522,240259117,18552890,372523099,372523100,240287764,240287793,240388156,372523101,240259122,240287831,372523102,372523103,299122708,299122737,299108402,299122775,298979388,365068381,365068382,365068383,295911453,299122768,236202052,372523104,295839812,365068384,372523105,372523106],#[299122706,299122734,299108398,69918787,298979386,313802844,313788508,372523107,240402461,240402500,240388164,372523108,240259141,372523109,372508773,372523110,299122709,299122739,299108403,299122776,298979389,299008095,298879071,372523111,296370206,299122769,299108433,372523112,295839814,372523113,372508777,372523114],#[299122710,299122740,299108404,71653455,298979390,313802845,313788509,313802852,237649944,240402487,240388151,247742553,237119551,247742560,247728224,247742568,296370200,299122743,299108407,313802841,295839807,313802848,313788512,313802856,296370207,299122770,299108434,372523115,295839815,372523116,372508780,372523117],#[299122711,299122741,277174321,313802839,218325041,247627863,313788510,313802853,240287770,203644982,240388161,240402528,218325043,218325080,247599201,247627881,299122714,269834294,277174323,277174360,298979393,299008096,313788513,313802857,295911456,299122771,236202057,313802860,295839817,247627884,372523118,372523119],#[299122712,299122742,299108406,313802840,298979391,313802847,313788511,313802854,240402464,240402505,240388169,240402536,240259146,240287849,240158825,372523120,299122715,299122744,299108408,313802842,298979394,313802850,313788514,313802858,296370209,299122772,299108436,313802861,295839819,313802863,313788527,372523121],#[299122716,299122755,299108419,299122787,298979395,299008099,298879075,372523122,240402462,240402502,240388166,240402534,240259142,240287846,240158822,372523123,299122718,299122758,299108422,299122790,298979398,299008102,298879078,365183091,299122722,299122773,299108437,299122800,298979413,299008112,298879088,372523124],#[299122719,299122759,299108423,299122791,298979399,299008103,298879079,313802867,240402465,240402507,240388171,240402538,240259147,240287850,240158826,247742580,299122721,299122763,299108427,299122794,298979403,299008106,298879082,313802868,299122723,299122774,299108438,299122801,298979414,299008113,298879089,372523125],#[296370215,30036009,279625787,13062204,164249641,138086462,147275836,143075421,296370235,29577276,372523126,372523127,163790908,159590493,372265079,372523128,296370217,272271422,279396412,277260381,289015870,372523129,279324765,372523130,295911484,293775453,355491959,356008056,295839837,370458746,339234936,372523131],#[296370216,11198513,279625792,10969156,143319089,143089757,143089732,143089764,296370236,30050398,312871031,372523132,164235358,372523133,310806652,372523134,296370218,272271423,279396417,277260384,289015871,313802874,279324768,372523135,296370237,293775455,296355960,372523136,295839839,372523137,310806656,372523138],#[296370219,272271425,279625793,277260385,289015873,313802872,279324769,313802878,296370241,271870049,312871032,312871038,295839841,311738494,310806654,372523139,296370220,272271426,279625794,277260386,289015874,313802875,279324770,313802882,296370242,271870050,312871035,312871042,295839842,311738498,310806658,372523140],#[296370223,37390386,87752754,72011845,164235314,143218782,87752773,143190117,235556914,37046366,87638110,71997565,164235333,164249725,87566437,372523141,296370226,37390405,71782494,71739493,295911518,37376125,87695485,364925061,296370245,36989029,296355965,355993733,295839845,346488965,340166789,372523142],#[296370224,11198515,11198532,11198534,164249687,10969183,143319141,10969190,296370244,30050401,240402556,11212926,164249701,14209157,372523143,372523144,296370227,37390410,277518433,269805673,295911519,37376129,298864773,372523145,296370246,36989033,296355966,372523146,295911526,336912521,336912520,372523147],#[296370228,270178376,71997520,12933201,289030237,14194808,72915069,11098238,237649974,202727497,202727520,202727528,222969951,27484288,222955653,247742602,296370230,269834313,269834336,269834344,289030239,35870848,289015941,313802890,296370247,36989036,296355967,372523148,295911527,372523149,295839881,372523150],#[296370231,270178377,277518432,269834345,289030240,270192768,313802885,313802888,296370249,30050414,240402560,240402570,295911529,38967434,310548616,372523151,296370232,270178379,277518434,269834346,289030242,270192770,313802886,313802891,296370251,271870063,296355970,313802894,295911530,310548622,310548619,372523152],#[296370252,36917325,299122809,35082362,171130957,138631250,169295994,135878783,237191245,205738066,236273786,202985599,222511186,218325099,219758719,218310796,295911501,271798354,294994042,269963391,288571474,285431915,286736511,285403276,295911506,293818475,294994047,293775500,295911531,372523153,295839884,372523154],#[296370253,37376083,299122810,39211137,171589715,285431916,173424769,135749769,237650003,293818476,240402561,202727561,295911532,218325132,219242633,372523155,296370254,271798356,299122811,269963394,288571476,285431917,286736514,285403278,295911508,293818477,294994050,293775502,295911533,313802898,295839886,372523156],#[296370255,11212888,143333476,11212902,143333464,135993447,143333478,143333491,237650001,30036073,240402558,240402568,164249705,135993481,240144520,372523157,296370257,37376105,299122814,299122824,171589737,135979145,298864776,365183125,296370261,293818480,299122819,299122831,295911536,299122835,298864783,372523158],#[296370258,37376108,299122815,299122825,171589740,171589773,298864777,313802901,237650004,206196847,240402562,240402571,222969967,218325134,240144523,247742614,296370260,272257135,299122818,299122827,289030255,285431950,298864779,313802902,296370262,293818481,299122820,299122832,295911537,299122836,298864784,372523159],#[296370265,270192744,277532776,72011888,289030248,289030282,289015946,72011919,296370280,296370314,296355978,71997583,222969968,222969999,222955663,372523160,296370266,270192746,277532778,277532788,289030250,289030283,289015947,277532822,296370282,296370315,296355979,277518486,296370292,296370326,296355990,372523161],#[296370283,296370316,296355980,71782547,171589741,171589774,171575438,143218838,237650029,237650062,237635726,210325654,222969969,222970000,222955664,223887513,296370285,296370318,296355982,277303446,289030257,289030288,289015952,290865305,296370289,296370320,296355984,299122841,296370293,296370327,296355991,372523162],#[295911569,37046418,104153234,71782548,171131026,138889364,147275924,143218839,237191314,205867156,214253716,210325655,222511252,218712215,219758743,219242650,295911570,271927444,280314004,277303447,288571540,285690007,286736535,286349466,295911572,293947543,294994071,294736026,295911575,295782554,295911578,372523163]]
theorem canon6part0 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[0+i.val]! m.val C6 ((iso6[0+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part2 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[2+i.val]! m.val C6 ((iso6[2+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part4 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[4+i.val]! m.val C6 ((iso6[4+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part6 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[6+i.val]! m.val C6 ((iso6[6+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part8 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[8+i.val]! m.val C6 ((iso6[8+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part10 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[10+i.val]! m.val C6 ((iso6[10+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part12 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[12+i.val]! m.val C6 ((iso6[12+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part14 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[14+i.val]! m.val C6 ((iso6[14+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part16 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[16+i.val]! m.val C6 ((iso6[16+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part18 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[18+i.val]! m.val C6 ((iso6[18+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part20 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[20+i.val]! m.val C6 ((iso6[20+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part22 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[22+i.val]! m.val C6 ((iso6[22+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part24 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[24+i.val]! m.val C6 ((iso6[24+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part26 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[26+i.val]! m.val C6 ((iso6[26+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part28 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[28+i.val]! m.val C6 ((iso6[28+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part30 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[30+i.val]! m.val C6 ((iso6[30+i.val]!)[m.val]!) := by decide +kernel
theorem canon6part32 : ∀ (i : Fin 2) (m : Fin 32), canonOK 5 C5[32+i.val]! m.val C6 ((iso6[32+i.val]!)[m.val]!) := by decide +kernel
theorem Norm6 : normalizable 6 C6 := by
  apply normal_step 5 C5 C6 Norm5 (fun i m => ((iso6[i.val]!)[m.val]!))
  intro i m
  have lo := i.isLt
  change i.val < 34 at lo
  by_cases h0 : i.val < 2
  · let t : Fin 2 := ⟨i.val-0,by omega⟩
    have eq : 0+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part0 t m
  by_cases h2 : i.val < 4
  · let t : Fin 2 := ⟨i.val-2,by omega⟩
    have eq : 2+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part2 t m
  by_cases h4 : i.val < 6
  · let t : Fin 2 := ⟨i.val-4,by omega⟩
    have eq : 4+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part4 t m
  by_cases h6 : i.val < 8
  · let t : Fin 2 := ⟨i.val-6,by omega⟩
    have eq : 6+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part6 t m
  by_cases h8 : i.val < 10
  · let t : Fin 2 := ⟨i.val-8,by omega⟩
    have eq : 8+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part8 t m
  by_cases h10 : i.val < 12
  · let t : Fin 2 := ⟨i.val-10,by omega⟩
    have eq : 10+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part10 t m
  by_cases h12 : i.val < 14
  · let t : Fin 2 := ⟨i.val-12,by omega⟩
    have eq : 12+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part12 t m
  by_cases h14 : i.val < 16
  · let t : Fin 2 := ⟨i.val-14,by omega⟩
    have eq : 14+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part14 t m
  by_cases h16 : i.val < 18
  · let t : Fin 2 := ⟨i.val-16,by omega⟩
    have eq : 16+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part16 t m
  by_cases h18 : i.val < 20
  · let t : Fin 2 := ⟨i.val-18,by omega⟩
    have eq : 18+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part18 t m
  by_cases h20 : i.val < 22
  · let t : Fin 2 := ⟨i.val-20,by omega⟩
    have eq : 20+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part20 t m
  by_cases h22 : i.val < 24
  · let t : Fin 2 := ⟨i.val-22,by omega⟩
    have eq : 22+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part22 t m
  by_cases h24 : i.val < 26
  · let t : Fin 2 := ⟨i.val-24,by omega⟩
    have eq : 24+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part24 t m
  by_cases h26 : i.val < 28
  · let t : Fin 2 := ⟨i.val-26,by omega⟩
    have eq : 26+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part26 t m
  by_cases h28 : i.val < 30
  · let t : Fin 2 := ⟨i.val-28,by omega⟩
    have eq : 28+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part28 t m
  by_cases h30 : i.val < 32
  · let t : Fin 2 := ⟨i.val-30,by omega⟩
    have eq : 30+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part30 t m
  by_cases h32 : i.val < 34
  · let t : Fin 2 := ⟨i.val-32,by omega⟩
    have eq : 32+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using canon6part32 t m
  omega
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def pc1 : Array (Array ℕ) := #[#[0]]
theorem pc1part0 : ∀ (i : Fin 1) (m : Fin 1), certOK 1 (fun x y => ext 0 C0[0+i.val]! m.val x.val y.val) ((pc1[0+i.val]!)[m.val]!) := by decide +kernel
theorem checked1 (i : Fin C0.size) (m : Fin (2^0)) : certOK 1 (fun x y => ext 0 C0[i.val]! m.val x.val y.val) ((pc1[i.val]!)[m.val]!) := by
  have lo := i.isLt
  change i.val < 1 at lo
  by_cases h0 : i.val < 1
  · let t : Fin 1 := ⟨i.val-0,by omega⟩
    have eq : 0+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc1part0 t m
  omega
theorem finite1 (A D : Fin 1 → Fin 1 → ℕ) (sym : ∀ i j, A i j = A j i) (bit : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i=0) (sub : ∀ i j, D i j ≤ A i j) (imm : obstructs A D) : meets 1 A D :=
  certified_ext 0 C0 Norm0 (fun i m => ((pc1[i.val]!)[m.val]!)) checked1 A D sym bit loop sub imm
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def pc2 : Array (Array ℕ) := #[#[257,257]]
theorem pc2part0 : ∀ (i : Fin 1) (m : Fin 2), certOK 2 (fun x y => ext 1 C1[0+i.val]! m.val x.val y.val) ((pc2[0+i.val]!)[m.val]!) := by decide +kernel
theorem checked2 (i : Fin C1.size) (m : Fin (2^1)) : certOK 2 (fun x y => ext 1 C1[i.val]! m.val x.val y.val) ((pc2[i.val]!)[m.val]!) := by
  have lo := i.isLt
  change i.val < 1 at lo
  by_cases h0 : i.val < 1
  · let t : Fin 1 := ⟨i.val-0,by omega⟩
    have eq : 0+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc2part0 t m
  omega
theorem finite2 (A D : Fin 2 → Fin 2 → ℕ) (sym : ∀ i j, A i j = A j i) (bit : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i=0) (sub : ∀ i j, D i j ≤ A i j) (imm : obstructs A D) : meets 2 A D :=
  certified_ext 1 C1 Norm1 (fun i m => ((pc2[i.val]!)[m.val]!)) checked2 A D sym bit loop sub imm
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def pc3 : Array (Array ℕ) := #[#[257,257,257,257],#[257,513,257,50462995]]
theorem pc3part0 : ∀ (i : Fin 2) (m : Fin 4), certOK 3 (fun x y => ext 2 C2[0+i.val]! m.val x.val y.val) ((pc3[0+i.val]!)[m.val]!) := by decide +kernel
theorem checked3 (i : Fin C2.size) (m : Fin (2^2)) : certOK 3 (fun x y => ext 2 C2[i.val]! m.val x.val y.val) ((pc3[i.val]!)[m.val]!) := by
  have lo := i.isLt
  change i.val < 2 at lo
  by_cases h0 : i.val < 2
  · let t : Fin 2 := ⟨i.val-0,by omega⟩
    have eq : 0+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc3part0 t m
  omega
theorem finite3 (A D : Fin 3 → Fin 3 → ℕ) (sym : ∀ i j, A i j = A j i) (bit : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i=0) (sub : ∀ i j, D i j ≤ A i j) (imm : obstructs A D) : meets 3 A D :=
  certified_ext 2 C2 Norm2 (fun i m => ((pc3[i.val]!)[m.val]!)) checked3 A D sym bit loop sub imm
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def pc4 : Array (Array ℕ) := #[#[257,257,257,257,257,257,257,257],#[257,513,257,513,257,513,257,513],#[257,513,257,1281,257,513,257,84017427],#[1793,1793,1793,84345875,1793,50790931,50790675,785]]
theorem pc4part0 : ∀ (i : Fin 4) (m : Fin 8), certOK 4 (fun x y => ext 3 C3[0+i.val]! m.val x.val y.val) ((pc4[0+i.val]!)[m.val]!) := by decide +kernel
theorem checked4 (i : Fin C3.size) (m : Fin (2^3)) : certOK 4 (fun x y => ext 3 C3[i.val]! m.val x.val y.val) ((pc4[i.val]!)[m.val]!) := by
  have lo := i.isLt
  change i.val < 4 at lo
  by_cases h0 : i.val < 4
  · let t : Fin 4 := ⟨i.val-0,by omega⟩
    have eq : 0+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc4part0 t m
  omega
theorem finite4 (A D : Fin 4 → Fin 4 → ℕ) (sym : ∀ i j, A i j = A j i) (bit : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i=0) (sub : ∀ i j, D i j ≤ A i j) (imm : obstructs A D) : meets 4 A D :=
  certified_ext 3 C3 Norm3 (fun i m => ((pc4[i.val]!)[m.val]!)) checked4 A D sym bit loop sub imm
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def pc5 : Array (Array ℕ) := #[#[257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257],#[257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513],#[257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025],#[257,513,257,1025,257,513,257,12133349851413,257,513,257,1025,257,513,257,67240211],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,8817635098901],#[513,513,1025,1025,513,513,1281,2561,513,513,1025,1025,513,513,1281,84148755],#[513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513],#[513,513,3329,3329,513,513,3329,218759699,513,513,14315193237781,84148755,513,513,84017427,529],#[1281,1537,1281,16527135147029,2305,2561,2305,168364051,1281,1537,1281,100992019,16522823205141,168165907,151322899,1297],#[3841,3841,3841,252579091,3841,168755731,151978259,2321,3841,101646867,84869395,1297,251789587,529,273,0],#[3841,3841,3841,3857,3841,3857,3857,0,3841,3857,3857,0,3857,0,0,0]]
theorem pc5part0 : ∀ (i : Fin 8) (m : Fin 16), certOK 5 (fun x y => ext 4 C4[0+i.val]! m.val x.val y.val) ((pc5[0+i.val]!)[m.val]!) := by decide +kernel
theorem pc5part8 : ∀ (i : Fin 3) (m : Fin 16), certOK 5 (fun x y => ext 4 C4[8+i.val]! m.val x.val y.val) ((pc5[8+i.val]!)[m.val]!) := by decide +kernel
theorem checked5 (i : Fin C4.size) (m : Fin (2^4)) : certOK 5 (fun x y => ext 4 C4[i.val]! m.val x.val y.val) ((pc5[i.val]!)[m.val]!) := by
  have lo := i.isLt
  change i.val < 11 at lo
  by_cases h0 : i.val < 8
  · let t : Fin 8 := ⟨i.val-0,by omega⟩
    have eq : 0+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc5part0 t m
  by_cases h8 : i.val < 11
  · let t : Fin 3 := ⟨i.val-8,by omega⟩
    have eq : 8+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc5part8 t m
  omega
theorem finite5 (A D : Fin 5 → Fin 5 → ℕ) (sym : ∀ i j, A i j = A j i) (bit : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i=0) (sub : ∀ i j, D i j ≤ A i j) (imm : obstructs A D) : meets 5 A D :=
  certified_ext 4 C4 Norm4 (fun i m => ((pc5[i.val]!)[m.val]!)) checked5 A D sym bit loop sub imm
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def pc6 : Array (Array ℕ) := #[#[257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257],#[257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513],#[257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,20925147906325,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,67240211],#[257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025],#[513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4609,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,9930031628565],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2305,24266699702805,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2305,134480403],#[513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513],#[513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025],#[513,513,1025,1025,513,513,6913,29794322612757,513,513,1025,1025,513,513,29794255372565,369361427,513,513,1025,1025,513,513,9930031628565,134480403,513,513,1025,1025,513,513,67240211,262674],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025],#[513,513,1025,1025,513,513,2305,2561,513,513,1025,1025,513,513,4353,5121,513,513,1025,1025,513,513,2305,2561,513,513,1025,1025,513,513,12133349851413,168034835],#[1025,1025,1025,1025,2305,2561,2305,22033333748757,1025,1025,1025,1025,5377,5633,5377,353633299,1025,1025,1025,1025,2305,2561,2305,151520275,1025,1025,1025,1025,12133349851413,168034835,151257363,590866],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025],#[513,513,1025,1025,513,513,6401,6401,513,513,1025,1025,513,513,23175710769429,335806995,513,513,1025,1025,513,513,12137644818709,168034835,513,513,1025,1025,513,513,67240211,262674],#[1025,1025,1025,1025,6913,6913,6913,421200915,1025,1025,1025,1025,6913,453247507,453247251,1377298,1025,1025,1025,1025,34200891818261,168034835,151257363,590866,1025,1025,1025,1025,67240211,262674,262418,0],#[7937,7937,7937,33110239216661,7937,33101615596053,32002087125269,454166803,7937,34179651994133,34175340249365,353633299,34166750183701,319947283,319881491,1446162,7937,34145158038037,34140846293269,218891283,34132256227605,185205267,185139475,919826,12227839131925,235143699,218366227,853010,184680723,721426,721170,0],#[7937,7937,7937,505218067,7937,505086483,488309011,1841938,7937,520356371,520356115,1901586,520225043,1770002,1769746,0,7937,520356371,520356115,1901586,520225043,1770002,1769746,0,67240211,262674,262418,0,131346,0,0,0],#[513,513,2049,2049,513,513,2049,2049,513,513,5377,5377,513,513,5377,23158631957013,513,513,2049,2049,513,513,2049,2049,513,513,5377,23132828336661,513,513,23132828205333,168296979],#[2049,2049,2049,2049,2049,2049,2049,2049,2561,2561,5377,5377,2561,2561,5377,169150483,2049,2049,2049,2049,2049,2049,2049,2049,2561,2561,23124188070165,84411411,2561,2561,84410643,657426],#[7937,7937,7937,31997859202069,7937,34196697907733,29798835945749,169478163,7937,28686439154197,34175138922773,85263379,28686439022869,169476627,85262611,1709330,7937,34127944614421,34119304347925,84411411,34127944483093,168296979,84410643,657426,34106402537749,84148755,84148499,328722,84017427,655890,327954,0],#[1281,2561,1281,3329,2305,2561,2305,6657,1281,4609,1281,5121,2817,4609,5377,336728083,1281,2561,1281,3329,2305,2561,2305,168364051,1281,5633,1281,335873043,2817,302645779,151322899,656658],#[2561,2561,5377,34175223071765,2561,2561,5377,352978963,5377,23167221629461,5377,303367187,5377,302645779,5377,1380882,2561,2561,14336752354325,168297491,2561,2561,168364051,657426,34175222809109,168034835,85263379,656402,185205267,655890,1378578,0],#[1025,1025,1025,1025,6913,34201261048341,6913,421135379,1025,1025,1025,1025,6913,302252563,453313555,1180690,1025,1025,1025,1025,6913,168034835,453313555,656402,1025,1025,1025,1025,84148755,262674,328722,0],#[7937,7937,7937,521995283,7937,169804307,522001171,1907218,7937,520356371,85918739,1377298,521863699,1704466,1774866,0,7937,520356371,85918739,656402,169804307,655890,656658,0,520356371,262674,328722,0,328210,0,0,0],#[513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,0],#[513,513,7425,7425,513,513,7425,1901074,513,513,7425,1901074,513,513,1901074,0,513,513,521994771,1901074,513,513,1901074,0,513,513,1901074,0,513,0,0,0],#[7937,7937,7937,220142867,7937,302645779,220142867,854546,7937,521273875,220140819,1380882,521273875,1180178,1380882,0,7937,520749587,169807123,854546,520749587,655890,854546,0,220135955,852498,1379602,0,721426,0,0,0],#[7937,7937,7937,2039058,7937,2032146,2039058,0,7937,2032146,1908498,0,2032146,0,0,0,7937,2032146,1908498,0,2032146,0,0,0,2032146,0,0,0,0,0,0,0],#[7937,7937,7937,1384210,7937,663314,597778,0,7937,401170,335634,0,1384210,0,0,0,7937,401170,335634,0,597778,0,0,0,335634,0,0,0,0,0,0,0],#[7937,7937,7937,0,7937,0,0,0,7937,0,0,0,0,0,0,0,7937,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[7937,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
theorem pc6part0 : ∀ (i : Fin 8) (m : Fin 32), certOK 6 (fun x y => ext 5 C5[0+i.val]! m.val x.val y.val) ((pc6[0+i.val]!)[m.val]!) := by decide +kernel
theorem pc6part8 : ∀ (i : Fin 8) (m : Fin 32), certOK 6 (fun x y => ext 5 C5[8+i.val]! m.val x.val y.val) ((pc6[8+i.val]!)[m.val]!) := by decide +kernel
theorem pc6part16 : ∀ (i : Fin 8) (m : Fin 32), certOK 6 (fun x y => ext 5 C5[16+i.val]! m.val x.val y.val) ((pc6[16+i.val]!)[m.val]!) := by decide +kernel
theorem pc6part24 : ∀ (i : Fin 8) (m : Fin 32), certOK 6 (fun x y => ext 5 C5[24+i.val]! m.val x.val y.val) ((pc6[24+i.val]!)[m.val]!) := by decide +kernel
theorem pc6part32 : ∀ (i : Fin 2) (m : Fin 32), certOK 6 (fun x y => ext 5 C5[32+i.val]! m.val x.val y.val) ((pc6[32+i.val]!)[m.val]!) := by decide +kernel
theorem checked6 (i : Fin C5.size) (m : Fin (2^5)) : certOK 6 (fun x y => ext 5 C5[i.val]! m.val x.val y.val) ((pc6[i.val]!)[m.val]!) := by
  have lo := i.isLt
  change i.val < 34 at lo
  by_cases h0 : i.val < 8
  · let t : Fin 8 := ⟨i.val-0,by omega⟩
    have eq : 0+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc6part0 t m
  by_cases h8 : i.val < 16
  · let t : Fin 8 := ⟨i.val-8,by omega⟩
    have eq : 8+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc6part8 t m
  by_cases h16 : i.val < 24
  · let t : Fin 8 := ⟨i.val-16,by omega⟩
    have eq : 16+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc6part16 t m
  by_cases h24 : i.val < 32
  · let t : Fin 8 := ⟨i.val-24,by omega⟩
    have eq : 24+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc6part24 t m
  by_cases h32 : i.val < 34
  · let t : Fin 2 := ⟨i.val-32,by omega⟩
    have eq : 32+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc6part32 t m
  omega
theorem finite6 (A D : Fin 6 → Fin 6 → ℕ) (sym : ∀ i j, A i j = A j i) (bit : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i=0) (sub : ∀ i j, D i j ≤ A i j) (imm : obstructs A D) : meets 6 A D :=
  certified_ext 5 C5 Norm5 (fun i m => ((pc6[i.val]!)[m.val]!)) checked6 A D sym bit loop sub imm
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def pc7 : Array (Array ℕ) := #[#[257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257],#[257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513,257,513],#[257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,17626613022997,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,34426978580],#[257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025,257,513,257,1025],#[513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2049],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2454760898506653975,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,17626613022997],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,4097,4097,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,4353,18760551629333,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,4097,4097,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,4353,68853957140],#[513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513],#[513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,3679739997151428887,18760551629333,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,18726124650773,73148924436,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,17626613022997,68853957140,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,34426978580,262674],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4353,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,9217,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4353,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,18726124650773],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,4353,4609,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,9473,48533264925205,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,4353,4609,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,18726124650773,77443891732],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,4353,4609,4353,19864492704789,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,3320016076426838295,41858885747221,40755079151893,73753166868,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,4353,4609,4353,73283404820,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,18726124650773,77443891732,73148924180,525330],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2049,2049],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2049,2049,2049,2049],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,2599440136047558935,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,39616845578517,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,18726124650773,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,34426978580],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,13569,53953513652757,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,40716357206293,189113041428,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,19825636278549,77443891732,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,34426978580,262674],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,14081,60692317340181,60692317339925,73870607380,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,56109519995157,219177812500,219177812244,525330,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,18726124650773,77443891732,73148924180,525330,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,34426978580,262674,262418,0],#[2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,5377,5633,5377,56247227778069,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,10497,10753,10497,176765273108,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,5377,5633,5377,90530382868,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,20925147906325,94623760916,90328793364,525330],#[2049,2049,2049,2049,2049,2049,2049,2049,14081,14081,14081,60662454158357,14081,60653830668821,60649518924053,3687368447698143271,2049,2049,2049,2049,2049,2049,2049,2049,14081,50758057984533,49654251389205,194012251156,47455228002581,185388761620,185371984148,2689042,2049,2049,2049,2049,2049,2049,2049,2049,3968534422768189719,24266699702805,23162893107477,90530382868,20963869720853,81906893332,81890115860,1116178,2049,2049,2049,2049,2049,2049,2049,2049,20925147906325,94623760916,90328793364,525330,81738727700,524818,524562,0],#[2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049,0],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,13057,13057,13057,211309560852,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,56109519995157,180523106836,176228139284,525330,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,56109519995157,94623760916,90328793364,525330,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,34426978580,262674,262418,0],#[2049,2049,2049,2049,2049,2049,2049,2049,14081,14081,14081,228556538900,14081,219966603796,219966603540,3344402,2049,2049,2049,2049,2049,2049,2049,2049,14081,236357681684,236357681428,525330,236357550356,524818,524562,0,2049,2049,2049,2049,2049,2049,2049,2049,60507566506261,236357681684,236357681428,525330,236357550356,524818,524562,0,2049,2049,2049,2049,2049,2049,2049,0,34426978580,262674,262418,0,131346,0,0,0],#[16129,16129,16129,69536544457749,16129,69536510902805,69532215935253,2961707447133669415,16129,69536443531797,69532148564245,2672346755781362727,69523558498581,2528229368682119719,2527947893705343271,1839890,16129,42052159275541,40952647647509,262731727892,38753624260885,254108238356,254091460884,2689042,38753557152021,236860998164,236844220692,2425874,236810535188,2294290,2294034,0,16129,24459973231125,23360461603093,262463292436,21161438216469,253839802900,253823025428,1640466,21161371107605,236592562708,236575785236,1377298,236542099732,1245714,1245458,0,69303659528469,266422452756,262127485204,525330,253537419540,524818,524562,0,236290441492,262674,262418,0,131346,0,0,0],#[16129,16129,16129,267311907860,16129,267278352916,262983385364,3868690,16129,267210981908,262916014356,3605522,254325948692,3605010,3604754,0,16129,270717420052,270717419796,525330,270717288724,524818,524562,0,270650179860,262674,262418,0,131346,0,0,0,16129,270717420052,270717419796,525330,270717288724,524818,524562,0,270650179860,262674,262418,0,131346,0,0,0,34426978580,262674,262418,0,131346,0,0,0,131346,0,0,0,0,0,0,0],#[257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,8193,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,4097,257,513,257,1025,257,513,257,2049,257,513,257,1025,257,513,257,1301550222341701911],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2305,4097,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2305,9217,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2305,4097,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,2305,19860063257109],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2305,4097,2305,4097,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2305,4609,2305,10050492433429,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2305,4097,2305,4097,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2305,4609,2305,38923666452],#[513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025],#[513,513,1025,1025,513,513,4097,4097,513,513,1025,1025,513,513,4097,4097,513,513,1025,1025,513,513,10497,10497,513,513,1025,1025,513,513,10497,39659996709397,513,513,1025,1025,513,513,4097,4097,513,513,1025,1025,513,513,4097,4097,513,513,1025,1025,513,513,1301550222341701911,19860063257109,513,513,1025,1025,513,513,19859996016917,77578109460],#[1025,1025,1025,1025,4097,4097,4097,4097,1025,1025,1025,1025,4097,4097,4097,4097,1025,1025,1025,1025,4609,4609,11521,49654385869845,1025,1025,1025,1025,4609,4609,49654385606933,176396698644,1025,1025,1025,1025,4097,4097,4097,4097,1025,1025,1025,1025,4097,4097,4097,4097,1025,1025,1025,1025,4609,4609,17630975230229,38923666452,1025,1025,1025,1025,4609,4609,38923403540,1049618],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025],#[1025,1025,1025,1025,15105,15105,15105,10149276681237,1025,1025,1025,1025,15105,59451206009365,10149276418325,232231273492,1025,1025,1025,1025,15105,10149142200853,49516812435733,193425048596,1025,1025,1025,1025,10149074960661,232230486548,193424785684,590866,1025,1025,1025,1025,1301550222341701911,19860063257109,17630975230229,38923666452,1025,1025,1025,1025,19859996016917,77578109460,38923403540,1049618,1025,1025,1025,1025,9930031628565,38789186068,38789185812,525330,1025,1025,1025,1025,38721945876,262674,262418,0],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2305,4609,2305,9217,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2305,8705,2305,9217,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2305,4609,2305,19864492704789,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,2305,37460839236117,2305,154770342932],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,4609,4609,6401,39659996972053,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,9729,9729,49632793592853,163813262356,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,4609,4609,6401,77578372116,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,19829998486037,77443891732,107525702676,525330],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025],#[513,513,1025,1025,513,513,4609,4609,513,513,1025,1025,513,513,4609,4609,513,513,1025,1025,513,513,10497,45234730041877,513,513,1025,1025,513,513,10497,77913653780,513,513,1025,1025,513,513,4609,4609,513,513,1025,1025,513,513,4609,4609,513,513,1025,1025,513,513,49654251389461,77443891732,513,513,1025,1025,513,513,176379134484,262674],#[1025,1025,1025,1025,2305,4609,2305,6401,1025,1025,1025,1025,4353,4609,4353,39660014273557,1025,1025,1025,1025,2305,9729,2305,11265,1025,1025,1025,1025,4865,9729,39655584301333,39294600212,1025,1025,1025,1025,2305,4609,2305,6401,1025,1025,1025,1025,4353,4609,4353,77595673620,1025,1025,1025,1025,2305,19829998486037,2305,107525702676,1025,1025,1025,1025,4865,81906631188,73165701396,590866],#[1025,1025,1025,1025,4609,4609,11521,64948764410901,1025,1025,1025,1025,4609,4609,45157572412437,176396698644,1025,1025,1025,1025,11521,41858885747221,11521,77997802516,1025,1025,1025,1025,45243487748629,163511009812,73772106772,1180690,1025,1025,1025,1025,4609,4609,19864492704789,77578372116,1025,1025,1025,1025,4609,4609,77595673620,1049618,1025,1025,1025,1025,9973048541717,77443891732,193425048596,525330,1025,1025,1025,1025,81906631188,262674,1115154,0],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025],#[513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,12545,39659862491669,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,39621207786005,154753303060,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,19829998486037,77443891732,513,513,1025,1025,513,513,2049,2049,513,513,1025,1025,513,513,38789186068,262674],#[1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,13057,59592805712405,13057,219882718228,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,13057,163343237652,219194852372,525330,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,56113882202645,77443891732,107525702676,525330,1025,1025,1025,1025,2049,2049,2049,2049,1025,1025,1025,1025,38789186068,262674,525330,0],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,0],#[1025,1025,1025,1025,15105,15105,15105,245803516948,1025,1025,1025,1025,15105,78299529748,73873949716,1180690,1025,1025,1025,1025,15105,253537550868,39645086740,525330,1025,1025,1025,1025,220033450516,262674,590866,0,1025,1025,1025,1025,69522770100757,77443891732,253554590740,525330,1025,1025,1025,1025,253705323028,262674,590866,0,1025,1025,1025,1025,38789186068,262674,525330,0,1025,1025,1025,0,262674,0,0,0],#[257,2049,257,2049,257,2049,257,2049,257,4609,257,5121,257,4609,257,2311492368828203287,257,2049,257,2049,257,2049,257,2049,257,8705,257,9217,257,8705,257,37520985817365,257,2049,257,2049,257,2049,257,2049,257,4609,257,5121,257,4609,257,19860080296213,257,2049,257,2049,257,2049,257,2049,257,1590343548446834967,257,22029021741333,257,19829998354709,257,77460930836],#[2049,2049,2049,2049,2049,2049,2049,2049,2305,4609,2305,5121,2305,4609,2305,59459830286357,2049,2049,2049,2049,2049,2049,2049,2049,2305,13825,2305,40836885120021,2305,38629238374933,2305,86470363156,2049,2049,2049,2049,2049,2049,2049,2049,2305,4609,2305,5121,2305,4609,2305,86202386452,2049,2049,2049,2049,2049,2049,2049,2049,2305,24266699702805,2305,38990775316,2305,38957220372,2305,591890],#[513,513,1025,1025,513,513,4609,4609,513,513,1025,1025,513,513,4609,4609,513,513,1025,1025,513,513,10497,10497,513,513,1025,1025,513,513,10497,19967840092693,513,513,1025,1025,513,513,4609,4609,513,513,1025,1025,513,513,4609,4609,513,513,1025,1025,513,513,10497,10071832789525,513,513,1025,1025,513,513,10071765549333,38956958228],#[1025,1025,1025,1025,4609,4609,5121,5121,1025,1025,1025,1025,4609,4609,5121,5121,1025,1025,1025,1025,10497,10497,10497,10497,1025,1025,1025,1025,10497,37478186877461,10497,146367120404,1025,1025,1025,1025,4609,4609,5121,5121,1025,1025,1025,1025,4609,4609,5121,5121,1025,1025,1025,1025,11009,24266699702805,45118765924629,86050866196,1025,1025,1025,1025,24266632462613,94791533076,86050603284,1311762],#[4609,4609,5121,5121,4609,4609,2960010715169554711,45166179125269,4609,4609,5121,5121,4609,4609,45166179123477,176430387220,11009,11009,11521,11521,11009,11009,47455245173013,184837277716,11009,49572814782997,11521,232684520468,11009,232650834452,184837275924,1190162,4609,4609,5121,5121,4609,4609,19860080296213,86202386452,4609,4609,5121,5121,4609,4609,86202384660,1183762,1590343548446834967,24266699702805,22029021741333,38990775316,19829998354709,38957220372,77460930836,591890,24266632462613,94791533076,38990512404,1311762,38956826900,1180178,590098,0],#[257,2049,257,2049,257,2049,257,2049,257,13825,257,13825,257,13825,257,57389504528661,257,2049,257,2049,257,2049,257,2049,257,13825,257,59412417085717,257,59412416954645,257,146180407572,257,2049,257,2049,257,2049,257,2049,257,13825,257,59412417085717,257,59412416954645,257,77460930836,257,2049,257,2049,257,2049,257,2049,257,9930031628565,257,38789185812,257,38789054740,257,524562],#[2049,2049,2049,2049,2049,2049,2049,2049,2305,13825,2305,13825,2305,13825,2305,214902900756,2049,2049,2049,2049,2049,2049,2049,2049,2305,13825,2305,39561200660,2305,39561200148,2305,591890,2049,2049,2049,2049,2049,2049,2049,2049,2305,10127667364373,2305,86050866196,2305,77460931092,2305,591890,2049,2049,2049,2049,2049,2049,2049,2049,2305,38789186068,2305,525330,2305,524818,2305,0],#[513,513,1025,1025,513,513,10497,10497,513,513,1025,1025,513,513,10497,45174768271893,513,513,1025,1025,513,513,10497,10497,513,513,1025,1025,513,513,10497,142422049300,513,513,1025,1025,513,513,1590343548446834967,24266699702805,513,513,1025,1025,513,513,24266632462613,94791533076,513,513,1025,1025,513,513,9930031628565,38789186068,513,513,1025,1025,513,513,38721945876,262674],#[1025,1025,1025,1025,15105,15105,15105,55152011117589,1025,1025,1025,1025,15105,59468452987413,55152010854677,176933831700,1025,1025,1025,1025,3110026947707666711,47455228133909,45118765924629,39343096852,1025,1025,1025,1025,47455160893717,215436493332,39342833940,2688018,1025,1025,1025,1025,15105,24275289637397,22029021741333,38990775316,1025,1025,1025,1025,24275222397205,94825087508,38990512404,1311762,1025,1025,1025,1025,9930031628565,38789186068,38789185812,525330,1025,1025,1025,1025,38721945876,262674,262418,0],#[16129,16129,16129,68432620422165,16129,68424030487061,67323763884309,78299858964,16129,20062698471957,67307338727701,262332089364,65108315341077,253708599828,78299857172,1193490,16129,68401783636501,69308021735701,193425048596,69308021604629,184835113492,184835113236,591890,60705135001877,185589826068,193424785684,3539986,184834720020,3539474,590098,0,16129,10166322070037,69308021735701,86050866196,69308021604629,77460931092,77460930836,591890,10166254829845,38956958228,86050603284,1311762,77460537620,1180178,590098,0,9930031628565,38789186068,38789185812,525330,38789054740,524818,524562,0,38721945876,262674,262418,0,131346,0,0,0],#[2049,2049,2049,2049,2049,2049,2049,2049,14081,3978391587528114711,14081,59528582792213,14081,59519959302677,56251606698005,232533395476,2049,2049,2049,2049,2049,2049,2049,2049,14081,41927605223957,49632793592853,163813262356,47425180402197,163779707412,185372051476,2230290,2049,2049,2049,2049,2049,2049,2049,2049,14081,24266699702805,31971888071701,94825350164,29764274881045,94791795220,116384139284,1181714,2049,2049,2049,2049,2049,2049,2049,2049,60511928713749,94623760916,124705571860,525330,116115636756,524818,591890,0],#[1025,1025,1025,1025,5633,5633,10497,65047615767573,1025,1025,1025,1025,5633,5633,10497,176464069652,1025,1025,1025,1025,10497,45226140107285,10497,146717279252,1025,1025,1025,1025,10497,95059968532,10497,2229266,1025,1025,1025,1025,5633,5633,31976367588373,94825350164,1025,1025,1025,1025,5633,5633,94842913812,1311762,1025,1025,1025,1025,47455228133909,94623760916,39343096852,525330,1025,1025,1025,1025,176463020564,262674,2688018,0],#[2305,10753,2305,11265,2305,10753,2305,46351707080725,4865,13825,5377,13825,4865,13825,23171634364693,39259878932,2305,10753,2305,11265,2305,10753,2305,181060306964,3110037947118911767,48542291067413,39672764170517,163949315092,37465150849301,163915629076,82292834580,598546,2305,3897322357534229015,2305,31971888071701,2305,29764274881045,2305,116384139284,4865,24279752376853,5377,94842913812,4865,94809227796,81890181396,1446162,2305,46218277552661,2305,189130081300,2305,180540146196,2305,591890,20929442873621,163578118676,90345570580,590866,81755504916,590354,590098,0],#[16129,16129,16129,69531561624597,16129,69522938135061,69532218099733,254092118036,16129,69364024082965,67307121673237,232298644500,65108098286101,232298512916,39645751572,2691602,16129,24459973231125,69463194469397,163897148436,69454604534293,163897147924,184837277716,2689042,60658511249941,163578118676,236980864020,2491410,236947309076,2490898,600338,0,16129,24266699702805,10166523659285,94825350164,10166490104341,94791795220,253705652244,1181714,69364024082965,94791533076,236576834580,1311762,236543148564,1180178,1446162,0,10166322070037,94623760916,193425048596,525330,184835113492,524818,591890,0,39024067092,262674,590866,0,590354,0,0,0],#[2049,2049,2049,2049,2049,2049,2049,2049,14081,60705202242069,14081,228539761684,14081,219949826580,228489496596,3541010,2049,2049,2049,2049,2049,2049,2049,2049,14081,232062714388,236374721556,525330,236374721044,524818,591890,0,2049,2049,2049,2049,2049,2049,2049,2049,14081,232062714388,236374721556,525330,236374721044,524818,591890,0,2049,2049,2049,2049,2049,2049,2049,0,38789186068,262674,525330,0,524818,0,0,0],#[513,513,1025,1025,513,513,15105,65116133655061,513,513,1025,1025,513,513,62900484178453,245182497300,513,513,1025,1025,513,513,10071832789525,171933172244,513,513,1025,1025,513,513,39342834196,262674,513,513,1025,1025,513,513,65116133655061,94623760916,513,513,1025,1025,513,513,245182497300,262674,513,513,1025,1025,513,513,38789186068,262674,513,513,1025,1025,513,513,262674,0],#[1025,1025,1025,1025,15105,15105,15105,245803516948,1025,1025,1025,1025,15105,95479398932,177086858260,3277842,1025,1025,1025,1025,69522770100757,253537550868,176245179412,525330,1025,1025,1025,1025,219731460628,262674,2688018,0,1025,1025,1025,1025,15105,253537550868,39645086740,525330,1025,1025,1025,1025,95479398932,262674,590866,0,1025,1025,1025,1025,38789186068,262674,525330,0,1025,1025,1025,0,262674,0,0,0],#[2305,13825,2305,13825,2305,13825,2305,181295187988,13825,13825,13825,13825,13825,13825,82510938388,603666,2305,59412417085973,2305,189130081300,2305,180540146196,2305,591890,59412349845781,39560938004,232079491348,3539986,232079360276,3539474,590098,0,2305,59412417085973,2305,232079754260,2305,232079753748,2305,591890,59412349845781,39560938004,90345570580,3539986,81755504916,3539474,590098,0,2305,38789186068,2305,525330,2305,524818,2305,0,38721945876,262674,262418,0,131346,0,0,0],#[16129,16129,16129,271606875156,16129,271573320212,271610218516,3868690,16129,232985461268,271609955348,3539986,271576400404,3539474,3749650,0,16129,270717420052,39712195604,525330,39712195092,524818,591890,0,271505949204,262674,3605522,0,3605010,0,0,0,16129,270717420052,39712195604,525330,39712195092,524818,591890,0,237280428564,262674,590866,0,590354,0,0,0,270717420052,262674,525330,0,524818,0,0,0,262674,0,0,0,0,0,0,0],#[513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513],#[513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,1025,513,513,1025,0],#[513,513,1025,1025,513,513,15105,254359634452,513,513,1025,1025,513,513,254359634452,262674,513,513,1025,1025,513,513,254359634452,262674,513,513,1025,1025,513,513,262674,0,513,513,1025,1025,513,513,39644824084,262674,513,513,1025,1025,513,513,262674,0,513,513,1025,1025,513,513,262674,0,513,513,1025,0,513,0,0,0],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,0],#[513,513,1025,1025,513,513,14593,14593,513,513,1025,1025,513,513,14593,154921075220,513,513,1025,1025,513,513,62866040554005,176697901588,513,513,1025,1025,513,513,159518032404,262674,513,513,1025,1025,513,513,62788429152789,107676434964,513,513,1025,1025,513,513,81906631188,262674,513,513,1025,1025,513,513,176513352212,262674,513,513,1025,1025,513,513,262674,0],#[1025,1025,1025,1025,15105,15105,15105,107680039956,1025,1025,1025,1025,15105,163511009812,107680039956,1180690,1025,1025,1025,1025,15105,254040867348,108366988308,2491410,1025,1025,1025,1025,254040867348,262674,2425874,0,1025,1025,1025,1025,64978862473749,107676434964,253706699796,1180690,1025,1025,1025,1025,107676434964,262674,1180690,0,1025,1025,1025,1025,253822763540,262674,1639442,0,1025,1025,1025,0,262674,0,0,0],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,0,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,0,1025,1025,1025,1025,1025,1025,1025,0,1025,1025,1025,0,1025,0,0,0],#[513,513,1025,1025,513,513,14593,14593,513,513,1025,1025,513,513,14593,262674,513,513,1025,1025,513,513,254359634452,262674,513,513,1025,1025,513,513,262674,0,513,513,1025,1025,513,513,262949569044,262674,513,513,1025,1025,513,513,262674,0,513,513,1025,1025,513,513,262674,0,513,513,1025,0,513,0,0,0],#[1025,1025,1025,1025,15105,15105,15105,3867666,1025,1025,1025,1025,15105,262674,3867666,0,1025,1025,1025,1025,15105,262674,3867666,0,1025,1025,1025,0,262674,0,0,0,1025,1025,1025,1025,271573058068,262674,3867666,0,1025,1025,1025,0,262674,0,0,0,1025,1025,1025,0,262674,0,0,0,1025,0,0,0,0,0,0,0],#[16129,16129,16129,108435145748,16129,108435014164,108435159828,1653522,16129,95546507796,108435145748,3998738,108435014164,3867154,1653522,0,16129,164265984532,262685000724,2491410,254095065620,2490898,3877138,0,164265984532,262674,2491410,0,2490898,0,0,0,16129,95546507796,262416565268,1442834,253826630164,1442322,3873042,0,95546507796,262674,1442834,0,1442322,0,0,0,39711932948,262674,590866,0,590354,0,0,0,262674,0,0,0,0,0,0,0],#[16129,16129,16129,3998738,16129,3867154,4012818,0,16129,262674,3998738,0,3867154,0,0,0,16129,262674,4129810,0,4129298,0,0,0,262674,0,0,0,0,0,0,0,16129,262674,4129810,0,4129298,0,0,0,262674,0,0,0,0,0,0,0,262674,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[1025,1025,1025,1025,4609,4609,10497,45234898600981,1025,1025,1025,1025,4609,4609,39660014273557,154921862164,1025,1025,1025,1025,10497,39659896046101,10497,43639899156,1025,1025,1025,1025,45234897814037,154921075220,73704670228,2360338,1025,1025,1025,1025,4609,4609,29764409623573,111972189204,1025,1025,1025,1025,4609,4609,77595673620,1049618,1025,1025,1025,1025,29764291396117,77477446164,43707335700,656402,1025,1025,1025,1025,81906631188,262674,1115154,0],#[1025,1025,1025,1025,15105,15105,15105,177084564500,1025,1025,1025,1025,15105,253706109972,253689332756,1049618,1025,1025,1025,1025,15105,78302282772,74007249940,2688018,1025,1025,1025,1025,159906464788,1180690,1115154,0,1025,1025,1025,1025,64948781712405,253706109972,253689332756,1049618,1025,1025,1025,1025,77595673620,1049618,1049618,0,1025,1025,1025,1025,43940643860,1180690,1115154,0,1025,1025,1025,0,1115154,0,0,0],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,0,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,0,1025,1025,1025,1025,1025,1025,1025,0,1025,1025,1025,0,1025,0,0,0],#[1025,1025,1025,1025,15105,15105,15105,3867666,1025,1025,1025,1025,15105,3867666,3867666,0,1025,1025,1025,1025,15105,3867666,3867666,0,1025,1025,1025,0,3867666,0,0,0,1025,1025,1025,1025,39715537940,3867666,3867666,0,1025,1025,1025,0,3867666,0,0,0,1025,1025,1025,0,3867666,0,0,0,1025,0,0,0,0,0,0,0],#[2305,2561,2305,5121,2305,2561,2305,6401,2817,5121,4353,5121,2817,8705,4353,13313,2305,2561,2305,9217,2305,2561,2305,10753,2817,8705,5377,9217,2817,8705,37521120100629,180994842644,2305,2561,2305,5121,2305,2561,2305,6401,2817,5121,4353,5121,2817,22063516090901,4353,107710844948,2305,2561,2305,22033333748757,2305,2561,2305,107542546452,2817,9729,5377,90799604756,2817,47815721492,47530443028,1313042],#[2561,2561,5121,5121,2561,2561,6401,27573959133205,5121,5121,5121,5121,11009,37469563781653,13569,228205006868,2561,2561,11009,39668486243349,2561,2561,11009,185288230932,9729,9729,13569,163814048788,11009,163779838484,146183367444,1319442,2561,2561,5121,5121,2561,2561,6401,86168438804,5121,5121,5121,5121,22063516090901,86168437268,107710844948,1314834,2561,2561,22033333748757,86067643412,2561,2561,107542546452,657426,41867509236245,86067380756,227785573396,1311762,184868798996,655890,1313042,0],#[1025,1025,1025,1025,5121,5121,5121,5121,1025,1025,1025,1025,5121,5121,5121,5121,1025,1025,1025,1025,11009,11180504777237,11009,176431957012,1025,1025,1025,1025,11009,146364695060,176381690900,1311762,1025,1025,1025,1025,5121,5121,5121,5121,1025,1025,1025,1025,5121,5121,5121,5121,1025,1025,1025,1025,11009,86067380756,176381690900,1311762,1025,1025,1025,1025,73736126996,262674,1115154,0],#[4353,5121,4353,5121,4353,10753,4353,10753,4353,5121,4353,5121,4353,46265673974293,4353,223674961940,5377,10753,5377,10753,10753,10753,10753,10753,5377,41936396485141,5377,90799604756,11009,185256772116,90916847892,2761746,4353,5121,4353,5121,4353,27573976302101,4353,107710844948,4353,5121,4353,5121,4353,86185607700,4353,1118226,5377,11777,5377,39427769364,18739093438741,197722243604,47530443028,2754834,5377,90530120212,5377,1311762,47529984276,1114642,1114386,0],#[5121,5121,5121,5121,11009,69454252737045,11009,185389551636,5121,5121,5121,5121,11009,185020187156,185020256276,1314834,11009,50762554278421,11009,185456657428,11009,180559217172,11009,2828818,11009,163544564244,90917045268,1311762,11009,2818578,1125138,0,5121,5121,5121,5121,47365185602069,43286266388,107710844948,1314834,5121,5121,5121,5121,86185607700,1049106,1118226,0,69454251950613,43285479956,43303306260,1311762,73185034772,655890,2822418,0,90530120212,262674,1311762,0,1114642,0,0,0],#[1025,1025,1025,1025,15105,15105,15105,254360683540,1025,1025,1025,1025,15105,253738877460,91185480724,1311762,1025,1025,1025,1025,69523357303317,180556661268,245520598036,2753554,1025,1025,1025,1025,254124753428,262674,2819090,0,1025,1025,1025,1025,15105,253738877460,91185480724,1311762,1025,1025,1025,1025,253738877460,262674,1311762,0,1025,1025,1025,1025,184851628564,262674,590866,0,1025,1025,1025,0,262674,0,0,0],#[16129,16129,16129,67294322099221,16129,65103989441045,57355279073557,253557484052,16129,69502033461781,57265084432661,232216855572,59597251543317,73923822100,91067842836,1127442,16129,69467505951253,50758074761493,39429211156,46226884133141,197722243604,47949873428,600594,12365278085397,224043205140,227985850644,3408914,184868274452,2753042,2752786,0,16129,11266739667477,23162909884693,262329140244,18739093438741,253688939028,47530443028,1313042,23162825867541,232213709332,90479788308,1115154,47529984276,1114642,1114386,0,12133349851413,197719753236,47395897620,590866,47395766548,590354,590098,0,47311880468,262674,262418,0,131346,0,0,0],#[16129,16129,16129,86960309268,16129,44010504724,185744571156,670482,16129,86956573204,227972940820,1311762,185744425492,3867154,3880210,0,16129,44006900244,185744557076,3998738,184855495188,655890,4008722,0,185740821012,262674,3474450,0,2818578,0,0,0,16129,44006900244,262332679188,1311762,253574971924,655890,1313042,0,86956573204,262674,1311762,0,1114642,0,0,0,44006900244,262674,590866,0,655890,0,0,0,262674,0,0,0,0,0,0,0],#[16129,16129,16129,69424187442197,16129,69523542247445,69523525404693,3830919599244183591,16129,69501766075413,69497471108117,228238558228,60705959779093,236828374548,236828308756,3478546,16129,69424019670037,69424002892821,193878033428,69454084507669,185288230932,185288165396,2361362,69506179531797,232098366484,227786621972,2360338,253974096660,2361874,2361618,0,16129,69355300193301,69355283416085,124890121236,69385365030933,116300318740,116300253204,1312786,69505910047765,232097317908,227785573396,1311762,253705657108,1313298,1313042,0,69312333743125,129017316372,124705571860,525330,116132481044,657426,591890,0,2745812625874224167,656402,590866,0,1771794,0,0,0],#[1025,1025,1025,1025,15105,15105,15105,177084826644,1025,1025,1025,1025,15105,253773480980,253756703764,1311762,1025,1025,1025,1025,65056576963605,254093689876,254110401556,2688018,1025,1025,1025,1025,254093755412,2753554,2688018,0,1025,1025,1025,1025,15105,253773480980,253756703764,1311762,1025,1025,1025,1025,94842913812,1311762,1311762,0,1025,1025,1025,1025,254093755412,2753554,2688018,0,1025,1025,1025,0,2819090,0,0,0],#[5633,5633,10497,45234965971989,10497,45174768665109,10497,172789737748,5633,5633,45234965971989,154989233172,58450580210197,176463938068,154907519252,2363922,10497,39677075915285,10497,43639899156,10497,155307344404,10497,665874,45234964922901,154988184084,228323492884,2360338,155342930452,2359826,2369810,0,5633,5633,45196311266325,116334527508,29781605876245,94791926292,73184910100,1313298,5633,5633,90564723732,1311762,81974657556,1180178,1446162,0,45174634054165,94657315348,43707335700,656402,116652638740,655890,665874,0,99153609236,262674,1377298,0,1245714,0,0,0],#[16129,16129,16129,177151935508,16129,180694760212,176383015700,2692114,16129,95547556884,91252589588,1311762,177154501396,3871250,3870994,0,16129,185392366612,185375589396,2688018,254095076116,2828818,2828562,0,177153442836,1442834,1377298,0,2698002,0,0,0,16129,95547556884,91252589588,1311762,43940658964,3871250,3870994,0,91252589588,1311762,1311762,0,1446162,0,0,0,39380255764,656402,590866,0,600850,0,0,0,1377298,0,0,0,0,0,0,0],#[16129,16129,16129,228690756628,16129,254309697556,254292854804,3868690,16129,44010177556,39715144724,3474450,254329369876,669202,603410,0,16129,270751237140,270734459924,525330,270751303700,657426,591890,0,228693836820,656402,590866,0,3475730,0,0,0,16129,270751237140,270734459924,525330,270751303700,657426,591890,0,228693836820,656402,590866,0,3475730,0,0,0,43101193236,525330,525330,0,591890,0,0,0,590866,0,0,0,0,0,0,0],#[1025,1025,1025,1025,15105,15105,15105,3867666,1025,1025,1025,1025,15105,3867666,3867666,0,1025,1025,1025,1025,39715537940,3867666,3867666,0,1025,1025,1025,0,3867666,0,0,0,1025,1025,1025,1025,15105,3867666,3867666,0,1025,1025,1025,0,3867666,0,0,0,1025,1025,1025,0,3867666,0,0,0,1025,0,0,0,0,0,0,0],#[16129,16129,16129,228694230036,16129,271573451284,271610230036,3869202,16129,95546507796,263053444116,3474450,271576269332,3867154,3880210,0,16129,270750974484,176265561108,656402,177151279636,655890,2689554,0,228690493972,262674,3474450,0,2687506,0,0,0,16129,270750974484,228694230036,656402,254460690964,655890,3869202,0,95546507796,262674,3474450,0,1442322,0,0,0,270750974484,262674,656402,0,655890,0,0,0,262674,0,0,0,0,0,0,0],#[16129,16129,16129,4129810,16129,4143890,4143890,0,16129,4129810,4129810,0,4143890,0,0,0,16129,4129810,4129810,0,3882770,0,0,0,4129810,0,0,0,0,0,0,0,16129,4129810,4129810,0,3882770,0,0,0,4129810,0,0,0,0,0,0,0,4129810,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,0,1025,1025,1025,1025,1025,1025,1025,0,1025,1025,1025,0,1025,0,0,0,1025,1025,1025,1025,1025,1025,1025,0,1025,1025,1025,0,1025,0,0,0,1025,1025,1025,0,1025,0,0,0,1025,0,0,0,0,0,0,0],#[1025,1025,1025,1025,15105,15105,15105,3736594,1025,1025,1025,1025,15105,262674,3867666,0,1025,1025,1025,1025,15105,262674,3867666,0,1025,1025,1025,0,262674,0,0,0,1025,1025,1025,1025,271573058068,262674,3736594,0,1025,1025,1025,0,262674,0,0,0,1025,1025,1025,0,262674,0,0,0,1025,0,0,0,0,0,0,0],#[1025,1025,1025,1025,15105,15105,15105,0,1025,1025,1025,0,15105,0,0,0,1025,1025,1025,0,15105,0,0,0,1025,0,0,0,0,0,0,0,1025,1025,1025,0,3867666,0,0,0,1025,0,0,0,0,0,0,0,1025,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,271627125780,16129,271626994196,271610216724,1653522,16129,267345199636,263050232084,3408914,271572926740,3867154,3866898,0,16129,267345199636,271606612244,3998738,254460166420,2753042,3997970,0,270650179860,262674,262418,0,131346,0,0,0,16129,271623389716,263050232084,4064274,254460166420,4063762,1638674,0,270650179860,262674,262418,0,131346,0,0,0,270650179860,262674,262418,0,131346,0,0,0,131346,0,0,0,0,0,0,0],#[16129,16129,16129,3998738,16129,3867154,4012818,0,16129,262674,4129810,0,3867154,0,0,0,16129,262674,3998738,0,4129298,0,0,0,262674,0,0,0,0,0,0,0,16129,262674,4129810,0,4129298,0,0,0,262674,0,0,0,0,0,0,0,262674,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,4129810,16129,4143890,4143890,0,16129,4129810,4129810,0,4143890,0,0,0,16129,4129810,4129810,0,3882770,0,0,0,4129810,0,0,0,0,0,0,0,16129,4129810,4129810,0,3882770,0,0,0,4129810,0,0,0,0,0,0,0,4129810,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,0,16129,0,0,0,16129,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,3251067918590361383,16129,3106950522867760935,3106669043579305767,1972498,16129,232533409556,228238376724,3478546,219614887700,3346962,3346706,0,16129,198173146900,193878114068,2952210,185254625044,2820626,2820370,0,3687651091178012455,3023378,2957586,0,2826514,0,0,0,16129,129185234708,124890201876,1903634,116266712852,1772050,1771794,0,3683129830376685351,1970706,1904914,0,1773842,0,0,0,3106669043579305767,1968658,1902866,0,1771794,0,0,0,3345170,0,0,0,0,0,0,0],#[16129,16129,16129,1326866,16129,1195794,1130258,0,16129,1195794,1130258,0,1130258,0,0,0,16129,3030802,2965266,0,2834194,0,0,0,2834194,0,0,0,0,0,0,0,16129,1195794,1130258,0,1130258,0,0,0,1130258,0,0,0,0,0,0,0,2834194,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,0,16129,0,0,0,16129,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[5377,5377,5377,5377,5377,10753,5377,10753,5377,5377,5377,5377,5377,10753,5377,18872624549909,5377,10753,5377,10753,10753,10753,10753,10753,5377,10753,5377,5678485013525,10753,10753,5678485012757,22048022548,5377,5377,5377,5377,5377,10753,5377,11175858276373,5377,5377,5377,5377,5377,11175858274837,5377,43236266004,5377,10753,5377,5678299612181,10753,10753,5678299611413,21645363220,5377,5678299349525,5377,43034936340,5678299218197,21645361684,43034935572,656658],#[5377,10753,5377,10753,5377,10753,5377,10753,5377,10753,5377,46270019273749,5377,10753,5377,90532614164,5377,10753,5377,10753,10753,10753,10753,10753,5377,10753,5377,90532611092,10753,10753,146115532052,2238994,5377,1518856609600897559,5377,23175912490005,5377,46248376140309,5377,86068168724,5377,23175912227349,5377,90530907156,5377,86068167188,5377,1314834,5377,46222572519957,5377,86067643412,46269850976789,180556923412,180557776916,657426,5377,86067380756,5377,1311762,180557775380,655890,333074,0],#[16129,16129,16129,67298548254741,16129,46248376140309,67298548254741,43655366676,16129,60701478486549,18963171184661,90533335060,60701478486549,43655365140,90483003412,2756626,16129,69449789473301,67298633844757,197739022356,69449789473301,180556923412,184854120468,2754578,60701564076565,197739020820,236511892756,3484178,184854118932,2753042,3484178,0,16129,69338120323605,11266052589589,86068168724,69338120323605,68887773716,73183266836,1050642,11266052588053,86068167188,43236266004,1314834,73183265300,1049106,1118226,0,51767409115669,86067642900,202032613396,657426,73182741012,524818,657426,0,202032611860,655890,1119506,0,655890,0,0,0],#[513,513,2049,2049,513,513,2049,2049,513,513,13569,13569,513,513,13569,227801563668,513,513,2049,2049,513,513,2049,2049,513,513,13569,227801563668,513,513,227801563668,524818,513,513,2049,2049,513,513,2049,2049,513,513,13569,227801563668,513,513,227801563668,524818,513,513,2049,2049,513,513,2049,2049,513,513,227801563668,524818,513,513,524818,0],#[2049,2049,2049,2049,2049,2049,2049,2049,2561,2561,13569,13569,2561,2561,13569,3475474,2049,2049,2049,2049,2049,2049,2049,2049,2561,2561,13569,3475474,2561,2561,3475474,0,2049,2049,2049,2049,2049,2049,2049,2049,2561,2561,21646084116,657426,2561,2561,657426,0,2049,2049,2049,2049,2049,2049,2049,0,2561,2561,657426,0,2561,0,0,0],#[16129,16129,16129,271609825300,16129,270751236628,271609825300,657426,16129,271509160468,22401725716,3618066,271509160468,655890,3618066,0,16129,270751236628,271609825300,657426,270751236628,524818,657426,0,271509160468,655890,3618066,0,655890,0,0,0,16129,270751236628,21646739476,657426,270751236628,524818,657426,0,21646737940,655890,656658,0,655890,0,0,0,270751236628,524818,657426,0,524818,0,0,0,655890,0,0,0,0,0,0,0],#[5377,10753,5377,69449974023189,5377,10753,5377,172153767956,5377,10753,5377,180725548052,5377,10753,5377,2757906,10753,10753,69449974023189,172503860244,10753,10753,142088996884,2754578,10753,10753,180473889812,2753554,10753,10753,2168082,0,5377,69449974023189,5377,86252192788,5377,90364839956,5377,1378322,5377,180691993620,5377,1377298,5377,1380882,5377,0,69449974023189,43654841364,21827683348,525330,90364839956,2754578,1378322,0,98869511188,2753554,1377298,0,2757906,0,0,0],#[2561,2561,13569,13569,2561,2561,13569,172235556884,13569,13569,13569,13569,13569,180691272212,13569,1193234,2561,2561,58446670596117,193945274388,2561,2561,193945274388,657426,58433735361045,159619088916,141905175828,2630930,159619088916,655890,2630930,0,2561,2561,58467742779413,90631178260,2561,2561,90631178260,657426,58373203165717,99086893588,73185694996,1380882,81907024404,655890,1380882,0,2561,2561,90949945364,657426,2561,2561,657426,0,159300321812,655890,2430226,0,655890,0,0,0],#[16129,16129,16129,227989719060,16129,44009392148,227989719060,2754578,16129,78369991188,236848092436,3478802,78369991188,1190418,3478802,0,16129,44009392148,159270242324,2754578,44009392148,2754578,2754578,0,159974369812,3615250,2430226,0,3615250,0,0,0,16129,90366216212,74072786964,1378322,90366216212,657426,1378322,0,236529325332,1380882,1119506,0,1380882,0,0,0,90366216212,657426,1378322,0,657426,0,0,0,660754,0,0,0,0,0,0,0],#[2049,2049,2049,2049,2049,2049,2049,2049,14081,14081,271509162004,3475474,14081,657426,3475474,0,2049,2049,2049,2049,2049,2049,2049,0,14081,657426,3475474,0,657426,0,0,0,2049,2049,2049,2049,2049,2049,2049,0,14081,657426,3475474,0,657426,0,0,0,2049,2049,2049,0,2049,0,0,0,657426,0,0,0,0,0,0,0],#[16129,16129,16129,228690756628,16129,180560529428,91255146516,3803154,16129,181449196564,90282329108,3474450,181449471764,3615250,3478802,0,16129,44007162900,22532326420,525330,180560529428,657426,329746,0,22535406612,2753554,328722,0,3615250,0,0,0,16129,44007162900,22532326420,525330,44010506260,657426,1378322,0,90282329108,656402,328722,0,3872018,0,0,0,22532326420,525330,525330,0,657426,0,0,0,328722,0,0,0,0,0,0,0],#[2561,2561,13569,13569,2561,2561,13569,657426,13569,13569,13569,13569,13569,655890,13569,0,2561,2561,271472789524,657426,2561,2561,657426,0,271472787988,655890,668946,0,655890,0,0,0,2561,2561,271472789524,657426,2561,2561,657426,0,271472787988,655890,668946,0,655890,0,0,0,2561,2561,657426,0,2561,0,0,0,655890,0,0,0,0,0,0,0],#[16129,16129,16129,4130834,16129,4130834,4130834,0,16129,4142866,3489554,0,4142866,0,0,0,16129,4130834,4130834,0,4130834,0,0,0,4142866,0,0,0,0,0,0,0,16129,4130834,4130834,0,4130834,0,0,0,3620626,0,0,0,0,0,0,0,4130834,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,1392402,16129,1720082,1392402,0,16129,1392402,1392402,0,1392402,0,0,0,16129,2768658,2440978,0,2768658,0,0,0,2440978,0,0,0,0,0,0,0,16129,1720082,1392402,0,1720082,0,0,0,1392402,0,0,0,0,0,0,0,343826,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,0,16129,0,0,0,16129,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,271339229204,16129,112727298068,193999081492,1708050,16129,270919667732,91252592660,1314834,271305543700,1183762,1380370,0,16129,181448682772,159253474580,1322258,180694756116,2757138,2960146,0,159973845780,2429458,2429970,0,1190674,0,0,0,16129,270919667732,91252592660,1314834,112727298068,1183762,593938,0,270919667732,1183762,1314834,0,1183762,0,0,0,39380266772,2822674,2954258,0,2822674,0,0,0,332306,0,0,0,0,0,0,0],#[16129,16129,16129,1326866,16129,671506,605970,0,16129,1195794,343826,0,1195794,0,0,0,16129,671506,343826,0,605970,0,0,0,343826,0,0,0,0,0,0,0,16129,671506,343826,0,605970,0,0,0,343826,0,0,0,0,0,0,0,343826,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[5377,10753,5377,155678545172,10753,10753,39714428180,1387026,5377,78369133844,5377,2364690,78369133844,1190418,1119506,0,10753,10753,39714428180,2370066,10753,10753,600594,0,155678545172,2370066,2364690,0,1387026,0,0,0,5377,78369133844,5377,1316114,39714428180,1190418,595218,0,5377,1185042,5377,0,1185042,0,0,0,39714428180,666130,595218,0,600594,0,0,0,333074,0,0,0,0,0,0,0],#[16129,16129,16129,1326866,16129,1195794,1392402,0,16129,1195794,1392402,0,1195794,0,0,0,16129,2768658,2965266,0,2768658,0,0,0,1392402,0,0,0,0,0,0,0,16129,1195794,1392402,0,1195794,0,0,0,1195794,0,0,0,0,0,0,0,671506,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,4130834,16129,657426,3475474,0,16129,671506,4142354,0,3618066,0,0,0,16129,657426,4130834,0,657426,0,0,0,4142866,0,0,0,0,0,0,0,16129,657426,4130834,0,657426,0,0,0,4142866,0,0,0,0,0,0,0,657426,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,4129810,16129,3882770,4143890,0,16129,4129810,4129810,0,4143890,0,0,0,16129,4129810,4129810,0,3882770,0,0,0,4129810,0,0,0,0,0,0,0,16129,4129810,4129810,0,4143890,0,0,0,4129810,0,0,0,0,0,0,0,4129810,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,0,16129,0,0,0,16129,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[1025,1025,1025,1025,15105,3867666,15105,0,1025,1025,1025,0,15105,0,0,0,1025,1025,1025,0,15105,0,0,0,1025,0,0,0,0,0,0,0,1025,1025,1025,0,15105,0,0,0,1025,0,0,0,0,0,0,0,1025,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,3998738,16129,4129298,4012818,0,16129,262674,4129810,0,3867154,0,0,0,16129,262674,4129810,0,3867154,0,0,0,262674,0,0,0,0,0,0,0,16129,262674,3998738,0,4129298,0,0,0,262674,0,0,0,0,0,0,0,262674,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,0,16129,0,0,0,16129,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,0,16129,0,0,0,16129,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[513,513,513,513,513,513,513,0,513,513,513,0,513,0,0,0,513,513,513,0,513,0,0,0,513,0,0,0,0,0,0,0,513,513,513,0,513,0,0,0,513,0,0,0,0,0,0,0,513,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[513,513,15617,0,513,0,0,0,513,0,0,0,0,0,0,0,513,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,513,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,0,16129,0,0,0,16129,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,16129,16129,0,16129,0,0,0,16129,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[16129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
theorem pc7part0 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[0+i.val]! m.val x.val y.val) ((pc7[0+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part4 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[4+i.val]! m.val x.val y.val) ((pc7[4+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part8 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[8+i.val]! m.val x.val y.val) ((pc7[8+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part12 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[12+i.val]! m.val x.val y.val) ((pc7[12+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part16 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[16+i.val]! m.val x.val y.val) ((pc7[16+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part20 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[20+i.val]! m.val x.val y.val) ((pc7[20+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part24 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[24+i.val]! m.val x.val y.val) ((pc7[24+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part28 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[28+i.val]! m.val x.val y.val) ((pc7[28+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part32 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[32+i.val]! m.val x.val y.val) ((pc7[32+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part36 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[36+i.val]! m.val x.val y.val) ((pc7[36+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part40 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[40+i.val]! m.val x.val y.val) ((pc7[40+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part44 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[44+i.val]! m.val x.val y.val) ((pc7[44+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part48 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[48+i.val]! m.val x.val y.val) ((pc7[48+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part52 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[52+i.val]! m.val x.val y.val) ((pc7[52+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part56 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[56+i.val]! m.val x.val y.val) ((pc7[56+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part60 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[60+i.val]! m.val x.val y.val) ((pc7[60+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part64 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[64+i.val]! m.val x.val y.val) ((pc7[64+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part68 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[68+i.val]! m.val x.val y.val) ((pc7[68+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part72 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[72+i.val]! m.val x.val y.val) ((pc7[72+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part76 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[76+i.val]! m.val x.val y.val) ((pc7[76+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part80 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[80+i.val]! m.val x.val y.val) ((pc7[80+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part84 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[84+i.val]! m.val x.val y.val) ((pc7[84+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part88 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[88+i.val]! m.val x.val y.val) ((pc7[88+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part92 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[92+i.val]! m.val x.val y.val) ((pc7[92+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part96 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[96+i.val]! m.val x.val y.val) ((pc7[96+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part100 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[100+i.val]! m.val x.val y.val) ((pc7[100+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part104 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[104+i.val]! m.val x.val y.val) ((pc7[104+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part108 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[108+i.val]! m.val x.val y.val) ((pc7[108+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part112 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[112+i.val]! m.val x.val y.val) ((pc7[112+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part116 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[116+i.val]! m.val x.val y.val) ((pc7[116+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part120 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[120+i.val]! m.val x.val y.val) ((pc7[120+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part124 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[124+i.val]! m.val x.val y.val) ((pc7[124+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part128 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[128+i.val]! m.val x.val y.val) ((pc7[128+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part132 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[132+i.val]! m.val x.val y.val) ((pc7[132+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part136 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[136+i.val]! m.val x.val y.val) ((pc7[136+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part140 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[140+i.val]! m.val x.val y.val) ((pc7[140+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part144 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[144+i.val]! m.val x.val y.val) ((pc7[144+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part148 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[148+i.val]! m.val x.val y.val) ((pc7[148+i.val]!)[m.val]!) := by decide +kernel
theorem pc7part152 : ∀ (i : Fin 4) (m : Fin 64), certOK 7 (fun x y => ext 6 C6[152+i.val]! m.val x.val y.val) ((pc7[152+i.val]!)[m.val]!) := by decide +kernel
theorem checked7 (i : Fin C6.size) (m : Fin (2^6)) : certOK 7 (fun x y => ext 6 C6[i.val]! m.val x.val y.val) ((pc7[i.val]!)[m.val]!) := by
  have lo := i.isLt
  change i.val < 156 at lo
  by_cases h0 : i.val < 4
  · let t : Fin 4 := ⟨i.val-0,by omega⟩
    have eq : 0+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part0 t m
  by_cases h4 : i.val < 8
  · let t : Fin 4 := ⟨i.val-4,by omega⟩
    have eq : 4+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part4 t m
  by_cases h8 : i.val < 12
  · let t : Fin 4 := ⟨i.val-8,by omega⟩
    have eq : 8+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part8 t m
  by_cases h12 : i.val < 16
  · let t : Fin 4 := ⟨i.val-12,by omega⟩
    have eq : 12+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part12 t m
  by_cases h16 : i.val < 20
  · let t : Fin 4 := ⟨i.val-16,by omega⟩
    have eq : 16+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part16 t m
  by_cases h20 : i.val < 24
  · let t : Fin 4 := ⟨i.val-20,by omega⟩
    have eq : 20+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part20 t m
  by_cases h24 : i.val < 28
  · let t : Fin 4 := ⟨i.val-24,by omega⟩
    have eq : 24+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part24 t m
  by_cases h28 : i.val < 32
  · let t : Fin 4 := ⟨i.val-28,by omega⟩
    have eq : 28+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part28 t m
  by_cases h32 : i.val < 36
  · let t : Fin 4 := ⟨i.val-32,by omega⟩
    have eq : 32+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part32 t m
  by_cases h36 : i.val < 40
  · let t : Fin 4 := ⟨i.val-36,by omega⟩
    have eq : 36+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part36 t m
  by_cases h40 : i.val < 44
  · let t : Fin 4 := ⟨i.val-40,by omega⟩
    have eq : 40+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part40 t m
  by_cases h44 : i.val < 48
  · let t : Fin 4 := ⟨i.val-44,by omega⟩
    have eq : 44+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part44 t m
  by_cases h48 : i.val < 52
  · let t : Fin 4 := ⟨i.val-48,by omega⟩
    have eq : 48+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part48 t m
  by_cases h52 : i.val < 56
  · let t : Fin 4 := ⟨i.val-52,by omega⟩
    have eq : 52+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part52 t m
  by_cases h56 : i.val < 60
  · let t : Fin 4 := ⟨i.val-56,by omega⟩
    have eq : 56+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part56 t m
  by_cases h60 : i.val < 64
  · let t : Fin 4 := ⟨i.val-60,by omega⟩
    have eq : 60+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part60 t m
  by_cases h64 : i.val < 68
  · let t : Fin 4 := ⟨i.val-64,by omega⟩
    have eq : 64+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part64 t m
  by_cases h68 : i.val < 72
  · let t : Fin 4 := ⟨i.val-68,by omega⟩
    have eq : 68+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part68 t m
  by_cases h72 : i.val < 76
  · let t : Fin 4 := ⟨i.val-72,by omega⟩
    have eq : 72+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part72 t m
  by_cases h76 : i.val < 80
  · let t : Fin 4 := ⟨i.val-76,by omega⟩
    have eq : 76+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part76 t m
  by_cases h80 : i.val < 84
  · let t : Fin 4 := ⟨i.val-80,by omega⟩
    have eq : 80+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part80 t m
  by_cases h84 : i.val < 88
  · let t : Fin 4 := ⟨i.val-84,by omega⟩
    have eq : 84+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part84 t m
  by_cases h88 : i.val < 92
  · let t : Fin 4 := ⟨i.val-88,by omega⟩
    have eq : 88+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part88 t m
  by_cases h92 : i.val < 96
  · let t : Fin 4 := ⟨i.val-92,by omega⟩
    have eq : 92+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part92 t m
  by_cases h96 : i.val < 100
  · let t : Fin 4 := ⟨i.val-96,by omega⟩
    have eq : 96+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part96 t m
  by_cases h100 : i.val < 104
  · let t : Fin 4 := ⟨i.val-100,by omega⟩
    have eq : 100+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part100 t m
  by_cases h104 : i.val < 108
  · let t : Fin 4 := ⟨i.val-104,by omega⟩
    have eq : 104+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part104 t m
  by_cases h108 : i.val < 112
  · let t : Fin 4 := ⟨i.val-108,by omega⟩
    have eq : 108+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part108 t m
  by_cases h112 : i.val < 116
  · let t : Fin 4 := ⟨i.val-112,by omega⟩
    have eq : 112+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part112 t m
  by_cases h116 : i.val < 120
  · let t : Fin 4 := ⟨i.val-116,by omega⟩
    have eq : 116+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part116 t m
  by_cases h120 : i.val < 124
  · let t : Fin 4 := ⟨i.val-120,by omega⟩
    have eq : 120+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part120 t m
  by_cases h124 : i.val < 128
  · let t : Fin 4 := ⟨i.val-124,by omega⟩
    have eq : 124+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part124 t m
  by_cases h128 : i.val < 132
  · let t : Fin 4 := ⟨i.val-128,by omega⟩
    have eq : 128+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part128 t m
  by_cases h132 : i.val < 136
  · let t : Fin 4 := ⟨i.val-132,by omega⟩
    have eq : 132+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part132 t m
  by_cases h136 : i.val < 140
  · let t : Fin 4 := ⟨i.val-136,by omega⟩
    have eq : 136+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part136 t m
  by_cases h140 : i.val < 144
  · let t : Fin 4 := ⟨i.val-140,by omega⟩
    have eq : 140+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part140 t m
  by_cases h144 : i.val < 148
  · let t : Fin 4 := ⟨i.val-144,by omega⟩
    have eq : 144+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part144 t m
  by_cases h148 : i.val < 152
  · let t : Fin 4 := ⟨i.val-148,by omega⟩
    have eq : 148+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part148 t m
  by_cases h152 : i.val < 156
  · let t : Fin 4 := ⟨i.val-152,by omega⟩
    have eq : 152+t.val=i.val := by dsimp [t]; omega
    simpa only [eq] using pc7part152 t m
  omega
theorem finite7 (A D : Fin 7 → Fin 7 → ℕ) (sym : ∀ i j, A i j = A j i) (bit : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i=0) (sub : ∀ i j, D i j ≤ A i j) (imm : obstructs A D) : meets 7 A D :=
  certified_ext 6 C6 Norm6 (fun i m => ((pc7[i.val]!)[m.val]!)) checked7 A D sym bit loop sub imm
end ImmuneCatalogue2092

open Finset
namespace ImmuneCatalogue2092
open ImmunePacking2092

theorem finiteSmall (n : ℕ) (small : n ≤ 7) (A D : Fin n → Fin n → ℕ)
    (sym : ∀ i j, A i j = A j i) (bit : ∀ i j, A i j ≤ 1) (loop : ∀ i, A i i=0)
    (sub : ∀ i j, D i j ≤ A i j) (imm : obstructs A D) : meets n A D := by
  interval_cases n
  · simp [meets]
  · exact finite1 A D sym bit loop sub imm
  · exact finite2 A D sym bit loop sub imm
  · exact finite3 A D sym bit loop sub imm
  · exact finite4 A D sym bit loop sub imm
  · exact finite5 A D sym bit loop sub imm
  · exact finite6 A D sym bit loop sub imm
  · exact finite7 A D sym bit loop sub imm
end ImmuneCatalogue2092

open scoped Classical in
theorem two_immune_terminal_partition_charge_at_most_seven_labels
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (f : V → V) (small : (Finset.univ.image f).card ≤ 7)
    (terminal : ∀ a ∈ Finset.univ.image f, ∀ b ∈ Finset.univ.image f, a ≠ b →
      ImmuneMerge2092.weight G 2 f < ImmuneMerge2092.weight G 2 (ImmuneMerge2092.merge a b ∘ f) + 30) :
    6*Fintype.card V + 30*((Finset.univ.image f).card - 1) ≤ ImmuneMerge2092.weight G 2 f := by
  classical
  apply two_immune_terminal_charge_from_weighted_simple_graph_bound G imm f terminal
  intro k A D sym bit loop dir ob
  apply ImmuneCatalogue2092.finiteSmall _ small A D sym bit loop _ ob
  intro i j
  exact (Nat.le_add_right _ _).trans (dir i j)
