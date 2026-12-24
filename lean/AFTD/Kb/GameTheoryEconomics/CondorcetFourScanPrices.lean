import AFTD.Prelude

/-!
# condorcet_four_scan_prices

Topic: social_choice   Node: ae8d74c1bcf3

Provenance: helper lemma. OP-4157, IN-2704. Independent adaptive exposure of two layers in the local fold construction. Experiment 76922 and state/campaigns/condorcet_four_tools/two_scan.md.

For up to four groups with at most four slots per group, the specified value lies between zero and .5163655. For any nonempty subfamily with positive slot counts and any y in [0,1], it bounds the following expectation. With probability y take the value after decrementing each selected count. Otherwise take y unless all selected groups fail independent tests with individual failure probability y, in which case take the value after deleting these groups.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
namespace TwoScan

lemma dual (V F G a b y z : ℝ) (hy : 0 ≤ y) (h1 : y ≤ 1)
    (fa : F ≤ V) (ga : G ≤ V) (aa : a ≤ V) (D : 0 ≤ z)
    (cover : F+a+b ≤ 2*V+z) (disc : z^2 ≤ 4*(V-a)*(V-F))
    (Q : ℝ) (ctl : Q ≤ G ∨ Q ≤ a+b*y) :
    y*F+(1-y)*Q ≤ V := by
  have hl := sub_nonneg.mpr h1
  rcases ctl with h|h
  · linarith [mul_le_mul_of_nonneg_left fa hy,mul_le_mul_of_nonneg_left (h.trans ga) hl]
  have af := sub_nonneg.mpr aa
  have ff := sub_nonneg.mpr fa
  have mid : z * (y*(1-y)) ≤ (V-a)*(1-y)^2 + (V-F)*y^2 := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg af (sq_nonneg _))
      (mul_nonneg ff (sq_nonneg _)))
    linarith only [mul_le_mul_of_nonneg_right disc (sq_nonneg (y*(1-y))),
      sq_nonneg ((V-a)*(1-y)^2 - (V-F)*y^2)]
  linarith only [mid,mul_le_mul_of_nonneg_left h hl,
    mul_le_mul_of_nonneg_right cover (mul_nonneg hy hl)]

lemma convex (u y : ℝ) (hu : 0 ≤ u) (hy : 0 ≤ y) (m : ℕ) :
    u^(m+1) + ((m:ℝ)+1)*u^m*(y-u) ≤ y^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    simp only [pow_succ] at ih ⊢
    linarith only [mul_le_mul_of_nonneg_left ih hy,
      mul_nonneg (mul_nonneg (by positivity : 0 ≤ (m:ℝ)+1) (pow_nonneg hu m)) (sq_nonneg (y-u))]

lemma touch (u y g : ℝ) (hu : 0 ≤ u) (hy : 0 ≤ y) (hi : y ≤ 1) (m : ℕ) :
    (1-y^(m+1))*y + y^(m+1)*g ≤ g ∨
    (1-y^(m+1))*y + y^(m+1)*g ≤
       (((m:ℝ)+1)*u^(m+2) - (m:ℝ)*u^(m+1)*g) +
       (1+((m:ℝ)+1)*u^m*g-((m:ℝ)+2)*u^(m+1))*y := by
  rcases le_total y g with h|h
  · left
    linarith only [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hy hi (n:=m+1))) (sub_nonneg.mpr h)]
  right
  have ct := convex u y hu hy m
  simp only [pow_succ] at ct ⊢
  linarith only [mul_le_mul_of_nonneg_right ct (sub_nonneg.mpr h),
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ (m:ℝ)+1) (pow_nonneg hu m)) (sq_nonneg (y-u))]

abbrev D : ℕ := 10000000
abbrev R : ℕ := 100000

def test (m v f g h : ℕ) : Prop :=
  let w := R^(m+2)
  let a := (m+1)*h^(m+2)*D - m*h^(m+1)*g*R
  let l := D*w + (m+1)*h^m*g*R^2
  let r := (m+2)*h^(m+1)*D*R
  let z := f*w+a+l - (2*(v*w)+r)
  f ≤ v ∧ g ≤ v ∧ a ≤ v*w ∧ z^2 ≤ 4*(v*w-a)*(v*w-f*w)

instance (m v f g h : ℕ) : Decidable (test m v f g h) := by
  unfold test
  infer_instance

lemma natural (v f g a l r : ℕ) (fv : f ≤ v) (gv : g ≤ v) (av : a ≤ v)
    (ok : (f+a+l - (2*v+r))^2 ≤ 4*(v-a)*(v-f))
    (y : ℝ) (hy : 0 ≤ y) (h1 : y ≤ 1) (Q : ℝ)
    (ctl : Q ≤ g ∨ Q ≤ (a:ℝ) + ((l:ℝ)-r)*y) :
    y*(f:ℝ)+(1-y)*Q ≤ v := by
  let z := f+a+l - (2*v+r)
  have cover : f+a+l ≤ 2*v+r+z := by unfold z; omega
  have cz : (f:ℝ)+a+l ≤ 2*v+r+z := by exact_mod_cast cover
  apply dual _ _ g a ((l:ℝ)-r) _ z hy h1 (by exact_mod_cast fv)
    (by exact_mod_cast gv) (by exact_mod_cast av) (by positivity) (by linarith) _ _ ctl
  have cc : (z:ℝ)^2 ≤ 4*((v-a:ℕ):ℝ)*((v-f:ℕ):ℝ) := by exact_mod_cast ok
  rwa [Nat.cast_sub av,Nat.cast_sub fv] at cc

lemma scaled (m v f g h : ℕ) (ok : test m v f g h)
    (y : ℝ) (hy : 0 ≤ y) (h1 : y ≤ 1) :
    y*(f:ℝ)+(1-y)*((1-y^(m+1))*y*D + y^(m+1)*g) ≤ v := by
  let w := R^(m+2)
  let a := (m+1)*h^(m+2)*D - m*h^(m+1)*g*R
  let l := D*w + (m+1)*h^m*g*R^2
  let r := (m+2)*h^(m+1)*D*R
  let U : ℝ := (h:ℝ)/R
  let Q : ℝ := ((1-y^(m+1))*y*D + y^(m+1)*g) * w
  obtain ⟨fv,gv,av,z⟩ := ok
  have dr : 0 < (D:ℝ) := by norm_num [D]
  have rr : 0 < (R:ℝ) := by norm_num [R]
  have wp : 0 < (w:ℝ) := by unfold w; push_cast; positivity
  have hpow (j : ℕ) : U^j*(R:ℝ)^j = (h:ℝ)^j := by
    rw [← mul_pow]
    unfold U
    rw [div_mul_cancel₀ _ rr.ne']
  have b : y*((f*w:ℕ):ℝ)+(1-y)*Q ≤ ((v*w:ℕ):ℝ) := by
    apply natural (v*w) (f*w) (g*w) a l r (Nat.mul_le_mul_right _ fv)
      (Nat.mul_le_mul_right _ gv) av z y hy h1
    have lift : Q = ((1-y^(m+1))*y + y^(m+1)*((g:ℝ)/D))*((D:ℝ)*w) := by
      unfold Q
      field_simp
    rw [lift]
    rcases touch U y ((g:ℝ)/D) (div_nonneg (by positivity) rr.le) hy h1 m with j|j
    · left
      apply (mul_le_mul_of_nonneg_right j (mul_pos dr wp).le).trans_eq
      push_cast
      field_simp
    right
    apply (mul_le_mul_of_nonneg_right j (mul_pos dr wp).le).trans
    have ha : (m+1)*h^(m+2)*D ≤ a + m*h^(m+1)*g*R := by unfold a; omega
    have ha' : ((m:ℝ)+1)*h^(m+2)*D ≤ (a:ℝ) + m*(h:ℝ)^(m+1)*g*R := by exact_mod_cast ha
    have E : (w:ℝ) = (R:ℝ)^(m+2) := by simp [w]
    have e0 : U^m*w = (h:ℝ)^m*(R:ℝ)^2 := by rw [E,pow_add,← mul_assoc,hpow]
    have e1 : U^(m+1)*w = (h:ℝ)^(m+1)*R := by rw [E,pow_succ (R:ℝ) (m+1),← mul_assoc,hpow]
    have e2 : U^(m+2)*w = (h:ℝ)^(m+2) := by rw [E,hpow]
    have can : (g:ℝ)/D * D = g := div_mul_cancel₀ _ dr.ne'
    unfold l r
    simp only [Nat.cast_add, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    norm_num [D,R] at ha' e0 e1 e2 ⊢
    have u0 := congrArg (fun u => u * (((m:ℝ)+1)*g*y)) e0
    have u1 := congrArg (fun u => u * ((m:ℝ)*g+((m:ℝ)+2)*10000000*y)) e1
    have u2 := congrArg (fun u => u * (((m:ℝ)+1)*10000000)) e2
    linarith only [ha',u0,u1,u2]
  apply le_of_mul_le_mul_right _ wp
  unfold Q at b
  simp only [Nat.cast_mul] at b
  linarith only [b]

def cost (n : ℕ) := if n = 0 then 0 else 5^(n-1)
def bucket : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 5, 25, 125]
  | 2 => [2, 6, 10, 26, 30, 50, 126, 130, 150, 250]
  | 3 => [3, 7, 11, 15, 27, 31, 35, 51, 55, 75, 127, 131, 135, 151, 155, 175, 251, 255, 275, 375]
  | 4 => [4, 8, 12, 16, 20, 28, 32, 36, 40, 52, 56, 60, 76, 80, 100, 128, 132, 136, 140, 152, 156, 160, 176, 180, 200, 252, 256, 260, 276, 280, 300, 376, 380, 400, 500]
  | _ => []
def pool (n : ℕ) := ((List.range (n+1)).flatMap bucket)

def ix (n : ℕ) := (277865043747999072557995919213205040851721559565534369247980621468302284504191886370470637836592473165060687292556137636699910036534498488764637773425417860804296628013553367209240895191735552981366923834391035430267282912881030293642921932444656097127663093701948137052869868196094477942991807880883772355957412516182171019441150816492278263749687322003088469229466784835766753605023249847781254581266307005131998901548773066670328510899489680618655099493047628222374948805342915107629688523233530668349945269590664843145499889227381642698593518767329581715990056032146950761058006565440644441820756567112850492493386203330469358500055285389677805943263174068388137104878323303891815199523239296445230860124949509411197350180748557525277152009288425283412547097713366338381657088110340308107435775859452806794604557609484753895998398365592625476791951710869893367225512248281887960356696798034999378703232151744999772506616300789035305304611955435806199797117977283095683071507676066567146223229684878385237720506828924977004037487392430375779970173714560 / 128^n)%128
def tab (n : ℕ) := (5163655510816050488244985695491873050218864958545489122648198674860745478923447133754679424459883844756104870492480379047324754656531469826146222524541248450295944166714282063451624444356594349212430587742134234065829408422339850843822474354600045615414494355442073843409374382241430228542157744171134407797439270254170732408591039931913941904384154836741353678295357049333842003048297370885936247063528646346925933622613172235314928730341712819402239725723911402277530203512714814820000000 / 10000000^(ix n))%10000000
def arg (a b : ℕ) := (([
  0,
  6375530570090358875413431457106802305053480600061227460261220445897302392319728358814234262390547509232620117159727364034537337771443263899981118756099052993674811717332170929,
  6685238921504343833364817643744876695737046353933908221045317308493008490981281056624951484744396054272013065072408604681973692565138599031501392848415535507766054888725608503,
  6863501331118101818641368506922839746792566837975532981524405168564936102495558902004930495287281853065290729193991379041128253249113803126394435581199038429457649591150589626,
  6977941384928581203916834880054741104913878474656760640295073019335131415281902096130828380937532517116226545927752645979274395651274511712746334067932792988223749382536141666,
  599519870786712215559231215753836086642203016375542226648638659179717311057,
  625383747557883957041183652163672082021152309163666770892461674958701059633,
  638065649691070732224625473951512085416223080908109017102859865423670083803,
  645046700164863942681380314008410270622321076905064594650293459692328597283,
  646486911579297550218994986045308861840477440477748075035400669292719498529,
  658558723306209054584304727735107555320137184894789250042749479776667920631,
  665839817883013391604718644760219945101468594812679478506279106725342434032,
  669920428825699237809997358454406114094353631895390069257400973399825641276,
  677101508601499533279232050969128408962935001398017519606382543538343654358,
  684072556675056730075451075749697788719162867694177693222158001066582766913,
  5452572036416453516653753,
  5776488191739706805072936,
  5919195350884198295281322,
  5989698936957839068285558,
  6014600113979269249186631,
  6138106314104370533093700,
  6208809864176211272097672,
  6250111922217331690599987,
  6315115200283942379103677,
  6375218240345913019007068,
  6207209764173241226797488,
  6317115282284552365203640,
  6383118594351603054007324,
  6418020341386523407709244,
  6480823501450554065612737,
  6540726513511534689716019,
  6511925052481464376314403,
  6572028076542715004117713,
  6629430956600925599820840,
  6683933705656596169023815,
  45207,
  50868,
  52978,
  53906,
  54367,
  56003,
  56849,
  57397,
  58168,
  58821,
  56904,
  58238,
  59001,
  59409,
  60109,
  60732,
  60453,
  61081,
  61667,
  62200,
  58900,
  60024,
  60702,
  61032,
  61658,
  62242,
  61949,
  62529,
  63084,
  63591,
  62790,
  63327,
  63841,
  64325,
  64786] : List ℕ).getD (ix a) 0 / 100001^(ix b))%100001

def stage (m : ℕ) : Bool :=
  (bucket (m+1)).all fun a => (pool (3-m)).all fun b =>
    decide (test m (tab (a+b)) (tab (a/5+b)) (tab b) (arg a b))

theorem checked (m : ℕ) (hm : m < 4) : stage m = true := by
  interval_cases m <;> decide +kernel

theorem top : ((pool 4).all fun a => decide (tab a ≤ 5163655)) = true := by
  decide +kernel

theorem extend : ((List.range 4).all fun n =>
    (bucket n).all fun i => (List.range 4).all fun j =>
      decide (cost (j+1) + i ∈ bucket (n+1))) = true := by
  decide +kernel

theorem extendPool : ((List.range 4).all fun n =>
    (pool n).all fun i => (List.range 5).all fun j =>
      decide (cost j + i ∈ pool (n+1))) = true := by
  decide +kernel

lemma pool_mono {i j : ℕ} (h : i ≤ j) {n : ℕ} (hn : n ∈ pool i) : n ∈ pool j := by
  obtain ⟨k,hk,hkn⟩ := List.mem_flatMap.mp hn
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by have := List.mem_range.mp hk; omega),hkn⟩

variable {X : Type} [DecidableEq X]

lemma inPool (S : Finset X) (f : X → ℕ) (lim : S.card ≤ 4) (hf : ∀ i ∈ S, f i ≤ 4) :
    ∑ i ∈ S, cost (f i) ∈ pool S.card := by
  induction S using Finset.induction_on with
  | empty => simp [pool,bucket]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at lim ⊢
    rw [sum_insert hi]
    have aux := List.all_eq_true.mp extendPool S.card (List.mem_range.mpr (by omega))
    have b := ih (by omega) (fun j hj => hf j (mem_insert_of_mem hj))
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp aux _ b) (f i)
      (List.mem_range.mpr (Nat.lt_succ_of_le (hf i (mem_insert_self _ _)))))

lemma inBucket (S : Finset X) (f : X → ℕ) (lim : S.card ≤ 4)
    (hf : ∀ i ∈ S, 1 ≤ f i ∧ f i ≤ 4) :
    ∑ i ∈ S, cost (f i) ∈ bucket S.card := by
  induction S using Finset.induction_on with
  | empty => simp [bucket]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at lim ⊢
    rw [sum_insert hi]
    have aux := List.all_eq_true.mp extend S.card (List.mem_range.mpr (by omega))
    have b := ih (by omega) (fun j hj => hf j (mem_insert_of_mem hj))
    have bi := hf i (mem_insert_self _ _)
    have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp aux _ b)
      (f i-1) (List.mem_range.mpr (by omega)))
    rwa [Nat.sub_add_cancel bi.1] at t

lemma lowered (S : Finset X) (f : X → ℕ) (lim : S.card ≤ 4) :
    (∑ i ∈ S, cost (f i-1)) = (∑ i ∈ S, cost (f i))/5 := by
  have each (i : X) :
      5*cost (f i-1) ≤ cost (f i) ∧ cost (f i) ≤ 5*cost (f i-1) + 1 := by
    cases e : f i with
    | zero => simp [cost]
    | succ n =>
      cases n with
      | zero => simp [cost]
      | succ n => simp [cost,pow_succ,mul_comm]
  have lo := sum_le_sum (s:=S) (fun i _ => (each i).1)
  have hi := sum_le_sum (s:=S) (fun i _ => (each i).2)
  rw [← mul_sum] at lo
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at hi
  omega

noncomputable def value (S : Finset X) (f : X → ℕ) : ℝ :=
  (tab (∑ i ∈ S, cost (f i)) : ℝ) / D

lemma value_cap (S : Finset X) (f : X → ℕ) (lim : S.card ≤ 4) (hf : ∀ i ∈ S, f i ≤ 4) :
    0 ≤ value S f ∧ value S f ≤ 0.5163655 := by
  have e := of_decide_eq_true (List.all_eq_true.mp top _
    (pool_mono lim (inPool S f lim hf)))
  have a : (tab (∑ i ∈ S, cost (f i)) : ℝ) ≤ 5163655 := by exact_mod_cast e
  unfold value D
  exact ⟨by positivity,by linarith⟩

lemma split_sum {S H : Finset X} (hs : H ⊆ S) (p : X → ℕ) :
    ∑ i ∈ H, p i + ∑ i ∈ S \ H, p i = ∑ i ∈ S, p i := by
  have dis : Disjoint H (S \ H) := disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  rw [← sum_union dis,union_sdiff_of_subset hs]

lemma transition (S : Finset X) (f : X → ℕ) (lim : S.card ≤ 4) (hf : ∀ i ∈ S, f i ≤ 4)
    (H : Finset X) (hs : H ⊆ S) (yes : H.Nonempty) (pos : ∀ i ∈ H, 0 < f i)
    (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    y * value S (fun i => if i ∈ H then f i-1 else f i) +
     (1-y) * ((1-y^H.card)*y + y^H.card * value (S \ H) f) ≤ value S f := by
  let a := ∑ i ∈ H, cost (f i)
  let b := ∑ i ∈ S \ H, cost (f i)
  let m := H.card - 1
  have h := (card_le_card hs).trans lim
  have ph := card_pos.mpr yes
  have em : m+1 = H.card := Nat.sub_add_cancel ph
  have ha : a ∈ bucket (m+1) := by
    rw [em]
    exact inBucket H f h (fun i hi => ⟨pos _ hi,hf _ (hs hi)⟩)
  have hb : b ∈ pool (3-m) := by
    have hh : (S \ H).card ≤ 3-m := by rw [card_sdiff_of_subset hs]; omega
    exact pool_mono hh (inPool _ f (by omega) (fun i hi => hf i (mem_sdiff.mp hi).1))
  have cert := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (checked m (by omega)) _ ha) _ hb)
  have eq : ∑ i ∈ S, cost (if i ∈ H then f i-1 else f i) = a/5+b := by
    rw [← split_sum hs,← show ∑ i ∈ H, cost (f i - 1) = a/5 from lowered H f h]
    exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [if_pos hi])
      (sum_congr rfl fun i hi => by rw [if_neg (mem_sdiff.mp hi).2])
  have other : ∑ i ∈ S, cost (f i) = a+b := (split_sum hs (fun i => cost (f i))).symm
  have res := scaled _ _ _ _ _ cert y hy hy1
  rw [em] at res
  unfold value
  rw [eq,other]
  change y*((tab (a/5+b):ℝ)/D)+(1-y)*((1-y^H.card)*y+y^H.card*((tab b:ℝ)/D)) ≤
    (tab (a+b):ℝ)/D
  unfold D at res ⊢
  push_cast at res ⊢
  linarith only [res]

end TwoScan

open TwoScan

theorem condorcet_four_scan_prices {X : Type} [DecidableEq X]
    (S : Finset X) (f : X → ℕ) (lim : S.card ≤ 4) (hf : ∀ i ∈ S, f i ≤ 4) :
    (0 ≤ value S f ∧ value S f ≤ 0.5163655) ∧
    ∀ H : Finset X, H ⊆ S → H.Nonempty → (∀ i ∈ H, 0 < f i) →
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      y * value S (fun i => if i ∈ H then f i-1 else f i) +
      (1-y) * ((1-y^H.card)*y + y^H.card * value (S \ H) f) ≤ value S f := by
  exact ⟨value_cap S f lim hf,transition S f lim hf⟩
