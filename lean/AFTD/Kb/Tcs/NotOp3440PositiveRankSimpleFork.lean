import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.V

/-!
# not_op3440_positive_rank_simple_fork

Topic: graphs   Node: 4f3b85c78d4f

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2, session 9. Proposed obstruction to op3440_positive_rank_simple_fork. Search among six-track joins by retaining separate traces for the possible third track. Experiment 65407 suggests that dropping the rank hypothesis would permit this behavior.

Counterexample direction for the positive-rank base case. Two cyclic orders have positive parity rank, no proper four-track cut, and two blocked links sharing a track with one link between opposite orders.
-/

set_option maxHeartbeats 9000000
set_option maxRecDepth 5500
namespace OP3440.Check26
open Finset Shade Trace Cord

abbrev V := Fin 26
abbrev E := Bool × V
abbrev Col := E → Bool
def s (d : Bool) (i : V) : V :=
  if d then Fin.ofNat 26 ((664345365647611496763808531819591438919 >>> (i.val*5)) % 32) else i + 1
def dst (e : E) := s e.1 e.2
def root : V := 19
def pins (d : Bool) : E := (false,if d then 19 else 18)

lemma orders : Orders s := by
  have single : ∀ d : Bool, ∀ i j, s d i=s d j → i=j := by decide +kernel
  have reach : ∀ d : Bool, ∀ i j : V, ∃ k : Fin 26, (s d)^[k.val] i=j := by decide +kernel
  refine ⟨by decide +kernel,fun d i j => single d i j,?_⟩
  intro d f b eq v
  obtain ⟨k,hk⟩ := reach d v b
  suffices ∀ l : ℕ, (s d)^[l] v=b → f v=f b from this _ hk
  clear hk k
  intro l
  induction l generalizing v with
  | zero => intro h;exact congrArg f h
  | succ l ih =>
    intro h
    by_cases e : v=b
    · rw [e]
    rw [Function.iterate_succ_apply] at h
    exact (eq v e).trans (ih (s d v) h)

lemma pins_mem (d : Bool) : pins d ∈ stars s root := by
  cases d
  · exact second s 18 false
  · exact first s 19 false

def color (k : ℕ) (e : E) : Bool := k.testBit (if e.1 then e.2.val+26 else e.2.val)
def side (k : ℕ) (v : V) : Bool := k.testBit v.val
def cross (k : ℕ) (e : E) := side k e.2 ≠ side k (dst e)
instance (k : ℕ) (e : E) : Decidable (cross k e) := by unfold cross;infer_instance

def plain : Col := fun _ => false
def two (x y : E) : Col := fun e => decide (e=x ∨ e=y)
def face (m A : Col) (v : V) (e : E) :=
  if m e = true ∧ v≠e.2 then !(A e) else A e
def full (m A : Col) : Prop :=
  ∀ v d, (atColor (stars s) (face m A v) v d).card=2
def port (A : Col) (d : Bool) (e : E) := if A e=d then e.2 else dst e
def cuts (m A : Col) (ex : ℕ → Bool → Prop) : Prop :=
  ∀ (k : ℕ) (v w : V), side k v ≠ side k w → ∀ d, ex k d ∨
    ∃ e, m e=false ∧ cross k e ∧ A e=d

lemma three {m A : Col} (h : full m A) (v : V) (d : Bool) (x y z : E)
    (ok : x≠y ∧ x≠z ∧ y≠z ∧ (x.2=v ∨ dst x=v) ∧ (y.2=v ∨ dst y=v) ∧ (z.2=v ∨ dst z=v))
    (a : face m A v x=d) (b : face m A v y=d) (c : face m A v z=d) : False := by
  obtain ⟨xy,xz,yz,i,j,k⟩ := ok
  have sub : ({x,y,z} : Finset E) ⊆ atColor (stars s) (face m A v) v d := by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨(inc v x).mpr i,a⟩,mem_filter.mpr ⟨(inc v y).mpr j,b⟩,
      mem_filter.mpr ⟨(inc v z).mpr k,c⟩⟩
  have t := card_le_card sub
  rw [h,card_insert_of_notMem (by simp [xy,xz]),card_pair yz] at t
  omega

lemma pair_cuts {A : Col} (h : Shade.pair (stars s) root pins A) :
    cuts plain A (fun _ _ => False) := by
  intro k v w ne d
  right
  by_contra! bad
  let b (i : V) : ZMod 2 := if side k i then 1 else 0
  let B (e : E) := if A e=d then b e.2 else 0
  have atSite (i : V) (e : E) (he : e ∈ stars s i) (ae : A e=d) : B e = b i := by
    have c : side k e.2=side k (dst e) :=
      Classical.byContradiction fun u => bad e rfl u ae
    unfold B;rw [if_pos ae]
    rcases (inc _ _).mp he with u|u
    · rw [u]
    · change dst e=i at u
      rw [←u];unfold b;rw [c]
  have same := (tied_iff h.1).mp h.2 B (by
    intro i _ e he f hf eq
    by_cases q : A f=d
    · exact (atSite i e he (eq.trans q)).trans (atSite i f hf q).symm
    simp [B,eq,q])
  have eq (i : V) : b i = B (pins d) := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0<(atColor (stars s) A i d).card by rw [h.1.2];decide)
    obtain ⟨hi,hd⟩ := mem_filter.mp he
    rw [←atSite i e hi hd,same e,hd]
  have t := (eq v).trans (eq w).symm
  unfold b at t
  apply ne
  cases h1 : side k v <;> cases h2 : side k w <;> simp [h1,h2] at t ⊢

/- The two bitmasks of a forbidden assignment give the required ones and
zeros, respectively. A resolution can forget a one on the left and a zero
on the right. The kernel reduces just the masks between successive lines. -/
abbrev Mask := ℕ × ℕ

def edge (i : ℕ) : E := (decide (26 ≤ i),⟨i%26,Nat.mod_lt _ (by decide)⟩)
def ix (e : E) := if e.1 then e.2.val+26 else e.2.val
lemma edge_ix : ∀ e, edge (ix e)=e := by decide +kernel
def Fits (A : Col) (p : Mask) : Prop :=
  ∀ i, (p.1.testBit i = true → A (edge i)=true) ∧ (p.2.testBit i = true → A (edge i)=false)
def Ban (A : Col) (p : Mask) := ¬ Fits A p

def strip (p i : ℕ) := p ^^^ (p &&& 2^i)
def mix (i : ℕ) (p q : Mask) : Mask := (strip p.1 i ||| q.1,p.2 ||| strip q.2 i)

lemma r {A : Col} (i : ℕ) {p q : Mask} (x : Ban A p) (y : Ban A q) : Ban A (mix i p q) := by
  intro h
  cases c : A (edge i)
  · apply y
    intro j
    have z := h j
    simp only [mix,Nat.testBit_or,Bool.or_eq_true] at z
    refine ⟨fun v => z.1 (.inr v),fun v => ?_⟩
    by_cases e : i=j
    · rwa [←e]
    apply z.2
    exact .inr (by simp [strip,Nat.testBit_two_pow,e,v])
  · apply x
    intro j
    have z := h j
    simp only [mix,Nat.testBit_or,Bool.or_eq_true] at z
    refine ⟨fun v => ?_,fun v => z.2 (.inl v)⟩
    by_cases e : i=j
    · rwa [←e]
    apply z.1
    exact .inl (by simp [strip,Nat.testBit_two_pow,e,v])

lemma endBan {A : Col} (x : Ban A (0,0)) : False := x (by intro i;simp)

def requires (p : Mask) (e : E) (d : Bool) := (if d then p.1 else p.2).testBit (ix e)

lemma seen {p : Mask} {A : Col} (h : Fits A p) (e : E) (d : Bool)
    (u : requires p e d=true) : A e=d := by
  rw [←edge_ix e]
  cases d
  · exact (h _).2 u
  · exact (h _).1 u

lemma shut {m A : Col} {ex : ℕ → Bool → Prop} {p : Mask} (h : Fits A p) (hc : cuts m A ex)
    (k : ℕ) (v w : V) (neq : side k v ≠ side k w) (d : Bool) (no : ¬ex k d)
    (ok : ∀ e, m e=false → cross k e → requires p e (!d)=true) : False := by
  obtain ⟨e,m0,cr,a⟩ := (hc k v w neq d).resolve_left no
  have b := seen h e _ (ok e m0 cr)
  rw [a] at b
  cases d <;> contradiction

lemma missing {A : Col} {p : Mask} (h : Fits A p) (W : Col) (ne : A ≠ W)
    (ok : ∀ e, requires p e (W e)=true) : False := ne (funext fun e => seen h _ _ (ok e))

def word (i : Fin 19) := color (![1921928915550338,1789987652206722,1992297794863234,1143452555969101,1979103660638338,1143474836111490,3386478548418690,3386465730625858,3386456268276301,1921906635407949,1789965372064333,1979090842845506,1979081380495949,1992275514720845,1921916097757506,1789974834413890,1992284977070402,1706477253033459,1143462018318658] i)
def par (i : Fin 19) (e : E) : E :=
  edge (((![1915535443928236907992585072429585190122137752775057608672892374732349631143917376847674881819,3219893933037513718619845684059525850985379326353527652200872622020460022464889874590007437082,3219225033527376818443097941639521988565591452529752148010139374168287664981654758074339698458,6437788632119755873275810340688095993478961386989884321545533632474454664121388085700249397019,3176545250530918288281254516350629978169984362258292239582408853261181865860270611539155363546,6437788624349080304372894059122485291466854913533498457518535834511047642884900703005609436890,3306894824251693498243205140872948084780331912020277515126390002661682086233144879223822890735,3306894824251693498243205140831810282534249699905479998331626378847153302974000739306492147439,3306894824251693498243205138726309698028327363436990347950891672159217835504018701536809593819,1915535436157561339089668788717171399093267026195534137612277130698916409352509841407760414425,3219893940808189287522761967737208776014695242537298019227699918645408380729580961728850048793,3176545250530918288281254516309467299769724812179564527555072463138264256697450602210901239520,3176545258301593857184170797916240680182090835714678103609406651224588887096757994233795323675,3219225041298052387346014225317204913594907368713522515036966670793236023246345845213182310169,1915535443928236907992585072429573784686519388012609803990663403127440873261229736416013989659,3219893933037513718619845684059489569395583623627149652286070884107162438678526364747423164192,3219225033527376818443097941639485706975795749803374148095337636254990081195291248231755425568,5435533816592881211861561549270805199609706312511576118392818635921538340483897545140884484121,6437788624349080304372894059081322613066595363454770745491199444388130033722080693677355312864] i) >>> (ix e * 6)) % 64)
def site (i : Fin 19) (e : E) : V :=
  Fin.ofNat 26 (((![913193229200638608239370627865076739912592583160524749652445550634202999950401,1492153675386903648482219890327888584126031129722664062745397010181068955945024,1492153678837776821877501784045266515264543855906386079023058717512939862067264,1492162509622543568971928252095513855092372811796011277113835032306834723670081,1492275587834689385569021870487244009057504830453278489019909908561285607426080,1492162509622543568971928539447196462272493242250249102601084057815433793865760,1492267861329654153532861828298590130156915375718290603238192386240845832129569,1492267861329654153532861828289821120342457864482854771218869177130998673050657,1492267861329654153532861837278056189917982905161730215447035259006859908057121,913193229200638608239370915216759347092713013614762575139694576142802070146080,1492153675386903648482219881348422524364963600279224450536554137415054880017472,1492275587834689385569021870580780113846682617218314318313752021818131418810400,1492275587834689385569021583135561401877384399999040663532660883052686537230401,1492153678837776821877501775065800455503476326462946466814215844746925786139712,913193229200638608239370627771540635123414796395488920358603437377357188566081,1492153675386903648482219890336657593940488640958099894764720219290916115023936,1492153678837776821877501784054035525079001367141821911042381926622787021146176,913193232651511781634652808925368268416768228563048759398033074364825817189408,1492162509622543568971928539540732567061671029015284931894926171072279605250080] i) >>> (ix e * 5)) % 32)
def ht (i : Fin 19) (e : E) : ℕ :=
  id (((![1029671264522797840388811960717315259814050012865054314673924200950558768734466,393573468889757762506314373065563295939342371675946809255863233182824006172373,335700376027838677691931922884609036938863901353498645685166064420365619673812,277026861723372673759373674217177163961306762713285828216802444125119217705590,220247407510457773679544047231879748276710045407373636893147854811130245853778,277026861723214700496344193397087935340562103968560720825037301337802138924659,624370636012731147689071929668331868480979548099362537267751646435107092774057,682266680631389296873140690753924845271809385362643485436652500476181059385513,450682502156756700136865636138669352867662501035207009123834401698944491402533,1029671098880885512589754324446541446472007478019984559535508543348691473742917,393743086208134610256307299790140494544139496557785292724724858214175332445878,220245640663392993686705565439781843262995456448933598551850425659406346040882,220252708051652113658059395770517735825496750501951830066410545627939301794389,335875293887251892157410763720178656978862823146523367804253827445996694842006,1029671319736768616321831158540886153082310930091350943729174554105639957896482,393516929783632146589650160655934359944241892691293955323740947251383243424469,335642070074700939536772405769366815403119655352514218069216239715798851534548,1087625266556455602329424945392328124748374592226593597415239648928856293093606,277026861723162042742001016355909866626110399362301810568211868731952983423571] i) >>> (ix e * 5)) % 32)

lemma rows : ∀ i : Fin 19, ∀ v d, (atColor (stars s) (word i) v d).card=2 := by
  decide +kernel

lemma chains : ∀ i : Fin 19, ∀ e, e = pins (word i e) ∨
    (site i e ≠ root ∧ (e.2=site i e ∨ dst e=site i e) ∧
     ((par i e).2=site i e ∨ dst (par i e)=site i e) ∧
     word i e=word i (par i e) ∧ ht i (par i e)<ht i e) := by decide +kernel

lemma good (i : Fin 19) : Shade.pair (stars s) root pins (word i) := by
  have bal : balanced (stars s) pins (word i) :=
    ⟨(show ∀ j d, word j (pins d)=d by decide +kernel) i,rows i⟩
  refine ⟨bal,(tied_iff bal).mpr ?_⟩
  intro B he e
  suffices ∀ n, ∀ x, ht i x < n → B x=B (pins (word i x)) from this _ e (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx;omega
  | succ n ih =>
    intro x hx
    rcases chains i x with h|⟨nr,ax,ay,eq,lt⟩
    · exact congrArg B h
    rw [he _ nr _ ((inc _ _).mpr ax) _ ((inc _ _).mpr ay) eq,ih _ (by omega),eq]

lemma inj : Function.Injective word := by
  have sep : ∀ i j : Fin 19, i≠j → ∃ e, word i e ≠ word j e := by decide +kernel
  intro i j h
  by_contra ne
  obtain ⟨e,he⟩ := sep i j ne
  exact he (congrFun h e)


structure Pinned (A : Col) : Prop where
  row : full plain A
  conn : cuts plain A (fun _ _ => False)
  a : A (false,18)=false
  b : A (false,19)=true
  diff : A (false,1) ≠ A (false,3)
  out : ∀ i, A ≠ word i

namespace Pinned
variable {A : Col} (z : Pinned A)
include z

lemma c0 : Ban A (262144,0) := by
  intro h
  exact Bool.false_ne_true (z.a.symm.trans (seen h (false,18) true rfl))
lemma c1 : Ban A (0,524288) := by
  intro h
  exact Bool.false_ne_true ((seen h (false,19) false rfl).symm.trans z.b)
lemma c2 : Ban A (0,10) := by
  intro h
  exact z.diff ((seen h (false,1) false rfl).trans (seen h (false,3) false rfl).symm)
lemma c3 : Ban A (10,0) := by
  intro h
  exact z.diff ((seen h (false,1) true rfl).trans (seen h (false,3) true rfl).symm)
lemma c4 : Ban A (100663297,0) := by
  intro h
  exact three z.row 0 true (false,0) (false,25) (true,0) (by decide)
    (seen h (false,0) true rfl) (seen h (false,25) true rfl) (seen h (true,0) true rfl)
lemma c5 : Ban A (0,100663297) := by
  intro h
  exact three z.row 0 false (false,0) (false,25) (true,0) (by decide)
    (seen h (false,0) false rfl) (seen h (false,25) false rfl) (seen h (true,0) false rfl)
lemma c6 : Ban A (4328521729,0) := by
  intro h
  exact three z.row 0 true (false,0) (false,25) (true,6) (by decide)
    (seen h (false,0) true rfl) (seen h (false,25) true rfl) (seen h (true,6) true rfl)
lemma c7 : Ban A (0,4328521729) := by
  intro h
  exact three z.row 0 false (false,0) (false,25) (true,6) (by decide)
    (seen h (false,0) false rfl) (seen h (false,25) false rfl) (seen h (true,6) false rfl)
lemma c8 : Ban A (4362076161,0) := by
  intro h
  exact three z.row 0 true (false,0) (true,0) (true,6) (by decide)
    (seen h (false,0) true rfl) (seen h (true,0) true rfl) (seen h (true,6) true rfl)
lemma c9 : Ban A (0,4362076161) := by
  intro h
  exact three z.row 0 false (false,0) (true,0) (true,6) (by decide)
    (seen h (false,0) false rfl) (seen h (true,0) false rfl) (seen h (true,6) false rfl)
lemma c10 : Ban A (4395630592,0) := by
  intro h
  exact three z.row 0 true (false,25) (true,0) (true,6) (by decide)
    (seen h (false,25) true rfl) (seen h (true,0) true rfl) (seen h (true,6) true rfl)
lemma c11 : Ban A (0,4395630592) := by
  intro h
  exact three z.row 0 false (false,25) (true,0) (true,6) (by decide)
    (seen h (false,25) false rfl) (seen h (true,0) false rfl) (seen h (true,6) false rfl)
lemma c12 : Ban A (134217731,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,1) true rfl)
lemma c13 : Ban A (0,134217731) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,1) false rfl)
lemma c14 : Ban A (140737488355331,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,21) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,21) true rfl)
lemma c15 : Ban A (0,140737488355331) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,21) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,21) false rfl)
lemma c16 : Ban A (140737622573057,0) := by
  intro h
  exact three z.row 1 true (false,0) (true,1) (true,21) (by decide)
    (seen h (false,0) true rfl) (seen h (true,1) true rfl) (seen h (true,21) true rfl)
lemma c17 : Ban A (0,140737622573057) := by
  intro h
  exact three z.row 1 false (false,0) (true,1) (true,21) (by decide)
    (seen h (false,0) false rfl) (seen h (true,1) false rfl) (seen h (true,21) false rfl)
lemma c18 : Ban A (140737622573058,0) := by
  intro h
  exact three z.row 1 true (false,1) (true,1) (true,21) (by decide)
    (seen h (false,1) true rfl) (seen h (true,1) true rfl) (seen h (true,21) true rfl)
lemma c19 : Ban A (0,140737622573058) := by
  intro h
  exact three z.row 1 false (false,1) (true,1) (true,21) (by decide)
    (seen h (false,1) false rfl) (seen h (true,1) false rfl) (seen h (true,21) false rfl)
lemma c20 : Ban A (268435462,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,2) true rfl)
lemma c21 : Ban A (0,268435462) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,2) false rfl)
lemma c22 : Ban A (17179869190,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,8) true rfl)
lemma c23 : Ban A (0,17179869190) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,8) false rfl)
lemma c24 : Ban A (17448304642,0) := by
  intro h
  exact three z.row 2 true (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c25 : Ban A (0,17448304642) := by
  intro h
  exact three z.row 2 false (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c26 : Ban A (17448304644,0) := by
  intro h
  exact three z.row 2 true (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c27 : Ban A (0,17448304644) := by
  intro h
  exact three z.row 2 false (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c28 : Ban A (536870924,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,3) true rfl)
lemma c29 : Ban A (0,536870924) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,3) false rfl)
lemma c30 : Ban A (34359738380,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,9) true rfl)
lemma c31 : Ban A (0,34359738380) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,9) false rfl)
lemma c32 : Ban A (34896609284,0) := by
  intro h
  exact three z.row 3 true (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c33 : Ban A (0,34896609284) := by
  intro h
  exact three z.row 3 false (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c34 : Ban A (34896609288,0) := by
  intro h
  exact three z.row 3 true (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c35 : Ban A (0,34896609288) := by
  intro h
  exact three z.row 3 false (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c36 : Ban A (268435480,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,2) true rfl)
lemma c37 : Ban A (0,268435480) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,2) false rfl)
lemma c38 : Ban A (1073741848,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,4) true rfl)
lemma c39 : Ban A (0,1073741848) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,4) false rfl)
lemma c40 : Ban A (1342177288,0) := by
  intro h
  exact three z.row 4 true (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c41 : Ban A (0,1342177288) := by
  intro h
  exact three z.row 4 false (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c42 : Ban A (1342177296,0) := by
  intro h
  exact three z.row 4 true (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c43 : Ban A (0,1342177296) := by
  intro h
  exact three z.row 4 false (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c44 : Ban A (2147483696,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,5) true rfl)
lemma c45 : Ban A (0,2147483696) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,5) false rfl)
lemma c46 : Ban A (137438953520,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,11) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,11) true rfl)
lemma c47 : Ban A (0,137438953520) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,11) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,11) false rfl)
lemma c48 : Ban A (139586437136,0) := by
  intro h
  exact three z.row 5 true (false,4) (true,5) (true,11) (by decide)
    (seen h (false,4) true rfl) (seen h (true,5) true rfl) (seen h (true,11) true rfl)
lemma c49 : Ban A (0,139586437136) := by
  intro h
  exact three z.row 5 false (false,4) (true,5) (true,11) (by decide)
    (seen h (false,4) false rfl) (seen h (true,5) false rfl) (seen h (true,11) false rfl)
lemma c50 : Ban A (139586437152,0) := by
  intro h
  exact three z.row 5 true (false,5) (true,5) (true,11) (by decide)
    (seen h (false,5) true rfl) (seen h (true,5) true rfl) (seen h (true,11) true rfl)
lemma c51 : Ban A (0,139586437152) := by
  intro h
  exact three z.row 5 false (false,5) (true,5) (true,11) (by decide)
    (seen h (false,5) false rfl) (seen h (true,5) false rfl) (seen h (true,11) false rfl)
lemma c52 : Ban A (1073741920,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,4) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,4) true rfl)
lemma c53 : Ban A (0,1073741920) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,4) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,4) false rfl)
lemma c54 : Ban A (4294967392,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,6) true rfl)
lemma c55 : Ban A (0,4294967392) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,6) false rfl)
lemma c56 : Ban A (5368709152,0) := by
  intro h
  exact three z.row 6 true (false,5) (true,4) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c57 : Ban A (0,5368709152) := by
  intro h
  exact three z.row 6 false (false,5) (true,4) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c58 : Ban A (5368709184,0) := by
  intro h
  exact three z.row 6 true (false,6) (true,4) (true,6) (by decide)
    (seen h (false,6) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c59 : Ban A (0,5368709184) := by
  intro h
  exact three z.row 6 false (false,6) (true,4) (true,6) (by decide)
    (seen h (false,6) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c60 : Ban A (67109056,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,0) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,0) true rfl)
lemma c61 : Ban A (0,67109056) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,0) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,0) false rfl)
lemma c62 : Ban A (8589934784,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,7) true rfl)
lemma c63 : Ban A (0,8589934784) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,7) false rfl)
lemma c64 : Ban A (8657043520,0) := by
  intro h
  exact three z.row 7 true (false,6) (true,0) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (true,0) true rfl) (seen h (true,7) true rfl)
lemma c65 : Ban A (0,8657043520) := by
  intro h
  exact three z.row 7 false (false,6) (true,0) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (true,0) false rfl) (seen h (true,7) false rfl)
lemma c66 : Ban A (8657043584,0) := by
  intro h
  exact three z.row 7 true (false,7) (true,0) (true,7) (by decide)
    (seen h (false,7) true rfl) (seen h (true,0) true rfl) (seen h (true,7) true rfl)
lemma c67 : Ban A (0,8657043584) := by
  intro h
  exact three z.row 7 false (false,7) (true,0) (true,7) (by decide)
    (seen h (false,7) false rfl) (seen h (true,0) false rfl) (seen h (true,7) false rfl)
lemma c68 : Ban A (2147484032,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,5) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,5) true rfl)
lemma c69 : Ban A (0,2147484032) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,5) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,5) false rfl)
lemma c70 : Ban A (17179869568,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,8) true rfl)
lemma c71 : Ban A (0,17179869568) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,8) false rfl)
lemma c72 : Ban A (19327352960,0) := by
  intro h
  exact three z.row 8 true (false,7) (true,5) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (true,5) true rfl) (seen h (true,8) true rfl)
lemma c73 : Ban A (0,19327352960) := by
  intro h
  exact three z.row 8 false (false,7) (true,5) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (true,5) false rfl) (seen h (true,8) false rfl)
lemma c74 : Ban A (19327353088,0) := by
  intro h
  exact three z.row 8 true (false,8) (true,5) (true,8) (by decide)
    (seen h (false,8) true rfl) (seen h (true,5) true rfl) (seen h (true,8) true rfl)
lemma c75 : Ban A (0,19327353088) := by
  intro h
  exact three z.row 8 false (false,8) (true,5) (true,8) (by decide)
    (seen h (false,8) false rfl) (seen h (true,5) false rfl) (seen h (true,8) false rfl)
lemma c76 : Ban A (8589935360,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,7) true rfl)
lemma c77 : Ban A (0,8589935360) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,7) false rfl)
lemma c78 : Ban A (34359739136,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,9) true rfl)
lemma c79 : Ban A (0,34359739136) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,9) false rfl)
lemma c80 : Ban A (42949673216,0) := by
  intro h
  exact three z.row 9 true (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c81 : Ban A (0,42949673216) := by
  intro h
  exact three z.row 9 false (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c82 : Ban A (42949673472,0) := by
  intro h
  exact three z.row 9 true (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c83 : Ban A (0,42949673472) := by
  intro h
  exact three z.row 9 false (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c84 : Ban A (536872448,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,3) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,3) true rfl)
lemma c85 : Ban A (0,536872448) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,3) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,3) false rfl)
lemma c86 : Ban A (68719478272,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,10) true rfl)
lemma c87 : Ban A (0,68719478272) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,10) false rfl)
lemma c88 : Ban A (69256348160,0) := by
  intro h
  exact three z.row 10 true (false,9) (true,3) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (true,3) true rfl) (seen h (true,10) true rfl)
lemma c89 : Ban A (0,69256348160) := by
  intro h
  exact three z.row 10 false (false,9) (true,3) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (true,3) false rfl) (seen h (true,10) false rfl)
lemma c90 : Ban A (69256348672,0) := by
  intro h
  exact three z.row 10 true (false,10) (true,3) (true,10) (by decide)
    (seen h (false,10) true rfl) (seen h (true,3) true rfl) (seen h (true,10) true rfl)
lemma c91 : Ban A (0,69256348672) := by
  intro h
  exact three z.row 10 false (false,10) (true,3) (true,10) (by decide)
    (seen h (false,10) false rfl) (seen h (true,3) false rfl) (seen h (true,10) false rfl)
lemma c92 : Ban A (137438956544,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,11) true rfl)
lemma c93 : Ban A (0,137438956544) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,11) false rfl)
lemma c94 : Ban A (549755816960,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,13) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,13) true rfl)
lemma c95 : Ban A (0,549755816960) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,13) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,13) false rfl)
lemma c96 : Ban A (687194768384,0) := by
  intro h
  exact three z.row 11 true (false,10) (true,11) (true,13) (by decide)
    (seen h (false,10) true rfl) (seen h (true,11) true rfl) (seen h (true,13) true rfl)
lemma c97 : Ban A (0,687194768384) := by
  intro h
  exact three z.row 11 false (false,10) (true,11) (true,13) (by decide)
    (seen h (false,10) false rfl) (seen h (true,11) false rfl) (seen h (true,13) false rfl)
lemma c98 : Ban A (687194769408,0) := by
  intro h
  exact three z.row 11 true (false,11) (true,11) (true,13) (by decide)
    (seen h (false,11) true rfl) (seen h (true,11) true rfl) (seen h (true,13) true rfl)
lemma c99 : Ban A (0,687194769408) := by
  intro h
  exact three z.row 11 false (false,11) (true,11) (true,13) (by decide)
    (seen h (false,11) false rfl) (seen h (true,11) false rfl) (seen h (true,13) false rfl)
lemma c100 : Ban A (68719482880,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,10) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,10) true rfl)
lemma c101 : Ban A (0,68719482880) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,10) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,10) false rfl)
lemma c102 : Ban A (274877913088,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,12) true rfl)
lemma c103 : Ban A (0,274877913088) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,12) false rfl)
lemma c104 : Ban A (343597385728,0) := by
  intro h
  exact three z.row 12 true (false,11) (true,10) (true,12) (by decide)
    (seen h (false,11) true rfl) (seen h (true,10) true rfl) (seen h (true,12) true rfl)
lemma c105 : Ban A (0,343597385728) := by
  intro h
  exact three z.row 12 false (false,11) (true,10) (true,12) (by decide)
    (seen h (false,11) false rfl) (seen h (true,10) false rfl) (seen h (true,12) false rfl)
lemma c106 : Ban A (343597387776,0) := by
  intro h
  exact three z.row 12 true (false,12) (true,10) (true,12) (by decide)
    (seen h (false,12) true rfl) (seen h (true,10) true rfl) (seen h (true,12) true rfl)
lemma c107 : Ban A (0,343597387776) := by
  intro h
  exact three z.row 12 false (false,12) (true,10) (true,12) (by decide)
    (seen h (false,12) false rfl) (seen h (true,10) false rfl) (seen h (true,12) false rfl)
lemma c108 : Ban A (549755826176,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,13) true rfl)
lemma c109 : Ban A (0,549755826176) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,13) false rfl)
lemma c110 : Ban A (2199023267840,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,15) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,15) true rfl)
lemma c111 : Ban A (0,2199023267840) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,15) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,15) false rfl)
lemma c112 : Ban A (2748779073536,0) := by
  intro h
  exact three z.row 13 true (false,12) (true,13) (true,15) (by decide)
    (seen h (false,12) true rfl) (seen h (true,13) true rfl) (seen h (true,15) true rfl)
lemma c113 : Ban A (0,2748779073536) := by
  intro h
  exact three z.row 13 false (false,12) (true,13) (true,15) (by decide)
    (seen h (false,12) false rfl) (seen h (true,13) false rfl) (seen h (true,15) false rfl)
lemma c114 : Ban A (0,2748779077632) := by
  intro h
  exact three z.row 13 false (false,13) (true,13) (true,15) (by decide)
    (seen h (false,13) false rfl) (seen h (true,13) false rfl) (seen h (true,15) false rfl)
lemma c115 : Ban A (0,274877931520) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,12) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,12) false rfl)
lemma c116 : Ban A (1099511652352,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,14) true rfl)
lemma c117 : Ban A (1374389542912,0) := by
  intro h
  exact three z.row 14 true (false,13) (true,12) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (true,12) true rfl) (seen h (true,14) true rfl)
lemma c118 : Ban A (0,1374389542912) := by
  intro h
  exact three z.row 14 false (false,13) (true,12) (true,14) (by decide)
    (seen h (false,13) false rfl) (seen h (true,12) false rfl) (seen h (true,14) false rfl)
lemma c119 : Ban A (1374389551104,0) := by
  intro h
  exact three z.row 14 true (false,14) (true,12) (true,14) (by decide)
    (seen h (false,14) true rfl) (seen h (true,12) true rfl) (seen h (true,14) true rfl)
lemma c120 : Ban A (0,1374389551104) := by
  intro h
  exact three z.row 14 false (false,14) (true,12) (true,14) (by decide)
    (seen h (false,14) false rfl) (seen h (true,12) false rfl) (seen h (true,14) false rfl)
lemma c121 : Ban A (2199023304704,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,15) true rfl)
lemma c122 : Ban A (0,2199023304704) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,15) false rfl)
lemma c123 : Ban A (2251799813734400,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,25) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,25) true rfl)
lemma c124 : Ban A (0,2251799813734400) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,25) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,25) false rfl)
lemma c125 : Ban A (2253998836957184,0) := by
  intro h
  exact three z.row 15 true (false,14) (true,15) (true,25) (by decide)
    (seen h (false,14) true rfl) (seen h (true,15) true rfl) (seen h (true,25) true rfl)
lemma c126 : Ban A (0,2253998836957184) := by
  intro h
  exact three z.row 15 false (false,14) (true,15) (true,25) (by decide)
    (seen h (false,14) false rfl) (seen h (true,15) false rfl) (seen h (true,25) false rfl)
lemma c127 : Ban A (2253998836973568,0) := by
  intro h
  exact three z.row 15 true (false,15) (true,15) (true,25) (by decide)
    (seen h (false,15) true rfl) (seen h (true,15) true rfl) (seen h (true,25) true rfl)
lemma c128 : Ban A (0,2253998836973568) := by
  intro h
  exact three z.row 15 false (false,15) (true,15) (true,25) (by decide)
    (seen h (false,15) false rfl) (seen h (true,15) false rfl) (seen h (true,25) false rfl)
lemma c129 : Ban A (4398046609408,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,16) true rfl)
lemma c130 : Ban A (0,4398046609408) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,16) false rfl)
lemma c131 : Ban A (35184372187136,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,19) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,19) true rfl)
lemma c132 : Ban A (0,35184372187136) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,19) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,19) false rfl)
lemma c133 : Ban A (39582418632704,0) := by
  intro h
  exact three z.row 16 true (false,15) (true,16) (true,19) (by decide)
    (seen h (false,15) true rfl) (seen h (true,16) true rfl) (seen h (true,19) true rfl)
lemma c134 : Ban A (0,39582418632704) := by
  intro h
  exact three z.row 16 false (false,15) (true,16) (true,19) (by decide)
    (seen h (false,15) false rfl) (seen h (true,16) false rfl) (seen h (true,19) false rfl)
lemma c135 : Ban A (39582418665472,0) := by
  intro h
  exact three z.row 16 true (false,16) (true,16) (true,19) (by decide)
    (seen h (false,16) true rfl) (seen h (true,16) true rfl) (seen h (true,19) true rfl)
lemma c136 : Ban A (0,39582418665472) := by
  intro h
  exact three z.row 16 false (false,16) (true,16) (true,19) (by decide)
    (seen h (false,16) false rfl) (seen h (true,16) false rfl) (seen h (true,19) false rfl)
lemma c137 : Ban A (8796093218816,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,17) true rfl)
lemma c138 : Ban A (0,8796093218816) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,17) false rfl)
lemma c139 : Ban A (281474976907264,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,22) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,22) true rfl)
lemma c140 : Ban A (0,281474976907264) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,22) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,22) false rfl)
lemma c141 : Ban A (290271069798400,0) := by
  intro h
  exact three z.row 17 true (false,16) (true,17) (true,22) (by decide)
    (seen h (false,16) true rfl) (seen h (true,17) true rfl) (seen h (true,22) true rfl)
lemma c142 : Ban A (0,290271069798400) := by
  intro h
  exact three z.row 17 false (false,16) (true,17) (true,22) (by decide)
    (seen h (false,16) false rfl) (seen h (true,17) false rfl) (seen h (true,22) false rfl)
lemma c143 : Ban A (290271069863936,0) := by
  intro h
  exact three z.row 17 true (false,17) (true,17) (true,22) (by decide)
    (seen h (false,17) true rfl) (seen h (true,17) true rfl) (seen h (true,22) true rfl)
lemma c144 : Ban A (0,290271069863936) := by
  intro h
  exact three z.row 17 false (false,17) (true,17) (true,22) (by decide)
    (seen h (false,17) false rfl) (seen h (true,17) false rfl) (seen h (true,22) false rfl)
lemma c145 : Ban A (0,134610944) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,1) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,1) false rfl)
lemma c146 : Ban A (0,17592186437632) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,18) false rfl)
lemma c147 : Ban A (17592320393216,0) := by
  intro h
  exact three z.row 18 true (false,17) (true,1) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (true,1) true rfl) (seen h (true,18) true rfl)
lemma c148 : Ban A (0,17592320524288) := by
  intro h
  exact three z.row 18 false (false,18) (true,1) (true,18) (by decide)
    (seen h (false,18) false rfl) (seen h (true,1) false rfl) (seen h (true,18) false rfl)
lemma c149 : Ban A (0,1161084279193600) := by
  intro h
  exact three z.row 19 false (false,18) (true,19) (true,24) (by decide)
    (seen h (false,18) false rfl) (seen h (true,19) false rfl) (seen h (true,24) false rfl)
lemma c150 : Ban A (1161084279455744,0) := by
  intro h
  exact three z.row 19 true (false,19) (true,19) (true,24) (by decide)
    (seen h (false,19) true rfl) (seen h (true,19) true rfl) (seen h (true,24) true rfl)
lemma c151 : Ban A (4398048083968,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,16) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,16) true rfl)
lemma c152 : Ban A (70368745750528,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,20) true rfl)
lemma c153 : Ban A (74766791213056,0) := by
  intro h
  exact three z.row 20 true (false,19) (true,16) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (true,16) true rfl) (seen h (true,20) true rfl)
lemma c154 : Ban A (0,74766791737344) := by
  intro h
  exact three z.row 20 false (false,20) (true,16) (true,20) (by decide)
    (seen h (false,20) false rfl) (seen h (true,16) false rfl) (seen h (true,20) false rfl)
lemma c155 : Ban A (1099514773504,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,14) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,14) true rfl)
lemma c156 : Ban A (0,1099514773504) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,14) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,14) false rfl)
lemma c157 : Ban A (140737491501056,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,21) true rfl)
lemma c158 : Ban A (0,140737491501056) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,21) false rfl)
lemma c159 : Ban A (141837001031680,0) := by
  intro h
  exact three z.row 21 true (false,20) (true,14) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (true,14) true rfl) (seen h (true,21) true rfl)
lemma c160 : Ban A (0,141837001031680) := by
  intro h
  exact three z.row 21 false (false,20) (true,14) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (true,14) false rfl) (seen h (true,21) false rfl)
lemma c161 : Ban A (141837002080256,0) := by
  intro h
  exact three z.row 21 true (false,21) (true,14) (true,21) (by decide)
    (seen h (false,21) true rfl) (seen h (true,14) true rfl) (seen h (true,21) true rfl)
lemma c162 : Ban A (0,141837002080256) := by
  intro h
  exact three z.row 21 false (false,21) (true,14) (true,21) (by decide)
    (seen h (false,21) false rfl) (seen h (true,14) false rfl) (seen h (true,21) false rfl)
lemma c163 : Ban A (70368750469120,0) := by
  intro h
  exact three z.row 22 true (false,21) (false,22) (true,20) (by decide)
    (seen h (false,21) true rfl) (seen h (false,22) true rfl) (seen h (true,20) true rfl)
lemma c164 : Ban A (0,70368750469120) := by
  intro h
  exact three z.row 22 false (false,21) (false,22) (true,20) (by decide)
    (seen h (false,21) false rfl) (seen h (false,22) false rfl) (seen h (true,20) false rfl)
lemma c165 : Ban A (281474983002112,0) := by
  intro h
  exact three z.row 22 true (false,21) (false,22) (true,22) (by decide)
    (seen h (false,21) true rfl) (seen h (false,22) true rfl) (seen h (true,22) true rfl)
lemma c166 : Ban A (0,281474983002112) := by
  intro h
  exact three z.row 22 false (false,21) (false,22) (true,22) (by decide)
    (seen h (false,21) false rfl) (seen h (false,22) false rfl) (seen h (true,22) false rfl)
lemma c167 : Ban A (351843722985472,0) := by
  intro h
  exact three z.row 22 true (false,21) (true,20) (true,22) (by decide)
    (seen h (false,21) true rfl) (seen h (true,20) true rfl) (seen h (true,22) true rfl)
lemma c168 : Ban A (0,351843722985472) := by
  intro h
  exact three z.row 22 false (false,21) (true,20) (true,22) (by decide)
    (seen h (false,21) false rfl) (seen h (true,20) false rfl) (seen h (true,22) false rfl)
lemma c169 : Ban A (351843725082624,0) := by
  intro h
  exact three z.row 22 true (false,22) (true,20) (true,22) (by decide)
    (seen h (false,22) true rfl) (seen h (true,20) true rfl) (seen h (true,22) true rfl)
lemma c170 : Ban A (0,351843725082624) := by
  intro h
  exact three z.row 22 false (false,22) (true,20) (true,22) (by decide)
    (seen h (false,22) false rfl) (seen h (true,20) false rfl) (seen h (true,22) false rfl)
lemma c171 : Ban A (8796105605120,0) := by
  intro h
  exact three z.row 23 true (false,22) (false,23) (true,17) (by decide)
    (seen h (false,22) true rfl) (seen h (false,23) true rfl) (seen h (true,17) true rfl)
lemma c172 : Ban A (0,8796105605120) := by
  intro h
  exact three z.row 23 false (false,22) (false,23) (true,17) (by decide)
    (seen h (false,22) false rfl) (seen h (false,23) false rfl) (seen h (true,17) false rfl)
lemma c173 : Ban A (562949966004224,0) := by
  intro h
  exact three z.row 23 true (false,22) (false,23) (true,23) (by decide)
    (seen h (false,22) true rfl) (seen h (false,23) true rfl) (seen h (true,23) true rfl)
lemma c174 : Ban A (0,562949966004224) := by
  intro h
  exact three z.row 23 false (false,22) (false,23) (true,23) (by decide)
    (seen h (false,22) false rfl) (seen h (false,23) false rfl) (seen h (true,23) false rfl)
lemma c175 : Ban A (571746050637824,0) := by
  intro h
  exact three z.row 23 true (false,22) (true,17) (true,23) (by decide)
    (seen h (false,22) true rfl) (seen h (true,17) true rfl) (seen h (true,23) true rfl)
lemma c176 : Ban A (0,571746050637824) := by
  intro h
  exact three z.row 23 false (false,22) (true,17) (true,23) (by decide)
    (seen h (false,22) false rfl) (seen h (true,17) false rfl) (seen h (true,23) false rfl)
lemma c177 : Ban A (571746054832128,0) := by
  intro h
  exact three z.row 23 true (false,23) (true,17) (true,23) (by decide)
    (seen h (false,23) true rfl) (seen h (true,17) true rfl) (seen h (true,23) true rfl)
lemma c178 : Ban A (0,571746054832128) := by
  intro h
  exact three z.row 23 false (false,23) (true,17) (true,23) (by decide)
    (seen h (false,23) false rfl) (seen h (true,17) false rfl) (seen h (true,23) false rfl)
lemma c179 : Ban A (17592211210240,0) := by
  intro h
  exact three z.row 24 true (false,23) (false,24) (true,18) (by decide)
    (seen h (false,23) true rfl) (seen h (false,24) true rfl) (seen h (true,18) true rfl)
lemma c180 : Ban A (0,17592211210240) := by
  intro h
  exact three z.row 24 false (false,23) (false,24) (true,18) (by decide)
    (seen h (false,23) false rfl) (seen h (false,24) false rfl) (seen h (true,18) false rfl)
lemma c181 : Ban A (1125899932008448,0) := by
  intro h
  exact three z.row 24 true (false,23) (false,24) (true,24) (by decide)
    (seen h (false,23) true rfl) (seen h (false,24) true rfl) (seen h (true,24) true rfl)
lemma c182 : Ban A (0,1125899932008448) := by
  intro h
  exact three z.row 24 false (false,23) (false,24) (true,24) (by decide)
    (seen h (false,23) false rfl) (seen h (false,24) false rfl) (seen h (true,24) false rfl)
lemma c183 : Ban A (1143492101275648,0) := by
  intro h
  exact three z.row 24 true (false,23) (true,18) (true,24) (by decide)
    (seen h (false,23) true rfl) (seen h (true,18) true rfl) (seen h (true,24) true rfl)
lemma c184 : Ban A (0,1143492101275648) := by
  intro h
  exact three z.row 24 false (false,23) (true,18) (true,24) (by decide)
    (seen h (false,23) false rfl) (seen h (true,18) false rfl) (seen h (true,24) false rfl)
lemma c185 : Ban A (1143492109664256,0) := by
  intro h
  exact three z.row 24 true (false,24) (true,18) (true,24) (by decide)
    (seen h (false,24) true rfl) (seen h (true,18) true rfl) (seen h (true,24) true rfl)
lemma c186 : Ban A (0,1143492109664256) := by
  intro h
  exact three z.row 24 false (false,24) (true,18) (true,24) (by decide)
    (seen h (false,24) false rfl) (seen h (true,18) false rfl) (seen h (true,24) false rfl)
lemma c187 : Ban A (562950003752960,0) := by
  intro h
  exact three z.row 25 true (false,24) (false,25) (true,23) (by decide)
    (seen h (false,24) true rfl) (seen h (false,25) true rfl) (seen h (true,23) true rfl)
lemma c188 : Ban A (0,562950003752960) := by
  intro h
  exact three z.row 25 false (false,24) (false,25) (true,23) (by decide)
    (seen h (false,24) false rfl) (seen h (false,25) false rfl) (seen h (true,23) false rfl)
lemma c189 : Ban A (2251799864016896,0) := by
  intro h
  exact three z.row 25 true (false,24) (false,25) (true,25) (by decide)
    (seen h (false,24) true rfl) (seen h (false,25) true rfl) (seen h (true,25) true rfl)
lemma c190 : Ban A (0,2251799864016896) := by
  intro h
  exact three z.row 25 false (false,24) (false,25) (true,25) (by decide)
    (seen h (false,24) false rfl) (seen h (false,25) false rfl) (seen h (true,25) false rfl)
lemma c191 : Ban A (2814749783883776,0) := by
  intro h
  exact three z.row 25 true (false,24) (true,23) (true,25) (by decide)
    (seen h (false,24) true rfl) (seen h (true,23) true rfl) (seen h (true,25) true rfl)
lemma c192 : Ban A (0,2814749783883776) := by
  intro h
  exact three z.row 25 false (false,24) (true,23) (true,25) (by decide)
    (seen h (false,24) false rfl) (seen h (true,23) false rfl) (seen h (true,25) false rfl)
lemma c193 : Ban A (2814749800660992,0) := by
  intro h
  exact three z.row 25 true (false,25) (true,23) (true,25) (by decide)
    (seen h (false,25) true rfl) (seen h (true,23) true rfl) (seen h (true,25) true rfl)
lemma c194 : Ban A (0,2814749800660992) := by
  intro h
  exact three z.row 25 false (false,25) (true,23) (true,25) (by decide)
    (seen h (false,25) false rfl) (seen h (true,23) false rfl) (seen h (true,25) false rfl)
lemma c195 : Ban A (53150220306,0) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) false
    id (by decide +kernel)
lemma c196 : Ban A (0,53150220306) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) true
    id (by decide +kernel)
lemma c197 : Ban A (144149839944,0) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) false
    id (by decide +kernel)
lemma c198 : Ban A (0,144149839944) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) true
    id (by decide +kernel)
lemma c199 : Ban A (9697231009,0) := by
  intro h
  exact shut h z.conn 193 0 1 (by decide) false
    id (by decide +kernel)
lemma c200 : Ban A (0,9697231009) := by
  intro h
  exact shut h z.conn 193 0 1 (by decide) true
    id (by decide +kernel)
lemma c201 : Ban A (53754200640,0) := by
  intro h
  exact shut h z.conn 896 7 0 (by decide) false
    id (by decide +kernel)
lemma c202 : Ban A (0,53754200640) := by
  intro h
  exact shut h z.conn 896 7 0 (by decide) true
    id (by decide +kernel)
lemma c203 : Ban A (77309412620,0) := by
  intro h
  exact shut h z.conn 1544 3 0 (by decide) false
    id (by decide +kernel)
lemma c204 : Ban A (0,77309412620) := by
  intro h
  exact shut h z.conn 1544 3 0 (by decide) true
    id (by decide +kernel)
lemma c205 : Ban A (0,1196268652429312) := by
  intro h
  exact shut h z.conn 1638400 16 0 (by decide) true
    id (by decide +kernel)
lemma c206 : Ban A (427710027923456,0) := by
  intro h
  exact shut h z.conn 7340032 20 0 (by decide) false
    id (by decide +kernel)
lemma c207 : Ban A (633318708281344,0) := by
  intro h
  exact shut h z.conn 12713984 17 0 (by decide) false
    id (by decide +kernel)
lemma c208 : Ban A (0,633318708281344) := by
  intro h
  exact shut h z.conn 12713984 17 0 (by decide) true
    id (by decide +kernel)
lemma c209 : Ban A (35184532127744,0) := by
  intro h
  exact shut h z.conn 17563648 18 0 (by decide) false
    id (by decide +kernel)
lemma c210 : Ban A (3404088037343232,0) := by
  intro h
  exact shut h z.conn 58720256 23 0 (by decide) false
    id (by decide +kernel)
lemma c211 : Ban A (3504693330944,0) := by
  intro h
  exact shut h z.conn 30720 11 0 (by decide) false
    id (by decide +kernel)
lemma c212 : Ban A (1438161343905792,0) := by
  intro h
  exact shut h z.conn 983040 16 0 (by decide) false
    id (by decide +kernel)
lemma c213 : Ban A (43980473139200,0) := by
  intro h
  exact shut h z.conn 5439488 16 0 (by decide) false
    id (by decide +kernel)
lemma c214 : Ban A (140754903105660,0) := by
  intro h
  exact shut h z.conn 87 0 3 (by decide) false
    id (by decide +kernel)
lemma c215 : Ban A (173409304994,0) := by
  intro h
  exact shut h z.conn 316 2 0 (by decide) false
    id (by decide +kernel)
lemma c216 : Ban A (0,173409304994) := by
  intro h
  exact shut h z.conn 316 2 0 (by decide) true
    id (by decide +kernel)
lemma c217 : Ban A (0,167839269128) := by
  intro h
  exact shut h z.conn 496 4 0 (by decide) true
    id (by decide +kernel)
lemma c218 : Ban A (12348031634,0) := by
  intro h
  exact shut h z.conn 796 2 0 (by decide) false
    id (by decide +kernel)
lemma c219 : Ban A (0,12348031634) := by
  intro h
  exact shut h z.conn 796 2 0 (by decide) true
    id (by decide +kernel)
lemma c220 : Ban A (3436510724608,0) := by
  intro h
  exact shut h z.conn 31744 10 0 (by decide) false
    id (by decide +kernel)
lemma c221 : Ban A (0,1134696007630848) := by
  intro h
  exact shut h z.conn 5963776 16 0 (by decide) true
    id (by decide +kernel)
lemma c222 : Ban A (0,97856540442627) := by
  intro h
  exact shut h z.conn 6684674 1 0 (by decide) true
    id (by decide +kernel)
lemma c223 : Ban A (185817469976576,0) := by
  intro h
  exact shut h z.conn 7536640 16 0 (by decide) false
    id (by decide +kernel)
lemma c224 : Ban A (598134337732608,0) := by
  intro h
  exact shut h z.conn 13828096 16 0 (by decide) false
    id (by decide +kernel)
lemma c225 : Ban A (0,323256481628160) := by
  intro h
  exact shut h z.conn 42172416 15 0 (by decide) true
    id (by decide +kernel)
lemma c226 : Ban A (0,3659174869532672) := by
  intro h
  exact shut h z.conn 59113472 17 0 (by decide) true
    id (by decide +kernel)
lemma c227 : Ban A (140763425931452,0) := by
  intro h
  exact shut h z.conn 215 0 3 (by decide) false
    id (by decide +kernel)
lemma c228 : Ban A (176630530498,0) := by
  intro h
  exact shut h z.conn 380 2 0 (by decide) false
    id (by decide +kernel)
lemma c229 : Ban A (0,176630530498) := by
  intro h
  exact shut h z.conn 380 2 0 (by decide) true
    id (by decide +kernel)
lemma c230 : Ban A (163510747401,0) := by
  intro h
  exact shut h z.conn 497 0 1 (by decide) false
    id (by decide +kernel)
lemma c231 : Ban A (0,163510747401) := by
  intro h
  exact shut h z.conn 497 0 1 (by decide) true
    id (by decide +kernel)
lemma c232 : Ban A (3825205842,0) := by
  intro h
  exact shut h z.conn 924 2 0 (by decide) false
    id (by decide +kernel)
lemma c233 : Ban A (0,3825205842) := by
  intro h
  exact shut h z.conn 924 2 0 (by decide) true
    id (by decide +kernel)
lemma c234 : Ban A (0,193609073160) := by
  intro h
  exact shut h z.conn 1008 4 0 (by decide) true
    id (by decide +kernel)
lemma c235 : Ban A (80530637970,0) := by
  intro h
  exact shut h z.conn 1820 2 0 (by decide) false
    id (by decide +kernel)
lemma c236 : Ban A (0,80530637970) := by
  intro h
  exact shut h z.conn 1820 2 0 (by decide) true
    id (by decide +kernel)
lemma c237 : Ban A (0,644245096636) := by
  intro h
  exact shut h z.conn 3880 3 0 (by decide) true
    id (by decide +kernel)
lemma c238 : Ban A (2253037301170688,0) := by
  intro h
  exact shut h z.conn 64512 10 0 (by decide) false
    id (by decide +kernel)
lemma c239 : Ban A (0,1276533004468224) := by
  intro h
  exact shut h z.conn 8060928 16 0 (by decide) true
    id (by decide +kernel)
lemma c240 : Ban A (0,1688849872224256) := by
  intro h
  exact shut h z.conn 14352384 16 0 (by decide) true
    id (by decide +kernel)
lemma c241 : Ban A (739971334569984,0) := by
  intro h
  exact shut h z.conn 15925248 16 0 (by decide) false
    id (by decide +kernel)
lemma c242 : Ban A (0,360639974375424) := by
  intro h
  exact shut h z.conn 18808832 16 0 (by decide) true
    id (by decide +kernel)
lemma c243 : Ban A (668503223369728,0) := by
  intro h
  exact shut h z.conn 30277632 17 0 (by decide) false
    id (by decide +kernel)
lemma c244 : Ban A (0,653109950234624) := by
  intro h
  exact shut h z.conn 52002816 15 0 (by decide) true
    id (by decide +kernel)
lemma c245 : Ban A (2568459335041024,0) := by
  intro h
  exact shut h z.conn 59637760 17 0 (by decide) false
    id (by decide +kernel)
lemma c246 : Ban A (0,3448068634902528) := by
  intro h
  exact shut h z.conn 63307776 17 0 (by decide) true
    id (by decide +kernel)
lemma c247 : Ban A (140744903885384,0) := by
  intro h
  exact shut h z.conn 911 0 4 (by decide) false
    id (by decide +kernel)
lemma c248 : Ban A (189280551433,0) := by
  intro h
  exact shut h z.conn 1009 0 1 (by decide) false
    id (by decide +kernel)
lemma c249 : Ban A (0,189280551433) := by
  intro h
  exact shut h z.conn 1009 0 1 (by decide) true
    id (by decide +kernel)
lemma c250 : Ban A (72007812178,0) := by
  intro h
  exact shut h z.conn 1948 2 0 (by decide) false
    id (by decide +kernel)
lemma c251 : Ban A (0,72007812178) := by
  intro h
  exact shut h z.conn 1948 2 0 (by decide) true
    id (by decide +kernel)
lemma c252 : Ban A (0,635722270844) := by
  intro h
  exact shut h z.conn 4008 3 0 (by decide) true
    id (by decide +kernel)
lemma c253 : Ban A (0,850403528892) := by
  intro h
  exact shut h z.conn 7976 3 0 (by decide) true
    id (by decide +kernel)
lemma c254 : Ban A (0,1830686869061632) := by
  intro h
  exact shut h z.conn 16449536 16 0 (by decide) true
    id (by decide +kernel)
lemma c255 : Ban A (2357353100410880,0) := by
  intro h
  exact shut h z.conn 63832064 17 0 (by decide) false
    id (by decide +kernel)
lemma c256 : Ban A (142337901058,0) := by
  intro h
  exact shut h z.conn 1020 2 0 (by decide) false
    id (by decide +kernel)
lemma c257 : Ban A (0,142337901058) := by
  intro h
  exact shut h z.conn 1020 2 0 (by decide) true
    id (by decide +kernel)
lemma c258 : Ban A (0,841880703100) := by
  intro h
  exact shut h z.conn 8104 3 0 (by decide) true
    id (by decide +kernel)
lemma c259 : Ban A (0,2499670974652) := by
  intro h
  exact shut h z.conn 16168 3 0 (by decide) true
    id (by decide +kernel)
lemma c260 : Ban A (562950107594752,0) := by
  intro h
  exact shut h z.conn 31391744 16 0 (by decide) false
    id (by decide +kernel)
lemma c261 : Ban A (0,562950107594752) := by
  intro h
  exact shut h z.conn 31391744 16 0 (by decide) true
    id (by decide +kernel)
lemma c262 : Ban A (138009379331,0) := by
  intro h
  exact shut h z.conn 1021 0 1 (by decide) false
    id (by decide +kernel)
lemma c263 : Ban A (0,138009379331) := by
  intro h
  exact shut h z.conn 1021 0 1 (by decide) true
    id (by decide +kernel)
lemma c264 : Ban A (210520507394,0) := by
  intro h
  exact shut h z.conn 2044 2 0 (by decide) false
    id (by decide +kernel)
lemma c265 : Ban A (0,210520507394) := by
  intro h
  exact shut h z.conn 2044 2 0 (by decide) true
    id (by decide +kernel)
lemma c266 : Ban A (0,2491148148860) := by
  intro h
  exact shut h z.conn 16296 3 0 (by decide) true
    id (by decide +kernel)
lemma c267 : Ban A (3324304703676,0) := by
  intro h
  exact shut h z.conn 32552 3 0 (by decide) false
    id (by decide +kernel)
lemma c268 : Ban A (0,3324304703676) := by
  intro h
  exact shut h z.conn 32552 3 0 (by decide) true
    id (by decide +kernel)
lemma c269 : Ban A (704787104432128,0) := by
  intro h
  exact shut h z.conn 33488896 16 0 (by decide) false
    id (by decide +kernel)
lemma c270 : Ban A (0,704787104432128) := by
  intro h
  exact shut h z.conn 33488896 16 0 (by decide) true
    id (by decide +kernel)
lemma c271 : Ban A (206191985667,0) := by
  intro h
  exact shut h z.conn 2045 0 1 (by decide) false
    id (by decide +kernel)
lemma c272 : Ban A (0,206191985667) := by
  intro h
  exact shut h z.conn 2045 0 1 (by decide) true
    id (by decide +kernel)
lemma c273 : Ban A (622837368834,0) := by
  intro h
  exact shut h z.conn 4092 2 0 (by decide) false
    id (by decide +kernel)
lemma c274 : Ban A (0,622837368834) := by
  intro h
  exact shut h z.conn 4092 2 0 (by decide) true
    id (by decide +kernel)
lemma c275 : Ban A (3315781877884,0) := by
  intro h
  exact shut h z.conn 32680 3 0 (by decide) false
    id (by decide +kernel)
lemma c276 : Ban A (0,3315781877884) := by
  intro h
  exact shut h z.conn 32680 3 0 (by decide) true
    id (by decide +kernel)
lemma c277 : Ban A (2252925095149756,0) := by
  intro h
  exact shut h z.conn 65320 3 0 (by decide) false
    id (by decide +kernel)
lemma c278 : Ban A (0,564049481859075) := by
  intro h
  exact shut h z.conn 33488898 1 0 (by decide) true
    id (by decide +kernel)
lemma c279 : Ban A (2199194189824,0) := by
  intro h
  exact shut h z.conn 64978944 15 0 (by decide) false
    id (by decide +kernel)
lemma c280 : Ban A (0,2199194189824) := by
  intro h
  exact shut h z.conn 64978944 15 0 (by decide) true
    id (by decide +kernel)
lemma c281 : Ban A (2393636981473280,0) := by
  intro h
  exact shut h z.conn 67043328 16 0 (by decide) false
    id (by decide +kernel)
lemma c282 : Ban A (0,2393636981473280) := by
  intro h
  exact shut h z.conn 67043328 16 0 (by decide) true
    id (by decide +kernel)
lemma c283 : Ban A (618508847107,0) := by
  intro h
  exact shut h z.conn 4093 0 1 (by decide) false
    id (by decide +kernel)
lemma c284 : Ban A (828995801090,0) := by
  intro h
  exact shut h z.conn 8188 2 0 (by decide) false
    id (by decide +kernel)
lemma c285 : Ban A (0,828995801090) := by
  intro h
  exact shut h z.conn 8188 2 0 (by decide) true
    id (by decide +kernel)
lemma c286 : Ban A (2252916572323964,0) := by
  intro h
  exact shut h z.conn 65448 3 0 (by decide) false
    id (by decide +kernel)
lemma c287 : Ban A (2252899358900227,0) := by
  intro h
  exact shut h z.conn 67043330 1 0 (by decide) false
    id (by decide +kernel)
lemma c288 : Ban A (0,2252899358900227) := by
  intro h
  exact shut h z.conn 67043330 1 0 (by decide) true
    id (by decide +kernel)
lemma c289 : Ban A (144036191027200,0) := by
  intro h
  exact shut h z.conn 67076096 15 0 (by decide) false
    id (by decide +kernel)
lemma c290 : Ban A (0,144036191027200) := by
  intro h
  exact shut h z.conn 67076096 15 0 (by decide) true
    id (by decide +kernel)
lemma c291 : Ban A (824667279363,0) := by
  intro h
  exact shut h z.conn 8189 0 1 (by decide) false
    id (by decide +kernel)
lemma c292 : Ban A (2478263246850,0) := by
  intro h
  exact shut h z.conn 16380 2 0 (by decide) false
    id (by decide +kernel)
lemma c293 : Ban A (0,2478263246850) := by
  intro h
  exact shut h z.conn 16380 2 0 (by decide) true
    id (by decide +kernel)
lemma c294 : Ban A (2252903687421954,0) := by
  intro h
  exact shut h z.conn 67043331 0 2 (by decide) false
    id (by decide +kernel)
lemma c295 : Ban A (0,3298568454147) := by
  intro h
  exact shut h z.conn 67076098 1 0 (by decide) true
    id (by decide +kernel)
lemma c296 : Ban A (2473934725123,0) := by
  intro h
  exact shut h z.conn 16381 0 1 (by decide) false
    id (by decide +kernel)
lemma c297 : Ban A (3302896975874,0) := by
  intro h
  exact shut h z.conn 32764 2 0 (by decide) false
    id (by decide +kernel)
lemma c298 : Ban A (0,3302896975874) := by
  intro h
  exact shut h z.conn 32764 2 0 (by decide) true
    id (by decide +kernel)
lemma c299 : Ban A (1921928915550338,2581670711820157) := by
  intro h
  exact missing h (word 0) (z.out 0) (by decide +kernel)
lemma c300 : Ban A (1789987652206722,2713611975163773) := by
  intro h
  exact missing h (word 1) (z.out 1) (by decide +kernel)
lemma c301 : Ban A (1992297794863234,2511301832507261) := by
  intro h
  exact missing h (word 2) (z.out 2) (by decide +kernel)
lemma c302 : Ban A (1143452555969101,3360147071401394) := by
  intro h
  exact missing h (word 3) (z.out 3) (by decide +kernel)
lemma c303 : Ban A (1979103660638338,2524495966732157) := by
  intro h
  exact missing h (word 4) (z.out 4) (by decide +kernel)
lemma c304 : Ban A (1143474836111490,3360124791259005) := by
  intro h
  exact missing h (word 5) (z.out 5) (by decide +kernel)
lemma c305 : Ban A (3386478548418690,1117121078951805) := by
  intro h
  exact missing h (word 6) (z.out 6) (by decide +kernel)
lemma c306 : Ban A (3386465730625858,1117133896744637) := by
  intro h
  exact missing h (word 7) (z.out 7) (by decide +kernel)
lemma c307 : Ban A (3386456268276301,1117143359094194) := by
  intro h
  exact missing h (word 8) (z.out 8) (by decide +kernel)
lemma c308 : Ban A (1921906635407949,2581692991962546) := by
  intro h
  exact missing h (word 9) (z.out 9) (by decide +kernel)
lemma c309 : Ban A (1789965372064333,2713634255306162) := by
  intro h
  exact missing h (word 10) (z.out 10) (by decide +kernel)
lemma c310 : Ban A (1979090842845506,2524508784524989) := by
  intro h
  exact missing h (word 11) (z.out 11) (by decide +kernel)
lemma c311 : Ban A (1979081380495949,2524518246874546) := by
  intro h
  exact missing h (word 12) (z.out 12) (by decide +kernel)
lemma c312 : Ban A (1992275514720845,2511324112649650) := by
  intro h
  exact missing h (word 13) (z.out 13) (by decide +kernel)
lemma c313 : Ban A (1921916097757506,2581683529612989) := by
  intro h
  exact missing h (word 14) (z.out 14) (by decide +kernel)
lemma c314 : Ban A (1789974834413890,2713624792956605) := by
  intro h
  exact missing h (word 15) (z.out 15) (by decide +kernel)
lemma c315 : Ban A (1992284977070402,2511314650300093) := by
  intro h
  exact missing h (word 16) (z.out 16) (by decide +kernel)
lemma c316 : Ban A (1706477253033459,2797122374337036) := by
  intro h
  exact missing h (word 17) (z.out 17) (by decide +kernel)
lemma c317 : Ban A (1143462018318658,3360137609051837) := by
  intro h
  exact missing h (word 18) (z.out 18) (by decide +kernel)
lemma c318 : Ban A (16777216,1143492092887040) := (r 18 (c0 z) (r 17 (r 19 (r 23 (r 27 (r 45 (c209 z) (c149 z)) (c148 z)) (c184 z)) (c1 z)) (c146 z)))
lemma c319 : Ban A (0,52076478464) := (r 3 (r 1 (c3 z) (r 28 (r 4 (c36 z) (r 30 (c40 z) (c196 z))) (c25 z))) (c35 z))
lemma c320 : Ban A (536870920,17179869184) := (r 1 (c3 z) (r 2 (c28 z) (c23 z)))
lemma c321 : Ban A (0,189045670400) := (r 29 (r 3 (c320 z) (r 1 (r 2 (r 28 (c20 z) (r 30 (r 32 (r 6 (c58 z) (r 7 (r 8 (r 31 (c68 z) (c202 z)) (c79 z)) (c61 z))) (c234 z)) (c41 z))) (c31 z)) (c2 z))) (c319 z))
lemma c322 : Ban A (33555456,188978561024) := (r 29 (r 3 (c320 z) (r 1 (r 2 (r 28 (c20 z) (r 4 (r 9 (c84 z) (r 26 (r 33 (r 7 (c66 z) (r 31 (r 5 (c44 z) (r 6 (c64 z) (r 32 (c10 z) (c55 z)))) (c73 z))) (c83 z)) (c321 z))) (c37 z))) (c31 z)) (c2 z))) (c319 z))
lemma c323 : Ban A (17179869184,34359738376) := (r 1 (r 2 (c22 z) (c31 z)) (c2 z))
lemma c324 : Ban A (17179869952,67108864) := (r 7 (c70 z) (r 33 (c76 z) (c67 z)))
lemma c325 : Ban A (2147483672,4294967296) := (r 5 (c44 z) (r 30 (c38 z) (c57 z)))
lemma c326 : Ban A (1107296288,17179869952) := (r 7 (r 33 (r 0 (c199 z) (r 32 (c56 z) (r 26 (c66 z) (c9 z)))) (c77 z)) (c71 z))
lemma c327 : Ban A (36540777472,137438953496) := (r 5 (r 30 (r 6 (c52 z) (r 1 (r 28 (r 34 (c24 z) (r 2 (c20 z) (r 29 (r 9 (c84 z) (r 8 (r 7 (c68 z) (r 33 (c80 z) (c63 z))) (c326 z))) (c29 z)))) (c37 z)) (c2 z))) (c39 z)) (c47 z))
lemma c328 : Ban A (36540776720,68719476736) := (r 5 (c44 z) (r 9 (c78 z) (r 29 (r 2 (c32 z) (r 34 (c74 z) (r 28 (r 30 (c42 z) (r 7 (c68 z) (r 33 (c80 z) (r 26 (r 32 (c10 z) (c57 z)) (c67 z))))) (c27 z)))) (c89 z))))
lemma c329 : Ban A (100663424,32) := (r 32 (c10 z) (r 6 (c60 z) (c55 z)))
lemma c330 : Ban A (16,158980899112) := (r 30 (r 28 (c42 z) (r 6 (r 7 (r 33 (c62 z) (c217 z)) (c71 z)) (c55 z))) (c57 z))
lemma c331 : Ban A (4294968320,8657043720) := (r 1 (r 9 (r 29 (c84 z) (r 2 (r 28 (c20 z) (r 6 (r 30 (c58 z) (c41 z)) (c65 z))) (c29 z))) (c77 z)) (c2 z))
lemma c332 : Ban A (34393293840,223338299688) := (r 7 (r 26 (c329 z) (r 32 (r 33 (r 9 (c82 z) (r 29 (r 2 (c32 z) (r 28 (r 6 (c62 z) (r 30 (c42 z) (c53 z))) (c27 z))) (c89 z))) (c331 z)) (c330 z))) (c71 z))
lemma c333 : Ban A (51539607568,8) := (r 1 (r 2 (c22 z) (r 29 (r 28 (c24 z) (r 30 (c195 z) (c41 z))) (c29 z))) (c2 z))
lemma c334 : Ban A (32,8657043457) := (r 32 (r 6 (c54 z) (c65 z)) (c9 z))
lemma c335 : Ban A (33554480,26843545601) := (r 26 (r 32 (c10 z) (r 6 (r 31 (c44 z) (r 7 (c60 z) (c73 z))) (c59 z))) (c334 z))
lemma c336 : Ban A (34930163986,18253611009) := (r 33 (c80 z) (r 5 (c335 z) (r 32 (r 26 (c10 z) (r 7 (r 31 (c68 z) (r 6 (r 37 (c228 z) (c51 z)) (c53 z))) (c67 z))) (c57 z))))
lemma c337 : Ban A (140737521909760,1073741832) := (r 1 (r 28 (r 2 (c20 z) (r 29 (r 35 (r 0 (c14 z) (r 34 (c24 z) (r 4 (r 8 (c336 z) (r 31 (r 5 (c44 z) (r 6 (r 7 (r 33 (c62 z) (r 9 (r 10 (c84 z) (r 36 (c88 z) (c204 z))) (c77 z))) (c71 z)) (c53 z))) (c75 z))) (c39 z)))) (c31 z)) (c29 z))) (c41 z)) (c2 z))
lemma c338 : Ban A (8,17179869184) := (r 1 (c3 z) (r 28 (r 4 (c36 z) (r 2 (r 29 (c28 z) (r 30 (c40 z) (r 35 (c30 z) (c196 z)))) (c23 z))) (c25 z)))
lemma c339 : Ban A (34393292809,8589934592) := (r 1 (c3 z) (r 2 (c30 z) (r 28 (r 4 (c36 z) (r 26 (c4 z) (r 7 (r 34 (r 31 (c72 z) (r 8 (c70 z) (r 9 (r 37 (c248 z) (c49 z)) (c77 z)))) (c338 z)) (c67 z)))) (c21 z))))
lemma c340 : Ban A (34393292905,0) := (r 33 (r 7 (c62 z) (r 8 (c80 z) (r 1 (c3 z) (r 9 (c82 z) (r 26 (c4 z) (r 29 (c34 z) (r 32 (c6 z) (r 37 (r 31 (c50 z) (c69 z)) (c257 z))))))))) (c339 z))
lemma c341 : Ban A (19327352832,39795556354) := (r 8 (c74 z) (r 9 (r 3 (r 4 (c325 z) (r 28 (r 2 (c26 z) (r 29 (r 10 (c84 z) (r 36 (c88 z) (r 5 (r 37 (c50 z) (c265 z)) (c57 z)))) (c33 z))) (c43 z))) (c2 z)) (c79 z)))
lemma c342 : Ban A (64,36507222272) := (r 7 (r 33 (c62 z) (c81 z)) (c69 z))
lemma c343 : Ban A (301990153,2147483648) := (r 34 (r 7 (c70 z) (r 26 (c4 z) (r 4 (c36 z) (r 37 (r 33 (c230 z) (c67 z)) (c49 z))))) (c338 z))
lemma c344 : Ban A (140737521909760,1207959552) := (r 3 (r 1 (c3 z) (r 0 (r 32 (c6 z) (r 6 (r 26 (c4 z) (r 5 (r 35 (c340 z) (r 34 (r 31 (c341 z) (r 8 (r 28 (c343 z) (r 2 (r 29 (c28 z) (r 4 (r 37 (c46 z) (r 9 (c324 z) (c257 z))) (c43 z))) (c21 z))) (c342 z))) (c338 z))) (c57 z))) (c59 z))) (c13 z))) (c337 z))
lemma c345 : Ban A (18287165696,36641439744) := (r 3 (r 1 (c3 z) (r 0 (r 4 (c38 z) (r 5 (r 6 (c52 z) (r 7 (c70 z) (r 26 (c4 z) (c61 z)))) (c45 z))) (c13 z))) (c323 z))
lemma c346 : Ban A (1073742080,53754200065) := (r 32 (r 6 (c58 z) (r 33 (r 9 (c76 z) (c202 z)) (c65 z))) (c9 z))
lemma c347 : Ban A (140737521910016,36641439744) := (r 30 (r 34 (c345 z) (r 29 (r 3 (c320 z) (r 1 (r 2 (r 28 (c20 z) (r 4 (r 0 (c14 z) (r 26 (r 7 (r 5 (r 6 (c60 z) (r 32 (c10 z) (r 37 (c46 z) (c198 z)))) (c329 z)) (c73 z)) (c346 z))) (c37 z))) (c31 z)) (c2 z))) (c319 z))) (c344 z))
lemma c348 : Ban A (1073741872,6442451016) := (r 28 (c42 z) (r 37 (c46 z) (c198 z)))
lemma c349 : Ban A (35534143874,2147483648) := (r 3 (c3 z) (r 6 (c60 z) (r 32 (c10 z) (r 5 (r 4 (c348 z) (r 28 (r 2 (c20 z) (r 37 (r 29 (c215 z) (c29 z)) (c49 z))) (c37 z))) (c329 z)))))
lemma c350 : Ban A (35534143744,2281701376) := (r 0 (c4 z) (r 1 (r 3 (c3 z) (r 7 (c349 z) (r 34 (r 4 (c333 z) (r 28 (c24 z) (c37 z))) (c73 z)))) (c13 z)))
lemma c351 : Ban A (140737521910016,2281701376) := (r 35 (r 30 (r 26 (c350 z) (r 33 (c80 z) (r 7 (r 34 (c70 z) (r 3 (c338 z) (r 1 (r 0 (c14 z) (r 6 (r 32 (c58 z) (c9 z)) (c65 z))) (c2 z)))) (c67 z)))) (c344 z)) (c347 z))
lemma c352 : Ban A (17179869184,8) := (r 1 (r 28 (c24 z) (r 4 (r 2 (c22 z) (r 29 (r 30 (r 35 (c195 z) (c31 z)) (c41 z)) (c29 z))) (c37 z))) (c2 z))
lemma c353 : Ban A (140737521909760,2281701376) := (r 8 (c351 z) (r 34 (r 3 (r 30 (r 4 (c38 z) (r 5 (r 6 (c52 z) (r 1 (c3 z) (r 0 (r 26 (c4 z) (r 7 (r 33 (c199 z) (c65 z)) (c69 z))) (c13 z)))) (c45 z))) (c344 z)) (c352 z)) (c75 z)))
lemma c354 : Ban A (43980470517760,0) := (r 19 (r 46 (c152 z) (r 48 (c143 z) (r 21 (c213 z) (c168 z)))) (c1 z))
lemma c355 : Ban A (43980469436416,4398046511104) := (r 16 (c137 z) (r 15 (r 19 (r 20 (c354 z) (r 46 (r 21 (c163 z) (r 40 (r 47 (c223 z) (c158 z)) (c156 z))) (c154 z))) (c1 z)) (c130 z)))
lemma c356 : Ban A (8796097347584,1125899906842624) := (r 18 (c0 z) (r 45 (r 42 (r 15 (c133 z) (r 16 (c137 z) (r 19 (r 20 (c151 z) (r 46 (c153 z) (c205 z))) (c1 z)))) (c355 z)) (c149 z)))
lemma c357 : Ban A (0,1688849869733888) := (r 18 (c0 z) (r 22 (r 43 (r 17 (c356 z) (r 21 (r 46 (c163 z) (r 16 (r 45 (r 42 (c135 z) (c154 z)) (c149 z)) (c205 z))) (c240 z))) (c178 z)) (c174 z)))
lemma c358 : Ban A (0,3940649673981952) := (r 14 (r 24 (r 44 (r 23 (c179 z) (r 20 (r 19 (r 46 (c152 z) (r 42 (c151 z) (r 16 (r 43 (r 48 (c141 z) (r 21 (r 25 (r 22 (r 18 (c0 z) (r 45 (r 17 (c355 z) (r 27 (r 41 (c279 z) (c128 z)) (c145 z))) (c149 z))) (c174 z)) (c194 z)) (c168 z))) (c178 z)) (c130 z)))) (c1 z)) (c357 z))) (c318 z)) (c192 z)) (c124 z))
lemma c359 : Ban A (0,3940649673949184) := (r 15 (r 18 (c0 z) (r 45 (r 16 (c131 z) (r 42 (c133 z) (r 24 (r 44 (r 23 (c179 z) (r 22 (r 43 (r 17 (c355 z) (r 48 (r 21 (c165 z) (r 46 (c169 z) (c208 z))) (c140 z))) (c178 z)) (c174 z))) (c318 z)) (c192 z)))) (c149 z))) (c358 z))
lemma c360 : Ban A (0,3448068466868224) := (r 22 (r 49 (r 43 (c175 z) (r 17 (r 18 (c0 z) (r 23 (c173 z) (r 24 (r 25 (c187 z) (r 27 (r 44 (c147 z) (c184 z)) (c246 z))) (c182 z)))) (c138 z))) (c359 z)) (c164 z))
lemma c361 : Ban A (598134328688640,8796093022208) := (r 16 (c131 z) (r 17 (r 19 (r 48 (r 22 (c165 z) (r 23 (c224 z) (c172 z))) (c142 z)) (c1 z)) (c138 z)))
lemma c362 : Ban A (32768,3448068464705536) := (r 18 (c0 z) (r 45 (r 42 (c133 z) (r 20 (r 16 (c131 z) (r 21 (r 49 (r 43 (r 23 (c177 z) (r 24 (r 27 (c260 z) (r 17 (r 22 (c175 z) (r 48 (c143 z) (c170 z))) (c145 z))) (c182 z))) (c361 z)) (c359 z)) (c360 z))) (c154 z))) (c149 z)))
lemma c363 : Ban A (70368746274816,3377699720593408) := (r 48 (c167 z) (r 17 (r 18 (c0 z) (r 22 (c163 z) (r 43 (r 49 (r 23 (c177 z) (r 24 (r 25 (c187 z) (r 27 (r 44 (c147 z) (c184 z)) (c226 z))) (c182 z))) (c359 z)) (c142 z)))) (c140 z)))
lemma c364 : Ban A (713583046459392,1125899908939776) := (r 18 (c0 z) (r 23 (c177 z) (r 24 (r 27 (c269 z) (r 17 (r 22 (c175 z) (r 48 (c143 z) (c166 z))) (c145 z))) (c182 z))))
lemma c365 : Ban A (32768,3377699720527872) := (r 18 (c0 z) (r 45 (r 16 (c131 z) (r 19 (r 46 (r 20 (c152 z) (r 21 (c363 z) (r 40 (r 47 (r 49 (r 43 (c364 z) (r 17 (r 48 (r 22 (c169 z) (r 23 (c241 z) (c172 z))) (c142 z)) (c138 z))) (c359 z)) (c158 z)) (c156 z)))) (c362 z)) (c1 z))) (c149 z)))
lemma c366 : Ban A (131072,6324224) := (r 48 (r 16 (c139 z) (r 19 (r 46 (r 42 (c153 z) (c130 z)) (c164 z)) (c1 z))) (c166 z))
lemma c367 : Ban A (281474976841728,3377699722625024) := (r 19 (r 15 (c365 z) (r 16 (c139 z) (r 42 (r 46 (c153 z) (c360 z)) (c130 z)))) (c1 z))
lemma c368 : Ban A (2147483656,100663312) := (r 34 (r 7 (c72 z) (r 6 (r 32 (r 30 (c58 z) (r 28 (r 5 (c54 z) (r 37 (c197 z) (c47 z))) (c43 z))) (c11 z)) (c61 z))) (c338 z))
lemma c369 : Ban A (19394461760,0) := (r 8 (c74 z) (r 33 (c64 z) (r 9 (r 35 (c201 z) (c81 z)) (c77 z))))
lemma c370 : Ban A (2147483657,33554448) := (r 1 (c3 z) (r 34 (r 26 (r 6 (c369 z) (r 7 (c72 z) (r 8 (c74 z) (r 32 (c8 z) (r 30 (r 28 (c40 z) (r 2 (r 29 (c28 z) (r 35 (c30 z) (r 5 (r 37 (c50 z) (c229 z)) (c55 z)))) (c21 z))) (c59 z)))))) (c368 z)) (c338 z)))
lemma c371 : Ban A (67108864,36507222272) := (r 7 (r 33 (c66 z) (c81 z)) (c69 z))
lemma c372 : Ban A (67108873,2147483712) := (r 1 (c3 z) (r 32 (c8 z) (r 30 (r 28 (c40 z) (r 2 (r 35 (c30 z) (r 8 (r 34 (r 7 (c70 z) (r 33 (r 9 (c76 z) (r 29 (c28 z) (r 10 (r 36 (c203 z) (c89 z)) (c85 z)))) (c63 z))) (c338 z)) (c371 z))) (c21 z))) (c59 z))))
lemma c373 : Ban A (3435973853184,34359738628) := (r 9 (r 29 (c220 z) (c33 z)) (c79 z))
lemma c374 : Ban A (3298534899721,33554512) := (r 31 (c370 z) (r 26 (c372 z) (r 33 (r 5 (r 32 (r 30 (c56 z) (r 28 (r 34 (r 2 (c26 z) (r 37 (r 7 (r 8 (c70 z) (r 35 (r 9 (c82 z) (r 29 (c34 z) (r 10 (r 36 (c211 z) (c89 z)) (c85 z)))) (c373 z))) (c61 z)) (c49 z))) (c338 z)) (c43 z))) (c11 z)) (c45 z)) (c65 z))))
lemma c375 : Ban A (34359738376,11811160208) := (r 1 (c3 z) (r 8 (r 9 (c78 z) (r 29 (c34 z) (c219 z))) (c69 z)))
lemma c376 : Ban A (3298534899721,33554448) := (r 6 (r 31 (c370 z) (r 5 (r 32 (c54 z) (r 26 (r 33 (c64 z) (r 30 (c52 z) (r 7 (c60 z) (r 35 (c375 z) (r 9 (r 28 (r 34 (r 2 (c26 z) (r 29 (r 37 (c220 z) (c49 z)) (c33 z))) (c338 z)) (c43 z)) (c83 z)))))) (c11 z))) (c45 z))) (c374 z))
lemma c377 : Ban A (3298602008601,2147483648) := (r 1 (c3 z) (r 30 (c38 z) (r 32 (c8 z) (r 5 (r 6 (r 7 (c60 z) (r 34 (r 2 (c275 z) (r 28 (c36 z) (c21 z))) (c73 z))) (c59 z)) (c57 z)))))
lemma c378 : Ban A (268,67108864) := (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 9 (c324 z) (r 10 (r 33 (r 36 (c203 z) (c89 z)) (c83 z)) (c85 z))) (c319 z))))
lemma c379 : Ban A (3298534899737,2147483648) := (r 1 (c3 z) (r 28 (c36 z) (r 2 (r 26 (c377 z) (r 8 (c378 z) (r 7 (r 35 (c30 z) (r 33 (r 34 (r 5 (c267 z) (r 6 (c342 z) (r 30 (c38 z) (c53 z)))) (c338 z)) (c81 z))) (c69 z)))) (c21 z))))
lemma c380 : Ban A (3298534899720,167772160) := (r 1 (c3 z) (r 0 (r 4 (r 31 (r 5 (c44 z) (r 34 (r 7 (c72 z) (r 8 (c74 z) (r 28 (c36 z) (r 2 (r 29 (c28 z) (r 30 (c38 z) (r 35 (c30 z) (r 37 (c48 z) (c216 z))))) (c21 z))))) (c338 z))) (c379 z)) (c376 z)) (c13 z)))
lemma c381 : Ban A (131072,3377699722625024) := (r 19 (r 48 (c367 z) (r 46 (r 20 (c152 z) (r 40 (r 15 (c365 z) (r 14 (r 41 (r 22 (r 49 (r 23 (c173 z) (r 24 (r 25 (c187 z) (r 44 (r 27 (c147 z) (r 3 (c380 z) (r 1 (r 47 (r 0 (c14 z) (r 26 (r 32 (c297 z) (c7 z)) (c5 z))) (c158 z)) (c2 z)))) (c184 z))) (c182 z))) (c359 z)) (c366 z)) (c128 z)) (c124 z))) (c156 z))) (c168 z))) (c1 z))
lemma c382 : Ban A (565149110910978,1125899908939776) := (r 0 (c12 z) (r 19 (r 47 (c18 z) (r 20 (r 46 (c152 z) (r 22 (r 23 (c173 z) (r 24 (r 25 (c187 z) (r 26 (r 32 (r 40 (c297 z) (c162 z)) (c7 z)) (c5 z))) (c182 z))) (c164 z))) (c158 z))) (c1 z)))
lemma c383 : Ban A (704786957598720,131072) := (r 20 (c159 z) (r 19 (r 43 (c175 z) (r 48 (r 42 (c206 z) (r 46 (c169 z) (c154 z))) (c144 z))) (c1 z)))
lemma c384 : Ban A (704786953404416,2251799815946240) := (r 19 (r 22 (c383 z) (r 46 (r 42 (c153 z) (r 16 (r 18 (c0 z) (r 20 (c159 z) (r 14 (r 27 (r 41 (r 25 (c289 z) (r 24 (r 44 (r 50 (c185 z) (r 43 (r 48 (c141 z) (c166 z)) (c221 z))) (c146 z)) (c190 z))) (c128 z)) (c145 z)) (c124 z)))) (c130 z))) (c164 z))) (c1 z))
lemma c385 : Ban A (0,3377699722625025) := (r 19 (r 15 (c365 z) (r 41 (r 49 (r 14 (r 17 (c381 z) (r 18 (c0 z) (r 27 (r 1 (c382 z) (r 47 (r 40 (c384 z) (r 20 (r 46 (c152 z) (r 22 (r 23 (c173 z) (r 24 (r 25 (c187 z) (c288 z)) (c182 z))) (c164 z))) (c156 z))) (c15 z))) (c145 z)))) (c124 z)) (c359 z)) (c128 z))) (c1 z))
lemma c386 : Ban A (0,3377699722625024) := (r 15 (c365 z) (r 41 (r 49 (r 14 (r 17 (c381 z) (r 18 (c0 z) (r 27 (r 1 (c382 z) (r 3 (r 0 (r 47 (c16 z) (r 40 (r 19 (r 20 (r 46 (c152 z) (r 22 (r 23 (c173 z) (r 24 (r 25 (c187 z) (r 4 (r 31 (r 5 (c44 z) (r 34 (r 7 (c72 z) (r 8 (c74 z) (r 28 (c36 z) (r 2 (r 29 (c28 z) (r 30 (c38 z) (r 35 (c30 z) (r 37 (c48 z) (c216 z))))) (c21 z))))) (c338 z))) (c379 z)) (c376 z))) (c182 z))) (c164 z))) (c158 z)) (c1 z)) (c162 z))) (c385 z)) (c2 z))) (c145 z)))) (c124 z)) (c359 z)) (c128 z)))
lemma c387 : Ban A (598134331801600,1048576) := (r 43 (c175 z) (r 48 (c165 z) (r 16 (r 46 (c163 z) (r 42 (c135 z) (c154 z))) (c142 z))))
lemma c388 : Ban A (0,1196268652101632) := (r 18 (c0 z) (r 16 (r 42 (r 45 (c135 z) (c149 z)) (c154 z)) (c205 z)))
lemma c389 : Ban A (633318716538880,1125899911036928) := (r 44 (r 23 (c179 z) (r 18 (c0 z) (r 19 (r 45 (r 27 (c243 z) (r 17 (r 43 (c137 z) (c172 z)) (c145 z))) (c149 z)) (c1 z)))) (c318 z))
lemma c390 : Ban A (0,3377699721576448) := (r 21 (r 15 (c365 z) (r 46 (r 16 (r 18 (c0 z) (r 45 (r 49 (r 22 (c387 z) (r 24 (c389 z) (r 23 (r 17 (c207 z) (r 48 (c167 z) (r 43 (c177 z) (c144 z)))) (c182 z)))) (c359 z)) (c149 z))) (c363 z)) (c388 z))) (c386 z))
lemma c391 : Ban A (65536,1338105655230464) := (r 48 (r 17 (c139 z) (r 18 (c0 z) (r 43 (c141 z) (c239 z)))) (c170 z))
lemma c392 : Ban A (0,3377699720527872) := (r 15 (c365 z) (r 20 (r 21 (r 40 (c155 z) (r 47 (c157 z) (r 19 (r 42 (c151 z) (r 16 (r 46 (c152 z) (r 22 (r 49 (r 43 (c175 z) (r 48 (c165 z) (r 17 (r 23 (c173 z) (r 24 (r 25 (c187 z) (r 27 (r 44 (c147 z) (c184 z)) (c282 z))) (c182 z))) (c144 z)))) (c359 z)) (c391 z))) (c130 z))) (c1 z)))) (c386 z)) (c390 z)))
lemma c393 : Ban A (134217728,2252899358900224) := (r 19 (r 50 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 47 (r 0 (c16 z) (r 1 (c18 z) (c288 z))) (c160 z))) (c134 z))) (c392 z)) (c1 z))
lemma c394 : Ban A (3298534899712,140737521909761) := (r 1 (r 26 (r 32 (c297 z) (c7 z)) (c5 z)) (c15 z))
lemma c395 : Ban A (562949972295680,2251799813718016) := (r 25 (c187 z) (r 18 (c0 z) (r 50 (r 44 (c185 z) (r 27 (r 40 (r 14 (r 41 (r 47 (c161 z) (r 0 (r 1 (c12 z) (r 3 (r 4 (r 31 (r 5 (c44 z) (r 34 (r 7 (c72 z) (r 8 (c74 z) (r 28 (c36 z) (r 2 (r 29 (c28 z) (r 30 (c38 z) (r 35 (c30 z) (r 37 (c48 z) (c216 z))))) (c21 z))))) (c338 z))) (c379 z)) (c376 z)) (c2 z))) (c394 z))) (c128 z)) (c124 z)) (c393 z)) (c148 z))) (c392 z))))
lemma c396 : Ban A (562949953552384,2612439636017152) := (r 19 (r 50 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 21 (r 24 (c395 z) (r 44 (r 27 (c147 z) (c242 z)) (c180 z))) (c168 z))) (c134 z))) (c392 z)) (c1 z))
lemma c397 : Ban A (562950090948608,8388608) := (r 44 (c147 z) (r 24 (c260 z) (c180 z)))
lemma c398 : Ban A (2147483664,4362076168) := (r 34 (c352 z) (r 37 (c48 z) (r 5 (c44 z) (r 8 (r 7 (c68 z) (r 33 (r 9 (c76 z) (r 30 (r 28 (c42 z) (r 35 (c80 z) (c234 z))) (c57 z))) (c67 z))) (c330 z)))))
lemma c399 : Ban A (36507222272,67108864) := (r 7 (c68 z) (r 33 (c80 z) (c67 z)))
lemma c400 : Ban A (2,8589934864) := (r 3 (c3 z) (r 28 (r 2 (c20 z) (r 9 (r 29 (r 10 (c84 z) (r 36 (c88 z) (c204 z))) (c29 z)) (c77 z))) (c37 z)))
lemma c401 : Ban A (2181038083,0) := (r 3 (c3 z) (r 26 (c4 z) (r 32 (c6 z) (r 4 (c398 z) (r 28 (r 2 (c20 z) (r 35 (r 8 (c399 z) (r 34 (c352 z) (r 7 (r 30 (r 33 (r 5 (c199 z) (r 6 (c62 z) (c55 z))) (c400 z)) (c39 z)) (c71 z)))) (c31 z))) (c37 z))))))
lemma c402 : Ban A (8589934592,19394461696) := (r 8 (r 9 (c76 z) (r 35 (c80 z) (r 6 (r 7 (c62 z) (c73 z)) (c202 z)))) (c75 z))
lemma c403 : Ban A (33554435,34359738368) := (r 31 (c401 z) (r 3 (c3 z) (r 34 (c323 z) (r 26 (c4 z) (r 33 (c402 z) (r 9 (r 29 (r 37 (c262 z) (r 5 (r 6 (r 2 (r 28 (c20 z) (r 30 (c52 z) (c41 z))) (c31 z)) (c65 z)) (c51 z))) (c35 z)) (c83 z)))))))
lemma c404 : Ban A (33554435,137438954496) := (r 31 (c401 z) (r 3 (c3 z) (r 34 (c352 z) (r 8 (r 35 (r 9 (c78 z) (r 11 (r 39 (r 36 (c283 z) (c87 z)) (c97 z)) (c93 z))) (c403 z)) (c75 z)))))
lemma c405 : Ban A (549789369347,68719476736) := (r 11 (c94 z) (r 12 (r 38 (c291 z) (c105 z)) (c101 z)))
lemma c406 : Ban A (562950494687264,2322168557862912) := (r 23 (c173 z) (r 48 (c139 z) (r 21 (r 43 (c137 z) (r 15 (r 42 (c129 z) (r 20 (r 27 (c397 z) (r 47 (c157 z) (r 0 (r 1 (r 18 (c0 z) (r 44 (r 50 (r 24 (c185 z) (r 25 (r 35 (r 2 (c32 z) (r 3 (c3 z) (r 26 (c4 z) (r 34 (c352 z) (r 31 (c401 z) (r 33 (c402 z) (r 6 (r 30 (c52 z) (r 4 (r 7 (r 8 (r 9 (c78 z) (r 37 (c46 z) (r 10 (r 36 (c90 z) (r 39 (c405 z) (r 11 (r 38 (c102 z) (r 40 (c155 z) (r 13 (r 14 (r 19 (r 28 (r 32 (c6 z) (r 41 (c121 z) (r 45 (c131 z) (c316 z)))) (c27 z)) (c1 z)) (c120 z)) (c118 z)))) (c99 z)))) (c404 z)))) (c75 z)) (c67 z)) (c39 z))) (c65 z)))))))) (c403 z)) (c190 z))) (c392 z)) (c148 z))) (c19 z)) (c17 z)))) (c154 z))) (c396 z))) (c168 z))))
lemma c407 : Ban A (562950494683168,2322168557862912) := (r 23 (c173 z) (r 48 (c139 z) (r 21 (r 43 (c137 z) (r 15 (r 42 (c129 z) (r 20 (r 27 (c397 z) (r 47 (c157 z) (r 0 (r 1 (r 12 (c406 z) (r 3 (c3 z) (r 18 (c0 z) (r 44 (r 50 (r 24 (c185 z) (r 25 (r 26 (c4 z) (r 34 (c352 z) (r 31 (c401 z) (r 33 (c402 z) (r 6 (r 30 (c52 z) (r 4 (r 37 (c46 z) (r 10 (r 36 (c90 z) (r 39 (c405 z) (r 13 (r 38 (r 41 (c296 z) (c113 z)) (c107 z)) (c109 z)))) (c404 z))) (c39 z))) (c65 z)))))) (c190 z))) (c392 z)) (c148 z))))) (c19 z)) (c17 z)))) (c154 z))) (c396 z))) (c168 z))))
lemma c408 : Ban A (562950494683136,2322168557862912) := (r 5 (c407 z) (r 18 (c0 z) (r 23 (c173 z) (r 48 (c139 z) (r 21 (r 43 (c137 z) (r 15 (r 42 (c129 z) (r 20 (r 27 (c397 z) (r 44 (r 50 (r 24 (c185 z) (r 25 (r 47 (c157 z) (r 0 (r 1 (r 31 (c401 z) (r 4 (r 35 (r 2 (c32 z) (r 32 (c6 z) (r 30 (r 34 (c195 z) (r 28 (c42 z) (c27 z))) (c57 z)))) (c403 z)) (c45 z))) (c19 z)) (c17 z))) (c190 z))) (c392 z)) (c148 z))) (c154 z))) (c396 z))) (c168 z))))))
lemma c409 : Ban A (562949957812224,2322168557862912) := (r 18 (c0 z) (r 23 (c173 z) (r 48 (c139 z) (r 21 (r 43 (c137 z) (r 15 (r 42 (c129 z) (r 20 (r 27 (c397 z) (r 44 (r 50 (r 24 (c185 z) (r 25 (r 47 (c157 z) (r 0 (r 1 (r 31 (c401 z) (r 3 (c3 z) (r 34 (c352 z) (r 8 (r 35 (r 9 (c78 z) (r 29 (c408 z) (r 10 (r 36 (r 37 (c271 z) (r 5 (r 26 (c4 z) (r 33 (c402 z) (r 6 (r 2 (r 28 (c20 z) (r 30 (c52 z) (c41 z))) (c29 z)) (c65 z)))) (c51 z))) (c89 z)) (c85 z)))) (c403 z)) (c75 z))))) (c19 z)) (c17 z))) (c190 z))) (c392 z)) (c148 z))) (c154 z))) (c396 z))) (c168 z)))))
lemma c410 : Ban A (4390912,2322168557862912) := (r 43 (c137 z) (r 49 (c409 z) (r 23 (r 50 (r 24 (c181 z) (c192 z)) (c392 z)) (c178 z))))
lemma c411 : Ban A (35467035010,2147483649) := (r 26 (c349 z) (r 32 (r 6 (c58 z) (r 33 (c80 z) (c65 z))) (c9 z)))
lemma c412 : Ban A (34527510528,19327352832) := (r 3 (c338 z) (r 1 (r 0 (c12 z) (r 8 (r 7 (r 30 (c411 z) (r 28 (r 2 (c20 z) (r 4 (r 29 (c336 z) (c29 z)) (c39 z))) (c41 z))) (c73 z)) (c75 z))) (c2 z)))
lemma c413 : Ban A (51539607808,2147483648) := (r 3 (r 1 (c3 z) (r 2 (c30 z) (r 28 (r 4 (c36 z) (r 7 (c70 z) (r 9 (c78 z) (r 29 (c34 z) (r 30 (c40 z) (r 33 (c80 z) (c219 z))))))) (c21 z)))) (c352 z))
lemma c414 : Ban A (100663424,1073741824) := (r 32 (c10 z) (r 6 (c60 z) (c59 z)))
lemma c415 : Ban A (34359738368,3825205330) := (r 33 (r 9 (c82 z) (c233 z)) (c65 z))
lemma c416 : Ban A (34527510528,2147483648) := (r 34 (r 3 (r 1 (c3 z) (r 2 (c30 z) (r 28 (r 30 (c40 z) (r 8 (c413 z) (r 7 (r 26 (c414 z) (r 4 (c36 z) (r 5 (r 29 (c34 z) (r 6 (r 33 (c62 z) (r 9 (r 37 (r 0 (c248 z) (c334 z)) (c49 z)) (c77 z))) (c415 z))) (c45 z)))) (c69 z)))) (c21 z)))) (c352 z)) (c412 z))
lemma c417 : Ban A (17179869184,46170898578) := (r 9 (r 28 (r 2 (c26 z) (r 29 (r 10 (c84 z) (r 36 (c88 z) (c236 z))) (c33 z))) (c43 z)) (c83 z))
lemma c418 : Ban A (167772232,11811160064) := (r 1 (c3 z) (r 35 (c416 z) (r 8 (r 9 (r 34 (r 26 (r 7 (c414 z) (r 4 (r 32 (c10 z) (r 5 (r 0 (c4 z) (r 47 (r 2 (c214 z) (r 28 (c36 z) (c21 z))) (c15 z))) (c57 z))) (c417 z))) (c324 z)) (c338 z)) (c83 z)) (c81 z))))
lemma c419 : Ban A (167772232,3221225472) := (r 33 (r 7 (c62 z) (r 8 (r 1 (c3 z) (r 26 (c64 z) (r 2 (c378 z) (r 28 (r 34 (r 4 (c36 z) (r 37 (r 0 (c230 z) (r 5 (r 32 (c54 z) (c9 z)) (c45 z))) (c49 z))) (c338 z)) (c21 z))))) (c69 z))) (c418 z))
lemma c420 : Ban A (8,37648072772) := (r 1 (c3 z) (r 28 (r 4 (c36 z) (r 7 (r 34 (r 8 (c70 z) (r 9 (r 29 (r 10 (c84 z) (r 36 (c88 z) (c251 z))) (c33 z)) (c79 z))) (c23 z)) (c61 z))) (c21 z)))
lemma c421 : Ban A (167772168,3221225472) := (r 6 (c419 z) (r 32 (r 26 (c10 z) (r 35 (c416 z) (r 2 (r 34 (r 28 (c26 z) (r 4 (r 5 (r 7 (r 33 (r 0 (c6 z) (r 1 (c3 z) (r 47 (c227 z) (c15 z)))) (c65 z)) (c61 z)) (c53 z)) (c43 z))) (c338 z)) (c420 z)))) (c59 z)))
lemma c422 : Ban A (167772160,3221225472) := (r 3 (c421 z) (r 1 (r 35 (c416 z) (r 2 (r 28 (c20 z) (c41 z)) (c31 z))) (c2 z)))
lemma c423 : Ban A (167772166,2147483648) := (r 3 (c3 z) (r 28 (c20 z) (r 4 (r 34 (c22 z) (r 7 (r 30 (r 0 (c12 z) (r 8 (r 35 (c411 z) (r 26 (r 6 (c60 z) (r 32 (c10 z) (r 5 (c348 z) (c329 z)))) (c346 z))) (c75 z))) (c41 z)) (c73 z))) (c37 z))))
lemma c424 : Ban A (268,64) := (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 7 (c70 z) (r 33 (r 9 (c76 z) (r 10 (r 36 (c203 z) (c89 z)) (c85 z))) (c63 z))) (c319 z))))
lemma c425 : Ban A (167772164,2147483648) := (r 1 (c423 z) (r 3 (r 30 (r 4 (c38 z) (r 5 (r 6 (c52 z) (r 8 (c424 z) (r 7 (r 35 (c416 z) (r 33 (r 0 (c199 z) (r 26 (c371 z) (r 32 (c56 z) (c9 z)))) (c81 z))) (c69 z)))) (c45 z))) (c422 z)) (c2 z)))
lemma c426 : Ban A (167772160,2147483648) := (r 2 (c425 z) (r 35 (c416 z) (r 3 (r 1 (c3 z) (r 30 (r 28 (c40 z) (c21 z)) (c422 z))) (c31 z))))
lemma c427 : Ban A (33554432,1073742016) := (r 26 (r 32 (c10 z) (c59 z)) (c61 z))
lemma c428 : Ban A (167772168,34359738372) := (r 1 (c3 z) (r 28 (r 30 (c40 z) (r 31 (r 34 (r 7 (c72 z) (r 6 (r 8 (c74 z) (r 9 (r 29 (r 33 (r 26 (c64 z) (r 32 (r 0 (c6 z) (r 47 (c247 z) (c15 z))) (c341 z))) (c81 z)) (c33 z)) (c79 z))) (c427 z))) (c23 z)) (c421 z))) (c21 z)))
lemma c429 : Ban A (6710886472,0) := (r 4 (c36 z) (r 5 (c54 z) (r 37 (c197 z) (c47 z))))
lemma c430 : Ban A (167772168,4) := (r 35 (r 1 (c3 z) (r 28 (r 30 (c40 z) (r 31 (r 34 (r 7 (c72 z) (r 6 (r 32 (c429 z) (r 5 (r 0 (c340 z) (r 26 (c369 z) (c9 z))) (c57 z))) (c427 z))) (c23 z)) (c421 z))) (c21 z))) (c428 z))
lemma c431 : Ban A (34930163968,1073741833) := (r 1 (r 4 (r 34 (c333 z) (c336 z)) (c39 z)) (c2 z))
lemma c432 : Ban A (1024,8589934780) := (r 37 (r 11 (c92 z) (r 29 (r 36 (c90 z) (r 39 (c96 z) (r 34 (c352 z) (c237 z)))) (c29 z))) (c47 z))
lemma c433 : Ban A (0,558345748668) := (r 10 (c432 z) (r 11 (r 34 (c352 z) (r 8 (r 35 (r 9 (c78 z) (r 36 (r 12 (c100 z) (r 38 (c104 z) (c253 z))) (c87 z))) (c31 z)) (c71 z))) (c95 z)))
lemma c434 : Ban A (0,283467841724) := (r 37 (r 39 (r 11 (c98 z) (r 12 (r 13 (c108 z) (r 34 (c352 z) (r 41 (c112 z) (c259 z)))) (c103 z))) (c433 z)) (c47 z))
lemma c435 : Ban A (4259904,2322172852830212) := (r 17 (c410 z) (r 18 (c0 z) (r 27 (r 44 (r 50 (r 24 (c185 z) (r 25 (r 3 (c430 z) (r 1 (r 0 (c12 z) (r 34 (c352 z) (r 28 (r 26 (r 7 (c60 z) (r 8 (r 35 (r 29 (r 30 (r 4 (c42 z) (r 5 (c52 z) (r 9 (c78 z) (r 33 (c64 z) (r 10 (c432 z) (r 37 (r 39 (r 11 (c98 z) (r 36 (r 38 (r 12 (c106 z) (r 49 (r 43 (c175 z) (r 48 (r 21 (c165 z) (r 47 (c18 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 19 (r 20 (r 23 (c183 z) (r 31 (r 41 (r 42 (c129 z) (r 45 (c150 z) (c315 z))) (c126 z)) (c426 z))) (c158 z)) (c1 z)) (c124 z)))) (c162 z)))) (c144 z))) (c192 z))) (c434 z)) (c87 z))) (c433 z)) (c47 z))))))) (c431 z)) (c29 z)) (c31 z)) (c71 z))) (c9 z)) (c27 z)))) (c2 z))) (c190 z))) (c392 z)) (c146 z)) (c145 z))))
lemma c436 : Ban A (34359738368,17179869376) := (r 8 (r 33 (c80 z) (c63 z)) (c71 z))
lemma c437 : Ban A (4259840,2322172852830212) := (r 17 (c410 z) (r 18 (c0 z) (r 27 (r 44 (r 50 (r 24 (c185 z) (r 25 (r 3 (c430 z) (r 6 (c435 z) (r 35 (r 34 (c352 z) (r 7 (r 31 (r 8 (c68 z) (r 5 (r 4 (c44 z) (r 37 (c50 z) (r 10 (c327 z) (r 1 (r 0 (c12 z) (r 26 (r 33 (c66 z) (r 9 (r 29 (r 36 (c88 z) (c204 z)) (c29 z)) (c77 z))) (c9 z))) (c2 z))))) (c55 z))) (c426 z)) (c436 z))) (c31 z)))) (c190 z))) (c392 z)) (c146 z)) (c145 z))))
lemma c438 : Ban A (0,8589934860) := (r 9 (r 29 (r 10 (c84 z) (r 36 (c88 z) (c204 z))) (c29 z)) (c77 z))
lemma c439 : Ban A (824637980672,2322168557863956) := (r 17 (c410 z) (r 18 (c0 z) (r 44 (r 50 (r 24 (c185 z) (r 25 (r 32 (r 0 (c6 z) (r 27 (r 3 (c430 z) (r 1 (r 30 (r 5 (c56 z) (r 6 (c58 z) (r 26 (c10 z) (r 7 (r 31 (r 8 (c68 z) (r 33 (r 35 (r 9 (c82 z) (r 36 (r 11 (c104 z) (r 12 (c106 z) (r 49 (r 43 (c175 z) (r 48 (r 21 (c165 z) (r 47 (c18 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 19 (r 20 (r 23 (c183 z) (r 28 (r 29 (r 34 (c72 z) (r 37 (r 41 (r 42 (c129 z) (r 45 (c150 z) (c301 z))) (c126 z)) (c47 z))) (c29 z)) (c37 z))) (c158 z)) (c1 z)) (c124 z)))) (c162 z)))) (c144 z))) (c192 z)))) (c87 z))) (c31 z)) (c65 z))) (c426 z)) (c61 z))))) (c39 z)) (c2 z))) (c145 z))) (c437 z)) (c190 z))) (c392 z)) (c146 z))))
lemma c440 : Ban A (549760073728,2322168557863956) := (r 17 (c410 z) (r 18 (c0 z) (r 27 (r 44 (r 50 (r 24 (c185 z) (r 25 (r 3 (c430 z) (r 30 (r 32 (r 5 (c56 z) (r 6 (c58 z) (r 37 (r 11 (c98 z) (r 38 (c439 z) (r 12 (r 13 (c108 z) (r 26 (c10 z) (r 7 (r 31 (r 34 (c72 z) (r 41 (c112 z) (c266 z))) (c426 z)) (c61 z)))) (c103 z)))) (c47 z)))) (c437 z)) (c39 z))) (c190 z))) (c392 z)) (c146 z)) (c145 z))))
lemma c441 : Ban A (4259840,2322168557863956) := (r 17 (c410 z) (r 18 (c0 z) (r 27 (r 44 (r 50 (r 24 (c185 z) (r 25 (r 3 (c430 z) (r 31 (r 39 (c440 z) (r 37 (r 5 (c50 z) (r 30 (r 32 (r 6 (c58 z) (r 11 (r 26 (c10 z) (r 33 (r 35 (r 9 (c82 z) (r 36 (r 12 (c100 z) (r 7 (r 34 (c72 z) (r 38 (c104 z) (c258 z))) (c61 z))) (c87 z))) (c31 z)) (c65 z))) (c95 z))) (c437 z)) (c39 z))) (c97 z))) (c426 z))) (c190 z))) (c392 z)) (c146 z)) (c145 z))))
lemma c442 : Ban A (2415919120,64) := (r 5 (c44 z) (r 30 (c42 z) (c53 z)))
lemma c443 : Ban A (4259840,2322168557862916) := (r 17 (c410 z) (r 18 (c0 z) (r 27 (r 44 (r 50 (r 24 (c185 z) (r 25 (r 3 (c430 z) (r 35 (r 32 (r 26 (c10 z) (r 31 (r 8 (c399 z) (r 34 (c352 z) (r 7 (r 33 (r 6 (c62 z) (r 28 (r 4 (c442 z) (r 30 (r 5 (c56 z) (r 10 (r 37 (r 11 (c92 z) (r 29 (r 36 (c90 z) (r 39 (c96 z) (c252 z))) (c29 z))) (c47 z)) (c441 z))) (c39 z))) (c27 z))) (c438 z)) (c71 z)))) (c426 z))) (c437 z)) (c31 z))) (c190 z))) (c392 z)) (c146 z)) (c145 z))))
lemma c444 : Ban A (4,24) := (r 1 (r 28 (c20 z) (c37 z)) (c2 z))
lemma c445 : Ban A (33554432,224) := (r 26 (r 32 (c10 z) (c55 z)) (c61 z))
lemma c446 : Ban A (20434650112,68719476786) := (r 7 (c72 z) (r 6 (r 37 (r 11 (c92 z) (r 32 (c58 z) (r 39 (c96 z) (r 26 (c369 z) (c274 z))))) (c47 z)) (c445 z)))
lemma c447 : Ban A (3221225504,34896609666) := (r 6 (c52 z) (r 32 (c56 z) (r 37 (c50 z) (c229 z))))
lemma c448 : Ban A (20434650624,50) := (r 36 (c86 z) (c446 z))
lemma c449 : Ban A (68719476736,554117891074) := (r 11 (r 12 (c100 z) (r 38 (c104 z) (c285 z))) (c95 z))
lemma c450 : Ban A (549755813888,279239985154) := (r 12 (r 13 (c108 z) (r 41 (c112 z) (c293 z))) (c103 z))
lemma c451 : Ban A (4259840,2322168557862928) := (r 2 (r 17 (c410 z) (r 18 (c0 z) (r 44 (r 50 (r 24 (c185 z) (r 25 (r 27 (r 31 (r 3 (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 7 (c72 z) (r 1 (c3 z) (r 8 (c74 z) (r 28 (c26 z) (r 30 (r 5 (c447 z) (r 6 (r 33 (r 26 (c64 z) (r 32 (c58 z) (r 0 (r 9 (r 10 (c448 z) (r 37 (r 36 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 49 (r 43 (c175 z) (r 48 (r 21 (c165 z) (r 47 (c16 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 19 (r 20 (r 23 (c183 z) (r 41 (r 42 (c129 z) (r 45 (c150 z) (c312 z))) (c126 z))) (c158 z)) (c1 z)) (c124 z)))) (c162 z)))) (c144 z))) (c192 z))) (c450 z))) (c449 z)) (c91 z)) (c47 z))) (c79 z)) (c9 z)))) (c81 z)) (c445 z))) (c43 z)))))) (c319 z)))) (c444 z)) (c425 z)) (c145 z)) (c190 z))) (c392 z)) (c146 z)))) (c443 z))
lemma c452 : Ban A (2147483668,67108866) := (r 5 (c44 z) (r 3 (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 7 (c72 z) (r 8 (c378 z) (r 30 (c38 z) (r 37 (c48 z) (c216 z))))) (c319 z)))) (c2 z)))
lemma c453 : Ban A (11811160210,68719477760) := (r 9 (r 29 (c218 z) (c91 z)) (c87 z))
lemma c454 : Ban A (69256347652,256) := (r 35 (c32 z) (r 9 (c88 z) (c79 z)))
lemma c455 : Ban A (10737418390,1024) := (r 3 (c3 z) (r 28 (c20 z) (r 30 (r 36 (r 8 (c68 z) (r 29 (c454 z) (r 35 (r 9 (c82 z) (c85 z)) (c35 z)))) (c453 z)) (c41 z))))
lemma c456 : Ban A (2181038100,67108864) := (r 1 (r 34 (c22 z) (r 37 (c48 z) (r 3 (c3 z) (r 28 (c20 z) (r 30 (r 32 (r 6 (c58 z) (r 33 (r 7 (r 10 (r 35 (r 5 (c44 z) (r 36 (c235 z) (r 8 (c68 z) (c332 z)))) (c322 z)) (c455 z)) (c61 z)) (c65 z))) (c398 z)) (c41 z)))))) (c452 z))
lemma c457 : Ban A (3288334416,34359738376) := (r 1 (r 33 (c64 z) (r 9 (r 29 (c232 z) (c35 z)) (c83 z))) (c2 z))
lemma c458 : Ban A (4259840,2322168557862912) := (r 4 (r 17 (c410 z) (r 18 (c0 z) (r 44 (r 50 (r 24 (c185 z) (r 25 (r 2 (r 27 (r 31 (r 26 (r 32 (c10 z) (r 3 (c325 z) (r 1 (r 5 (c44 z) (r 6 (r 7 (c60 z) (r 34 (c352 z) (r 8 (r 30 (r 35 (r 9 (c78 z) (r 29 (c32 z) (r 10 (r 36 (c250 z) (c89 z)) (c85 z)))) (c457 z)) (c57 z)) (c71 z)))) (c55 z))) (c2 z)))) (c456 z)) (c425 z)) (c145 z)) (c443 z)) (c190 z))) (c392 z)) (c146 z)))) (c451 z))
lemma c459 : Ban A (106367549522,17179869696) := (r 10 (c250 z) (r 28 (c42 z) (r 2 (r 29 (c32 z) (c85 z)) (c27 z))))
lemma c460 : Ban A (105293807634,17179869312) := (r 5 (c44 z) (r 8 (r 9 (c78 z) (r 6 (r 30 (c459 z) (r 32 (r 0 (c8 z) (r 25 (c10 z) (r 33 (c80 z) (c200 z)))) (c57 z))) (c436 z))) (c71 z)))
lemma c461 : Ban A (2,2251804142206976) := (r 24 (r 18 (c0 z) (r 0 (r 27 (c12 z) (r 44 (r 50 (c185 z) (c392 z)) (c148 z))) (c7 z))) (c190 z))
lemma c462 : Ban A (4194304,2251799947968513) := (r 19 (r 50 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 18 (c0 z) (r 44 (r 24 (c185 z) (r 49 (r 43 (c175 z) (r 48 (r 21 (c165 z) (r 47 (r 40 (c206 z) (c156 z)) (c17 z))) (c142 z))) (c192 z))) (c148 z)))) (c136 z))) (c392 z)) (c1 z))
lemma c463 : Ban A (105298001920,2322168557863048) := (r 34 (c352 z) (r 6 (r 1 (r 4 (c460 z) (r 30 (r 32 (c58 z) (r 25 (r 0 (c4 z) (r 2 (c444 z) (r 5 (c52 z) (r 8 (r 9 (c78 z) (r 29 (r 10 (c90 z) (r 37 (r 33 (c64 z) (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 16 (c458 z) (r 50 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 27 (r 47 (c18 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 21 (r 48 (c165 z) (r 17 (r 18 (c0 z) (r 43 (r 23 (c171 z) (r 44 (c147 z) (r 24 (r 28 (r 41 (r 49 (c175 z) (c317 z)) (c126 z)) (c37 z)) (c180 z)))) (c142 z))) (c140 z))) (c158 z)) (c132 z)))) (c160 z))) (c462 z))) (c136 z))) (c392 z))) (c1 z))) (c434 z))) (c433 z))) (c47 z))) (c29 z))) (c71 z))))) (c461 z))) (c39 z))) (c2 z)) (c436 z)))
lemma c464 : Ban A (105298001920,2322168557862920) := (r 1 (r 7 (r 8 (c68 z) (r 33 (c66 z) (r 9 (r 10 (c86 z) (r 29 (c88 z) (r 2 (r 4 (r 37 (c48 z) (r 11 (r 5 (c44 z) (r 6 (c60 z) (r 32 (r 39 (c273 z) (c97 z)) (c55 z)))) (c93 z))) (c444 z)) (c29 z)))) (c77 z)))) (c463 z)) (c2 z))
lemma c465 : Ban A (4194306,2251799847305216) := (r 19 (r 50 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 49 (r 43 (c175 z) (r 48 (r 21 (c165 z) (r 18 (c0 z) (r 24 (r 44 (c185 z) (r 27 (r 47 (c18 z) (c158 z)) (c148 z))) (c190 z)))) (c142 z))) (c194 z))) (c136 z))) (c392 z)) (c1 z))
lemma c466 : Ban A (2181038096,17179869248) := (r 5 (c44 z) (r 32 (r 26 (c10 z) (r 28 (c442 z) (r 2 (c456 z) (c27 z)))) (c55 z)))
lemma c467 : Ban A (36540776464,67108872) := (r 34 (c333 z) (r 6 (r 8 (c399 z) (r 7 (r 2 (c456 z) (r 33 (c62 z) (c438 z))) (c71 z))) (c466 z)))
lemma c468 : Ban A (36511416336,2322168557862920) := (r 5 (c44 z) (r 1 (r 16 (c458 z) (r 25 (r 26 (r 32 (c10 z) (r 30 (r 34 (c333 z) (r 6 (r 7 (c60 z) (r 8 (r 9 (c78 z) (r 36 (c459 z) (c328 z))) (c71 z))) (c466 z))) (c57 z))) (c467 z)) (c465 z))) (c2 z)))
lemma c469 : Ban A (34426847232,68719476888) := (r 34 (c352 z) (r 8 (r 9 (c78 z) (r 10 (r 2 (c444 z) (r 6 (r 30 (r 5 (c52 z) (r 33 (c64 z) (c432 z))) (c39 z)) (c436 z))) (c87 z))) (c71 z)))
lemma c470 : Ban A (36578525184,2322168557862920) := (r 4 (c468 z) (r 2 (c444 z) (r 36 (c464 z) (r 7 (r 8 (c68 z) (r 33 (c66 z) (r 9 (r 29 (r 10 (c84 z) (c204 z)) (c29 z)) (c77 z)))) (c469 z)))))
lemma c471 : Ban A (0,68786586232) := (r 10 (r 37 (r 11 (c92 z) (r 7 (r 31 (r 34 (c72 z) (r 39 (c96 z) (r 2 (c444 z) (c252 z)))) (c45 z)) (c61 z))) (c47 z)) (c87 z))
lemma c472 : Ban A (68719476736,549822922872) := (r 2 (c444 z) (r 29 (r 10 (c90 z) (r 11 (r 12 (c100 z) (r 7 (r 31 (r 34 (c72 z) (r 38 (c104 z) (c258 z))) (c45 z)) (c61 z))) (c95 z))) (c29 z)))
lemma c473 : Ban A (549755813888,274945015928) := (r 37 (r 11 (c98 z) (r 12 (r 13 (c108 z) (r 7 (r 31 (r 34 (c72 z) (r 41 (c112 z) (r 2 (c444 z) (c266 z)))) (c45 z)) (c61 z))) (c103 z))) (c47 z))
lemma c474 : Ban A (36511416320,2322168557862920) := (r 1 (r 16 (c458 z) (r 25 (r 0 (c401 z) (r 4 (c468 z) (r 2 (c444 z) (r 30 (r 26 (c470 z) (r 32 (r 5 (c56 z) (r 6 (c58 z) (r 7 (r 8 (c399 z) (r 33 (r 9 (c82 z) (r 29 (r 36 (r 10 (c90 z) (r 37 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 50 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 27 (r 47 (c18 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 21 (r 48 (c165 z) (r 17 (r 18 (c0 z) (r 43 (r 23 (c171 z) (r 44 (c147 z) (r 24 (r 28 (r 34 (c352 z) (r 41 (r 49 (c175 z) (c304 z)) (c126 z))) (c37 z)) (c180 z)))) (c142 z))) (c140 z))) (c158 z)) (c132 z)))) (c160 z))) (c462 z))) (c136 z))) (c392 z)) (c1 z))) (c473 z))) (c472 z)) (c47 z))) (c471 z)) (c29 z))) (c65 z))) (c61 z)))) (c9 z))) (c39 z))))) (c465 z))) (c2 z))
lemma c475 : Ban A (33554440,4) := (r 1 (c3 z) (r 28 (r 30 (c40 z) (r 27 (c430 z) (r 47 (c344 z) (c19 z)))) (c21 z)))
lemma c476 : Ban A (36511416320,2322168557862912) := (r 3 (r 34 (r 1 (c3 z) (r 2 (c30 z) (r 28 (r 4 (c36 z) (r 25 (c475 z) (r 26 (r 6 (c369 z) (r 30 (c40 z) (r 5 (r 0 (c370 z) (r 7 (c72 z) (r 33 (r 9 (c82 z) (r 29 (c34 z) (r 37 (c50 z) (c263 z)))) (c63 z)))) (c53 z)))) (c368 z)))) (c21 z)))) (c338 z)) (c474 z))
lemma c477 : Ban A (2147483648,34359738372) := (r 3 (r 29 (r 34 (r 1 (c3 z) (r 28 (r 4 (c36 z) (r 25 (c475 z) (r 26 (r 6 (c369 z) (r 30 (c40 z) (r 5 (r 0 (c370 z) (r 8 (c74 z) (r 9 (r 10 (c84 z) (r 36 (c88 z) (r 37 (c50 z) (c272 z)))) (c79 z)))) (c53 z)))) (c368 z)))) (c21 z))) (c320 z)) (c33 z)) (c31 z))
lemma c478 : Ban A (4194304,2251799847305216) := (r 19 (r 50 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 49 (r 43 (c175 z) (r 48 (r 21 (c165 z) (r 40 (r 47 (c206 z) (c158 z)) (c156 z))) (c142 z))) (c194 z))) (c136 z))) (c392 z)) (c1 z))
lemma c479 : Ban A (138412044,2322168557862928) := (r 16 (c451 z) (r 25 (r 31 (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 7 (c72 z) (r 1 (c3 z) (r 8 (c74 z) (r 28 (c26 z) (r 30 (r 5 (c447 z) (r 6 (r 33 (r 26 (c64 z) (r 32 (c58 z) (r 0 (r 9 (r 10 (c448 z) (r 37 (r 36 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 50 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 47 (c16 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 21 (r 48 (c165 z) (r 17 (r 18 (c0 z) (r 43 (r 23 (c171 z) (r 44 (c147 z) (r 24 (r 41 (r 49 (c175 z) (c302 z)) (c126 z)) (c180 z)))) (c142 z))) (c140 z))) (c158 z)) (c132 z)))) (c160 z)))) (c136 z))) (c392 z)) (c1 z))) (c450 z))) (c449 z)) (c91 z)) (c47 z))) (c79 z)) (c9 z)))) (c81 z)) (c445 z))) (c43 z)))))) (c319 z)))) (c425 z)) (c478 z)))
lemma c480 : Ban A (138412044,2322168557862912) := (r 4 (r 30 (c38 z) (r 16 (c458 z) (r 25 (r 31 (r 5 (c44 z) (r 1 (c3 z) (r 26 (r 32 (c10 z) (c57 z)) (c452 z)))) (c421 z)) (c478 z)))) (c479 z))
lemma c481 : Ban A (138412036,2322168557862912) := (r 3 (c480 z) (r 1 (r 28 (c20 z) (r 4 (r 16 (c458 z) (r 25 (r 31 (r 34 (c22 z) (r 6 (r 26 (r 33 (c64 z) (r 35 (c468 z) (r 9 (r 29 (r 30 (c232 z) (c41 z)) (c35 z)) (c83 z)))) (c456 z)) (c466 z))) (c423 z)) (c478 z))) (c37 z))) (c2 z)))
lemma c482 : Ban A (285873027416064,0) := (r 19 (r 20 (c151 z) (r 21 (c165 z) (r 40 (r 47 (c206 z) (c158 z)) (c156 z)))) (c1 z))
lemma c483 : Ban A (4194304,2322168557862912) := (r 18 (c0 z) (r 16 (c458 z) (r 19 (r 50 (r 45 (c150 z) (r 42 (r 48 (c482 z) (r 43 (r 49 (c175 z) (r 24 (r 44 (c185 z) (r 27 (r 25 (r 31 (r 35 (c476 z) (r 2 (c481 z) (c477 z))) (c426 z)) (c478 z)) (c148 z))) (c192 z))) (c142 z))) (c136 z))) (c392 z)) (c1 z))))
lemma c484 : Ban A (36809211920,8) := (r 26 (r 5 (c44 z) (r 30 (c42 z) (r 32 (c10 z) (c57 z)))) (c467 z))
lemma c485 : Ban A (1125899957174272,4194304) := (r 23 (c181 z) (r 49 (c187 z) (c174 z)))
lemma c486 : Ban A (1420569157337088,0) := (r 19 (r 17 (c143 z) (r 18 (c0 z) (r 44 (c212 z) (c146 z)))) (c1 z))
lemma c487 : Ban A (4400428875776,2322185737732132) := (r 0 (c4 z) (r 1 (r 3 (c338 z) (r 35 (r 28 (r 4 (c484 z) (r 32 (c10 z) (r 6 (r 7 (c60 z) (r 8 (r 9 (c78 z) (r 33 (c64 z) (r 10 (c432 z) (r 37 (r 39 (r 11 (c98 z) (r 36 (r 38 (r 12 (c106 z) (r 19 (r 20 (c151 z) (r 47 (c18 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 16 (c129 z) (r 22 (c483 z) (r 48 (r 50 (r 43 (c486 z) (r 17 (r 18 (c0 z) (r 21 (r 23 (r 24 (c485 z) (r 29 (r 30 (r 41 (r 44 (c147 z) (r 45 (c150 z) (r 49 (c310 z) (c192 z)))) (c126 z)) (c57 z)) (c29 z))) (c172 z)) (c158 z))) (c138 z))) (c390 z)) (c170 z)))) (c124 z)))) (c160 z)))) (c1 z))) (c434 z)) (c469 z))) (c433 z)) (c47 z))))) (c71 z))) (c55 z)))) (c27 z)) (c477 z))) (c23 z)))
lemma c488 : Ban A (1407374883618816,4194304) := (r 43 (c141 z) (r 23 (r 17 (c139 z) (r 18 (c0 z) (r 44 (c183 z) (c146 z)))) (c172 z)))
lemma c489 : Ban A (34594619392,2322168557862936) := (r 2 (c444 z) (r 34 (c352 z) (r 31 (r 22 (c470 z) (r 50 (r 48 (r 16 (c488 z) (r 19 (r 45 (c150 z) (r 42 (r 5 (r 30 (r 6 (c52 z) (r 7 (r 8 (c68 z) (r 37 (c50 z) (r 10 (c327 z) (r 33 (c66 z) (r 9 (r 29 (r 36 (c88 z) (c204 z)) (c29 z)) (c77 z)))))) (c436 z))) (c39 z)) (c487 z)) (c136 z))) (c1 z))) (c170 z)) (c392 z))) (c412 z))))
lemma c490 : Ban A (34393292808,0) := (r 2 (c30 z) (c475 z))
lemma c491 : Ban A (34359738368,2330964650885124) := (r 22 (c483 z) (r 23 (r 50 (r 24 (c181 z) (r 25 (r 3 (c475 z) (r 1 (r 18 (c0 z) (r 44 (c183 z) (r 27 (r 0 (c12 z) (r 34 (c352 z) (r 31 (r 28 (r 4 (c484 z) (r 30 (r 26 (c489 z) (r 32 (r 5 (c56 z) (r 6 (c58 z) (r 7 (r 8 (c68 z) (r 33 (r 9 (c82 z) (r 29 (r 36 (r 10 (c90 z) (r 37 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 48 (r 16 (c488 z) (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 47 (c18 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 17 (r 21 (r 41 (r 49 (c303 z) (c176 z)) (c126 z)) (c164 z)) (c138 z)) (c132 z)))) (c160 z)))) (c136 z)))) (c170 z)) (c1 z))) (c473 z))) (c472 z)) (c47 z))) (c471 z)) (c29 z))) (c65 z))) (c61 z)))) (c9 z))) (c39 z))) (c27 z)) (c412 z)))) (c148 z)))) (c2 z))) (c190 z))) (c392 z)) (c172 z)))
lemma c492 : Ban A (34359738368,2330964650885120) := (r 2 (r 3 (c30 z) (r 1 (r 4 (r 34 (c352 z) (r 22 (c483 z) (r 23 (r 50 (r 24 (c181 z) (r 25 (r 18 (c0 z) (r 44 (c183 z) (r 27 (r 31 (r 6 (r 26 (r 7 (c60 z) (r 8 (r 9 (c78 z) (r 29 (c32 z) (r 10 (r 28 (c20 z) (r 30 (r 36 (c250 z) (c89 z)) (c41 z))) (c85 z)))) (c71 z))) (c456 z)) (c466 z)) (c412 z)) (c148 z)))) (c190 z))) (c392 z)) (c172 z)))) (c444 z)) (c2 z))) (c491 z))
lemma c493 : Ban A (2181038096,34359738368) := (r 2 (r 26 (r 5 (c44 z) (r 32 (c10 z) (r 6 (r 30 (r 3 (c325 z) (c457 z)) (c57 z)) (c55 z)))) (c456 z)) (c477 z))
lemma c494 : Ban A (0,2330964650885120) := (r 22 (c483 z) (r 23 (r 50 (r 24 (c181 z) (r 25 (r 18 (c0 z) (r 44 (c183 z) (r 27 (r 31 (r 35 (c492 z) (r 2 (r 4 (c493 z) (r 3 (r 29 (c28 z) (r 34 (r 7 (c72 z) (r 1 (c3 z) (r 8 (c74 z) (r 28 (c26 z) (r 30 (r 5 (c447 z) (r 6 (r 33 (r 26 (c64 z) (r 32 (c58 z) (r 0 (r 9 (r 10 (c448 z) (r 37 (r 36 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 48 (r 16 (c488 z) (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 47 (c16 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 17 (r 21 (r 41 (r 49 (c311 z) (c176 z)) (c126 z)) (c164 z)) (c138 z)) (c132 z)))) (c160 z)))) (c136 z)))) (c170 z)) (c1 z))) (c450 z))) (c449 z)) (c91 z)) (c47 z))) (c79 z)) (c9 z)))) (c81 z)) (c445 z))) (c43 z)))))) (c319 z))) (c444 z))) (c477 z))) (c426 z)) (c148 z)))) (c190 z))) (c392 z)) (c172 z)))
lemma c495 : Ban A (0,2322168557862912) := (r 22 (c483 z) (r 50 (r 48 (r 16 (c488 z) (r 19 (r 45 (c150 z) (r 15 (r 43 (r 17 (c143 z) (r 18 (c0 z) (r 27 (r 42 (r 44 (c212 z) (c146 z)) (c136 z)) (c145 z)))) (c494 z)) (c132 z))) (c1 z))) (c170 z)) (c392 z)))
lemma c496 : Ban A (8796093022220,2251799880794160) := (r 31 (r 25 (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 7 (c72 z) (r 6 (r 28 (c26 z) (r 30 (r 32 (c58 z) (r 0 (r 1 (c3 z) (r 8 (c378 z) (r 9 (r 10 (c448 z) (r 37 (r 36 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 46 (r 20 (c152 z) (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 16 (r 17 (c137 z) (r 18 (c0 z) (r 27 (r 47 (c16 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 21 (r 22 (c163 z) (r 44 (r 23 (c183 z) (r 24 (c185 z) (r 33 (r 41 (r 48 (c141 z) (r 49 (c309 z) (c192 z))) (c126 z)) (c81 z)))) (c146 z))) (c158 z)) (c134 z)))) (c160 z))) (c145 z)))) (c136 z))) (c392 z)))) (c495 z)) (c1 z))) (c450 z))) (c449 z)) (c91 z)) (c47 z))) (c79 z)))) (c9 z))) (c43 z))) (c445 z))) (c319 z)))) (c368 z)) (c45 z))
lemma c497 : Ban A (70368746340352,8796093022208) := (r 22 (c163 z) (r 23 (r 49 (r 17 (c207 z) (r 48 (c167 z) (c144 z))) (c176 z)) (c172 z)))
lemma c498 : Ban A (12,2251799880794160) := (r 31 (r 25 (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 7 (c72 z) (r 6 (r 28 (c26 z) (r 30 (r 32 (c58 z) (r 0 (r 1 (c3 z) (r 8 (c378 z) (r 9 (r 10 (c448 z) (r 37 (r 36 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 46 (r 20 (c152 z) (r 43 (c496 z) (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 16 (r 21 (c497 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 18 (c0 z) (r 47 (r 27 (c16 z) (r 17 (r 48 (c139 z) (r 22 (r 44 (r 23 (c183 z) (r 24 (c185 z) (r 33 (r 41 (r 49 (c308 z) (c192 z)) (c126 z)) (c81 z)))) (c148 z)) (c166 z))) (c145 z))) (c158 z))) (c134 z)))) (c156 z))) (c136 z))) (c392 z))))) (c495 z)) (c1 z))) (c450 z))) (c449 z)) (c91 z)) (c47 z))) (c79 z)))) (c9 z))) (c43 z))) (c445 z))) (c319 z)))) (c368 z)) (c45 z))
lemma c499 : Ban A (12,2251799813685296) := (r 19 (r 46 (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 16 (r 18 (c0 z) (r 31 (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 26 (r 6 (c369 z) (r 7 (c72 z) (r 25 (c445 z) (r 24 (r 44 (c185 z) (r 17 (r 20 (c152 z) (r 15 (r 0 (c370 z) (r 1 (c3 z) (r 27 (r 47 (r 49 (r 40 (c269 z) (r 21 (r 22 (c163 z) (r 23 (c181 z) (r 43 (c137 z) (c172 z)))) (c156 z))) (c194 z)) (c15 z)) (c13 z)))) (c134 z))) (c146 z))) (c190 z))))) (c498 z)) (c319 z)))) (c45 z))) (c136 z))) (c392 z))) (c495 z)) (c1 z))
lemma c500 : Ban A (8,38688260368) := (r 26 (r 0 (r 31 (c370 z) (c371 z)) (c7 z)) (c11 z))
lemma c501 : Ban A (20401094688,34896609538) := (r 6 (c52 z) (r 7 (c72 z) (r 32 (c56 z) (r 37 (c50 z) (c229 z)))))
lemma c502 : Ban A (12,2251799813685264) := (r 5 (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 28 (c26 z) (r 30 (r 6 (c52 z) (r 8 (c424 z) (r 1 (c3 z) (r 31 (c501 z) (r 7 (r 32 (c56 z) (r 25 (r 33 (r 0 (c199 z) (r 26 (c371 z) (c9 z))) (c81 z)) (c500 z))) (c69 z)))))) (c43 z))) (c319 z)))) (c499 z))
lemma c503 : Ban A (0,2251799847239680) := (r 19 (r 46 (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 15 (r 24 (r 18 (c0 z) (r 44 (c185 z) (r 27 (r 20 (c152 z) (r 16 (r 17 (r 43 (c137 z) (r 21 (c497 z) (r 40 (r 47 (r 49 (c269 z) (c194 z)) (c158 z)) (c156 z)))) (c146 z)) (c136 z))) (c148 z)))) (c190 z)) (c134 z))) (c392 z))) (c495 z)) (c1 z))
lemma c504 : Ban A (70368777797632,2147483648) := (r 18 (c0 z) (r 27 (c426 z) (r 17 (r 19 (r 20 (c152 z) (r 47 (c353 z) (r 21 (r 22 (c163 z) (r 43 (c137 z) (r 23 (r 49 (c207 z) (c176 z)) (c172 z)))) (c158 z)))) (c1 z)) (c145 z))))
lemma c505 : Ban A (4,2251799813685264) := (r 3 (c502 z) (c444 z))
lemma c506 : Ban A (32,2251799813685504) := (r 19 (r 46 (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 16 (r 25 (r 31 (r 4 (c44 z) (r 2 (c505 z) (r 3 (c475 z) (r 35 (r 37 (c50 z) (r 10 (c327 z) (r 30 (r 6 (c52 z) (r 34 (c352 z) (r 7 (r 1 (r 0 (c401 z) (r 32 (c56 z) (r 26 (r 33 (c66 z) (r 9 (r 29 (r 36 (c88 z) (c204 z)) (c29 z)) (c77 z))) (c9 z)))) (c2 z)) (c436 z)))) (c39 z)))) (c477 z))))) (c504 z)) (c503 z)) (c136 z))) (c392 z))) (c495 z)) (c1 z))
lemma c507 : Ban A (0,2392537302040844) := (r 34 (c352 z) (r 31 (r 25 (r 1 (r 0 (c401 z) (r 7 (r 5 (c506 z) (r 26 (c329 z) (r 35 (r 4 (c467 z) (r 30 (r 32 (r 6 (c58 z) (r 33 (r 9 (c82 z) (r 29 (r 36 (r 10 (c90 z) (r 37 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 46 (r 20 (c152 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 15 (r 16 (r 21 (r 43 (r 17 (c137 z) (r 18 (c0 z) (r 22 (c163 z) (r 24 (c485 z) (r 49 (r 23 (c177 z) (r 27 (r 28 (r 41 (r 44 (r 48 (c167 z) (c300 z)) (c146 z)) (c126 z)) (c27 z)) (c17 z))) (c192 z)))))) (c497 z)) (c158 z)) (c136 z)) (c134 z))) (c392 z))))) (c160 z))) (c495 z)) (c1 z))) (c473 z))) (c472 z)) (c47 z))) (c471 z)) (c29 z))) (c65 z))) (c9 z)) (c39 z))) (c31 z)))) (c71 z))) (c2 z)) (c503 z)) (c75 z)))
lemma c508 : Ban A (0,2392537302040840) := (r 34 (c352 z) (r 7 (r 5 (c506 z) (r 25 (r 26 (c329 z) (r 1 (r 2 (r 28 (c20 z) (r 4 (r 31 (c456 z) (c75 z)) (c37 z))) (c507 z)) (c2 z))) (c503 z))) (c71 z)))
lemma c509 : Ban A (0,2392537302040832) := (r 5 (c506 z) (r 3 (r 1 (c3 z) (r 27 (r 25 (r 2 (r 35 (c490 z) (r 31 (r 4 (c493 z) (c499 z)) (c426 z))) (c430 z)) (c503 z)) (c19 z))) (c508 z)))
lemma c510 : Ban A (2181038352,0) := (r 7 (c68 z) (r 35 (r 26 (r 34 (c74 z) (r 3 (c338 z) (r 1 (r 36 (c460 z) (c328 z)) (c2 z)))) (c399 z)) (c493 z)))
lemma c511 : Ban A (0,2392537302040576) := (r 8 (r 19 (r 46 (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 16 (r 25 (r 31 (r 34 (c74 z) (r 3 (c338 z) (r 1 (r 20 (c152 z) (r 21 (r 43 (r 17 (c137 z) (r 18 (c0 z) (r 27 (r 0 (c12 z) (r 4 (c510 z) (r 2 (c444 z) (r 7 (c68 z) (r 35 (r 6 (r 30 (r 5 (c52 z) (r 9 (c78 z) (r 29 (r 26 (r 36 (r 10 (c90 z) (r 37 (r 33 (c80 z) (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 22 (c163 z) (r 24 (c485 z) (r 49 (r 23 (c177 z) (r 28 (r 32 (c10 z) (r 41 (r 44 (r 48 (c167 z) (c314 z)) (c146 z)) (c126 z))) (c27 z))) (c192 z)))) (c134 z)))) (c160 z))) (c434 z))) (c433 z))) (c47 z))) (c469 z)) (c399 z)) (c29 z)))) (c39 z)) (c436 z)) (c477 z)))))) (c145 z)))) (c497 z)) (c158 z))) (c2 z)))) (c504 z)) (c503 z)) (c136 z))) (c392 z))) (c495 z)) (c1 z)) (c509 z))
lemma c512 : Ban A (68719476992,2251799813685264) := (r 25 (r 2 (c505 z) (r 3 (c475 z) (r 1 (r 47 (r 0 (c14 z) (r 27 (c18 z) (r 31 (r 7 (c68 z) (r 35 (r 34 (c352 z) (r 6 (r 30 (r 5 (c52 z) (r 9 (c78 z) (r 29 (r 10 (c90 z) (r 37 (r 33 (c80 z) (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 46 (r 20 (c152 z) (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 16 (r 18 (c0 z) (r 17 (r 43 (c137 z) (r 21 (c497 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 44 (r 23 (c183 z) (r 22 (r 24 (c185 z) (r 26 (r 28 (r 32 (c10 z) (r 41 (r 48 (c139 z) (r 49 (c313 z) (c192 z))) (c126 z))) (c37 z)) (c399 z))) (c172 z))) (c148 z)) (c134 z)))) (c156 z)))) (c145 z))) (c136 z))) (c392 z)))) (c495 z)) (c1 z))) (c434 z))) (c433 z))) (c47 z))) (c29 z)))) (c39 z)) (c436 z))) (c31 z))) (c351 z)))) (c511 z)) (c2 z)))) (c503 z))
lemma c513 : Ban A (68719476736,2251799813685264) := (r 25 (r 2 (c505 z) (r 3 (c475 z) (r 1 (r 47 (r 0 (c14 z) (r 8 (c512 z) (r 5 (c506 z) (r 30 (r 34 (c352 z) (r 7 (r 26 (c329 z) (r 32 (r 6 (c58 z) (r 29 (r 9 (c88 z) (r 10 (c90 z) (r 37 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 46 (r 20 (c152 z) (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 16 (r 18 (c0 z) (r 27 (c18 z) (r 17 (r 43 (c137 z) (r 21 (c497 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 15 (r 44 (r 23 (c183 z) (r 22 (r 24 (c185 z) (r 28 (r 31 (r 33 (r 35 (r 41 (r 48 (c139 z) (r 49 (c299 z) (c192 z))) (c126 z)) (c31 z)) (c77 z)) (c45 z)) (c37 z))) (c172 z))) (c148 z)) (c134 z)))) (c156 z)))) (c145 z)))) (c136 z))) (c392 z)))) (c495 z)) (c1 z))) (c473 z))) (c472 z)) (c47 z)))) (c29 z))) (c9 z))) (c71 z))) (c39 z))))) (c511 z)) (c2 z)))) (c503 z))
lemma c514 : Ban A (0,2251799880794128) := (r 2 (c505 z) (r 25 (r 3 (c475 z) (r 35 (r 47 (r 1 (r 27 (c18 z) (r 31 (r 8 (c399 z) (r 5 (c506 z) (r 30 (r 0 (c14 z) (r 32 (r 6 (c58 z) (r 33 (r 9 (c82 z) (r 36 (c513 z) (r 10 (r 37 (r 11 (c92 z) (r 34 (c352 z) (r 39 (c96 z) (c252 z)))) (c47 z)) (c87 z)))) (c65 z))) (c9 z))) (c39 z)))) (c353 z))) (c2 z)) (c511 z)) (c31 z))) (c503 z)))
lemma c515 : Ban A (0,2251799813685264) := (r 2 (c505 z) (r 25 (r 3 (c475 z) (r 36 (c513 z) (r 35 (r 26 (r 7 (r 47 (r 1 (r 27 (c18 z) (r 31 (r 8 (c68 z) (r 33 (c66 z) (r 9 (r 29 (r 10 (c84 z) (c204 z)) (c29 z)) (c77 z)))) (c353 z))) (c2 z)) (c511 z)) (c469 z)) (c514 z)) (c31 z)))) (c503 z)))
lemma c516 : Ban A (0,2251799813685248) := (r 4 (r 19 (r 46 (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 16 (r 25 (r 31 (r 35 (r 3 (c490 z) (r 34 (c333 z) (r 6 (r 26 (r 7 (c60 z) (r 8 (c510 z) (c71 z))) (c467 z)) (c466 z)))) (c493 z)) (c504 z)) (c503 z)) (c136 z))) (c392 z))) (c495 z)) (c1 z)) (c515 z))
lemma c517 : Ban A (2214592528,264) := (r 34 (c352 z) (r 7 (r 5 (c44 z) (r 25 (c329 z) (r 6 (c60 z) (r 28 (c442 z) (r 33 (c66 z) (r 37 (c48 z) (r 0 (r 32 (c8 z) (c55 z)) (c231 z)))))))) (c71 z)))
lemma c518 : Ban A (36574330896,8) := (r 5 (c44 z) (r 8 (r 7 (c68 z) (r 25 (c510 z) (r 9 (c78 z) (r 34 (c333 z) (r 1 (r 36 (c460 z) (r 29 (r 2 (c32 z) (r 28 (r 30 (c42 z) (r 33 (c80 z) (r 0 (r 32 (c8 z) (c57 z)) (c200 z)))) (c27 z))) (c89 z))) (c2 z)))))) (c517 z)))
lemma c519 : Ban A (34426847250,19327352864) := (r 8 (r 9 (c78 z) (r 7 (r 6 (c60 z) (r 30 (r 28 (c42 z) (r 2 (r 29 (c32 z) (r 10 (r 32 (r 36 (r 37 (c264 z) (c51 z)) (c89 z)) (c55 z)) (c85 z))) (c27 z))) (c53 z))) (c73 z))) (c75 z))
lemma c520 : Ban A (32,139854872648) := (r 30 (r 32 (c56 z) (c198 z)) (c41 z))
lemma c521 : Ban A (73618423810,137438953472) := (r 10 (c90 z) (r 11 (r 39 (c273 z) (c97 z)) (c93 z)))
lemma c522 : Ban A (554117891074,68719476736) := (r 11 (c94 z) (r 12 (r 38 (c284 z) (c105 z)) (c101 z)))
lemma c523 : Ban A (279239985154,549755813888) := (r 12 (c102 z) (r 13 (r 41 (c292 z) (c113 z)) (c109 z)))
lemma c524 : Ban A (2199023259648,274877906944) := (r 13 (c110 z) (r 14 (r 51 (c125 z) (c516 z)) (c115 z)))
lemma c525 : Ban A (4362076162,2473901178880) := (r 15 (r 40 (r 51 (c294 z) (c126 z)) (c120 z)) (c122 z))
lemma c526 : Ban A (70368744177666,1099511660544) := (r 19 (r 42 (c153 z) (r 16 (r 18 (c0 z) (r 20 (c152 z) (r 47 (r 27 (c18 z) (r 17 (r 21 (r 43 (c137 z) (c497 z)) (c156 z)) (c145 z))) (c160 z)))) (c130 z))) (c1 z))
lemma c527 : Ban A (8796093087746,1099545214976) := (r 46 (c526 z) (r 48 (c141 z) (r 22 (r 49 (c175 z) (r 24 (r 17 (c137 z) (r 18 (c0 z) (r 44 (r 23 (c171 z) (r 27 (r 47 (c18 z) (r 50 (c185 z) (c254 z))) (c145 z))) (c146 z)))) (c188 z))) (c170 z))))
lemma c528 : Ban A (0,70368744275968) := (r 18 (c0 z) (r 19 (r 42 (r 20 (c151 z) (r 45 (r 50 (c150 z) (c205 z)) (c132 z))) (c130 z)) (c1 z)))
lemma c529 : Ban A (0,1143492092887040) := (r 18 (c0 z) (r 17 (r 19 (r 23 (r 24 (r 27 (r 45 (c209 z) (c149 z)) (c148 z)) (c186 z)) (c184 z)) (c1 z)) (c146 z)))
lemma c530 : Ban A (17592202821632,8796093022208) := (r 23 (c179 z) (r 49 (r 50 (c185 z) (r 51 (c191 z) (c392 z))) (c178 z)))
lemma c531 : Ban A (0,1206164289257472) := (r 20 (r 44 (r 24 (c530 z) (r 23 (r 49 (r 22 (c173 z) (r 16 (r 47 (r 21 (c157 z) (c164 z)) (c391 z)) (c528 z))) (c188 z)) (c182 z))) (c529 z)) (c388 z))
lemma c532 : Ban A (34426847248,8) := (r 1 (r 31 (c518 z) (r 34 (c333 z) (r 7 (r 6 (c60 z) (r 5 (r 37 (c46 z) (r 28 (r 30 (c42 z) (r 32 (r 2 (c20 z) (r 29 (r 36 (c521 z) (r 8 (r 9 (c78 z) (r 10 (r 39 (c522 z) (r 11 (r 38 (c523 z) (r 12 (r 41 (c524 z) (r 14 (r 51 (r 15 (c123 z) (r 13 (r 40 (c116 z) (r 46 (c526 z) (r 16 (r 19 (r 25 (c414 z) (r 43 (c527 z) (r 50 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 18 (c0 z) (r 47 (r 27 (c18 z) (r 44 (r 23 (c183 z) (r 24 (c185 z) (r 48 (r 22 (c482 z) (c488 z)) (c242 z)))) (c148 z))) (c160 z)))) (c134 z))) (c531 z)))) (c1 z)) (c528 z)))) (c114 z))) (c516 z)) (c525 z))) (c107 z))) (c99 z))) (c87 z))) (c75 z))) (c29 z))) (c59 z))) (c520 z))) (c519 z))) (c73 z)))) (c2 z))
lemma c533 : Ban A (34426847248,0) := (r 3 (r 1 (c3 z) (r 2 (c30 z) (r 28 (c36 z) (c21 z)))) (c532 z))
lemma c534 : Ban A (17592186044416,114349234487296) := (r 19 (r 42 (r 20 (c151 z) (r 22 (r 48 (c482 z) (r 17 (r 27 (c147 z) (c242 z)) (c144 z))) (c172 z))) (c134 z)) (c1 z))
lemma c535 : Ban A (562949954502656,360639855853568) := (r 17 (r 16 (r 22 (r 51 (r 14 (c123 z) (r 21 (r 27 (c397 z) (r 40 (c155 z) (r 41 (c127 z) (r 47 (c157 z) (c290 z))))) (c168 z))) (c409 z)) (c170 z)) (c142 z)) (c144 z))
lemma c536 : Ban A (134217728,3298570551298) := (r 0 (r 47 (c16 z) (c162 z)) (c295 z))
lemma c537 : Ban A (1143509339930644,79164887531522) := (r 3 (r 30 (c38 z) (r 23 (c183 z) (r 19 (r 45 (c150 z) (r 15 (r 42 (c129 z) (r 20 (r 49 (r 48 (r 17 (c139 z) (r 18 (c0 z) (r 27 (r 22 (r 21 (c165 z) (r 51 (r 14 (c123 z) (r 41 (c127 z) (r 40 (r 47 (c159 z) (r 0 (r 32 (c8 z) (r 5 (r 6 (c286 z) (c59 z)) (c57 z))) (c15 z))) (c536 z)))) (c190 z))) (c172 z)) (c145 z)))) (c535 z)) (c188 z)) (c154 z))) (c534 z))) (c1 z)))) (c2 z))
lemma c538 : Ban A (1125917153886228,79164887531522) := (r 18 (c0 z) (r 44 (c537 z) (r 17 (r 48 (c139 z) (r 22 (r 23 (r 49 (c173 z) (c188 z)) (c180 z)) (c170 z))) (c146 z))))
lemma c539 : Ban A (1125899974017040,79165122412546) := (r 2 (r 3 (r 30 (c38 z) (r 34 (r 25 (r 32 (c10 z) (r 5 (r 6 (r 0 (c4 z) (r 27 (r 47 (c214 z) (c15 z)) (c13 z))) (c59 z)) (c57 z))) (c538 z)) (c25 z))) (c2 z)) (c21 z))
lemma c540 : Ban A (1125899940397072,8830452760576) := (r 51 (r 49 (c193 z) (r 23 (r 18 (c0 z) (r 31 (c493 z) (r 27 (c426 z) (r 44 (c183 z) (c148 z))))) (c178 z))) (c516 z))
lemma c541 : Ban A (562949953454080,360639855853568) := (r 20 (c535 z) (r 16 (r 42 (c129 z) (c154 z)) (c142 z)))
lemma c542 : Ban A (281474981036032,35184372088832) := (r 16 (c139 z) (r 42 (c482 z) (c136 z)))
lemma c543 : Ban A (562949953454080,290271245893632) := (r 51 (r 14 (c123 z) (r 19 (r 46 (r 20 (c152 z) (r 22 (r 21 (c163 z) (r 41 (c127 z) (c280 z))) (c172 z))) (c541 z)) (c1 z))) (c503 z))
lemma c544 : Ban A (1125899906842624,8796277571584) := (r 18 (c0 z) (r 44 (r 23 (c183 z) (r 22 (r 19 (r 45 (c150 z) (r 17 (r 48 (c542 z) (r 49 (r 15 (c543 z) (r 42 (r 20 (c151 z) (r 46 (c153 z) (c242 z))) (c134 z))) (c188 z))) (c145 z))) (c1 z)) (c172 z))) (c148 z)))
lemma c545 : Ban A (562950087639040,290271086510080) := (r 16 (r 17 (r 44 (c147 z) (r 23 (r 22 (c173 z) (r 21 (r 46 (c207 z) (c170 z)) (c166 z))) (c180 z))) (c144 z)) (c142 z))
lemma c546 : Ban A (201359362,34603008) := (r 0 (c12 z) (r 32 (r 47 (c18 z) (r 40 (r 51 (c294 z) (c503 z)) (c160 z))) (c7 z)))
lemma c547 : Ban A (1099580866576,2) := (r 3 (r 28 (c36 z) (r 2 (r 30 (c38 z) (r 47 (c161 z) (r 0 (r 32 (c8 z) (r 5 (r 6 (r 34 (r 51 (c286 z) (c511 z)) (c338 z)) (c59 z)) (c57 z))) (c15 z)))) (c21 z))) (c2 z))
lemma c548 : Ban A (1407375084879888,37748736) := (r 16 (c488 z) (r 19 (r 45 (c150 z) (r 15 (r 42 (r 20 (c151 z) (r 1 (c546 z) (r 18 (c0 z) (r 46 (c153 z) (r 21 (r 40 (c547 z) (r 43 (c486 z) (r 17 (r 44 (c147 z) (r 0 (r 47 (c16 z) (c160 z)) (c222 z))) (c138 z)))) (c164 z)))))) (c136 z)) (c132 z))) (c1 z)))
lemma c549 : Ban A (1125899973951504,8796109799426) := (r 35 (c533 z) (r 25 (c540 z) (r 27 (r 49 (r 48 (r 22 (r 23 (c173 z) (r 44 (r 3 (r 34 (r 28 (c36 z) (r 2 (r 46 (c169 z) (r 16 (c537 z) (r 42 (c482 z) (r 19 (r 45 (c150 z) (c136 z)) (c1 z))))) (c21 z))) (c338 z)) (c2 z)) (c180 z))) (c548 z)) (c545 z)) (c188 z)) (c544 z))))
lemma c550 : Ban A (1125899973951504,8796109799424) := (r 1 (r 35 (c533 z) (r 25 (c540 z) (r 27 (r 49 (r 48 (r 22 (r 23 (c173 z) (r 44 (r 46 (c169 z) (r 19 (r 45 (c150 z) (r 15 (r 0 (c12 z) (r 32 (r 21 (c165 z) (r 47 (c18 z) (r 40 (r 51 (c294 z) (c516 z)) (c162 z)))) (c7 z))) (c534 z))) (c1 z))) (c180 z))) (c548 z)) (c545 z)) (c188 z)) (c544 z)))) (c549 z))
lemma c551 : Ban A (598134334062592,70368744177664) := (r 19 (r 42 (c133 z) (r 20 (r 21 (c224 z) (r 22 (c173 z) (c164 z))) (c154 z))) (c1 z))
lemma c552 : Ban A (316659357351936,184549376) := (r 51 (r 14 (c123 z) (r 19 (r 49 (r 46 (r 20 (c152 z) (r 21 (c167 z) (r 41 (c127 z) (c280 z)))) (c551 z)) (c188 z)) (c1 z))) (c190 z))
lemma c553 : Ban A (67141648,8796109799424) := (r 35 (c533 z) (r 18 (c0 z) (r 50 (c550 z) (r 45 (r 16 (c131 z) (r 17 (r 44 (r 27 (c147 z) (r 48 (r 23 (r 25 (r 0 (c4 z) (r 47 (r 31 (c493 z) (c353 z)) (c17 z))) (c552 z)) (c182 z)) (c142 z))) (c186 z)) (c138 z))) (c149 z)))))
lemma c554 : Ban A (100663312,0) := (r 35 (c533 z) (r 31 (c493 z) (r 8 (r 0 (c4 z) (r 27 (c426 z) (r 47 (c347 z) (c17 z)))) (c371 z))))
lemma c555 : Ban A (1140850704,6442450952) := (r 34 (c352 z) (r 7 (r 6 (c60 z) (r 5 (c348 z) (c55 z))) (c73 z)))
lemma c556 : Ban A (67108880,140737622573056) := (r 1 (r 3 (c3 z) (r 0 (r 32 (c8 z) (r 35 (c533 z) (r 2 (r 28 (c20 z) (r 30 (r 31 (r 5 (c44 z) (r 6 (r 33 (c64 z) (r 9 (r 29 (c232 z) (c35 z)) (c83 z))) (c55 z))) (c555 z)) (c41 z))) (c31 z)))) (c17 z))) (c19 z))
lemma c557 : Ban A (2214592528,64) := (r 5 (c44 z) (r 30 (r 3 (c38 z) (r 8 (r 32 (r 0 (c8 z) (r 25 (c554 z) (r 28 (c442 z) (r 35 (c533 z) (r 34 (c323 z) (r 37 (c48 z) (r 9 (r 7 (c68 z) (r 33 (c76 z) (c63 z))) (c249 z)))))))) (c55 z)) (c517 z))) (c53 z)))
lemma c558 : Ban A (2214592528,0) := (r 6 (r 34 (c369 z) (r 35 (c533 z) (r 29 (r 3 (c320 z) (r 1 (r 2 (r 28 (c20 z) (r 30 (c457 z) (c41 z))) (c477 z)) (c2 z))) (c319 z)))) (c557 z))
lemma c559 : Ban A (67108880,17179869184) := (r 3 (c338 z) (r 1 (r 35 (c532 z) (r 2 (r 28 (c20 z) (r 30 (r 31 (c558 z) (r 32 (r 5 (c56 z) (r 7 (r 33 (c66 z) (r 9 (r 29 (r 37 (c256 z) (c51 z)) (c35 z)) (c83 z))) (c73 z))) (c555 z))) (c41 z))) (c31 z))) (c2 z)))
lemma c560 : Ban A (4362076224,1107296384) := (r 0 (c8 z) (r 5 (c54 z) (r 33 (c64 z) (c200 z))))
lemma c561 : Ban A (351843720888320,140737488355328) := (r 19 (r 20 (c152 z) (r 21 (c167 z) (c158 z))) (c1 z))
lemma c562 : Ban A (281475043819536,140737488388096) := (r 46 (c561 z) (r 34 (r 35 (c533 z) (r 3 (r 1 (c3 z) (r 28 (c36 z) (r 16 (r 17 (c139 z) (r 18 (c0 z) (r 44 (r 43 (c141 z) (r 24 (c530 z) (r 50 (c539 z) (r 20 (r 25 (c554 z) (r 40 (r 21 (c155 z) (r 22 (r 23 (r 49 (c173 z) (c188 z)) (c182 z)) (c164 z))) (c531 z))) (c388 z))))) (c146 z)))) (c528 z)))) (c323 z))) (c559 z)))
lemma c563 : Ban A (7340032,140737521942528) := (r 19 (r 46 (c152 z) (r 16 (r 42 (c151 z) (r 45 (r 50 (c150 z) (r 40 (c155 z) (r 43 (r 17 (c137 z) (r 18 (c0 z) (r 23 (c171 z) (r 49 (c175 z) (c254 z))))) (c531 z)))) (c134 z))) (c528 z))) (c1 z))
lemma c564 : Ban A (1134696004124672,33554432) := (r 17 (c137 z) (r 18 (c0 z) (r 44 (r 24 (c185 z) (r 49 (c175 z) (c188 z))) (c146 z))))
lemma c565 : Ban A (201326608,70368744210432) := (r 25 (c554 z) (r 34 (r 16 (r 35 (c533 z) (r 3 (r 1 (c3 z) (r 28 (c36 z) (r 2 (r 30 (c38 z) (r 31 (c558 z) (r 8 (r 7 (c70 z) (r 6 (r 32 (c560 z) (r 0 (r 47 (c16 z) (r 48 (c562 z) (r 22 (r 21 (r 20 (c563 z) (r 50 (r 43 (c564 z) (r 24 (r 23 (c181 z) (r 51 (r 49 (c191 z) (c178 z)) (c495 z))) (c538 z))) (c388 z))) (c168 z)) (c170 z)))) (c7 z))) (c424 z))) (c371 z)))) (c21 z)))) (c323 z))) (c528 z)) (c559 z)))
lemma c566 : Ban A (17592202821632,4194304) := (r 23 (c179 z) (r 49 (r 50 (c185 z) (r 51 (c191 z) (c392 z))) (c174 z)))
lemma c567 : Ban A (201326608,32768) := (r 19 (r 46 (r 20 (c152 z) (r 25 (c554 z) (r 34 (r 35 (c533 z) (r 3 (r 30 (c38 z) (r 31 (c558 z) (r 8 (r 7 (c70 z) (r 1 (c3 z) (r 28 (c36 z) (r 2 (r 6 (r 32 (c560 z) (r 0 (r 47 (c16 z) (r 21 (r 22 (c163 z) (r 42 (c153 z) (r 45 (r 50 (c150 z) (r 44 (r 24 (c566 z) (r 23 (r 16 (r 43 (r 49 (c177 z) (c188 z)) (c497 z)) (c130 z)) (c182 z))) (c529 z))) (c134 z)))) (c158 z))) (c7 z))) (c424 z)) (c21 z))))) (c371 z)))) (c323 z))) (c559 z)))) (c565 z)) (c1 z))
lemma c568 : Ban A (201326608,16777216) := (r 15 (r 51 (r 14 (c123 z) (r 43 (r 25 (c554 z) (r 49 (r 23 (c177 z) (r 44 (r 17 (c147 z) (r 22 (c175 z) (r 41 (c127 z) (r 19 (r 50 (r 45 (c150 z) (r 48 (c548 z) (r 42 (r 16 (c129 z) (c140 z)) (c225 z)))) (c182 z)) (c1 z))))) (c180 z))) (c188 z))) (c553 z))) (c516 z)) (c567 z))
lemma c569 : Ban A (1134696016642048,4398046511104) := (r 19 (r 45 (c150 z) (r 16 (r 17 (c137 z) (r 18 (c0 z) (r 44 (c185 z) (c146 z)))) (c136 z))) (c1 z))
lemma c570 : Ban A (153124864,1125899906842624) := (r 18 (c0 z) (r 45 (r 16 (c131 z) (r 44 (r 17 (c147 z) (r 22 (r 48 (c165 z) (c140 z)) (c566 z))) (c318 z))) (c149 z)))
lemma c571 : Ban A (201326608,0) := (r 34 (r 35 (c533 z) (r 3 (r 1 (c3 z) (r 28 (c36 z) (r 2 (r 30 (c38 z) (r 31 (c558 z) (r 8 (r 7 (c70 z) (r 25 (c554 z) (r 6 (r 32 (c560 z) (r 5 (r 15 (r 51 (r 40 (c286 z) (r 14 (c123 z) (r 41 (c127 z) (r 21 (r 24 (r 50 (r 23 (c181 z) (r 49 (c191 z) (r 43 (r 19 (r 0 (r 47 (c16 z) (r 20 (r 42 (c151 z) (c569 z)) (c160 z))) (c7 z)) (c1 z)) (c178 z)))) (c570 z)) (c568 z)) (c536 z))))) (c516 z)) (c567 z)) (c57 z))) (c424 z)))) (c371 z)))) (c21 z)))) (c323 z))) (c559 z))
lemma c572 : Ban A (1125899906842624,167772160) := (r 18 (c0 z) (r 44 (r 24 (c185 z) (r 43 (r 49 (r 22 (c175 z) (r 19 (r 17 (r 16 (c137 z) (r 45 (c150 z) (r 42 (r 46 (c153 z) (r 48 (c143 z) (c170 z))) (c136 z)))) (c145 z)) (c1 z))) (c188 z)) (c544 z))) (c148 z)))
lemma c573 : Ban A (26388279197696,1125899940397056) := (r 22 (c356 z) (r 24 (c566 z) (r 23 (r 49 (c177 z) (c188 z)) (c182 z))))
lemma c574 : Ban A (67108880,0) := (r 19 (r 18 (c0 z) (r 27 (c571 z) (r 44 (r 25 (c554 z) (r 50 (c572 z) (r 17 (r 43 (c573 z) (r 24 (c530 z) (r 15 (c553 z) (r 23 (r 49 (r 22 (c173 z) (r 21 (r 47 (r 20 (c157 z) (r 46 (r 16 (c497 z) (r 42 (c153 z) (c130 z))) (c388 z))) (c556 z)) (c366 z))) (c188 z)) (c182 z))))) (c145 z)))) (c148 z)))) (c1 z))
lemma c575 : Ban A (35184382574592,8796093087744) := (r 48 (r 46 (c167 z) (r 22 (c165 z) (r 49 (r 17 (r 15 (c551 z) (c528 z)) (c138 z)) (c176 z)))) (c142 z))
lemma c576 : Ban A (879609310740480,153092096) := (r 22 (c173 z) (r 15 (r 25 (r 19 (r 50 (c150 z) (r 51 (c193 z) (c367 z))) (c1 z)) (c552 z)) (c366 z)))
lemma c577 : Ban A (1140850752,3298534899720) := (r 34 (c352 z) (r 4 (c559 z) (r 5 (c52 z) (r 7 (c60 z) (r 33 (c64 z) (r 2 (c444 z) (c268 z)))))))
lemma c578 : Ban A (52776633630720,8796109864960) := (r 17 (r 21 (c575 z) (r 48 (r 27 (c147 z) (r 49 (c576 z) (r 25 (r 0 (c4 z) (r 1 (r 3 (c3 z) (r 4 (c574 z) (r 2 (c444 z) (r 22 (r 42 (c482 z) (r 15 (r 19 (r 50 (c150 z) (r 51 (r 14 (c123 z) (r 41 (c127 z) (r 46 (c169 z) (r 20 (r 47 (r 40 (c159 z) (r 30 (r 6 (c577 z) (r 31 (r 35 (r 34 (c352 z) (r 7 (r 8 (c68 z) (r 33 (c66 z) (r 9 (r 29 (r 10 (c84 z) (r 36 (c88 z) (c204 z))) (c29 z)) (c77 z)))) (c436 z))) (c477 z)) (c353 z))) (c344 z))) (c17 z)) (c154 z))))) (c392 z))) (c1 z)) (c130 z))) (c176 z))))) (c13 z))) (c188 z)))) (c142 z))) (c138 z))
lemma c579 : Ban A (17592186241024,562949972328448) := (r 19 (r 27 (c147 z) (r 20 (r 48 (c139 z) (r 46 (c152 z) (c168 z))) (c261 z))) (c1 z))
lemma c580 : Ban A (52776558198784,571746065317888) := (r 19 (r 22 (r 25 (r 15 (c131 z) (r 17 (c579 z) (r 18 (c0 z) (r 27 (r 48 (r 51 (c245 z) (c192 z)) (c144 z)) (c145 z))))) (c188 z)) (c176 z)) (c1 z))
lemma c581 : Ban A (65536,1134696018739200) := (r 19 (r 18 (c0 z) (r 45 (r 15 (c131 z) (r 23 (r 44 (r 49 (r 22 (c173 z) (r 17 (c366 z) (r 20 (r 46 (c152 z) (c164 z)) (c221 z)))) (c580 z)) (c186 z)) (c182 z))) (c149 z))) (c1 z))
lemma c582 : Ban A (67108864,1134696016642048) := (r 18 (c0 z) (r 45 (r 23 (r 44 (r 16 (r 15 (c131 z) (r 42 (c135 z) (r 21 (r 46 (c497 z) (r 20 (r 40 (c155 z) (r 25 (r 0 (c4 z) (r 47 (c157 z) (r 27 (r 17 (c147 z) (r 22 (r 48 (c165 z) (c144 z)) (c391 z))) (c17 z)))) (c531 z))) (c154 z))) (c581 z)))) (c578 z)) (c186 z)) (c182 z)) (c149 z)))
lemma c583 : Ban A (26388379860992,4194304) := (r 0 (c4 z) (r 27 (c147 z) (r 1 (r 3 (c3 z) (r 4 (c554 z) (r 2 (c444 z) (r 48 (c143 z) (r 46 (r 21 (r 47 (r 40 (c161 z) (r 15 (r 51 (r 14 (c123 z) (r 41 (c127 z) (r 30 (r 6 (c577 z) (r 31 (r 35 (r 34 (c352 z) (r 7 (r 8 (c68 z) (r 33 (c66 z) (r 9 (r 29 (r 10 (c84 z) (r 36 (c88 z) (c204 z))) (c29 z)) (c77 z)))) (c436 z))) (c477 z)) (c353 z))) (c344 z)))) (c516 z)) (c526 z))) (c17 z)) (c166 z)) (c170 z)))))) (c13 z))))
lemma c584 : Ban A (281477226954752,6597069783040) := (r 0 (c4 z) (r 46 (c167 z) (r 20 (r 47 (c157 z) (r 1 (r 3 (c3 z) (r 4 (c554 z) (r 2 (c444 z) (r 40 (c155 z) (r 30 (r 6 (c577 z) (r 35 (r 34 (c352 z) (r 7 (r 8 (c68 z) (r 33 (c66 z) (r 9 (r 29 (r 10 (c84 z) (r 36 (c88 z) (c204 z))) (c29 z)) (c77 z)))) (c436 z))) (c477 z))) (c39 z)))))) (c15 z))) (c154 z))))
lemma c585 : Ban A (35184472784896,4325376) := (r 18 (c0 z) (r 27 (r 19 (r 50 (c150 z) (r 51 (r 41 (c127 z) (r 31 (r 14 (c123 z) (r 42 (c133 z) (r 16 (c131 z) (r 48 (r 21 (c584 z) (r 46 (r 20 (c152 z) (r 40 (r 47 (c281 z) (c561 z)) (c156 z))) (c164 z))) (c140 z))))) (c426 z))) (c365 z))) (c1 z)) (c145 z)))
lemma c586 : Ban A (8796093022208,6324224) := (r 48 (r 16 (c141 z) (r 19 (r 46 (r 42 (c153 z) (c130 z)) (c164 z)) (c1 z))) (c166 z))
lemma c587 : Ban A (105553286135808,32768) := (r 19 (r 42 (c153 z) (r 16 (r 20 (c152 z) (r 50 (c150 z) (r 51 (c255 z) (c390 z)))) (c130 z))) (c1 z))
lemma c588 : Ban A (67108864,1125899923619840) := (r 23 (r 43 (r 49 (c177 z) (r 25 (r 22 (c171 z) (r 44 (r 17 (c583 z) (r 18 (c0 z) (r 45 (r 15 (c585 z) (r 27 (r 21 (r 46 (c587 z) (r 16 (r 48 (c141 z) (c170 z)) (c528 z))) (c586 z)) (c145 z))) (c149 z)))) (c186 z))) (c188 z))) (c582 z)) (c182 z))
lemma c589 : Ban A (1125899906908160,70368748371968) := (r 48 (c488 z) (c170 z))
lemma c590 : Ban A (1143492130635776,0) := (r 23 (c183 z) (r 51 (r 43 (c210 z) (r 49 (c193 z) (c178 z))) (c516 z)))
lemma c591 : Ban A (140737624670208,562949970231297) := (r 1 (c18 z) (r 40 (c161 z) (c278 z)))
lemma c592 : Ban A (2248147072,8) := (r 6 (c60 z) (r 34 (c72 z) (r 4 (c466 z) (r 2 (c444 z) (r 8 (c68 z) (r 33 (c66 z) (r 35 (r 5 (r 37 (c50 z) (r 10 (c327 z) (r 9 (r 29 (r 36 (c88 z) (c204 z)) (c29 z)) (c77 z)))) (c329 z)) (c81 z))))))))
lemma c593 : Ban A (102825984,70368760987648) := (r 0 (c4 z) (r 51 (r 49 (c193 z) (r 18 (c0 z) (r 50 (r 22 (r 44 (c590 z) (r 27 (r 47 (c591 z) (r 1 (r 3 (c3 z) (r 4 (c554 z) (r 2 (c444 z) (r 31 (r 7 (c592 z) (r 35 (r 34 (c352 z) (r 6 (r 30 (r 5 (c52 z) (r 8 (r 9 (c78 z) (r 29 (r 36 (r 10 (c90 z) (r 37 (r 33 (c80 z) (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 19 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 17 (r 23 (r 28 (r 32 (c10 z) (r 41 (r 43 (c137 z) (r 48 (c165 z) (c306 z))) (c122 z))) (c37 z)) (c180 z)) (c146 z)))) (c160 z))) (c134 z))) (c1 z))) (c434 z))) (c433 z))) (c47 z))) (c469 z)) (c29 z))) (c71 z))) (c39 z)) (c436 z))) (c477 z))) (c426 z))))) (c15 z))) (c148 z))) (c589 z)) (c588 z)))) (c495 z)))
lemma c594 : Ban A (1125899911102464,281475027042304) := (r 49 (r 23 (c173 z) (r 43 (c564 z) (r 17 (r 27 (r 44 (c147 z) (c180 z)) (c572 z)) (c144 z)))) (c188 z))
lemma c595 : Ban A (69271552,70368760954880) := (r 50 (r 22 (r 48 (c165 z) (r 25 (r 0 (c4 z) (r 15 (r 42 (c129 z) (r 20 (r 47 (c157 z) (r 1 (r 3 (c3 z) (r 18 (c0 z) (r 44 (c590 z) (r 27 (r 31 (r 7 (c592 z) (r 34 (c352 z) (r 8 (r 51 (r 14 (c123 z) (r 41 (c127 z) (r 40 (c155 z) (r 4 (c574 z) (r 30 (r 6 (c577 z) (r 33 (r 2 (c444 z) (r 35 (c80 z) (c477 z))) (c63 z))) (c39 z)))))) (c495 z)) (c71 z)))) (c426 z)) (c148 z))))) (c15 z))) (c154 z))) (c593 z))) (c594 z))) (c589 z)) (c588 z))
lemma c596 : Ban A (1125899946688512,16842752) := (r 48 (c165 z) (r 43 (r 23 (c171 z) (r 44 (c590 z) (c180 z))) (c142 z)))
lemma c597 : Ban A (1125899942494208,70368761020416) := (r 22 (c596 z) (r 51 (r 49 (c193 z) (r 43 (r 48 (r 17 (c143 z) (r 18 (c0 z) (r 19 (r 45 (c150 z) (r 42 (r 15 (r 27 (c486 z) (c145 z)) (c528 z)) (c136 z))) (c1 z)))) (c170 z)) (c176 z))) (c495 z)))
lemma c598 : Ban A (2097152,2199056826371) := (r 47 (r 40 (c161 z) (c295 z)) (c15 z))
lemma c599 : Ban A (69206016,70368760954880) := (r 4 (c574 z) (r 16 (c595 z) (r 15 (r 50 (r 25 (c597 z) (r 19 (r 45 (c150 z) (r 42 (r 20 (c151 z) (r 27 (r 1 (c546 z) (r 3 (r 51 (r 14 (c123 z) (r 41 (c127 z) (r 0 (r 31 (c370 z) (r 6 (r 33 (c64 z) (r 5 (r 30 (c52 z) (r 7 (c60 z) (r 35 (c375 z) (r 34 (c417 z) (c338 z))))) (c45 z))) (c372 z))) (c598 z)))) (c495 z)) (c2 z))) (c572 z))) (c136 z))) (c1 z))) (c588 z)) (c528 z))))
lemma c600 : Ban A (69206016,16777216) := (r 19 (r 46 (r 42 (c153 z) (r 50 (r 45 (c150 z) (r 15 (r 51 (r 14 (c123 z) (r 16 (r 43 (r 17 (c137 z) (r 22 (c163 z) (r 18 (c0 z) (r 44 (r 23 (c183 z) (r 41 (c127 z) (r 48 (c167 z) (r 25 (r 49 (c193 z) (c174 z)) (c225 z))))) (c146 z))))) (c497 z)) (c136 z))) (c516 z)) (c134 z))) (c588 z))) (c599 z)) (c1 z))
lemma c601 : Ban A (167804928,3145728) := (r 40 (r 47 (r 51 (c281 z) (c516 z)) (c158 z)) (c156 z))
lemma c602 : Ban A (1125899941445632,2097152) := (r 19 (r 46 (c152 z) (r 48 (r 22 (r 45 (c150 z) (r 17 (c542 z) (r 18 (c0 z) (r 44 (c590 z) (c146 z))))) (c164 z)) (c168 z))) (c1 z))
lemma c603 : Ban A (33554432,52776561278976) := (r 19 (r 18 (c0 z) (r 27 (r 15 (c601 z) (r 42 (r 46 (c153 z) (r 16 (r 17 (r 48 (c139 z) (c168 z)) (c146 z)) (c132 z))) (c134 z))) (c148 z))) (c1 z))
lemma c604 : Ban A (1125899940397056,2097152) := (r 19 (r 45 (c150 z) (r 20 (c602 z) (r 44 (r 22 (c590 z) (r 23 (c183 z) (r 51 (r 49 (c193 z) (c174 z)) (c516 z)))) (c603 z)))) (c1 z))
lemma c605 : Ban A (1125899906842624,6291456) := (r 19 (r 48 (r 16 (c488 z) (r 45 (c150 z) (r 42 (r 46 (c153 z) (c164 z)) (c136 z)))) (c166 z)) (c1 z))
lemma c606 : Ban A (703687580188672,2199056957440) := (r 0 (c16 z) (r 1 (c18 z) (r 40 (c383 z) (c295 z))))
lemma c607 : Ban A (67108864,140737521909762) := (r 27 (r 4 (c571 z) (r 3 (r 0 (r 31 (c370 z) (r 6 (r 33 (c64 z) (r 5 (r 30 (c52 z) (r 7 (c60 z) (r 35 (c375 z) (r 34 (c417 z) (c338 z))))) (c45 z))) (c372 z))) (c15 z)) (c2 z))) (c19 z))
lemma c608 : Ban A (67108864,16777216) := (r 50 (r 21 (c600 z) (r 25 (c604 z) (r 27 (r 22 (r 49 (r 23 (c173 z) (r 44 (r 43 (c175 z) (r 48 (r 46 (c169 z) (r 19 (r 45 (c150 z) (r 15 (r 51 (r 14 (c123 z) (r 41 (c127 z) (r 17 (c147 z) (r 47 (c606 z) (r 1 (r 0 (c12 z) (r 40 (r 32 (c294 z) (c7 z)) (c162 z))) (c607 z)))))) (c516 z)) (c534 z))) (c1 z))) (c545 z))) (c180 z))) (c188 z)) (c605 z)) (c572 z)))) (c588 z))
lemma c609 : Ban A (281474993487872,70368746405888) := (r 18 (c0 z) (r 44 (r 43 (r 16 (c141 z) (r 23 (c179 z) (r 22 (r 49 (c175 z) (c208 z)) (c164 z)))) (c530 z)) (c146 z)))
lemma c610 : Ban A (281474997682176,2097152) := (r 46 (c169 z) (r 17 (r 19 (r 43 (c143 z) (r 51 (r 49 (c191 z) (r 23 (r 18 (c0 z) (r 44 (c530 z) (r 27 (r 45 (c209 z) (c542 z)) (c148 z)))) (c178 z))) (c483 z))) (c1 z)) (c609 z)))
lemma c611 : Ban A (1125899923619840,4398046511104) := (r 23 (c181 z) (r 43 (c569 z) (r 49 (r 51 (c191 z) (c516 z)) (c178 z))))
lemma c612 : Ban A (16777216,281474978807808) := (r 19 (r 46 (r 42 (c153 z) (r 50 (c611 z) (r 44 (r 43 (r 51 (r 25 (c189 z) (r 17 (c573 z) (r 18 (c0 z) (r 20 (c152 z) (r 22 (r 23 (c171 z) (r 49 (c191 z) (r 15 (r 16 (r 45 (c131 z) (c149 z)) (c140 z)) (c240 z)))) (c166 z)))))) (c516 z)) (c530 z)) (c318 z)))) (c168 z)) (c1 z))
lemma c613 : Ban A (16777216,2097152) := (r 48 (r 22 (c610 z) (r 51 (r 49 (c191 z) (r 23 (r 44 (c179 z) (r 50 (c181 z) (c318 z))) (c174 z))) (c516 z))) (c612 z))
lemma c614 : Ban A (8796109799424,17592186044416) := (r 18 (c0 z) (r 17 (r 16 (c137 z) (r 19 (r 50 (r 42 (r 46 (c153 z) (r 15 (r 51 (r 14 (c123 z) (r 20 (c151 z) (r 48 (c143 z) (r 22 (r 23 (c171 z) (r 25 (c189 z) (r 41 (c127 z) (r 49 (c175 z) (c244 z))))) (c170 z))))) (c516 z)) (c528 z))) (c569 z)) (c318 z)) (c1 z))) (c146 z)))
lemma c615 : Ban A (8796109799424,0) := (r 44 (r 50 (c185 z) (r 21 (r 51 (r 25 (c189 z) (r 17 (c573 z) (r 18 (c0 z) (r 27 (r 15 (c570 z) (r 23 (c179 z) (r 49 (c191 z) (r 20 (r 22 (r 47 (c157 z) (c563 z)) (c566 z)) (c357 z))))) (c145 z))))) (c516 z)) (c613 z))) (c614 z))
lemma c616 : Ban A (16777216,0) := (r 43 (c615 z) (r 44 (c530 z) (r 51 (r 49 (c191 z) (r 23 (r 50 (c181 z) (c318 z)) (c178 z))) (c516 z))))
lemma c617 : Ban A (33554432,144036023255042) := (r 21 (r 51 (r 24 (c189 z) (r 26 (c600 z) (r 0 (r 32 (c6 z) (c298 z)) (c15 z)))) (c126 z)) (c162 z))
lemma c618 : Ban A (2181038080,1073741832) := (r 4 (r 28 (r 35 (c484 z) (c493 z)) (c41 z)) (c39 z))
lemma c619 : Ban A (1125900041191424,13194139533312) := (r 24 (c611 z) (r 19 (r 45 (c150 z) (r 16 (r 48 (c139 z) (r 49 (c545 z) (r 25 (r 15 (r 51 (r 14 (c123 z) (r 21 (r 22 (r 46 (c163 z) (r 20 (r 40 (c155 z) (r 41 (c127 z) (r 47 (c157 z) (r 1 (r 3 (c3 z) (r 31 (r 30 (r 0 (c12 z) (r 26 (c608 z) (r 32 (r 6 (c58 z) (r 34 (c352 z) (r 4 (c466 z) (r 5 (c56 z) (r 2 (c444 z) (c276 z)))))) (c9 z)))) (c618 z)) (c426 z))) (c617 z))))) (c154 z))) (c176 z)) (c604 z))) (c516 z)) (c134 z)) (c188 z)))) (c136 z))) (c1 z)))
lemma c620 : Ban A (1125901014138882,26388279066640) := (r 18 (c0 z) (r 27 (r 0 (c12 z) (r 3 (c3 z) (r 2 (c444 z) (r 19 (r 17 (r 42 (r 46 (c153 z) (r 21 (r 24 (c616 z) (r 26 (c599 z) (r 32 (r 5 (c56 z) (r 6 (c58 z) (r 7 (r 31 (r 8 (c68 z) (r 33 (r 35 (r 9 (c82 z) (r 29 (r 36 (r 10 (c90 z) (r 37 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 20 (c151 z) (r 47 (c18 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 16 (r 15 (c129 z) (r 48 (c139 z) (r 22 (r 23 (r 28 (r 34 (c352 z) (r 41 (r 45 (c150 z) (r 51 (r 49 (c193 z) (c305 z)) (c515 z))) (c122 z))) (c37 z)) (c180 z)) (c170 z)))) (c597 z)))) (c160 z))))) (c473 z))) (c472 z)) (c47 z))) (c471 z)) (c29 z))) (c477 z)) (c65 z))) (c426 z)) (c61 z)))) (c9 z)))) (c604 z))) (c619 z)) (c146 z)) (c1 z))))) (c148 z)))
lemma c621 : Ban A (1125901014138880,26388279066640) := (r 19 (r 18 (c0 z) (r 27 (r 17 (r 42 (r 46 (c153 z) (r 21 (r 24 (c616 z) (r 26 (c599 z) (r 31 (r 1 (c620 z) (r 3 (r 34 (r 7 (c72 z) (r 6 (r 32 (c58 z) (r 0 (r 2 (r 8 (c74 z) (r 35 (c490 z) (r 29 (c28 z) (r 5 (c447 z) (r 9 (r 10 (c448 z) (r 37 (r 36 (r 39 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 20 (c151 z) (r 47 (c16 z) (r 40 (r 13 (c117 z) (r 14 (c119 z) (r 16 (r 15 (c129 z) (r 48 (c139 z) (r 22 (r 23 (r 28 (c40 z) (r 33 (r 41 (r 45 (c150 z) (r 51 (r 49 (c193 z) (c307 z)) (c515 z))) (c122 z)) (c81 z))) (c180 z)) (c170 z)))) (c597 z)))) (c160 z))))) (c450 z))) (c449 z)) (c91 z)) (c47 z))) (c79 z)))))) (c430 z)) (c9 z))) (c61 z))) (c338 z)) (c2 z))) (c426 z)))) (c604 z))) (c619 z)) (c146 z)) (c148 z))) (c1 z))
lemma c622 : Ban A (1125901014138880,26388279066624) := (r 4 (r 18 (c0 z) (r 27 (r 31 (r 3 (c38 z) (r 34 (c352 z) (r 6 (r 32 (c58 z) (r 8 (c510 z) (r 26 (c517 z) (r 37 (c48 z) (r 5 (c44 z) (c330 z)))))) (c466 z)))) (c426 z)) (c148 z))) (c621 z))
lemma c623 : Ban A (1125899940397056,26388279066624) := (r 30 (c622 z) (r 18 (c0 z) (r 27 (r 31 (r 3 (r 1 (c3 z) (r 19 (r 17 (r 42 (r 46 (c153 z) (r 21 (r 24 (c616 z) (r 26 (c599 z) (r 2 (r 4 (c452 z) (r 34 (r 28 (c26 z) (c43 z)) (c338 z))) (c430 z)))) (c604 z))) (c619 z)) (c146 z)) (c1 z))) (c618 z)) (c426 z)) (c148 z))))
lemma c624 : Ban A (2147483648,34393292802) := (r 24 (c616 z) (r 26 (c608 z) (r 2 (r 3 (r 4 (c452 z) (c368 z)) (c2 z)) (c477 z))))
lemma c625 : Ban A (1108101595292,64) := (r 30 (c38 z) (r 5 (r 29 (c28 z) (r 35 (c30 z) (r 34 (r 26 (c66 z) (r 8 (c378 z) (r 51 (c277 z) (c506 z)))) (c319 z)))) (c53 z)))
lemma c626 : Ban A (1103806627852,36507222016) := (r 24 (c616 z) (r 26 (c608 z) (r 8 (c378 z) (r 6 (c342 z) (r 7 (r 33 (r 4 (c625 z) (r 5 (r 29 (c28 z) (r 34 (r 28 (c26 z) (r 30 (c56 z) (c43 z))) (c319 z))) (c45 z))) (c81 z)) (c69 z))))))
lemma c627 : Ban A (1099511660544,34393292802) := (r 3 (r 31 (c624 z) (r 24 (c616 z) (r 26 (c608 z) (r 32 (r 2 (c626 z) (r 28 (r 4 (c36 z) (r 5 (r 6 (c54 z) (r 7 (r 34 (r 8 (c70 z) (r 9 (r 29 (r 37 (r 51 (c238 z) (c503 z)) (c49 z)) (c33 z)) (c79 z))) (c338 z)) (c61 z))) (c45 z))) (c21 z))) (c11 z))))) (c2 z))
lemma c628 : Ban A (0,26388279066624) := (r 50 (r 25 (c623 z) (r 24 (c616 z) (r 26 (c608 z) (r 0 (r 18 (c0 z) (r 27 (r 1 (c12 z) (r 3 (r 17 (r 49 (r 48 (r 16 (c139 z) (r 19 (r 42 (r 46 (c153 z) (r 15 (r 20 (c151 z) (r 47 (c16 z) (r 40 (r 35 (r 2 (c30 z) (r 28 (r 4 (c36 z) (r 31 (c368 z) (r 5 (r 29 (c34 z) (r 30 (c40 z) (r 6 (r 32 (c54 z) (c11 z)) (c415 z)))) (c45 z)))) (c21 z))) (c627 z)) (c160 z)))) (c528 z))) (c619 z)) (c1 z))) (c545 z)) (c188 z)) (c146 z)) (c2 z))) (c148 z))) (c5 z))))) (c529 z))
lemma c629 : Ban A (1125899906842624,8796093022208) := (r 44 (r 23 (c183 z) (r 49 (r 51 (r 25 (c193 z) (r 24 (c616 z) (r 26 (c608 z) (r 0 (r 27 (r 1 (c12 z) (r 3 (r 22 (r 48 (r 46 (c169 z) (r 19 (r 45 (c150 z) (r 15 (r 21 (c165 z) (r 47 (c16 z) (r 40 (r 35 (r 2 (c30 z) (r 28 (r 4 (c36 z) (r 31 (c368 z) (r 5 (r 29 (c34 z) (r 30 (c40 z) (r 6 (r 32 (c54 z) (c11 z)) (c415 z)))) (c45 z)))) (c21 z))) (c627 z)) (c162 z)))) (c534 z))) (c1 z))) (c545 z)) (c172 z)) (c2 z))) (c544 z)) (c5 z))))) (c516 z)) (c178 z))) (c628 z))
lemma c630 : Ban A (8,20) := (r 1 (c3 z) (r 24 (c616 z) (r 26 (c608 z) (r 25 (c475 z) (r 31 (c368 z) (r 5 (r 32 (r 6 (c54 z) (r 33 (r 28 (r 30 (c40 z) (r 35 (r 9 (c82 z) (r 29 (c34 z) (c233 z))) (c420 z))) (c21 z)) (c65 z))) (c11 z)) (c45 z)))))))
lemma c631 : Ban A (35970351106,19327352848) := (r 5 (r 7 (r 8 (r 37 (c215 z) (c49 z)) (c75 z)) (c73 z)) (c45 z))
lemma c632 : Ban A (2147483650,4294967296) := (r 24 (c616 z) (r 26 (c608 z) (r 25 (r 0 (c401 z) (c9 z)) (c11 z))))
lemma c633 : Ban A (32768,20) := (r 3 (c630 z) (r 30 (r 1 (r 35 (r 29 (r 34 (c352 z) (r 31 (r 32 (r 6 (c58 z) (r 24 (c616 z) (r 26 (c608 z) (r 5 (c56 z) (r 33 (r 9 (c82 z) (r 36 (r 39 (r 38 (r 12 (c106 z) (r 51 (r 41 (c127 z) (r 13 (r 14 (c123 z) (r 40 (c117 z) (c276 z))) (c111 z))) (c515 z))) (c473 z)) (c472 z)) (c471 z))) (c65 z)))))) (c632 z)) (c631 z))) (c29 z)) (c31 z)) (c2 z)) (c39 z)))
lemma c634 : Ban A (1125899906842624,32768) := (r 19 (r 45 (c150 z) (r 42 (r 46 (c153 z) (r 16 (r 43 (r 48 (c141 z) (r 22 (r 24 (c616 z) (r 49 (c175 z) (r 25 (r 17 (c137 z) (r 18 (c0 z) (r 44 (r 51 (c210 z) (c516 z)) (c146 z)))) (c188 z)))) (c170 z))) (c629 z)) (c132 z))) (c134 z))) (c1 z))
lemma c635 : Ban A (2181070848,16) := (r 2 (r 3 (r 1 (c3 z) (r 29 (c28 z) (r 35 (c490 z) (r 34 (r 28 (c26 z) (r 30 (r 7 (c72 z) (r 24 (c616 z) (r 26 (c608 z) (r 8 (c378 z) (r 5 (c447 z) (r 9 (r 10 (c448 z) (r 36 (r 6 (r 32 (c58 z) (r 39 (r 37 (r 11 (c98 z) (r 38 (r 12 (c106 z) (r 51 (r 41 (c127 z) (r 13 (r 14 (c123 z) (r 40 (c117 z) (c298 z))) (c111 z))) (c515 z))) (c450 z))) (c47 z)) (c449 z))) (c61 z)) (c91 z))) (c79 z))))))) (c43 z))) (c319 z))))) (c444 z)) (c633 z))
lemma c636 : Ban A (2181070848,0) := (r 4 (r 35 (r 26 (c533 z) (r 3 (r 2 (c456 z) (c475 z)) (c467 z))) (c493 z)) (c635 z))
lemma c637 : Ban A (1125899940397056,0) := (r 43 (r 18 (c0 z) (r 15 (r 31 (c636 z) (r 27 (c426 z) (r 44 (r 51 (r 22 (c210 z) (r 23 (c183 z) (r 49 (c193 z) (c174 z)))) (c516 z)) (c148 z)))) (c634 z))) (c629 z))
lemma c638 : Ban A (0,6) := (r 3 (r 28 (r 4 (c36 z) (c630 z)) (c21 z)) (c2 z))
lemma c639 : Ban A (1125899906842624,0) := (r 43 (r 24 (c616 z) (r 25 (c637 z) (r 49 (r 22 (c175 z) (r 19 (r 26 (c608 z) (r 0 (r 27 (r 1 (c12 z) (r 15 (r 2 (r 3 (r 35 (c30 z) (r 31 (c624 z) (r 32 (r 40 (c626 z) (r 47 (c16 z) (r 20 (r 46 (c152 z) (r 48 (r 16 (c488 z) (r 42 (c151 z) (r 45 (c150 z) (c136 z)))) (c170 z))) (c160 z)))) (c11 z)))) (c2 z)) (c638 z)) (c634 z))) (c572 z)) (c5 z))) (c1 z))) (c188 z)))) (c629 z))
lemma c640 : Ban A (32768,33554432) := (r 18 (c0 z) (r 50 (c639 z) (r 45 (r 16 (c131 z) (r 24 (c616 z) (r 23 (r 49 (r 43 (c177 z) (r 17 (r 44 (r 27 (c147 z) (r 48 (c552 z) (c142 z))) (c186 z)) (c138 z))) (c188 z)) (c182 z)))) (c149 z))))
lemma c641 : Ban A (32768,2) := (r 25 (r 31 (c636 z) (r 2 (r 27 (c425 z) (r 47 (c353 z) (c19 z))) (c638 z))) (c640 z))
lemma c642 : Ban A (0,98304) := (r 18 (c0 z) (r 19 (r 42 (r 20 (c151 z) (r 46 (c153 z) (r 45 (r 50 (c150 z) (c205 z)) (c132 z)))) (c130 z)) (c1 z)))
lemma c643 : Ban A (0,134217730) := (r 15 (c641 z) (r 16 (r 18 (c0 z) (r 17 (r 43 (c137 z) (r 50 (c639 z) (r 24 (c616 z) (r 21 (r 47 (r 20 (c157 z) (r 46 (c497 z) (c388 z))) (c19 z)) (c581 z))))) (c145 z))) (c642 z)))
lemma c644 : Ban A (0,2129920) := (r 50 (c634 z) (r 16 (r 24 (c613 z) (r 43 (r 22 (r 23 (c171 z) (c182 z)) (c586 z)) (c581 z))) (c642 z)))
lemma c645 : Ban A (140737622573056,32768) := (r 0 (c16 z) (r 21 (r 20 (c157 z) (r 50 (c634 z) (r 46 (r 18 (c0 z) (r 45 (r 25 (c587 z) (r 24 (c616 z) (r 26 (c588 z) (c5 z)))) (c149 z))) (c388 z)))) (c644 z)))
lemma c646 : Ban A (167772160,32768) := (r 24 (c616 z) (r 50 (c634 z) (r 44 (r 17 (c147 z) (r 16 (r 19 (r 21 (r 18 (c0 z) (r 45 (r 51 (r 46 (c255 z) (r 20 (r 40 (c155 z) (r 47 (c645 z) (r 22 (r 23 (r 43 (c171 z) (r 48 (c165 z) (c144 z))) (c182 z)) (c391 z)))) (c388 z))) (c516 z)) (c149 z))) (c644 z)) (c1 z)) (c642 z))) (c186 z))))
lemma c647 : Ban A (0,2) := (r 15 (c641 z) (r 16 (r 18 (c0 z) (r 50 (c639 z) (r 45 (r 42 (c135 z) (r 21 (r 24 (c616 z) (r 23 (r 27 (r 25 (c646 z) (r 49 (r 43 (c177 z) (r 46 (c497 z) (r 20 (r 44 (r 17 (c147 z) (r 22 (c173 z) (r 47 (c645 z) (r 40 (c155 z) (c239 z))))) (c186 z)) (c154 z)))) (c188 z))) (c643 z)) (c182 z))) (c644 z))) (c149 z)))) (c642 z)))
lemma c648 : Ban A (134217728,32768) := (r 1 (r 0 (c12 z) (r 25 (c646 z) (r 50 (c634 z) (r 24 (c616 z) (r 26 (c588 z) (c5 z)))))) (c647 z))
lemma c649 : Ban A (0,32768) := (r 24 (c616 z) (r 27 (c648 z) (r 16 (r 18 (c0 z) (r 50 (c634 z) (r 45 (r 42 (c135 z) (r 21 (r 17 (r 43 (c137 z) (r 46 (c497 z) (r 20 (r 40 (c155 z) (r 47 (c157 z) (r 48 (c139 z) (r 22 (r 23 (r 49 (c173 z) (c270 z)) (c182 z)) (c170 z))))) (c154 z)))) (c145 z)) (c644 z))) (c149 z)))) (c642 z))))
lemma c650 : Ban A (0,0) := (r 19 (r 15 (r 25 (r 31 (c636 z) (r 27 (c426 z) (r 1 (r 3 (c3 z) (r 34 (c352 z) (r 8 (r 47 (c351 z) (r 0 (r 51 (r 40 (c287 z) (r 20 (r 46 (c152 z) (r 18 (c0 z) (r 17 (r 21 (r 50 (c639 z) (r 45 (r 16 (c131 z) (r 24 (c616 z) (r 23 (r 43 (r 48 (c143 z) (r 22 (c171 z) (c170 z))) (c575 z)) (c182 z)))) (c149 z))) (c162 z)) (c145 z)))) (c160 z))) (c516 z)) (c17 z))) (c75 z)))) (c647 z)))) (c640 z)) (c649 z)) (c1 z))

lemma impossible : False := endBan (c650 z)
end Pinned

structure Switched (A : Col) : Prop where
  row : full (two (true,15) (false,25)) A
  conn : cuts (two (true,15) (false,25)) A (fun k d =>
    side k (port A d (true,15)) ≠ side k (port A d (false,25)))
  a : A (true,15)=false

namespace Switched
variable {A : Col} (z : Switched A)
include z

lemma c0 : Ban A (2199023255552,0) := by
  intro h
  exact Bool.false_ne_true (z.a.symm.trans (seen h (true,15) true rfl))
lemma c1 : Ban A (33554432,67108865) := by
  intro h
  exact three z.row 0 false (false,0) (false,25) (true,0) (by decide)
    (seen h (false,0) false rfl) (congrArg Bool.not (seen h (false,25) true rfl)) (seen h (true,0) false rfl)
lemma c2 : Ban A (33554432,4294967297) := by
  intro h
  exact three z.row 0 false (false,0) (false,25) (true,6) (by decide)
    (seen h (false,0) false rfl) (congrArg Bool.not (seen h (false,25) true rfl)) (seen h (true,6) false rfl)
lemma c3 : Ban A (4362076161,0) := by
  intro h
  exact three z.row 0 true (false,0) (true,0) (true,6) (by decide)
    (seen h (false,0) true rfl) (seen h (true,0) true rfl) (seen h (true,6) true rfl)
lemma c4 : Ban A (4362076160,33554432) := by
  intro h
  exact three z.row 0 true (false,25) (true,0) (true,6) (by decide)
    (congrArg Bool.not (seen h (false,25) false rfl)) (seen h (true,0) true rfl) (seen h (true,6) true rfl)
lemma c5 : Ban A (33554432,4362076160) := by
  intro h
  exact three z.row 0 false (false,25) (true,0) (true,6) (by decide)
    (congrArg Bool.not (seen h (false,25) true rfl)) (seen h (true,0) false rfl) (seen h (true,6) false rfl)
lemma c6 : Ban A (134217731,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,1) true rfl)
lemma c7 : Ban A (0,134217731) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,1) false rfl)
lemma c8 : Ban A (140737488355331,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,21) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,21) true rfl)
lemma c9 : Ban A (0,140737488355331) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,21) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,21) false rfl)
lemma c10 : Ban A (140737622573057,0) := by
  intro h
  exact three z.row 1 true (false,0) (true,1) (true,21) (by decide)
    (seen h (false,0) true rfl) (seen h (true,1) true rfl) (seen h (true,21) true rfl)
lemma c11 : Ban A (0,140737622573057) := by
  intro h
  exact three z.row 1 false (false,0) (true,1) (true,21) (by decide)
    (seen h (false,0) false rfl) (seen h (true,1) false rfl) (seen h (true,21) false rfl)
lemma c12 : Ban A (140737622573058,0) := by
  intro h
  exact three z.row 1 true (false,1) (true,1) (true,21) (by decide)
    (seen h (false,1) true rfl) (seen h (true,1) true rfl) (seen h (true,21) true rfl)
lemma c13 : Ban A (0,140737622573058) := by
  intro h
  exact three z.row 1 false (false,1) (true,1) (true,21) (by decide)
    (seen h (false,1) false rfl) (seen h (true,1) false rfl) (seen h (true,21) false rfl)
lemma c14 : Ban A (268435462,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,2) true rfl)
lemma c15 : Ban A (0,268435462) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,2) false rfl)
lemma c16 : Ban A (17179869190,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,8) true rfl)
lemma c17 : Ban A (0,17179869190) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,8) false rfl)
lemma c18 : Ban A (17448304642,0) := by
  intro h
  exact three z.row 2 true (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c19 : Ban A (0,17448304642) := by
  intro h
  exact three z.row 2 false (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c20 : Ban A (17448304644,0) := by
  intro h
  exact three z.row 2 true (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c21 : Ban A (0,17448304644) := by
  intro h
  exact three z.row 2 false (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c22 : Ban A (536870924,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,3) true rfl)
lemma c23 : Ban A (0,536870924) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,3) false rfl)
lemma c24 : Ban A (34359738380,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,9) true rfl)
lemma c25 : Ban A (0,34359738380) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,9) false rfl)
lemma c26 : Ban A (34896609284,0) := by
  intro h
  exact three z.row 3 true (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c27 : Ban A (0,34896609284) := by
  intro h
  exact three z.row 3 false (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c28 : Ban A (34896609288,0) := by
  intro h
  exact three z.row 3 true (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c29 : Ban A (0,34896609288) := by
  intro h
  exact three z.row 3 false (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c30 : Ban A (268435480,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,2) true rfl)
lemma c31 : Ban A (0,268435480) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,2) false rfl)
lemma c32 : Ban A (1073741848,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,4) true rfl)
lemma c33 : Ban A (0,1073741848) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,4) false rfl)
lemma c34 : Ban A (1342177288,0) := by
  intro h
  exact three z.row 4 true (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c35 : Ban A (0,1342177288) := by
  intro h
  exact three z.row 4 false (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c36 : Ban A (1342177296,0) := by
  intro h
  exact three z.row 4 true (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c37 : Ban A (0,1342177296) := by
  intro h
  exact three z.row 4 false (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c38 : Ban A (2147483696,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,5) true rfl)
lemma c39 : Ban A (0,2147483696) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,5) false rfl)
lemma c40 : Ban A (137438953520,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,11) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,11) true rfl)
lemma c41 : Ban A (0,137438953520) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,11) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,11) false rfl)
lemma c42 : Ban A (139586437136,0) := by
  intro h
  exact three z.row 5 true (false,4) (true,5) (true,11) (by decide)
    (seen h (false,4) true rfl) (seen h (true,5) true rfl) (seen h (true,11) true rfl)
lemma c43 : Ban A (0,139586437136) := by
  intro h
  exact three z.row 5 false (false,4) (true,5) (true,11) (by decide)
    (seen h (false,4) false rfl) (seen h (true,5) false rfl) (seen h (true,11) false rfl)
lemma c44 : Ban A (139586437152,0) := by
  intro h
  exact three z.row 5 true (false,5) (true,5) (true,11) (by decide)
    (seen h (false,5) true rfl) (seen h (true,5) true rfl) (seen h (true,11) true rfl)
lemma c45 : Ban A (0,139586437152) := by
  intro h
  exact three z.row 5 false (false,5) (true,5) (true,11) (by decide)
    (seen h (false,5) false rfl) (seen h (true,5) false rfl) (seen h (true,11) false rfl)
lemma c46 : Ban A (1073741920,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,4) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,4) true rfl)
lemma c47 : Ban A (0,1073741920) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,4) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,4) false rfl)
lemma c48 : Ban A (4294967392,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,6) true rfl)
lemma c49 : Ban A (0,4294967392) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,6) false rfl)
lemma c50 : Ban A (5368709152,0) := by
  intro h
  exact three z.row 6 true (false,5) (true,4) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c51 : Ban A (0,5368709152) := by
  intro h
  exact three z.row 6 false (false,5) (true,4) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c52 : Ban A (5368709184,0) := by
  intro h
  exact three z.row 6 true (false,6) (true,4) (true,6) (by decide)
    (seen h (false,6) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c53 : Ban A (0,5368709184) := by
  intro h
  exact three z.row 6 false (false,6) (true,4) (true,6) (by decide)
    (seen h (false,6) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c54 : Ban A (67109056,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,0) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,0) true rfl)
lemma c55 : Ban A (0,67109056) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,0) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,0) false rfl)
lemma c56 : Ban A (8589934784,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,7) true rfl)
lemma c57 : Ban A (0,8589934784) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,7) false rfl)
lemma c58 : Ban A (8657043520,0) := by
  intro h
  exact three z.row 7 true (false,6) (true,0) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (true,0) true rfl) (seen h (true,7) true rfl)
lemma c59 : Ban A (0,8657043520) := by
  intro h
  exact three z.row 7 false (false,6) (true,0) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (true,0) false rfl) (seen h (true,7) false rfl)
lemma c60 : Ban A (8657043584,0) := by
  intro h
  exact three z.row 7 true (false,7) (true,0) (true,7) (by decide)
    (seen h (false,7) true rfl) (seen h (true,0) true rfl) (seen h (true,7) true rfl)
lemma c61 : Ban A (0,8657043584) := by
  intro h
  exact three z.row 7 false (false,7) (true,0) (true,7) (by decide)
    (seen h (false,7) false rfl) (seen h (true,0) false rfl) (seen h (true,7) false rfl)
lemma c62 : Ban A (2147484032,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,5) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,5) true rfl)
lemma c63 : Ban A (0,2147484032) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,5) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,5) false rfl)
lemma c64 : Ban A (17179869568,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,8) true rfl)
lemma c65 : Ban A (0,17179869568) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,8) false rfl)
lemma c66 : Ban A (19327352960,0) := by
  intro h
  exact three z.row 8 true (false,7) (true,5) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (true,5) true rfl) (seen h (true,8) true rfl)
lemma c67 : Ban A (0,19327352960) := by
  intro h
  exact three z.row 8 false (false,7) (true,5) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (true,5) false rfl) (seen h (true,8) false rfl)
lemma c68 : Ban A (19327353088,0) := by
  intro h
  exact three z.row 8 true (false,8) (true,5) (true,8) (by decide)
    (seen h (false,8) true rfl) (seen h (true,5) true rfl) (seen h (true,8) true rfl)
lemma c69 : Ban A (0,19327353088) := by
  intro h
  exact three z.row 8 false (false,8) (true,5) (true,8) (by decide)
    (seen h (false,8) false rfl) (seen h (true,5) false rfl) (seen h (true,8) false rfl)
lemma c70 : Ban A (8589935360,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,7) true rfl)
lemma c71 : Ban A (0,8589935360) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,7) false rfl)
lemma c72 : Ban A (34359739136,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,9) true rfl)
lemma c73 : Ban A (0,34359739136) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,9) false rfl)
lemma c74 : Ban A (42949673216,0) := by
  intro h
  exact three z.row 9 true (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c75 : Ban A (0,42949673216) := by
  intro h
  exact three z.row 9 false (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c76 : Ban A (42949673472,0) := by
  intro h
  exact three z.row 9 true (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c77 : Ban A (0,42949673472) := by
  intro h
  exact three z.row 9 false (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c78 : Ban A (536872448,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,3) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,3) true rfl)
lemma c79 : Ban A (0,536872448) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,3) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,3) false rfl)
lemma c80 : Ban A (68719478272,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,10) true rfl)
lemma c81 : Ban A (0,68719478272) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,10) false rfl)
lemma c82 : Ban A (69256348160,0) := by
  intro h
  exact three z.row 10 true (false,9) (true,3) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (true,3) true rfl) (seen h (true,10) true rfl)
lemma c83 : Ban A (0,69256348160) := by
  intro h
  exact three z.row 10 false (false,9) (true,3) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (true,3) false rfl) (seen h (true,10) false rfl)
lemma c84 : Ban A (69256348672,0) := by
  intro h
  exact three z.row 10 true (false,10) (true,3) (true,10) (by decide)
    (seen h (false,10) true rfl) (seen h (true,3) true rfl) (seen h (true,10) true rfl)
lemma c85 : Ban A (0,69256348672) := by
  intro h
  exact three z.row 10 false (false,10) (true,3) (true,10) (by decide)
    (seen h (false,10) false rfl) (seen h (true,3) false rfl) (seen h (true,10) false rfl)
lemma c86 : Ban A (137438956544,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,11) true rfl)
lemma c87 : Ban A (0,137438956544) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,11) false rfl)
lemma c88 : Ban A (549755816960,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,13) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,13) true rfl)
lemma c89 : Ban A (0,549755816960) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,13) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,13) false rfl)
lemma c90 : Ban A (687194768384,0) := by
  intro h
  exact three z.row 11 true (false,10) (true,11) (true,13) (by decide)
    (seen h (false,10) true rfl) (seen h (true,11) true rfl) (seen h (true,13) true rfl)
lemma c91 : Ban A (0,687194768384) := by
  intro h
  exact three z.row 11 false (false,10) (true,11) (true,13) (by decide)
    (seen h (false,10) false rfl) (seen h (true,11) false rfl) (seen h (true,13) false rfl)
lemma c92 : Ban A (687194769408,0) := by
  intro h
  exact three z.row 11 true (false,11) (true,11) (true,13) (by decide)
    (seen h (false,11) true rfl) (seen h (true,11) true rfl) (seen h (true,13) true rfl)
lemma c93 : Ban A (0,687194769408) := by
  intro h
  exact three z.row 11 false (false,11) (true,11) (true,13) (by decide)
    (seen h (false,11) false rfl) (seen h (true,11) false rfl) (seen h (true,13) false rfl)
lemma c94 : Ban A (68719482880,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,10) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,10) true rfl)
lemma c95 : Ban A (0,68719482880) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,10) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,10) false rfl)
lemma c96 : Ban A (274877913088,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,12) true rfl)
lemma c97 : Ban A (0,274877913088) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,12) false rfl)
lemma c98 : Ban A (343597385728,0) := by
  intro h
  exact three z.row 12 true (false,11) (true,10) (true,12) (by decide)
    (seen h (false,11) true rfl) (seen h (true,10) true rfl) (seen h (true,12) true rfl)
lemma c99 : Ban A (0,343597385728) := by
  intro h
  exact three z.row 12 false (false,11) (true,10) (true,12) (by decide)
    (seen h (false,11) false rfl) (seen h (true,10) false rfl) (seen h (true,12) false rfl)
lemma c100 : Ban A (343597387776,0) := by
  intro h
  exact three z.row 12 true (false,12) (true,10) (true,12) (by decide)
    (seen h (false,12) true rfl) (seen h (true,10) true rfl) (seen h (true,12) true rfl)
lemma c101 : Ban A (0,343597387776) := by
  intro h
  exact three z.row 12 false (false,12) (true,10) (true,12) (by decide)
    (seen h (false,12) false rfl) (seen h (true,10) false rfl) (seen h (true,12) false rfl)
lemma c102 : Ban A (0,549755826176) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,13) false rfl)
lemma c103 : Ban A (12288,2199023255552) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,15) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (congrArg Bool.not (seen h (true,15) false rfl))
lemma c104 : Ban A (549755817984,2199023255552) := by
  intro h
  exact three z.row 13 true (false,12) (true,13) (true,15) (by decide)
    (seen h (false,12) true rfl) (seen h (true,13) true rfl) (congrArg Bool.not (seen h (true,15) false rfl))
lemma c105 : Ban A (549755822080,2199023255552) := by
  intro h
  exact three z.row 13 true (false,13) (true,13) (true,15) (by decide)
    (seen h (false,13) true rfl) (seen h (true,13) true rfl) (congrArg Bool.not (seen h (true,15) false rfl))
lemma c106 : Ban A (274877931520,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,12) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,12) true rfl)
lemma c107 : Ban A (1099511652352,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,14) true rfl)
lemma c108 : Ban A (0,1099511652352) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,14) false rfl)
lemma c109 : Ban A (1374389542912,0) := by
  intro h
  exact three z.row 14 true (false,13) (true,12) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (true,12) true rfl) (seen h (true,14) true rfl)
lemma c110 : Ban A (0,1374389542912) := by
  intro h
  exact three z.row 14 false (false,13) (true,12) (true,14) (by decide)
    (seen h (false,13) false rfl) (seen h (true,12) false rfl) (seen h (true,14) false rfl)
lemma c111 : Ban A (1374389551104,0) := by
  intro h
  exact three z.row 14 true (false,14) (true,12) (true,14) (by decide)
    (seen h (false,14) true rfl) (seen h (true,12) true rfl) (seen h (true,14) true rfl)
lemma c112 : Ban A (0,1374389551104) := by
  intro h
  exact three z.row 14 false (false,14) (true,12) (true,14) (by decide)
    (seen h (false,14) false rfl) (seen h (true,12) false rfl) (seen h (true,14) false rfl)
lemma c113 : Ban A (0,2199023304704) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,15) false rfl)
lemma c114 : Ban A (2251799813734400,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,25) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,25) true rfl)
lemma c115 : Ban A (0,2253998836957184) := by
  intro h
  exact three z.row 15 false (false,14) (true,15) (true,25) (by decide)
    (seen h (false,14) false rfl) (seen h (true,15) false rfl) (seen h (true,25) false rfl)
lemma c116 : Ban A (0,2253998836973568) := by
  intro h
  exact three z.row 15 false (false,15) (true,15) (true,25) (by decide)
    (seen h (false,15) false rfl) (seen h (true,15) false rfl) (seen h (true,25) false rfl)
lemma c117 : Ban A (4398046609408,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,16) true rfl)
lemma c118 : Ban A (0,4398046609408) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,16) false rfl)
lemma c119 : Ban A (35184372187136,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,19) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,19) true rfl)
lemma c120 : Ban A (0,35184372187136) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,19) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,19) false rfl)
lemma c121 : Ban A (39582418632704,0) := by
  intro h
  exact three z.row 16 true (false,15) (true,16) (true,19) (by decide)
    (seen h (false,15) true rfl) (seen h (true,16) true rfl) (seen h (true,19) true rfl)
lemma c122 : Ban A (0,39582418632704) := by
  intro h
  exact three z.row 16 false (false,15) (true,16) (true,19) (by decide)
    (seen h (false,15) false rfl) (seen h (true,16) false rfl) (seen h (true,19) false rfl)
lemma c123 : Ban A (39582418665472,0) := by
  intro h
  exact three z.row 16 true (false,16) (true,16) (true,19) (by decide)
    (seen h (false,16) true rfl) (seen h (true,16) true rfl) (seen h (true,19) true rfl)
lemma c124 : Ban A (0,39582418665472) := by
  intro h
  exact three z.row 16 false (false,16) (true,16) (true,19) (by decide)
    (seen h (false,16) false rfl) (seen h (true,16) false rfl) (seen h (true,19) false rfl)
lemma c125 : Ban A (8796093218816,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,17) true rfl)
lemma c126 : Ban A (0,8796093218816) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,17) false rfl)
lemma c127 : Ban A (281474976907264,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,22) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,22) true rfl)
lemma c128 : Ban A (0,281474976907264) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,22) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,22) false rfl)
lemma c129 : Ban A (290271069798400,0) := by
  intro h
  exact three z.row 17 true (false,16) (true,17) (true,22) (by decide)
    (seen h (false,16) true rfl) (seen h (true,17) true rfl) (seen h (true,22) true rfl)
lemma c130 : Ban A (0,290271069798400) := by
  intro h
  exact three z.row 17 false (false,16) (true,17) (true,22) (by decide)
    (seen h (false,16) false rfl) (seen h (true,17) false rfl) (seen h (true,22) false rfl)
lemma c131 : Ban A (290271069863936,0) := by
  intro h
  exact three z.row 17 true (false,17) (true,17) (true,22) (by decide)
    (seen h (false,17) true rfl) (seen h (true,17) true rfl) (seen h (true,22) true rfl)
lemma c132 : Ban A (0,290271069863936) := by
  intro h
  exact three z.row 17 false (false,17) (true,17) (true,22) (by decide)
    (seen h (false,17) false rfl) (seen h (true,17) false rfl) (seen h (true,22) false rfl)
lemma c133 : Ban A (134610944,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,1) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,1) true rfl)
lemma c134 : Ban A (0,134610944) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,1) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,1) false rfl)
lemma c135 : Ban A (17592186437632,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,18) true rfl)
lemma c136 : Ban A (0,17592186437632) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,18) false rfl)
lemma c137 : Ban A (17592320393216,0) := by
  intro h
  exact three z.row 18 true (false,17) (true,1) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (true,1) true rfl) (seen h (true,18) true rfl)
lemma c138 : Ban A (0,17592320393216) := by
  intro h
  exact three z.row 18 false (false,17) (true,1) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (true,1) false rfl) (seen h (true,18) false rfl)
lemma c139 : Ban A (17592320524288,0) := by
  intro h
  exact three z.row 18 true (false,18) (true,1) (true,18) (by decide)
    (seen h (false,18) true rfl) (seen h (true,1) true rfl) (seen h (true,18) true rfl)
lemma c140 : Ban A (0,17592320524288) := by
  intro h
  exact three z.row 18 false (false,18) (true,1) (true,18) (by decide)
    (seen h (false,18) false rfl) (seen h (true,1) false rfl) (seen h (true,18) false rfl)
lemma c141 : Ban A (35184372875264,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,19) true rfl)
lemma c142 : Ban A (0,35184372875264) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,19) false rfl)
lemma c143 : Ban A (1125899907629056,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,24) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,24) true rfl)
lemma c144 : Ban A (0,1125899907629056) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,24) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,24) false rfl)
lemma c145 : Ban A (1161084279193600,0) := by
  intro h
  exact three z.row 19 true (false,18) (true,19) (true,24) (by decide)
    (seen h (false,18) true rfl) (seen h (true,19) true rfl) (seen h (true,24) true rfl)
lemma c146 : Ban A (0,1161084279193600) := by
  intro h
  exact three z.row 19 false (false,18) (true,19) (true,24) (by decide)
    (seen h (false,18) false rfl) (seen h (true,19) false rfl) (seen h (true,24) false rfl)
lemma c147 : Ban A (1161084279455744,0) := by
  intro h
  exact three z.row 19 true (false,19) (true,19) (true,24) (by decide)
    (seen h (false,19) true rfl) (seen h (true,19) true rfl) (seen h (true,24) true rfl)
lemma c148 : Ban A (0,1161084279455744) := by
  intro h
  exact three z.row 19 false (false,19) (true,19) (true,24) (by decide)
    (seen h (false,19) false rfl) (seen h (true,19) false rfl) (seen h (true,24) false rfl)
lemma c149 : Ban A (4398048083968,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,16) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,16) true rfl)
lemma c150 : Ban A (0,4398048083968) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,16) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,16) false rfl)
lemma c151 : Ban A (70368745750528,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,20) true rfl)
lemma c152 : Ban A (0,70368745750528) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,20) false rfl)
lemma c153 : Ban A (74766791213056,0) := by
  intro h
  exact three z.row 20 true (false,19) (true,16) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (true,16) true rfl) (seen h (true,20) true rfl)
lemma c154 : Ban A (0,74766791213056) := by
  intro h
  exact three z.row 20 false (false,19) (true,16) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (true,16) false rfl) (seen h (true,20) false rfl)
lemma c155 : Ban A (74766791737344,0) := by
  intro h
  exact three z.row 20 true (false,20) (true,16) (true,20) (by decide)
    (seen h (false,20) true rfl) (seen h (true,16) true rfl) (seen h (true,20) true rfl)
lemma c156 : Ban A (0,74766791737344) := by
  intro h
  exact three z.row 20 false (false,20) (true,16) (true,20) (by decide)
    (seen h (false,20) false rfl) (seen h (true,16) false rfl) (seen h (true,20) false rfl)
lemma c157 : Ban A (1099514773504,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,14) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,14) true rfl)
lemma c158 : Ban A (0,1099514773504) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,14) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,14) false rfl)
lemma c159 : Ban A (140737491501056,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,21) true rfl)
lemma c160 : Ban A (0,140737491501056) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,21) false rfl)
lemma c161 : Ban A (141837001031680,0) := by
  intro h
  exact three z.row 21 true (false,20) (true,14) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (true,14) true rfl) (seen h (true,21) true rfl)
lemma c162 : Ban A (0,141837001031680) := by
  intro h
  exact three z.row 21 false (false,20) (true,14) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (true,14) false rfl) (seen h (true,21) false rfl)
lemma c163 : Ban A (141837002080256,0) := by
  intro h
  exact three z.row 21 true (false,21) (true,14) (true,21) (by decide)
    (seen h (false,21) true rfl) (seen h (true,14) true rfl) (seen h (true,21) true rfl)
lemma c164 : Ban A (0,141837002080256) := by
  intro h
  exact three z.row 21 false (false,21) (true,14) (true,21) (by decide)
    (seen h (false,21) false rfl) (seen h (true,14) false rfl) (seen h (true,21) false rfl)
lemma c165 : Ban A (70368750469120,0) := by
  intro h
  exact three z.row 22 true (false,21) (false,22) (true,20) (by decide)
    (seen h (false,21) true rfl) (seen h (false,22) true rfl) (seen h (true,20) true rfl)
lemma c166 : Ban A (0,70368750469120) := by
  intro h
  exact three z.row 22 false (false,21) (false,22) (true,20) (by decide)
    (seen h (false,21) false rfl) (seen h (false,22) false rfl) (seen h (true,20) false rfl)
lemma c167 : Ban A (281474983002112,0) := by
  intro h
  exact three z.row 22 true (false,21) (false,22) (true,22) (by decide)
    (seen h (false,21) true rfl) (seen h (false,22) true rfl) (seen h (true,22) true rfl)
lemma c168 : Ban A (0,281474983002112) := by
  intro h
  exact three z.row 22 false (false,21) (false,22) (true,22) (by decide)
    (seen h (false,21) false rfl) (seen h (false,22) false rfl) (seen h (true,22) false rfl)
lemma c169 : Ban A (351843722985472,0) := by
  intro h
  exact three z.row 22 true (false,21) (true,20) (true,22) (by decide)
    (seen h (false,21) true rfl) (seen h (true,20) true rfl) (seen h (true,22) true rfl)
lemma c170 : Ban A (0,351843722985472) := by
  intro h
  exact three z.row 22 false (false,21) (true,20) (true,22) (by decide)
    (seen h (false,21) false rfl) (seen h (true,20) false rfl) (seen h (true,22) false rfl)
lemma c171 : Ban A (351843725082624,0) := by
  intro h
  exact three z.row 22 true (false,22) (true,20) (true,22) (by decide)
    (seen h (false,22) true rfl) (seen h (true,20) true rfl) (seen h (true,22) true rfl)
lemma c172 : Ban A (0,351843725082624) := by
  intro h
  exact three z.row 22 false (false,22) (true,20) (true,22) (by decide)
    (seen h (false,22) false rfl) (seen h (true,20) false rfl) (seen h (true,22) false rfl)
lemma c173 : Ban A (8796105605120,0) := by
  intro h
  exact three z.row 23 true (false,22) (false,23) (true,17) (by decide)
    (seen h (false,22) true rfl) (seen h (false,23) true rfl) (seen h (true,17) true rfl)
lemma c174 : Ban A (0,8796105605120) := by
  intro h
  exact three z.row 23 false (false,22) (false,23) (true,17) (by decide)
    (seen h (false,22) false rfl) (seen h (false,23) false rfl) (seen h (true,17) false rfl)
lemma c175 : Ban A (562949966004224,0) := by
  intro h
  exact three z.row 23 true (false,22) (false,23) (true,23) (by decide)
    (seen h (false,22) true rfl) (seen h (false,23) true rfl) (seen h (true,23) true rfl)
lemma c176 : Ban A (0,562949966004224) := by
  intro h
  exact three z.row 23 false (false,22) (false,23) (true,23) (by decide)
    (seen h (false,22) false rfl) (seen h (false,23) false rfl) (seen h (true,23) false rfl)
lemma c177 : Ban A (571746050637824,0) := by
  intro h
  exact three z.row 23 true (false,22) (true,17) (true,23) (by decide)
    (seen h (false,22) true rfl) (seen h (true,17) true rfl) (seen h (true,23) true rfl)
lemma c178 : Ban A (0,571746050637824) := by
  intro h
  exact three z.row 23 false (false,22) (true,17) (true,23) (by decide)
    (seen h (false,22) false rfl) (seen h (true,17) false rfl) (seen h (true,23) false rfl)
lemma c179 : Ban A (571746054832128,0) := by
  intro h
  exact three z.row 23 true (false,23) (true,17) (true,23) (by decide)
    (seen h (false,23) true rfl) (seen h (true,17) true rfl) (seen h (true,23) true rfl)
lemma c180 : Ban A (0,571746054832128) := by
  intro h
  exact three z.row 23 false (false,23) (true,17) (true,23) (by decide)
    (seen h (false,23) false rfl) (seen h (true,17) false rfl) (seen h (true,23) false rfl)
lemma c181 : Ban A (17592211210240,0) := by
  intro h
  exact three z.row 24 true (false,23) (false,24) (true,18) (by decide)
    (seen h (false,23) true rfl) (seen h (false,24) true rfl) (seen h (true,18) true rfl)
lemma c182 : Ban A (0,17592211210240) := by
  intro h
  exact three z.row 24 false (false,23) (false,24) (true,18) (by decide)
    (seen h (false,23) false rfl) (seen h (false,24) false rfl) (seen h (true,18) false rfl)
lemma c183 : Ban A (1125899932008448,0) := by
  intro h
  exact three z.row 24 true (false,23) (false,24) (true,24) (by decide)
    (seen h (false,23) true rfl) (seen h (false,24) true rfl) (seen h (true,24) true rfl)
lemma c184 : Ban A (0,1125899932008448) := by
  intro h
  exact three z.row 24 false (false,23) (false,24) (true,24) (by decide)
    (seen h (false,23) false rfl) (seen h (false,24) false rfl) (seen h (true,24) false rfl)
lemma c185 : Ban A (1143492101275648,0) := by
  intro h
  exact three z.row 24 true (false,23) (true,18) (true,24) (by decide)
    (seen h (false,23) true rfl) (seen h (true,18) true rfl) (seen h (true,24) true rfl)
lemma c186 : Ban A (0,1143492101275648) := by
  intro h
  exact three z.row 24 false (false,23) (true,18) (true,24) (by decide)
    (seen h (false,23) false rfl) (seen h (true,18) false rfl) (seen h (true,24) false rfl)
lemma c187 : Ban A (1143492109664256,0) := by
  intro h
  exact three z.row 24 true (false,24) (true,18) (true,24) (by decide)
    (seen h (false,24) true rfl) (seen h (true,18) true rfl) (seen h (true,24) true rfl)
lemma c188 : Ban A (0,1143492109664256) := by
  intro h
  exact three z.row 24 false (false,24) (true,18) (true,24) (by decide)
    (seen h (false,24) false rfl) (seen h (true,18) false rfl) (seen h (true,24) false rfl)
lemma c189 : Ban A (562950003752960,0) := by
  intro h
  exact three z.row 25 true (false,24) (false,25) (true,23) (by decide)
    (seen h (false,24) true rfl) (seen h (false,25) true rfl) (seen h (true,23) true rfl)
lemma c190 : Ban A (0,562950003752960) := by
  intro h
  exact three z.row 25 false (false,24) (false,25) (true,23) (by decide)
    (seen h (false,24) false rfl) (seen h (false,25) false rfl) (seen h (true,23) false rfl)
lemma c191 : Ban A (2251799864016896,0) := by
  intro h
  exact three z.row 25 true (false,24) (false,25) (true,25) (by decide)
    (seen h (false,24) true rfl) (seen h (false,25) true rfl) (seen h (true,25) true rfl)
lemma c192 : Ban A (0,2251799864016896) := by
  intro h
  exact three z.row 25 false (false,24) (false,25) (true,25) (by decide)
    (seen h (false,24) false rfl) (seen h (false,25) false rfl) (seen h (true,25) false rfl)
lemma c193 : Ban A (2814749783883776,0) := by
  intro h
  exact three z.row 25 true (false,24) (true,23) (true,25) (by decide)
    (seen h (false,24) true rfl) (seen h (true,23) true rfl) (seen h (true,25) true rfl)
lemma c194 : Ban A (0,2814749783883776) := by
  intro h
  exact three z.row 25 false (false,24) (true,23) (true,25) (by decide)
    (seen h (false,24) false rfl) (seen h (true,23) false rfl) (seen h (true,25) false rfl)
lemma c195 : Ban A (2814749800660992,0) := by
  intro h
  exact three z.row 25 true (false,25) (true,23) (true,25) (by decide)
    (seen h (false,25) true rfl) (seen h (true,23) true rfl) (seen h (true,25) true rfl)
lemma c196 : Ban A (0,2814749800660992) := by
  intro h
  exact three z.row 25 false (false,25) (true,23) (true,25) (by decide)
    (seen h (false,25) false rfl) (seen h (true,23) false rfl) (seen h (true,25) false rfl)
lemma c197 : Ban A (562949970247680,2199056809984) := by
  intro h
  exact shut h z.conn 33587200 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c198 : Ban A (53150220306,0) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c199 : Ban A (0,53150220306) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c200 : Ban A (144149839944,0) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c201 : Ban A (0,144149839944) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c202 : Ban A (33554432,9663676577) := by
  intro h
  exact shut h z.conn 193 0 1 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c203 : Ban A (53754200640,0) := by
  intro h
  exact shut h z.conn 896 7 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c204 : Ban A (0,53754200640) := by
  intro h
  exact shut h z.conn 896 7 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c205 : Ban A (481036346368,2199023255552) := by
  intro h
  exact shut h z.conn 14336 11 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c206 : Ban A (1717986936832,2199023255552) := by
  intro h
  exact shut h z.conn 28672 12 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c207 : Ban A (1196268652429312,0) := by
  intro h
  exact shut h z.conn 1638400 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c208 : Ban A (0,1196268652429312) := by
  intro h
  exact shut h z.conn 1638400 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c209 : Ban A (427710027923456,0) := by
  intro h
  exact shut h z.conn 7340032 20 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c210 : Ban A (0,427710027923456) := by
  intro h
  exact shut h z.conn 7340032 20 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c211 : Ban A (633318708281344,0) := by
  intro h
  exact shut h z.conn 12713984 17 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c212 : Ban A (0,633318708281344) := by
  intro h
  exact shut h z.conn 12713984 17 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c213 : Ban A (35184532127744,0) := by
  intro h
  exact shut h z.conn 17563648 18 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c214 : Ban A (0,35184532127744) := by
  intro h
  exact shut h z.conn 17563648 18 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c215 : Ban A (3404088037343232,0) := by
  intro h
  exact shut h z.conn 58720256 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c216 : Ban A (138512695726,0) := by
  intro h
  exact shut h z.conn 308 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c217 : Ban A (0,138512695726) := by
  intro h
  exact shut h z.conn 308 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c218 : Ban A (412853740032,2199023255552) := by
  intro h
  exact shut h z.conn 15360 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c219 : Ban A (1305670075392,2199023255552) := by
  intro h
  exact shut h z.conn 30720 11 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c220 : Ban A (1438161343905792,0) := by
  intro h
  exact shut h z.conn 983040 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c221 : Ban A (0,1438161343905792) := by
  intro h
  exact shut h z.conn 983040 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c222 : Ban A (43980473139200,0) := by
  intro h
  exact shut h z.conn 5439488 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c223 : Ban A (0,43980473139200) := by
  intro h
  exact shut h z.conn 5439488 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c224 : Ban A (0,1970324992491520) := by
  intro h
  exact shut h z.conn 25559040 17 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c225 : Ban A (33554432,140754869551228) := by
  intro h
  exact shut h z.conn 87 0 3 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c226 : Ban A (173409304994,0) := by
  intro h
  exact shut h z.conn 316 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c227 : Ban A (0,173409304994) := by
  intro h
  exact shut h z.conn 316 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c228 : Ban A (141733921230,0) := by
  intro h
  exact shut h z.conn 372 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c229 : Ban A (0,141733921230) := by
  intro h
  exact shut h z.conn 372 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c230 : Ban A (33554432,140752923394372) := by
  intro h
  exact shut h z.conn 391 0 3 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c231 : Ban A (33554432,164282499345) := by
  intro h
  exact shut h z.conn 481 0 1 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c232 : Ban A (1237487469056,2199023255552) := by
  intro h
  exact shut h z.conn 31744 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c233 : Ban A (1504132042096640,0) := by
  intro h
  exact shut h z.conn 2031616 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c234 : Ban A (0,1504132042096640) := by
  intro h
  exact shut h z.conn 2031616 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c235 : Ban A (0,1254542769520643) := by
  intro h
  exact shut h z.conn 3932162 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c236 : Ban A (1134696007630848,0) := by
  intro h
  exact shut h z.conn 5963776 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c237 : Ban A (0,1134696007630848) := by
  intro h
  exact shut h z.conn 5963776 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c238 : Ban A (0,97856540442627) := by
  intro h
  exact shut h z.conn 6684674 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c239 : Ban A (598134337732608,0) := by
  intro h
  exact shut h z.conn 13828096 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c240 : Ban A (0,598134337732608) := by
  intro h
  exact shut h z.conn 13828096 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c241 : Ban A (294669276184576,0) := by
  intro h
  exact shut h z.conn 17760256 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c242 : Ban A (0,294669276184576) := by
  intro h
  exact shut h z.conn 17760256 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c243 : Ban A (0,879609457999872) := by
  intro h
  exact shut h z.conn 26083328 17 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c244 : Ban A (0,1759218757861376) := by
  intro h
  exact shut h z.conn 29753344 17 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c245 : Ban A (321057424818176,2199056809984) := by
  intro h
  exact shut h z.conn 42172416 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c246 : Ban A (0,323256481628160) := by
  intro h
  exact shut h z.conn 42172416 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c247 : Ban A (584940195233792,2199056809984) := by
  intro h
  exact shut h z.conn 50954240 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c248 : Ban A (0,587139252043776) := by
  intro h
  exact shut h z.conn 50954240 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c249 : Ban A (3659174869532672,0) := by
  intro h
  exact shut h z.conn 59113472 17 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c250 : Ban A (33554432,140789766160496) := by
  intro h
  exact shut h z.conn 95 0 5 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c251 : Ban A (33554432,140763392377020) := by
  intro h
  exact shut h z.conn 215 0 3 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c252 : Ban A (176630530498,0) := by
  intro h
  exact shut h z.conn 380 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c253 : Ban A (0,176630530498) := by
  intro h
  exact shut h z.conn 380 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c254 : Ban A (33554432,140749702168868) := by
  intro h
  exact shut h z.conn 455 0 3 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c255 : Ban A (33554432,140778693198404) := by
  intro h
  exact shut h z.conn 903 0 3 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c256 : Ban A (0,31885842251779) := by
  intro h
  exact shut h z.conn 7733250 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c257 : Ban A (0,1465649004150787) := by
  intro h
  exact shut h z.conn 8126466 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c258 : Ban A (1688849872224256,0) := by
  intro h
  exact shut h z.conn 14352384 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c259 : Ban A (0,1688849872224256) := by
  intro h
  exact shut h z.conn 14352384 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c260 : Ban A (0,652010405036035) := by
  intro h
  exact shut h z.conn 15073282 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c261 : Ban A (739971334569984,0) := by
  intro h
  exact shut h z.conn 15925248 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c262 : Ban A (360639974375424,0) := by
  intro h
  exact shut h z.conn 18808832 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c263 : Ban A (0,360639974375424) := by
  intro h
  exact shut h z.conn 18808832 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c264 : Ban A (0,111050701799427) := by
  intro h
  exact shut h z.conn 20709378 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c265 : Ban A (109951190188032,2199056809984) := by
  intro h
  exact shut h z.conn 46366720 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c266 : Ban A (0,112150246998016) := by
  intro h
  exact shut h z.conn 46366720 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c267 : Ban A (650910893424640,2199056809984) := by
  intro h
  exact shut h z.conn 52002816 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c268 : Ban A (0,653109950234624) := by
  intro h
  exact shut h z.conn 52002816 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c269 : Ban A (1464549492539392,2199056809984) := by
  intro h
  exact shut h z.conn 58949632 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c270 : Ban A (0,1466748549349376) := by
  intro h
  exact shut h z.conn 58949632 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c271 : Ban A (30786330640384,2199056809984) := by
  intro h
  exact shut h z.conn 59342848 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c272 : Ban A (0,32985387450368) := by
  intro h
  exact shut h z.conn 59342848 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c273 : Ban A (2568459335041024,0) := by
  intro h
  exact shut h z.conn 59637760 17 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c274 : Ban A (33554432,140798288986288) := by
  intro h
  exact shut h z.conn 223 0 5 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c275 : Ban A (33554432,140775471972900) := by
  intro h
  exact shut h z.conn 967 0 3 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c276 : Ban A (312727314980,2199023255552) := by
  intro h
  exact shut h z.conn 15416 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c277 : Ban A (335544328368,2199023255552) := by
  intro h
  exact shut h z.conn 16160 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c278 : Ban A (0,586039706845187) := by
  intro h
  exact shut h z.conn 16121858 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c279 : Ban A (0,322156936429571) := by
  intro h
  exact shut h z.conn 24903682 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c280 : Ban A (96757028831232,2199056809984) := by
  intro h
  exact shut h z.conn 60391424 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c281 : Ban A (0,98956085641216) := by
  intro h
  exact shut h z.conn 60391424 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c282 : Ban A (1253443257909248,2199056809984) := by
  intro h
  exact shut h z.conn 63143936 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c283 : Ban A (0,1255642314719232) := by
  intro h
  exact shut h z.conn 63143936 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c284 : Ban A (2357353100410880,0) := by
  intro h
  exact shut h z.conn 63832064 17 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c285 : Ban A (315948540484,2199023255552) := by
  intro h
  exact shut h z.conn 15480 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c286 : Ban A (286957510948,2199023255552) := by
  intro h
  exact shut h z.conn 15928 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c287 : Ban A (300647719100,2199023255552) := by
  intro h
  exact shut h z.conn 16168 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c288 : Ban A (327021502576,2199023255552) := by
  intro h
  exact shut h z.conn 16288 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c289 : Ban A (1137361044004,2199023255552) := by
  intro h
  exact shut h z.conn 31800 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c290 : Ban A (1160178057392,2199023255552) := by
  intro h
  exact shut h z.conn 32544 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c291 : Ban A (290178736452,2199023255552) := by
  intro h
  exact shut h z.conn 15992 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c292 : Ban A (292124893308,2199023255552) := by
  intro h
  exact shut h z.conn 16296 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c293 : Ban A (1140582269508,2199023255552) := by
  intro h
  exact shut h z.conn 31864 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c294 : Ban A (1111591239972,2199023255552) := by
  intro h
  exact shut h z.conn 32312 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c295 : Ban A (1125281448124,2199023255552) := by
  intro h
  exact shut h z.conn 32552 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c296 : Ban A (1151655231600,2199023255552) := by
  intro h
  exact shut h z.conn 32672 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c297 : Ban A (33554432,140875598397952) := by
  intro h
  exact shut h z.conn 1023 0 10 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c298 : Ban A (1114812465476,2199023255552) := by
  intro h
  exact shut h z.conn 32376 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c299 : Ban A (1116758622332,2199023255552) := by
  intro h
  exact shut h z.conn 32680 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c300 : Ban A (0,564049481859075) := by
  intro h
  exact shut h z.conn 33488898 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c301 : Ban A (137379840,2199056809984) := by
  intro h
  exact shut h z.conn 64978944 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c302 : Ban A (0,2199194189824) := by
  intro h
  exact shut h z.conn 64978944 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c303 : Ban A (2393636981473280,0) := by
  intro h
  exact shut h z.conn 67043328 16 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c304 : Ban A (33554432,140943781004288) := by
  intro h
  exact shut h z.conn 2047 0 11 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c305 : Ban A (2252899358900227,0) := by
  intro h
  exact shut h z.conn 67043330 1 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c306 : Ban A (141837134217216,2199056809984) := by
  intro h
  exact shut h z.conn 67076096 15 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c307 : Ban A (0,144036191027200) := by
  intro h
  exact shut h z.conn 67076096 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (false,25) false rfl]; decide) (by decide +kernel)
lemma c308 : Ban A (33554432,141356097865728) := by
  intro h
  exact shut h z.conn 4095 0 12 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c309 : Ban A (279239991298,2199023255552) := by
  intro h
  exact shut h z.conn 16380 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c310 : Ban A (1103873720322,2199023255552) := by
  intro h
  exact shut h z.conn 32764 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c25 : A (false,25) <;> decide) (by decide +kernel)
lemma c311 : Ban A (33554432,141562256297984) := by
  intro h
  exact shut h z.conn 67100672 13 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,25) true rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c312 : Ban A (33554432,142661767921664) := (r 12 (r 13 (r 41 (c0 z) (c103 z)) (c110 z)) (c311 z))
lemma c313 : Ban A (33570816,142386890014720) := (r 38 (r 13 (c106 z) (r 12 (r 11 (c96 z) (r 36 (c100 z) (c308 z))) (c102 z))) (c312 z))
lemma c314 : Ban A (68753031168,140875598399488) := (r 9 (r 10 (c80 z) (c87 z)) (c297 z))
lemma c315 : Ban A (146028888578,1610612736) := (r 35 (c76 z) (r 2 (r 28 (c14 z) (r 4 (r 5 (c40 z) (r 6 (r 7 (c56 z) (r 8 (c70 z) (r 31 (c42 z) (c63 z)))) (c47 z))) (c37 z))) (c27 z)))
lemma c316 : Ban A (139586437120,1073741824) := (r 4 (c42 z) (r 3 (r 5 (c44 z) (r 6 (r 28 (r 32 (c200 z) (c51 z)) (c37 z)) (c47 z))) (c33 z)))
lemma c317 : Ban A (268435970,2684354560) := (r 34 (c18 z) (r 8 (r 2 (c14 z) (r 35 (c72 z) (c27 z))) (c69 z)))
lemma c318 : Ban A (721588060160,140739233185792) := (r 10 (c90 z) (r 9 (r 31 (c316 z) (r 1 (r 28 (c317 z) (r 4 (r 5 (c40 z) (r 8 (c72 z) (r 33 (c315 z) (r 2 (r 3 (c24 z) (c35 z)) (c254 z))))) (c37 z))) (c13 z))) (c79 z)))
lemma c319 : Ban A (549789368320,140739233187840) := (r 1 (r 41 (c0 z) (r 12 (c104 z) (r 36 (r 37 (r 35 (c318 z) (r 2 (r 3 (r 28 (c14 z) (r 4 (r 5 (c40 z) (r 6 (r 31 (c316 z) (r 34 (c16 z) (r 7 (r 8 (r 32 (c228 z) (c51 z)) (c69 z)) (c67 z)))) (c47 z))) (c37 z))) (c29 z)) (c27 z))) (c314 z)) (c95 z)))) (c13 z))
lemma c320 : Ban A (138009378816,140738964750848) := (r 3 (r 2 (c22 z) (r 4 (r 5 (c40 z) (r 31 (c42 z) (r 35 (c28 z) (c275 z)))) (c37 z))) (c35 z))
lemma c321 : Ban A (0,53687091712) := (r 7 (r 33 (r 6 (c56 z) (r 26 (c60 z) (c204 z))) (c77 z)) (c67 z))
lemma c322 : Ban A (549789368320,140738696316928) := (r 1 (r 29 (r 41 (c0 z) (r 12 (c104 z) (r 36 (r 9 (c82 z) (r 10 (c84 z) (r 37 (r 31 (c316 z) (r 28 (r 34 (c18 z) (r 35 (r 3 (c28 z) (r 4 (r 5 (c40 z) (r 6 (r 7 (r 8 (r 32 (c252 z) (c51 z)) (c69 z)) (c67 z)) (c47 z))) (c33 z))) (c321 z))) (c320 z))) (c87 z)))) (c95 z)))) (c319 z)) (c13 z))
lemma c323 : Ban A (35701915650,2147483648) := (r 2 (c14 z) (r 3 (c34 z) (r 4 (c36 z) (r 5 (r 34 (c18 z) (r 7 (r 8 (r 37 (r 29 (c226 z) (c23 z)) (c43 z)) (c69 z)) (c67 z))) (c39 z)))))
lemma c324 : Ban A (35970351106,268435456) := (r 2 (c26 z) (r 3 (c28 z) (r 4 (r 34 (c198 z) (c21 z)) (c31 z))))
lemma c325 : Ban A (584149106688,140739770058752) := (r 1 (r 30 (r 28 (c323 z) (r 29 (c324 z) (r 41 (c0 z) (r 12 (c104 z) (r 36 (r 37 (r 10 (c90 z) (r 9 (r 8 (c72 z) (r 34 (r 2 (c16 z) (r 3 (r 4 (c32 z) (r 5 (r 6 (c46 z) (r 32 (c50 z) (r 33 (c76 z) (c230 z)))) (c39 z))) (c23 z))) (c69 z))) (c79 z))) (c314 z)) (c95 z)))))) (c322 z)) (c13 z))
lemma c326 : Ban A (1073741824,140774666665984) := (r 1 (r 2 (r 3 (r 4 (c32 z) (r 5 (r 34 (c16 z) (r 7 (r 8 (r 37 (c216 z) (c43 z)) (c69 z)) (c67 z))) (c39 z))) (c29 z)) (c27 z)) (c13 z))
lemma c327 : Ban A (549789368320,140739770058752) := (r 1 (r 35 (c325 z) (r 30 (r 41 (c0 z) (r 12 (c104 z) (r 36 (r 29 (r 9 (c82 z) (r 34 (r 2 (c16 z) (r 3 (r 4 (c32 z) (r 5 (r 6 (c46 z) (r 28 (c18 z) (r 32 (c50 z) (c255 z)))) (c39 z))) (c25 z))) (c321 z))) (c326 z)) (c95 z)))) (c322 z))) (c13 z))
lemma c328 : Ban A (70330089474,268435712) := (r 9 (c82 z) (r 35 (c324 z) (c73 z)))
lemma c329 : Ban A (566969237504,140737622575104) := (r 31 (r 7 (c66 z) (r 8 (c68 z) (r 30 (r 1 (r 28 (c18 z) (r 41 (c0 z) (r 12 (c104 z) (r 36 (r 29 (c328 z) (r 37 (r 10 (c90 z) (r 9 (r 2 (c16 z) (r 35 (r 33 (c76 z) (r 6 (r 26 (c203 z) (c61 z)) (c57 z))) (c27 z))) (c79 z))) (c314 z))) (c95 z))))) (c13 z)) (c322 z)))) (c327 z))
lemma c330 : Ban A (34359738368,17448304656) := (r 2 (r 3 (c24 z) (c31 z)) (c21 z))
lemma c331 : Ban A (1342177282,536870912) := (r 2 (c14 z) (r 3 (c34 z) (c23 z)))
lemma c332 : Ban A (33554432,140789699051824) := (r 7 (r 33 (r 6 (c56 z) (r 26 (c60 z) (c250 z))) (c75 z)) (c65 z))
lemma c333 : Ban A (549789368320,140738159446016) := (r 31 (r 41 (c0 z) (r 12 (c104 z) (r 36 (r 37 (r 4 (c42 z) (r 5 (c44 z) (r 34 (c329 z) (r 1 (r 30 (r 28 (c331 z) (r 35 (c330 z) (r 8 (r 10 (c90 z) (r 9 (r 7 (c62 z) (r 33 (c70 z) (c274 z))) (c79 z))) (c332 z)))) (c319 z)) (c13 z))))) (c314 z)) (c95 z)))) (c327 z))
lemma c334 : Ban A (536870912,17448304656) := (r 2 (r 3 (c22 z) (c31 z)) (c21 z))
lemma c335 : Ban A (2181038336,140754802442300) := (r 7 (c62 z) (r 35 (r 33 (c74 z) (c251 z)) (c25 z)))
lemma c336 : Ban A (549789368320,140737622575104) := (r 1 (r 29 (r 31 (r 41 (c0 z) (r 12 (c104 z) (r 36 (r 10 (c84 z) (r 37 (r 4 (c42 z) (r 34 (c329 z) (r 28 (r 2 (c14 z) (r 30 (r 3 (c34 z) (r 5 (c44 z) (r 8 (c335 z) (r 7 (r 9 (c82 z) (r 33 (r 6 (c56 z) (r 26 (c60 z) (c225 z))) (c71 z))) (c65 z))))) (c322 z))) (c334 z)))) (c87 z))) (c95 z)))) (c327 z)) (c333 z)) (c13 z))
lemma c337 : Ban A (33865728,501377302265856) := (r 17 (r 27 (c133 z) (r 16 (r 42 (c117 z) (r 20 (r 21 (r 40 (c157 z) (r 39 (r 11 (r 10 (c88 z) (r 37 (c92 z) (r 36 (r 41 (c0 z) (r 13 (c105 z) (r 38 (c98 z) (c110 z)))) (c304 z)))) (c336 z)) (c313 z))) (c170 z)) (c156 z))) (c130 z))) (c132 z))
lemma c338 : Ban A (33865728,1618481116086272) := (r 22 (r 43 (r 23 (c173 z) (r 44 (r 27 (c139 z) (r 17 (c135 z) (r 16 (r 42 (c117 z) (r 20 (r 21 (r 40 (c157 z) (r 39 (r 11 (r 10 (c88 z) (r 37 (c92 z) (r 36 (r 41 (c0 z) (r 13 (c105 z) (r 38 (c98 z) (c110 z)))) (c304 z)))) (c336 z)) (c313 z))) (c170 z)) (c156 z))) (c128 z)))) (c186 z))) (c337 z)) (c172 z))
lemma c339 : Ban A (33603584,1618481116086272) := (r 18 (c338 z) (r 45 (r 16 (c119 z) (r 17 (r 19 (r 42 (c121 z) (r 20 (r 21 (r 22 (r 43 (c222 z) (c130 z)) (c172 z)) (c170 z)) (c156 z))) (c144 z)) (c128 z))) (c146 z)))
lemma c340 : Ban A (618475309056,0) := (r 41 (c0 z) (r 13 (c105 z) (r 38 (c98 z) (r 40 (c206 z) (c110 z)))))
lemma c341 : Ban A (70368744177664,423311976693760) := (r 20 (r 19 (c151 z) (r 21 (r 22 (c165 z) (r 42 (c155 z) (c210 z))) (c164 z))) (c162 z))
lemma c342 : Ban A (549755832320,274877906944) := (r 41 (c0 z) (r 12 (c104 z) (r 13 (c105 z) (r 40 (r 36 (c206 z) (c101 z)) (c110 z)))))
lemma c343 : Ban A (159907840,285873023287296) := (r 17 (r 45 (c213 z) (c124 z)) (c128 z))
lemma c344 : Ban A (1099679416322,0) := (r 0 (c6 z) (r 26 (r 32 (r 41 (c0 z) (c310 z)) (c2 z)) (c1 z)))
lemma c345 : Ban A (1102464435236,16) := (r 9 (c78 z) (r 35 (c26 z) (r 8 (r 3 (c22 z) (r 30 (r 33 (r 41 (c0 z) (c294 z)) (c77 z)) (c33 z))) (c73 z))))
lemma c346 : Ban A (1101927563812,536870936) := (r 30 (r 35 (r 41 (c0 z) (c289 z)) (c29 z)) (c33 z))
lemma c347 : Ban A (1099780080640,223338299410) := (r 5 (r 2 (r 31 (r 29 (c345 z) (r 9 (r 3 (r 30 (c34 z) (r 35 (c24 z) (c199 z))) (c346 z)) (c83 z))) (c43 z)) (c17 z)) (c41 z))
lemma c348 : Ban A (1099847189504,227633266690) := (r 4 (r 30 (c36 z) (r 5 (r 6 (r 7 (c54 z) (r 31 (c38 z) (c67 z))) (c53 z)) (c51 z))) (c347 z))
lemma c349 : Ban A (1117027057680,4294967296) := (r 30 (c36 z) (r 5 (r 6 (r 2 (c20 z) (r 3 (c30 z) (r 29 (r 35 (r 41 (c0 z) (c296 z)) (c25 z)) (c23 z)))) (c53 z)) (c51 z)))
lemma c350 : Ban A (19394461760,0) := (r 8 (c68 z) (r 33 (c58 z) (r 9 (r 35 (c203 z) (c75 z)) (c71 z))))
lemma c351 : Ban A (1099847188480,760209211394) := (r 10 (r 34 (r 2 (c20 z) (r 4 (c349 z) (r 31 (r 6 (c350 z) (r 7 (c66 z) (r 8 (c68 z) (r 3 (r 30 (c34 z) (c53 z)) (c229 z))))) (c43 z)))) (c348 z)) (c91 z))
lemma c352 : Ban A (1236950599680,0) := (r 10 (c86 z) (r 13 (c107 z) (r 39 (c92 z) (r 12 (r 36 (c94 z) (r 9 (r 29 (r 41 (c0 z) (c232 z)) (c85 z)) (c81 z))) (c102 z)))))
lemma c353 : Ban A (1116758622208,755914244120) := (r 28 (r 5 (r 30 (r 32 (c50 z) (r 1 (c18 z) (c351 z))) (c33 z)) (c41 z)) (c31 z))
lemma c354 : Ban A (1117027057664,141493402599424) := (r 1 (c18 z) (r 32 (r 0 (c3 z) (c9 z)) (c351 z)))
lemma c355 : Ban A (8,142002356674) := (r 2 (r 29 (c22 z) (r 35 (c24 z) (c253 z))) (c15 z))
lemma c356 : Ban A (8589934592,69256347652) := (r 35 (r 9 (c76 z) (c83 z)) (c27 z))
lemma c357 : Ban A (1116691513344,141493402599504) := (r 31 (r 8 (c68 z) (r 7 (c66 z) (r 26 (r 3 (r 33 (r 5 (r 28 (c354 z) (r 30 (r 32 (c50 z) (r 1 (r 2 (c16 z) (r 29 (r 35 (c28 z) (r 9 (r 10 (c78 z) (c91 z)) (c73 z))) (c356 z))) (c355 z))) (c37 z))) (c41 z)) (c57 z)) (c353 z)) (c55 z)))) (c43 z))
lemma c358 : Ban A (67108864,51539607808) := (r 7 (r 33 (c60 z) (c75 z)) (c65 z))
lemma c359 : Ban A (2181038112,86167781456) := (r 30 (r 32 (c50 z) (r 26 (r 35 (c330 z) (r 8 (r 7 (c62 z) (r 29 (c334 z) (r 9 (r 33 (c70 z) (c57 z)) (c83 z)))) (c358 z))) (c5 z))) (c37 z))
lemma c360 : Ban A (2415920129,34359738436) := (r 3 (r 30 (c34 z) (r 32 (r 26 (c3 z) (r 7 (r 8 (c62 z) (r 29 (r 9 (c78 z) (c73 z)) (c27 z))) (c55 z))) (c53 z))) (c25 z))
lemma c361 : Ban A (36507222272,64) := (r 7 (c62 z) (r 33 (c74 z) (c57 z)))
lemma c362 : Ban A (34930164896,272) := (r 9 (c78 z) (r 3 (c28 z) (r 30 (r 32 (c50 z) (r 26 (r 33 (c60 z) (c71 z)) (c5 z))) (c33 z))))
lemma c363 : Ban A (1099545198592,141493402599504) := (r 34 (c357 z) (r 31 (r 5 (r 28 (r 10 (r 1 (r 2 (c14 z) (r 27 (c344 z) (r 0 (r 35 (r 8 (c361 z) (r 7 (r 29 (c362 z) (r 3 (r 30 (c34 z) (r 32 (r 41 (c0 z) (r 26 (c310 z) (r 33 (c356 z) (c59 z)))) (c53 z))) (c23 z))) (c65 z))) (c360 z)) (c11 z)))) (c347 z)) (c91 z)) (c359 z)) (c41 z)) (c43 z)))
lemma c364 : Ban A (34359738632,68719476736) := (r 9 (c72 z) (r 29 (c28 z) (c83 z)))
lemma c365 : Ban A (1099545198592,141493402599440) := (r 6 (r 5 (r 32 (c48 z) (r 26 (r 33 (c58 z) (r 7 (c54 z) (r 31 (r 34 (c350 z) (r 8 (r 30 (c46 z) (r 3 (r 35 (c364 z) (r 9 (r 10 (r 28 (r 1 (r 2 (c14 z) (r 29 (c78 z) (c27 z))) (c351 z)) (c37 z)) (c91 z)) (c77 z))) (c33 z))) (c65 z))) (c43 z)))) (c5 z))) (c41 z)) (c363 z))
lemma c366 : Ban A (1099780079888,35433480704) := (r 3 (c30 z) (r 2 (r 34 (c20 z) (r 31 (r 5 (c38 z) (r 6 (r 32 (r 33 (r 41 (c0 z) (c298 z)) (c77 z)) (c51 z)) (c47 z))) (c321 z))) (c25 z)))
lemma c367 : Ban A (4294967329,128) := (r 6 (c48 z) (r 26 (c3 z) (c55 z)))
lemma c368 : Ban A (1100082069776,140910360789504) := (r 28 (c366 z) (r 3 (r 2 (c22 z) (r 34 (r 7 (c64 z) (r 31 (c68 z) (r 5 (r 1 (r 27 (c344 z) (r 0 (r 32 (c367 z) (r 6 (r 26 (r 33 (c58 z) (c77 z)) (c5 z)) (c53 z))) (c11 z))) (c15 z)) (c45 z)))) (c21 z))) (c35 z)))
lemma c369 : Ban A (8623489040,142002356232) := (r 26 (r 6 (c58 z) (r 31 (r 5 (c38 z) (c49 z)) (c201 z))) (c5 z))
lemma c370 : Ban A (1100082070800,140909287047168) := (r 9 (c78 z) (r 30 (r 28 (c36 z) (r 3 (c32 z) (r 33 (r 32 (r 5 (c50 z) (r 31 (r 34 (c68 z) (r 1 (r 6 (c52 z) (r 7 (c62 z) (r 26 (r 41 (c0 z) (c310 z)) (c55 z)))) (c19 z))) (c45 z))) (c369 z)) (c77 z)))) (c368 z)))
lemma c371 : Ban A (1103806611712,8858370112) := (r 26 (r 41 (c0 z) (r 1 (c310 z) (r 7 (r 34 (c64 z) (c19 z)) (c57 z)))) (c59 z))
lemma c372 : Ban A (1103806611712,146297323520) := (r 6 (r 5 (c48 z) (r 31 (r 34 (c68 z) (r 1 (r 7 (c62 z) (r 26 (r 41 (c0 z) (c310 z)) (c61 z))) (c19 z))) (c45 z))) (c371 z))
lemma c373 : Ban A (1099545199888,140978006523904) := (r 29 (c370 z) (r 3 (r 30 (c32 z) (r 9 (r 33 (c70 z) (r 28 (c30 z) (r 32 (c372 z) (r 6 (r 26 (r 7 (c54 z) (r 5 (r 31 (c38 z) (r 2 (r 41 (c0 z) (r 34 (c299 z) (c67 z))) (c27 z))) (c51 z))) (c5 z)) (c53 z))))) (c83 z))) (c29 z)))
lemma c374 : Ban A (8623489024,5368709120) := (r 6 (r 26 (c58 z) (c5 z)) (c53 z))
lemma c375 : Ban A (4294967364,173409304832) := (r 5 (c48 z) (r 33 (r 7 (c56 z) (r 1 (r 34 (c16 z) (c65 z)) (c227 z))) (c75 z)))
lemma c376 : Ban A (1099545199632,140978006523904) := (r 8 (c373 z) (r 9 (r 29 (c78 z) (r 33 (r 2 (r 3 (r 30 (c32 z) (r 32 (r 6 (c375 z) (r 5 (r 31 (c38 z) (r 7 (r 34 (r 41 (c0 z) (c295 z)) (c69 z)) (c63 z))) (c47 z))) (c374 z))) (c29 z)) (c356 z)) (c75 z))) (c73 z)))
lemma c377 : Ban A (1142998188208,0) := (r 8 (c74 z) (r 31 (c38 z) (r 41 (c0 z) (r 34 (c290 z) (c69 z)))))
lemma c378 : Ban A (1142998188176,137438953536) := (r 2 (c26 z) (r 5 (c377 z) (r 31 (r 34 (c66 z) (r 28 (r 30 (c36 z) (c47 z)) (c21 z))) (c45 z))))
lemma c379 : Ban A (1146756284432,140943646785600) := (r 9 (c76 z) (r 29 (r 7 (c378 z) (r 26 (r 0 (c3 z) (r 41 (c0 z) (r 1 (c310 z) (c9 z)))) (c55 z))) (c83 z)))
lemma c380 : Ban A (1103873720320,140737488355328) := (r 0 (c3 z) (r 1 (r 41 (c0 z) (c310 z)) (c9 z)))
lemma c381 : Ban A (34359738368,18522046464) := (r 2 (r 3 (c24 z) (c35 z)) (c21 z))
lemma c382 : Ban A (1138166350864,146095996928) := (r 6 (r 7 (r 5 (c48 z) (r 31 (r 8 (c62 z) (r 9 (r 34 (c66 z) (r 30 (c52 z) (r 28 (r 41 (c0 z) (r 2 (c293 z) (r 3 (c30 z) (r 29 (c78 z) (c23 z))))) (c381 z)))) (c71 z))) (c45 z))) (c61 z)) (c59 z))
lemma c383 : Ban A (1138166349840,141493402599424) := (r 10 (r 26 (c380 z) (r 33 (r 9 (c76 z) (r 29 (r 3 (c28 z) (r 2 (c26 z) (r 6 (r 5 (c48 z) (r 7 (c56 z) (r 8 (c74 z) (r 30 (c52 z) (r 1 (r 34 (r 28 (c18 z) (c35 z)) (c65 z)) (c217 z)))))) (c379 z)))) (c83 z))) (c382 z))) (c91 z))
lemma c384 : Ban A (1099847188496,4294967296) := (r 30 (c36 z) (r 6 (r 7 (c54 z) (r 5 (r 31 (c38 z) (r 34 (c349 z) (c67 z))) (c51 z))) (c53 z)))
lemma c385 : Ban A (34426847248,90462748672) := (r 2 (r 29 (c26 z) (r 9 (r 8 (c72 z) (r 31 (r 5 (c38 z) (r 6 (r 7 (c54 z) (c65 z)) (c49 z))) (c69 z))) (c83 z))) (c21 z))
lemma c386 : Ban A (16,142002356288) := (r 30 (r 3 (c32 z) (r 5 (r 31 (c38 z) (c201 z)) (c49 z))) (c53 z))
lemma c387 : Ban A (1099545200640,140737488355328) := (r 13 (c107 z) (r 38 (c111 z) (r 39 (c342 z) (r 12 (r 36 (c94 z) (r 37 (c352 z) (r 4 (r 10 (r 35 (r 32 (c383 z) (r 26 (r 28 (c384 z) (r 6 (r 34 (r 31 (c350 z) (r 5 (r 7 (c54 z) (r 8 (r 9 (c72 z) (r 29 (r 41 (c0 z) (c296 z)) (c83 z))) (c63 z))) (c45 z))) (c385 z)) (c386 z))) (c5 z))) (c376 z)) (c91 z)) (c365 z)))) (c102 z)))))
lemma c388 : Ban A (33603584,1548112371908608) := (r 46 (r 40 (r 11 (c387 z) (r 38 (c111 z) (r 12 (r 41 (c0 z) (r 39 (c104 z) (r 10 (r 36 (r 37 (c219 z) (c93 z)) (c99 z)) (c89 z)))) (c97 z)))) (c341 z)) (c339 z))
lemma c389 : Ban A (1236950597632,0) := (r 11 (c352 z) (r 38 (c111 z) (r 36 (r 41 (c0 z) (r 10 (c219 z) (r 12 (r 39 (c104 z) (c89 z)) (c97 z)))) (c99 z))))
lemma c390 : Ban A (0,412316862464) := (r 12 (r 39 (r 41 (c0 z) (c104 z)) (c93 z)) (c97 z))
lemma c391 : Ban A (141854213423168,2415919104) := (r 37 (c389 z) (r 5 (r 32 (c48 z) (r 0 (r 1 (c8 z) (r 2 (r 30 (c46 z) (r 3 (r 4 (r 26 (r 41 (c0 z) (c299 z)) (c5 z)) (c43 z)) (c35 z))) (c15 z))) (c2 z))) (c45 z)))
lemma c392 : Ban A (141854213423168,268435456) := (r 31 (r 26 (c350 z) (r 0 (r 1 (c8 z) (r 32 (r 5 (c48 z) (r 7 (c66 z) (r 8 (c68 z) (r 2 (r 30 (c52 z) (r 3 (r 29 (c22 z) (r 35 (c24 z) (r 37 (c389 z) (c227 z)))) (c35 z))) (c15 z))))) (c5 z))) (c1 z))) (c391 z))
lemma c393 : Ban A (141837033553922,0) := (r 0 (c8 z) (r 26 (r 32 (r 41 (c0 z) (c310 z)) (c2 z)) (c1 z)))
lemma c394 : Ban A (4395630656,0) := (r 0 (c3 z) (r 5 (c48 z) (r 7 (c54 z) (r 30 (c52 z) (r 33 (c58 z) (c202 z))))))
lemma c395 : Ban A (512,2147483840) := (r 8 (r 33 (c70 z) (c57 z)) (c63 z))
lemma c396 : Ban A (67108864,70061654082) := (r 2 (r 3 (r 29 (c22 z) (r 9 (r 4 (r 5 (r 31 (c38 z) (r 7 (r 34 (r 8 (c64 z) (r 33 (c60 z) (r 35 (c24 z) (c75 z)))) (c19 z)) (c395 z))) (c47 z)) (c37 z)) (c83 z))) (c35 z)) (c15 z))
lemma c397 : Ban A (268436480,10737418504) := (r 34 (r 2 (c20 z) (r 9 (r 29 (c78 z) (c23 z)) (c71 z))) (c69 z))
lemma c398 : Ban A (1792,8) := (r 29 (c78 z) (r 35 (c72 z) (c29 z)))
lemma c399 : Ban A (268436608,216895848450) := (r 4 (r 3 (c30 z) (r 8 (r 34 (c64 z) (r 2 (r 9 (c398 z) (r 29 (r 35 (c26 z) (c77 z)) (c83 z))) (c17 z))) (c397 z))) (c43 z))
lemma c400 : Ban A (1099847188640,2) := (r 37 (c389 z) (r 38 (c111 z) (r 11 (r 13 (c107 z) (r 39 (c342 z) (r 12 (r 36 (c94 z) (r 32 (r 0 (c3 z) (r 33 (c60 z) (r 10 (r 31 (r 4 (c38 z) (r 8 (c62 z) (r 30 (c50 z) (r 34 (c66 z) (r 25 (c231 z) (c4 z)))))) (c399 z)) (c91 z)))) (c351 z))) (c102 z)))) (c390 z))))
lemma c401 : Ban A (1110517497888,1073741826) := (r 4 (c38 z) (r 37 (c44 z) (r 38 (c111 z) (r 11 (r 13 (c107 z) (r 39 (c342 z) (r 12 (r 36 (c94 z) (r 10 (r 34 (r 8 (c68 z) (r 3 (r 2 (c20 z) (r 29 (r 35 (c28 z) (r 9 (c78 z) (c73 z))) (c356 z))) (c33 z))) (c347 z)) (c91 z))) (c102 z)))) (c390 z)))))
lemma c402 : Ban A (1099578753024,1073741890) := (r 37 (c389 z) (r 38 (c111 z) (r 11 (r 13 (c107 z) (r 39 (c342 z) (r 12 (r 36 (c94 z) (r 28 (r 5 (r 7 (c400 z) (r 33 (r 31 (c401 z) (r 8 (r 4 (r 9 (c70 z) (r 35 (c74 z) (c366 z))) (c43 z)) (c63 z))) (c57 z))) (c47 z)) (c396 z))) (c102 z)))) (c390 z))))
lemma c403 : Ban A (4,68719477504) := (r 29 (r 35 (c26 z) (c73 z)) (c83 z))
lemma c404 : Ban A (1103907274752,2) := (r 6 (c394 z) (r 30 (r 5 (c50 z) (r 37 (c389 z) (r 4 (r 3 (c32 z) (r 28 (c36 z) (r 2 (r 31 (r 34 (r 8 (c68 z) (r 38 (c111 z) (r 11 (r 13 (c107 z) (r 39 (c342 z) (r 12 (r 36 (c94 z) (r 9 (r 10 (r 29 (c78 z) (r 7 (c66 z) (r 33 (r 35 (c76 z) (c29 z)) (c57 z)))) (c91 z)) (c403 z))) (c102 z)))) (c390 z)))) (c19 z)) (c45 z)) (c15 z)))) (c41 z)))) (c402 z)))
lemma c405 : Ban A (141837100662784,0) := (r 1 (c393 z) (r 37 (c389 z) (r 32 (c404 z) (r 38 (c111 z) (r 11 (r 13 (c107 z) (r 39 (c342 z) (r 12 (r 36 (c94 z) (r 28 (c351 z) (r 34 (r 6 (c392 z) (r 4 (c386 z) (r 31 (r 8 (c68 z) (r 7 (c66 z) (r 3 (c355 z) (c31 z)))) (c43 z)))) (c19 z)))) (c102 z)))) (c390 z))))))
lemma c406 : Ban A (141837033554432,268435456) := (r 1 (c393 z) (r 2 (r 34 (r 6 (c392 z) (r 26 (c405 z) (r 7 (r 31 (c66 z) (r 37 (c389 z) (r 4 (r 5 (r 33 (r 41 (c0 z) (r 3 (c295 z) (r 38 (c111 z) (r 11 (r 39 (c342 z) (r 10 (r 29 (c78 z) (r 35 (c76 z) (c29 z))) (c91 z))) (c390 z))))) (c59 z)) (c45 z)) (c43 z)))) (c55 z)))) (c19 z)) (c15 z)))
lemma c407 : Ban A (1108370014720,2) := (r 37 (c389 z) (r 38 (c111 z) (r 11 (r 39 (c342 z) (r 10 (r 29 (c78 z) (r 35 (c76 z) (r 3 (r 4 (c30 z) (r 30 (c34 z) (r 36 (c80 z) (r 2 (r 34 (c20 z) (c199 z)) (c356 z))))) (c29 z)))) (c91 z))) (c390 z))))
lemma c408 : Ban A (141837033554432,0) := (r 28 (r 1 (c393 z) (r 33 (c407 z) (r 26 (c405 z) (r 32 (r 7 (r 6 (r 5 (c48 z) (r 37 (c389 z) (r 31 (r 8 (c62 z) (r 35 (r 4 (r 38 (c111 z) (r 11 (r 39 (c342 z) (r 10 (c382 z) (c91 z))) (c390 z))) (c41 z)) (c75 z))) (c45 z)))) (c59 z)) (c61 z)) (c5 z))))) (c406 z))
lemma c409 : Ban A (1105954095104,34426847746) := (r 8 (r 34 (c68 z) (r 2 (r 7 (c62 z) (r 6 (r 28 (r 33 (r 41 (c0 z) (c298 z)) (c77 z)) (c19 z)) (c55 z))) (c17 z))) (c73 z))
lemma c410 : Ban A (1105954095105,67109378) := (r 37 (c389 z) (r 38 (c111 z) (r 11 (r 13 (c107 z) (r 39 (c342 z) (r 12 (r 36 (c94 z) (r 29 (r 35 (r 2 (c26 z) (r 34 (r 7 (c66 z) (r 5 (c367 z) (r 4 (r 28 (r 3 (c28 z) (r 8 (c68 z) (r 30 (c36 z) (c217 z)))) (c15 z)) (c41 z)))) (c17 z))) (c409 z)) (c83 z))) (c102 z)))) (c390 z))))
lemma c411 : Ban A (141837033553920,0) := (r 1 (c393 z) (r 26 (c405 z) (r 32 (r 0 (r 9 (c408 z) (r 31 (c410 z) (r 37 (c389 z) (r 5 (r 30 (c50 z) (r 6 (c48 z) (r 7 (r 38 (c111 z) (r 11 (r 13 (c107 z) (r 39 (c342 z) (r 12 (r 36 (c94 z) (r 29 (r 33 (r 4 (r 35 (c377 z) (r 8 (r 28 (c366 z) (r 2 (r 3 (c22 z) (c35 z)) (c15 z))) (c73 z))) (c43 z)) (c59 z)) (c83 z))) (c102 z)))) (c390 z))) (c55 z)))) (c45 z))))) (c1 z)) (c5 z))))
lemma c412 : Ban A (16,34359738374) := (r 3 (r 28 (c30 z) (c15 z)) (c25 z))
lemma c413 : Ban A (549755814912,68719476736) := (r 11 (c88 z) (r 12 (r 41 (c0 z) (c104 z)) (c95 z)))
lemma c414 : Ban A (687194767360,68719476736) := (r 11 (c92 z) (r 12 (r 41 (c0 z) (c104 z)) (c95 z)))
lemma c415 : Ban A (16,141733920832) := (r 28 (r 30 (c36 z) (c53 z)) (c386 z))
lemma c416 : Ban A (70368761511936,1975822395113475) := (r 27 (r 20 (c151 z) (r 21 (r 22 (c165 z) (r 23 (r 16 (r 43 (r 17 (c125 z) (r 44 (c181 z) (r 45 (c119 z) (c257 z)))) (c178 z)) (c343 z)) (c176 z))) (c158 z))) (c7 z))
lemma c417 : Ban A (134250496,1407374884077568) := (r 45 (r 16 (c119 z) (r 17 (r 18 (c133 z) (c144 z)) (c128 z))) (c148 z))
lemma c418 : Ban A (151650304,1125899906842624) := (r 44 (c137 z) (r 23 (r 18 (c133 z) (r 45 (c213 z) (c146 z))) (c186 z)))
lemma c419 : Ban A (140737505165312,1971424348602371) := (r 27 (r 19 (r 17 (c418 z) (r 16 (r 42 (c117 z) (r 46 (c416 z) (r 20 (r 21 (c159 z) (c170 z)) (c156 z)))) (c128 z))) (c417 z)) (c7 z))
lemma c420 : Ban A (140737488355328,356241767399424) := (r 20 (r 21 (c159 z) (c170 z)) (c156 z))
lemma c421 : Ban A (140737505689600,845524576108544) := (r 16 (r 42 (c117 z) (r 46 (r 20 (c151 z) (r 21 (r 44 (r 23 (c181 z) (r 22 (c165 z) (c176 z))) (c138 z)) (c158 z))) (c420 z))) (c128 z))
lemma c422 : Ban A (70368761610240,564049599266816) := (r 20 (c151 z) (r 21 (r 22 (c165 z) (r 43 (r 16 (c125 z) (r 42 (c153 z) (r 23 (r 44 (c181 z) (r 18 (r 45 (c141 z) (c124 z)) (c140 z))) (c176 z)))) (c178 z))) (c158 z)))
lemma c423 : Ban A (140737505689600,1971424482820096) := (r 17 (r 46 (c422 z) (r 42 (r 45 (c121 z) (r 18 (r 22 (r 16 (c117 z) (r 43 (r 23 (c173 z) (r 44 (c135 z) (c186 z))) (c130 z))) (c172 z)) (c146 z))) (c420 z))) (c421 z))
lemma c424 : Ban A (140737488388096,1407374884077568) := (r 45 (r 42 (c121 z) (r 20 (r 21 (c159 z) (r 22 (r 16 (c119 z) (r 43 (r 23 (c173 z) (r 17 (r 18 (r 44 (c135 z) (c186 z)) (c144 z)) (c128 z))) (c130 z))) (c168 z))) (c150 z))) (c148 z))
lemma c425 : Ban A (50380800,1970324836974592) := (r 47 (r 19 (r 40 (c411 z) (r 27 (r 1 (c12 z) (r 0 (c10 z) (c419 z))) (c423 z))) (c424 z)) (c388 z))
lemma c426 : Ban A (351843721412608,1099511627776) := (r 20 (c151 z) (r 21 (c169 z) (c158 z)))
lemma c427 : Ban A (0,633318699892736) := (r 22 (r 43 (r 23 (c173 z) (c212 z)) (c126 z)) (c166 z))
lemma c428 : Ban A (422212481875968,1764716162711552) := (r 20 (r 21 (c159 z) (r 16 (r 43 (c129 z) (r 23 (r 44 (c181 z) (r 27 (r 0 (c10 z) (r 1 (c12 z) (r 45 (c119 z) (c235 z)))) (c138 z))) (c180 z))) (c427 z))) (c156 z))
lemma c429 : Ban A (281474994143232,1693247906775040) := (r 27 (c418 z) (r 43 (c131 z) (r 23 (r 44 (c181 z) (r 18 (r 16 (c127 z) (r 45 (c141 z) (c124 z))) (c140 z))) (c180 z))))
lemma c430 : Ban A (281474994012160,567348000129024) := (r 45 (r 18 (c141 z) (r 44 (r 23 (c181 z) (r 22 (r 21 (c167 z) (r 46 (c171 z) (c212 z))) (c176 z))) (c136 z))) (c124 z))
lemma c431 : Ban A (281474993520640,1764716164808704) := (r 47 (c428 z) (c164 z))
lemma c432 : Ban A (50905088,1693247906775040) := (r 48 (r 17 (c429 z) (r 16 (r 43 (c129 z) (r 22 (r 21 (c167 z) (r 46 (c171 z) (r 40 (r 20 (r 47 (c161 z) (r 11 (c387 z) (r 37 (c389 z) (r 38 (c111 z) (c390 z))))) (c156 z)) (c431 z)))) (c178 z))) (c430 z))) (c425 z))
lemma c433 : Ban A (285873040556032,562949953552384) := (r 16 (c117 z) (r 46 (c153 z) (r 21 (r 22 (c167 z) (r 23 (r 43 (r 27 (c241 z) (r 44 (c181 z) (c138 z))) (c126 z)) (c176 z))) (c427 z))))
lemma c434 : Ban A (50905088,1688849860263936) := (r 48 (r 42 (r 17 (r 43 (c131 z) (r 22 (r 20 (c149 z) (r 21 (c167 z) (r 40 (r 47 (c209 z) (c160 z)) (c158 z)))) (c178 z))) (c433 z)) (c432 z)) (c425 z))
lemma c435 : Ban A (0,3940649673949184) := (r 25 (r 41 (c0 z) (r 14 (r 24 (r 15 (r 19 (c434 z) (r 45 (r 42 (c121 z) (r 46 (r 48 (r 22 (c171 z) (r 43 (r 17 (c131 z) (r 20 (r 23 (r 27 (c262 z) (r 44 (c181 z) (c138 z))) (c176 z)) (c150 z))) (c178 z))) (c425 z)) (c154 z))) (c148 z))) (c116 z)) (c194 z)) (c115 z))) (c196 z))
lemma c436 : Ban A (562949970247680,0) := (r 41 (c0 z) (r 25 (c189 z) (c197 z)))
lemma c437 : Ban A (351843754983424,0) := (r 40 (r 20 (c151 z) (r 21 (c169 z) (r 47 (c411 z) (c160 z)))) (c426 z))
lemma c438 : Ban A (299067196424192,1125899911036928) := (r 45 (c119 z) (r 18 (r 27 (c139 z) (r 42 (c117 z) (r 19 (r 46 (c437 z) (r 20 (r 21 (r 47 (c159 z) (r 40 (c157 z) (r 39 (r 11 (r 36 (c340 z) (r 10 (c413 z) (r 37 (c414 z) (c304 z)))) (c336 z)) (c313 z)))) (c166 z)) (c156 z))) (c148 z)))) (c146 z)))
lemma c439 : Ban A (844424963735552,1125899906842624) := (r 24 (c189 z) (r 23 (r 22 (c175 z) (r 44 (r 16 (c438 z) (r 43 (c179 z) (r 17 (r 18 (c135 z) (r 19 (r 45 (r 42 (c121 z) (r 46 (c437 z) (r 20 (r 21 (c239 z) (c166 z)) (c156 z)))) (c146 z)) (c144 z))) (c126 z)))) (c188 z))) (c184 z)))
lemma c440 : Ban A (0,3377699720527872) := (r 49 (r 41 (c0 z) (r 14 (r 15 (r 24 (c436 z) (r 23 (r 43 (c179 z) (r 25 (r 48 (c439 z) (r 16 (r 17 (r 22 (c175 z) (r 21 (r 46 (c211 z) (c172 z)) (c168 z))) (c132 z)) (c130 z))) (c192 z))) (c184 z))) (c116 z)) (c115 z))) (c435 z))
lemma c441 : Ban A (633318699892736,0) := (r 22 (c165 z) (r 43 (c125 z) (r 23 (c211 z) (c174 z))))
lemma c442 : Ban A (70368878395392,322156936429568) := (r 47 (r 0 (c10 z) (r 1 (c12 z) (c279 z))) (c341 z))
lemma c443 : Ban A (1099547295744,0) := (r 47 (c163 z) (r 11 (c387 z) (r 37 (c389 z) (r 38 (c111 z) (c390 z)))))
lemma c444 : Ban A (1196268651053056,282574493712384) := (r 16 (r 42 (c117 z) (r 19 (r 18 (c143 z) (r 27 (r 44 (r 23 (c185 z) (r 24 (c187 z) (r 45 (c119 z) (c442 z)))) (c136 z)) (c134 z))) (c150 z))) (c128 z))
lemma c445 : Ban A (1125899906842624,4398047625216) := (r 45 (r 19 (c147 z) (c150 z)) (c124 z))
lemma c446 : Ban A (1196268651200512,13631488) := (r 49 (r 24 (c436 z) (r 44 (r 18 (c135 z) (r 43 (r 16 (c125 z) (r 42 (r 45 (c121 z) (r 19 (c153 z) (c142 z))) (c445 z))) (c174 z))) (c182 z))) (c176 z))
lemma c447 : Ban A (70368779829248,2533274790395904) := (r 41 (c0 z) (r 14 (r 40 (c443 z) (r 47 (r 20 (c159 z) (r 15 (r 50 (r 22 (c165 z) (r 17 (r 23 (r 24 (c183 z) (r 49 (r 16 (c211 z) (r 43 (c179 z) (c130 z))) (c194 z))) (c446 z)) (c444 z))) (c440 z)) (c116 z))) (c341 z))) (c115 z)))
lemma c448 : Ban A (12582912,2251799813685248) := (r 49 (c175 z) (r 24 (r 50 (c183 z) (c435 z)) (c194 z)))
lemma c449 : Ban A (33570816,3145728) := (r 40 (r 47 (c411 z) (c160 z)) (c158 z))
lemma c450 : Ban A (1099545198592,0) := (r 37 (c389 z) (r 38 (c111 z) (r 11 (r 47 (c411 z) (c387 z)) (c390 z))))
lemma c451 : Ban A (1196268652167168,0) := (r 18 (c207 z) (r 19 (c151 z) (r 45 (c119 z) (c142 z))))
lemma c452 : Ban A (70368777732096,2533274790395904) := (r 41 (c0 z) (r 14 (r 21 (c447 z) (r 20 (r 15 (r 50 (r 16 (c451 z) (r 42 (c155 z) (r 45 (r 18 (c145 z) (r 22 (r 43 (r 49 (c177 z) (r 24 (r 44 (c187 z) (r 27 (r 40 (c450 z) (r 47 (r 0 (c10 z) (r 1 (c12 z) (r 19 (c151 z) (r 23 (c173 z) (c278 z))))) (c164 z))) (c140 z))) (c194 z))) (c130 z)) (c168 z))) (c124 z)))) (c440 z)) (c116 z)) (c449 z))) (c115 z)))
lemma c453 : Ban A (0,2251799847239680) := (r 41 (c0 z) (r 14 (r 15 (r 24 (r 49 (c197 z) (c196 z)) (c192 z)) (c116 z)) (c115 z)))
lemma c454 : Ban A (43980465111040,2269391999729664) := (r 25 (r 50 (r 19 (c147 z) (r 41 (c0 z) (r 15 (r 42 (c121 z) (r 46 (r 48 (r 17 (c131 z) (r 18 (c145 z) (c136 z))) (c452 z)) (c154 z))) (c116 z)))) (c440 z)) (c453 z))
lemma c455 : Ban A (70368748371968,2251799813685248) := (r 48 (c171 z) (r 25 (c452 z) (c453 z)))
lemma c456 : Ban A (290271073927168,633318697598976) := (r 16 (c129 z) (r 17 (c131 z) (r 21 (c167 z) (r 23 (c173 z) (c212 z)))))
lemma c457 : Ban A (1134696006320128,105553116790784) := (r 18 (r 20 (c236 z) (c152 z)) (c142 z))
lemma c458 : Ban A (1125899906875392,687194775814144) := (r 43 (r 22 (r 48 (c456 z) (r 17 (r 21 (r 19 (r 18 (c143 z) (r 27 (r 42 (r 20 (c149 z) (r 47 (r 0 (c10 z) (r 1 (c12 z) (c260 z))) (c162 z))) (c124 z)) (c140 z))) (c457 z)) (c170 z)) (c128 z))) (c176 z)) (c180 z))
lemma c459 : Ban A (16777216,2251799813685248) := (r 50 (r 23 (c183 z) (r 25 (r 41 (c0 z) (r 14 (r 40 (c450 z) (r 44 (c187 z) (r 15 (r 49 (c436 z) (r 22 (r 46 (c455 z) (r 43 (r 45 (c454 z) (r 16 (r 17 (c125 z) (r 18 (r 19 (c143 z) (r 42 (c117 z) (c154 z))) (c136 z))) (c458 z))) (c180 z))) (c176 z))) (c116 z)))) (c115 z))) (c453 z))) (c440 z))
lemma c460 : Ban A (1125899911069696,80264374124544) := (r 16 (r 42 (c117 z) (r 19 (r 18 (c143 z) (r 27 (r 48 (r 21 (c167 z) (r 47 (r 0 (c10 z) (r 1 (c12 z) (r 45 (c119 z) (c264 z)))) (c164 z))) (c132 z)) (c134 z))) (c154 z))) (c126 z))
lemma c461 : Ban A (33570816,140737622573056) := (r 40 (c450 z) (r 39 (r 11 (r 36 (c340 z) (r 10 (c413 z) (r 37 (c414 z) (c304 z)))) (c336 z)) (c313 z)))
lemma c462 : Ban A (140737488584704,70368744177664) := (r 42 (c117 z) (r 20 (r 21 (c159 z) (r 48 (c127 z) (c170 z))) (c156 z)))
lemma c463 : Ban A (1125899906842624,74766790754304) := (r 45 (r 19 (c147 z) (c154 z)) (c124 z))
lemma c464 : Ban A (4194304,2322168557862912) := (r 23 (c448 z) (r 24 (c459 z) (r 25 (r 41 (c0 z) (r 14 (r 40 (c450 z) (r 50 (r 15 (r 49 (r 43 (c177 z) (r 17 (r 44 (r 18 (c135 z) (r 27 (c137 z) (r 47 (r 16 (c462 z) (r 42 (r 45 (c121 z) (r 19 (r 20 (c149 z) (r 21 (r 48 (c167 z) (c130 z)) (c158 z))) (c142 z))) (c463 z))) (c461 z)))) (c182 z)) (c460 z))) (c194 z)) (c116 z)) (c440 z))) (c115 z))) (c453 z))))
lemma c465 : Ban A (562949989089280,105553133633536) := (r 18 (r 20 (r 47 (c159 z) (r 27 (r 44 (c139 z) (r 23 (r 17 (c133 z) (r 43 (c179 z) (c126 z))) (c182 z))) (c461 z))) (c152 z)) (c142 z))
lemma c466 : Ban A (1411773064839168,196608) := (r 18 (c143 z) (r 43 (r 44 (c220 z) (c136 z)) (c126 z)))
lemma c467 : Ban A (1125900041617408,71468260065280) := (r 42 (r 20 (c149 z) (r 47 (r 0 (c10 z) (r 1 (c12 z) (r 18 (c143 z) (r 48 (r 17 (r 43 (c131 z) (r 44 (c137 z) (c238 z))) (c466 z)) (c172 z))))) (c162 z))) (c463 z))
lemma c468 : Ban A (1688849893867520,70368765214720) := (r 21 (r 42 (r 45 (c121 z) (r 19 (r 18 (c143 z) (r 40 (c443 z) (r 27 (c467 z) (r 44 (r 23 (c185 z) (r 17 (r 48 (r 43 (c131 z) (c174 z)) (c172 z)) (c134 z))) (c140 z))))) (c465 z))) (c463 z)) (c166 z))
lemma c469 : Ban A (0,2322168557862912) := (r 22 (c464 z) (r 50 (r 41 (c0 z) (r 15 (r 24 (c459 z) (r 49 (r 25 (r 14 (r 16 (r 48 (r 17 (c127 z) (r 43 (c129 z) (r 23 (r 44 (c185 z) (r 18 (r 42 (c117 z) (r 19 (c143 z) (c154 z))) (c136 z))) (c174 z)))) (c172 z)) (c468 z)) (c115 z)) (c453 z)) (c194 z))) (c116 z))) (c440 z)))
lemma c470 : Ban A (1477743628812288,131072) := (r 16 (c451 z) (r 42 (c155 z) (r 45 (r 18 (c145 z) (r 27 (r 43 (r 44 (c233 z) (c136 z)) (c126 z)) (c134 z))) (c124 z))))
lemma c471 : Ban A (0,2251799813685248) := (r 25 (r 41 (c0 z) (r 14 (r 46 (r 48 (r 21 (c169 z) (r 20 (r 15 (r 50 (r 16 (c451 z) (r 42 (c155 z) (r 45 (r 18 (c145 z) (r 22 (c455 z) (r 17 (r 43 (c131 z) (r 23 (r 44 (c185 z) (r 27 (r 40 (c450 z) (r 47 (r 0 (c10 z) (r 1 (c12 z) (r 19 (c426 z) (c256 z)))) (c164 z))) (c140 z))) (c174 z))) (c470 z)))) (c124 z)))) (c440 z)) (c116 z)) (c449 z))) (c452 z)) (c469 z)) (c115 z))) (c453 z))
lemma c472 : Ban A (32768,26388284112896) := (r 51 (r 14 (c114 z) (r 45 (r 42 (c121 z) (r 41 (c0 z) (r 49 (r 25 (c195 z) (c272 z)) (c178 z)))) (c142 z))) (c471 z))
lemma c473 : Ban A (1196268651544576,65536) := (r 42 (c153 z) (r 20 (c151 z) (c445 z)))
lemma c474 : Ban A (1196268651020288,8796093349888) := (r 19 (c473 z) (r 48 (r 22 (c171 z) (r 23 (r 44 (c185 z) (r 15 (c472 z) (r 41 (c0 z) (r 14 (r 27 (r 42 (r 20 (c155 z) (r 21 (c169 z) (r 40 (r 47 (r 49 (r 51 (r 25 (c195 z) (c306 z)) (c471 z)) (c178 z)) (c160 z)) (c158 z)))) (c118 z)) (c140 z)) (c113 z))))) (c174 z))) (c130 z)))
lemma c475 : Ban A (70368744308736,8796093349888) := (r 50 (c474 z) (r 19 (r 48 (r 22 (c171 z) (r 23 (r 20 (c151 z) (r 21 (c169 z) (r 40 (r 45 (r 47 (r 49 (r 15 (c261 z) (r 42 (c153 z) (c118 z))) (c178 z)) (c160 z)) (c146 z)) (c158 z)))) (c174 z))) (c130 z)) (c144 z)))
lemma c476 : Ban A (70368744308736,8796093087744) := (r 18 (r 48 (r 22 (c171 z) (r 49 (r 51 (r 24 (c193 z) (r 44 (c135 z) (r 50 (r 45 (c145 z) (r 42 (r 20 (c155 z) (r 21 (c169 z) (r 27 (c133 z) (r 41 (c0 z) (r 25 (c195 z) (r 14 (r 15 (c114 z) (c120 z)) (c302 z))))))) (c124 z))) (c188 z)))) (c471 z)) (c178 z))) (c130 z)) (c475 z))
lemma c477 : Ban A (8796093022208,17592236376064) := (r 23 (r 49 (c179 z) (c190 z)) (c182 z))
lemma c478 : Ban A (1205064744042496,17592354881536) := (r 41 (c0 z) (r 21 (r 22 (c165 z) (r 24 (r 23 (c183 z) (r 51 (r 49 (c193 z) (c176 z)) (c115 z))) (c477 z))) (c302 z)))
lemma c479 : Ban A (74766790852608,65536) := (r 19 (c153 z) (r 45 (c121 z) (r 50 (r 18 (r 44 (c135 z) (r 43 (r 51 (r 14 (c114 z) (r 20 (c155 z) (r 27 (c133 z) (r 25 (r 24 (c191 z) (r 48 (c131 z) (r 49 (c195 z) (r 22 (r 23 (c173 z) (c182 z)) (c243 z))))) (c478 z))))) (c471 z)) (c476 z))) (c142 z)) (c148 z))))
lemma c480 : Ban A (79164837199872,303465226108928) := (r 50 (r 19 (c473 z) (r 23 (r 22 (c173 z) (r 20 (r 21 (r 40 (c157 z) (r 47 (c159 z) (c210 z))) (c168 z)) (c445 z))) (c182 z))) (c188 z))
lemma c481 : Ban A (1152288219463680,0) := (r 51 (r 22 (c215 z) (r 23 (c185 z) (r 49 (c195 z) (c176 z)))) (c471 z))
lemma c482 : Ban A (70368777863168,4398046576640) := (r 51 (r 24 (c191 z) (r 43 (r 48 (c131 z) (r 44 (r 18 (c135 z) (r 27 (c137 z) (r 49 (c195 z) (r 50 (c481 z) (r 22 (r 23 (c173 z) (c184 z)) (c224 z)))))) (c480 z))) (c476 z))) (c471 z))
lemma c483 : Ban A (26388287455232,33554432) := (r 24 (c181 z) (r 49 (c179 z) (c190 z)))
lemma c484 : Ban A (96757023375360,1125899940413440) := (r 23 (c483 z) (r 24 (r 18 (c135 z) (r 19 (r 20 (c151 z) (r 27 (c137 z) (r 41 (c0 z) (r 21 (r 22 (c165 z) (r 49 (r 51 (c193 z) (c115 z)) (c176 z))) (c302 z))))) (c144 z))) (c184 z)))
lemma c485 : Ban A (35184397910016,17592186044416) := (r 18 (c141 z) (r 27 (c213 z) (c140 z)))
lemma c486 : Ban A (114349209452544,1130297986908160) := (r 51 (r 14 (c114 z) (r 44 (c484 z) (r 24 (r 23 (r 19 (c485 z) (r 20 (r 22 (c173 z) (r 48 (c131 z) (r 21 (r 47 (c424 z) (r 40 (c157 z) (c210 z))) (c168 z)))) (c150 z))) (c186 z)) (c188 z)))) (c440 z))
lemma c487 : Ban A (1134696008253440,33554432) := (r 24 (c183 z) (r 49 (c179 z) (c190 z)))
lemma c488 : Ban A (1048576,285873027940352) := (r 21 (r 40 (c157 z) (r 47 (c159 z) (c210 z))) (c168 z))
lemma c489 : Ban A (70368744341504,65536) := (r 42 (c479 z) (r 25 (c482 z) (r 45 (r 43 (r 50 (r 19 (c147 z) (r 48 (c131 z) (r 20 (r 22 (r 49 (c177 z) (r 24 (r 51 (r 14 (c114 z) (r 18 (c145 z) (r 23 (c487 z) (r 41 (c0 z) (r 44 (c187 z) (c248 z)))))) (c471 z)) (c190 z))) (c488 z)) (c150 z)))) (c486 z)) (c476 z)) (c124 z))))
lemma c490 : Ban A (1161084295708672,134217728) := (r 18 (c145 z) (r 44 (c187 z) (c140 z)))
lemma c491 : Ban A (131072,1125899915755520) := (r 18 (r 44 (c135 z) (c186 z)) (c144 z))
lemma c492 : Ban A (1262239348834304,0) := (r 41 (c0 z) (r 25 (c481 z) (r 21 (c282 z) (r 48 (c131 z) (r 22 (r 24 (c187 z) (r 49 (c177 z) (c190 z))) (c168 z))))))
lemma c493 : Ban A (118747255947264,8388608) := (r 19 (c153 z) (r 50 (r 44 (c492 z) (r 24 (r 27 (r 20 (c155 z) (r 51 (r 49 (c193 z) (r 22 (r 21 (c165 z) (r 40 (r 47 (r 41 (c0 z) (r 25 (c191 z) (c306 z))) (c160 z)) (c158 z))) (c176 z))) (c471 z))) (c490 z)) (c182 z))) (c491 z)))
lemma c494 : Ban A (1244647162773504,32768) := (r 18 (c145 z) (r 41 (c0 z) (r 14 (r 44 (c492 z) (r 27 (r 20 (c155 z) (r 23 (r 24 (c183 z) (r 49 (c179 z) (r 25 (r 40 (c450 z) (r 47 (r 0 (c10 z) (r 1 (c12 z) (c300 z))) (c162 z))) (c190 z)))) (c493 z))) (c140 z))) (c113 z))))
lemma c495 : Ban A (70368744308736,65536) := (r 15 (c489 z) (r 41 (c0 z) (r 14 (r 42 (r 45 (r 43 (r 23 (r 22 (c173 z) (r 48 (c131 z) (r 21 (r 19 (c153 z) (r 50 (c494 z) (r 18 (r 44 (c135 z) (r 24 (r 51 (r 25 (c191 z) (c265 z)) (c471 z)) (c188 z))) (c144 z)))) (c168 z)))) (c493 z)) (c476 z)) (c120 z)) (c118 z)) (c113 z))))
lemma c496 : Ban A (8796101541888,70368744177664) := (r 48 (c131 z) (r 22 (c173 z) (c172 z)))
lemma c497 : Ban A (316659374096384,87960930222080) := (r 43 (c131 z) (r 50 (c183 z) (r 51 (r 49 (c193 z) (r 22 (r 19 (c485 z) (r 42 (r 41 (c0 z) (r 25 (c191 z) (r 14 (c245 z) (r 15 (c121 z) (c113 z))))) (c154 z))) (c178 z))) (c440 z))))
lemma c498 : Ban A (131072,1143492092952576) := (r 24 (r 23 (r 46 (c495 z) (r 43 (c496 z) (r 48 (r 45 (c497 z) (r 15 (r 51 (r 14 (c114 z) (r 19 (r 42 (r 20 (c149 z) (r 49 (c193 z) (r 22 (r 21 (c167 z) (r 27 (c418 z) (r 41 (c0 z) (r 25 (c191 z) (c302 z))))) (c178 z)))) (c124 z)) (c148 z))) (c440 z)) (c120 z))) (c130 z)))) (c186 z)) (c188 z))
lemma c499 : Ban A (281474989293568,1196268802342912) := (r 21 (c167 z) (r 49 (c175 z) (c244 z)))
lemma c500 : Ban A (4398046511104,1196268651347968) := (r 19 (r 20 (c149 z) (r 15 (r 45 (c121 z) (c146 z)) (c208 z))) (c144 z))
lemma c501 : Ban A (8519680,1125899906908160) := (r 44 (r 18 (c135 z) (r 46 (c495 z) (r 42 (c500 z) (r 15 (r 19 (r 20 (r 24 (c181 z) (r 27 (c137 z) (r 43 (c496 z) (r 48 (r 22 (c499 z) (r 21 (r 45 (r 49 (c239 z) (c178 z)) (c146 z)) (c166 z))) (c130 z))))) (c156 z)) (c144 z)) (c118 z))))) (c498 z))
lemma c502 : Ban A (131072,1125899906908160) := (r 44 (r 18 (c135 z) (r 46 (c495 z) (r 42 (c500 z) (r 15 (r 19 (r 20 (r 23 (c501 z) (r 24 (r 51 (r 49 (c193 z) (r 22 (r 43 (r 45 (r 21 (c222 z) (r 48 (c429 z) (c170 z))) (c146 z)) (c180 z)) (c176 z))) (c440 z)) (c184 z))) (c156 z)) (c144 z)) (c118 z))))) (c498 z))
lemma c503 : Ban A (1161084298870784,0) := (r 27 (r 41 (c0 z) (r 51 (r 25 (c191 z) (c301 z)) (c459 z))) (c490 z))
lemma c504 : Ban A (1134695999864832,562949978587136) := (r 22 (r 44 (r 51 (r 25 (c215 z) (c190 z)) (c194 z)) (c182 z)) (c176 z))
lemma c505 : Ban A (1165482344316928,70368744177664) := (r 19 (c147 z) (r 20 (r 14 (c503 z) (r 15 (c121 z) (r 41 (c0 z) (c113 z)))) (c152 z)))
lemma c506 : Ban A (131072,281474976776192) := (r 46 (c495 z) (r 21 (r 50 (r 43 (r 22 (r 49 (c177 z) (r 23 (c496 z) (r 24 (r 42 (r 45 (c505 z) (r 15 (r 51 (r 14 (c114 z) (r 19 (r 18 (c143 z) (r 20 (c149 z) (r 44 (c187 z) (r 41 (c0 z) (r 25 (c191 z) (c268 z)))))) (c457 z))) (c471 z)) (c120 z))) (c463 z)) (c504 z)))) (c172 z)) (c130 z)) (c502 z)) (c170 z)))
lemma c507 : Ban A (1125899923619840,8796093022208) := (r 23 (c183 z) (r 49 (r 51 (c193 z) (c459 z)) (c180 z)))
lemma c508 : Ban A (4398047035392,2097152) := (r 46 (c153 z) (r 22 (r 20 (c149 z) (r 40 (r 47 (r 48 (c209 z) (c170 z)) (c160 z)) (c158 z))) (c166 z)))
lemma c509 : Ban A (131072,8454144) := (r 48 (r 43 (c131 z) (r 22 (r 46 (c495 z) (r 50 (r 42 (r 49 (r 51 (r 24 (c193 z) (r 44 (r 18 (c135 z) (r 21 (c167 z) (r 25 (c195 z) (r 19 (c508 z) (r 45 (r 41 (c0 z) (r 14 (c269 z) (r 15 (c121 z) (c113 z)))) (c142 z)))))) (c182 z))) (c471 z)) (c180 z)) (c463 z)) (c502 z))) (c174 z))) (c506 z))
lemma c510 : Ban A (142606336,70368763084800) := (r 22 (r 49 (c175 z) (r 25 (r 41 (c0 z) (r 14 (r 40 (c450 z) (r 47 (r 0 (c10 z) (r 1 (c12 z) (c300 z))) (c164 z))) (c113 z))) (c190 z))) (c166 z))
lemma c511 : Ban A (1446957311590400,79164837199872) := (r 15 (c121 z) (r 41 (c0 z) (r 14 (r 24 (c183 z) (r 18 (c145 z) (r 44 (c185 z) (r 27 (r 21 (r 22 (c167 z) (r 49 (r 51 (r 25 (c195 z) (c301 z)) (c469 z)) (c178 z))) (c510 z)) (c140 z))))) (c113 z))))
lemma c512 : Ban A (1407374895513600,0) := (r 22 (c167 z) (r 43 (c131 z) (r 49 (c258 z) (c178 z))))
lemma c513 : Ban A (284004720784,137438953478) := (r 34 (r 31 (c66 z) (r 5 (r 35 (r 41 (c0 z) (c277 z)) (c412 z)) (c45 z))) (c17 z))
lemma c514 : Ban A (274877915152,206225539650) := (r 7 (r 29 (r 33 (r 2 (r 35 (c26 z) (r 8 (r 31 (c62 z) (r 34 (c64 z) (c204 z))) (c73 z))) (c513 z)) (c59 z)) (c83 z)) (c55 z))
lemma c515 : Ban A (274877915152,206225539138) := (r 9 (r 41 (c0 z) (r 39 (c105 z) (r 10 (r 29 (c78 z) (r 33 (r 35 (c76 z) (r 3 (r 28 (c30 z) (r 2 (r 30 (c32 z) (r 5 (r 7 (r 34 (c287 z) (c19 z)) (c55 z)) (c47 z))) (c412 z))) (c29 z))) (c59 z))) (c91 z)))) (c514 z))
lemma c516 : Ban A (4294967380,172335562754) := (r 3 (r 30 (c32 z) (r 8 (r 5 (c48 z) (r 31 (r 28 (c30 z) (r 34 (c68 z) (c19 z))) (c45 z))) (c375 z))) (c29 z))
lemma c517 : Ban A (279172882516,171798691842) := (r 41 (c0 z) (r 39 (c105 z) (r 10 (r 29 (r 9 (c78 z) (r 11 (r 36 (c98 z) (r 8 (r 3 (c22 z) (r 30 (c52 z) (r 28 (r 5 (c48 z) (r 31 (r 33 (c291 z) (c77 z)) (c45 z))) (c35 z)))) (c403 z))) (c93 z))) (c516 z)) (c91 z))))
lemma c518 : Ban A (279172882516,206158430210) := (r 35 (r 29 (c26 z) (r 9 (r 3 (c24 z) (r 30 (c52 z) (r 28 (r 5 (c48 z) (r 31 (r 41 (c0 z) (c285 z)) (c45 z))) (c35 z)))) (c83 z))) (c517 z))
lemma c519 : Ban A (279172882448,206225539074) := (r 6 (r 2 (c518 z) (r 28 (r 3 (c30 z) (r 5 (c48 z) (r 31 (r 34 (r 7 (c66 z) (r 8 (c68 z) (r 30 (c36 z) (c217 z)))) (c17 z)) (c45 z)))) (c15 z))) (c515 z))
lemma c520 : Ban A (279172882433,206158430210) := (r 26 (c3 z) (r 4 (c519 z) (r 5 (r 6 (c48 z) (r 7 (r 31 (r 34 (c66 z) (r 2 (r 30 (c50 z) (r 3 (r 29 (c22 z) (r 35 (c24 z) (c199 z))) (c33 z))) (c17 z))) (c43 z)) (c55 z))) (c41 z))))
lemma c521 : Ban A (2214592512,40265318418) := (r 6 (r 34 (c350 z) (c199 z)) (c53 z))
lemma c522 : Ban A (67108876,141733920786) := (r 5 (r 35 (c24 z) (r 31 (r 29 (c22 z) (r 30 (r 6 (c46 z) (r 28 (c34 z) (r 34 (r 7 (c66 z) (r 8 (c68 z) (c253 z))) (c19 z)))) (c521 z))) (c43 z))) (c41 z))
lemma c523 : Ban A (278434685988,34359738376) := (r 34 (c20 z) (r 8 (r 29 (r 9 (c78 z) (r 33 (r 41 (c0 z) (c286 z)) (c77 z))) (c29 z)) (c358 z)))
lemma c524 : Ban A (274945024004,210453397522) := (r 5 (r 3 (c522 z) (r 30 (r 31 (r 28 (r 41 (c0 z) (r 39 (c105 z) (r 10 (r 35 (r 29 (c26 z) (r 9 (c276 z) (c83 z))) (c523 z)) (c91 z)))) (c31 z)) (c43 z)) (c33 z))) (c41 z))
lemma c525 : Ban A (2214592528,4294967298) := (r 5 (c38 z) (r 6 (r 34 (c350 z) (r 28 (r 30 (c36 z) (c51 z)) (c19 z))) (c49 z)))
lemma c526 : Ban A (274945024004,210453397506) := (r 4 (r 31 (c525 z) (r 5 (r 6 (r 7 (c54 z) (r 34 (r 41 (c0 z) (r 3 (c292 z) (r 28 (c20 z) (r 30 (c46 z) (c35 z))))) (c67 z))) (c415 z)) (c45 z))) (c524 z))
lemma c527 : Ban A (274945024000,143881404422) := (r 4 (r 28 (r 3 (c30 z) (r 5 (r 6 (r 34 (r 35 (r 41 (c0 z) (r 29 (c288 z) (c23 z))) (c412 z)) (c17 z)) (c415 z)) (c45 z))) (c15 z)) (c43 z))
lemma c528 : Ban A (274911469569,206158430210) := (r 32 (c520 z) (r 26 (r 2 (c526 z) (r 34 (r 31 (r 6 (c350 z) (r 7 (c66 z) (r 8 (c68 z) (r 3 (r 33 (r 41 (c0 z) (r 39 (c105 z) (r 10 (r 28 (r 35 (r 9 (c76 z) (r 29 (c28 z) (c83 z))) (c360 z)) (c15 z)) (c91 z)))) (c57 z)) (c229 z))))) (c527 z)) (c17 z))) (c5 z)))
lemma c529 : Ban A (274911471617,2) := (r 36 (c98 z) (r 37 (r 10 (c86 z) (r 9 (r 29 (r 41 (c0 z) (c218 z)) (c85 z)) (c81 z))) (c528 z)))
lemma c530 : Ban A (274877915136,2048) := (r 41 (c0 z) (r 39 (c105 z) (r 10 (r 12 (c103 z) (r 36 (r 37 (c205 z) (c93 z)) (c95 z))) (c89 z))))
lemma c531 : Ban A (412316868608,0) := (r 11 (r 10 (c86 z) (r 36 (c98 z) (r 9 (r 29 (r 41 (c0 z) (c218 z)) (c85 z)) (c81 z)))) (c530 z))
lemma c532 : Ban A (274911469568,134217730) := (r 0 (r 11 (c529 z) (c530 z)) (c7 z))
lemma c533 : Ban A (33554432,1099647959040) := (r 38 (r 13 (r 1 (r 47 (r 0 (c8 z) (r 26 (r 32 (r 41 (c0 z) (c309 z)) (c2 z)) (c1 z))) (c164 z)) (c532 z)) (c108 z)) (c112 z))
lemma c534 : Ban A (131072,589824) := (r 46 (c495 z) (r 20 (r 48 (r 43 (c131 z) (r 23 (r 42 (r 50 (r 45 (c511 z) (r 18 (r 27 (c133 z) (r 24 (c183 z) (r 15 (r 21 (c512 z) (r 22 (r 49 (c175 z) (r 25 (r 51 (r 14 (c114 z) (r 40 (r 47 (c161 z) (r 0 (r 1 (c305 z) (c13 z)) (c11 z))) (c533 z))) (c471 z)) (c190 z))) (c166 z))) (c120 z)))) (c142 z))) (c502 z)) (c154 z)) (c509 z))) (c506 z)) (c152 z)))
lemma c535 : Ban A (0,96757028831232) := (r 41 (c0 z) (r 49 (r 51 (r 25 (c195 z) (c281 z)) (c115 z)) (c178 z)))
lemma c536 : Ban A (131072,65536) := (r 19 (r 46 (c495 z) (r 23 (r 50 (r 44 (c185 z) (r 18 (c143 z) (r 48 (r 43 (c131 z) (r 42 (r 20 (c149 z) (r 45 (c147 z) (r 15 (r 51 (r 14 (c114 z) (r 22 (r 21 (c167 z) (r 40 (r 47 (c209 z) (c160 z)) (c158 z))) (c535 z))) (c471 z)) (c120 z)))) (c463 z))) (c506 z)))) (c502 z)) (c509 z))) (c534 z))
lemma c537 : Ban A (290271073927168,562949953421312) := (r 16 (c129 z) (r 17 (c131 z) (r 21 (c167 z) (r 23 (c173 z) (r 46 (c171 z) (c212 z))))))
lemma c538 : Ban A (4398181285888,70368761020416) := (r 17 (c536 z) (r 48 (r 50 (c466 z) (r 18 (r 44 (c139 z) (c188 z)) (c500 z))) (c128 z)))
lemma c539 : Ban A (1099545214976,70368744243200) := (r 17 (c536 z) (r 51 (r 49 (c195 z) (r 21 (r 20 (c157 z) (r 42 (r 24 (c191 z) (r 19 (r 27 (c538 z) (r 47 (c163 z) (r 0 (r 1 (c305 z) (c13 z)) (c11 z)))) (c152 z))) (c156 z))) (c427 z))) (c469 z)))
lemma c540 : Ban A (274911469570,1) := (r 26 (r 32 (r 41 (c0 z) (c309 z)) (c2 z)) (c1 z))
lemma c541 : Ban A (4398047592448,1125899906842624) := (r 45 (c121 z) (r 19 (c149 z) (c148 z)))
lemma c542 : Ban A (274911502336,70368878460928) := (r 17 (c536 z) (r 18 (r 40 (c109 z) (r 14 (c106 z) (r 21 (r 48 (r 22 (c167 z) (r 41 (c0 z) (r 51 (r 49 (c195 z) (r 23 (r 44 (r 50 (c185 z) (r 1 (r 0 (r 47 (c8 z) (r 20 (r 42 (c541 z) (r 45 (r 19 (c141 z) (c154 z)) (c124 z))) (c162 z))) (c540 z)) (c532 z))) (c138 z)) (c176 z))) (c115 z)))) (c128 z)) (c533 z)))) (c134 z)))
lemma c543 : Ban A (275045687298,0) := (r 0 (c6 z) (c540 z))
lemma c544 : Ban A (33554432,70368744259584) := (r 41 (c0 z) (r 15 (r 40 (c539 z) (r 38 (r 13 (r 27 (r 17 (c536 z) (r 51 (r 49 (c195 z) (r 21 (r 37 (c531 z) (r 11 (r 36 (c98 z) (r 1 (c543 z) (r 0 (c528 z) (r 47 (r 20 (c159 z) (r 42 (r 24 (c191 z) (r 19 (c538 z) (c152 z))) (c156 z))) (c9 z))))) (c530 z))) (c427 z))) (c115 z))) (c542 z)) (c108 z)) (c112 z))) (c113 z)))
lemma c545 : Ban A (4398180728832,1196268667863040) := (r 18 (r 44 (c139 z) (c188 z)) (c500 z))
lemma c546 : Ban A (1169880405508096,131072) := (r 18 (c145 z) (r 44 (c481 z) (c136 z)))
lemma c547 : Ban A (33554432,70368744243200) := (r 14 (r 51 (r 15 (c114 z) (r 42 (r 45 (r 17 (c536 z) (r 43 (r 50 (c546 z) (r 18 (r 19 (c141 z) (r 20 (r 49 (c195 z) (r 21 (r 47 (c159 z) (r 24 (c191 z) (r 27 (c545 z) (c461 z)))) (c427 z))) (c152 z))) (c500 z))) (c126 z))) (c120 z)) (c118 z))) (c469 z)) (c544 z))
lemma c548 : Ban A (74766832631808,2228224) := (r 20 (c155 z) (r 40 (r 47 (r 14 (c411 z) (r 41 (c0 z) (r 15 (r 51 (r 27 (c303 z) (r 19 (c153 z) (r 45 (c121 z) (r 50 (r 44 (c185 z) (c138 z)) (c148 z))))) (c471 z)) (c113 z)))) (c160 z)) (c158 z)))
lemma c549 : Ban A (52776591982592,4398048608256) := (r 27 (c139 z) (r 19 (c141 z) (r 20 (r 50 (c145 z) (r 51 (r 14 (c114 z) (r 40 (r 47 (c161 z) (r 0 (r 1 (c305 z) (c13 z)) (c11 z))) (c533 z))) (c440 z))) (c150 z))))
lemma c550 : Ban A (33554432,65536) := (r 46 (r 17 (c536 z) (r 48 (r 22 (c171 z) (r 51 (r 49 (c195 z) (r 23 (r 21 (c169 z) (r 42 (c548 z) (r 15 (r 24 (c191 z) (r 45 (r 43 (r 50 (c546 z) (r 44 (r 18 (c549 z) (r 27 (r 19 (r 20 (c151 z) (r 40 (r 47 (c303 z) (c160 z)) (c158 z))) (c144 z)) (c134 z))) (c188 z))) (c126 z)) (c124 z))) (c118 z)))) (c176 z))) (c471 z))) (c128 z))) (c547 z))
lemma c551 : Ban A (524288,4398054965248) := (r 45 (r 50 (c147 z) (r 17 (c502 z) (r 24 (r 51 (r 49 (c193 z) (r 48 (c430 z) (c128 z))) (c440 z)) (c184 z)))) (c124 z))
lemma c552 : Ban A (0,4398046838784) := (r 15 (r 17 (c536 z) (r 44 (r 25 (c550 z) (r 43 (r 23 (c483 z) (r 19 (c551 z) (r 20 (r 27 (r 46 (r 48 (r 50 (c233 z) (c144 z)) (c128 z)) (c154 z)) (c134 z)) (c150 z)))) (c126 z))) (c136 z))) (c118 z))
lemma c553 : Ban A (4398181793792,37748736) := (r 46 (c155 z) (r 21 (r 41 (c0 z) (c301 z)) (c166 z)))
lemma c554 : Ban A (312261436506112,34340864) := (r 45 (r 15 (c121 z) (r 41 (c0 z) (r 14 (r 50 (r 24 (c187 z) (r 49 (r 22 (c177 z) (r 20 (c553 z) (r 46 (r 21 (c169 z) (r 40 (r 47 (c306 z) (c160 z)) (c158 z))) (c152 z)))) (c190 z))) (c144 z)) (c113 z)))) (c142 z))
lemma c555 : Ban A (0,327680) := (r 17 (c536 z) (r 27 (r 25 (c550 z) (r 48 (r 42 (r 43 (r 44 (r 19 (r 46 (c153 z) (r 50 (r 15 (c220 z) (r 45 (c147 z) (c120 z))) (c500 z))) (c554 z)) (c136 z)) (c126 z)) (c552 z)) (c128 z))) (c134 z)))
lemma c556 : Ban A (4398063812608,65536) := (r 17 (c536 z) (r 48 (r 51 (r 49 (c193 z) (r 15 (c433 z) (r 18 (r 45 (c141 z) (c120 z)) (c555 z)))) (c459 z)) (c128 z)))
lemma c557 : Ban A (4398180728832,65536) := (r 25 (c550 z) (r 18 (r 44 (c139 z) (r 17 (c536 z) (r 43 (r 24 (r 19 (c556 z) (r 51 (r 49 (c193 z) (r 48 (r 22 (c537 z) (r 23 (r 50 (c183 z) (r 45 (r 15 (c121 z) (r 41 (c0 z) (r 14 (r 20 (c553 z) (r 46 (r 21 (c169 z) (r 40 (r 47 (c306 z) (c160 z)) (c158 z))) (c152 z))) (c113 z)))) (c148 z))) (c176 z))) (c128 z))) (c471 z))) (c477 z)) (c126 z)))) (c555 z)))
lemma c558 : Ban A (290271069732864,562949961809920) := (r 22 (c537 z) (c176 z))
lemma c559 : Ban A (290271069995008,167903232) := (r 44 (r 23 (c483 z) (r 49 (r 51 (r 24 (c193 z) (r 50 (r 19 (c143 z) (r 45 (c145 z) (c214 z))) (c184 z))) (c453 z)) (c558 z))) (c138 z))
lemma c560 : Ban A (0,65536) := (r 17 (c536 z) (r 18 (r 48 (r 43 (r 25 (c550 z) (r 27 (r 42 (c557 z) (r 15 (r 45 (r 19 (c141 z) (r 20 (r 44 (c139 z) (r 50 (c145 z) (r 23 (r 24 (r 46 (c262 z) (c154 z)) (c477 z)) (c186 z)))) (c150 z))) (c124 z)) (c118 z))) (c559 z))) (c126 z)) (c128 z)) (c555 z)))
lemma c561 : Ban A (281474976710656,562949953945600) := (r 16 (r 17 (c127 z) (r 43 (c129 z) (r 22 (r 46 (c171 z) (r 42 (r 45 (c123 z) (r 18 (r 50 (r 51 (r 23 (r 24 (c183 z) (r 25 (r 27 (c249 z) (r 44 (c185 z) (c138 z))) (c190 z))) (c180 z)) (c471 z)) (c148 z)) (c142 z))) (c154 z))) (c178 z)))) (c560 z))
lemma c562 : Ban A (285873157439488,35184372613120) := (r 16 (r 15 (c117 z) (r 17 (c127 z) (r 49 (r 51 (r 24 (c193 z) (r 18 (r 44 (c139 z) (r 23 (r 22 (c175 z) (r 25 (c195 z) (r 41 (c0 z) (r 14 (r 20 (c553 z) (r 46 (r 21 (c169 z) (r 43 (c129 z) (c223 z))) (c152 z))) (c113 z))))) (c182 z))) (c142 z))) (c471 z)) (c561 z)))) (c557 z))
lemma c563 : Ban A (0,39582419124224) := (r 15 (r 16 (r 18 (r 20 (r 46 (r 50 (c207 z) (c148 z)) (c154 z)) (c150 z)) (c142 z)) (c124 z)) (c122 z))
lemma c564 : Ban A (281474976710656,35184372613120) := (r 16 (r 17 (c127 z) (r 42 (r 27 (c562 z) (r 44 (r 50 (r 23 (c185 z) (r 49 (r 51 (r 24 (c193 z) (c214 z)) (c471 z)) (c561 z))) (c148 z)) (c138 z))) (c563 z))) (c560 z))
lemma c565 : Ban A (633318707052544,134348800) := (r 16 (r 18 (r 44 (r 41 (c0 z) (r 50 (c185 z) (r 51 (r 25 (c195 z) (c267 z)) (c440 z)))) (c138 z)) (c134 z)) (c560 z))
lemma c566 : Ban A (17592328650752,524288) := (r 18 (c139 z) (r 50 (c185 z) (c144 z)))
lemma c567 : Ban A (281474976710656,524288) := (r 49 (r 51 (r 24 (c193 z) (r 16 (r 45 (r 42 (c123 z) (r 46 (r 22 (c171 z) (r 43 (c129 z) (r 23 (r 20 (r 15 (c119 z) (r 41 (c0 z) (r 14 (r 17 (c127 z) (r 27 (r 44 (c566 z) (r 18 (r 50 (c145 z) (c188 z)) (c136 z))) (c565 z))) (c113 z)))) (c150 z)) (c174 z)))) (c154 z))) (c564 z)) (c560 z))) (c471 z)) (c561 z))
lemma c568 : Ban A (0,1253443257892864) := (r 15 (r 51 (r 14 (c114 z) (r 41 (c0 z) (r 24 (r 25 (c191 z) (c283 z)) (c188 z)))) (c440 z)) (c122 z))
lemma c569 : Ban A (281474976710656,17592186044416) := (r 19 (r 16 (r 43 (c129 z) (r 17 (c127 z) (r 18 (r 50 (c143 z) (r 24 (r 51 (r 49 (c193 z) (r 22 (r 45 (c141 z) (r 21 (c167 z) (r 46 (c171 z) (r 42 (r 20 (c149 z) (r 40 (r 47 (c209 z) (c160 z)) (c158 z))) (c568 z))))) (c178 z))) (c471 z)) (c188 z))) (c136 z)))) (c560 z)) (c567 z))
lemma c570 : Ban A (17592186044416,571746079997952) := (r 23 (r 24 (c181 z) (c190 z)) (c180 z))
lemma c571 : Ban A (17592320262144,1205064777596928) := (r 18 (c139 z) (r 16 (r 45 (r 15 (c119 z) (r 41 (c0 z) (r 14 (r 42 (c123 z) (r 20 (r 21 (c301 z) (r 49 (r 51 (r 24 (c193 z) (r 23 (c510 z) (c184 z))) (c440 z)) (c570 z))) (c156 z))) (c113 z)))) (c146 z)) (c555 z)))
lemma c572 : Ban A (316659516571648,0) := (r 16 (r 19 (r 51 (r 22 (c273 z) (r 43 (c129 z) (r 49 (c195 z) (c178 z)))) (c471 z)) (c567 z)) (c550 z))
lemma c573 : Ban A (281475110928384,1125899906842624) := (r 16 (r 44 (r 18 (c139 z) (r 45 (r 15 (c119 z) (r 17 (c127 z) (r 19 (r 25 (c572 z) (r 43 (c129 z) (r 46 (r 20 (c151 z) (r 21 (c169 z) (r 22 (c171 z) (c237 z)))) (c571 z)))) (c567 z)))) (c146 z))) (c569 z)) (c560 z))
lemma c574 : Ban A (281474980904960,1048576) := (r 19 (r 21 (c167 z) (r 40 (r 46 (c171 z) (r 42 (r 47 (c209 z) (c160 z)) (c156 z))) (c158 z))) (c567 z))
lemma c575 : Ban A (281475110928384,0) := (r 16 (r 17 (c127 z) (r 44 (r 50 (r 23 (c185 z) (r 43 (c129 z) (r 22 (r 21 (c167 z) (r 24 (c187 z) (r 19 (r 20 (r 42 (c149 z) (r 45 (c147 z) (r 46 (c151 z) (r 41 (c0 z) (r 49 (r 51 (r 25 (c195 z) (r 14 (r 15 (c114 z) (c122 z)) (c266 z))) (c471 z)) (c180 z)))))) (c574 z)) (c567 z)))) (c174 z)))) (c573 z)) (c569 z))) (c560 z))
lemma c576 : Ban A (562949957615616,1125899906842624) := (r 23 (c175 z) (r 24 (r 51 (c193 z) (c440 z)) (c184 z)))
lemma c577 : Ban A (281474980904960,0) := (r 27 (c575 z) (r 20 (r 16 (r 43 (c129 z) (r 17 (c127 z) (r 18 (r 19 (r 50 (c143 z) (r 49 (c576 z) (r 23 (r 44 (r 24 (c181 z) (r 25 (r 21 (c167 z) (r 42 (c149 z) (r 45 (c141 z) (r 15 (r 46 (c171 z) (r 51 (r 14 (c114 z) (r 40 (r 47 (c161 z) (r 0 (r 1 (c305 z) (c13 z)) (c11 z))) (c533 z))) (c464 z))) (c122 z))))) (c190 z))) (c138 z)) (c180 z)))) (c567 z)) (c134 z)))) (c560 z)) (c574 z)))
lemma c578 : Ban A (1572864,35184544055296) := (r 46 (c151 z) (r 21 (r 40 (c157 z) (r 47 (c159 z) (r 41 (c0 z) (r 14 (r 42 (c149 z) (r 15 (r 51 (c114 z) (c453 z)) (c122 z))) (c307 z))))) (c166 z)))
lemma c579 : Ban A (584940195151872,0) := (r 16 (r 41 (c0 z) (r 50 (c143 z) (r 51 (r 25 (c195 z) (r 14 (c247 z) (r 15 (c117 z) (c113 z)))) (c440 z)))) (c560 z))
lemma c580 : Ban A (281474976710656,0) := (r 27 (c575 z) (r 22 (c577 z) (r 16 (r 43 (c129 z) (r 49 (r 51 (r 25 (c195 z) (r 17 (c127 z) (r 18 (r 19 (r 45 (c141 z) (r 20 (c578 z) (r 44 (r 23 (r 42 (c579 z) (r 46 (r 21 (c169 z) (r 41 (c0 z) (r 14 (r 15 (c114 z) (c122 z)) (c302 z)))) (c156 z))) (c174 z)) (c138 z)))) (c567 z)) (c134 z)))) (c471 z)) (c178 z))) (c560 z))))
lemma c581 : Ban A (562949953945600,4398084259840) := (r 16 (r 48 (c580 z) (r 46 (r 21 (r 17 (c441 z) (r 43 (r 23 (c179 z) (r 51 (r 24 (c193 z) (r 50 (r 45 (c147 z) (r 41 (c0 z) (r 14 (r 15 (c114 z) (c122 z)) (c246 z)))) (c184 z))) (c453 z))) (c132 z))) (c168 z)) (c172 z))) (c560 z))
lemma c582 : Ban A (524288,4398084259840) := (r 16 (r 49 (c581 z) (r 43 (r 17 (c125 z) (r 23 (r 44 (c483 z) (r 18 (r 45 (c141 z) (r 48 (c580 z) (r 50 (c487 z) (r 41 (c0 z) (r 14 (r 51 (r 15 (c114 z) (c122 z)) (c453 z)) (c270 z)))))) (c136 z))) (c176 z))) (c178 z))) (c560 z))
lemma c583 : Ban A (6291456,4398214299648) := (r 46 (c165 z) (r 20 (r 40 (c157 z) (r 48 (c167 z) (r 47 (c420 z) (r 41 (c0 z) (c307 z))))) (c156 z)))
lemma c584 : Ban A (524288,4398214299648) := (r 22 (r 21 (c583 z) (r 41 (c0 z) (r 20 (r 48 (c580 z) (r 46 (c151 z) (c170 z))) (c302 z)))) (c582 z))
lemma c585 : Ban A (155713536,1143492092887040) := (r 23 (r 17 (c418 z) (r 48 (c569 z) (r 43 (c173 z) (c132 z)))) (c186 z))
lemma c586 : Ban A (155713536,17592186044416) := (r 16 (r 50 (r 43 (r 17 (c125 z) (r 18 (c143 z) (c136 z))) (c507 z)) (c585 z)) (c560 z))
lemma c587 : Ban A (17334272,4398080065536) := (r 51 (r 14 (c114 z) (r 27 (r 22 (r 44 (r 18 (c139 z) (r 16 (r 45 (c119 z) (r 50 (c187 z) (c146 z))) (c560 z))) (c586 z)) (c582 z)) (c584 z))) (c453 z))
lemma c588 : Ban A (524288,1688849871175680) := (r 20 (r 46 (c151 z) (r 22 (r 43 (r 48 (c537 z) (c170 z)) (c180 z)) (c176 z))) (c259 z))
lemma c589 : Ban A (134742016,567348033486848) := (r 24 (r 15 (c587 z) (r 41 (c0 z) (r 14 (r 22 (r 44 (r 17 (c137 z) (r 18 (c139 z) (r 23 (c181 z) (r 45 (r 50 (c147 z) (r 21 (r 20 (c301 z) (r 46 (c165 z) (c156 z))) (c588 z))) (c122 z))))) (c586 z)) (c582 z)) (c113 z)))) (c190 z))
lemma c590 : Ban A (524288,567348033486848) := (r 16 (r 24 (r 15 (c587 z) (r 45 (r 18 (c141 z) (r 27 (c589 z) (r 17 (r 44 (r 43 (c125 z) (c570 z)) (c140 z)) (c134 z)))) (c122 z))) (c190 z)) (c560 z))
lemma c591 : Ban A (524288,4398080065536) := (r 22 (r 49 (r 43 (c177 z) (r 48 (c580 z) (r 17 (r 23 (c175 z) (r 51 (r 24 (c193 z) (r 44 (r 27 (c137 z) (r 14 (r 50 (r 45 (c147 z) (r 15 (c114 z) (c122 z))) (c576 z)) (c584 z))) (c182 z))) (c453 z))) (c132 z)))) (c590 z)) (c582 z))
lemma c592 : Ban A (131072,70368795590656) := (r 48 (c580 z) (r 22 (r 49 (r 23 (c175 z) (r 16 (r 43 (c125 z) (r 27 (r 44 (c137 z) (c182 z)) (c263 z))) (c536 z))) (c190 z)) (c172 z)))
lemma c593 : Ban A (655360,33554432) := (r 16 (r 42 (r 15 (c117 z) (r 20 (c149 z) (r 46 (c153 z) (r 24 (r 43 (c125 z) (r 50 (c507 z) (r 51 (r 49 (c193 z) (r 44 (c570 z) (r 48 (c580 z) (r 22 (r 27 (c585 z) (c234 z)) (c172 z))))) (c453 z)))) (c592 z))))) (c591 z)) (c536 z))
lemma c594 : Ban A (524288,167772160) := (r 16 (r 17 (c593 z) (r 18 (r 42 (r 46 (c153 z) (r 48 (c580 z) (r 22 (r 43 (r 44 (r 41 (c0 z) (r 14 (c271 z) (r 15 (c117 z) (c113 z)))) (c138 z)) (c132 z)) (c172 z)))) (c591 z)) (c134 z))) (c560 z))
lemma c595 : Ban A (524288,33554432) := (r 42 (r 46 (c153 z) (r 48 (c580 z) (r 22 (r 17 (c593 z) (r 43 (r 49 (c177 z) (r 24 (r 27 (r 44 (r 18 (c139 z) (r 16 (r 45 (c123 z) (r 50 (c187 z) (c146 z))) (c560 z))) (c586 z)) (c594 z)) (c190 z))) (c132 z))) (c172 z)))) (c591 z))
lemma c596 : Ban A (17592320786432,0) := (r 18 (c139 z) (r 16 (r 25 (r 51 (r 24 (c191 z) (r 17 (c137 z) (r 48 (c575 z) (r 43 (r 50 (c481 z) (r 23 (r 22 (c173 z) (r 21 (r 45 (r 46 (c284 z) (c172 z)) (c146 z)) (c168 z))) (c184 z))) (c132 z))))) (c471 z)) (c595 z)) (c555 z)))
lemma c597 : Ban A (70368878919680,0) := (r 42 (c153 z) (r 25 (r 51 (r 24 (c191 z) (r 44 (c596 z) (r 50 (r 45 (c147 z) (r 15 (r 20 (c151 z) (r 16 (r 18 (c143 z) (r 17 (r 43 (c125 z) (r 49 (c195 z) (r 22 (r 21 (c165 z) (r 40 (r 47 (c303 z) (c160 z)) (c158 z))) (c178 z)))) (c136 z))) (c560 z))) (c122 z))) (c188 z)))) (c471 z)) (c591 z)))
lemma c598 : Ban A (167772160,109951162777600) := (r 15 (r 51 (r 14 (c114 z) (r 20 (r 48 (c575 z) (r 21 (r 40 (c157 z) (r 13 (r 38 (r 37 (c531 z) (r 11 (r 36 (c98 z) (r 1 (c543 z) (r 47 (c420 z) (r 0 (c528 z) (c9 z))))) (c530 z))) (c112 z)) (c108 z))) (c170 z))) (c156 z))) (c469 z)) (c122 z))
lemma c599 : Ban A (134742016,0) := (r 25 (r 46 (c597 z) (r 51 (r 24 (c191 z) (r 44 (c596 z) (r 50 (r 45 (c147 z) (r 42 (r 20 (c149 z) (r 48 (c575 z) (r 21 (r 16 (r 15 (c117 z) (r 41 (c0 z) (r 14 (r 40 (c443 z) (r 47 (r 0 (c10 z) (r 1 (c12 z) (r 49 (c195 z) (c300 z)))) (c162 z))) (c113 z)))) (c560 z)) (c170 z)))) (c598 z))) (c188 z)))) (c471 z))) (c595 z))
lemma c600 : Ban A (524288,17592186044416) := (r 27 (c599 z) (r 18 (r 50 (c143 z) (r 24 (r 25 (r 51 (c191 z) (c471 z)) (c595 z)) (c188 z))) (c140 z)))
lemma c601 : Ban A (1143492126441472,0) := (r 23 (c185 z) (r 43 (c481 z) (r 49 (r 51 (c195 z) (c471 z)) (c180 z))))
lemma c602 : Ban A (17592219598848,70368878395392) := (r 16 (r 48 (c580 z) (r 22 (r 51 (r 24 (c191 z) (r 50 (c601 z) (r 23 (r 43 (c173 z) (r 17 (r 18 (c135 z) (r 45 (r 42 (c123 z) (r 20 (r 21 (r 47 (c159 z) (r 14 (c461 z) (r 15 (c119 z) (r 41 (c0 z) (c113 z))))) (c170 z)) (c156 z))) (c146 z))) (c132 z))) (c184 z)))) (c469 z)) (c172 z))) (c547 z))
lemma c603 : Ban A (35184372613120,0) := (r 25 (r 27 (c599 z) (r 44 (r 46 (r 20 (c151 z) (r 18 (c141 z) (r 16 (r 15 (c119 z) (r 41 (c0 z) (r 14 (r 21 (r 17 (r 43 (c125 z) (r 50 (c147 z) (r 51 (r 49 (c195 z) (r 22 (c165 z) (c178 z))) (c440 z)))) (c134 z)) (c449 z)) (c113 z)))) (c555 z)))) (c602 z)) (c600 z))) (c595 z))
lemma c604 : Ban A (140737524006912,134234112) := (r 40 (c163 z) (r 38 (r 13 (r 1 (r 0 (c8 z) (c540 z)) (c532 z)) (c108 z)) (c112 z)))
lemma c605 : Ban A (524288,0) := (r 27 (c599 z) (r 25 (r 44 (r 46 (r 42 (c153 z) (r 45 (c603 z) (r 15 (r 51 (r 14 (c114 z) (r 24 (c191 z) (r 50 (c601 z) (r 23 (r 18 (r 17 (c135 z) (r 48 (c580 z) (r 43 (r 22 (c173 z) (r 21 (r 47 (c604 z) (r 0 (r 1 (r 20 (c151 z) (r 40 (c305 z) (c162 z))) (c13 z)) (c11 z))) (c168 z))) (c132 z)))) (c146 z)) (c184 z))))) (c471 z)) (c122 z)))) (c602 z)) (c600 z)) (c595 z)))
lemma c606 : Ban A (32768,0) := (r 16 (r 19 (c605 z) (r 45 (c119 z) (r 18 (r 42 (c117 z) (r 20 (r 46 (r 50 (c207 z) (c148 z)) (c154 z)) (c150 z))) (c142 z)))) (c560 z))
lemma c607 : Ban A (70368777732096,35184506306560) := (r 16 (r 19 (c605 z) (r 50 (r 44 (c601 z) (r 17 (r 15 (c606 z) (r 42 (r 20 (c155 z) (r 41 (c0 z) (r 14 (r 21 (r 22 (c165 z) (r 51 (r 49 (c195 z) (r 43 (c125 z) (c178 z))) (c471 z))) (c449 z)) (c113 z)))) (c122 z))) (c138 z))) (c148 z))) (c550 z))
lemma c608 : Ban A (35184372088832,17592337039360) := (r 18 (r 50 (c145 z) (c188 z)) (c140 z))
lemma c609 : Ban A (35184405643264,134217728) := (r 19 (c603 z) (r 51 (r 24 (c191 z) (r 44 (r 50 (c601 z) (r 18 (r 17 (c135 z) (r 16 (r 42 (c123 z) (r 48 (c580 z) (r 20 (r 22 (r 23 (r 43 (c173 z) (c132 z)) (c184 z)) (c488 z)) (c150 z)))) (c550 z))) (c144 z))) (c608 z))) (c471 z)))
lemma c610 : Ban A (33554432,134217728) := (r 19 (c605 z) (r 45 (c609 z) (r 46 (c607 z) (r 20 (r 15 (c606 z) (r 41 (c0 z) (r 14 (r 47 (r 21 (c159 z) (r 48 (c580 z) (c170 z))) (c461 z)) (c113 z)))) (c152 z)))))
lemma c611 : Ban A (140737622573056,564049481826304) := (r 0 (c10 z) (r 1 (c12 z) (r 15 (c606 z) (c300 z))))
lemma c612 : Ban A (33554432,0) := (r 15 (c606 z) (r 41 (c0 z) (r 14 (r 40 (c450 z) (r 51 (r 24 (c191 z) (r 49 (c195 z) (r 27 (r 47 (c611 z) (r 48 (c580 z) (r 46 (c341 z) (r 22 (r 19 (c605 z) (r 16 (r 42 (r 45 (c123 z) (r 50 (r 44 (c601 z) (r 23 (r 18 (r 17 (c133 z) (r 43 (c173 z) (c132 z))) (c142 z)) (c182 z))) (c148 z))) (c154 z)) (c550 z))) (c172 z))))) (c610 z)))) (c471 z))) (c113 z))))
lemma c613 : Ban A (134217728,70368744177664) := (r 15 (c606 z) (r 41 (c0 z) (r 14 (r 19 (c599 z) (r 20 (r 48 (c575 z) (r 21 (r 25 (c612 z) (c301 z)) (c170 z))) (c152 z))) (c113 z))))
lemma c614 : Ban A (134217728,35184372088832) := (r 15 (c606 z) (r 19 (c599 z) (r 18 (r 17 (c133 z) (r 42 (r 46 (r 20 (c155 z) (r 25 (c612 z) (r 50 (r 48 (c575 z) (r 43 (r 23 (c487 z) (r 44 (c139 z) (r 24 (r 51 (r 49 (c193 z) (r 21 (r 22 (c165 z) (c176 z)) (c240 z))) (c471 z)) (c477 z)))) (c132 z))) (c148 z)))) (c613 z)) (c122 z))) (c142 z))))
lemma c615 : Ban A (1161084295708672,0) := (r 18 (c145 z) (r 16 (r 43 (r 17 (c125 z) (r 44 (c187 z) (c136 z))) (c507 z)) (c555 z)))
lemma c616 : Ban A (134217728,1125899906842624) := (r 19 (c599 z) (r 16 (r 45 (r 42 (c123 z) (r 48 (c573 z) (r 20 (r 22 (r 18 (r 44 (c139 z) (r 23 (r 17 (c133 z) (r 43 (c173 z) (c132 z))) (c186 z))) (c144 z)) (c488 z)) (c150 z)))) (c614 z)) (c560 z)))
lemma c617 : Ban A (134217728,0) := (r 19 (c599 z) (r 16 (r 45 (r 42 (c123 z) (r 48 (c575 z) (r 20 (r 22 (r 50 (r 24 (c615 z) (r 25 (c612 z) (r 49 (r 43 (c177 z) (r 17 (r 23 (c175 z) (r 44 (c137 z) (c182 z))) (c132 z))) (c190 z)))) (c616 z)) (c488 z)) (c150 z)))) (c614 z)) (c560 z)))
lemma c618 : Ban A (1143492092887040,8796093022208) := (r 16 (r 15 (c606 z) (r 19 (c605 z) (r 23 (c185 z) (r 24 (c187 z) (r 27 (c617 z) (r 48 (c580 z) (r 42 (r 17 (r 18 (c135 z) (r 45 (c123 z) (c142 z))) (c132 z)) (c242 z)))))))) (c560 z))
lemma c619 : Ban A (1125899906842624,8796093022208) := (r 16 (r 48 (c580 z) (r 17 (r 24 (c507 z) (r 44 (c618 z) (r 23 (r 25 (c612 z) (r 49 (r 22 (c175 z) (r 21 (r 46 (c211 z) (c172 z)) (c168 z))) (c190 z))) (c182 z)))) (c132 z))) (c560 z))
lemma c620 : Ban A (0,8796093022208) := (r 15 (c606 z) (r 19 (c605 z) (r 27 (c617 z) (r 16 (r 50 (c619 z) (r 45 (r 42 (c123 z) (r 48 (c580 z) (r 17 (r 18 (r 44 (c135 z) (c221 z)) (c144 z)) (c132 z)))) (c148 z))) (c560 z)))))
lemma c621 : Ban A (0,4398046511104) := (r 15 (c606 z) (r 41 (c0 z) (r 14 (r 16 (r 43 (r 17 (c125 z) (r 27 (c617 z) (r 18 (r 19 (c605 z) (r 20 (r 44 (r 46 (r 25 (c612 z) (r 22 (c280 z) (r 48 (c580 z) (c488 z)))) (c154 z)) (c138 z)) (c150 z))) (c134 z)))) (c620 z)) (c560 z)) (c113 z))))
lemma c622 : Ban A (0,0) := (r 16 (r 43 (r 17 (c125 z) (r 19 (c605 z) (r 27 (c617 z) (r 44 (r 42 (r 45 (c123 z) (r 50 (r 23 (c185 z) (r 24 (c187 z) (c214 z))) (c148 z))) (c621 z)) (c138 z))))) (c620 z)) (c560 z))

lemma impossible : False := endBan (c622 z)
end Switched

structure Again (A : Col) : Prop where
  row : full (two (true,15) (true,13)) A
  conn : cuts (two (true,15) (true,13)) A (fun k d =>
    side k (port A d (true,15)) ≠ side k (port A d (true,13)))
  a : A (true,15)=false

namespace Again
variable {A : Col} (z : Again A)
include z

lemma c0 : Ban A (2199023255552,0) := by
  intro h
  exact Bool.false_ne_true (z.a.symm.trans (seen h (true,15) true rfl))
lemma c1 : Ban A (100663297,0) := by
  intro h
  exact three z.row 0 true (false,0) (false,25) (true,0) (by decide)
    (seen h (false,0) true rfl) (seen h (false,25) true rfl) (seen h (true,0) true rfl)
lemma c2 : Ban A (0,100663297) := by
  intro h
  exact three z.row 0 false (false,0) (false,25) (true,0) (by decide)
    (seen h (false,0) false rfl) (seen h (false,25) false rfl) (seen h (true,0) false rfl)
lemma c3 : Ban A (4328521729,0) := by
  intro h
  exact three z.row 0 true (false,0) (false,25) (true,6) (by decide)
    (seen h (false,0) true rfl) (seen h (false,25) true rfl) (seen h (true,6) true rfl)
lemma c4 : Ban A (0,4328521729) := by
  intro h
  exact three z.row 0 false (false,0) (false,25) (true,6) (by decide)
    (seen h (false,0) false rfl) (seen h (false,25) false rfl) (seen h (true,6) false rfl)
lemma c5 : Ban A (4362076161,0) := by
  intro h
  exact three z.row 0 true (false,0) (true,0) (true,6) (by decide)
    (seen h (false,0) true rfl) (seen h (true,0) true rfl) (seen h (true,6) true rfl)
lemma c6 : Ban A (0,4362076161) := by
  intro h
  exact three z.row 0 false (false,0) (true,0) (true,6) (by decide)
    (seen h (false,0) false rfl) (seen h (true,0) false rfl) (seen h (true,6) false rfl)
lemma c7 : Ban A (4395630592,0) := by
  intro h
  exact three z.row 0 true (false,25) (true,0) (true,6) (by decide)
    (seen h (false,25) true rfl) (seen h (true,0) true rfl) (seen h (true,6) true rfl)
lemma c8 : Ban A (0,4395630592) := by
  intro h
  exact three z.row 0 false (false,25) (true,0) (true,6) (by decide)
    (seen h (false,25) false rfl) (seen h (true,0) false rfl) (seen h (true,6) false rfl)
lemma c9 : Ban A (134217731,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,1) true rfl)
lemma c10 : Ban A (0,134217731) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,1) false rfl)
lemma c11 : Ban A (140737488355331,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,21) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,21) true rfl)
lemma c12 : Ban A (0,140737488355331) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,21) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,21) false rfl)
lemma c13 : Ban A (268435462,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,2) true rfl)
lemma c14 : Ban A (0,268435462) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,2) false rfl)
lemma c15 : Ban A (17179869190,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,8) true rfl)
lemma c16 : Ban A (0,17179869190) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,8) false rfl)
lemma c17 : Ban A (17448304642,0) := by
  intro h
  exact three z.row 2 true (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c18 : Ban A (0,17448304642) := by
  intro h
  exact three z.row 2 false (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c19 : Ban A (17448304644,0) := by
  intro h
  exact three z.row 2 true (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c20 : Ban A (0,17448304644) := by
  intro h
  exact three z.row 2 false (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c21 : Ban A (536870924,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,3) true rfl)
lemma c22 : Ban A (0,536870924) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,3) false rfl)
lemma c23 : Ban A (34359738380,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,9) true rfl)
lemma c24 : Ban A (0,34359738380) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,9) false rfl)
lemma c25 : Ban A (34896609284,0) := by
  intro h
  exact three z.row 3 true (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c26 : Ban A (0,34896609284) := by
  intro h
  exact three z.row 3 false (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c27 : Ban A (34896609288,0) := by
  intro h
  exact three z.row 3 true (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c28 : Ban A (0,34896609288) := by
  intro h
  exact three z.row 3 false (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c29 : Ban A (268435480,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,2) true rfl)
lemma c30 : Ban A (0,268435480) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,2) false rfl)
lemma c31 : Ban A (1073741848,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,4) true rfl)
lemma c32 : Ban A (0,1073741848) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,4) false rfl)
lemma c33 : Ban A (1342177288,0) := by
  intro h
  exact three z.row 4 true (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c34 : Ban A (0,1342177288) := by
  intro h
  exact three z.row 4 false (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c35 : Ban A (1342177296,0) := by
  intro h
  exact three z.row 4 true (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c36 : Ban A (0,1342177296) := by
  intro h
  exact three z.row 4 false (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c37 : Ban A (2147483696,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,5) true rfl)
lemma c38 : Ban A (0,2147483696) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,5) false rfl)
lemma c39 : Ban A (137438953520,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,11) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,11) true rfl)
lemma c40 : Ban A (0,137438953520) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,11) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,11) false rfl)
lemma c41 : Ban A (139586437136,0) := by
  intro h
  exact three z.row 5 true (false,4) (true,5) (true,11) (by decide)
    (seen h (false,4) true rfl) (seen h (true,5) true rfl) (seen h (true,11) true rfl)
lemma c42 : Ban A (0,139586437136) := by
  intro h
  exact three z.row 5 false (false,4) (true,5) (true,11) (by decide)
    (seen h (false,4) false rfl) (seen h (true,5) false rfl) (seen h (true,11) false rfl)
lemma c43 : Ban A (139586437152,0) := by
  intro h
  exact three z.row 5 true (false,5) (true,5) (true,11) (by decide)
    (seen h (false,5) true rfl) (seen h (true,5) true rfl) (seen h (true,11) true rfl)
lemma c44 : Ban A (0,139586437152) := by
  intro h
  exact three z.row 5 false (false,5) (true,5) (true,11) (by decide)
    (seen h (false,5) false rfl) (seen h (true,5) false rfl) (seen h (true,11) false rfl)
lemma c45 : Ban A (1073741920,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,4) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,4) true rfl)
lemma c46 : Ban A (0,1073741920) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,4) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,4) false rfl)
lemma c47 : Ban A (4294967392,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,6) true rfl)
lemma c48 : Ban A (0,4294967392) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,6) false rfl)
lemma c49 : Ban A (5368709152,0) := by
  intro h
  exact three z.row 6 true (false,5) (true,4) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c50 : Ban A (0,5368709152) := by
  intro h
  exact three z.row 6 false (false,5) (true,4) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c51 : Ban A (5368709184,0) := by
  intro h
  exact three z.row 6 true (false,6) (true,4) (true,6) (by decide)
    (seen h (false,6) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c52 : Ban A (0,5368709184) := by
  intro h
  exact three z.row 6 false (false,6) (true,4) (true,6) (by decide)
    (seen h (false,6) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c53 : Ban A (67109056,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,0) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,0) true rfl)
lemma c54 : Ban A (0,67109056) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,0) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,0) false rfl)
lemma c55 : Ban A (8589934784,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,7) true rfl)
lemma c56 : Ban A (0,8589934784) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,7) false rfl)
lemma c57 : Ban A (8657043520,0) := by
  intro h
  exact three z.row 7 true (false,6) (true,0) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (true,0) true rfl) (seen h (true,7) true rfl)
lemma c58 : Ban A (0,8657043520) := by
  intro h
  exact three z.row 7 false (false,6) (true,0) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (true,0) false rfl) (seen h (true,7) false rfl)
lemma c59 : Ban A (8657043584,0) := by
  intro h
  exact three z.row 7 true (false,7) (true,0) (true,7) (by decide)
    (seen h (false,7) true rfl) (seen h (true,0) true rfl) (seen h (true,7) true rfl)
lemma c60 : Ban A (0,8657043584) := by
  intro h
  exact three z.row 7 false (false,7) (true,0) (true,7) (by decide)
    (seen h (false,7) false rfl) (seen h (true,0) false rfl) (seen h (true,7) false rfl)
lemma c61 : Ban A (2147484032,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,5) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,5) true rfl)
lemma c62 : Ban A (0,2147484032) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,5) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,5) false rfl)
lemma c63 : Ban A (17179869568,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,8) true rfl)
lemma c64 : Ban A (0,17179869568) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,8) false rfl)
lemma c65 : Ban A (19327352960,0) := by
  intro h
  exact three z.row 8 true (false,7) (true,5) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (true,5) true rfl) (seen h (true,8) true rfl)
lemma c66 : Ban A (0,19327352960) := by
  intro h
  exact three z.row 8 false (false,7) (true,5) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (true,5) false rfl) (seen h (true,8) false rfl)
lemma c67 : Ban A (19327353088,0) := by
  intro h
  exact three z.row 8 true (false,8) (true,5) (true,8) (by decide)
    (seen h (false,8) true rfl) (seen h (true,5) true rfl) (seen h (true,8) true rfl)
lemma c68 : Ban A (0,19327353088) := by
  intro h
  exact three z.row 8 false (false,8) (true,5) (true,8) (by decide)
    (seen h (false,8) false rfl) (seen h (true,5) false rfl) (seen h (true,8) false rfl)
lemma c69 : Ban A (8589935360,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,7) true rfl)
lemma c70 : Ban A (0,8589935360) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,7) false rfl)
lemma c71 : Ban A (34359739136,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,9) true rfl)
lemma c72 : Ban A (0,34359739136) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,9) false rfl)
lemma c73 : Ban A (42949673216,0) := by
  intro h
  exact three z.row 9 true (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c74 : Ban A (0,42949673216) := by
  intro h
  exact three z.row 9 false (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c75 : Ban A (42949673472,0) := by
  intro h
  exact three z.row 9 true (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c76 : Ban A (0,42949673472) := by
  intro h
  exact three z.row 9 false (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c77 : Ban A (536872448,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,3) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,3) true rfl)
lemma c78 : Ban A (0,536872448) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,3) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,3) false rfl)
lemma c79 : Ban A (68719478272,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,10) true rfl)
lemma c80 : Ban A (0,68719478272) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,10) false rfl)
lemma c81 : Ban A (69256348160,0) := by
  intro h
  exact three z.row 10 true (false,9) (true,3) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (true,3) true rfl) (seen h (true,10) true rfl)
lemma c82 : Ban A (0,69256348160) := by
  intro h
  exact three z.row 10 false (false,9) (true,3) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (true,3) false rfl) (seen h (true,10) false rfl)
lemma c83 : Ban A (69256348672,0) := by
  intro h
  exact three z.row 10 true (false,10) (true,3) (true,10) (by decide)
    (seen h (false,10) true rfl) (seen h (true,3) true rfl) (seen h (true,10) true rfl)
lemma c84 : Ban A (0,69256348672) := by
  intro h
  exact three z.row 10 false (false,10) (true,3) (true,10) (by decide)
    (seen h (false,10) false rfl) (seen h (true,3) false rfl) (seen h (true,10) false rfl)
lemma c85 : Ban A (137438956544,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,11) true rfl)
lemma c86 : Ban A (0,137438956544) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,11) false rfl)
lemma c87 : Ban A (3072,549755813888) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,13) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (congrArg Bool.not (seen h (true,13) false rfl))
lemma c88 : Ban A (137438954496,549755813888) := by
  intro h
  exact three z.row 11 true (false,10) (true,11) (true,13) (by decide)
    (seen h (false,10) true rfl) (seen h (true,11) true rfl) (congrArg Bool.not (seen h (true,13) false rfl))
lemma c89 : Ban A (549755813888,137438954496) := by
  intro h
  exact three z.row 11 false (false,10) (true,11) (true,13) (by decide)
    (seen h (false,10) false rfl) (seen h (true,11) false rfl) (congrArg Bool.not (seen h (true,13) true rfl))
lemma c90 : Ban A (137438955520,549755813888) := by
  intro h
  exact three z.row 11 true (false,11) (true,11) (true,13) (by decide)
    (seen h (false,11) true rfl) (seen h (true,11) true rfl) (congrArg Bool.not (seen h (true,13) false rfl))
lemma c91 : Ban A (68719482880,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,10) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,10) true rfl)
lemma c92 : Ban A (0,68719482880) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,10) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,10) false rfl)
lemma c93 : Ban A (274877913088,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,12) true rfl)
lemma c94 : Ban A (0,274877913088) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,12) false rfl)
lemma c95 : Ban A (0,343597385728) := by
  intro h
  exact three z.row 12 false (false,11) (true,10) (true,12) (by decide)
    (seen h (false,11) false rfl) (seen h (true,10) false rfl) (seen h (true,12) false rfl)
lemma c96 : Ban A (343597387776,0) := by
  intro h
  exact three z.row 12 true (false,12) (true,10) (true,12) (by decide)
    (seen h (false,12) true rfl) (seen h (true,10) true rfl) (seen h (true,12) true rfl)
lemma c97 : Ban A (0,343597387776) := by
  intro h
  exact three z.row 12 false (false,12) (true,10) (true,12) (by decide)
    (seen h (false,12) false rfl) (seen h (true,10) false rfl) (seen h (true,12) false rfl)
lemma c98 : Ban A (0,549755826176) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,13) false rfl)
lemma c99 : Ban A (12288,2199023255552) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,15) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (congrArg Bool.not (seen h (true,15) false rfl))
lemma c100 : Ban A (549755817984,2199023255552) := by
  intro h
  exact three z.row 13 true (false,12) (true,13) (true,15) (by decide)
    (seen h (false,12) true rfl) (seen h (true,13) true rfl) (congrArg Bool.not (seen h (true,15) false rfl))
lemma c101 : Ban A (549755822080,2199023255552) := by
  intro h
  exact three z.row 13 true (false,13) (true,13) (true,15) (by decide)
    (seen h (false,13) true rfl) (seen h (true,13) true rfl) (congrArg Bool.not (seen h (true,15) false rfl))
lemma c102 : Ban A (274877931520,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,12) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,12) true rfl)
lemma c103 : Ban A (1374389542912,0) := by
  intro h
  exact three z.row 14 true (false,13) (true,12) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (true,12) true rfl) (seen h (true,14) true rfl)
lemma c104 : Ban A (549755813888,2199023267840) := by
  intro h
  exact shut h z.conn 8192 13 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; rw [seen h (true,13) true rfl]; decide) (by decide +kernel)
lemma c105 : Ban A (53150220306,0) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c106 : Ban A (0,53150220306) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c107 : Ban A (144149839944,0) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c108 : Ban A (0,144149839944) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c109 : Ban A (9697231009,0) := by
  intro h
  exact shut h z.conn 193 0 1 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c110 : Ban A (0,9697231009) := by
  intro h
  exact shut h z.conn 193 0 1 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c111 : Ban A (53754200640,0) := by
  intro h
  exact shut h z.conn 896 7 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c112 : Ban A (0,53754200640) := by
  intro h
  exact shut h z.conn 896 7 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c113 : Ban A (77309412620,0) := by
  intro h
  exact shut h z.conn 1544 3 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c114 : Ban A (0,77309412620) := by
  intro h
  exact shut h z.conn 1544 3 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c115 : Ban A (412853735936,549755813888) := by
  intro h
  exact shut h z.conn 7168 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c116 : Ban A (0,2680059601920) := by
  intro h
  exact shut h z.conn 14336 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c117 : Ban A (138512695726,0) := by
  intro h
  exact shut h z.conn 308 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c118 : Ban A (0,138512695726) := by
  intro h
  exact shut h z.conn 308 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c119 : Ban A (168644575504,0) := by
  intro h
  exact shut h z.conn 480 5 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c120 : Ban A (0,2611876995584) := by
  intro h
  exact shut h z.conn 15360 10 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c121 : Ban A (0,3504693330944) := by
  intro h
  exact shut h z.conn 30720 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c122 : Ban A (173409304994,0) := by
  intro h
  exact shut h z.conn 316 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c123 : Ban A (0,173409304994) := by
  intro h
  exact shut h z.conn 316 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c124 : Ban A (141733921230,0) := by
  intro h
  exact shut h z.conn 372 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c125 : Ban A (0,141733921230) := by
  intro h
  exact shut h z.conn 372 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c126 : Ban A (164316053777,0) := by
  intro h
  exact shut h z.conn 481 0 1 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c127 : Ban A (106568878628,549755813888) := by
  intro h
  exact shut h z.conn 3128 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c128 : Ban A (129385892016,549755813888) := by
  intro h
  exact shut h z.conn 3872 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c129 : Ban A (0,3436510724608) := by
  intro h
  exact shut h z.conn 31744 10 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c130 : Ban A (176630530498,0) := by
  intro h
  exact shut h z.conn 380 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c131 : Ban A (0,176630530498) := by
  intro h
  exact shut h z.conn 380 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c132 : Ban A (109790104132,549755813888) := by
  intro h
  exact shut h z.conn 3192 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c133 : Ban A (80799074596,549755813888) := by
  intro h
  exact shut h z.conn 3640 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c134 : Ban A (94489282748,549755813888) := by
  intro h
  exact shut h z.conn 3880 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c135 : Ban A (120863066224,549755813888) := by
  intro h
  exact shut h z.conn 4000 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c136 : Ban A (312727310884,549755813888) := by
  intro h
  exact shut h z.conn 7224 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c137 : Ban A (335544324272,549755813888) := by
  intro h
  exact shut h z.conn 7968 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c138 : Ban A (146062442767,0) := by
  intro h
  exact shut h z.conn 501 0 1 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c139 : Ban A (72007812178,0) := by
  intro h
  exact shut h z.conn 1948 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c140 : Ban A (84020300100,549755813888) := by
  intro h
  exact shut h z.conn 3704 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c141 : Ban A (85966456956,549755813888) := by
  intro h
  exact shut h z.conn 4008 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c142 : Ban A (315948536388,549755813888) := by
  intro h
  exact shut h z.conn 7288 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c143 : Ban A (286957506852,549755813888) := by
  intro h
  exact shut h z.conn 7736 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c144 : Ban A (300647715004,549755813888) := by
  intro h
  exact shut h z.conn 7976 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c145 : Ban A (327021498480,549755813888) := by
  intro h
  exact shut h z.conn 8096 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c146 : Ban A (0,2511750570532) := by
  intro h
  exact shut h z.conn 15416 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c147 : Ban A (0,2534567583920) := by
  intro h
  exact shut h z.conn 16160 5 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c148 : Ban A (290178732356,549755813888) := by
  intro h
  exact shut h z.conn 7800 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c149 : Ban A (292124889212,549755813888) := by
  intro h
  exact shut h z.conn 8104 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c150 : Ban A (0,2514971796036) := by
  intro h
  exact shut h z.conn 15480 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c151 : Ban A (0,2485980766500) := by
  intro h
  exact shut h z.conn 15928 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c152 : Ban A (0,2499670974652) := by
  intro h
  exact shut h z.conn 16168 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c153 : Ban A (0,2526044758128) := by
  intro h
  exact shut h z.conn 16288 5 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c154 : Ban A (0,3336384299556) := by
  intro h
  exact shut h z.conn 31800 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c155 : Ban A (0,3359201312944) := by
  intro h
  exact shut h z.conn 32544 5 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c156 : Ban A (0,138009379331) := by
  intro h
  exact shut h z.conn 1021 0 1 (by decide) true
    (by intro t; apply t; unfold port; cases c41 : A (true,15) <;> cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c157 : Ban A (0,2489201992004) := by
  intro h
  exact shut h z.conn 15992 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c158 : Ban A (0,2491148148860) := by
  intro h
  exact shut h z.conn 16296 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c159 : Ban A (0,3339605525060) := by
  intro h
  exact shut h z.conn 31864 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c160 : Ban A (0,3310614495524) := by
  intro h
  exact shut h z.conn 32312 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c161 : Ban A (0,3324304703676) := by
  intro h
  exact shut h z.conn 32552 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c162 : Ban A (0,3350678487152) := by
  intro h
  exact shut h z.conn 32672 5 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c163 : Ban A (73081554946,549755813888) := by
  intro h
  exact shut h z.conn 4092 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c164 : Ban A (0,3313835721028) := by
  intro h
  exact shut h z.conn 32376 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c165 : Ban A (0,3315781877884) := by
  intro h
  exact shut h z.conn 32680 3 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c166 : Ban A (68753033219,549755813888) := by
  intro h
  exact shut h z.conn 4093 0 1 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c167 : Ban A (279239987202,549755813888) := by
  intro h
  exact shut h z.conn 8188 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c168 : Ban A (274911465475,549755813888) := by
  intro h
  exact shut h z.conn 8189 0 1 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c169 : Ban A (0,2478263246850) := by
  intro h
  exact shut h z.conn 16380 2 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c170 : Ban A (0,3298568454147) := by
  intro h
  exact shut h z.conn 67076098 1 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c171 : Ban A (0,143211557298176) := by
  intro h
  exact shut h z.conn 67092480 14 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c172 : Ban A (0,2473934725123) := by
  intro h
  exact shut h z.conn 16381 0 1 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c173 : Ban A (0,3302896975874) := by
  intro h
  exact shut h z.conn 32764 2 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,15) false rfl]; cases c39 : A (true,13) <;> decide) (by decide +kernel)
lemma c174 : Ban A (141012534038528,549755813888) := by
  intro h
  exact shut h z.conn 67100672 13 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; cases c41 : A (true,15) <;> decide) (by decide +kernel)
lemma c175 : Ban A (549755813888,0) := (r 41 (c0 z) (r 12 (c100 z) (r 13 (c101 z) (c104 z))))
lemma c176 : Ban A (19327353344,39728449536) := (r 5 (r 4 (c37 z) (r 28 (r 2 (c19 z) (r 37 (c43 z) (r 10 (r 29 (c77 z) (c26 z)) (c86 z)))) (c36 z))) (c50 z))
lemma c177 : Ban A (1073741824,103616086048) := (r 10 (r 3 (r 4 (c31 z) (r 37 (r 11 (c85 z) (r 12 (r 39 (r 41 (c0 z) (c100 z)) (c88 z)) (c92 z))) (c40 z))) (c28 z)) (c84 z))
lemma c178 : Ban A (294205263936,38654705920) := (r 9 (r 11 (c93 z) (r 30 (r 5 (c45 z) (r 36 (c96 z) (r 29 (r 10 (c77 z) (r 37 (r 41 (c0 z) (r 39 (c100 z) (c115 z))) (c86 z))) (c177 z)))) (c176 z))) (c72 z))
lemma c179 : Ban A (1342177344,137438953472) := (r 4 (c35 z) (r 5 (c45 z) (c40 z)))
lemma c180 : Ban A (274877911040,4362076546) := (r 33 (r 6 (r 34 (r 31 (r 35 (r 9 (c75 z) (r 36 (c96 z) (r 29 (r 3 (c27 z) (r 10 (r 41 (c0 z) (r 39 (c100 z) (r 37 (c88 z) (r 2 (c25 z) (r 28 (r 30 (c179 z) (r 4 (r 5 (c37 z) (c50 z)) (c32 z))) (c14 z)))))) (c80 z))) (c82 z)))) (c178 z)) (c62 z)) (c64 z)) (c54 z)) (c60 z))
lemma c181 : Ban A (17448304656,536870912) := (r 2 (c19 z) (r 3 (c29 z) (c22 z)))
lemma c182 : Ban A (34359738368,1342177282) := (r 2 (r 3 (c23 z) (c34 z)) (c14 z))
lemma c183 : Ban A (34628173960,137438953474) := (r 2 (c23 z) (r 4 (c29 z) (r 31 (r 34 (c65 z) (c16 z)) (c42 z))))
lemma c184 : Ban A (412316864512,0) := (r 41 (c0 z) (r 39 (c100 z) (r 10 (c88 z) (r 36 (c96 z) (r 9 (r 29 (c115 z) (c84 z)) (c80 z))))))
lemma c185 : Ban A (1073741824,137438953486) := (r 28 (r 4 (c35 z) (r 5 (r 6 (c45 z) (r 31 (r 34 (r 7 (c65 z) (r 8 (c67 z) (r 32 (c49 z) (c125 z)))) (c16 z)) (c42 z))) (c40 z))) (c14 z))
lemma c186 : Ban A (53150220290,0) := (r 3 (c27 z) (r 28 (c17 z) (r 4 (c105 z) (c30 z))))
lemma c187 : Ban A (34359738368,17179869376) := (r 8 (r 33 (c73 z) (c56 z)) (c64 z))
lemma c188 : Ban A (310848262145,0) := (r 2 (c25 z) (r 3 (c27 z) (r 37 (c184 z) (r 1 (r 34 (c186 z) (r 28 (r 4 (c35 z) (r 5 (r 6 (c45 z) (r 7 (r 31 (r 8 (c61 z) (r 41 (c0 z) (r 39 (c100 z) (r 25 (c168 z) (r 32 (c49 z) (r 26 (r 33 (c59 z) (r 9 (r 11 (c93 z) (r 10 (c77 z) (c86 z))) (c70 z))) (c8 z))))))) (c42 z)) (c187 z))) (c40 z))) (c20 z))) (c185 z)))))
lemma c189 : Ban A (312727310368,536870912) := (r 3 (c33 z) (r 2 (r 36 (c96 z) (r 9 (r 41 (c0 z) (r 39 (c100 z) (c136 z))) (c82 z))) (c22 z)))
lemma c190 : Ban A (310311391264,17716740096) := (r 36 (c96 z) (r 9 (r 8 (c71 z) (r 31 (r 28 (c189 z) (r 2 (r 3 (c23 z) (r 4 (c37 z) (c30 z))) (c20 z))) (c68 z))) (c82 z)))
lemma c191 : Ban A (1,8589934688) := (r 26 (r 32 (c5 z) (c48 z)) (c58 z))
lemma c192 : Ban A (310311391233,17179869184) := (r 29 (c188 z) (r 5 (c190 z) (r 36 (c96 z) (r 9 (r 33 (c75 z) (r 6 (r 8 (c71 z) (r 7 (r 37 (c184 z) (r 4 (r 28 (c35 z) (r 1 (r 41 (c0 z) (r 39 (c100 z) (r 25 (c168 z) (r 32 (c51 z) (r 26 (c53 z) (c8 z)))))) (c18 z))) (c40 z))) (c64 z))) (c191 z))) (c82 z)))))
lemma c193 : Ban A (52613349952,137438953472) := (r 5 (c45 z) (r 31 (r 7 (c65 z) (r 26 (c111 z) (r 33 (c75 z) (c60 z)))) (c44 z)))
lemma c194 : Ban A (310311391233,0) := (r 29 (c188 z) (r 36 (c96 z) (r 9 (r 34 (r 37 (c184 z) (r 6 (c193 z) (r 33 (c75 z) (r 7 (r 31 (c65 z) (r 4 (r 3 (c31 z) (r 28 (c181 z) (r 5 (r 32 (c49 z) (c108 z)) (c191 z)))) (c42 z))) (c56 z))))) (c192 z)) (c82 z))))
lemma c195 : Ban A (17179869184,42949673024) := (r 7 (r 8 (c63 z) (c74 z)) (c56 z))
lemma c196 : Ban A (18253612160,171798691840) := (r 8 (c63 z) (r 9 (r 29 (c77 z) (r 3 (r 4 (c31 z) (r 31 (c65 z) (c42 z))) (c28 z))) (c72 z)))
lemma c197 : Ban A (17179869184,176630530240) := (r 2 (r 1 (c15 z) (r 3 (r 30 (r 4 (c31 z) (r 31 (r 8 (c67 z) (c131 z)) (c42 z))) (c52 z)) (c28 z))) (c26 z))
lemma c198 : Ban A (18253612033,171798691904) := (r 7 (c196 z) (r 26 (r 32 (c5 z) (r 29 (r 9 (c77 z) (r 8 (r 31 (c67 z) (r 4 (r 3 (c31 z) (r 28 (c35 z) (c108 z))) (c42 z))) (c72 z))) (c197 z))) (c54 z)))
lemma c199 : Ban A (286689071392,34359738376) := (r 4 (c37 z) (r 2 (r 41 (c0 z) (r 39 (c100 z) (r 28 (c143 z) (c30 z)))) (c24 z)))
lemma c200 : Ban A (275951652865,192) := (r 26 (r 32 (c5 z) (r 5 (r 37 (c184 z) (r 35 (c194 z) (r 11 (c93 z) (r 10 (r 36 (c96 z) (r 34 (c198 z) (r 8 (r 31 (r 33 (r 3 (r 9 (c69 z) (r 29 (r 2 (c21 z) (r 28 (c33 z) (c20 z))) (c82 z))) (c199 z)) (c56 z)) (c66 z)) (c64 z)))) (c86 z))))) (c48 z))) (c54 z))
lemma c201 : Ban A (275951653001,17179869184) := (r 4 (c31 z) (r 37 (c184 z) (r 5 (r 31 (r 8 (c61 z) (r 35 (c192 z) (r 33 (r 25 (c109 z) (r 32 (c49 z) (r 26 (c59 z) (c8 z)))) (c74 z)))) (c42 z)) (c40 z))))
lemma c202 : Ban A (275951652865,64) := (r 11 (c93 z) (r 37 (c184 z) (r 10 (r 7 (r 35 (c194 z) (r 34 (c196 z) (r 3 (c201 z) (r 29 (r 9 (c77 z) (r 33 (r 26 (c59 z) (r 8 (r 31 (c61 z) (c112 z)) (c72 z))) (c76 z))) (c28 z))))) (c200 z)) (c86 z))))
lemma c203 : Ban A (275951652865,0) := (r 37 (c184 z) (r 6 (r 28 (c179 z) (r 11 (c93 z) (r 10 (r 5 (c45 z) (r 36 (c96 z) (r 35 (c194 z) (r 29 (r 9 (c77 z) (r 8 (r 31 (r 34 (c67 z) (r 1 (r 33 (r 26 (c57 z) (r 32 (c51 z) (r 25 (r 41 (c0 z) (r 39 (c100 z) (c168 z))) (c8 z)))) (c76 z)) (c18 z))) (c44 z)) (c72 z))) (c177 z))))) (c86 z)))) (c202 z)))
lemma c204 : Ban A (536870912,18522046464) := (r 2 (r 3 (c21 z) (c34 z)) (c20 z))
lemma c205 : Ban A (8589934688,33554432) := (r 26 (c57 z) (r 32 (c47 z) (c8 z)))
lemma c206 : Ban A (284004716809,17179869184) := (r 2 (c21 z) (r 1 (r 41 (c0 z) (r 39 (c100 z) (r 25 (c168 z) (r 30 (c203 z) (r 28 (r 4 (c29 z) (r 37 (c184 z) (r 5 (r 6 (c205 z) (r 31 (r 7 (c61 z) (r 26 (r 32 (c167 z) (c52 z)) (c54 z))) (c42 z))) (c40 z)))) (c204 z)))))) (c16 z)))
lemma c207 : Ban A (17,52613349952) := (r 32 (r 26 (c5 z) (r 5 (r 31 (c37 z) (c112 z)) (c46 z))) (c52 z))
lemma c208 : Ban A (275414781953,51539607552) := (r 11 (c93 z) (r 37 (c184 z) (r 10 (r 9 (c77 z) (r 33 (r 8 (r 3 (c206 z) (r 30 (c203 z) (r 4 (r 6 (r 7 (c55 z) (r 31 (r 5 (c37 z) (r 2 (r 28 (r 41 (c0 z) (r 39 (c100 z) (r 32 (c148 z) (c50 z)))) (c204 z)) (c24 z))) (c66 z))) (c207 z)) (c32 z)))) (c72 z)) (c76 z))) (c86 z))))
lemma c209 : Ban A (17448304656,34359738368) := (r 2 (c19 z) (r 3 (c29 z) (c24 z)))
lemma c210 : Ban A (275414781953,34359738368) := (r 11 (c93 z) (r 37 (c184 z) (r 10 (r 9 (c77 z) (r 8 (r 34 (r 31 (c67 z) (r 4 (r 28 (c209 z) (r 30 (c203 z) (r 3 (r 2 (c21 z) (r 1 (r 41 (c0 z) (r 39 (c100 z) (r 25 (c168 z) (r 33 (r 5 (r 6 (c205 z) (r 7 (c63 z) (r 26 (r 32 (c167 z) (c52 z)) (c54 z)))) (c44 z)) (c76 z))))) (c14 z))) (c34 z)))) (c42 z))) (c208 z)) (c72 z))) (c86 z))))
lemma c211 : Ban A (274877911581,64) := (r 30 (c31 z) (r 32 (r 26 (c5 z) (r 33 (r 8 (c69 z) (r 5 (r 31 (c37 z) (r 7 (r 41 (c0 z) (r 39 (c100 z) (r 34 (c144 z) (c68 z)))) (c54 z))) (c46 z))) (c58 z))) (c52 z)))
lemma c212 : Ban A (8589935168,17179869184) := (r 7 (c55 z) (r 8 (c69 z) (c64 z)))
lemma c213 : Ban A (17,26843545728) := (r 31 (r 5 (c37 z) (r 26 (r 32 (c5 z) (c50 z)) (c60 z))) (c66 z))
lemma c214 : Ban A (274877911041,51808043008) := (r 30 (c203 z) (r 4 (r 2 (r 29 (c204 z) (r 3 (r 36 (c96 z) (r 9 (r 6 (r 1 (r 41 (c0 z) (r 39 (c100 z) (r 25 (c168 z) (r 33 (c212 z) (r 7 (r 26 (c53 z) (r 32 (r 5 (c47 z) (r 8 (r 31 (c61 z) (r 37 (c184 z) (c44 z))) (c74 z))) (c8 z))) (c213 z)))))) (c18 z)) (c211 z)) (c82 z))) (c28 z))) (c20 z)) (c36 z)))
lemma c215 : Ban A (292057780316,42949672960) := (r 8 (r 31 (c67 z) (r 37 (c184 z) (r 5 (r 7 (c63 z) (r 26 (r 41 (c0 z) (r 39 (c100 z) (c149 z))) (c60 z))) (c44 z)))) (c74 z))
lemma c216 : Ban A (274877911041,34628173824) := (r 30 (c203 z) (r 4 (r 29 (c210 z) (r 2 (r 3 (r 36 (c96 z) (r 9 (r 6 (r 34 (r 33 (r 1 (c15 z) (r 7 (c55 z) (r 8 (c69 z) (r 37 (c184 z) (r 5 (r 25 (r 26 (c57 z) (r 32 (c3 z) (c180 z))) (c205 z)) (c123 z)))))) (c215 z)) (c214 z)) (c211 z)) (c82 z))) (c28 z)) (c26 z))) (c36 z)))
lemma c217 : Ban A (274877911041,34359738368) := (r 29 (c210 z) (r 2 (r 28 (r 1 (c13 z) (r 3 (r 4 (c29 z) (r 30 (c203 z) (r 34 (c19 z) (c106 z)))) (c28 z))) (c216 z)) (c26 z)))
lemma c218 : Ban A (224,33554432) := (r 26 (c53 z) (r 32 (c47 z) (c8 z)))
lemma c219 : Ban A (274877911041,17179869200) := (r 30 (c203 z) (r 3 (r 35 (r 2 (c23 z) (r 1 (r 41 (c0 z) (r 39 (c100 z) (r 25 (c168 z) (r 29 (c27 z) (r 36 (c96 z) (r 9 (r 8 (c71 z) (r 7 (r 37 (c184 z) (r 5 (r 6 (c218 z) (r 33 (c75 z) (r 26 (r 32 (c167 z) (c52 z)) (c58 z)))) (c40 z))) (c64 z))) (c82 z))))))) (c16 z))) (c217 z)) (c32 z)))
lemma c220 : Ban A (34359738385,18253611072) := (r 5 (r 31 (c37 z) (r 8 (r 32 (r 26 (c5 z) (r 33 (c73 z) (c58 z))) (c52 z)) (c68 z))) (c46 z))
lemma c221 : Ban A (42949673024,17179869184) := (r 7 (c55 z) (r 8 (c73 z) (c64 z)))
lemma c222 : Ban A (34359738392,17179869184) := (r 2 (c23 z) (r 28 (c29 z) (c20 z)))
lemma c223 : Ban A (309237649488,18253611264) := (r 33 (c221 z) (r 9 (r 11 (c93 z) (r 37 (c184 z) (r 10 (r 3 (c222 z) (r 28 (r 31 (r 5 (c37 z) (r 32 (r 41 (c0 z) (r 39 (c100 z) (r 2 (c142 z) (r 29 (c77 z) (c22 z))))) (c50 z))) (c68 z)) (c34 z))) (c86 z)))) (c70 z)))
lemma c224 : Ban A (274877911041,17179869184) := (r 35 (r 4 (r 30 (c203 z) (r 6 (r 8 (r 9 (c71 z) (r 36 (c96 z) (r 29 (r 2 (c25 z) (r 1 (r 41 (c0 z) (r 39 (c100 z) (r 25 (c168 z) (r 33 (c221 z) (r 7 (r 31 (c61 z) (r 37 (c184 z) (r 5 (c218 z) (c44 z)))) (c213 z)))))) (c16 z))) (c82 z)))) (c223 z)) (c220 z))) (c219 z)) (c217 z))
lemma c225 : Ban A (274877911233,0) := (r 34 (r 31 (c65 z) (r 37 (c184 z) (r 4 (r 8 (c63 z) (r 33 (c55 z) (r 9 (r 11 (c93 z) (r 10 (r 29 (c77 z) (r 28 (c181 z) (r 35 (r 30 (c203 z) (r 1 (r 5 (r 25 (r 41 (c0 z) (r 39 (c100 z) (c168 z))) (c218 z)) (c44 z)) (c182 z))) (c217 z)))) (c86 z))) (c70 z)))) (c42 z)))) (c224 z))
lemma c226 : Ban A (51539607616,8589934976) := (r 9 (r 26 (r 31 (c111 z) (c62 z)) (c60 z)) (c70 z))
lemma c227 : Ban A (274877911105,8589934592) := (r 34 (r 35 (r 7 (c225 z) (r 8 (r 9 (c71 z) (r 36 (c96 z) (r 29 (r 3 (c27 z) (r 30 (c203 z) (r 4 (r 31 (c67 z) (r 37 (c184 z) (r 5 (r 26 (r 41 (c0 z) (r 39 (c100 z) (c145 z))) (c60 z)) (c44 z)))) (c32 z)))) (c82 z)))) (c226 z))) (c217 z)) (c224 z))
lemma c228 : Ban A (274877911041,8589934592) := (r 6 (c227 z) (r 26 (r 30 (c203 z) (r 32 (c5 z) (c52 z))) (c58 z)))
lemma c229 : Ban A (274877911041,64) := (r 33 (r 35 (r 9 (c75 z) (r 36 (c96 z) (r 29 (r 3 (c27 z) (r 30 (c202 z) (r 4 (r 5 (r 32 (r 26 (c5 z) (r 7 (r 34 (r 41 (c0 z) (r 39 (c100 z) (c137 z))) (c224 z)) (c54 z))) (c52 z)) (c46 z)) (c32 z)))) (c82 z)))) (c217 z)) (c228 z))
lemma c230 : Ban A (274877911041,0) := (r 33 (r 35 (r 9 (c75 z) (r 36 (c96 z) (r 29 (r 3 (c27 z) (r 30 (c203 z) (r 28 (r 34 (r 1 (c17 z) (r 2 (c25 z) (r 4 (r 6 (r 7 (c55 z) (r 8 (c73 z) (r 31 (r 5 (c37 z) (r 37 (c184 z) (c118 z))) (c62 z)))) (c229 z)) (c32 z)))) (c224 z)) (c34 z)))) (c82 z)))) (c217 z)) (c228 z))
lemma c231 : Ban A (19327352928,276018765824) := (r 4 (c37 z) (r 32 (c47 z) (r 41 (c0 z) (r 1 (r 28 (c17 z) (c36 z)) (c169 z)))))
lemma c232 : Ban A (2147483712,1073741872) := (r 3 (r 28 (r 32 (r 37 (c107 z) (c40 z)) (c50 z)) (c36 z)) (c32 z))
lemma c233 : Ban A (60129542208,275951656960) := (r 9 (c75 z) (r 7 (c55 z) (r 8 (c73 z) (r 31 (r 26 (c57 z) (r 5 (c231 z) (r 4 (r 37 (c41 z) (r 41 (c0 z) (r 29 (r 2 (c25 z) (r 3 (c27 z) (r 1 (r 28 (c17 z) (c34 z)) (c118 z)))) (c120 z)))) (c232 z)))) (c62 z)))))
lemma c234 : Ban A (3,33562624) := (r 27 (c9 z) (r 47 (c11 z) (r 41 (c0 z) (r 38 (r 12 (c230 z) (r 39 (c175 z) (c98 z))) (c171 z)))))
lemma c235 : Ban A (19327352848,35433480354) := (r 28 (c209 z) (r 2 (r 8 (c67 z) (r 37 (c41 z) (r 29 (r 3 (c21 z) (c34 z)) (c123 z)))) (c14 z)))
lemma c236 : Ban A (25769803793,35433488544) := (r 32 (r 25 (c3 z) (r 1 (c234 z) (r 31 (c235 z) (r 8 (r 9 (c69 z) (r 28 (c209 z) (r 2 (r 3 (r 29 (c21 z) (r 10 (r 37 (r 39 (c175 z) (c88 z)) (c44 z)) (c78 z))) (c34 z)) (c14 z)))) (c62 z))))) (c50 z))
lemma c237 : Ban A (33554435,137438955008) := (r 11 (r 36 (r 39 (c89 z) (c166 z)) (c80 z)) (c86 z))
lemma c238 : Ban A (25769803857,1073750016) := (r 7 (c55 z) (r 39 (c175 z) (r 12 (r 38 (c230 z) (r 35 (c233 z) (r 5 (r 25 (r 26 (c57 z) (r 32 (c47 z) (r 41 (c0 z) (r 1 (r 37 (c39 z) (r 31 (c37 z) (r 8 (r 9 (c69 z) (r 10 (r 11 (c87 z) (r 29 (r 36 (c83 z) (c95 z)) (c120 z))) (c237 z))) (c62 z)))) (c169 z))))) (c205 z)) (c236 z)))) (c98 z))))
lemma c239 : Ban A (25769803841,1073750016) := (r 4 (c238 z) (r 28 (r 1 (c17 z) (r 26 (c57 z) (r 39 (c175 z) (r 12 (r 38 (c230 z) (r 41 (c0 z) (r 32 (r 5 (c47 z) (r 31 (c232 z) (c38 z))) (c169 z)))) (c98 z))))) (c36 z)))
lemma c240 : Ban A (26877100033,2147483808) := (r 4 (r 8 (r 37 (c126 z) (c44 z)) (c62 z)) (c38 z))
lemma c241 : Ban A (18253611010,8) := (r 28 (c17 z) (r 4 (r 2 (c15 z) (r 29 (r 35 (c105 z) (c24 z)) (c22 z))) (c30 z)))
lemma c242 : Ban A (61203283970,1024) := (r 9 (c75 z) (r 29 (c186 z) (c78 z)))
lemma c243 : Ban A (25769803841,8192) := (r 30 (r 26 (c57 z) (r 32 (c51 z) (r 25 (r 5 (c45 z) (r 7 (c55 z) (r 31 (r 8 (c67 z) (r 39 (c175 z) (r 12 (r 38 (c203 z) (r 41 (c0 z) (r 1 (r 3 (r 4 (c31 z) (r 37 (r 10 (c88 z) (r 35 (c242 z) (r 9 (r 2 (c15 z) (r 29 (r 11 (c90 z) (r 36 (c81 z) (c95 z))) (c26 z))) (c72 z)))) (c40 z))) (c241 z)) (c169 z)))) (c98 z)))) (c240 z)))) (c8 z)))) (c239 z))
lemma c244 : Ban A (147136184587,17179869184) := (r 2 (c138 z) (r 28 (c33 z) (c20 z)))
lemma c245 : Ban A (9697231107,51539607600) := (r 37 (r 3 (c244 z) (r 2 (r 28 (c13 z) (c30 z)) (c24 z))) (c40 z))
lemma c246 : Ban A (9663676481,8192) := (r 26 (c57 z) (r 32 (c51 z) (r 25 (r 39 (c175 z) (r 12 (r 38 (c203 z) (r 41 (c0 z) (r 1 (r 7 (c55 z) (r 34 (c243 z) (r 8 (r 35 (c73 z) (r 5 (c45 z) (r 4 (r 31 (r 37 (c41 z) (r 9 (c69 z) (r 10 (r 11 (c87 z) (r 29 (r 36 (c83 z) (c95 z)) (c120 z))) (c237 z)))) (c66 z)) (c245 z)))) (c64 z)))) (c169 z)))) (c98 z))) (c8 z))))
lemma c247 : Ban A (2147483651,1073750528) := (r 25 (r 32 (c3 z) (r 5 (r 37 (c43 z) (r 10 (r 39 (c175 z) (r 11 (c87 z) (r 12 (r 38 (c168 z) (r 41 (c0 z) (r 29 (r 36 (c83 z) (c95 z)) (c120 z)))) (c98 z)))) (c237 z))) (c50 z))) (c234 z))
lemma c248 : Ban A (536871936,274877906944) := (r 36 (c83 z) (r 11 (r 12 (r 41 (c0 z) (r 39 (c100 z) (c87 z))) (c97 z)) (c95 z)))
lemma c249 : Ban A (8589934657,8192) := (r 7 (c55 z) (r 34 (c243 z) (r 8 (r 9 (c69 z) (r 31 (r 30 (c246 z) (r 1 (c247 z) (r 26 (c57 z) (r 35 (c73 z) (r 39 (c175 z) (r 12 (r 38 (c217 z) (r 41 (c0 z) (r 32 (r 5 (c47 z) (r 4 (r 37 (c41 z) (r 29 (r 10 (c248 z) (r 11 (r 36 (c91 z) (c80 z)) (c86 z))) (c120 z))) (c232 z))) (c169 z)))) (c98 z))))))) (c66 z))) (c64 z))))
lemma c250 : Ban A (0,343597392896) := (r 11 (r 41 (c0 z) (r 37 (r 12 (r 39 (c100 z) (c90 z)) (c97 z)) (c116 z))) (c95 z))
lemma c251 : Ban A (68719476753,42949681184) := (r 9 (r 29 (c81 z) (r 3 (r 30 (c31 z) (r 32 (r 25 (c3 z) (r 1 (c234 z) (r 28 (c29 z) (r 26 (c5 z) (r 7 (r 8 (r 34 (c63 z) (c18 z)) (c74 z)) (c60 z)))))) (c50 z))) (c28 z))) (c76 z))
lemma c252 : Ban A (34628173840,2684355584) := (r 34 (c181 z) (r 8 (r 9 (c71 z) (c78 z)) (c68 z)))
lemma c253 : Ban A (103079215121,11811161122) := (r 32 (r 26 (c5 z) (r 7 (r 28 (r 29 (r 2 (c25 z) (r 34 (r 8 (c63 z) (r 9 (c81 z) (c70 z))) (c16 z))) (c252 z)) (c182 z)) (c60 z))) (c50 z))
lemma c254 : Ban A (81,9218) := (r 33 (c249 z) (r 39 (c175 z) (r 12 (r 38 (c227 z) (r 36 (r 11 (c91 z) (r 37 (r 5 (c39 z) (r 35 (r 31 (c41 z) (r 30 (r 32 (c51 z) (r 41 (c0 z) (r 26 (r 7 (c53 z) (r 8 (r 9 (c71 z) (r 28 (c35 z) (r 2 (r 29 (c25 z) (c78 z)) (c14 z)))) (c62 z))) (c169 z)))) (c253 z))) (c251 z))) (c86 z))) (c250 z))) (c98 z))))
lemma c255 : Ban A (81,9216) := (r 39 (c175 z) (r 12 (r 33 (c249 z) (r 38 (c227 z) (r 36 (r 11 (c91 z) (r 37 (r 31 (c41 z) (r 5 (c39 z) (r 1 (r 25 (r 32 (c3 z) (r 30 (r 3 (c31 z) (r 34 (c241 z) (r 8 (r 35 (r 9 (c71 z) (r 28 (c35 z) (r 2 (r 29 (c25 z) (c78 z)) (c20 z)))) (c251 z)) (c68 z)))) (c50 z))) (c234 z)) (c254 z)))) (c86 z))) (c250 z)))) (c98 z)))
lemma c256 : Ban A (256,335544328240) := (r 31 (r 7 (c61 z) (r 41 (c0 z) (c147 z))) (c38 z))
lemma c257 : Ban A (832,301184589840) := (r 35 (c71 z) (r 5 (r 30 (c45 z) (r 1 (r 2 (r 28 (c13 z) (c36 z)) (c26 z)) (c106 z))) (c256 z)))
lemma c258 : Ban A (1342177282,536870912) := (r 2 (c13 z) (r 3 (c33 z) (c22 z)))
lemma c259 : Ban A (64,301184590864) := (r 9 (r 8 (c257 z) (r 31 (r 39 (c175 z) (r 12 (r 36 (r 11 (c91 z) (r 37 (r 5 (c43 z) (r 30 (r 7 (r 26 (c53 z) (r 32 (c51 z) (r 41 (c0 z) (r 1 (r 28 (c258 z) (r 2 (r 35 (r 3 (c23 z) (c30 z)) (c74 z)) (c20 z))) (c169 z))))) (c64 z)) (c232 z))) (c86 z))) (c84 z)) (c98 z))) (c68 z))) (c78 z))
lemma c260 : Ban A (64,300647719952) := (r 29 (r 36 (r 9 (c81 z) (r 35 (r 2 (c25 z) (r 3 (c27 z) (r 30 (r 5 (c45 z) (r 41 (c0 z) (r 7 (r 8 (r 31 (c61 z) (c38 z)) (c70 z)) (c152 z)))) (c32 z)))) (c76 z))) (c250 z)) (c259 z))
lemma c261 : Ban A (19327352896,8589934592) := (r 8 (c67 z) (r 35 (r 7 (c65 z) (c226 z)) (c74 z)))
lemma c262 : Ban A (34359738632,1024) := (r 9 (c71 z) (r 29 (c27 z) (c78 z)))
lemma c263 : Ban A (65,9216) := (r 33 (c249 z) (r 4 (c255 z) (r 39 (c175 z) (r 12 (r 38 (c227 z) (r 34 (r 31 (c261 z) (r 5 (r 30 (c45 z) (r 28 (r 1 (c17 z) (r 32 (c47 z) (r 41 (c0 z) (r 26 (r 7 (c53 z) (r 8 (r 3 (r 35 (c262 z) (r 9 (r 2 (c19 z) (r 29 (r 36 (c81 z) (c250 z)) (c26 z))) (c76 z))) (c32 z)) (c62 z))) (c169 z))))) (c36 z))) (c38 z))) (c260 z))) (c98 z)))))
lemma c264 : Ban A (1024,274877915136) := (r 29 (c248 z) (r 39 (c175 z) (r 37 (c88 z) (r 41 (c0 z) (r 9 (r 11 (c87 z) (r 36 (c79 z) (c95 z))) (c120 z))))))
lemma c265 : Ban A (9,42949681152) := (r 9 (r 39 (c175 z) (r 12 (r 38 (c217 z) (r 10 (c264 z) (r 36 (r 29 (c81 z) (r 2 (r 6 (c263 z) (r 5 (r 7 (r 8 (r 26 (r 32 (c5 z) (r 30 (r 11 (c91 z) (r 37 (r 1 (c117 z) (r 34 (c63 z) (r 28 (c33 z) (c18 z)))) (c86 z))) (c52 z))) (c58 z)) (c74 z)) (c56 z)) (c191 z))) (c26 z))) (c250 z)))) (c98 z))) (c76 z))
lemma c266 : Ban A (8589934592,326954393664) := (r 10 (c264 z) (r 9 (r 8 (c69 z) (r 31 (r 39 (c175 z) (r 12 (r 36 (r 11 (c91 z) (r 37 (r 4 (c41 z) (r 5 (c43 z) (r 7 (r 26 (c59 z) (r 41 (c0 z) (c153 z))) (c64 z)))) (c86 z))) (c84 z)) (c98 z))) (c68 z))) (c78 z)))
lemma c267 : Ban A (156766306305,64) := (r 7 (c65 z) (r 5 (c43 z) (r 32 (r 26 (c5 z) (c54 z)) (c48 z))))
lemma c268 : Ban A (8,2147483744) := (r 4 (r 30 (c31 z) (c46 z)) (c38 z))
lemma c269 : Ban A (1,34896617472) := (r 2 (r 3 (r 33 (r 6 (c249 z) (r 39 (c175 z) (r 12 (r 38 (c217 z) (r 34 (r 1 (c15 z) (r 10 (c264 z) (r 9 (r 8 (c69 z) (r 36 (r 11 (c91 z) (r 37 (r 31 (c267 z) (r 7 (r 26 (c59 z) (r 5 (r 4 (c39 z) (r 28 (c19 z) (r 30 (r 32 (c49 z) (r 41 (c0 z) (c169 z))) (c36 z)))) (c268 z))) (c62 z))) (c86 z))) (c84 z))) (c78 z)))) (c266 z))) (c98 z)))) (c265 z)) (c28 z)) (c26 z))
lemma c270 : Ban A (34359738376,289910300992) := (r 2 (c23 z) (r 41 (c0 z) (r 28 (r 30 (c33 z) (c52 z)) (c157 z))))
lemma c271 : Ban A (1,536879104) := (r 39 (c175 z) (r 12 (r 38 (c230 z) (r 10 (c264 z) (r 9 (r 35 (r 8 (c71 z) (r 6 (c263 z) (r 33 (c75 z) (r 5 (r 36 (r 11 (c91 z) (r 37 (r 31 (c43 z) (r 26 (r 32 (c5 z) (r 3 (c270 z) (r 2 (r 4 (c39 z) (r 28 (r 34 (c19 z) (c68 z)) (c30 z))) (c22 z)))) (c58 z))) (c86 z))) (c84 z)) (c191 z))))) (c269 z)) (c78 z)))) (c98 z)))
lemma c272 : Ban A (172335562784,8589935168) := (r 7 (r 8 (r 3 (c27 z) (r 4 (c39 z) (r 30 (r 1 (c122 z) (r 2 (c25 z) (r 34 (c63 z) (c16 z)))) (c32 z)))) (c70 z)) (c56 z))
lemma c273 : Ban A (34896609312,277025398848) := (r 10 (c248 z) (r 39 (c175 z) (r 12 (r 36 (r 11 (c91 z) (r 37 (r 9 (c81 z) (r 33 (r 8 (c73 z) (r 34 (r 3 (c27 z) (r 4 (c39 z) (r 30 (r 1 (c186 z) (r 7 (r 26 (c59 z) (r 32 (c49 z) (r 41 (c0 z) (c169 z)))) (c62 z))) (c32 z)))) (c68 z))) (c272 z))) (c86 z))) (c250 z)) (c98 z))))
lemma c274 : Ban A (17179869184,34359738392) := (r 2 (r 28 (c19 z) (c30 z)) (c24 z))
lemma c275 : Ban A (17179869185,34359746576) := (r 3 (r 29 (r 2 (c21 z) (r 39 (c175 z) (r 12 (r 38 (c210 z) (r 10 (c248 z) (r 6 (c263 z) (r 36 (r 9 (c81 z) (r 11 (c91 z) (r 37 (r 31 (c267 z) (r 8 (r 7 (c63 z) (r 26 (r 32 (c5 z) (r 41 (c0 z) (r 28 (r 30 (c33 z) (c52 z)) (c150 z)))) (c54 z))) (c72 z))) (c86 z)))) (c250 z))))) (c98 z)))) (c269 z)) (c274 z))
lemma c276 : Ban A (33,2147491840) := (r 39 (c175 z) (r 12 (r 38 (c230 z) (r 29 (r 10 (c248 z) (r 6 (c263 z) (r 35 (c273 z) (r 36 (r 11 (c91 z) (r 37 (r 4 (c39 z) (r 34 (c275 z) (r 7 (r 9 (c81 z) (r 26 (r 33 (c59 z) (c76 z)) (c112 z))) (c66 z)))) (c86 z))) (c250 z))))) (c271 z))) (c98 z)))
lemma c277 : Ban A (1,2147491840) := (r 5 (c276 z) (r 4 (r 37 (r 39 (c175 z) (r 10 (c88 z) (r 6 (c255 z) (r 32 (r 26 (c5 z) (r 7 (r 25 (c3 z) (r 1 (c234 z) (r 30 (r 28 (c35 z) (r 34 (r 8 (c63 z) (r 29 (r 12 (r 38 (c184 z) (r 36 (r 9 (c81 z) (r 2 (r 35 (c25 z) (c72 z)) (c14 z))) (c250 z))) (c98 z)) (c271 z))) (c18 z))) (c46 z)))) (c54 z))) (c48 z))))) (c44 z)) (c38 z)))
lemma c278 : Ban A (1,8192) := (r 31 (r 29 (r 39 (c175 z) (r 12 (r 38 (c230 z) (r 10 (c248 z) (r 36 (r 11 (c91 z) (r 37 (r 5 (c43 z) (r 6 (c263 z) (r 32 (r 25 (c3 z) (r 1 (c234 z) (r 34 (c267 z) (r 2 (r 26 (c5 z) (r 7 (r 8 (c61 z) (r 9 (c81 z) (r 35 (c25 z) (c72 z)))) (c54 z))) (c16 z))))) (c48 z)))) (c86 z))) (c250 z)))) (c98 z))) (c271 z)) (c277 z))
lemma c279 : Ban A (536871424,8192) := (r 10 (c77 z) (r 39 (c175 z) (r 12 (r 36 (c81 z) (r 38 (r 37 (c115 z) (r 11 (c93 z) (c86 z))) (c250 z))) (c98 z))))
lemma c280 : Ban A (274877911296,17179869280) := (r 37 (c184 z) (r 31 (r 7 (c61 z) (r 26 (r 32 (r 41 (c0 z) (r 39 (c100 z) (r 1 (c167 z) (r 4 (r 30 (r 28 (c35 z) (c18 z)) (c46 z)) (c40 z))))) (c48 z)) (c54 z))) (c44 z)))
lemma c281 : Ban A (287225942304,51539607552) := (r 3 (r 2 (c21 z) (r 28 (c33 z) (c20 z))) (c199 z))
lemma c282 : Ban A (284004716800,51539607744) := (r 26 (r 31 (r 5 (r 30 (c281 z) (r 32 (r 41 (c0 z) (r 39 (c100 z) (r 1 (c167 z) (r 2 (r 3 (c21 z) (r 4 (c37 z) (c32 z))) (c16 z))))) (c52 z))) (c280 z)) (c66 z)) (c54 z))
lemma c283 : Ban A (128,51539608128) := (r 33 (r 26 (c59 z) (r 8 (r 31 (c61 z) (c112 z)) (c72 z))) (c76 z))
lemma c284 : Ban A (1610612744,17179869184) := (r 2 (c21 z) (r 28 (c33 z) (c20 z)))
lemma c285 : Ban A (536870912,51539615808) := (r 0 (c278 z) (r 9 (c279 z) (r 7 (c283 z) (r 26 (r 31 (r 39 (c175 z) (r 12 (r 8 (r 33 (r 38 (c282 z) (r 10 (c248 z) (r 36 (r 11 (c91 z) (r 37 (r 5 (c43 z) (r 32 (r 25 (c7 z) (r 41 (c0 z) (r 1 (r 30 (r 3 (c284 z) (r 2 (r 4 (c41 z) (r 28 (c13 z) (c30 z))) (c24 z))) (c46 z)) (c172 z)))) (c48 z))) (c86 z))) (c250 z)))) (c56 z)) (c64 z)) (c98 z))) (c66 z)) (c54 z)))))
lemma c286 : Ban A (2147483904,51539615808) := (r 29 (c285 z) (r 2 (r 3 (r 7 (c61 z) (r 33 (r 9 (c69 z) (r 10 (r 36 (c113 z) (c82 z)) (c78 z))) (c56 z))) (c28 z)) (c26 z)))
lemma c287 : Ban A (5368709120,103616086016) := (r 5 (c49 z) (c177 z))
lemma c288 : Ban A (2147483648,51539615808) := (r 0 (c278 z) (r 8 (c286 z) (r 7 (r 33 (r 26 (c59 z) (r 32 (r 29 (c285 z) (r 39 (c175 z) (r 12 (r 38 (r 36 (c96 z) (r 30 (c287 z) (r 5 (r 4 (c37 z) (r 1 (r 2 (r 28 (c13 z) (c36 z)) (c26 z)) (c106 z))) (c46 z)))) (c266 z)) (c98 z)))) (c6 z))) (c74 z)) (c64 z))))
lemma c289 : Ban A (279239987208,19327352832) := (r 41 (c0 z) (r 39 (c100 z) (r 1 (c167 z) (r 28 (r 4 (c29 z) (r 37 (c184 z) (c42 z))) (c18 z)))))
lemma c290 : Ban A (67108876,20401102912) := (r 32 (r 39 (c175 z) (r 12 (r 38 (c289 z) (r 10 (c264 z) (r 35 (c23 z) (r 29 (c21 z) (r 0 (c269 z) (r 25 (c7 z) (r 41 (c0 z) (r 1 (r 28 (c13 z) (r 4 (r 5 (r 37 (c39 z) (r 11 (r 36 (c91 z) (c84 z)) (c86 z))) (c46 z)) (c36 z))) (c172 z))))))))) (c98 z))) (c52 z))
lemma c291 : Ban A (0,51539615808) := (r 29 (c285 z) (r 2 (r 3 (r 31 (c288 z) (r 5 (r 7 (r 8 (r 9 (r 33 (c69 z) (r 26 (r 30 (r 4 (c31 z) (r 37 (r 1 (c117 z) (r 28 (c33 z) (c18 z))) (c42 z))) (c290 z)) (c58 z))) (c283 z)) (c68 z)) (c66 z)) (c268 z))) (c28 z)) (c26 z)))
lemma c292 : Ban A (32,51539615744) := (r 6 (r 0 (c278 z) (r 32 (c47 z) (r 26 (r 7 (c53 z) (r 31 (r 4 (c37 z) (r 33 (c57 z) (r 9 (r 29 (c279 z) (r 30 (c45 z) (r 1 (r 2 (r 28 (c13 z) (c36 z)) (c26 z)) (c106 z)))) (c76 z)))) (c66 z))) (c6 z)))) (c291 z))
lemma c293 : Ban A (67108928,1073741857) := (r 7 (c53 z) (r 33 (c57 z) (r 25 (r 32 (c7 z) (c50 z)) (c110 z))))
lemma c294 : Ban A (12,17783849088) := (r 8 (r 33 (r 9 (c69 z) (r 10 (r 36 (c113 z) (c82 z)) (c78 z))) (c60 z)) (c64 z))
lemma c295 : Ban A (2147483840,34359738368) := (r 8 (c61 z) (r 33 (c55 z) (c74 z)))
lemma c296 : Ban A (0,52076486784) := (r 3 (r 2 (r 26 (r 5 (c292 z) (r 0 (c269 z) (r 8 (r 31 (r 6 (r 30 (r 4 (c31 z) (r 37 (r 33 (c57 z) (r 41 (c0 z) (r 38 (r 39 (c175 z) (r 12 (c184 z) (c98 z))) (c147 z)))) (c40 z))) (c293 z)) (c286 z)) (c66 z)) (c64 z)))) (c294 z)) (c26 z)) (c28 z))
lemma c297 : Ban A (0,52076486656) := (r 3 (r 5 (c292 z) (r 7 (r 6 (r 31 (c295 z) (r 4 (r 2 (r 33 (c55 z) (r 8 (r 0 (c269 z) (r 26 (c53 z) (r 32 (r 37 (r 1 (c124 z) (r 28 (c29 z) (c18 z))) (c44 z)) (c6 z)))) (c74 z))) (c26 z)) (c38 z))) (c291 z)) (c296 z))) (c28 z))
lemma c298 : Ban A (0,51539615744) := (r 29 (r 6 (r 9 (c279 z) (r 33 (r 7 (c55 z) (r 31 (r 0 (c278 z) (r 26 (c57 z) (r 32 (r 30 (c51 z) (r 5 (c292 z) (r 4 (r 28 (r 3 (c29 z) (r 2 (r 8 (r 39 (c175 z) (r 12 (r 38 (c148 z) (r 10 (c248 z) (r 37 (c41 z) (r 11 (r 36 (c91 z) (c250 z)) (c86 z))))) (c98 z))) (c72 z)) (c24 z))) (c204 z)) (c232 z)))) (c6 z)))) (c66 z))) (c76 z))) (c291 z)) (c297 z))
lemma c299 : Ban A (36574330960,17179869697) := (r 5 (c37 z) (r 30 (r 28 (c35 z) (r 1 (r 2 (r 29 (c25 z) (r 10 (r 36 (c139 z) (c82 z)) (c78 z))) (c20 z)) (c18 z))) (c293 z)))
lemma c300 : Ban A (64,292057784336) := (r 35 (r 33 (c221 z) (r 10 (c264 z) (c260 z))) (c298 z))
lemma c301 : Ban A (0,17179877504) := (r 8 (r 35 (r 9 (c71 z) (r 39 (c175 z) (r 12 (r 6 (r 33 (c73 z) (r 26 (r 31 (r 0 (c278 z) (r 4 (c299 z) (r 38 (r 36 (c96 z) (r 29 (r 3 (c27 z) (r 37 (c184 z) (r 5 (r 30 (c45 z) (c32 z)) (c40 z)))) (c82 z))) (c300 z)))) (c66 z)) (c60 z))) (c187 z)) (c98 z)))) (c298 z)) (c64 z))
lemma c302 : Ban A (64,17179877392) := (r 38 (r 39 (c175 z) (r 12 (r 37 (c184 z) (r 5 (r 0 (c278 z) (r 7 (r 26 (c53 z) (r 32 (c47 z) (c6 z))) (c301 z))) (c40 z))) (c98 z))) (c300 z))
lemma c303 : Ban A (40802189344,8720) := (r 30 (c49 z) (r 3 (r 29 (c27 z) (r 37 (c43 z) (r 39 (c175 z) (r 12 (r 36 (r 38 (c96 z) (r 41 (c0 z) (c120 z))) (c82 z)) (c98 z))))) (c32 z)))
lemma c304 : Ban A (0,17246986256) := (r 6 (c302 z) (r 33 (r 35 (r 9 (c75 z) (r 0 (c278 z) (r 32 (r 8 (c73 z) (r 31 (r 5 (c303 z) (r 37 (r 39 (c175 z) (r 10 (c88 z) (r 29 (r 2 (c25 z) (r 30 (r 3 (c284 z) (r 12 (r 38 (c184 z) (r 41 (c0 z) (c158 z))) (c98 z))) (c46 z))) (c78 z)))) (c40 z))) (c68 z))) (c6 z)))) (c298 z)) (c58 z)))
lemma c305 : Ban A (34359738368,17448304656) := (r 2 (r 3 (c23 z) (c30 z)) (c20 z))
lemma c306 : Ban A (172067127304,17179870272) := (r 8 (c262 z) (r 30 (c33 z) (r 5 (r 31 (c43 z) (c68 z)) (c46 z))))
lemma c307 : Ban A (32,292057784384) := (r 10 (c264 z) (r 39 (c175 z) (r 12 (r 36 (r 11 (c91 z) (r 37 (r 31 (c43 z) (r 8 (r 35 (r 33 (c73 z) (r 9 (c71 z) (r 29 (c272 z) (c78 z)))) (c291 z)) (c68 z))) (c86 z))) (c250 z)) (c98 z))))
lemma c308 : Ban A (0,292057784336) := (r 35 (r 28 (r 7 (r 6 (c300 z) (r 5 (c307 z) (r 31 (r 8 (c61 z) (r 26 (r 33 (c59 z) (r 9 (r 29 (c279 z) (r 30 (r 0 (c278 z) (r 32 (r 25 (c7 z) (r 41 (c0 z) (r 1 (c258 z) (c172 z)))) (c48 z))) (c46 z))) (c70 z))) (c304 z))) (c38 z)))) (c301 z)) (c305 z)) (c298 z))
lemma c309 : Ban A (0,17179877392) := (r 35 (r 28 (r 38 (r 39 (c175 z) (r 12 (r 37 (c184 z) (r 5 (r 7 (r 31 (r 8 (c61 z) (r 26 (r 33 (c59 z) (r 9 (r 29 (c279 z) (r 30 (c189 z) (r 3 (r 6 (c302 z) (r 32 (r 1 (c167 z) (c183 z)) (c52 z))) (c32 z)))) (c70 z))) (c304 z))) (c42 z)) (c301 z)) (c40 z))) (c98 z))) (c308 z)) (c305 z)) (c298 z))
lemma c310 : Ban A (32,17716748288) := (r 39 (c175 z) (r 12 (r 4 (r 31 (c37 z) (r 8 (r 35 (r 9 (c71 z) (r 36 (r 37 (c39 z) (r 41 (c0 z) (r 38 (c96 z) (c120 z)))) (c82 z))) (c292 z)) (c68 z))) (c309 z)) (c98 z)))
lemma c311 : Ban A (274877911056,25769803872) := (r 26 (r 32 (r 41 (c0 z) (r 39 (c100 z) (r 1 (c167 z) (r 28 (r 30 (c35 z) (c46 z)) (c18 z))))) (c48 z)) (c58 z))
lemma c312 : Ban A (309237649552,17716740385) := (r 36 (c96 z) (r 9 (r 33 (c75 z) (r 6 (r 30 (r 26 (c53 z) (r 32 (c51 z) (c6 z))) (c223 z)) (c311 z))) (c82 z)))
lemma c313 : Ban A (0,155155701760) := (r 7 (r 5 (c310 z) (r 31 (r 8 (c61 z) (r 39 (c175 z) (r 12 (r 35 (r 0 (c271 z) (r 4 (r 38 (c312 z) (r 10 (c264 z) (r 11 (r 36 (c91 z) (c84 z)) (c86 z)))) (c309 z))) (c297 z)) (c98 z)))) (c44 z))) (c301 z))
lemma c314 : Ban A (0,17716748288) := (r 4 (r 37 (r 31 (c41 z) (r 8 (r 35 (r 9 (c71 z) (r 10 (r 39 (c175 z) (c88 z)) (c78 z))) (c297 z)) (c68 z))) (c313 z)) (c309 z))
lemma c315 : Ban A (34896609666,1073741856) := (r 31 (c61 z) (r 6 (r 32 (r 37 (c130 z) (c44 z)) (c50 z)) (c46 z)))
lemma c316 : Ban A (224,1) := (r 26 (c53 z) (r 32 (c47 z) (c6 z)))
lemma c317 : Ban A (256,17179877376) := (r 35 (r 29 (r 2 (c25 z) (r 1 (r 7 (r 4 (r 28 (r 30 (c35 z) (r 5 (r 39 (c175 z) (r 12 (r 0 (c278 z) (r 6 (c316 z) (r 33 (c73 z) (r 26 (r 32 (r 38 (c167 z) (r 31 (c61 z) (c273 z))) (c52 z)) (c58 z))))) (c98 z))) (c315 z))) (c20 z)) (c309 z)) (c301 z)) (c16 z))) (c314 z)) (c298 z))
lemma c318 : Ban A (0,17179877376) := (r 8 (c317 z) (r 29 (r 9 (c279 z) (r 4 (r 31 (r 5 (c37 z) (r 35 (r 2 (c25 z) (r 28 (r 30 (c35 z) (r 6 (r 7 (r 33 (c55 z) (c70 z)) (c301 z)) (c46 z))) (c20 z))) (c298 z))) (c68 z)) (c309 z))) (c314 z)))
lemma c319 : Ban A (34896609280,8288) := (r 0 (c278 z) (r 34 (r 30 (r 1 (c186 z) (r 2 (c25 z) (r 28 (r 4 (c35 z) (r 37 (r 39 (c175 z) (r 12 (r 38 (c184 z) (r 41 (c0 z) (r 25 (r 31 (r 7 (c65 z) (r 26 (r 32 (c7 z) (c48 z)) (c54 z))) (c38 z)) (c172 z)))) (c98 z))) (c40 z))) (c14 z)))) (c46 z)) (c318 z)))
lemma c320 : Ban A (53150220352,33) := (r 1 (c186 z) (r 2 (c25 z) (r 28 (r 4 (c35 z) (r 31 (r 8 (c67 z) (r 32 (c51 z) (r 26 (r 33 (c57 z) (r 9 (c111 z) (c70 z))) (c6 z)))) (c38 z))) (c14 z))))
lemma c321 : Ban A (34896609280,8224) := (r 6 (r 34 (r 0 (c278 z) (r 30 (c320 z) (r 26 (c293 z) (r 39 (c175 z) (r 12 (r 25 (r 3 (c27 z) (r 28 (r 1 (c17 z) (r 27 (r 47 (r 38 (c174 z) (r 33 (c233 z) (r 7 (r 8 (c63 z) (r 9 (c279 z) (c70 z))) (c60 z)))) (c12 z)) (c10 z))) (c34 z))) (c2 z)) (c98 z)))))) (c318 z)) (c319 z))
lemma c322 : Ban A (51539607616,1610612770) := (r 28 (r 2 (c19 z) (r 3 (r 4 (c29 z) (r 31 (r 32 (r 37 (c107 z) (c40 z)) (c50 z)) (c38 z))) (c22 z))) (c182 z))
lemma c323 : Ban A (34359738432,8226) := (r 34 (r 0 (c278 z) (r 29 (c321 z) (r 30 (r 32 (c51 z) (r 26 (r 7 (c53 z) (r 33 (c57 z) (r 8 (r 9 (c71 z) (r 39 (c175 z) (r 12 (r 25 (r 27 (r 47 (r 38 (c174 z) (r 10 (c264 z) (c78 z))) (c12 z)) (c10 z)) (c4 z)) (c98 z)))) (c226 z)))) (c6 z))) (c322 z)))) (c318 z))
lemma c324 : Ban A (51539607808,64) := (r 7 (c63 z) (r 33 (c73 z) (c56 z)))
lemma c325 : Ban A (0,8589942882) := (r 7 (r 34 (r 31 (c65 z) (r 0 (c191 z) (r 26 (r 32 (r 25 (c7 z) (r 41 (c0 z) (r 38 (r 39 (c175 z) (r 12 (r 37 (c184 z) (c44 z)) (c98 z))) (c172 z)))) (c48 z)) (c58 z)))) (c318 z)) (c56 z))
lemma c326 : Ban A (0,536879616) := (r 36 (r 10 (r 38 (r 12 (c96 z) (r 39 (c175 z) (c98 z))) (c264 z)) (c78 z)) (c82 z))
lemma c327 : Ban A (0,8589942880) := (r 30 (r 34 (r 1 (r 3 (r 7 (r 31 (c65 z) (c268 z)) (c56 z)) (c241 z)) (c325 z)) (c318 z)) (c46 z))
lemma c328 : Ban A (34359738368,8224) := (r 29 (c321 z) (r 9 (r 33 (c75 z) (r 6 (r 1 (r 34 (r 2 (c15 z) (r 8 (c71 z) (r 28 (c17 z) (r 3 (r 31 (c261 z) (r 4 (r 30 (c31 z) (r 37 (r 39 (c175 z) (r 12 (r 38 (c184 z) (r 41 (c0 z) (c151 z))) (c98 z))) (c44 z))) (c38 z))) (c22 z))))) (c318 z)) (c323 z)) (c327 z))) (c326 z)))
lemma c329 : Ban A (64,8589942816) := (r 35 (c328 z) (r 8 (r 34 (r 7 (c63 z) (r 26 (r 9 (r 29 (c279 z) (r 3 (r 31 (c261 z) (r 4 (r 30 (c31 z) (r 0 (c278 z) (c293 z))) (c38 z))) (c28 z))) (c76 z)) (c60 z))) (c318 z)) (c74 z)))
lemma c330 : Ban A (8589934592,3221233824) := (r 4 (r 8 (r 35 (c73 z) (r 34 (r 28 (c209 z) (r 3 (r 9 (c69 z) (r 29 (r 2 (c21 z) (r 37 (r 39 (c175 z) (r 12 (r 38 (c184 z) (r 41 (c0 z) (c146 z))) (c98 z))) (c44 z))) (c326 z))) (c34 z))) (c66 z))) (c62 z)) (c38 z))
lemma c331 : Ban A (64,8224) := (r 0 (c278 z) (r 33 (r 26 (c57 z) (r 32 (r 30 (c51 z) (r 7 (c55 z) (r 31 (r 35 (c328 z) (r 4 (r 34 (r 1 (r 2 (c15 z) (r 8 (c67 z) (r 9 (r 29 (c279 z) (c26 z)) (c72 z)))) (c235 z)) (c318 z)) (c232 z))) (c330 z)))) (c6 z))) (c329 z)))
lemma c332 : Ban A (7516192768,34359746624) := (r 0 (c278 z) (r 34 (r 8 (c67 z) (r 9 (r 29 (c279 z) (r 2 (r 1 (c15 z) (r 7 (c65 z) (r 26 (r 25 (c7 z) (r 39 (c175 z) (r 12 (r 36 (r 38 (c96 z) (r 41 (c0 z) (c172 z))) (c287 z)) (c98 z)))) (c54 z)))) (c26 z))) (c72 z))) (c288 z)))
lemma c333 : Ban A (0,8224) := (r 6 (c331 z) (r 35 (c328 z) (r 32 (r 30 (r 31 (c332 z) (r 4 (r 3 (c268 z) (r 29 (r 37 (r 39 (c175 z) (r 10 (c88 z) (r 12 (r 38 (c184 z) (r 36 (r 9 (c81 z) (r 8 (r 34 (r 33 (r 26 (c119 z) (r 7 (c63 z) (c54 z))) (c195 z)) (c318 z)) (c72 z))) (c250 z))) (c98 z)))) (c44 z)) (c28 z))) (c38 z))) (c46 z)) (c48 z))))
lemma c334 : Ban A (17179869216,40802189384) := (r 2 (r 28 (c19 z) (r 4 (r 37 (c39 z) (c108 z)) (c274 z))) (c24 z))
lemma c335 : Ban A (1610612736,36507230208) := (r 5 (r 6 (c45 z) (r 34 (r 32 (c49 z) (r 3 (r 4 (c31 z) (r 37 (r 2 (c21 z) (r 9 (c279 z) (r 28 (c33 z) (r 41 (c0 z) (r 38 (r 39 (c175 z) (r 12 (c184 z) (c98 z))) (c150 z)))))) (c42 z))) (c334 z))) (c298 z))) (c333 z))
lemma c336 : Ban A (1610612736,2147491840) := (r 39 (c175 z) (r 12 (r 0 (c277 z) (r 5 (r 32 (c49 z) (r 25 (r 34 (r 35 (r 1 (c186 z) (r 27 (r 6 (c45 z) (r 38 (r 47 (c174 z) (c12 z)) (c273 z))) (c10 z))) (c335 z)) (c318 z)) (c4 z))) (c333 z))) (c98 z)))
lemma c337 : Ban A (34896609280,2147491904) := (r 5 (r 3 (c27 z) (r 30 (c336 z) (r 4 (r 34 (r 8 (c324 z) (r 7 (r 39 (c175 z) (r 12 (r 9 (c279 z) (r 33 (r 38 (c137 z) (c273 z)) (c70 z))) (c98 z))) (c62 z))) (c318 z)) (c32 z)))) (c319 z))
lemma c338 : Ban A (34896609280,2147491840) := (r 3 (c27 z) (r 30 (c336 z) (r 4 (r 5 (r 6 (r 39 (c175 z) (r 12 (r 0 (c277 z) (r 32 (c47 z) (r 26 (r 34 (r 38 (c145 z) (r 10 (c248 z) (r 37 (c39 z) (r 11 (r 36 (c91 z) (c250 z)) (c86 z))))) (c318 z)) (c6 z)))) (c98 z))) (c337 z)) (c321 z)) (c32 z))))
lemma c339 : Ban A (8589934688,1) := (r 26 (c57 z) (r 32 (c47 z) (c6 z)))
lemma c340 : Ban A (536870928,35433488384) := (r 34 (r 28 (c209 z) (r 3 (r 2 (c21 z) (r 1 (r 39 (c175 z) (r 12 (r 9 (c279 z) (r 33 (r 0 (c278 z) (r 5 (r 6 (c339 z) (r 8 (r 7 (c63 z) (r 26 (r 32 (r 38 (c167 z) (r 10 (c248 z) (r 37 (c39 z) (r 11 (r 36 (c91 z) (c250 z)) (c86 z))))) (c52 z)) (c54 z))) (c72 z))) (c333 z))) (c76 z))) (c98 z))) (c14 z))) (c34 z))) (c298 z))
lemma c341 : Ban A (536870912,2147491840) := (r 9 (c279 z) (r 35 (c338 z) (r 33 (r 0 (c277 z) (r 5 (r 6 (c339 z) (r 8 (r 34 (r 7 (c63 z) (r 30 (c336 z) (r 4 (c340 z) (r 28 (r 1 (c17 z) (r 37 (r 39 (c175 z) (r 12 (r 38 (c184 z) (r 41 (c0 z) (r 25 (r 32 (r 26 (c7 z) (c54 z)) (c52 z)) (c172 z)))) (c98 z))) (c42 z))) (c36 z))))) (c318 z)) (c72 z))) (c333 z))) (c76 z))))
lemma c342 : Ban A (8589934604,2147491840) := (r 39 (c175 z) (r 12 (r 35 (c23 z) (r 29 (c21 z) (r 0 (c269 z) (r 9 (r 8 (c69 z) (r 7 (r 26 (c59 z) (r 25 (r 34 (r 1 (c15 z) (r 27 (r 47 (r 38 (c174 z) (r 10 (c264 z) (r 28 (c19 z) (r 5 (r 32 (r 30 (c49 z) (r 4 (r 37 (c39 z) (r 11 (r 36 (c91 z) (c84 z)) (c86 z))) (c36 z))) (c6 z)) (c333 z))))) (c12 z)) (c10 z))) (c297 z)) (c2 z))) (c62 z))) (c326 z))))) (c98 z)))
lemma c343 : Ban A (0,36507230208) := (r 29 (c341 z) (r 2 (r 3 (r 34 (r 28 (c19 z) (r 5 (r 33 (c342 z) (r 6 (r 30 (c45 z) (r 4 (r 39 (c175 z) (r 12 (r 0 (c277 z) (r 7 (c316 z) (r 26 (r 38 (c149 z) (r 10 (c264 z) (r 37 (c39 z) (r 11 (r 36 (c91 z) (c84 z)) (c86 z))))) (c60 z)))) (c98 z))) (c36 z))) (c195 z))) (c333 z))) (c298 z)) (c28 z)) (c26 z)))
lemma c344 : Ban A (67108864,275951657040) := (r 0 (c278 z) (r 28 (r 5 (r 34 (r 1 (c17 z) (r 32 (r 25 (c7 z) (r 41 (c0 z) (c172 z))) (c52 z))) (c307 z)) (c46 z)) (c36 z)))
lemma c345 : Ban A (68719476736,2147491840) := (r 29 (c341 z) (r 9 (r 35 (r 8 (c71 z) (r 5 (r 0 (c277 z) (r 7 (r 6 (c316 z) (r 39 (c175 z) (r 12 (r 38 (c96 z) (r 33 (c75 z) (r 26 (r 10 (c79 z) (r 11 (c91 z) (r 37 (r 4 (c39 z) (r 30 (r 32 (c49 z) (r 3 (c270 z) (r 2 (r 28 (r 34 (c19 z) (c318 z)) (c30 z)) (c22 z)))) (c344 z))) (c86 z)))) (c58 z)))) (c98 z)))) (c62 z))) (c333 z))) (c343 z)) (c326 z)))
lemma c346 : Ban A (1073741856,139854872640) := (r 32 (c49 z) (r 3 (r 4 (c31 z) (c42 z)) (c108 z)))
lemma c347 : Ban A (0,2147491840) := (r 29 (c341 z) (r 36 (c345 z) (r 10 (r 39 (c175 z) (r 37 (c88 z) (r 4 (r 34 (r 28 (c181 z) (r 35 (r 11 (c87 z) (r 12 (r 5 (r 0 (c277 z) (r 9 (r 8 (c71 z) (r 7 (r 6 (c316 z) (r 33 (c75 z) (r 26 (r 30 (c346 z) (r 32 (r 38 (r 1 (c167 z) (c182 z)) (c95 z)) (c52 z))) (c58 z)))) (c62 z))) (c82 z))) (c333 z)) (c92 z))) (c343 z))) (c318 z)) (c42 z)))) (c84 z))))
lemma c348 : Ban A (47244640256,8192) := (r 5 (r 9 (c75 z) (r 29 (r 31 (r 4 (c37 z) (c303 z)) (c338 z)) (c326 z))) (c328 z))
lemma c349 : Ban A (0,1073750080) := (r 31 (r 34 (r 8 (c67 z) (r 32 (r 7 (c65 z) (r 33 (r 35 (c348 z) (r 9 (r 5 (r 4 (c37 z) (r 28 (r 2 (c19 z) (r 29 (r 10 (c77 z) (r 37 (c43 z) (r 11 (r 39 (c175 z) (r 12 (r 26 (r 38 (c93 z) (c344 z)) (c54 z)) (c98 z))) (c86 z)))) (c26 z))) (c36 z))) (c46 z)) (c72 z))) (c56 z))) (c52 z))) (c318 z)) (c347 z))
lemma c350 : Ban A (18522046464,137438953472) := (r 1 (c17 z) (r 2 (c19 z) (r 3 (c33 z) (r 4 (c35 z) (r 5 (r 6 (c45 z) (r 31 (r 7 (c65 z) (r 8 (c67 z) (r 32 (c49 z) (c125 z)))) (c42 z))) (c40 z))))))
lemma c351 : Ban A (0,34359746624) := (r 31 (r 34 (r 7 (c65 z) (r 8 (c67 z) (r 9 (r 29 (c279 z) (r 5 (r 30 (r 32 (c49 z) (r 37 (c43 z) (r 1 (r 2 (c15 z) (c26 z)) (c131 z)))) (c349 z)) (c333 z))) (c72 z)))) (c291 z)) (c343 z))
lemma c352 : Ban A (0,8256) := (r 5 (r 31 (r 4 (c37 z) (r 30 (r 37 (c43 z) (r 34 (r 28 (c350 z) (r 3 (r 7 (c65 z) (r 33 (r 35 (r 9 (c75 z) (r 29 (c27 z) (c326 z))) (c351 z)) (c56 z))) (c30 z))) (c318 z))) (c349 z))) (c347 z)) (c333 z))
lemma c353 : Ban A (0,8192) := (r 6 (r 31 (r 34 (r 33 (r 0 (c278 z) (r 5 (c339 z) (c333 z))) (c261 z)) (c318 z)) (c347 z)) (c352 z))
lemma c354 : Ban A (85966455420,137438953472) := (r 10 (c79 z) (r 11 (r 39 (c89 z) (c141 z)) (c86 z)))
lemma c355 : Ban A (17246978672,172335562752) := (r 2 (r 3 (r 36 (c354 z) (r 10 (r 39 (c175 z) (r 11 (c87 z) (r 12 (r 31 (c37 z) (r 13 (r 41 (c0 z) (c99 z)) (c343 z))) (c92 z)))) (c84 z))) (c28 z)) (c26 z))
lemma c356 : Ban A (17179869248,180388626432) := (r 9 (r 8 (r 7 (c63 z) (r 26 (r 31 (c261 z) (r 5 (r 4 (r 29 (r 10 (c77 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 36 (c81 z) (r 38 (r 14 (c102 z) (r 40 (c103 z) (c121 z))) (c97 z))))) (c343 z))) (c355 z)) (c42 z)) (c44 z))) (c60 z))) (c74 z)) (c76 z))
lemma c357 : Ban A (34896609792,8589934592) := (r 2 (c25 z) (r 3 (c27 z) (r 8 (c71 z) (r 10 (c77 z) (r 36 (c81 z) (c114 z))))))
lemma c358 : Ban A (0,69256347648) := (r 10 (r 39 (c175 z) (r 11 (c87 z) (r 12 (r 13 (r 41 (c0 z) (c99 z)) (c353 z)) (c92 z)))) (c84 z))
lemma c359 : Ban A (17179869760,146028888064) := (r 31 (c261 z) (r 5 (r 35 (r 8 (c71 z) (r 7 (r 0 (r 4 (r 29 (c357 z) (r 28 (c181 z) (r 30 (c45 z) (r 1 (r 36 (r 10 (c79 z) (r 11 (r 39 (c175 z) (r 25 (c166 z) (c218 z))) (c86 z))) (c358 z)) (c182 z))))) (c42 z)) (c316 z)) (c226 z))) (c356 z)) (c44 z)))
lemma c360 : Ban A (0,137975824896) := (r 13 (r 10 (r 39 (c175 z) (r 11 (c87 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 40 (c103 z) (c129 z))) (c94 z)))))) (c78 z)) (c326 z))
lemma c361 : Ban A (536871936,0) := (r 39 (c175 z) (r 11 (c87 z) (r 36 (c83 z) (r 12 (r 13 (r 41 (c0 z) (c99 z)) (c353 z)) (c92 z)))))
lemma c362 : Ban A (17179869248,146028888064) := (r 31 (c261 z) (r 4 (r 5 (r 9 (c359 z) (r 29 (r 10 (c361 z) (r 11 (r 35 (r 36 (r 39 (c175 z) (r 26 (c135 z) (r 7 (r 8 (c63 z) (c70 z)) (c60 z)))) (c80 z)) (c356 z)) (c86 z))) (c360 z))) (c44 z)) (c42 z)))
lemma c363 : Ban A (51875151952,8589934592) := (r 30 (c35 z) (r 37 (r 5 (c39 z) (r 1 (c17 z) (r 29 (r 9 (c357 z) (r 10 (c361 z) (r 36 (r 31 (c261 z) (r 0 (c253 z) (c293 z))) (c80 z)))) (c181 z)))) (c362 z)))
lemma c364 : Ban A (52076478464,268435464) := (r 4 (r 30 (r 1 (c105 z) (r 2 (c25 z) (c14 z))) (c34 z)) (c30 z))
lemma c365 : Ban A (17716740160,8589934592) := (r 37 (r 39 (c175 z) (r 11 (c90 z) (r 31 (c261 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 36 (r 9 (c81 z) (r 35 (r 10 (c361 z) (r 8 (r 3 (c262 z) (r 28 (r 7 (c63 z) (r 26 (r 4 (c363 z) (r 5 (r 30 (c45 z) (c32 z)) (c38 z))) (c60 z))) (c364 z))) (c70 z))) (c76 z))) (c92 z)))) (c341 z))))) (c362 z))
lemma c366 : Ban A (17448304704,8589934592) := (r 2 (c19 z) (r 29 (c365 z) (r 3 (r 4 (c29 z) (r 31 (c261 z) (r 5 (r 35 (r 37 (r 39 (c175 z) (r 10 (c88 z) (r 8 (c262 z) (r 7 (r 0 (r 25 (r 1 (c17 z) (r 13 (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 32 (c47 z) (r 40 (c103 z) (r 26 (c1 z) (c173 z))))) (c94 z))))) (c347 z))) (c218 z)) (c316 z)) (c62 z))))) (c362 z)) (c26 z)) (c38 z)))) (c22 z))))
lemma c367 : Ban A (64,2415919120) := (r 5 (r 30 (c45 z) (c36 z)) (c38 z))
lemma c368 : Ban A (34359738392,1110517498144) := (r 2 (c23 z) (r 30 (c31 z) (r 41 (c0 z) (c160 z))))
lemma c369 : Ban A (51539607616,8589934592) := (r 37 (r 39 (c175 z) (r 10 (c88 z) (r 29 (c365 z) (r 9 (r 8 (c71 z) (r 28 (c366 z) (r 31 (c261 z) (r 4 (r 5 (c39 z) (r 13 (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 40 (c103 z) (r 3 (c368 z) (r 30 (r 7 (r 26 (c53 z) (r 32 (c51 z) (r 1 (c241 z) (c173 z)))) (c226 z)) (c34 z))))) (c94 z))))) (c347 z))) (c367 z))))) (c78 z))))) (c362 z))
lemma c370 : Ban A (17179869248,8589934592) := (r 35 (c369 z) (r 8 (r 7 (c63 z) (r 26 (r 29 (c365 z) (r 3 (r 28 (c366 z) (r 31 (c261 z) (r 4 (r 30 (c31 z) (r 37 (r 5 (c39 z) (r 0 (r 32 (c5 z) (c50 z)) (c293 z))) (c362 z))) (c367 z)))) (c28 z))) (c60 z))) (c74 z)))
lemma c371 : Ban A (8,37849399840) := (r 6 (r 13 (r 37 (r 39 (c175 z) (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 40 (c103 z) (r 2 (r 10 (c88 z) (r 29 (c21 z) (c78 z))) (c154 z)))) (c94 z)))))) (c44 z)) (c331 z)) (c46 z))
lemma c372 : Ban A (17179869272,2147483648) := (r 33 (r 28 (c29 z) (r 7 (c55 z) (r 8 (r 9 (c69 z) (r 30 (c31 z) (r 35 (c73 z) (r 5 (r 0 (r 37 (c39 z) (r 29 (r 10 (c361 z) (r 11 (r 25 (r 36 (r 39 (c175 z) (r 1 (c166 z) (r 2 (c21 z) (c14 z)))) (c80 z)) (c205 z)) (c86 z))) (c360 z))) (c339 z)) (c371 z))))) (c62 z)))) (c370 z))
lemma c373 : Ban A (17179869248,2147483664) := (r 28 (r 1 (c17 z) (r 13 (r 37 (r 39 (c175 z) (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 33 (r 26 (c57 z) (r 5 (r 32 (c47 z) (r 40 (c103 z) (c173 z))) (c38 z))) (c370 z))) (c94 z)))))) (c42 z)) (c347 z))) (c367 z))
lemma c374 : Ban A (17179869248,2147483648) := (r 33 (r 26 (c57 z) (r 4 (r 3 (c372 z) (r 7 (c55 z) (r 8 (r 35 (c73 z) (r 28 (c209 z) (r 30 (r 32 (c51 z) (r 0 (r 25 (r 5 (c45 z) (r 37 (c126 z) (c44 z))) (c8 z)) (c6 z))) (c34 z)))) (c62 z)))) (c373 z))) (c370 z))
lemma c375 : Ban A (274877906944,4362076162) := (r 0 (r 13 (r 14 (c102 z) (r 40 (c103 z) (r 41 (c0 z) (c173 z)))) (c278 z)) (c6 z))
lemma c376 : Ban A (68719476736,34359738632) := (r 9 (r 29 (c81 z) (c28 z)) (c72 z))
lemma c377 : Ban A (17179869248,137707388936) := (r 33 (r 30 (r 5 (c45 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 32 (c51 z) (r 26 (c57 z) (r 1 (c241 z) (r 38 (c375 z) (r 36 (r 31 (r 8 (c67 z) (r 35 (r 9 (c75 z) (r 2 (r 29 (c25 z) (r 10 (r 11 (r 39 (c175 z) (c87 z)) (c94 z)) (c78 z))) (c14 z))) (c376 z))) (c374 z)) (c97 z)))))))) (c331 z))) (c34 z)) (c362 z))
lemma c378 : Ban A (42949672968,137438953472) := (r 29 (c27 z) (r 9 (c75 z) (c360 z)))
lemma c379 : Ban A (17179869264,268435488) := (r 31 (r 8 (c67 z) (r 37 (c41 z) (r 3 (r 33 (r 35 (c378 z) (r 9 (r 7 (c55 z) (r 30 (c31 z) (r 1 (r 2 (c15 z) (r 29 (r 10 (c77 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 36 (c81 z) (r 38 (r 14 (c102 z) (r 40 (c103 z) (c121 z))) (c97 z))))) (c331 z))) (c26 z))) (c235 z)))) (c72 z))) (c370 z)) (c377 z)))) (c374 z))
lemma c380 : Ban A (17179869248,268435488) := (r 31 (r 8 (c67 z) (r 4 (c379 z) (r 37 (r 39 (c175 z) (r 10 (c88 z) (r 30 (r 13 (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 33 (r 26 (c57 z) (r 32 (c51 z) (r 40 (c103 z) (r 1 (r 35 (c242 z) (r 9 (r 2 (c15 z) (r 29 (r 36 (c81 z) (c92 z)) (c26 z))) (c72 z))) (c173 z))))) (c370 z))) (c94 z))))) (c331 z)) (c36 z)))) (c40 z)))) (c374 z))
lemma c381 : Ban A (17179869248,268435456) := (r 5 (r 31 (r 4 (c37 z) (r 30 (c45 z) (c36 z))) (c374 z)) (c380 z))
lemma c382 : Ban A (17179869248,34359738368) := (r 31 (r 8 (c67 z) (r 9 (r 28 (r 2 (c19 z) (r 29 (r 10 (c77 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 36 (c81 z) (r 38 (r 14 (c102 z) (r 3 (r 4 (c29 z) (r 30 (c33 z) (r 5 (r 37 (c43 z) (r 40 (c103 z) (c121 z))) (c232 z)))) (c24 z))) (c97 z))))) (c353 z))) (c26 z))) (c381 z)) (c72 z))) (c374 z))
lemma c383 : Ban A (45097156704,0) := (r 37 (c43 z) (r 3 (c378 z) (r 4 (c37 z) (r 30 (c45 z) (c32 z)))))
lemma c384 : Ban A (2147483712,1073742246) := (r 34 (r 4 (r 35 (r 29 (r 3 (c27 z) (r 37 (c41 z) (c118 z))) (c322 z)) (c235 z)) (c232 z)) (c16 z))
lemma c385 : Ban A (17179869248,0) := (r 28 (r 1 (c17 z) (r 13 (r 33 (r 7 (c55 z) (r 31 (r 8 (c67 z) (r 35 (r 5 (c383 z) (r 2 (c19 z) (r 30 (r 4 (c35 z) (r 37 (r 39 (c175 z) (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 26 (c57 z) (r 32 (c51 z) (r 40 (c103 z) (c173 z))))) (c94 z)))))) (c40 z))) (c384 z)))) (c382 z))) (c374 z))) (c370 z)) (c353 z))) (c381 z))
lemma c386 : Ban A (274877906944,33554435) := (r 13 (r 14 (c102 z) (r 40 (c103 z) (r 41 (c0 z) (c170 z)))) (c353 z))
lemma c387 : Ban A (39728447488,194) := (r 5 (c49 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 26 (r 25 (c7 z) (r 0 (c5 z) (r 38 (c386 z) (r 11 (r 39 (c175 z) (r 37 (c90 z) (r 34 (r 28 (c350 z) (r 33 (r 9 (c75 z) (r 29 (r 3 (c378 z) (c364 z)) (c156 z))) (c56 z))) (c187 z)))) (c94 z))))) (c54 z)))) (c328 z)))
lemma c388 : Ban A (51539607552,34) := (r 6 (c385 z) (r 30 (r 32 (r 7 (r 31 (c65 z) (r 37 (r 39 (c175 z) (r 11 (c90 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 10 (c88 z) (r 4 (r 28 (c35 z) (r 3 (c268 z) (r 29 (c364 z) (r 9 (r 33 (c75 z) (r 0 (c191 z) (r 25 (r 26 (c7 z) (c58 z)) (c386 z)))) (c78 z))))) (c38 z))) (c94 z)))) (c328 z)))) (c44 z))) (c387 z)) (c48 z)) (c46 z)))
lemma c389 : Ban A (51539607552,32) := (r 6 (c385 z) (r 30 (r 1 (r 3 (r 31 (r 7 (c65 z) (r 4 (c31 z) (r 37 (r 39 (c175 z) (r 10 (c88 z) (r 33 (c242 z) (c56 z)))) (c40 z)))) (c268 z)) (c241 z)) (c388 z)) (c46 z)))
lemma c390 : Ban A (17179869192,32) := (r 6 (c385 z) (r 31 (r 30 (r 4 (c31 z) (r 37 (r 0 (c267 z) (r 13 (r 39 (c175 z) (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 7 (c65 z) (r 26 (r 32 (r 25 (c7 z) (r 40 (c103 z) (r 1 (r 8 (c67 z) (r 35 (c389 z) (r 9 (r 36 (r 29 (c81 z) (r 2 (c15 z) (c26 z))) (c92 z)) (c72 z)))) (c170 z)))) (c48 z)) (c54 z)))) (c94 z)))))) (c333 z))) (c40 z))) (c46 z)) (c268 z)))
lemma c391 : Ban A (19327352832,34359738376) := (r 8 (c67 z) (r 9 (r 29 (r 10 (c77 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 36 (c81 z) (r 38 (r 14 (c102 z) (r 4 (r 37 (c41 z) (r 40 (c103 z) (c121 z))) (c274 z))) (c97 z))))) (c279 z))) (c28 z)) (c72 z)))
lemma c392 : Ban A (17179869184,32) := (r 6 (c385 z) (r 35 (c389 z) (r 3 (c390 z) (r 30 (r 32 (r 31 (c391 z) (r 37 (r 39 (c175 z) (r 11 (c90 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 36 (r 8 (r 7 (c63 z) (r 4 (r 33 (r 26 (c119 z) (c54 z)) (c195 z)) (c274 z))) (c376 z)) (c92 z)))) (c333 z)))) (c44 z))) (c48 z)) (c46 z)))))
lemma c393 : Ban A (17179869184,36507222024) := (r 6 (c374 z) (r 2 (r 28 (c19 z) (r 5 (r 30 (r 32 (c49 z) (r 4 (r 37 (c39 z) (c108 z)) (c274 z))) (c34 z)) (c392 z))) (c24 z)))
lemma c394 : Ban A (60666413200,0) := (r 5 (r 10 (c361 z) (r 37 (c39 z) (r 11 (r 9 (c75 z) (r 36 (r 39 (c175 z) (c128 z)) (c80 z))) (c86 z)))) (c389 z))
lemma c395 : Ban A (52076478608,0) := (r 2 (c25 z) (r 3 (c27 z) (r 8 (c63 z) (r 10 (c361 z) (r 33 (c394 z) (r 9 (r 36 (c81 z) (c114 z)) (c70 z)))))))
lemma c396 : Ban A (17179869200,2147483656) := (r 35 (r 6 (c374 z) (r 8 (c324 z) (r 7 (r 29 (c395 z) (r 28 (c181 z) (r 5 (r 37 (c39 z) (r 30 (c346 z) (c34 z))) (c392 z)))) (c62 z)))) (c393 z))
lemma c397 : Ban A (17179869184,2147483658) := (r 6 (c374 z) (r 35 (r 8 (c324 z) (r 7 (r 13 (r 4 (c396 z) (r 37 (r 39 (c175 z) (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 5 (r 30 (r 32 (c49 z) (r 40 (c103 z) (r 26 (r 33 (c59 z) (r 9 (r 28 (r 2 (c19 z) (r 29 (r 36 (c81 z) (c92 z)) (c22 z))) (c30 z)) (c70 z))) (c173 z)))) (c32 z)) (c392 z))) (c94 z)))))) (c42 z))) (c347 z)) (c62 z))) (c393 z)))
lemma c398 : Ban A (19327352832,8) := (r 5 (r 4 (c37 z) (r 28 (r 30 (r 37 (c43 z) (c350 z)) (c32 z)) (c30 z))) (c392 z))
lemma c399 : Ban A (17179869184,8) := (r 31 (c398 z) (r 4 (c396 z) (r 1 (r 28 (c17 z) (c30 z)) (c397 z))))
lemma c400 : Ban A (279239983104,2) := (r 25 (c7 z) (r 0 (c5 z) (c386 z)))
lemma c401 : Ban A (42949672968,1024) := (r 9 (c75 z) (r 29 (c27 z) (c78 z)))
lemma c402 : Ban A (361045688320,1024) := (r 6 (c385 z) (r 1 (c17 z) (r 3 (r 30 (c33 z) (r 32 (r 26 (c400 z) (r 7 (r 8 (c63 z) (r 33 (r 35 (c401 z) (r 9 (r 2 (c19 z) (r 29 (c81 z) (c26 z))) (c72 z))) (c58 z))) (c54 z))) (c52 z))) (c399 z))))
lemma c403 : Ban A (69256347656,1140582268992) := (r 2 (c21 z) (r 9 (c81 z) (r 41 (c0 z) (c159 z))))
lemma c404 : Ban A (360777252864,40802190336) := (r 13 (r 14 (c102 z) (r 40 (c103 z) (r 28 (c402 z) (r 6 (c374 z) (r 3 (r 29 (c403 z) (r 2 (r 1 (c15 z) (r 41 (c0 z) (r 26 (r 33 (r 7 (c59 z) (r 9 (r 8 (c69 z) (c62 z)) (c78 z))) (c195 z)) (c173 z)))) (c26 z))) (c393 z)))))) (c343 z))
lemma c405 : Ban A (17179869184,2147483664) := (r 3 (r 37 (r 39 (c175 z) (r 11 (c90 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 5 (r 36 (r 10 (c88 z) (r 28 (c402 z) (r 30 (r 32 (c49 z) (r 35 (r 2 (c23 z) (r 6 (c373 z) (r 8 (c262 z) (r 14 (c102 z) (r 33 (c401 z) (r 40 (c103 z) (c164 z))))))) (c404 z))) (c36 z)))) (c92 z)) (c38 z)) (c94 z)))) (c347 z)))) (c42 z)) (c399 z))
lemma c406 : Ban A (17179869184,142270792064) := (r 6 (c385 z) (r 9 (r 33 (r 35 (c75 z) (r 1 (r 2 (c15 z) (c26 z)) (c131 z))) (c56 z)) (c360 z)))
lemma c407 : Ban A (536871424,137438953472) := (r 10 (c77 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 36 (c81 z) (r 38 (r 14 (c102 z) (r 40 (c103 z) (c121 z))) (c97 z))))) (c279 z)))
lemma c408 : Ban A (17179869184,16) := (r 5 (r 31 (r 37 (c43 z) (r 8 (c67 z) (r 3 (r 6 (c385 z) (r 7 (c65 z) (r 33 (r 35 (c378 z) (r 9 (r 29 (c407 z) (r 2 (r 28 (c19 z) (r 30 (r 32 (c49 z) (c406 z)) (c36 z))) (c26 z))) (c72 z))) (c56 z)))) (c399 z)))) (c405 z)) (c392 z))
lemma c409 : Ban A (17179869184,34896609280) := (r 2 (r 3 (r 4 (r 5 (r 37 (c39 z) (r 9 (r 36 (r 10 (c79 z) (r 11 (r 6 (c382 z) (r 33 (r 39 (c175 z) (r 7 (c134 z) (r 8 (c69 z) (r 31 (c37 z) (c62 z))))) (c195 z))) (c86 z))) (c358 z)) (c360 z))) (c390 z)) (c408 z)) (c28 z)) (c26 z))
lemma c410 : Ban A (17179869184,536870912) := (r 3 (r 4 (r 28 (c29 z) (r 35 (r 30 (c31 z) (r 1 (r 5 (r 37 (c39 z) (r 9 (r 36 (r 10 (c79 z) (r 11 (r 6 (c385 z) (r 33 (c378 z) (r 26 (r 32 (r 39 (c175 z) (c163 z)) (c52 z)) (c58 z)))) (c86 z))) (c358 z)) (c360 z))) (c392 z)) (c182 z))) (c409 z))) (c408 z)) (c399 z))
lemma c411 : Ban A (17179869184,0) := (r 6 (c385 z) (r 3 (r 29 (r 2 (c21 z) (r 4 (r 28 (c29 z) (r 1 (r 10 (c361 z) (r 5 (r 37 (c39 z) (r 11 (r 30 (c31 z) (r 32 (r 9 (c407 z) (r 36 (r 39 (c175 z) (r 26 (c163 z) (r 7 (r 35 (c27 z) (r 8 (c63 z) (c72 z))) (c54 z)))) (c80 z))) (c52 z))) (c86 z))) (c392 z))) (c14 z))) (c408 z))) (c410 z)) (c399 z)))
lemma c412 : Ban A (536871424,0) := (r 37 (r 39 (c175 z) (r 11 (c90 z) (r 36 (c81 z) (r 12 (r 13 (r 41 (c0 z) (c99 z)) (c279 z)) (c92 z))))) (c407 z))
lemma c413 : Ban A (275414777856,34359738608) := (r 26 (r 32 (r 1 (r 34 (c392 z) (r 30 (r 3 (c284 z) (r 2 (r 28 (c13 z) (c30 z)) (c24 z))) (c46 z))) (c400 z)) (c48 z)) (c54 z))
lemma c414 : Ban A (137975824384,34359738496) := (r 13 (r 39 (c175 z) (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 34 (c411 z) (r 31 (r 4 (c41 z) (r 5 (c43 z) (r 6 (r 9 (c412 z) (r 33 (r 26 (c57 z) (r 30 (r 32 (c51 z) (r 40 (c103 z) (r 1 (r 3 (c284 z) (r 2 (r 28 (c13 z) (c30 z)) (c24 z))) (c173 z)))) (c232 z))) (c76 z))) (c413 z)))) (c66 z)))) (c94 z)))))) (c353 z))
lemma c415 : Ban A (137975824384,34359738368) := (r 7 (r 9 (c412 z) (r 34 (c411 z) (r 6 (r 33 (c55 z) (c76 z)) (c283 z)))) (c414 z))
lemma c416 : Ban A (1342177344,2147483648) := (r 4 (c35 z) (r 5 (c45 z) (c38 z)))
lemma c417 : Ban A (137975824576,0) := (r 35 (r 3 (c27 z) (r 9 (c412 z) (r 33 (c55 z) (r 8 (r 31 (c61 z) (r 2 (c25 z) (r 34 (c365 z) (r 28 (r 30 (c416 z) (r 4 (r 5 (c39 z) (r 1 (r 32 (c130 z) (c50 z)) (c16 z))) (c32 z))) (c20 z))))) (c70 z))))) (c415 z))
lemma c418 : Ban A (137975824544,0) := (r 31 (c43 z) (r 4 (c39 z) (r 34 (c405 z) (r 8 (r 35 (r 33 (c73 z) (r 9 (c412 z) (r 6 (c417 z) (c272 z)))) (c415 z)) (c68 z)))))
lemma c419 : Ban A (137975824512,0) := (r 35 (r 2 (c25 z) (r 3 (c27 z) (r 34 (c411 z) (r 28 (r 5 (c418 z) (r 6 (c417 z) (r 30 (r 4 (c35 z) (r 13 (r 39 (c175 z) (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 40 (c103 z) (r 26 (r 31 (r 8 (c61 z) (r 9 (c412 z) (r 33 (c59 z) (c70 z)))) (c38 z)) (c165 z)))) (c94 z)))))) (c353 z))) (c46 z)))) (c20 z))))) (c415 z))
lemma c420 : Ban A (137975824384,0) := (r 35 (r 2 (c25 z) (r 3 (c27 z) (r 7 (c419 z) (r 34 (c411 z) (r 31 (r 4 (c41 z) (r 5 (c43 z) (r 13 (r 39 (c175 z) (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 8 (r 33 (c73 z) (r 40 (c103 z) (c161 z))) (c64 z))) (c94 z)))))) (c353 z)))) (c66 z)))))) (c415 z))
lemma c421 : Ban A (1610612816,0) := (r 9 (c412 z) (r 28 (c35 z) (r 5 (c45 z) (r 34 (c379 z) (r 2 (r 35 (c25 z) (r 33 (r 26 (c57 z) (r 32 (c51 z) (r 0 (r 1 (r 10 (c361 z) (r 37 (c420 z) (r 11 (r 25 (r 36 (r 39 (c175 z) (c166 z)) (c80 z)) (c8 z)) (c86 z)))) (c18 z)) (c6 z)))) (c76 z))) (c20 z))))))
lemma c422 : Ban A (84020299840,8) := (r 7 (c55 z) (r 34 (c385 z) (r 8 (r 39 (c175 z) (r 2 (c140 z) (r 35 (c73 z) (c24 z)))) (c64 z))))
lemma c423 : Ban A (536870976,32) := (r 9 (c412 z) (r 10 (c361 z) (r 37 (c420 z) (r 11 (r 36 (r 31 (r 34 (c385 z) (r 4 (r 30 (c421 z) (r 28 (r 32 (r 3 (c29 z) (r 33 (c422 z) (r 8 (r 7 (c61 z) (r 0 (c213 z) (r 26 (c293 z) (c60 z)))) (c70 z)))) (c50 z)) (c204 z))) (c40 z))) (c44 z)) (c80 z)) (c86 z)))))
lemma c424 : Ban A (536870912,32) := (r 6 (c423 z) (r 9 (c412 z) (r 34 (c392 z) (r 37 (c420 z) (r 4 (r 30 (r 28 (c35 z) (r 2 (r 35 (c25 z) (r 7 (c283 z) (r 1 (r 10 (c361 z) (r 11 (r 32 (r 36 (r 39 (c175 z) (r 26 (c163 z) (c54 z))) (c80 z)) (c48 z)) (c86 z))) (c18 z)))) (c20 z))) (c46 z)) (c40 z))))))
lemma c425 : Ban A (536870912,268435472) := (r 3 (r 30 (r 34 (c408 z) (c284 z)) (c36 z)) (c30 z))
lemma c426 : Ban A (3758096384,34359738368) := (r 34 (c411 z) (r 3 (c284 z) (r 2 (r 5 (r 9 (c412 z) (r 8 (r 10 (c361 z) (r 37 (c415 z) (r 11 (r 4 (c37 z) (r 28 (r 33 (r 36 (r 39 (c175 z) (c133 z)) (c80 z)) (c76 z)) (c425 z))) (c86 z)))) (c72 z))) (c424 z)) (c24 z))))
lemma c427 : Ban A (536870912,34359738432) := (r 10 (c361 z) (r 37 (c415 z) (r 11 (r 9 (c412 z) (r 34 (c411 z) (r 7 (c283 z) (r 26 (r 31 (r 30 (c426 z) (r 32 (r 36 (r 39 (c175 z) (r 1 (c163 z) (r 2 (r 3 (c21 z) (r 5 (r 4 (c37 z) (c32 z)) (c424 z))) (c16 z)))) (c80 z)) (c52 z))) (c66 z)) (c54 z))))) (c86 z))))
lemma c428 : Ban A (536870912,34359738368) := (r 6 (r 9 (c412 z) (r 33 (r 5 (r 0 (r 10 (c361 z) (r 37 (c415 z) (r 11 (r 25 (r 36 (r 39 (c175 z) (r 1 (c166 z) (r 34 (c411 z) (r 2 (r 3 (c21 z) (r 30 (c45 z) (r 4 (r 7 (c55 z) (r 31 (c37 z) (c66 z))) (c32 z)))) (c16 z))))) (c80 z)) (c205 z)) (c86 z)))) (c339 z)) (c424 z)) (c76 z))) (c427 z))
lemma c429 : Ban A (68719479010,0) := (r 0 (r 25 (r 39 (c175 z) (c166 z)) (c218 z)) (c316 z))
lemma c430 : Ban A (103079217186,1073741832) := (r 4 (r 31 (c37 z) (r 34 (c396 z) (r 7 (r 6 (c429 z) (r 8 (r 33 (c73 z) (r 26 (r 32 (r 39 (c175 z) (c163 z)) (c52 z)) (c58 z))) (c68 z))) (c66 z)))) (c32 z))
lemma c431 : Ban A (536870912,0) := (r 34 (c411 z) (r 35 (r 5 (r 10 (c361 z) (r 37 (c420 z) (r 11 (r 2 (c25 z) (r 1 (r 9 (c412 z) (r 36 (r 3 (c27 z) (r 30 (r 6 (c45 z) (r 7 (r 28 (r 4 (c35 z) (r 31 (r 8 (c61 z) (r 33 (r 26 (c59 z) (r 32 (c49 z) (r 0 (r 25 (c109 z) (c8 z)) (c6 z)))) (c70 z))) (c42 z))) (c20 z)) (c187 z))) (c430 z))) (c80 z))) (c16 z))) (c86 z)))) (c424 z)) (c428 z)))
lemma c432 : Ban A (35433480224,268435456) := (r 34 (c411 z) (r 2 (r 3 (c23 z) (r 6 (c45 z) (r 4 (r 31 (c37 z) (r 32 (c49 z) (r 37 (c39 z) (c108 z)))) (c30 z)))) (c20 z)))
lemma c433 : Ban A (34359738368,2147483664) := (r 34 (c405 z) (r 8 (r 9 (c71 z) (r 37 (r 29 (c420 z) (r 10 (r 39 (c175 z) (c88 z)) (c78 z))) (c42 z))) (c68 z)))
lemma c434 : Ban A (1073741856,8) := (r 29 (c431 z) (r 2 (r 35 (r 28 (r 4 (c35 z) (r 31 (r 37 (c43 z) (r 9 (r 36 (r 10 (c79 z) (r 11 (r 39 (c175 z) (c127 z)) (c86 z))) (c358 z)) (c360 z))) (c433 z))) (c432 z)) (c28 z)) (c22 z)))
lemma c435 : Ban A (1073741856,256) := (r 34 (c411 z) (r 7 (r 3 (r 28 (c33 z) (r 4 (c31 z) (r 35 (c305 z) (r 33 (r 26 (c59 z) (r 32 (c49 z) (r 0 (r 25 (c109 z) (c8 z)) (c6 z)))) (c74 z))))) (c434 z)) (c64 z)))
lemma c436 : Ban A (2147483904,64) := (r 7 (c61 z) (r 34 (c67 z) (r 35 (c187 z) (r 29 (c427 z) (r 2 (r 3 (r 33 (r 9 (c69 z) (r 10 (r 36 (c113 z) (c82 z)) (c78 z))) (c56 z)) (c28 z)) (c26 z))))))
lemma c437 : Ban A (1073741856,0) := (r 3 (r 28 (c33 z) (r 34 (c411 z) (r 1 (r 2 (r 8 (r 6 (c45 z) (r 31 (c436 z) (r 7 (r 4 (c31 z) (r 37 (c117 z) (c42 z))) (c66 z)))) (c435 z)) (c20 z)) (c18 z)))) (c434 z))
lemma c438 : Ban A (0,35433480208) := (r 29 (c428 z) (r 34 (c408 z) (r 1 (r 2 (r 28 (c13 z) (c36 z)) (c26 z)) (c106 z))))
lemma c439 : Ban A (928,0) := (r 29 (c412 z) (r 35 (c71 z) (r 3 (r 30 (c437 z) (r 4 (r 28 (c29 z) (r 34 (c63 z) (r 1 (r 36 (r 10 (c79 z) (r 37 (c39 z) (r 11 (r 6 (c429 z) (r 33 (c69 z) (r 26 (r 32 (r 39 (c175 z) (c163 z)) (c52 z)) (c58 z)))) (c86 z)))) (c358 z)) (c18 z)))) (c438 z))) (c28 z))))
lemma c440 : Ban A (0,512) := (r 29 (c431 z) (r 10 (r 39 (c175 z) (r 37 (c88 z) (c360 z))) (c78 z)))
lemma c441 : Ban A (137438953488,1073741824) := (r 29 (c420 z) (r 31 (c41 z) (r 5 (c39 z) (r 6 (r 34 (c374 z) (r 8 (r 9 (r 35 (c71 z) (r 2 (r 3 (r 7 (r 32 (r 1 (c124 z) (r 28 (c29 z) (c18 z))) (c50 z)) (c66 z)) (c28 z)) (c26 z))) (c440 z)) (c68 z))) (c46 z)))))
lemma c442 : Ban A (137438953472,1073741824) := (r 4 (c441 z) (r 3 (r 34 (c411 z) (r 35 (r 39 (c175 z) (r 10 (c88 z) (r 28 (r 6 (r 31 (r 5 (c43 z) (r 32 (c107 z) (c50 z))) (c433 z)) (c306 z)) (c36 z)))) (c438 z))) (c32 z)))
lemma c443 : Ban A (275951648960,2) := (r 32 (c51 z) (r 26 (c53 z) (c375 z)))
lemma c444 : Ban A (171798691840,0) := (r 9 (r 8 (c71 z) (r 34 (c411 z) (r 31 (r 4 (c41 z) (r 28 (r 29 (c420 z) (r 30 (r 1 (c258 z) (r 39 (c175 z) (r 11 (c90 z) (r 13 (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 7 (r 6 (c443 z) (r 33 (c75 z) (r 26 (r 5 (c435 z) (r 32 (c400 z) (c48 z))) (c58 z)))) (c64 z)) (c94 z)))) (c353 z))))) (c442 z))) (c305 z))) (c68 z)))) (c440 z))
lemma c445 : Ban A (2214592640,34359738368) := (r 8 (c61 z) (r 33 (c59 z) (c74 z)))
lemma c446 : Ban A (0,1133871382640) := (r 37 (r 29 (c415 z) (r 34 (c392 z) (r 41 (c0 z) (r 26 (r 31 (r 7 (c445 z) (r 8 (r 9 (r 33 (c69 z) (c56 z)) (c440 z)) (c64 z))) (c38 z)) (c162 z))))) (c40 z))
lemma c447 : Ban A (137438953472,0) := (r 29 (c420 z) (r 35 (c444 z) (r 3 (r 30 (r 4 (c31 z) (r 5 (c437 z) (r 31 (r 13 (r 39 (c175 z) (r 11 (c90 z) (r 41 (c0 z) (r 12 (c99 z) (r 38 (r 14 (c102 z) (r 40 (c103 z) (r 6 (r 7 (c295 z) (r 34 (c411 z) (r 9 (r 33 (c212 z) (c155 z)) (c440 z)))) (c446 z)))) (c94 z)))))) (c353 z)) (c38 z)))) (c442 z)) (c28 z))))
lemma c448 : Ban A (0,34359738384) := (r 37 (c447 z) (r 31 (r 30 (r 5 (r 8 (r 6 (c45 z) (c436 z)) (c435 z)) (c40 z)) (c438 z)) (c42 z)))
lemma c449 : Ban A (48,0) := (r 9 (r 31 (c37 z) (r 34 (c411 z) (r 7 (r 8 (c439 z) (c68 z)) (c66 z)))) (c440 z))
lemma c450 : Ban A (0,34359738368) := (r 29 (c428 z) (r 3 (r 4 (r 28 (c29 z) (r 34 (c411 z) (r 1 (r 9 (r 36 (r 10 (c79 z) (r 37 (c447 z) (r 11 (r 5 (c449 z) (r 31 (r 30 (c31 z) (r 6 (r 7 (c295 z) (r 33 (c212 z) (r 26 (r 32 (r 39 (c175 z) (c163 z)) (c50 z)) (c60 z)))) (c46 z))) (c44 z))) (c86 z)))) (c358 z)) (c440 z)) (c18 z)))) (c448 z)) (c28 z)))
lemma c451 : Ban A (0,1073741864) := (r 6 (r 29 (c423 z) (r 2 (r 9 (r 36 (r 10 (c79 z) (r 4 (r 37 (c441 z) (r 11 (r 28 (r 31 (r 32 (r 35 (r 39 (c175 z) (c132 z)) (c450 z)) (c50 z)) (c44 z)) (c34 z)) (c86 z))) (c32 z))) (c358 z)) (c440 z)) (c22 z))) (c46 z))
lemma c452 : Ban A (1073741890,0) := (r 9 (r 35 (r 8 (c71 z) (r 34 (c385 z) (r 7 (r 26 (c53 z) (r 32 (c51 z) (r 0 (r 5 (c45 z) (r 29 (c423 z) (r 36 (r 10 (c79 z) (r 37 (c447 z) (r 11 (r 25 (r 39 (c175 z) (c166 z)) (c8 z)) (c86 z)))) (c358 z)))) (c6 z)))) (c64 z)))) (c450 z)) (c440 z))
lemma c453 : Ban A (16,0) := (r 34 (c411 z) (r 35 (r 3 (c222 z) (r 5 (c449 z) (r 30 (r 28 (c35 z) (r 1 (r 9 (r 29 (c431 z) (r 36 (r 10 (c79 z) (r 37 (c447 z) (r 11 (r 6 (c452 z) (r 33 (c75 z) (r 26 (r 32 (r 39 (c175 z) (c163 z)) (c48 z)) (c58 z)))) (c86 z)))) (c358 z))) (c440 z)) (c18 z))) (c451 z)))) (c450 z)))
lemma c454 : Ban A (0,0) := (r 4 (c453 z) (r 9 (r 35 (r 8 (c71 z) (r 37 (c447 z) (r 5 (r 30 (c435 z) (r 3 (r 34 (c411 z) (r 7 (r 28 (r 1 (r 29 (c431 z) (r 36 (r 10 (c79 z) (r 11 (r 6 (c429 z) (r 33 (c75 z) (r 26 (r 32 (r 39 (c175 z) (c163 z)) (c52 z)) (c58 z)))) (c86 z))) (c358 z))) (c183 z)) (c305 z)) (c64 z))) (c32 z))) (c40 z)))) (c450 z)) (c440 z)))

lemma impossible : False := endBan (c454 z)
end Again

/- Two changes on the first order determine the shore up to reversal. -/
def arc (x y v : V) := (decide (x < v) != decide (y < v))

lemma arc_changes : ∀ x y : V, x ≠ y → ∀ v : V,
    (arc x y v ≠ arc x y (s false v) ↔ v=x ∨ v=y) := by decide +kernel

lemma arc_test : ∀ x y : V,
    (∀ d, 2 ≤ (univ.filter fun v => arc x y v=d).card) →
    (univ.filter fun e : E => arc x y e.2 ≠ arc x y (dst e)).card ≠ 4 := by
  decide +kernel

lemma propagate (d : Bool) (f : V → Bool) (r : V)
    (h : ∀ v, v≠r → f v = f (s d v)) (v) : f v=f r := by
  have eq := orders.all d (fun i => if f i then 1 else 0) r
    (fun i ne => by rw [h i ne]) v
  cases a : f v <;> cases b : f r <;> simp [a,b] at eq ⊢

lemma simple (b : V → Bool)
    (size : ∀ d, 2 ≤ (univ.filter fun v => b v=d).card) :
    (univ.filter fun e : E => b e.2 ≠ b (s e.1 e.2)).card ≠ 4 := by
  let T := univ.filter fun e : E => b e.2 ≠ b (s e.1 e.2)
  have diff (d : Bool) (r : V) : ∃ v : V, v ≠ r ∧ b v ≠ b (s d v) := by
    by_contra! no
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (size (!b r)))
    have ne := (mem_filter.mp hv).2
    rw [propagate d b r no v] at ne
    cases h : b r <;> rw [h] at ne <;> contradiction
  have twoSteps (d : Bool) : ∃ x y : V, x ≠ y ∧ (d,x) ∈ T ∧ (d,y) ∈ T := by
    obtain ⟨x,_,hx⟩ := diff d 0
    obtain ⟨y,ne,hy⟩ := diff d x
    exact ⟨x,y,ne.symm,mem_filter.mpr ⟨mem_univ _,hx⟩,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  intro four
  obtain ⟨x,y,xy,hx,hy⟩ := twoSteps false
  obtain ⟨u,v,uv,hu,hv⟩ := twoSteps true
  have cover : ({(false,x),(false,y),(true,u),(true,v)} : Finset E) = T := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hx,hy,hu,hv⟩
    · change T.card = 4 at four
      rw [four,card_insert_of_notMem (by simp [xy]),card_insert_of_notMem (by simp),
        card_pair (by simp [uv])]
  have red (i : V) : b i ≠ b (s false i) ↔ arc x y i ≠ arc x y (s false i) := by
    have h := Finset.ext_iff.mp cover (false,i)
    simp [T] at h
    rw [arc_changes x y xy]
    exact h.symm
  have eq (i : V) : (b i != arc x y i) = (b 0 != arc x y 0) := by
    apply propagate false (fun j => b j != arc x y j) 0 _ i
    intro j _
    exact (show ∀ a b c d : Bool, (a ≠ b ↔ c ≠ d) → (a != c) = (b != d) by decide)
      _ _ _ _ (red j)
  let c := (b 0 != arc x y 0)
  have cmp (i : V) (a : Bool) : arc x y i=a ↔ b i=(a != c) :=
    (show ∀ u v w a : Bool, (u != v) = w → (v=a ↔ u = (a != w)) by decide)
      (b i) (arc x y i) c a (eq i)
  have ok (a : Bool) : 2 ≤ (univ.filter fun i => arc x y i=a).card := by
    simp only [cmp]
    exact size _
  apply arc_test x y ok
  have same : (univ.filter fun e : E => arc x y e.2 ≠ arc x y (dst e)) = T := by
    apply filter_congr
    intro e _
    exact (show ∀ a b u v : Bool, (a != u) = (b != v) → (u ≠ v ↔ a ≠ b) by decide)
      _ _ _ _ ((eq e.2).trans (eq (dst e)).symm)
  rw [same]
  exact four


def possible (a b : E) : Prop :=
  ∃ A, full (two a b) A ∧ cuts (two a b) A (fun k d =>
    side k (port A d a) ≠ side k (port A d b))

lemma reverse {a b : E} (h : possible a b) : possible b a := by
  obtain ⟨A,ha,hc⟩ := h
  have e : two b a=two a b := by funext i;simp [two,or_comm]
  unfold possible
  rw [e]
  refine ⟨A,ha,?_⟩
  intro k v w ne d
  exact (hc k v w ne d).imp Ne.symm id

lemma extract {a b : E} {H : V → E → Bool}
    (t : Flag.Turn (stars s) {(a,b)} Prod.fst Prod.snd H) : possible a b := by
  let A (e : E) := H e.2 e
  have us (e : E) : Flag.used {(a,b)} Prod.fst Prod.snd e ↔ two a b e=true := by
    simp [Flag.used,two]
  have src (e : E) : e ∈ stars s e.2 := (inc _ _).mpr (Or.inl rfl)
  have keep (e : E) (hm : two a b e=false) (v : V) (hv : e ∈ stars s v) :
      H v e=A e :=
    t.intact e (by rw [us,hm];decide) v _ hv (src e)
  have flip (e : E) (hm : two a b e=true) (v : V) (hv : e ∈ stars s v) (ne : v≠e.2) :
      H v e= !(A e) := by
    obtain ⟨i,hi,eq⟩ := t.both e ((us e).mpr hm) (!A e)
    have hi' : i≠e.2 := by
      intro h
      subst i
      change A e= !(A e) at eq
      cases u : A e <;> rw [u] at eq <;> contradiction
    have vi := ((inc _ _).mp hv).resolve_left (Ne.symm ne)
    have ii := ((inc _ _).mp hi).resolve_left (Ne.symm hi')
    rw [vi.symm.trans ii,eq]
  have place (e : E) (hm : two a b e=true) (v : V) (hv : e ∈ stars s v)
      (d : Bool) (c : H v e=d) : v=port A d e := by
    unfold port
    by_cases ne : v=e.2
    · subst v
      rw [if_pos (show A e=d from c)]
    have nd : A e≠d := by
      intro e'
      rw [flip _ hm _ hv ne,e'] at c
      cases d <;> contradiction
    rw [if_neg nd]
    exact (((inc _ _).mp hv).resolve_left (Ne.symm ne)).symm
  refine ⟨A,?_,?_⟩
  · intro v d
    suffices atColor (stars s) (face (two a b) A v) v d=atColor (stars s) (H v) v d by
      rw [this,t.degree]
    apply filter_congr
    intro e he
    suffices face (two a b) A v e=H v e by rw [this]
    unfold face
    cases hm : two a b e with
    | false => simp [keep e hm v he]
    | true =>
      by_cases ne : v=e.2
      · subst v;simp [A]
      simp [ne,flip e hm v he ne]
  intro k v w ne d
  by_cases link : side k (port A d a) ≠ side k (port A d b)
  · exact .inl link
  right
  by_contra! bad
  let Z (i : V) : ZMod 2 := if side k i then 1 else 0
  have eq : Z v = Z w := by
    apply t.conn d Z _ _ v w
    · intro e notu i j hi hj c
      have hm : two a b e=false := Bool.eq_false_of_not_eq_true (mt (us e).mpr notu)
      have he : side k e.2=side k (dst e) :=
        Classical.byContradiction (fun p => bad e hm p ((keep e hm i hi).symm.trans c))
      have atv (l : V) (hl : e ∈ stars s l) : side k l=side k e.2 := by
        rcases (inc _ _).mp hl with hl|hl
        · exact congrArg (side k) hl.symm
        exact (congrArg (side k) hl.symm).trans he.symm
      unfold Z
      rw [atv i hi,atv j hj]
    · intro e he i j hi hj ci cj
      obtain rfl := mem_singleton.mp he
      have hi' := place a (by simp [two]) i hi d ci
      have hj' := place b (by simp [two]) j hj d cj
      unfold Z
      rw [hi',hj',not_not.mp link]
  unfold Z at eq
  apply ne
  cases h1 : side k v <;> cases h2 : side k w <;> simp [h1,h2] at eq ⊢


lemma odd : probe (stars s) root pins (false,1) (false,3) = 1 := by
  classical
  unfold probe
  rw [← sum_subset (subset_univ (univ.image word)) ?_]
  · rw [sum_image inj.injOn]
    simp only [good]
    decide +kernel
  intro A _ notin
  apply if_neg
  rintro ⟨h,ne⟩
  have hrow : full plain A := by
    intro v d
    have he : face plain A v=A := by funext l;simp [face,plain]
    rw [he,h.1.2]
  exact Pinned.impossible (A:=A) ⟨hrow,pair_cuts h,h.1.1 false,h.1.1 true,ne.symm,
    fun i a => notin (mem_image.mpr ⟨i,mem_univ _,a.symm⟩)⟩

lemma pos : 0 < dimension s (false,1) := by
  let T := space (stars s) (false,1)
  let f := probe (stars s) root pins (false,1)
  have mem : f ∈ T := Submodule.subset_span ⟨root,pins,pins_mem,rfl⟩
  apply Module.finrank_pos_iff.mpr
  refine ⟨⟨⟨f,mem⟩,0,?_⟩⟩
  intro eq
  have e : f (false,3) = 0 := congrFun (congrArg Subtype.val eq) (false,3)
  exact one_ne_zero (odd.symm.trans e)

lemma blocked (H : V → E → Bool)
    (t : Flag.Turn (stars s) {((true,15),(false,25))} Prod.fst Prod.snd H) : False := by
  obtain ⟨A,hr,hc⟩ := extract t
  cases a : A (true,15)
  · exact Switched.impossible (A:=A) ⟨hr,hc,a⟩
  refine Switched.impossible (A:=fun e => !(A e)) ⟨?_,?_,by simp [a]⟩
  · intro v d
    rw [←hr v (!d)]
    congr 1
    apply filter_congr
    intro e _
    simp only [face]
    split <;> cases A e <;> cases d <;> decide
  · intro k v w h d
    rcases hc k v w h (!d) with h|⟨e,m,cr,c⟩
    · left
      have eq (e) : port (fun i => !(A i)) d e=port A (!d) e := by
        simp only [port, show ∀ u v : Bool, ((!u)=v ↔ u=(!v)) by decide]
      simp only [eq]
      exact h
    right
    exact ⟨e,m,cr,by simp [c]⟩

lemma secondBlock (H : V → E → Bool)
    (t : Flag.Turn (stars s) {((true,15),(true,13))} Prod.fst Prod.snd H) : False := by
  obtain ⟨A,hr,hc⟩ := extract t
  cases a : A (true,15)
  · exact Again.impossible (A:=A) ⟨hr,hc,a⟩
  refine Again.impossible (A:=fun e => !(A e)) ⟨?_,?_,by simp [a]⟩
  · intro v d
    rw [←hr v (!d)]
    congr 1
    apply filter_congr
    intro e _
    simp only [face]
    split <;> cases A e <;> cases d <;> decide
  · intro k v w h d
    rcases hc k v w h (!d) with h|⟨e,m,cr,c⟩
    · left
      have eq (e) : port (fun i => !(A i)) d e=port A (!d) e := by
        simp only [port, show ∀ u v : Bool, ((!u)=v ↔ u=(!v)) by decide]
      simp only [eq]
      exact h
    right
    exact ⟨e,m,cr,by simp [c]⟩


end OP3440.Check26

open Finset OP3440.Cord OP3440.Trace in
theorem not_op3440_positive_rank_simple_fork :
    ∃ (n : ℕ) (_ : 3 ≤ n) (s : Bool → Fin n → Fin n) (e x y z : Bool × Fin n),
      Orders s ∧ 0 < dimension s e ∧
      (∀ b : Fin n → Bool, (∀ d, 2 ≤ (univ.filter fun i => b i=d).card) →
        (univ.filter fun i : Bool × Fin n => b i.2 ≠ b (s i.1 i.2)).card ≠ 4) ∧
      x.1 ≠ y.1 ∧ y ≠ z ∧ x ≠ z ∧
      (∀ H, ¬ OP3440.Flag.Turn (stars s) {(x,y)} Prod.fst Prod.snd H) ∧
      (∀ H, ¬ OP3440.Flag.Turn (stars s) {(x,z)} Prod.fst Prod.snd H) := by
  exact ⟨26,by decide,OP3440.Check26.s,(false,1),(true,15),(false,25),(true,13),
    OP3440.Check26.orders,OP3440.Check26.pos,OP3440.Check26.simple,by decide,by decide,
    by decide,OP3440.Check26.blocked,OP3440.Check26.secondBlock⟩
