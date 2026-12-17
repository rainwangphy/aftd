import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.V

/-!
# not_op3440_positive_rank_simple_switch

Topic: graphs   Node: bddcad454414

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Campaign session 9. Counterexample direction for the base case. No example yet. Search cyclically simple orders. The twelve-site example in experiment 63649 has zero rank.

Proposed counterexample on at least three sites to the positive-rank switch conjecture without proper four-track cuts. There are two cyclic orders of positive parity rank without such a cut and a pair of opposite-order steps admitting no single switch.
-/

set_option maxHeartbeats 6500000
set_option maxRecDepth 5500
namespace OP3440.Check22
open Finset Shade Trace Cord

abbrev V := Fin 22
abbrev E := Bool × V
abbrev Col := E → Bool
def s (d : Bool) (i : V) : V :=
  if d then Fin.ofNat 22 ((506638850302255004820372516442388 >>> (i.val*5)) % 32) else i + 1
def dst (e : E) := s e.1 e.2
def root : V := 7
def pins (d : Bool) : E := (false,if d then 7 else 6)

lemma orders : Orders s := by
  have single : ∀ d : Bool, ∀ i j, s d i=s d j → i=j := by decide +kernel
  have reach : ∀ d : Bool, ∀ i j : V, ∃ k : Fin 22, (s d)^[k.val] i=j := by decide +kernel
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
  · exact second s 6 false
  · exact first s 7 false

def color (k : ℕ) (e : E) : Bool := k.testBit (if e.1 then e.2.val+22 else e.2.val)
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

def edge (i : ℕ) : E := (decide (22 ≤ i),⟨i%22,Nat.mod_lt _ (by decide)⟩)
def ix (e : E) := if e.1 then e.2.val+22 else e.2.val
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

def word (i : Fin 33) := color (![13460883449738,6726374610826,5077107824522,15221819878282,5011626350250,5010577774244,5008438679446,6659844560548,616826587812,617657060001,614687493014,6657705465750,617875163818,683356638090,15153150733206,15228329429378,10967724624258,12616991410562,13467393000834,17010742596994,466460962194,13505980755346,15172427670930,15155289828004,13394353399460,13395183871649,6660675032737,5011408246433,15156120300193,13392214304662,13395401975466,15156338404010,6660893136554] i)
def par (i : Fin 33) (e : E) : E :=
  edge (((![16019923304126045429930533291322235870598602847691009041549443959194104497563158,5234762513478000118070264636152246287875000603901858884375601451879013938227414,5244484893128782462339612085923186545863380958571653760399475309928866400823510,5205472982831307972934679642307280292041330290459062864476585271383357275891222,5201062914877688288058483464070129700824309038209066976940721151123661290051478,5201062914877724489158735335631730138151315966007442937723072686950459292119062,5244484893127834651714693150771361148920057151112517018033560423946643524557014,5198351329166012025295672819009535291290687516409911850489595407791048498737174,5830684129862549426851592471370740373427427102122071873954057157767799209586710,19151170310415385018177407386807494113627068516640579674809915990111388909449365,5830684185076640475504142567218491752478531126405156342350995445642310193256662,5234762513477052307445345701000420890931676796442722142009686565896791061960918,5830684129862513225751340599809139936100420174323695913171705621941001207519126,5830684185077588286129061502370317149421854933864293084716910331624533069523158,5205472982830465474601429264342062851919559280898492252524375660326168601661590,9866320077350792132218907140864719967317036550587621554057467248363453113448663,9403264826389158066687610931462641724212647772651493907802350889541612837288151,19136811171328479404618031677804705301579520246205597727286099619206236405250263,9866331341189550363688521567954239464429146759698479238951084763713656903973079,19151170365630744750869209039653581615601907649808133789216341817601476269193431,19153585587588721609231485799672539036914251388323567455240577221031862678862039,9866359608563328224231545501247949143130382375216908228946188055331186355484887,9866360685087478694023193946630728301381925865212231123688530424037044656814295,5205472982830396363409889428337007398429511874324210965887998734891233380237334,16019923304125133820405743077351962976986784431556157142960857422701980601909270,9866331348521360845079543717376372358941304918138543677501955270955652176949411,9366853642076783406486138525504017155979988496098106438023058515260652802551957,19093389137863064115396772747363132832674298924141796923641818460655811042488469,9866320077362977090892364671055445791003019738773296520785290337623945650385059,16019923304125202931597282913357018430476831838130438429597234348136915823333526,16019923304125097619305589285506895642227824483312705741451959064081624617031574,5205472982830360162309735636491940063670551926080759564379100376270877395359638,5198351329165975824195420947447934853963680588611535889707243871964250496669590] i) >>> (ix e * 6)) % 64)
def site (i : Fin 33) (e : E) : V :=
  Fin.ofNat 22 (((![657551892670008349835125551307110485073218741233303377766067046464,665893498544599140872363826803612503835928188253093001030471387168,665893498544599140872363826803612503835928188253093001030471387168,657563232156204865632710745602706769133665289188428403405061457984,657666076177244985801088900440986074771284818616338314117907582016,657666076177244985792525414285041084109013053146839051094047427616,665893498530806681004570840689682057429113944135508646201546377248,657563131708784644227998507338500479688330281668424459630000835616,657665975841696934221050079847344522525245562221512814311399066656,1139684727867033264603861678379829636823709225769525725650398350400,657666076275908127211600191091751531393042293306100348159613077536,665893498530806681004570840689682057429113944135508646201546377248,657665975841696934229613566003289513187517327691012077335259221056,657666076289700587079393177205681977799856537423684702988538087456,657563232142412405764917759486117866735281213325036434455575792704,1139787571902449500882312435194498697671772544598674024807833668641,1139787672434148002218561782434534235291204842324440324097130499105,1139684828399315426840927096860624402191908102818199795649146391585,1139798920902378100535073689234246413691764023148895772527180254241,1139684828301244462235812910041461477915343139604589319316588071969,1139684718536251581556785416680617247702835015013429831858076650529,1139787663004711923121312323627157852123517786491844423322123242529,1139798811137384990400289134921644025500737201097718045009344859169,657563232142412405756354273332831332064579279601344785552276293664,657551892656215889958769079037235048004132731646219759913281882144,1139798911486725501848120941629216024153590701610127899644778384449,1131457305612134710810891028781899110787637574940117427608465050688,1131457305612134710810891028781899110787637574940117427608465050688,1139787572000528986050535747333619740093144153655002874005783972929,657551892656215889967332565190521582674834665369911408816581381184,657551892656215889967332565190521582674834665369911408816581381184,657563232142412405764917759486117866735281213325036434455575792704,657563131708784644236561993494445470350602047137923722653860990016] i) >>> (ix e * 5)) % 32)
def ht (i : Fin 33) (e : E) : ℕ :=
  id (((![591421304028352746617266746785679731450785737724042021201689169456,714989868264938880143795267986835915993933004850884968434916281680,662177698789974902521100431474948865266093536406277003828204588400,588128432134732141032568781955660813155754473286689170627349696048,764305092684928316023147260325270939312718969168250507616466667602,711595866058478070893540542286751884549010977198039770320168104529,607823017797014344097998672747929223556106815488081092164637536623,762762581192984065817132277896305588741473073127480128847622516305,393703807495858328092070407879241253917082756167283691406050269777,584681705329681529315825622225003163946032962063303029945236211278,284994294911697925352281092140574747653908885326603820203583838383,660635137055164438627247398574830116617200616573691595978044976463,448058488462814352824656962988496018368315497364510809865794586706,339349026121473908753056345648513111939255104471065224535165095088,588077010040641641006147052547561446288092220029235368581699059215,336210530326110584487931496844510720544516021225893416939649339943,387171406544354886691835958029133921692481197119118126409695990311,438081061808591876500834785663582985486866799288402525548481450535,332927613719673516414609009266166250135679519052687390037183140391,747745798451873095274197603816880777988115913081011105952738415143,912453940003148759741081348599389258550643346885956636770945865288,339565909375124700395404835141064468482514218213411368184127297096,339553055489071000618865260013751176637726788631353198831544178248,913999708870303905748773591701402687116545760965374214636263512657,917284287388463634948699662999389832088293089318490914559253092945,441212427003384091925277861120029555922233025698310549608230045254,219222121333752045444331516392326475919031404173929920792310072905,271725859137846063121015911395554234145315459722335194593246070344,444508616247189048063884583362861183546577864569357860443109475910,591368223259170071313890638671174009918466697249740989025768553999,917337368131593886030237977500297519415525692318686426927812773970,914051130938341981553357527495904019779121576748722496874553215058,815420385802018023257921653149198955525721789445890856533402978386] i) >>> (ix e * 5)) % 32)

lemma rows : ∀ i : Fin 33, ∀ v d, (atColor (stars s) (word i) v d).card=2 := by
  decide +kernel

lemma chains : ∀ i : Fin 33, ∀ e, e = pins (word i e) ∨
    (site i e ≠ root ∧ (e.2=site i e ∨ dst e=site i e) ∧
     ((par i e).2=site i e ∨ dst (par i e)=site i e) ∧
     word i e=word i (par i e) ∧ ht i (par i e)<ht i e) := by decide +kernel

lemma good (i : Fin 33) : Shade.pair (stars s) root pins (word i) := by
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
  have sep : ∀ i j : Fin 33, i≠j → ∃ e, word i e ≠ word j e := by decide +kernel
  intro i j h
  by_contra ne
  obtain ⟨e,he⟩ := sep i j ne
  exact he (congrFun h e)


structure Pinned (A : Col) : Prop where
  row : full plain A
  conn : cuts plain A (fun _ _ => False)
  a : A (false,6)=false
  b : A (false,7)=true
  diff : A (false,10) ≠ A (false,15)
  out : ∀ i, A ≠ word i

namespace Pinned
variable {A : Col} (z : Pinned A)
include z

lemma c0 : Ban A (64,0) := by
  intro h
  exact Bool.false_ne_true (z.a.symm.trans (seen h (false,6) true rfl))
lemma c1 : Ban A (0,128) := by
  intro h
  exact Bool.false_ne_true ((seen h (false,7) false rfl).symm.trans z.b)
lemma c2 : Ban A (0,33792) := by
  intro h
  exact z.diff ((seen h (false,10) false rfl).trans (seen h (false,15) false rfl).symm)
lemma c3 : Ban A (33792,0) := by
  intro h
  exact z.diff ((seen h (false,10) true rfl).trans (seen h (false,15) true rfl).symm)
lemma c4 : Ban A (6291457,0) := by
  intro h
  exact three z.row 0 true (false,0) (false,21) (true,0) (by decide)
    (seen h (false,0) true rfl) (seen h (false,21) true rfl) (seen h (true,0) true rfl)
lemma c5 : Ban A (0,6291457) := by
  intro h
  exact three z.row 0 false (false,0) (false,21) (true,0) (by decide)
    (seen h (false,0) false rfl) (seen h (false,21) false rfl) (seen h (true,0) false rfl)
lemma c6 : Ban A (270532609,0) := by
  intro h
  exact three z.row 0 true (false,0) (false,21) (true,6) (by decide)
    (seen h (false,0) true rfl) (seen h (false,21) true rfl) (seen h (true,6) true rfl)
lemma c7 : Ban A (0,270532609) := by
  intro h
  exact three z.row 0 false (false,0) (false,21) (true,6) (by decide)
    (seen h (false,0) false rfl) (seen h (false,21) false rfl) (seen h (true,6) false rfl)
lemma c8 : Ban A (272629761,0) := by
  intro h
  exact three z.row 0 true (false,0) (true,0) (true,6) (by decide)
    (seen h (false,0) true rfl) (seen h (true,0) true rfl) (seen h (true,6) true rfl)
lemma c9 : Ban A (0,272629761) := by
  intro h
  exact three z.row 0 false (false,0) (true,0) (true,6) (by decide)
    (seen h (false,0) false rfl) (seen h (true,0) false rfl) (seen h (true,6) false rfl)
lemma c10 : Ban A (274726912,0) := by
  intro h
  exact three z.row 0 true (false,21) (true,0) (true,6) (by decide)
    (seen h (false,21) true rfl) (seen h (true,0) true rfl) (seen h (true,6) true rfl)
lemma c11 : Ban A (0,274726912) := by
  intro h
  exact three z.row 0 false (false,21) (true,0) (true,6) (by decide)
    (seen h (false,21) false rfl) (seen h (true,0) false rfl) (seen h (true,6) false rfl)
lemma c12 : Ban A (8388611,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,1) true rfl)
lemma c13 : Ban A (0,8388611) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,1) false rfl)
lemma c14 : Ban A (34359738371,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,13) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,13) true rfl)
lemma c15 : Ban A (0,34359738371) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,13) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,13) false rfl)
lemma c16 : Ban A (34368126977,0) := by
  intro h
  exact three z.row 1 true (false,0) (true,1) (true,13) (by decide)
    (seen h (false,0) true rfl) (seen h (true,1) true rfl) (seen h (true,13) true rfl)
lemma c17 : Ban A (0,34368126977) := by
  intro h
  exact three z.row 1 false (false,0) (true,1) (true,13) (by decide)
    (seen h (false,0) false rfl) (seen h (true,1) false rfl) (seen h (true,13) false rfl)
lemma c18 : Ban A (34368126978,0) := by
  intro h
  exact three z.row 1 true (false,1) (true,1) (true,13) (by decide)
    (seen h (false,1) true rfl) (seen h (true,1) true rfl) (seen h (true,13) true rfl)
lemma c19 : Ban A (0,34368126978) := by
  intro h
  exact three z.row 1 false (false,1) (true,1) (true,13) (by decide)
    (seen h (false,1) false rfl) (seen h (true,1) false rfl) (seen h (true,13) false rfl)
lemma c20 : Ban A (16777222,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,2) true rfl)
lemma c21 : Ban A (0,16777222) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,2) false rfl)
lemma c22 : Ban A (1073741830,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,8) true rfl)
lemma c23 : Ban A (0,1073741830) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,8) false rfl)
lemma c24 : Ban A (1090519042,0) := by
  intro h
  exact three z.row 2 true (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c25 : Ban A (0,1090519042) := by
  intro h
  exact three z.row 2 false (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c26 : Ban A (1090519044,0) := by
  intro h
  exact three z.row 2 true (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c27 : Ban A (0,1090519044) := by
  intro h
  exact three z.row 2 false (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c28 : Ban A (33554444,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,3) true rfl)
lemma c29 : Ban A (0,33554444) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,3) false rfl)
lemma c30 : Ban A (2147483660,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,9) true rfl)
lemma c31 : Ban A (0,2147483660) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,9) false rfl)
lemma c32 : Ban A (2181038084,0) := by
  intro h
  exact three z.row 3 true (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c33 : Ban A (0,2181038084) := by
  intro h
  exact three z.row 3 false (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c34 : Ban A (2181038088,0) := by
  intro h
  exact three z.row 3 true (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c35 : Ban A (0,2181038088) := by
  intro h
  exact three z.row 3 false (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c36 : Ban A (16777240,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,2) true rfl)
lemma c37 : Ban A (0,16777240) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,2) false rfl)
lemma c38 : Ban A (67108888,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,4) true rfl)
lemma c39 : Ban A (0,67108888) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,4) false rfl)
lemma c40 : Ban A (83886088,0) := by
  intro h
  exact three z.row 4 true (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c41 : Ban A (0,83886088) := by
  intro h
  exact three z.row 4 false (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c42 : Ban A (83886096,0) := by
  intro h
  exact three z.row 4 true (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c43 : Ban A (0,83886096) := by
  intro h
  exact three z.row 4 false (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c44 : Ban A (134217776,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,5) true rfl)
lemma c45 : Ban A (0,134217776) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,5) false rfl)
lemma c46 : Ban A (68719476784,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,14) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,14) true rfl)
lemma c47 : Ban A (0,68719476784) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,14) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,14) false rfl)
lemma c48 : Ban A (68853694480,0) := by
  intro h
  exact three z.row 5 true (false,4) (true,5) (true,14) (by decide)
    (seen h (false,4) true rfl) (seen h (true,5) true rfl) (seen h (true,14) true rfl)
lemma c49 : Ban A (0,68853694480) := by
  intro h
  exact three z.row 5 false (false,4) (true,5) (true,14) (by decide)
    (seen h (false,4) false rfl) (seen h (true,5) false rfl) (seen h (true,14) false rfl)
lemma c50 : Ban A (68853694496,0) := by
  intro h
  exact three z.row 5 true (false,5) (true,5) (true,14) (by decide)
    (seen h (false,5) true rfl) (seen h (true,5) true rfl) (seen h (true,14) true rfl)
lemma c51 : Ban A (0,68853694496) := by
  intro h
  exact three z.row 5 false (false,5) (true,5) (true,14) (by decide)
    (seen h (false,5) false rfl) (seen h (true,5) false rfl) (seen h (true,14) false rfl)
lemma c52 : Ban A (0,33554528) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,3) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,3) false rfl)
lemma c53 : Ban A (0,268435552) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,6) false rfl)
lemma c54 : Ban A (301989920,0) := by
  intro h
  exact three z.row 6 true (false,5) (true,3) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (true,3) true rfl) (seen h (true,6) true rfl)
lemma c55 : Ban A (0,301989952) := by
  intro h
  exact three z.row 6 false (false,6) (true,3) (true,6) (by decide)
    (seen h (false,6) false rfl) (seen h (true,3) false rfl) (seen h (true,6) false rfl)
lemma c56 : Ban A (0,671088704) := by
  intro h
  exact three z.row 7 false (false,6) (true,5) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (true,5) false rfl) (seen h (true,7) false rfl)
lemma c57 : Ban A (671088768,0) := by
  intro h
  exact three z.row 7 true (false,7) (true,5) (true,7) (by decide)
    (seen h (false,7) true rfl) (seen h (true,5) true rfl) (seen h (true,7) true rfl)
lemma c58 : Ban A (8388992,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,1) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,1) true rfl)
lemma c59 : Ban A (1073742208,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,8) true rfl)
lemma c60 : Ban A (1082130560,0) := by
  intro h
  exact three z.row 8 true (false,7) (true,1) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (true,1) true rfl) (seen h (true,8) true rfl)
lemma c61 : Ban A (0,1082130688) := by
  intro h
  exact three z.row 8 false (false,8) (true,1) (true,8) (by decide)
    (seen h (false,8) false rfl) (seen h (true,1) false rfl) (seen h (true,8) false rfl)
lemma c62 : Ban A (536871680,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,7) true rfl)
lemma c63 : Ban A (0,536871680) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,7) false rfl)
lemma c64 : Ban A (2147484416,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,9) true rfl)
lemma c65 : Ban A (0,2147484416) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,9) false rfl)
lemma c66 : Ban A (2684354816,0) := by
  intro h
  exact three z.row 9 true (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c67 : Ban A (0,2684354816) := by
  intro h
  exact three z.row 9 false (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c68 : Ban A (2684355072,0) := by
  intro h
  exact three z.row 9 true (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c69 : Ban A (0,2684355072) := by
  intro h
  exact three z.row 9 false (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c70 : Ban A (4294968832,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,10) true rfl)
lemma c71 : Ban A (0,4294968832) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,10) false rfl)
lemma c72 : Ban A (274877908480,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,16) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,16) true rfl)
lemma c73 : Ban A (0,274877908480) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,16) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,16) false rfl)
lemma c74 : Ban A (279172874752,0) := by
  intro h
  exact three z.row 10 true (false,9) (true,10) (true,16) (by decide)
    (seen h (false,9) true rfl) (seen h (true,10) true rfl) (seen h (true,16) true rfl)
lemma c75 : Ban A (0,279172874752) := by
  intro h
  exact three z.row 10 false (false,9) (true,10) (true,16) (by decide)
    (seen h (false,9) false rfl) (seen h (true,10) false rfl) (seen h (true,16) false rfl)
lemma c76 : Ban A (279172875264,0) := by
  intro h
  exact three z.row 10 true (false,10) (true,10) (true,16) (by decide)
    (seen h (false,10) true rfl) (seen h (true,10) true rfl) (seen h (true,16) true rfl)
lemma c77 : Ban A (0,279172875264) := by
  intro h
  exact three z.row 10 false (false,10) (true,10) (true,16) (by decide)
    (seen h (false,10) false rfl) (seen h (true,10) false rfl) (seen h (true,16) false rfl)
lemma c78 : Ban A (8589937664,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,11) true rfl)
lemma c79 : Ban A (0,8589937664) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,11) false rfl)
lemma c80 : Ban A (1099511630848,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,18) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,18) true rfl)
lemma c81 : Ban A (0,1099511630848) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,18) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,18) false rfl)
lemma c82 : Ban A (1108101563392,0) := by
  intro h
  exact three z.row 11 true (false,10) (true,11) (true,18) (by decide)
    (seen h (false,10) true rfl) (seen h (true,11) true rfl) (seen h (true,18) true rfl)
lemma c83 : Ban A (0,1108101563392) := by
  intro h
  exact three z.row 11 false (false,10) (true,11) (true,18) (by decide)
    (seen h (false,10) false rfl) (seen h (true,11) false rfl) (seen h (true,18) false rfl)
lemma c84 : Ban A (1108101564416,0) := by
  intro h
  exact three z.row 11 true (false,11) (true,11) (true,18) (by decide)
    (seen h (false,11) true rfl) (seen h (true,11) true rfl) (seen h (true,18) true rfl)
lemma c85 : Ban A (0,1108101564416) := by
  intro h
  exact three z.row 11 false (false,11) (true,11) (true,18) (by decide)
    (seen h (false,11) false rfl) (seen h (true,11) false rfl) (seen h (true,18) false rfl)
lemma c86 : Ban A (17179875328,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,12) true rfl)
lemma c87 : Ban A (0,17179875328) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,12) false rfl)
lemma c88 : Ban A (8796093028352,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,21) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,21) true rfl)
lemma c89 : Ban A (0,8796093028352) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,21) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,21) false rfl)
lemma c90 : Ban A (8813272893440,0) := by
  intro h
  exact three z.row 12 true (false,11) (true,12) (true,21) (by decide)
    (seen h (false,11) true rfl) (seen h (true,12) true rfl) (seen h (true,21) true rfl)
lemma c91 : Ban A (0,8813272893440) := by
  intro h
  exact three z.row 12 false (false,11) (true,12) (true,21) (by decide)
    (seen h (false,11) false rfl) (seen h (true,12) false rfl) (seen h (true,21) false rfl)
lemma c92 : Ban A (8813272895488,0) := by
  intro h
  exact three z.row 12 true (false,12) (true,12) (true,21) (by decide)
    (seen h (false,12) true rfl) (seen h (true,12) true rfl) (seen h (true,21) true rfl)
lemma c93 : Ban A (0,8813272895488) := by
  intro h
  exact three z.row 12 false (false,12) (true,12) (true,21) (by decide)
    (seen h (false,12) false rfl) (seen h (true,12) false rfl) (seen h (true,21) false rfl)
lemma c94 : Ban A (4294979584,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,10) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,10) true rfl)
lemma c95 : Ban A (0,4294979584) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,10) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,10) false rfl)
lemma c96 : Ban A (34359750656,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,13) true rfl)
lemma c97 : Ban A (0,34359750656) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,13) false rfl)
lemma c98 : Ban A (38654709760,0) := by
  intro h
  exact three z.row 13 true (false,12) (true,10) (true,13) (by decide)
    (seen h (false,12) true rfl) (seen h (true,10) true rfl) (seen h (true,13) true rfl)
lemma c99 : Ban A (0,38654709760) := by
  intro h
  exact three z.row 13 false (false,12) (true,10) (true,13) (by decide)
    (seen h (false,12) false rfl) (seen h (true,10) false rfl) (seen h (true,13) false rfl)
lemma c100 : Ban A (38654713856,0) := by
  intro h
  exact three z.row 13 true (false,13) (true,10) (true,13) (by decide)
    (seen h (false,13) true rfl) (seen h (true,10) true rfl) (seen h (true,13) true rfl)
lemma c101 : Ban A (0,38654713856) := by
  intro h
  exact three z.row 13 false (false,13) (true,10) (true,13) (by decide)
    (seen h (false,13) false rfl) (seen h (true,10) false rfl) (seen h (true,13) false rfl)
lemma c102 : Ban A (67133440,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,4) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,4) true rfl)
lemma c103 : Ban A (0,67133440) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,4) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,4) false rfl)
lemma c104 : Ban A (68719501312,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,14) true rfl)
lemma c105 : Ban A (0,68719501312) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,14) false rfl)
lemma c106 : Ban A (68786593792,0) := by
  intro h
  exact three z.row 14 true (false,13) (true,4) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (true,4) true rfl) (seen h (true,14) true rfl)
lemma c107 : Ban A (0,68786593792) := by
  intro h
  exact three z.row 14 false (false,13) (true,4) (true,14) (by decide)
    (seen h (false,13) false rfl) (seen h (true,4) false rfl) (seen h (true,14) false rfl)
lemma c108 : Ban A (68786601984,0) := by
  intro h
  exact three z.row 14 true (false,14) (true,4) (true,14) (by decide)
    (seen h (false,14) true rfl) (seen h (true,4) true rfl) (seen h (true,14) true rfl)
lemma c109 : Ban A (0,68786601984) := by
  intro h
  exact three z.row 14 false (false,14) (true,4) (true,14) (by decide)
    (seen h (false,14) false rfl) (seen h (true,4) false rfl) (seen h (true,14) false rfl)
lemma c110 : Ban A (137439002624,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,15) true rfl)
lemma c111 : Ban A (0,137439002624) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,15) false rfl)
lemma c112 : Ban A (4398046560256,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,20) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,20) true rfl)
lemma c113 : Ban A (0,4398046560256) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,20) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,20) false rfl)
lemma c114 : Ban A (4535485480960,0) := by
  intro h
  exact three z.row 15 true (false,14) (true,15) (true,20) (by decide)
    (seen h (false,14) true rfl) (seen h (true,15) true rfl) (seen h (true,20) true rfl)
lemma c115 : Ban A (0,4535485480960) := by
  intro h
  exact three z.row 15 false (false,14) (true,15) (true,20) (by decide)
    (seen h (false,14) false rfl) (seen h (true,15) false rfl) (seen h (true,20) false rfl)
lemma c116 : Ban A (4535485497344,0) := by
  intro h
  exact three z.row 15 true (false,15) (true,15) (true,20) (by decide)
    (seen h (false,15) true rfl) (seen h (true,15) true rfl) (seen h (true,20) true rfl)
lemma c117 : Ban A (0,4535485497344) := by
  intro h
  exact three z.row 15 false (false,15) (true,15) (true,20) (by decide)
    (seen h (false,15) false rfl) (seen h (true,15) false rfl) (seen h (true,20) false rfl)
lemma c118 : Ban A (8590032896,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,11) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,11) true rfl)
lemma c119 : Ban A (0,8590032896) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,11) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,11) false rfl)
lemma c120 : Ban A (274878005248,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,16) true rfl)
lemma c121 : Ban A (0,274878005248) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,16) false rfl)
lemma c122 : Ban A (283467874304,0) := by
  intro h
  exact three z.row 16 true (false,15) (true,11) (true,16) (by decide)
    (seen h (false,15) true rfl) (seen h (true,11) true rfl) (seen h (true,16) true rfl)
lemma c123 : Ban A (0,283467874304) := by
  intro h
  exact three z.row 16 false (false,15) (true,11) (true,16) (by decide)
    (seen h (false,15) false rfl) (seen h (true,11) false rfl) (seen h (true,16) false rfl)
lemma c124 : Ban A (283467907072,0) := by
  intro h
  exact three z.row 16 true (false,16) (true,11) (true,16) (by decide)
    (seen h (false,16) true rfl) (seen h (true,11) true rfl) (seen h (true,16) true rfl)
lemma c125 : Ban A (0,283467907072) := by
  intro h
  exact three z.row 16 false (false,16) (true,11) (true,16) (by decide)
    (seen h (false,16) false rfl) (seen h (true,11) false rfl) (seen h (true,16) false rfl)
lemma c126 : Ban A (137439150080,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,15) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,15) true rfl)
lemma c127 : Ban A (0,137439150080) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,15) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,15) false rfl)
lemma c128 : Ban A (549756010496,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,17) true rfl)
lemma c129 : Ban A (0,549756010496) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,17) false rfl)
lemma c130 : Ban A (687194832896,0) := by
  intro h
  exact three z.row 17 true (false,16) (true,15) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (true,15) true rfl) (seen h (true,17) true rfl)
lemma c131 : Ban A (0,687194832896) := by
  intro h
  exact three z.row 17 false (false,16) (true,15) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (true,15) false rfl) (seen h (true,17) false rfl)
lemma c132 : Ban A (687194898432,0) := by
  intro h
  exact three z.row 17 true (false,17) (true,15) (true,17) (by decide)
    (seen h (false,17) true rfl) (seen h (true,15) true rfl) (seen h (true,17) true rfl)
lemma c133 : Ban A (0,687194898432) := by
  intro h
  exact three z.row 17 false (false,17) (true,15) (true,17) (by decide)
    (seen h (false,17) false rfl) (seen h (true,15) false rfl) (seen h (true,17) false rfl)
lemma c134 : Ban A (17180262400,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,12) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,12) true rfl)
lemma c135 : Ban A (0,17180262400) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,12) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,12) false rfl)
lemma c136 : Ban A (1099512020992,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,18) true rfl)
lemma c137 : Ban A (0,1099512020992) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,18) false rfl)
lemma c138 : Ban A (1116691628032,0) := by
  intro h
  exact three z.row 18 true (false,17) (true,12) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (true,12) true rfl) (seen h (true,18) true rfl)
lemma c139 : Ban A (0,1116691628032) := by
  intro h
  exact three z.row 18 false (false,17) (true,12) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (true,12) false rfl) (seen h (true,18) false rfl)
lemma c140 : Ban A (1116691759104,0) := by
  intro h
  exact three z.row 18 true (false,18) (true,12) (true,18) (by decide)
    (seen h (false,18) true rfl) (seen h (true,12) true rfl) (seen h (true,18) true rfl)
lemma c141 : Ban A (0,1116691759104) := by
  intro h
  exact three z.row 18 false (false,18) (true,12) (true,18) (by decide)
    (seen h (false,18) false rfl) (seen h (true,12) false rfl) (seen h (true,18) false rfl)
lemma c142 : Ban A (549756600320,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,17) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,17) true rfl)
lemma c143 : Ban A (0,549756600320) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,17) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,17) false rfl)
lemma c144 : Ban A (2199024041984,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,19) true rfl)
lemma c145 : Ban A (0,2199024041984) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,19) false rfl)
lemma c146 : Ban A (2748779331584,0) := by
  intro h
  exact three z.row 19 true (false,18) (true,17) (true,19) (by decide)
    (seen h (false,18) true rfl) (seen h (true,17) true rfl) (seen h (true,19) true rfl)
lemma c147 : Ban A (0,2748779331584) := by
  intro h
  exact three z.row 19 false (false,18) (true,17) (true,19) (by decide)
    (seen h (false,18) false rfl) (seen h (true,17) false rfl) (seen h (true,19) false rfl)
lemma c148 : Ban A (2748779593728,0) := by
  intro h
  exact three z.row 19 true (false,19) (true,17) (true,19) (by decide)
    (seen h (false,19) true rfl) (seen h (true,17) true rfl) (seen h (true,19) true rfl)
lemma c149 : Ban A (0,2748779593728) := by
  intro h
  exact three z.row 19 false (false,19) (true,17) (true,19) (by decide)
    (seen h (false,19) false rfl) (seen h (true,17) false rfl) (seen h (true,19) false rfl)
lemma c150 : Ban A (5767168,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,0) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,0) true rfl)
lemma c151 : Ban A (0,5767168) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,0) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,0) false rfl)
lemma c152 : Ban A (4398048083968,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,20) true rfl)
lemma c153 : Ban A (0,4398048083968) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,20) false rfl)
lemma c154 : Ban A (4398051229696,0) := by
  intro h
  exact three z.row 20 true (false,19) (true,0) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (true,0) true rfl) (seen h (true,20) true rfl)
lemma c155 : Ban A (0,4398051229696) := by
  intro h
  exact three z.row 20 false (false,19) (true,0) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (true,0) false rfl) (seen h (true,20) false rfl)
lemma c156 : Ban A (4398051753984,0) := by
  intro h
  exact three z.row 20 true (false,20) (true,0) (true,20) (by decide)
    (seen h (false,20) true rfl) (seen h (true,0) true rfl) (seen h (true,20) true rfl)
lemma c157 : Ban A (0,4398051753984) := by
  intro h
  exact three z.row 20 false (false,20) (true,0) (true,20) (by decide)
    (seen h (false,20) false rfl) (seen h (true,0) false rfl) (seen h (true,20) false rfl)
lemma c158 : Ban A (2199026401280,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,19) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,19) true rfl)
lemma c159 : Ban A (0,2199026401280) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,19) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,19) false rfl)
lemma c160 : Ban A (8796096167936,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,21) true rfl)
lemma c161 : Ban A (0,8796096167936) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,21) false rfl)
lemma c162 : Ban A (10995117326336,0) := by
  intro h
  exact three z.row 21 true (false,20) (true,19) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (true,19) true rfl) (seen h (true,21) true rfl)
lemma c163 : Ban A (0,10995117326336) := by
  intro h
  exact three z.row 21 false (false,20) (true,19) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (true,19) false rfl) (seen h (true,21) false rfl)
lemma c164 : Ban A (10995118374912,0) := by
  intro h
  exact three z.row 21 true (false,21) (true,19) (true,21) (by decide)
    (seen h (false,21) true rfl) (seen h (true,19) true rfl) (seen h (true,21) true rfl)
lemma c165 : Ban A (0,10995118374912) := by
  intro h
  exact three z.row 21 false (false,21) (true,19) (true,21) (by decide)
    (seen h (false,21) false rfl) (seen h (true,19) false rfl) (seen h (true,21) false rfl)
lemma c166 : Ban A (3321888786,0) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) false
    id (by decide +kernel)
lemma c167 : Ban A (0,3321888786) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) true
    id (by decide +kernel)
lemma c168 : Ban A (69558337680,0) := by
  intro h
  exact shut h z.conn 224 5 0 (by decide) false
    id (by decide +kernel)
lemma c169 : Ban A (34376515973,0) := by
  intro h
  exact shut h z.conn 262 1 0 (by decide) false
    id (by decide +kernel)
lemma c170 : Ban A (0,3363832384) := by
  intro h
  exact shut h z.conn 896 7 0 (by decide) true
    id (by decide +kernel)
lemma c171 : Ban A (151019560,0) := by
  intro h
  exact shut h z.conn 16432 4 0 (by decide) false
    id (by decide +kernel)
lemma c172 : Ban A (1103806695936,0) := by
  intro h
  exact shut h z.conn 68608 10 0 (by decide) false
    id (by decide +kernel)
lemma c173 : Ban A (0,1103806695936) := by
  intro h
  exact shut h z.conn 68608 10 0 (by decide) true
    id (by decide +kernel)
lemma c174 : Ban A (8804683355136,0) := by
  intro h
  exact shut h z.conn 268288 11 0 (by decide) false
    id (by decide +kernel)
lemma c175 : Ban A (0,8804683355136) := by
  intro h
  exact shut h z.conn 268288 11 0 (by decide) true
    id (by decide +kernel)
lemma c176 : Ban A (3453154295808,0) := by
  intro h
  exact shut h z.conn 917504 17 0 (by decide) false
    id (by decide +kernel)
lemma c177 : Ban A (0,3453154295808) := by
  intro h
  exact shut h z.conn 917504 17 0 (by decide) true
    id (by decide +kernel)
lemma c178 : Ban A (15393431748609,0) := by
  intro h
  exact shut h z.conn 3145729 0 1 (by decide) false
    id (by decide +kernel)
lemma c179 : Ban A (0,15393431748609) := by
  intro h
  exact shut h z.conn 3145729 0 1 (by decide) true
    id (by decide +kernel)
lemma c180 : Ban A (13743901900800,0) := by
  intro h
  exact shut h z.conn 3670016 19 0 (by decide) false
    id (by decide +kernel)
lemma c181 : Ban A (0,13743901900800) := by
  intro h
  exact shut h z.conn 3670016 19 0 (by decide) true
    id (by decide +kernel)
lemma c182 : Ban A (0,71353499716) := by
  intro h
  exact shut h z.conn 120 3 0 (by decide) true
    id (by decide +kernel)
lemma c183 : Ban A (402654124,0) := by
  intro h
  exact shut h z.conn 712 3 0 (by decide) false
    id (by decide +kernel)
lemma c184 : Ban A (595591818,0) := by
  intro h
  exact shut h z.conn 780 2 0 (by decide) false
    id (by decide +kernel)
lemma c185 : Ban A (1649271248896,0) := by
  intro h
  exact shut h z.conn 2887680 12 0 (by decide) false
    id (by decide +kernel)
lemma c186 : Ban A (0,1649271248896) := by
  intro h
  exact shut h z.conn 2887680 12 0 (by decide) true
    id (by decide +kernel)
lemma c187 : Ban A (13744164044801,0) := by
  intro h
  exact shut h z.conn 3670017 0 1 (by decide) false
    id (by decide +kernel)
lemma c188 : Ban A (0,13744164044801) := by
  intro h
  exact shut h z.conn 3670017 0 1 (by decide) true
    id (by decide +kernel)
lemma c189 : Ban A (0,37612421224) := by
  intro h
  exact shut h z.conn 79 0 4 (by decide) true
    id (by decide +kernel)
lemma c190 : Ban A (0,72410464322) := by
  intro h
  exact shut h z.conn 124 2 0 (by decide) true
    id (by decide +kernel)
lemma c191 : Ban A (71756152964,0) := by
  intro h
  exact shut h z.conn 248 3 0 (by decide) false
    id (by decide +kernel)
lemma c192 : Ban A (34946941577,0) := by
  intro h
  exact shut h z.conn 782 1 0 (by decide) false
    id (by decide +kernel)
lemma c193 : Ban A (645923474,0) := by
  intro h
  exact shut h z.conn 796 2 0 (by decide) false
    id (by decide +kernel)
lemma c194 : Ban A (0,2566938692) := by
  intro h
  exact shut h z.conn 16504 3 0 (by decide) true
    id (by decide +kernel)
lemma c195 : Ban A (5239860382720,0) := by
  intro h
  exact shut h z.conn 493568 11 0 (by decide) false
    id (by decide +kernel)
lemma c196 : Ban A (0,5239860382720) := by
  intro h
  exact shut h z.conn 493568 11 0 (by decide) true
    id (by decide +kernel)
lemma c197 : Ban A (6047320381440,0) := by
  intro h
  exact shut h z.conn 3936256 12 0 (by decide) false
    id (by decide +kernel)
lemma c198 : Ban A (0,6047320381440) := by
  intro h
  exact shut h z.conn 3936256 12 0 (by decide) true
    id (by decide +kernel)
lemma c199 : Ban A (72813117570,0) := by
  intro h
  exact shut h z.conn 252 2 0 (by decide) false
    id (by decide +kernel)
lemma c200 : Ban A (0,103683195245) := by
  intro h
  exact shut h z.conn 438 1 0 (by decide) true
    id (by decide +kernel)
lemma c201 : Ban A (34997273233,0) := by
  intro h
  exact shut h z.conn 798 1 0 (by decide) false
    id (by decide +kernel)
lemma c202 : Ban A (0,34544288329) := by
  intro h
  exact shut h z.conn 910 1 0 (by decide) true
    id (by decide +kernel)
lemma c203 : Ban A (0,70070043164) := by
  intro h
  exact shut h z.conn 1000 3 0 (by decide) true
    id (by decide +kernel)
lemma c204 : Ban A (0,3623903298) := by
  intro h
  exact shut h z.conn 16508 2 0 (by decide) true
    id (by decide +kernel)
lemma c205 : Ban A (2969591940,0) := by
  intro h
  exact shut h z.conn 16632 3 0 (by decide) false
    id (by decide +kernel)
lemma c206 : Ban A (9487583056384,0) := by
  intro h
  exact shut h z.conn 465920 10 0 (by decide) false
    id (by decide +kernel)
lemma c207 : Ban A (0,9487583056384) := by
  intro h
  exact shut h z.conn 465920 10 0 (by decide) true
    id (by decide +kernel)
lemma c208 : Ban A (146032628736,0) := by
  intro h
  exact shut h z.conn 3020800 11 0 (by decide) false
    id (by decide +kernel)
lemma c209 : Ban A (0,146032628736) := by
  intro h
  exact shut h z.conn 3020800 11 0 (by decide) true
    id (by decide +kernel)
lemma c210 : Ban A (6047582525441,0) := by
  intro h
  exact shut h z.conn 3936257 0 1 (by decide) false
    id (by decide +kernel)
lemma c211 : Ban A (0,34594619985) := by
  intro h
  exact shut h z.conn 926 1 0 (by decide) true
    id (by decide +kernel)
lemma c212 : Ban A (4026556546,0) := by
  intro h
  exact shut h z.conn 16636 2 0 (by decide) false
    id (by decide +kernel)
lemma c213 : Ban A (0,4617677120788) := by
  intro h
  exact shut h z.conn 116248 3 0 (by decide) true
    id (by decide +kernel)
lemma c214 : Ban A (9517647831552,0) := by
  intro h
  exact shut h z.conn 474112 10 0 (by decide) false
    id (by decide +kernel)
lemma c215 : Ban A (11136850760192,0) := by
  intro h
  exact shut h z.conn 990208 10 0 (by decide) false
    id (by decide +kernel)
lemma c216 : Ban A (2491086294016,0) := by
  intro h
  exact shut h z.conn 2066432 11 0 (by decide) false
    id (by decide +kernel)
lemma c217 : Ban A (0,2491086294016) := by
  intro h
  exact shut h z.conn 2066432 11 0 (by decide) true
    id (by decide +kernel)
lemma c218 : Ban A (4544081761280,0) := by
  intro h
  exact shut h z.conn 4069376 11 0 (by decide) false
    id (by decide +kernel)
lemma c219 : Ban A (0,4544081761280) := by
  intro h
  exact shut h z.conn 4069376 11 0 (by decide) true
    id (by decide +kernel)
lemma c220 : Ban A (69063410178,0) := by
  intro h
  exact shut h z.conn 1020 2 0 (by decide) false
    id (by decide +kernel)
lemma c221 : Ban A (0,69063410178) := by
  intro h
  exact shut h z.conn 1020 2 0 (by decide) true
    id (by decide +kernel)
lemma c222 : Ban A (0,4618734085394) := by
  intro h
  exact shut h z.conn 116252 2 0 (by decide) true
    id (by decide +kernel)
lemma c223 : Ban A (0,4551667164272) := by
  intro h
  exact shut h z.conn 116640 5 0 (by decide) true
    id (by decide +kernel)
lemma c224 : Ban A (13778255372800,0) := by
  intro h
  exact shut h z.conn 506880 10 0 (by decide) false
    id (by decide +kernel)
lemma c225 : Ban A (11166915535360,0) := by
  intro h
  exact shut h z.conn 998400 10 0 (by decide) false
    id (by decide +kernel)
lemma c226 : Ban A (2220503353856,0) := by
  intro h
  exact shut h z.conn 2067456 10 0 (by decide) false
    id (by decide +kernel)
lemma c227 : Ban A (0,2220503353856) := by
  intro h
  exact shut h z.conn 2067456 10 0 (by decide) true
    id (by decide +kernel)
lemma c228 : Ban A (141737628160,0) := by
  intro h
  exact shut h z.conn 3087360 10 0 (by decide) false
    id (by decide +kernel)
lemma c229 : Ban A (0,141737628160) := by
  intro h
  exact shut h z.conn 3087360 10 0 (by decide) true
    id (by decide +kernel)
lemma c230 : Ban A (0,6051885885442) := by
  intro h
  exact shut h z.conn 3944451 0 2 (by decide) true
    id (by decide +kernel)
lemma c231 : Ban A (4544343905281,0) := by
  intro h
  exact shut h z.conn 4069377 0 1 (by decide) false
    id (by decide +kernel)
lemma c232 : Ban A (0,103414759937) := by
  intro h
  exact shut h z.conn 1022 1 0 (by decide) true
    id (by decide +kernel)
lemma c233 : Ban A (276849154,0) := by
  intro h
  exact shut h z.conn 17404 2 0 (by decide) false
    id (by decide +kernel)
lemma c234 : Ban A (0,276849154) := by
  intro h
  exact shut h z.conn 17404 2 0 (by decide) true
    id (by decide +kernel)
lemma c235 : Ban A (0,4551616832616) := by
  intro h
  exact shut h z.conn 116656 4 0 (by decide) true
    id (by decide +kernel)
lemma c236 : Ban A (0,6120915740948) := by
  intro h
  exact shut h z.conn 249368 3 0 (by decide) true
    id (by decide +kernel)
lemma c237 : Ban A (0,274884219904) := by
  intro h
  exact shut h z.conn 4167680 11 0 (by decide) true
    id (by decide +kernel)
lemma c238 : Ban A (0,103152615936) := by
  intro h
  exact shut h z.conn 1023 0 10 (by decide) true
    id (by decide +kernel)
lemma c239 : Ban A (34628198913,0) := by
  intro h
  exact shut h z.conn 17406 1 0 (by decide) false
    id (by decide +kernel)
lemma c240 : Ban A (0,34628198913) := by
  intro h
  exact shut h z.conn 17406 1 0 (by decide) true
    id (by decide +kernel)
lemma c241 : Ban A (0,6121972705554) := by
  intro h
  exact shut h z.conn 249372 2 0 (by decide) true
    id (by decide +kernel)
lemma c242 : Ban A (0,6054905784432) := by
  intro h
  exact shut h z.conn 249760 5 0 (by decide) true
    id (by decide +kernel)
lemma c243 : Ban A (4548647265282,0) := by
  intro h
  exact shut h z.conn 4077571 0 2 (by decide) false
    id (by decide +kernel)
lemma c244 : Ban A (0,4548647265282) := by
  intro h
  exact shut h z.conn 4077571 0 2 (by decide) true
    id (by decide +kernel)
lemma c245 : Ban A (275146363905,0) := by
  intro h
  exact shut h z.conn 4167681 0 1 (by decide) false
    id (by decide +kernel)
lemma c246 : Ban A (0,275146363905) := by
  intro h
  exact shut h z.conn 4167681 0 1 (by decide) true
    id (by decide +kernel)
lemma c247 : Ban A (4301279744,0) := by
  intro h
  exact shut h z.conn 4168704 10 0 (by decide) false
    id (by decide +kernel)
lemma c248 : Ban A (0,4301279744) := by
  intro h
  exact shut h z.conn 4168704 10 0 (by decide) true
    id (by decide +kernel)
lemma c249 : Ban A (34366054912,0) := by
  intro h
  exact shut h z.conn 17407 0 10 (by decide) false
    id (by decide +kernel)
lemma c250 : Ban A (4563423745,0) := by
  intro h
  exact shut h z.conn 25598 1 0 (by decide) false
    id (by decide +kernel)
lemma c251 : Ban A (0,6054855452776) := by
  intro h
  exact shut h z.conn 249776 4 0 (by decide) true
    id (by decide +kernel)
lemma c252 : Ban A (13460883449738,4131302594677) := by
  intro h
  exact missing h (word 0) (z.out 0) (by decide +kernel)
lemma c253 : Ban A (6726374610826,10865811433589) := by
  intro h
  exact missing h (word 1) (z.out 1) (by decide +kernel)
lemma c254 : Ban A (5077107824522,12515078219893) := by
  intro h
  exact missing h (word 2) (z.out 2) (by decide +kernel)
lemma c255 : Ban A (15221819878282,2370366166133) := by
  intro h
  exact missing h (word 3) (z.out 3) (by decide +kernel)
lemma c256 : Ban A (5011626350250,12580559694165) := by
  intro h
  exact missing h (word 4) (z.out 4) (by decide +kernel)
lemma c257 : Ban A (5010577774244,12581608270171) := by
  intro h
  exact missing h (word 5) (z.out 5) (by decide +kernel)
lemma c258 : Ban A (5008438679446,12583747364969) := by
  intro h
  exact missing h (word 6) (z.out 6) (by decide +kernel)
lemma c259 : Ban A (6659844560548,10932341483867) := by
  intro h
  exact missing h (word 7) (z.out 7) (by decide +kernel)
lemma c260 : Ban A (616826587812,16975359456603) := by
  intro h
  exact missing h (word 8) (z.out 8) (by decide +kernel)
lemma c261 : Ban A (617657060001,16974528984414) := by
  intro h
  exact missing h (word 9) (z.out 9) (by decide +kernel)
lemma c262 : Ban A (614687493014,16977498551401) := by
  intro h
  exact missing h (word 10) (z.out 10) (by decide +kernel)
lemma c263 : Ban A (6657705465750,10934480578665) := by
  intro h
  exact missing h (word 11) (z.out 11) (by decide +kernel)
lemma c264 : Ban A (617875163818,16974310880597) := by
  intro h
  exact missing h (word 12) (z.out 12) (by decide +kernel)
lemma c265 : Ban A (683356638090,16908829406325) := by
  intro h
  exact missing h (word 13) (z.out 13) (by decide +kernel)
lemma c266 : Ban A (15153150733206,2439035311209) := by
  intro h
  exact missing h (word 14) (z.out 14) (by decide +kernel)
lemma c267 : Ban A (15228329429378,2363856615037) := by
  intro h
  exact missing h (word 15) (z.out 15) (by decide +kernel)
lemma c268 : Ban A (10967724624258,6624461420157) := by
  intro h
  exact missing h (word 16) (z.out 16) (by decide +kernel)
lemma c269 : Ban A (12616991410562,4975194633853) := by
  intro h
  exact missing h (word 17) (z.out 17) (by decide +kernel)
lemma c270 : Ban A (13467393000834,4124793043581) := by
  intro h
  exact missing h (word 18) (z.out 18) (by decide +kernel)
lemma c271 : Ban A (17010742596994,581443447421) := by
  intro h
  exact missing h (word 19) (z.out 19) (by decide +kernel)
lemma c272 : Ban A (466460962194,17125725082221) := by
  intro h
  exact missing h (word 20) (z.out 20) (by decide +kernel)
lemma c273 : Ban A (13505980755346,4086205289069) := by
  intro h
  exact missing h (word 21) (z.out 21) (by decide +kernel)
lemma c274 : Ban A (15172427670930,2419758373485) := by
  intro h
  exact missing h (word 22) (z.out 22) (by decide +kernel)
lemma c275 : Ban A (15155289828004,2436896216411) := by
  intro h
  exact missing h (word 23) (z.out 23) (by decide +kernel)
lemma c276 : Ban A (13394353399460,4197832644955) := by
  intro h
  exact missing h (word 24) (z.out 24) (by decide +kernel)
lemma c277 : Ban A (13395183871649,4197002172766) := by
  intro h
  exact missing h (word 25) (z.out 25) (by decide +kernel)
lemma c278 : Ban A (6660675032737,10931511011678) := by
  intro h
  exact missing h (word 26) (z.out 26) (by decide +kernel)
lemma c279 : Ban A (5011408246433,12580777797982) := by
  intro h
  exact missing h (word 27) (z.out 27) (by decide +kernel)
lemma c280 : Ban A (15156120300193,2436065744222) := by
  intro h
  exact missing h (word 28) (z.out 28) (by decide +kernel)
lemma c281 : Ban A (13392214304662,4199971739753) := by
  intro h
  exact missing h (word 29) (z.out 29) (by decide +kernel)
lemma c282 : Ban A (13395401975466,4196784068949) := by
  intro h
  exact missing h (word 30) (z.out 30) (by decide +kernel)
lemma c283 : Ban A (15156338404010,2435847640405) := by
  intro h
  exact missing h (word 31) (z.out 31) (by decide +kernel)
lemma c284 : Ban A (6660893136554,10931292907861) := by
  intro h
  exact missing h (word 32) (z.out 32) (by decide +kernel)
lemma c285 : Ban A (0,6184752906240) := (r 15 (r 16 (r 10 (c3 z) (r 33 (c118 z) (c83 z))) (c131 z)) (c117 z))
lemma c286 : Ban A (37044117504,1073742080) := (r 23 (r 1 (c18 z) (r 2 (r 7 (r 24 (r 6 (c0 z) (r 25 (c32 z) (r 28 (c205 z) (c55 z)))) (c25 z)) (c1 z)) (c23 z))) (c61 z))
lemma c287 : Ban A (2097152,68794974722) := (r 0 (r 28 (c6 z) (c221 z)) (c13 z))
lemma c288 : Ban A (34361860096,4195072) := (r 7 (r 29 (r 31 (r 30 (r 23 (c60 z) (r 26 (c102 z) (r 36 (c104 z) (r 1 (r 0 (c14 z) (r 28 (c212 z) (c9 z))) (c287 z))))) (c286 z)) (c65 z)) (c63 z)) (c1 z))
lemma c289 : Ban A (536871168,512) := (r 6 (c0 z) (r 7 (r 23 (c58 z) (r 27 (c57 z) (r 30 (c59 z) (r 31 (c66 z) (c170 z))))) (c1 z)))
lemma c290 : Ban A (33554432,17051020165124) := (r 7 (r 10 (r 15 (c3 z) (r 14 (r 19 (r 20 (r 22 (c150 z) (r 11 (r 16 (r 37 (r 17 (c126 z) (r 34 (r 12 (c86 z) (r 38 (r 32 (c76 z) (r 13 (r 35 (r 9 (c72 z) (r 21 (r 8 (r 23 (c58 z) (r 26 (c102 z) (r 36 (c104 z) (r 1 (r 0 (c14 z) (r 29 (c289 z) (r 31 (r 3 (c34 z) (r 4 (r 6 (c0 z) (r 27 (r 5 (c44 z) (r 18 (r 30 (c59 z) (r 24 (r 28 (c272 z) (c53 z)) (c27 z))) (c147 z))) (c56 z))) (c39 z))) (c69 z)))) (c287 z))))) (c288 z)) (c165 z))) (c99 z)) (c95 z))) (c123 z))) (c139 z))) (c285 z)) (c119 z)) (c85 z))) (c163 z)) (c149 z)) (c113 z))) (c83 z)) (c1 z))
lemma c291 : Ban A (0,17051020165124) := (r 25 (c290 z) (r 3 (r 6 (c0 z) (r 5 (r 11 (r 10 (r 15 (c3 z) (r 16 (r 37 (r 17 (c126 z) (r 34 (r 12 (c86 z) (r 38 (r 32 (c76 z) (r 13 (r 14 (r 9 (c72 z) (r 19 (r 20 (r 22 (c150 z) (r 35 (r 21 (r 8 (r 29 (c289 z) (r 27 (r 24 (c171 z) (r 7 (r 30 (c59 z) (c27 z)) (c1 z))) (c56 z))) (c288 z)) (c165 z)) (c99 z))) (c163 z)) (c149 z))) (c113 z)) (c95 z))) (c123 z))) (c139 z))) (c285 z)) (c119 z))) (c83 z)) (c85 z)) (c52 z))) (c29 z)))
lemma c292 : Ban A (0,17051020165120) := (r 2 (r 10 (r 15 (c3 z) (r 38 (r 9 (c72 z) (r 14 (r 19 (r 20 (r 22 (c150 z) (r 11 (r 16 (r 37 (r 17 (c126 z) (r 34 (r 12 (c86 z) (r 32 (c76 z) (r 13 (r 35 (r 21 (r 8 (r 29 (c289 z) (r 31 (r 3 (c30 z) (r 7 (r 23 (c58 z) (r 26 (c102 z) (r 36 (c104 z) (r 1 (r 24 (c20 z) (c41 z)) (c287 z))))) (c1 z))) (c69 z))) (c288 z)) (c165 z)) (c99 z)) (c95 z)))) (c139 z))) (c285 z)) (c119 z)) (c85 z))) (c163 z)) (c149 z)) (c113 z))) (c123 z))) (c83 z)) (c291 z))
lemma c293 : Ban A (146032821248,9345848836096) := (r 11 (c78 z) (r 12 (r 16 (c208 z) (r 34 (r 17 (c134 z) (c129 z)) (c91 z))) (c89 z)))
lemma c294 : Ban A (0,17042430230528) := (r 18 (r 33 (r 19 (r 20 (r 21 (r 37 (r 10 (c293 z) (r 15 (r 38 (c122 z) (r 9 (r 16 (c118 z) (r 17 (r 34 (c134 z) (r 12 (r 32 (c228 z) (c77 z)) (c93 z))) (c129 z))) (c73 z))) (c2 z))) (c285 z)) (c165 z)) (c163 z)) (c149 z)) (c292 z)) (c147 z))
lemma c295 : Ban A (0,15393163313152) := (r 21 (r 22 (r 0 (c4 z) (r 28 (c10 z) (c179 z))) (c155 z)) (c165 z))
lemma c296 : Ban A (137438953472,16492674416640) := (r 39 (r 17 (c132 z) (r 18 (r 19 (c142 z) (c295 z)) (c137 z))) (c294 z))
lemma c297 : Ban A (1245544185856,8796093023232) := (r 15 (r 38 (c122 z) (r 9 (r 11 (c84 z) (r 12 (r 32 (c228 z) (c77 z)) (c89 z))) (c73 z))) (c2 z))
lemma c298 : Ban A (1236954251264,8796093416448) := (r 33 (c297 z) (r 11 (r 34 (r 12 (c86 z) (c175 z)) (c135 z)) (c79 z)))
lemma c299 : Ban A (1786710065152,8796093022208) := (r 18 (c142 z) (r 17 (c132 z) (r 10 (r 15 (c3 z) (r 16 (c130 z) (r 33 (c82 z) (c119 z)))) (c298 z))))
lemma c300 : Ban A (137438953472,15393162788864) := (r 40 (r 20 (r 21 (r 19 (r 39 (c299 z) (r 18 (r 34 (c140 z) (r 11 (r 10 (c80 z) (r 15 (r 17 (c136 z) (r 16 (r 38 (c120 z) (r 9 (r 32 (c172 z) (c77 z)) (c73 z))) (c129 z))) (c2 z))) (c91 z))) (c147 z))) (c295 z)) (c165 z)) (c163 z)) (c296 z))
lemma c301 : Ban A (557056,8933532106752) := (r 10 (c3 z) (r 16 (r 33 (c118 z) (r 11 (r 39 (r 18 (c142 z) (r 12 (r 34 (c86 z) (c135 z)) (c175 z))) (c133 z)) (c79 z))) (c127 z)))
lemma c302 : Ban A (549759614976,8804682957824) := (r 11 (r 40 (r 12 (c185 z) (r 34 (c138 z) (c93 z))) (c83 z)) (c79 z))
lemma c303 : Ban A (1108101693440,8796093022208) := (r 11 (c84 z) (r 34 (c138 z) (c91 z)))
lemma c304 : Ban A (262,15393699921929) := (r 24 (c20 z) (r 4 (r 6 (c0 z) (r 27 (r 5 (c44 z) (r 7 (r 25 (r 31 (c32 z) (r 9 (r 37 (c300 z) (r 15 (r 10 (c3 z) (r 39 (r 19 (r 17 (r 20 (r 21 (r 33 (r 40 (c303 z) (r 11 (r 34 (r 12 (c86 z) (r 14 (r 26 (r 13 (c102 z) (r 16 (c128 z) (r 22 (c150 z) (r 23 (c58 z) (r 28 (r 30 (c22 z) (r 38 (c122 z) (r 32 (r 35 (r 36 (c48 z) (c262 z)) (c17 z)) (c77 z)))) (c53 z)))))) (c41 z)) (c115 z))) (c141 z)) (c81 z))) (c302 z)) (c165 z)) (c163 z)) (c301 z)) (c145 z)) (c147 z))) (c117 z))) (c69 z))) (c52 z)) (c1 z))) (c56 z))) (c37 z)))
lemma c305 : Ban A (262,15393699921921) := (r 3 (r 6 (c0 z) (r 25 (c28 z) (r 5 (r 7 (r 31 (c30 z) (r 9 (r 27 (r 28 (c183 z) (c55 z)) (c56 z)) (c69 z))) (c1 z)) (c52 z)))) (c304 z))
lemma c306 : Ban A (258,15393699921921) := (r 2 (c305 z) (r 37 (c300 z) (r 15 (r 10 (c3 z) (r 39 (r 19 (r 17 (r 20 (r 21 (r 33 (r 38 (c122 z) (r 9 (r 31 (c64 z) (r 3 (r 7 (r 30 (c59 z) (r 24 (r 4 (c36 z) (r 25 (r 22 (c150 z) (r 28 (r 5 (c54 z) (r 6 (c0 z) (r 40 (c303 z) (r 11 (r 34 (r 12 (c86 z) (r 32 (r 23 (c58 z) (r 35 (r 13 (c100 z) (r 14 (r 16 (c128 z) (r 26 (c40 z) (r 27 (r 36 (c265 z) (c107 z)) (c56 z)))) (c115 z))) (c17 z))) (c77 z))) (c141 z)) (c81 z))))) (c9 z))) (c33 z))) (c27 z))) (c1 z)) (c31 z))) (c73 z))) (c302 z)) (c165 z)) (c163 z)) (c301 z)) (c145 z)) (c147 z))) (c117 z))))
lemma c307 : Ban A (258,15393699921920) := (r 6 (c0 z) (r 0 (r 21 (r 28 (c6 z) (r 5 (r 27 (r 4 (c44 z) (r 37 (c300 z) (r 15 (r 10 (c3 z) (r 39 (r 19 (r 17 (r 20 (r 33 (r 40 (c303 z) (r 11 (r 34 (r 12 (c86 z) (r 35 (c14 z) (r 13 (r 14 (r 26 (c102 z) (r 3 (r 24 (c171 z) (c43 z)) (c39 z))) (c115 z)) (c97 z)))) (c141 z)) (c81 z))) (c302 z)) (c163 z)) (c301 z)) (c145 z)) (c147 z))) (c117 z)))) (c56 z)) (c53 z))) (c165 z)) (c306 z)))
lemma c308 : Ban A (256,15393699921920) := (r 1 (c307 z) (r 7 (r 23 (c58 z) (r 0 (r 30 (c59 z) (r 2 (r 24 (r 35 (c169 z) (c19 z)) (c25 z)) (c23 z))) (c13 z))) (c1 z)))
lemma c309 : Ban A (1,15393699921922) := (r 6 (c0 z) (r 21 (r 28 (c6 z) (r 25 (r 8 (c308 z) (r 31 (r 2 (c32 z) (r 3 (c34 z) (r 5 (r 27 (r 4 (c44 z) (r 7 (r 9 (r 37 (c300 z) (r 15 (r 10 (c3 z) (r 39 (r 19 (r 17 (r 20 (r 33 (r 40 (c303 z) (r 11 (r 34 (r 12 (c86 z) (r 14 (r 26 (r 13 (c102 z) (r 16 (c128 z) (r 22 (c4 z) (r 30 (r 23 (c60 z) (r 24 (r 38 (c122 z) (r 32 (r 35 (r 36 (c50 z) (c261 z)) (c19 z)) (c77 z))) (c21 z))) (c23 z))))) (c39 z)) (c115 z))) (c141 z)) (c81 z))) (c302 z)) (c163 z)) (c301 z)) (c145 z)) (c147 z))) (c117 z))) (c63 z)) (c1 z))) (c56 z)) (c53 z)))) (c67 z))) (c55 z))) (c165 z)))
lemma c310 : Ban A (0,15393699921922) := (r 0 (c309 z) (r 7 (r 23 (r 30 (c60 z) (r 2 (r 8 (c308 z) (r 31 (r 3 (c30 z) (r 6 (c0 z) (r 25 (c32 z) (r 5 (r 27 (r 4 (c44 z) (r 9 (r 37 (c300 z) (r 15 (r 10 (c3 z) (r 39 (r 19 (r 17 (r 20 (r 21 (r 33 (r 40 (c303 z) (r 11 (r 34 (r 12 (c86 z) (r 38 (c122 z) (r 32 (r 35 (r 13 (c100 z) (r 14 (r 16 (c128 z) (r 22 (c150 z) (r 24 (r 26 (r 28 (r 36 (c50 z) (c260 z)) (c9 z)) (c39 z)) (c25 z)))) (c115 z))) (c15 z)) (c77 z)))) (c141 z)) (c81 z))) (c302 z)) (c165 z)) (c163 z)) (c301 z)) (c145 z)) (c147 z))) (c117 z))) (c63 z))) (c56 z)) (c52 z))))) (c67 z))) (c23 z))) (c13 z)) (c1 z)))
lemma c311 : Ban A (276840962,4096) := (r 35 (c18 z) (r 13 (c233 z) (c97 z)))
lemma c312 : Ban A (3221225474,8) := (r 24 (c24 z) (r 4 (r 2 (c22 z) (r 25 (r 26 (c166 z) (c41 z)) (c29 z))) (c37 z)))
lemma c313 : Ban A (0,15393699921921) := (r 1 (r 8 (c308 z) (r 19 (r 20 (r 22 (c150 z) (r 28 (r 9 (r 37 (c300 z) (r 14 (r 15 (r 10 (c3 z) (r 39 (r 17 (r 21 (r 33 (r 40 (c303 z) (r 11 (r 34 (r 12 (c86 z) (r 23 (c311 z) (r 30 (r 2 (c22 z) (r 31 (r 3 (r 6 (c0 z) (r 25 (c34 z) (r 5 (r 27 (r 4 (c44 z) (r 7 (r 38 (c122 z) (r 32 (r 35 (r 13 (c100 z) (r 16 (c128 z) (r 24 (c24 z) (r 36 (c50 z) (r 26 (c264 z) (c107 z)))))) (c17 z)) (c77 z))) (c1 z))) (c56 z)) (c52 z)))) (c312 z)) (c67 z))) (c61 z)))) (c141 z)) (c81 z))) (c302 z)) (c165 z)) (c301 z)) (c147 z))) (c117 z)) (c115 z))) (c63 z)) (c9 z))) (c163 z)) (c145 z))) (c310 z))
lemma c314 : Ban A (0,15393699921920) := (r 8 (c308 z) (r 0 (r 1 (r 23 (c12 z) (r 30 (r 31 (r 3 (r 6 (c0 z) (r 21 (r 28 (c6 z) (r 25 (c34 z) (c55 z))) (c165 z))) (c312 z)) (c67 z)) (c61 z))) (c310 z)) (c313 z)))
lemma c315 : Ban A (536871426,8) := (r 31 (c68 z) (r 2 (r 24 (c20 z) (r 4 (r 7 (r 8 (c62 z) (r 30 (c22 z) (r 23 (r 25 (r 26 (c193 z) (c41 z)) (c35 z)) (c61 z)))) (c1 z)) (c37 z))) (c31 z)))
lemma c316 : Ban A (83902464,134217728) := (r 4 (c42 z) (r 36 (c108 z) (c49 z)))
lemma c317 : Ban A (16,3690987522) := (r 6 (c0 z) (r 5 (r 36 (c46 z) (c190 z)) (c53 z)))
lemma c318 : Ban A (536887296,3221225482) := (r 25 (r 24 (r 7 (r 27 (c57 z) (r 26 (c316 z) (r 4 (r 28 (r 5 (c54 z) (r 36 (c168 z) (c51 z))) (c317 z)) (c39 z)))) (c1 z)) (c25 z)) (c35 z))
lemma c319 : Ban A (536887808,8) := (r 1 (c315 z) (r 7 (r 31 (c68 z) (r 30 (r 23 (c60 z) (r 0 (r 2 (r 24 (c26 z) (r 4 (r 25 (r 26 (r 35 (c201 z) (c19 z)) (c41 z)) (c35 z)) (c37 z))) (c31 z)) (c13 z))) (c318 z))) (c1 z)))
lemma c320 : Ban A (67125256,134217728) := (r 4 (c38 z) (r 36 (c108 z) (c49 z)))
lemma c321 : Ban A (35987128840,2) := (r 7 (r 23 (c60 z) (r 0 (r 2 (c26 z) (r 31 (c68 z) (r 25 (c192 z) (c33 z)))) (c13 z))) (c1 z))
lemma c322 : Ban A (34896609800,67108882) := (r 24 (r 30 (c321 z) (r 2 (r 25 (c28 z) (r 31 (c68 z) (c167 z))) (c23 z))) (c43 z))
lemma c323 : Ban A (536887808,4112) := (r 8 (c62 z) (r 7 (r 27 (c57 z) (r 3 (r 26 (c320 z) (r 36 (r 13 (c104 z) (r 35 (r 1 (r 23 (c18 z) (r 24 (r 30 (c24 z) (c61 z)) (c43 z))) (c322 z)) (c97 z))) (c49 z))) (c319 z))) (c1 z)))
lemma c324 : Ban A (8405506,4198400) := (r 0 (c12 z) (r 35 (c18 z) (r 13 (r 28 (c233 z) (c9 z)) (c97 z))))
lemma c325 : Ban A (2113536,36733718532) := (r 0 (r 6 (c0 z) (r 13 (r 36 (c104 z) (r 28 (c6 z) (c182 z))) (c97 z))) (c17 z))
lemma c326 : Ban A (4833952258,4198400) := (r 8 (c62 z) (r 23 (c324 z) (r 30 (r 2 (c22 z) (r 7 (r 27 (c57 z) (r 3 (r 26 (c320 z) (r 4 (r 24 (c36 z) (r 31 (c68 z) (r 35 (r 0 (c14 z) (r 25 (r 13 (c100 z) (r 36 (r 28 (c168 z) (c9 z)) (c107 z))) (c33 z))) (c325 z)))) (c323 z))) (c315 z))) (c1 z))) (c61 z))))
lemma c327 : Ban A (0,15393163051008) := (r 21 (r 6 (c0 z) (r 29 (r 19 (r 20 (r 22 (c150 z) (r 37 (c300 z) (r 15 (r 10 (c3 z) (r 39 (r 17 (r 33 (r 38 (c122 z) (r 32 (r 14 (r 40 (c303 z) (r 11 (r 34 (r 12 (c86 z) (r 9 (r 1 (c326 z) (r 3 (r 4 (r 24 (c36 z) (r 2 (r 25 (c28 z) (r 28 (r 0 (c6 z) (r 7 (r 30 (r 23 (c60 z) (c13 z)) (c25 z)) (c1 z))) (c55 z))) (c21 z))) (c323 z)) (c319 z))) (c73 z))) (c141 z)) (c81 z))) (c115 z)) (c77 z))) (c302 z)) (c301 z)) (c147 z))) (c117 z)))) (c163 z)) (c145 z)) (c314 z))) (c165 z))
lemma c328 : Ban A (0,15393162788864) := (r 19 (r 37 (c300 z) (r 15 (r 17 (r 18 (r 39 (c142 z) (r 40 (c136 z) (c285 z))) (c327 z)) (c301 z)) (c117 z))) (c295 z))
lemma c329 : Ban A (34359754781,256) := (r 31 (c30 z) (r 9 (r 6 (c0 z) (r 25 (c28 z) (r 28 (r 13 (c239 z) (r 26 (c38 z) (r 5 (r 36 (c46 z) (c107 z)) (c52 z)))) (c55 z)))) (c65 z)))
lemma c330 : Ban A (20,536871168) := (r 6 (c0 z) (r 27 (r 5 (c44 z) (r 31 (r 25 (c32 z) (c52 z)) (c67 z))) (c56 z)))
lemma c331 : Ban A (268435457,13194139533312) := (r 22 (c8 z) (r 19 (r 21 (c6 z) (r 41 (r 18 (c144 z) (r 39 (c148 z) (c181 z))) (c165 z))) (c155 z)))
lemma c332 : Ban A (34930163729,4466766004224) := (r 13 (r 7 (r 26 (r 9 (c201 z) (r 15 (r 10 (c3 z) (r 32 (c100 z) (c71 z))) (c113 z))) (c109 z)) (c1 z)) (c105 z))
lemma c333 : Ban A (16,276824578) := (r 6 (c0 z) (r 5 (r 36 (c46 z) (r 26 (r 24 (c42 z) (r 2 (r 25 (r 27 (c44 z) (r 29 (r 8 (c289 z) (r 31 (c32 z) (c65 z))) (c56 z))) (c55 z)) (c21 z))) (c221 z))) (c53 z)))
lemma c334 : Ban A (16,13194147921922) := (r 0 (r 28 (c331 z) (r 9 (r 6 (c0 z) (r 5 (r 27 (c44 z) (r 29 (r 35 (r 25 (r 36 (c46 z) (r 14 (r 3 (r 8 (c62 z) (r 2 (c329 z) (r 31 (c68 z) (r 7 (r 26 (c201 z) (r 30 (r 24 (c321 z) (c21 z)) (c317 z))) (c1 z))))) (c319 z)) (c332 z))) (c55 z)) (c19 z)) (c56 z))) (c53 z))) (c333 z))) (c13 z))
lemma c335 : Ban A (536871440,1073741826) := (r 7 (r 24 (r 3 (c36 z) (r 31 (c68 z) (r 25 (r 27 (c57 z) (r 26 (c42 z) (r 28 (r 14 (c318 z) (r 36 (c168 z) (c109 z))) (c317 z)))) (c35 z)))) (c25 z)) (c1 z))
lemma c336 : Ban A (16,13194139533314) := (r 7 (r 23 (r 30 (c60 z) (r 2 (r 24 (r 26 (c42 z) (r 6 (c0 z) (r 8 (c58 z) (r 29 (r 9 (c335 z) (r 31 (r 25 (c32 z) (r 5 (r 36 (c46 z) (r 13 (r 14 (r 28 (c205 z) (c55 z)) (c109 z)) (c107 z))) (c52 z))) (c65 z))) (c330 z))))) (c25 z)) (c23 z))) (c334 z)) (c1 z))
lemma c337 : Ban A (2147483656,13194139533314) := (r 7 (r 6 (c0 z) (r 25 (c34 z) (r 28 (r 0 (c331 z) (r 23 (r 2 (c30 z) (r 30 (c60 z) (c23 z))) (c13 z))) (c55 z)))) (c1 z))
lemma c338 : Ban A (71756152864,8) := (r 7 (r 2 (c191 z) (r 25 (c54 z) (c29 z))) (c1 z))
lemma c339 : Ban A (536870912,13194139533826) := (r 6 (c0 z) (r 8 (c289 z) (r 31 (r 3 (c337 z) (r 4 (c336 z) (r 24 (r 26 (r 7 (r 27 (c57 z) (r 36 (r 5 (r 28 (c338 z) (r 25 (r 2 (c32 z) (r 13 (c106 z) (r 14 (c108 z) (r 23 (r 30 (c60 z) (c23 z)) (c234 z))))) (c55 z))) (c45 z)) (c49 z))) (c1 z)) (c39 z)) (c37 z)))) (c65 z))))
lemma c340 : Ban A (256,2) := (r 7 (r 23 (c58 z) (r 0 (r 30 (c59 z) (r 2 (r 24 (r 35 (c169 z) (c19 z)) (c25 z)) (c23 z))) (c13 z))) (c1 z))
lemma c341 : Ban A (4,268435474) := (r 6 (c0 z) (r 25 (r 3 (c28 z) (r 8 (c340 z) (r 31 (c32 z) (r 9 (r 29 (r 14 (c319 z) (r 7 (r 27 (c57 z) (r 24 (r 30 (c26 z) (r 13 (r 26 (r 36 (c106 z) (c49 z)) (c39 z)) (c204 z))) (c37 z))) (c1 z))) (c67 z)) (c65 z))))) (c55 z)))
lemma c342 : Ban A (570425344,13194139533318) := (r 7 (r 30 (r 23 (c60 z) (r 0 (r 9 (r 24 (r 35 (r 3 (c192 z) (r 31 (c68 z) (c31 z))) (c19 z)) (c21 z)) (c339 z)) (c13 z))) (c23 z)) (c1 z))
lemma c343 : Ban A (34359738368,13262859026432) := (r 15 (r 10 (c3 z) (r 13 (r 12 (c96 z) (r 34 (r 32 (c100 z) (r 38 (r 33 (c122 z) (r 40 (r 17 (c138 z) (r 18 (c140 z) (c175 z))) (c83 z))) (c77 z))) (c93 z))) (c105 z))) (c113 z))
lemma c344 : Ban A (32768,4540057264130) := (r 10 (c3 z) (r 38 (r 16 (c120 z) (r 33 (c122 z) (c244 z))) (c77 z)))
lemma c345 : Ban A (4295002624,8589934592) := (r 38 (c74 z) (r 16 (r 10 (c3 z) (r 40 (c172 z) (c83 z))) (c125 z)))
lemma c346 : Ban A (32768,13194407968770) := (r 8 (c340 z) (r 4 (c336 z) (r 2 (c341 z) (r 6 (c0 z) (r 25 (r 29 (c342 z) (r 9 (r 7 (r 30 (r 23 (c60 z) (r 35 (r 5 (r 27 (r 36 (c50 z) (r 14 (r 37 (c110 z) (r 31 (r 3 (c337 z) (r 26 (r 13 (c102 z) (r 32 (r 12 (c98 z) (r 11 (r 33 (r 16 (c118 z) (r 39 (r 41 (r 19 (c148 z) (r 20 (r 22 (r 34 (c226 z) (c93 z)) (c155 z)) (c153 z))) (c328 z)) (c131 z))) (c345 z)) (c89 z))) (c344 z))) (c39 z))) (c67 z))) (c343 z))) (c56 z)) (c53 z)) (c19 z))) (c23 z)) (c1 z)) (c63 z))) (c55 z))))))
lemma c347 : Ban A (0,13194407968770) := (r 15 (c346 z) (r 10 (r 8 (c340 z) (r 4 (c336 z) (r 2 (c341 z) (r 6 (c0 z) (r 25 (r 29 (c342 z) (r 9 (r 38 (c72 z) (r 33 (r 11 (c78 z) (r 12 (r 7 (r 30 (r 23 (c60 z) (r 35 (r 13 (c96 z) (r 16 (r 37 (r 17 (c126 z) (r 32 (c70 z) (r 39 (c130 z) (r 40 (c82 z) (c230 z))))) (c117 z)) (c121 z))) (c19 z))) (c23 z)) (c1 z)) (c89 z))) (c123 z))) (c63 z))) (c55 z)))))) (c2 z)))
lemma c348 : Ban A (33571332,256) := (r 3 (c28 z) (r 31 (c32 z) (r 29 (c319 z) (c67 z))))
lemma c349 : Ban A (0,6053253228562) := (r 8 (c340 z) (r 6 (c0 z) (r 5 (r 27 (r 36 (c50 z) (c241 z)) (c56 z)) (c52 z))))
lemma c350 : Ban A (8589935104,13194139566082) := (r 4 (c336 z) (r 14 (r 8 (c340 z) (r 7 (r 28 (r 0 (c331 z) (r 23 (r 30 (c60 z) (r 2 (r 25 (c348 z) (r 10 (r 11 (c78 z) (r 12 (r 35 (r 13 (c96 z) (r 38 (c72 z) (r 16 (r 37 (r 17 (c126 z) (r 32 (c70 z) (r 39 (c130 z) (r 40 (c82 z) (r 29 (r 31 (c68 z) (r 26 (r 24 (r 27 (c57 z) (c316 z)) (c25 z)) (c167 z))) (c349 z)))))) (c117 z)) (c121 z)))) (c15 z)) (c89 z))) (c2 z))) (c23 z))) (c13 z))) (c347 z)) (c1 z))) (c113 z)))
lemma c351 : Ban A (822084096,12304) := (r 7 (r 27 (c57 z) (r 5 (r 25 (c54 z) (r 31 (c68 z) (r 3 (r 14 (c323 z) (r 26 (c40 z) (c103 z))) (c35 z)))) (c45 z))) (c1 z))
lemma c352 : Ban A (8589935104,13194139533314) := (r 15 (r 10 (c3 z) (r 38 (c122 z) (r 32 (r 28 (r 0 (c331 z) (r 35 (r 12 (c98 z) (r 11 (r 13 (c100 z) (r 6 (c0 z) (r 7 (r 23 (r 30 (c60 z) (r 2 (r 8 (c340 z) (r 24 (r 4 (c336 z) (r 29 (c351 z) (r 31 (r 25 (c32 z) (r 5 (r 27 (r 36 (c50 z) (r 14 (r 16 (c118 z) (r 37 (c110 z) (r 39 (r 41 (r 19 (c148 z) (r 20 (r 22 (r 34 (c226 z) (c93 z)) (c155 z)) (c153 z))) (c328 z)) (c131 z)))) (c105 z))) (c56 z)) (c52 z))) (c67 z)))) (c25 z))) (c23 z))) (c13 z)) (c1 z)))) (c89 z))) (c15 z))) (c347 z)) (c77 z)))) (c350 z))
lemma c353 : Ban A (0,13194139533826) := (r 8 (c340 z) (r 29 (c339 z) (c63 z)))
lemma c354 : Ban A (4294967808,8589934592) := (r 10 (c70 z) (r 11 (r 38 (c74 z) (r 15 (r 16 (r 40 (c172 z) (c83 z)) (c125 z)) (c123 z))) (c79 z)))
lemma c355 : Ban A (49152,4412542033938) := (r 6 (c0 z) (r 10 (c3 z) (r 9 (r 8 (c340 z) (r 2 (r 25 (c348 z) (r 5 (r 27 (r 38 (r 16 (c120 z) (r 37 (c110 z) (r 36 (c50 z) (c222 z)))) (c77 z)) (c56 z)) (c52 z))) (c23 z))) (c71 z))))
lemma c356 : Ban A (512,8589967360) := (r 10 (r 38 (c72 z) (c123 z)) (c2 z))
lemma c357 : Ban A (0,13194676404226) := (r 9 (r 33 (c352 z) (r 15 (r 7 (r 28 (r 0 (c331 z) (r 23 (r 30 (c60 z) (r 32 (c354 z) (r 4 (c336 z) (r 35 (r 6 (c0 z) (r 2 (r 8 (c340 z) (r 31 (r 25 (c32 z) (r 5 (r 27 (r 36 (c50 z) (r 14 (r 13 (r 3 (c337 z) (r 26 (c102 z) (c39 z))) (c355 z)) (c343 z))) (c56 z)) (c52 z))) (c67 z))) (c23 z))) (c15 z))))) (c13 z))) (c347 z)) (c1 z)) (c356 z))) (c353 z))
lemma c358 : Ban A (0,13194139533314) := (r 4 (c336 z) (r 7 (r 29 (r 27 (c57 z) (r 5 (r 28 (r 25 (c54 z) (r 9 (r 31 (c68 z) (r 3 (r 0 (c331 z) (r 23 (r 30 (c60 z) (r 24 (r 26 (c40 z) (c167 z)) (c25 z))) (c13 z))) (c35 z))) (c353 z))) (c347 z)) (c45 z))) (c357 z)) (c1 z)))
lemma c359 : Ban A (276824578,150994960) := (r 26 (r 36 (c220 z) (c49 z)) (c43 z))
lemma c360 : Ban A (536871426,33554432) := (r 3 (r 6 (c0 z) (r 28 (r 8 (c62 z) (r 31 (c68 z) (r 2 (r 30 (c22 z) (r 23 (r 24 (c20 z) (r 7 (r 27 (c57 z) (r 4 (r 26 (c38 z) (r 5 (r 36 (c46 z) (r 13 (r 14 (c233 z) (c109 z)) (c107 z))) (c52 z))) (c359 z))) (c1 z))) (c61 z))) (c33 z)))) (c55 z))) (c315 z))
lemma c361 : Ban A (2952790042,68719476736) := (r 2 (c30 z) (r 24 (c36 z) (r 7 (r 26 (c38 z) (r 13 (r 14 (r 30 (c212 z) (c27 z)) (c109 z)) (c107 z))) (c1 z))))
lemma c362 : Ban A (2,167772937) := (r 31 (r 30 (c312 z) (r 23 (r 6 (c0 z) (r 2 (r 24 (c20 z) (r 35 (c18 z) (c202 z))) (c29 z))) (c61 z))) (c35 z))
lemma c363 : Ban A (2,1241514753) := (r 3 (r 31 (r 2 (c30 z) (r 24 (r 4 (c36 z) (r 6 (c0 z) (r 26 (c40 z) (r 23 (r 35 (c18 z) (c211 z)) (c61 z))))) (c27 z))) (c65 z)) (c362 z))
lemma c364 : Ban A (4026531842,16) := (r 7 (r 27 (c57 z) (r 24 (c24 z) (r 26 (r 36 (c199 z) (c49 z)) (c43 z)))) (c1 z))
lemma c365 : Ban A (536870912,13194173087744) := (r 1 (r 7 (r 6 (c0 z) (r 28 (r 0 (c331 z) (r 9 (c360 z) (r 27 (c57 z) (r 8 (c289 z) (r 3 (r 30 (r 2 (c22 z) (r 31 (r 4 (r 26 (c38 z) (r 5 (r 36 (c46 z) (r 13 (r 14 (c212 z) (c109 z)) (c107 z))) (c52 z))) (c364 z)) (c33 z))) (c363 z)) (c362 z)))))) (c55 z))) (c1 z)) (c358 z))
lemma c366 : Ban A (69289902096,0) := (r 7 (r 5 (c46 z) (r 6 (c0 z) (r 28 (c168 z) (c53 z)))) (c1 z))
lemma c367 : Ban A (33554448,71017955332) := (r 6 (c0 z) (r 3 (r 26 (c38 z) (r 5 (r 28 (c54 z) (c182 z)) (c51 z))) (c31 z)))
lemma c368 : Ban A (3254779906,0) := (r 3 (c34 z) (r 24 (c24 z) (r 4 (r 26 (c166 z) (c41 z)) (c37 z))))
lemma c369 : Ban A (33554432,71017955332) := (r 4 (c367 z) (c49 z))
lemma c370 : Ban A (1644167170,0) := (r 2 (c22 z) (r 6 (c0 z) (r 24 (c24 z) (r 7 (r 27 (c57 z) (r 31 (c368 z) (r 36 (r 4 (c366 z) (r 26 (r 13 (c106 z) (r 14 (c108 z) (r 5 (r 28 (c54 z) (c194 z)) (c45 z)))) (c43 z))) (c369 z)))) (c1 z)))))
lemma c371 : Ban A (33554432,1090519056) := (r 2 (r 3 (c28 z) (c37 z)) (c27 z))
lemma c372 : Ban A (587202562,2147483904) := (r 2 (c20 z) (r 3 (r 7 (r 9 (r 30 (c24 z) (r 23 (c184 z) (c61 z))) (c65 z)) (c1 z)) (c31 z)))
lemma c373 : Ban A (536871168,0) := (r 6 (c0 z) (r 9 (c62 z) (r 7 (r 23 (c58 z) (r 27 (c57 z) (r 30 (c59 z) (r 31 (c66 z) (c170 z))))) (c1 z))))
lemma c374 : Ban A (33554432,34493956633) := (r 26 (r 36 (r 13 (c106 z) (r 14 (c108 z) (r 5 (r 28 (c54 z) (c240 z)) (c45 z)))) (c49 z)) (c39 z))
lemma c375 : Ban A (587202562,0) := (r 8 (c373 z) (r 30 (c24 z) (r 23 (r 0 (c12 z) (r 31 (r 9 (c68 z) (r 35 (c18 z) (r 7 (r 27 (c57 z) (r 3 (c34 z) (r 4 (r 26 (c42 z) (r 36 (c366 z) (r 5 (r 28 (c54 z) (c232 z)) (c51 z)))) (c374 z)))) (c1 z)))) (c372 z))) (c61 z))))
lemma c376 : Ban A (536870912,13194139533312) := (r 1 (r 25 (r 24 (c375 z) (r 30 (c370 z) (r 2 (r 3 (c28 z) (r 4 (r 7 (r 8 (c373 z) (r 31 (c32 z) (r 9 (r 23 (r 26 (c193 z) (c41 z)) (c61 z)) (c65 z)))) (c1 z)) (c37 z))) (c27 z)))) (c365 z)) (c358 z))
lemma c377 : Ban A (33554450,553648384) := (r 2 (c330 z) (r 31 (r 30 (c368 z) (c27 z)) (c67 z)))
lemma c378 : Ban A (16896,4409882837032) := (r 6 (c0 z) (r 15 (r 10 (c3 z) (r 26 (r 13 (c102 z) (r 32 (c354 z) (r 38 (r 16 (c120 z) (r 37 (c110 z) (c235 z))) (c77 z)))) (c41 z))) (c356 z)))
lemma c379 : Ban A (8589984256,13194139533312) := (r 16 (c118 z) (r 37 (c110 z) (r 39 (r 41 (r 18 (c146 z) (r 10 (c3 z) (r 17 (r 40 (c303 z) (r 11 (r 19 (c148 z) (r 20 (r 22 (r 38 (c122 z) (r 32 (r 34 (c226 z) (c141 z)) (c77 z))) (c155 z)) (c153 z))) (c81 z))) (c127 z)))) (c328 z)) (c131 z))))
lemma c380 : Ban A (33554432,13194156310536) := (r 4 (r 6 (c0 z) (r 29 (c376 z) (r 27 (r 5 (c44 z) (r 28 (r 0 (c331 z) (r 7 (r 1 (r 8 (r 23 (c58 z) (r 35 (r 36 (c48 z) (r 14 (r 30 (c59 z) (r 2 (r 31 (c32 z) (r 9 (r 33 (r 15 (c379 z) (r 10 (r 11 (c78 z) (r 12 (r 13 (c96 z) (r 38 (c72 z) (r 16 (r 37 (r 17 (c126 z) (r 32 (c70 z) (r 39 (c130 z) (r 40 (c82 z) (c251 z))))) (c117 z)) (c121 z)))) (c89 z))) (c2 z))) (c378 z)) (c69 z))) (c27 z))) (c343 z))) (c17 z))) (c377 z)) (c336 z)) (c1 z))) (c53 z))) (c56 z)))) (c37 z))
lemma c381 : Ban A (33554432,13194156310528) := (r 7 (r 29 (c376 z) (r 3 (r 31 (c34 z) (r 8 (r 2 (c28 z) (r 30 (c59 z) (c27 z))) (c67 z))) (c380 z))) (c1 z))
lemma c382 : Ban A (33558528,6054907873297) := (r 28 (r 5 (c54 z) (r 6 (c0 z) (r 35 (r 13 (c96 z) (c242 z)) (c17 z)))) (c7 z))
lemma c383 : Ban A (33570816,13196287049728) := (r 1 (r 24 (r 2 (c20 z) (r 3 (r 6 (c0 z) (r 10 (r 29 (c376 z) (r 9 (r 38 (c72 z) (r 33 (r 11 (c78 z) (r 4 (c36 z) (r 7 (r 8 (r 23 (c58 z) (r 16 (r 37 (r 17 (c126 z) (r 26 (c40 z) (r 30 (c24 z) (r 32 (c70 z) (r 39 (c130 z) (r 40 (c82 z) (r 12 (r 18 (r 41 (r 19 (c144 z) (r 20 (r 21 (c158 z) (r 0 (r 22 (r 28 (c8 z) (r 5 (r 35 (c14 z) (r 13 (r 27 (c171 z) (c56 z)) (c101 z))) (c53 z))) (c155 z)) (c382 z))) (c153 z))) (c300 z)) (c137 z)) (c89 z)))))))) (c117 z)) (c121 z))) (c67 z)) (c1 z)))) (c123 z))) (c69 z))) (c2 z))) (c31 z))) (c381 z)) (c358 z))
lemma c384 : Ban A (16793609,13198434500608) := (r 6 (c0 z) (r 28 (c331 z) (r 5 (r 1 (r 35 (c14 z) (r 13 (r 29 (c376 z) (r 27 (c171 z) (c56 z))) (c101 z))) (c347 z)) (c53 z))))
lemma c385 : Ban A (33570816,13196287016960) := (r 1 (r 24 (r 2 (c20 z) (r 3 (r 4 (c36 z) (r 15 (r 29 (c376 z) (r 9 (r 33 (c379 z) (r 10 (c3 z) (r 11 (r 32 (c345 z) (r 0 (c384 z) (r 38 (r 16 (c120 z) (r 37 (c110 z) (r 39 (r 41 (r 19 (c148 z) (r 20 (r 21 (c158 z) (r 28 (r 5 (c54 z) (r 6 (c0 z) (r 17 (r 40 (r 34 (c138 z) (r 12 (r 7 (r 8 (r 23 (c58 z) (r 35 (r 13 (c96 z) (r 26 (c40 z) (r 30 (c24 z) (c223 z)))) (c17 z))) (c67 z)) (c1 z)) (c93 z))) (c83 z)) (c127 z)))) (c7 z))) (c153 z))) (c328 z)) (c131 z)))) (c77 z)))) (c79 z)))) (c69 z))) (c383 z))) (c31 z))) (c381 z)) (c358 z))
lemma c386 : Ban A (33554432,13196287016960) := (r 14 (c385 z) (r 15 (r 10 (c3 z) (r 1 (r 24 (r 2 (c20 z) (r 3 (r 26 (c40 z) (r 13 (r 6 (c0 z) (r 29 (c376 z) (r 27 (r 36 (r 5 (c50 z) (r 28 (r 0 (c331 z) (r 7 (r 8 (r 23 (c58 z) (r 35 (r 12 (c96 z) (r 34 (r 32 (c100 z) (r 38 (r 33 (c122 z) (r 40 (r 17 (c138 z) (r 18 (c140 z) (c175 z))) (c83 z))) (c77 z))) (c93 z))) (c17 z))) (c67 z)) (c1 z))) (c53 z))) (c109 z)) (c56 z)))) (c103 z))) (c31 z))) (c381 z)) (c358 z))) (c113 z)))
lemma c387 : Ban A (0,34963718445) := (r 4 (r 6 (c0 z) (r 27 (r 36 (c48 z) (c200 z)) (c56 z))) (c39 z))
lemma c388 : Ban A (2432696834,536870953) := (r 8 (c64 z) (r 30 (c24 z) (r 23 (r 2 (c20 z) (r 35 (c18 z) (r 26 (r 4 (c42 z) (r 36 (c220 z) (c47 z))) (c387 z)))) (c61 z))))
lemma c389 : Ban A (34359771136,8796093022720) := (r 10 (c3 z) (r 32 (r 12 (c98 z) (r 34 (r 38 (r 33 (c122 z) (r 40 (r 17 (c138 z) (r 18 (c140 z) (c175 z))) (c83 z))) (c73 z)) (c93 z))) (c71 z)))
lemma c390 : Ban A (38654705664,8796093054976) := (r 10 (r 38 (c76 z) (r 33 (r 11 (c78 z) (r 12 (c98 z) (c89 z))) (c123 z))) (c2 z))
lemma c391 : Ban A (8589934592,4295000576) := (r 10 (r 11 (c78 z) (r 38 (r 16 (c124 z) (r 40 (c82 z) (c173 z))) (c75 z))) (c2 z))
lemma c392 : Ban A (2473901179904,5506148204544) := (r 11 (r 18 (r 19 (c144 z) (r 20 (r 22 (r 34 (c216 z) (c139 z)) (c155 z)) (c153 z))) (c137 z)) (c85 z))
lemma c393 : Ban A (301989888,13194139533312) := (r 0 (c331 z) (r 7 (r 5 (c54 z) (r 1 (r 24 (r 31 (r 3 (c34 z) (r 29 (c376 z) (r 9 (c388 z) (r 8 (r 23 (c58 z) (r 35 (r 15 (c389 z) (r 32 (c390 z) (r 33 (c391 z) (r 16 (r 10 (r 14 (r 38 (r 41 (r 37 (r 17 (c126 z) (r 40 (r 11 (c80 z) (r 34 (r 18 (c140 z) (r 39 (c130 z) (r 19 (c176 z) (c143 z)))) (c91 z))) (c392 z))) (c117 z)) (c328 z)) (c75 z)) (c113 z)) (c2 z)) (c119 z))))) (c17 z))) (c63 z))))) (c386 z)) (c381 z)) (c358 z))) (c1 z)))
lemma c394 : Ban A (0,1879048716) := (r 6 (c0 z) (r 5 (r 27 (r 4 (c44 z) (r 7 (r 8 (r 23 (c58 z) (r 36 (c50 z) (c203 z))) (c63 z)) (c1 z))) (c56 z)) (c53 z)))
lemma c395 : Ban A (33554432,13194139533312) := (r 1 (r 28 (c393 z) (r 31 (r 3 (c34 z) (r 24 (r 2 (c20 z) (r 30 (c24 z) (r 29 (c376 z) (r 9 (r 8 (c64 z) (r 23 (r 0 (c12 z) (r 21 (r 41 (r 20 (c158 z) (r 19 (r 18 (c144 z) (r 39 (c148 z) (c188 z))) (c153 z))) (c328 z)) (c7 z))) (c61 z))) (c394 z))))) (c381 z))) (c386 z))) (c358 z))
lemma c396 : Ban A (2,33554456) := (r 2 (r 24 (c20 z) (c37 z)) (c29 z))
lemma c397 : Ban A (268436012,536870912) := (r 7 (r 31 (c30 z) (r 8 (r 6 (c0 z) (r 27 (c183 z) (c56 z))) (c67 z))) (c1 z))
lemma c398 : Ban A (16896,4407223648260) := (r 6 (c0 z) (r 5 (r 27 (r 4 (c44 z) (r 7 (r 30 (r 8 (c59 z) (r 15 (r 10 (c3 z) (r 32 (c354 z) (r 38 (r 16 (c120 z) (r 36 (c50 z) (r 37 (c110 z) (r 13 (r 26 (c102 z) (c43 z)) (c213 z))))) (c77 z)))) (c356 z))) (c27 z)) (c1 z))) (c56 z)) (c52 z)))
lemma c399 : Ban A (512,13194156310528) := (r 1 (r 6 (c0 z) (r 25 (c381 z) (r 5 (r 29 (c376 z) (r 27 (r 4 (c44 z) (r 3 (r 28 (r 2 (c397 z) (r 7 (r 30 (r 8 (c59 z) (r 0 (c331 z) (r 23 (c60 z) (r 35 (r 36 (c50 z) (r 14 (r 33 (r 15 (c379 z) (r 10 (r 11 (c78 z) (r 26 (r 13 (c102 z) (r 38 (c72 z) (r 16 (r 37 (r 17 (c126 z) (r 32 (c390 z) (r 39 (c130 z) (r 40 (c82 z) (c236 z))))) (c117 z)) (c121 z)))) (c43 z))) (c2 z))) (c398 z)) (c343 z))) (c17 z))))) (c27 z)) (c1 z))) (c55 z)) (c396 z))) (c56 z))) (c52 z)))) (c358 z))
lemma c400 : Ban A (512,13194139533312) := (r 1 (r 24 (r 2 (c20 z) (r 25 (c395 z) (r 3 (r 6 (c0 z) (r 5 (r 26 (c40 z) (r 29 (c376 z) (r 27 (r 36 (c50 z) (r 13 (r 14 (c171 z) (c109 z)) (c107 z))) (c56 z)))) (c52 z))) (c29 z)))) (c399 z)) (c358 z))
lemma c401 : Ban A (0,13194139533312) := (r 1 (r 6 (c0 z) (r 25 (c395 z) (r 5 (r 29 (c376 z) (r 27 (r 4 (c44 z) (r 3 (r 9 (c400 z) (r 31 (r 2 (c30 z) (r 7 (r 8 (r 30 (c59 z) (r 24 (r 26 (c40 z) (r 36 (c50 z) (r 13 (r 28 (r 0 (c331 z) (r 23 (c58 z) (r 35 (r 14 (c171 z) (c343 z)) (c17 z)))) (c55 z)) (c107 z)))) (c27 z))) (c63 z)) (c1 z))) (c69 z))) (c396 z))) (c56 z))) (c52 z)))) (c358 z))
lemma c402 : Ban A (150994944,33554436) := (r 3 (r 6 (c0 z) (r 5 (r 26 (c40 z) (r 36 (c50 z) (r 13 (r 14 (c171 z) (c109 z)) (c107 z)))) (c52 z))) (c29 z))
lemma c403 : Ban A (0,9487582794240) := (r 17 (r 34 (r 18 (c134 z) (c207 z)) (c93 z)) (c133 z))
lemma c404 : Ban A (16384,8800387994112) := (r 10 (r 11 (r 35 (r 15 (c389 z) (r 33 (c391 z) (r 16 (r 42 (r 37 (c114 z) (r 39 (r 17 (c128 z) (r 40 (c80 z) (r 18 (r 34 (r 38 (c195 z) (c75 z)) (c93 z)) (c137 z)))) (c403 z))) (c401 z)) (c119 z)))) (c99 z)) (c89 z)) (c71 z))
lemma c405 : Ban A (268460032,8800396378624) := (r 10 (r 12 (r 38 (r 0 (c245 z) (r 35 (c96 z) (c17 z))) (c75 z)) (c404 z)) (c71 z))
lemma c406 : Ban A (268460032,8796101411328) := (r 42 (r 15 (c112 z) (r 10 (r 32 (r 12 (c94 z) (r 11 (r 38 (c76 z) (r 33 (c78 z) (c123 z))) (c89 z))) (c405 z)) (c2 z))) (c401 z))
lemma c407 : Ban A (2748779134976,1099511627776) := (r 17 (c128 z) (r 18 (c146 z) (c137 z)))
lemma c408 : Ban A (4563402752,8933540397056) := (r 10 (r 38 (c76 z) (r 33 (r 40 (c82 z) (r 35 (c390 z) (r 0 (r 21 (c6 z) (r 41 (r 16 (r 39 (c407 z) (r 17 (r 11 (c78 z) (r 34 (r 18 (c134 z) (r 19 (r 20 (r 42 (c152 z) (c117 z)) (c161 z)) (c143 z))) (c91 z))) (c133 z))) (c121 z)) (c165 z))) (c17 z)))) (c123 z))) (c2 z))
lemma c409 : Ban A (0,8796095119361) := (r 20 (r 22 (r 42 (c156 z) (c401 z)) (c5 z)) (c161 z))
lemma c410 : Ban A (2199025614848,4194304) := (r 19 (c144 z) (r 20 (c158 z) (c151 z)))
lemma c411 : Ban A (0,11544872091648) := (r 19 (r 20 (r 42 (c152 z) (c328 z)) (c163 z)) (c149 z))
lemma c412 : Ban A (4096,1108101824512) := (r 11 (r 34 (c86 z) (c141 z)) (c85 z))
lemma c413 : Ban A (2102272,9491881918464) := (r 17 (r 41 (r 18 (c410 z) (r 40 (r 11 (c80 z) (r 34 (c138 z) (c91 z))) (c412 z))) (c411 z)) (c133 z))
lemma c414 : Ban A (2748781166592,4194304) := (r 19 (c148 z) (r 20 (c158 z) (c151 z)))
lemma c415 : Ban A (1099511890944,8796093022208) := (r 11 (c80 z) (r 34 (c140 z) (c91 z)))
lemma c416 : Ban A (268451840,8796101411328) := (r 42 (r 15 (c112 z) (r 13 (c406 z) (r 37 (c114 z) (r 32 (c408 z) (r 33 (c391 z) (r 16 (r 10 (r 12 (r 38 (r 0 (c245 z) (r 21 (r 22 (c10 z) (r 39 (r 17 (c128 z) (r 41 (c414 z) (r 20 (r 19 (c152 z) (r 18 (r 40 (c415 z) (r 11 (r 34 (c86 z) (c139 z)) (c85 z))) (c145 z))) (c163 z)))) (c413 z))) (c409 z))) (c75 z)) (c95 z)) (c2 z)) (c119 z))))))) (c401 z))
lemma c417 : Ban A (584115552256,8796093039104) := (r 15 (c389 z) (r 32 (c390 z) (r 33 (c391 z) (r 16 (r 37 (c130 z) (c111 z)) (c119 z)))))
lemma c418 : Ban A (32768,1099511628288) := (r 10 (c3 z) (r 33 (r 38 (c122 z) (c73 z)) (c83 z)))
lemma c419 : Ban A (8858370048,8796101444096) := (r 10 (r 11 (c78 z) (r 12 (r 32 (r 38 (c76 z) (r 16 (r 14 (c416 z) (r 37 (r 42 (r 0 (c231 z) (r 35 (c98 z) (c17 z))) (c401 z)) (c111 z))) (c121 z))) (c391 z)) (c89 z))) (c2 z))
lemma c420 : Ban A (268435458,9895613039104) := (r 15 (c418 z) (r 33 (c419 z) (r 11 (r 16 (r 14 (c416 z) (r 37 (r 17 (c126 z) (r 34 (r 12 (c86 z) (r 10 (r 38 (r 32 (c76 z) (r 35 (r 0 (c14 z) (r 21 (r 39 (c130 z) (r 41 (r 18 (r 22 (c10 z) (c410 z)) (c137 z)) (c411 z))) (c409 z))) (c99 z))) (c123 z)) (c2 z))) (c139 z))) (c111 z))) (c119 z)) (c85 z))))
lemma c421 : Ban A (1099780063232,8796101444096) := (r 10 (r 33 (c82 z) (r 16 (r 11 (c80 z) (r 34 (r 18 (c140 z) (r 14 (c416 z) (r 37 (r 39 (c130 z) (r 19 (r 41 (c176 z) (c147 z)) (c143 z))) (c111 z)))) (c91 z))) (c119 z))) (c2 z))
lemma c422 : Ban A (256,8796093022724) := (r 7 (r 23 (c58 z) (r 30 (c59 z) (r 24 (r 6 (c0 z) (r 29 (c289 z) (r 27 (r 25 (r 31 (r 3 (c34 z) (r 28 (r 1 (r 40 (r 15 (r 35 (c389 z) (r 0 (r 10 (c3 z) (r 38 (r 33 (c122 z) (r 11 (r 16 (c120 z) (r 42 (r 37 (c116 z) (r 17 (r 34 (c138 z) (r 12 (r 39 (c210 z) (c131 z)) (c93 z))) (c127 z))) (c401 z))) (c79 z))) (c73 z))) (c17 z))) (c421 z)) (c420 z)) (c340 z)) (c394 z))) (c69 z)) (c402 z)) (c56 z)))) (c27 z)))) (c1 z))
lemma c423 : Ban A (0,34359739141) := (r 7 (r 23 (r 30 (c60 z) (r 24 (r 29 (r 27 (c57 z) (r 1 (r 25 (c375 z) (c363 z)) (c15 z))) (c63 z)) (c27 z))) (c17 z)) (c1 z))
lemma c424 : Ban A (32768,8796093022724) := (r 7 (r 6 (c0 z) (r 35 (c389 z) (r 8 (c422 z) (r 0 (r 10 (c3 z) (r 38 (r 33 (c122 z) (r 11 (r 16 (c120 z) (r 42 (r 37 (c116 z) (r 17 (r 40 (r 34 (c138 z) (r 12 (r 39 (r 28 (c210 z) (r 25 (r 31 (r 3 (c34 z) (r 32 (r 13 (c94 z) (r 14 (c112 z) (r 36 (r 29 (r 4 (c366 z) (r 24 (r 1 (c375 z) (r 23 (r 30 (c60 z) (c23 z)) (c19 z))) (c37 z))) (c63 z)) (c105 z)))) (c71 z))) (c65 z)) (c55 z))) (c131 z)) (c93 z))) (c418 z)) (c127 z))) (c401 z))) (c79 z))) (c73 z))) (c423 z))))) (c1 z))
lemma c425 : Ban A (0,34359738374) := (r 7 (r 23 (r 30 (c60 z) (c23 z)) (c19 z)) (c1 z))
lemma c426 : Ban A (0,8830452761092) := (r 15 (c424 z) (r 6 (c0 z) (r 8 (c422 z) (r 31 (r 0 (r 1 (r 23 (c12 z) (r 30 (r 25 (c368 z) (r 28 (r 40 (c421 z) (c420 z)) (c55 z))) (c61 z))) (c425 z)) (c423 z)) (c65 z)))))
lemma c427 : Ban A (34359738370,8796093055744) := (r 6 (c0 z) (r 31 (r 23 (c18 z) (r 30 (r 25 (c368 z) (r 28 (r 40 (c421 z) (c420 z)) (c55 z))) (c61 z))) (c65 z)))
lemma c428 : Ban A (0,8796126577156) := (r 15 (c424 z) (r 35 (r 32 (c390 z) (r 33 (c391 z) (r 6 (c0 z) (r 28 (r 7 (r 8 (c422 z) (r 1 (c427 z) (r 30 (r 23 (c60 z) (r 40 (c421 z) (r 11 (r 16 (r 14 (c416 z) (r 37 (r 17 (c126 z) (r 34 (r 12 (c86 z) (r 0 (r 21 (c6 z) (r 22 (c8 z) (c248 z))) (c13 z))) (c139 z))) (c111 z))) (c119 z)) (c85 z)))) (c23 z)))) (c1 z)) (c55 z))))) (c426 z)))
lemma c429 : Ban A (536870912,32) := (r 7 (r 27 (c57 z) (r 4 (r 6 (c0 z) (r 25 (r 28 (r 36 (c168 z) (c51 z)) (c53 z)) (c52 z))) (c45 z))) (c1 z))
lemma c430 : Ban A (0,8796093022724) := (r 15 (c424 z) (r 8 (c422 z) (r 35 (r 1 (c427 z) (r 25 (r 31 (r 3 (c34 z) (r 29 (r 5 (r 28 (c54 z) (r 7 (r 30 (r 23 (c60 z) (r 4 (c333 z) (r 26 (r 27 (c57 z) (r 36 (r 13 (c106 z) (r 14 (c108 z) (c234 z))) (c49 z))) (c39 z)))) (c23 z)) (c1 z))) (c429 z)) (c63 z))) (c65 z)) (c428 z))) (c426 z))))
lemma c431 : Ban A (0,2147484160) := (r 29 (r 8 (c289 z) (c65 z)) (c69 z))
lemma c432 : Ban A (0,8800396411392) := (r 33 (c391 z) (r 6 (c0 z) (r 2 (r 31 (r 25 (c32 z) (r 28 (r 40 (c421 z) (r 11 (r 16 (r 14 (c416 z) (r 37 (r 17 (c126 z) (r 34 (r 12 (c86 z) (r 1 (c420 z) (r 0 (r 21 (c6 z) (r 22 (c8 z) (c248 z))) (c13 z)))) (c139 z))) (c111 z))) (c119 z)) (c85 z))) (c55 z))) (c431 z)) (c430 z))))
lemma c433 : Ban A (34359738368,8796093039104) := (r 15 (c389 z) (r 32 (c390 z) (r 33 (c391 z) (r 16 (r 39 (c417 z) (r 41 (r 23 (r 0 (c16 z) (r 21 (r 6 (c0 z) (r 2 (r 31 (r 25 (c32 z) (r 28 (r 22 (c10 z) (r 18 (c410 z) (r 19 (r 37 (r 17 (c126 z) (r 34 (r 40 (c176 z) (c137 z)) (c135 z))) (c111 z)) (c143 z)))) (c55 z))) (c431 z)) (c430 z))) (c409 z))) (c432 z)) (c411 z))) (c119 z)))))
lemma c434 : Ban A (34359738368,8796093022720) := (r 15 (c389 z) (r 32 (c390 z) (r 14 (r 12 (r 13 (c96 z) (r 23 (r 1 (c18 z) (r 7 (r 30 (c60 z) (r 24 (r 8 (c58 z) (r 29 (r 27 (c57 z) (r 26 (c316 z) (r 2 (r 31 (r 3 (c30 z) (r 4 (r 6 (c0 z) (r 25 (c32 z) (r 5 (r 36 (c46 z) (c107 z)) (c52 z)))) (c39 z))) (c431 z)) (c430 z)))) (c63 z))) (c25 z))) (c1 z))) (c432 z))) (c404 z)) (c433 z))))
lemma c435 : Ban A (2701148164,0) := (r 7 (r 6 (c0 z) (r 25 (c32 z) (r 28 (r 13 (c205 z) (r 27 (c57 z) (r 26 (c316 z) (r 3 (c30 z) (r 4 (r 5 (r 36 (c46 z) (c107 z)) (c52 z)) (c39 z)))))) (c55 z)))) (c1 z))
lemma c436 : Ban A (16384,8796093022720) := (r 2 (r 31 (r 3 (c30 z) (r 6 (c0 z) (r 7 (r 25 (c32 z) (r 28 (r 23 (r 8 (c58 z) (r 29 (r 24 (c435 z) (r 4 (r 5 (r 27 (c44 z) (r 35 (c434 z) (r 0 (r 30 (c60 z) (r 1 (c12 z) (c25 z))) (c202 z)))) (c52 z)) (c37 z))) (c63 z))) (c416 z)) (c55 z))) (c1 z)))) (c431 z)) (c430 z))
lemma c437 : Ban A (8388610,167772936) := (r 0 (c12 z) (c362 z))
lemma c438 : Ban A (2768240644,0) := (r 4 (c42 z) (r 7 (r 27 (c57 z) (r 6 (c0 z) (r 25 (c32 z) (r 28 (r 36 (c191 z) (c49 z)) (c55 z))))) (c1 z)))
lemma c439 : Ban A (8388608,184549896) := (r 7 (r 8 (c58 z) (r 1 (c437 z) (r 30 (c60 z) (c25 z)))) (c1 z))
lemma c440 : Ban A (2147483648,34368127240) := (r 30 (r 1 (c312 z) (c19 z)) (c61 z))
lemma c441 : Ban A (536870916,34359738880) := (r 8 (c289 z) (r 31 (r 3 (c30 z) (r 23 (r 25 (c32 z) (r 7 (r 27 (c57 z) (r 24 (r 14 (c435 z) (r 26 (c438 z) (r 4 (r 5 (r 36 (c46 z) (c109 z)) (c429 z)) (c39 z)))) (c439 z))) (c1 z))) (c440 z))) (c431 z)))
lemma c442 : Ban A (0,8796093022720) := (r 2 (r 31 (r 3 (c30 z) (r 35 (c434 z) (r 29 (c441 z) (r 8 (r 1 (r 25 (c32 z) (r 4 (r 6 (c0 z) (r 5 (r 27 (c44 z) (c56 z)) (c52 z))) (c396 z))) (c340 z)) (c63 z))))) (c431 z)) (c430 z))
lemma c443 : Ban A (0,37606129704) := (r 6 (c0 z) (r 0 (r 28 (r 21 (c6 z) (r 22 (c8 z) (c189 z))) (c53 z)) (c17 z)))
lemma c444 : Ban A (2560,32768) := (r 10 (r 33 (c78 z) (r 38 (c72 z) (c123 z))) (c2 z))
lemma c445 : Ban A (34359746560,8796093022208) := (r 12 (c96 z) (r 11 (r 9 (r 15 (r 10 (c3 z) (r 32 (c100 z) (r 38 (r 33 (c122 z) (r 16 (c120 z) (r 42 (r 37 (c116 z) (r 17 (r 34 (r 40 (c138 z) (c83 z)) (c93 z)) (c127 z))) (c401 z)))) (c77 z)))) (c444 z)) (c434 z)) (c89 z)))
lemma c446 : Ban A (131330,8796093022216) := (r 9 (r 31 (c64 z) (r 2 (r 24 (c20 z) (r 7 (r 23 (c58 z) (r 4 (r 6 (c0 z) (r 29 (c373 z) (r 27 (r 5 (c44 z) (r 30 (c59 z) (r 35 (r 0 (c14 z) (r 13 (c445 z) (r 36 (c48 z) (r 14 (r 42 (r 15 (c112 z) (r 10 (r 11 (c444 z) (r 12 (r 38 (c72 z) (r 16 (r 34 (r 18 (c134 z) (r 39 (c128 z) (r 19 (r 20 (c152 z) (r 21 (r 28 (r 22 (c10 z) (r 25 (r 26 (r 32 (c390 z) (r 33 (r 37 (c114 z) (r 40 (c82 z) (r 41 (c263 z) (c147 z)))) (c356 z))) (c41 z)) (c35 z))) (c53 z)) (c409 z))) (c143 z)))) (c91 z)) (c121 z))) (c89 z))) (c2 z))) (c401 z)) (c105 z))))) (c443 z)))) (c56 z)))) (c37 z))) (c1 z))) (c31 z))) (c442 z))
lemma c447 : Ban A (256,8796093022216) := (r 1 (r 9 (r 31 (c64 z) (r 2 (r 24 (c20 z) (r 7 (r 23 (c58 z) (r 4 (r 6 (c0 z) (r 29 (c373 z) (r 27 (r 5 (c44 z) (r 30 (c59 z) (r 35 (r 0 (c14 z) (r 13 (c445 z) (r 36 (c48 z) (r 14 (r 42 (r 15 (c112 z) (r 10 (r 11 (c444 z) (r 12 (r 17 (c446 z) (r 37 (c114 z) (r 16 (r 33 (r 40 (c82 z) (r 18 (r 39 (r 19 (c142 z) (r 21 (r 28 (r 22 (c10 z) (r 20 (r 25 (r 26 (r 32 (c390 z) (r 34 (r 38 (c72 z) (r 41 (c146 z) (c258 z))) (c91 z))) (c41 z)) (c35 z)) (c151 z))) (c53 z)) (c409 z))) (c133 z)) (c137 z))) (c356 z)) (c127 z)))) (c89 z))) (c2 z))) (c401 z)) (c105 z))))) (c443 z)))) (c56 z)))) (c37 z))) (c1 z))) (c31 z))) (c442 z)) (c340 z))
lemma c448 : Ban A (530,264) := (r 29 (c315 z) (r 2 (c330 z) (r 25 (r 24 (r 26 (c42 z) (r 6 (c0 z) (r 27 (r 36 (c48 z) (r 13 (r 14 (r 31 (r 30 (c312 z) (r 23 (r 5 (c44 z) (r 28 (c233 z) (c53 z))) (c61 z))) (c31 z)) (c109 z)) (c107 z))) (c56 z)))) (c377 z)) (c29 z))))
lemma c449 : Ban A (2164261378,41) := (r 6 (c0 z) (r 28 (r 29 (c68 z) (c388 z)) (c53 z)))
lemma c450 : Ban A (8663334912,8830452793344) := (r 10 (r 11 (c78 z) (r 12 (r 9 (r 38 (c72 z) (r 16 (r 32 (c70 z) (r 13 (r 14 (c102 z) (r 37 (r 6 (c0 z) (r 28 (c10 z) (r 25 (r 42 (c218 z) (c395 z)) (c55 z)))) (c111 z))) (c101 z))) (c121 z))) (c442 z)) (c89 z))) (c2 z))
lemma c451 : Ban A (8657043456,8899440672769) := (r 22 (r 21 (r 15 (r 10 (c3 z) (r 6 (c0 z) (r 25 (r 42 (r 14 (c112 z) (r 38 (c122 z) (r 12 (r 32 (r 13 (c94 z) (c105 z)) (c77 z)) (c246 z)))) (c395 z)) (c55 z)))) (c450 z)) (c7 z)) (c9 z))
lemma c452 : Ban A (2,8796093022216) := (r 9 (r 8 (c447 z) (r 4 (c448 z) (r 24 (r 30 (c24 z) (r 23 (r 0 (c12 z) (r 2 (c20 z) (r 31 (r 5 (r 6 (c0 z) (r 29 (c315 z) (r 27 (r 36 (c50 z) (r 25 (r 28 (c54 z) (r 26 (r 35 (c18 z) (r 33 (c451 z) (r 15 (r 10 (c3 z) (r 11 (r 32 (c354 z) (r 12 (r 38 (r 16 (c120 z) (r 42 (r 37 (c116 z) (r 17 (r 21 (r 22 (r 39 (r 40 (c197 z) (c83 z)) (c131 z)) (c9 z)) (c409 z)) (c127 z))) (c401 z))) (c77 z)) (c99 z))) (c79 z))) (c356 z)))) (c39 z))) (c396 z))) (c56 z)))) (c449 z)) (c31 z)))) (c61 z))) (c37 z)))) (c442 z))
lemma c453 : Ban A (0,10995116539904) := (r 19 (r 20 (r 42 (c152 z) (c327 z)) (c163 z)) (c145 z))
lemma c454 : Ban A (8246339442688,0) := (r 22 (c197 z) (c414 z))
lemma c455 : Ban A (274877939712,8796093022208) := (r 16 (c120 z) (r 42 (r 37 (c116 z) (r 39 (r 17 (r 10 (c3 z) (r 33 (c122 z) (r 40 (r 18 (c136 z) (r 41 (r 34 (c138 z) (r 12 (r 11 (r 21 (c454 z) (r 20 (r 22 (c156 z) (r 0 (r 28 (c210 z) (c11 z)) (c409 z))) (c161 z))) (c79 z)) (c93 z))) (c453 z))) (c83 z)))) (c127 z)) (c131 z))) (c401 z)))
lemma c456 : Ban A (549755813888,10170484671488) := (r 41 (r 18 (c146 z) (r 11 (r 20 (r 9 (r 42 (r 22 (c156 z) (r 12 (r 34 (c86 z) (c141 z)) (c237 z))) (c400 z)) (c73 z)) (c161 z)) (c81 z))) (c165 z))
lemma c457 : Ban A (0,12232066924544) := (r 18 (r 39 (r 19 (c142 z) (r 17 (r 34 (c134 z) (c177 z)) (c127 z))) (c131 z)) (c453 z))
lemma c458 : Ban A (32768,8796093022208) := (r 10 (c3 z) (r 38 (c455 z) (r 32 (r 9 (r 33 (r 16 (c118 z) (r 42 (r 37 (c116 z) (r 17 (r 40 (c303 z) (r 11 (r 14 (c112 z) (r 39 (r 21 (r 41 (r 22 (r 0 (c4 z) (r 28 (c10 z) (r 12 (r 18 (c146 z) (r 34 (c86 z) (c141 z))) (c246 z)))) (c414 z)) (c457 z)) (c456 z)) (c131 z))) (c81 z))) (c127 z))) (c401 z))) (c354 z)) (c442 z)) (c77 z))))
lemma c459 : Ban A (4423822676992,549755813888) := (r 37 (c218 z) (r 17 (r 18 (c134 z) (r 19 (c154 z) (c143 z))) (c133 z)))
lemma c460 : Ban A (33579048,1073741824) := (r 2 (c28 z) (r 24 (r 4 (c36 z) (r 36 (c104 z) (r 27 (c171 z) (c49 z)))) (c27 z)))
lemma c461 : Ban A (33570816,8830452760584) := (r 1 (c452 z) (r 9 (r 8 (c447 z) (r 2 (c348 z) (c425 z))) (c436 z)))
lemma c462 : Ban A (33570848,8830452760576) := (r 3 (r 2 (c28 z) (r 6 (c0 z) (r 1 (r 9 (r 15 (c458 z) (r 10 (r 32 (c70 z) (r 13 (r 30 (r 24 (c24 z) (r 26 (c102 z) (r 4 (r 27 (c44 z) (r 28 (c54 z) (r 31 (c34 z) (r 36 (c104 z) (c182 z))))) (c43 z)))) (c460 z)) (c101 z))) (c2 z))) (c436 z)) (c425 z)))) (c461 z))
lemma c463 : Ban A (2199025352704,8796898328576) := (r 15 (c458 z) (r 10 (r 9 (r 38 (c72 z) (r 33 (r 40 (c82 z) (r 16 (r 39 (c407 z) (r 11 (c444 z) (r 34 (r 12 (r 6 (c0 z) (r 25 (r 42 (r 22 (c459 z) (r 0 (r 5 (r 18 (c410 z) (r 17 (r 37 (c126 z) (r 14 (r 35 (r 1 (c14 z) (r 27 (r 4 (c44 z) (r 2 (c341 z) (r 24 (r 13 (c96 z) (r 36 (c50 z) (r 26 (r 3 (c40 z) (r 7 (r 8 (c340 z) (r 20 (c158 z) (r 19 (r 23 (c16 z) (r 30 (r 31 (r 32 (c70 z) (c278 z)) (c67 z)) (c23 z))) (c151 z)))) (c1 z))) (c107 z)))) (c21 z)))) (c56 z))) (c462 z)) (c111 z))) (c137 z))) (c53 z)) (c9 z))) (c395 z)) (c55 z))) (c89 z)) (c91 z)))) (c121 z))) (c123 z))) (c442 z)) (c2 z)))
lemma c464 : Ban A (2199025352704,8796361457664) := (r 15 (c458 z) (r 10 (r 9 (r 38 (c72 z) (r 33 (r 40 (c82 z) (r 16 (r 39 (c407 z) (r 11 (c444 z) (r 34 (r 12 (r 6 (c0 z) (r 25 (r 42 (r 22 (c459 z) (r 0 (r 29 (r 18 (c410 z) (r 17 (r 37 (c126 z) (r 14 (r 3 (r 7 (r 5 (r 35 (r 1 (c14 z) (r 8 (c62 z) (r 2 (c348 z) (r 24 (c192 z) (c21 z))))) (c462 z)) (c53 z)) (c1 z)) (c319 z)) (c111 z))) (c137 z))) (c463 z)) (c9 z))) (c395 z)) (c55 z))) (c89 z)) (c91 z)))) (c121 z))) (c123 z))) (c442 z)) (c2 z)))
lemma c465 : Ban A (536887808,1073741826) := (r 4 (c335 z) (r 8 (c62 z) (r 2 (r 25 (c348 z) (r 24 (r 7 (r 27 (c57 z) (r 26 (c316 z) (r 31 (c68 z) (c167 z)))) (c1 z)) (c25 z))) (c23 z))))
lemma c466 : Ban A (2199025352704,8796093022210) := (r 28 (r 0 (c6 z) (r 7 (r 23 (r 30 (c60 z) (r 2 (r 9 (r 6 (c0 z) (r 15 (c458 z) (r 10 (r 38 (c72 z) (r 16 (r 22 (c10 z) (r 18 (c410 z) (r 33 (r 40 (c82 z) (r 17 (r 37 (c126 z) (r 14 (r 8 (c340 z) (r 25 (c348 z) (r 5 (r 29 (c465 z) (r 3 (c397 z) (r 4 (c330 z) (r 11 (c444 z) (r 12 (r 35 (r 13 (c445 z) (r 20 (c158 z) (r 19 (r 24 (r 26 (r 27 (r 31 (r 32 (c70 z) (r 34 (r 36 (c50 z) (r 39 (c414 z) (r 42 (c259 z) (c358 z)))) (c91 z))) (c67 z)) (c56 z)) (c39 z)) (c25 z)) (c151 z)))) (c15 z)) (c89 z)))))) (c52 z)))) (c111 z))) (c137 z))) (c123 z)))) (c121 z))) (c2 z)))) (c442 z)) (c23 z))) (c13 z)) (c1 z))) (c464 z))
lemma c467 : Ban A (2199025352704,8796629893376) := (r 28 (r 0 (c6 z) (r 1 (r 3 (r 31 (r 2 (c30 z) (r 6 (c0 z) (r 25 (c34 z) (r 5 (r 27 (r 4 (c44 z) (r 7 (r 9 (r 15 (c458 z) (r 10 (r 11 (c444 z) (r 12 (r 24 (c402 z) (r 30 (r 23 (c60 z) (r 35 (r 13 (c96 z) (r 36 (c50 z) (r 14 (r 38 (c72 z) (r 16 (r 22 (c10 z) (r 18 (c410 z) (r 33 (r 40 (c82 z) (r 17 (r 20 (c158 z) (r 19 (r 26 (r 32 (c70 z) (r 34 (r 37 (c126 z) (r 39 (c414 z) (r 42 (c284 z) (c400 z)))) (c91 z))) (c43 z)) (c151 z))) (c137 z))) (c123 z)))) (c121 z))) (c105 z)))) (c17 z))) (c27 z))) (c89 z))) (c2 z))) (c63 z)) (c1 z))) (c56 z)) (c52 z))))) (c67 z)) (c452 z)) (c466 z))) (c463 z))
lemma c468 : Ban A (536871426,0) := (r 8 (c62 z) (r 25 (r 31 (c68 z) (r 24 (c372 z) (r 30 (c370 z) (r 2 (r 3 (c28 z) (c315 z)) (c27 z))))) (c360 z)))
lemma c469 : Ban A (268436008,2684354560) := (r 7 (r 8 (r 6 (c0 z) (r 27 (r 2 (c183 z) (r 25 (c54 z) (c33 z))) (c56 z))) (c67 z)) (c1 z))
lemma c470 : Ban A (2199025352704,8796093022208) := (r 28 (r 0 (c6 z) (r 1 (r 3 (r 9 (r 29 (c468 z) (r 8 (r 31 (c64 z) (r 5 (c469 z) (r 6 (c0 z) (r 25 (r 2 (c28 z) (r 7 (r 30 (c59 z) (r 24 (r 4 (c36 z) (r 15 (c458 z) (r 10 (r 11 (c444 z) (r 12 (r 23 (c58 z) (r 35 (r 13 (c96 z) (r 38 (c72 z) (r 16 (r 22 (c10 z) (r 18 (c410 z) (r 33 (r 40 (c82 z) (r 17 (r 37 (c126 z) (r 14 (r 20 (c158 z) (r 19 (r 26 (c40 z) (r 27 (r 32 (c70 z) (r 34 (r 36 (r 39 (c414 z) (r 42 (c253 z) (c401 z))) (c47 z)) (c91 z))) (c56 z))) (c151 z))) (c111 z))) (c137 z))) (c123 z)))) (c121 z)))) (c17 z))) (c89 z))) (c2 z)))) (c27 z))) (c1 z))) (c52 z))))) (c467 z))) (c442 z)) (c452 z)) (c466 z))) (c464 z))
lemma c471 : Ban A (2199023255552,8796093022208) := (r 21 (c470 z) (r 0 (r 15 (c458 z) (r 10 (r 9 (r 11 (c444 z) (r 12 (r 38 (c72 z) (r 16 (r 20 (r 42 (r 22 (c156 z) (r 28 (r 33 (r 37 (c231 z) (r 40 (c82 z) (r 39 (c407 z) (r 17 (r 19 (c152 z) (r 18 (r 34 (c134 z) (c91 z)) (c143 z))) (c133 z))))) (c123 z)) (c11 z))) (c401 z)) (c161 z)) (c121 z))) (c89 z))) (c442 z)) (c2 z))) (c409 z)))
lemma c472 : Ban A (268435458,8796093022240) := (r 41 (c471 z) (r 21 (r 0 (c6 z) (r 3 (r 6 (c0 z) (r 25 (r 2 (c28 z) (r 7 (r 29 (c429 z) (r 31 (c34 z) (r 8 (r 30 (c59 z) (r 24 (r 4 (c36 z) (r 9 (r 15 (c458 z) (r 10 (r 11 (c444 z) (r 12 (r 23 (c58 z) (r 35 (r 13 (c96 z) (r 26 (c40 z) (r 14 (r 38 (c72 z) (r 16 (r 39 (r 17 (c128 z) (r 18 (r 19 (c142 z) (r 20 (r 22 (c10 z) (r 27 (r 32 (c70 z) (r 33 (r 34 (r 36 (r 37 (c130 z) (r 40 (c82 z) (r 42 (c254 z) (c393 z)))) (c47 z)) (c91 z)) (c123 z))) (c56 z))) (c163 z))) (c453 z))) (c411 z)) (c121 z))) (c103 z)))) (c17 z))) (c89 z))) (c2 z))) (c442 z))) (c27 z))) (c67 z)))) (c1 z))) (c52 z))) (c452 z))) (c165 z)))
lemma c473 : Ban A (0,8796093022240) := (r 6 (c0 z) (r 28 (r 1 (c472 z) (r 7 (r 41 (c471 z) (r 21 (r 0 (c6 z) (r 23 (r 30 (c60 z) (r 2 (r 25 (r 8 (c340 z) (r 29 (c429 z) (r 31 (c32 z) (c67 z)))) (c52 z)) (c23 z))) (c13 z))) (c165 z))) (c1 z))) (c53 z)))
lemma c474 : Ban A (268435456,8796093022210) := (r 41 (c471 z) (r 21 (r 0 (c6 z) (r 7 (r 23 (r 30 (c60 z) (r 2 (r 9 (r 5 (r 15 (c458 z) (r 10 (r 38 (c72 z) (r 16 (r 39 (r 37 (c130 z) (r 14 (r 29 (c465 z) (r 3 (c397 z) (r 8 (c340 z) (r 4 (c330 z) (r 6 (c0 z) (r 11 (c444 z) (r 12 (r 35 (r 13 (c96 z) (r 17 (c128 z) (r 18 (r 19 (c142 z) (r 20 (r 22 (c10 z) (r 24 (r 25 (c54 z) (r 26 (r 27 (r 31 (r 32 (c70 z) (r 33 (r 34 (r 36 (c50 z) (r 40 (c82 z) (r 42 (c257 z) (c358 z)))) (c91 z)) (c123 z))) (c67 z)) (c56 z)) (c39 z))) (c25 z))) (c163 z))) (c453 z)))) (c15 z)) (c89 z)))))))) (c111 z))) (c411 z)) (c121 z))) (c2 z))) (c473 z)) (c442 z)) (c23 z))) (c13 z)) (c1 z))) (c165 z)))
lemma c475 : Ban A (268435456,8796093022208) := (r 41 (c471 z) (r 21 (r 0 (c6 z) (r 1 (r 3 (r 5 (r 9 (r 25 (c54 z) (r 29 (c360 z) (r 31 (r 2 (c30 z) (r 6 (c0 z) (r 27 (r 4 (c44 z) (r 7 (r 8 (c64 z) (r 15 (c458 z) (r 10 (r 11 (c444 z) (r 12 (r 24 (c402 z) (r 30 (r 23 (c60 z) (r 35 (r 13 (c96 z) (r 38 (c72 z) (r 16 (r 39 (r 37 (c130 z) (r 14 (r 17 (c128 z) (r 18 (r 19 (c142 z) (r 20 (r 22 (c10 z) (r 26 (r 32 (c70 z) (r 33 (r 34 (r 36 (c50 z) (r 40 (c82 z) (r 42 (c256 z) (c401 z)))) (c91 z)) (c123 z))) (c43 z))) (c163 z))) (c453 z))) (c111 z))) (c411 z)) (c121 z)))) (c17 z))) (c27 z))) (c89 z))) (c2 z)))) (c1 z))) (c56 z)))) (c469 z)))) (c442 z)) (c473 z)) (c452 z)) (c474 z))) (c165 z)))
lemma c476 : Ban A (0,8796629893120) := (r 41 (c471 z) (r 20 (r 42 (r 22 (c156 z) (r 28 (c475 z) (r 0 (r 6 (c0 z) (r 25 (r 5 (r 15 (c458 z) (r 9 (r 10 (r 38 (c72 z) (r 16 (r 39 (r 37 (c130 z) (r 14 (r 35 (r 1 (c14 z) (r 27 (r 4 (c44 z) (r 2 (c341 z) (r 24 (r 11 (c444 z) (r 12 (r 13 (c96 z) (r 36 (c50 z) (r 26 (r 3 (c40 z) (r 7 (r 8 (c340 z) (r 17 (c128 z) (r 18 (r 19 (c142 z) (r 21 (r 23 (c16 z) (r 30 (r 31 (r 32 (c70 z) (r 33 (r 34 (r 40 (c82 z) (c279 z)) (c91 z)) (c123 z))) (c67 z)) (c23 z))) (c165 z))) (c453 z)))) (c1 z))) (c107 z)))) (c89 z))) (c21 z)))) (c56 z))) (c462 z)) (c111 z))) (c411 z)) (c121 z))) (c2 z)) (c442 z))) (c473 z)) (c55 z))) (c9 z)))) (c401 z)) (c163 z)))
lemma c477 : Ban A (0,8796093022208) := (r 41 (c471 z) (r 20 (r 42 (r 22 (c156 z) (r 28 (c475 z) (r 0 (r 9 (r 29 (r 15 (c458 z) (r 10 (r 38 (c72 z) (r 16 (r 39 (r 37 (c130 z) (r 14 (r 3 (r 7 (r 6 (c0 z) (r 25 (r 5 (r 35 (r 1 (c14 z) (r 8 (c62 z) (r 2 (c348 z) (r 24 (c192 z) (c21 z))))) (c462 z)) (c473 z)) (c55 z))) (c1 z)) (c319 z)) (c111 z))) (c411 z)) (c121 z))) (c2 z))) (c476 z)) (c442 z)) (c9 z)))) (c401 z)) (c163 z)))
lemma c478 : Ban A (553648640,6) := (r 7 (r 30 (r 23 (c60 z) (r 0 (r 31 (c68 z) (r 3 (r 25 (r 35 (c192 z) (c425 z)) (c33 z)) (c31 z))) (c13 z))) (c23 z)) (c1 z))
lemma c479 : Ban A (553648640,268435456) := (r 8 (c62 z) (r 6 (c0 z) (r 25 (r 31 (c68 z) (r 1 (c372 z) (r 2 (r 30 (c26 z) (r 4 (c335 z) (c341 z))) (c478 z)))) (c55 z))))
lemma c480 : Ban A (553648128,268435456) := (r 6 (c0 z) (r 25 (r 1 (c375 z) (r 9 (c479 z) (r 8 (c373 z) (r 31 (r 3 (c34 z) (r 7 (r 2 (c32 z) (r 30 (r 23 (c60 z) (r 4 (c333 z) (r 26 (r 27 (c57 z) (r 36 (r 13 (c106 z) (r 14 (c108 z) (c234 z))) (c49 z))) (c39 z)))) (c23 z))) (c1 z))) (c65 z))))) (c55 z)))
lemma c481 : Ban A (570425344,16777232) := (r 3 (r 2 (c28 z) (r 6 (c0 z) (r 26 (r 7 (r 27 (c57 z) (r 36 (r 13 (c106 z) (r 14 (c320 z) (r 5 (r 28 (c54 z) (r 31 (c34 z) (c194 z))) (c429 z)))) (c49 z))) (c1 z)) (c43 z)))) (c37 z))
lemma c482 : Ban A (1610612736,268435456) := (r 6 (c0 z) (r 25 (r 1 (c370 z) (r 7 (r 23 (c60 z) (r 0 (r 24 (c480 z) (r 4 (r 8 (c59 z) (r 2 (r 31 (c32 z) (r 9 (r 3 (c28 z) (r 26 (r 35 (c201 z) (c19 z)) (c41 z))) (c65 z))) (c21 z))) (c481 z))) (c13 z))) (c1 z))) (c55 z)))
lemma c483 : Ban A (536870912,268435456) := (r 24 (c480 z) (r 30 (c482 z) (r 1 (r 6 (c0 z) (r 25 (r 4 (r 7 (r 8 (c373 z) (r 2 (r 31 (c32 z) (r 9 (r 23 (r 3 (c28 z) (r 26 (c193 z) (c41 z))) (c61 z)) (c65 z))) (c27 z))) (c1 z)) (c481 z)) (c55 z))) (c25 z))))
lemma c484 : Ban A (4398052802560,0) := (r 19 (c154 z) (r 43 (r 41 (c164 z) (r 18 (r 39 (c180 z) (c149 z)) (c145 z))) (c477 z)))
lemma c485 : Ban A (274877940224,34359738368) := (r 10 (c3 z) (r 33 (c122 z) (r 11 (r 32 (c74 z) (r 12 (r 43 (c88 z) (c455 z)) (c99 z))) (c79 z))))
lemma c486 : Ban A (512,34628190209) := (r 21 (r 22 (r 42 (c484 z) (r 15 (r 10 (c3 z) (r 38 (c485 z) (r 12 (r 6 (c0 z) (r 5 (r 29 (c483 z) (r 27 (r 36 (c50 z) (r 13 (r 32 (c94 z) (c77 z)) (c105 z))) (c56 z))) (c53 z))) (c246 z)))) (c113 z))) (c9 z)) (c7 z))
lemma c487 : Ban A (0,1342177536) := (r 29 (c483 z) (r 9 (r 6 (c0 z) (r 25 (r 31 (r 2 (c32 z) (r 1 (r 23 (r 0 (c12 z) (r 35 (c18 z) (r 14 (r 3 (c34 z) (r 5 (r 27 (r 4 (c44 z) (r 26 (r 13 (c102 z) (r 12 (r 21 (r 22 (r 32 (c247 z) (c101 z)) (c9 z)) (c7 z)) (c97 z))) (c39 z))) (c56 z)) (c53 z))) (c486 z)))) (c61 z)) (c23 z))) (c67 z)) (c55 z))) (c63 z)))
lemma c488 : Ban A (0,4294970368) := (r 15 (r 33 (r 38 (c122 z) (c77 z)) (c79 z)) (c2 z))
lemma c489 : Ban A (34359742976,0) := (r 32 (c98 z) (r 43 (r 11 (c88 z) (r 10 (r 34 (c92 z) (r 15 (c3 z) (r 38 (c72 z) (r 33 (r 40 (c82 z) (r 17 (r 18 (c174 z) (c141 z)) (c139 z))) (c123 z))))) (c488 z))) (c477 z)))
lemma c490 : Ban A (4398050705409,1649267578880) := (r 19 (c154 z) (r 20 (c156 z) (r 21 (c4 z) (c186 z))))
lemma c491 : Ban A (1024,4563403008) := (r 29 (c483 z) (r 31 (r 30 (r 6 (c0 z) (r 25 (r 1 (c368 z) (r 7 (r 23 (c60 z) (r 0 (r 2 (c32 z) (r 3 (c34 z) (r 5 (r 27 (r 4 (c44 z) (r 9 (r 15 (c3 z) (r 11 (c444 z) (r 35 (r 12 (c489 z) (r 13 (r 26 (r 14 (c102 z) (r 38 (c72 z) (r 16 (r 37 (r 17 (c126 z) (r 33 (r 40 (c82 z) (r 18 (r 39 (c130 z) (r 42 (r 22 (c490 z) (r 21 (r 43 (r 20 (c160 z) (r 24 (r 34 (r 36 (c50 z) (r 41 (c164 z) (r 19 (c277 z) (c149 z)))) (c87 z)) (c21 z))) (c477 z)) (c11 z))) (c113 z))) (c137 z))) (c123 z))) (c111 z)) (c121 z)))) (c39 z)) (c95 z))) (c19 z)))) (c63 z))) (c56 z)) (c53 z)))) (c13 z))) (c1 z))) (c55 z))) (c487 z)) (c67 z)))
lemma c492 : Ban A (0,4567597312) := (r 0 (r 29 (c483 z) (r 31 (r 30 (r 6 (c0 z) (r 25 (r 1 (c368 z) (r 2 (c32 z) (r 3 (c34 z) (r 5 (r 27 (r 4 (c44 z) (r 7 (r 9 (r 10 (c491 z) (r 11 (r 38 (r 15 (r 35 (r 12 (c489 z) (r 13 (r 26 (r 14 (c102 z) (r 16 (c120 z) (r 21 (r 43 (r 20 (c160 z) (r 42 (r 37 (c116 z) (r 17 (r 33 (c122 z) (r 40 (r 18 (c136 z) (r 19 (r 23 (c60 z) (r 24 (r 34 (c90 z) (r 36 (c50 z) (r 39 (r 41 (c164 z) (c280 z)) (c131 z)))) (c21 z))) (c151 z))) (c83 z))) (c127 z))) (c157 z))) (c477 z)) (c11 z)))) (c39 z)) (c95 z))) (c485 z)) (c2 z)) (c77 z)) (c488 z))) (c63 z)) (c1 z))) (c56 z)) (c53 z))))) (c55 z))) (c487 z)) (c67 z))) (c9 z))
lemma c493 : Ban A (4398050705408,8592102400) := (r 19 (c154 z) (r 20 (c156 z) (r 15 (r 37 (c116 z) (c209 z)) (c2 z))))
lemma c494 : Ban A (171798733312,4398047035392) := (r 20 (r 43 (r 41 (c162 z) (r 18 (r 39 (c214 z) (c149 z)) (c145 z))) (c400 z)) (c153 z))
lemma c495 : Ban A (0,4563403008) := (r 29 (c483 z) (r 9 (r 10 (c491 z) (r 38 (r 15 (r 35 (r 12 (c489 z) (r 13 (r 6 (c0 z) (r 25 (r 31 (r 3 (c34 z) (r 5 (r 27 (r 4 (c44 z) (r 26 (r 14 (c102 z) (r 16 (c120 z) (r 30 (r 1 (c368 z) (r 7 (r 23 (c60 z) (r 0 (r 22 (r 21 (c4 z) (r 33 (c122 z) (r 42 (c493 z) (r 37 (r 19 (r 20 (c150 z) (r 41 (r 43 (c225 z) (c477 z)) (c159 z))) (c494 z)) (c115 z))))) (c492 z)) (c13 z))) (c1 z))) (c487 z)))) (c39 z))) (c56 z)) (c53 z))) (c67 z)) (c55 z))) (c95 z))) (c485 z)) (c2 z)) (c77 z))) (c63 z)))
lemma c496 : Ban A (1,6597070815232) := (r 21 (r 22 (c4 z) (c157 z)) (c159 z))
lemma c497 : Ban A (549756338177,4398314946560) := (r 41 (c148 z) (r 20 (r 18 (c142 z) (r 43 (r 21 (c160 z) (r 22 (c150 z) (c11 z))) (c327 z))) (c496 z)))
lemma c498 : Ban A (0,268435712) := (r 29 (c483 z) (r 9 (r 32 (r 10 (c70 z) (r 15 (r 33 (r 16 (c118 z) (r 31 (r 30 (r 6 (c0 z) (r 25 (r 1 (c368 z) (r 7 (r 23 (c60 z) (r 35 (r 13 (c100 z) (r 5 (r 27 (r 36 (c50 z) (r 14 (r 42 (c112 z) (r 0 (r 37 (c110 z) (r 39 (r 19 (c497 z) (r 17 (r 20 (r 43 (r 41 (c162 z) (r 18 (r 34 (c134 z) (r 40 (c136 z) (c177 z))) (c145 z))) (c477 z)) (c153 z)) (c127 z))) (c131 z))) (c13 z))) (c105 z))) (c56 z)) (c53 z))) (c19 z))) (c1 z))) (c55 z))) (c487 z)) (c67 z))) (c354 z)) (c2 z))) (c495 z)) (c63 z)))
lemma c499 : Ban A (0,1099511890944) := (r 11 (r 34 (r 15 (r 43 (c90 z) (c458 z)) (c2 z)) (c141 z)) (c81 z))
lemma c500 : Ban A (1116691529728,6291456) := (r 10 (c3 z) (r 43 (r 12 (c92 z) (r 11 (c90 z) (r 33 (r 38 (c122 z) (r 14 (r 16 (c118 z) (r 17 (c138 z) (r 37 (c110 z) (c127 z)))) (c237 z))) (c79 z)))) (c458 z)))
lemma c501 : Ban A (1108370046977,17179869184) := (r 10 (c3 z) (r 38 (c122 z) (r 9 (r 11 (c84 z) (r 12 (r 32 (c250 z) (c488 z)) (c87 z))) (c73 z))))
lemma c502 : Ban A (550024282113,4398048608256) := (r 10 (c3 z) (r 22 (c8 z) (r 19 (r 18 (c142 z) (r 40 (r 34 (c500 z) (r 17 (r 37 (c132 z) (r 14 (r 33 (c501 z) (r 11 (r 43 (r 12 (c88 z) (r 16 (c128 z) (c219 z))) (c331 z)) (c79 z))) (c115 z))) (c135 z))) (c499 z))) (c155 z))))
lemma c503 : Ban A (32768,549762236416) := (r 10 (c3 z) (r 16 (r 33 (c118 z) (r 11 (r 37 (r 14 (c110 z) (r 38 (c120 z) (r 12 (r 43 (c88 z) (c458 z)) (c237 z)))) (c133 z)) (c79 z))) (c129 z)))
lemma c504 : Ban A (268468225,6597071863808) := (r 10 (c3 z) (r 22 (c8 z) (r 39 (c502 z) (r 17 (r 18 (r 40 (c136 z) (r 11 (r 43 (r 12 (c88 z) (r 37 (r 14 (c110 z) (r 33 (r 38 (c122 z) (c237 z)) (c83 z))) (c285 z))) (c165 z)) (c81 z))) (c147 z)) (c503 z)))))
lemma c505 : Ban A (0,1099511728128) := (r 10 (r 38 (r 9 (c72 z) (r 32 (c76 z) (c173 z))) (c121 z)) (c2 z))
lemma c506 : Ban A (8589934592,4398052835328) := (r 10 (r 11 (c78 z) (r 40 (c82 z) (r 16 (r 37 (r 17 (c126 z) (r 39 (c130 z) (r 12 (r 34 (r 28 (r 0 (r 43 (c92 z) (c331 z)) (c5 z)) (c11 z)) (c139 z)) (c198 z)))) (c117 z)) (c505 z)))) (c2 z))
lemma c507 : Ban A (262144,8589940736) := (r 34 (r 40 (c140 z) (c85 z)) (c87 z))
lemma c508 : Ban A (268435457,6597071863808) := (r 15 (c504 z) (r 22 (c8 z) (r 33 (c506 z) (r 16 (r 37 (r 17 (c126 z) (r 39 (c130 z) (r 18 (r 10 (r 14 (r 38 (r 12 (c245 z) (r 11 (r 43 (r 34 (c90 z) (r 40 (c80 z) (c139 z))) (c165 z)) (c507 z))) (c123 z)) (c113 z)) (c2 z)) (c147 z)))) (c117 z)) (c119 z)))))
lemma c509 : Ban A (0,3315715276800) := (r 17 (r 39 (r 16 (c128 z) (r 37 (c132 z) (c177 z))) (c149 z)) (c139 z))
lemma c510 : Ban A (4026531840,17) := (r 1 (c364 z) (r 7 (r 23 (c60 z) (c13 z)) (c1 z)))
lemma c511 : Ban A (0,25345) := (r 29 (r 5 (r 36 (r 4 (c46 z) (r 28 (r 31 (r 30 (c510 z) (r 27 (c50 z) (r 25 (c54 z) (r 1 (c363 z) (r 2 (r 7 (r 24 (r 26 (c191 z) (c103 z)) (c25 z)) (c1 z)) (c23 z)))))) (c65 z)) (c483 z))) (c105 z)) (c429 z)) (c63 z))
lemma c512 : Ban A (0,18177) := (r 29 (r 13 (r 32 (r 35 (c100 z) (r 2 (c441 z) (c423 z))) (c71 z)) (c511 z)) (c63 z))
lemma c513 : Ban A (549756076032,8590136577) := (r 15 (r 37 (r 14 (c110 z) (r 9 (r 38 (r 32 (c74 z) (r 13 (r 35 (r 43 (c214 z) (c455 z)) (c99 z)) (c95 z))) (c125 z)) (c512 z))) (c127 z)) (c2 z))
lemma c514 : Ban A (2048,2199023780097) := (r 43 (r 34 (c90 z) (r 40 (r 10 (c80 z) (r 15 (r 12 (c88 z) (r 39 (r 18 (r 33 (c84 z) (r 17 (c136 z) (r 16 (r 38 (c120 z) (r 9 (r 32 (c172 z) (c77 z)) (c73 z))) (c513 z)))) (c145 z)) (c149 z))) (c2 z))) (c509 z))) (c477 z))
lemma c515 : Ban A (549756076032,3072) := (r 15 (r 33 (r 38 (c122 z) (r 9 (r 40 (r 34 (c140 z) (r 12 (r 32 (r 16 (c118 z) (r 17 (c136 z) (r 37 (r 43 (c206 z) (c458 z)) (c127 z)))) (c488 z)) (c87 z))) (c81 z)) (c73 z))) (c79 z)) (c2 z))
lemma c516 : Ban A (1048576,4398046511360) := (r 43 (r 41 (c162 z) (r 28 (r 21 (c160 z) (r 0 (c508 z) (r 22 (r 19 (c150 z) (r 39 (r 18 (r 11 (c514 z) (r 10 (r 15 (c3 z) (r 37 (r 16 (c130 z) (r 40 (r 33 (c82 z) (c119 z)) (c505 z))) (c117 z))) (c515 z))) (c145 z)) (c149 z))) (c5 z)))) (c498 z))) (c401 z))
lemma c517 : Ban A (3435974362112,0) := (r 15 (c3 z) (r 33 (c82 z) (r 16 (r 17 (c126 z) (r 18 (c144 z) (r 34 (c176 z) (c135 z)))) (c119 z))))
lemma c518 : Ban A (2199023780864,4398046511104) := (r 18 (c144 z) (r 15 (c3 z) (r 37 (r 40 (c517 z) (r 17 (r 16 (c126 z) (r 34 (r 43 (r 11 (c90 z) (c505 z)) (c401 z)) (c141 z))) (c137 z))) (c117 z))))
lemma c519 : Ban A (0,4964982475776) := (r 15 (r 33 (r 38 (c122 z) (c196 z)) (c79 z)) (c2 z))
lemma c520 : Ban A (0,4398046576896) := (r 20 (c516 z) (r 22 (r 28 (r 21 (c10 z) (r 41 (r 19 (r 10 (c518 z) (r 15 (r 39 (c148 z) (r 37 (r 14 (c110 z) (r 0 (c8 z) (r 9 (r 17 (r 18 (c144 z) (r 40 (r 34 (c138 z) (r 11 (r 43 (r 12 (c88 z) (r 33 (c84 z) (r 32 (c345 z) (r 13 (r 38 (r 35 (c225 z) (c485 z)) (c125 z)) (c95 z))))) (c401 z)) (c519 z))) (c499 z))) (c129 z)) (c512 z)))) (c131 z))) (c2 z))) (c153 z)) (c159 z))) (c498 z)) (c157 z)))
lemma c521 : Ban A (0,4398046511360) := (r 20 (c516 z) (r 22 (r 28 (r 21 (c10 z) (r 41 (r 19 (r 10 (c518 z) (r 15 (r 16 (r 38 (c120 z) (r 9 (r 33 (c118 z) (r 11 (r 32 (r 18 (c144 z) (r 40 (c172 z) (c499 z))) (c77 z)) (c79 z))) (c73 z))) (c520 z)) (c2 z))) (c153 z)) (c159 z))) (c498 z)) (c157 z)))
lemma c522 : Ban A (1099511695360,1024) := (r 15 (r 38 (c120 z) (r 9 (r 32 (c172 z) (c77 z)) (c73 z))) (c2 z))
lemma c523 : Ban A (2748779069440,4194304) := (r 19 (c148 z) (r 20 (r 43 (c162 z) (c471 z)) (c151 z)))
lemma c524 : Ban A (4948070760449,262144) := (r 22 (c8 z) (r 41 (c523 z) (r 19 (r 20 (c152 z) (r 21 (c6 z) (c159 z))) (c145 z))))
lemma c525 : Ban A (1099511629826,2199023518976) := (r 39 (r 42 (r 28 (r 0 (c524 z) (r 43 (r 12 (c88 z) (r 15 (r 14 (c112 z) (r 9 (r 16 (c522 z) (r 33 (c84 z) (r 38 (r 32 (c74 z) (r 35 (r 23 (c18 z) (r 30 (r 2 (c22 z) (r 29 (c468 z) (r 31 (r 3 (r 6 (c0 z) (r 25 (c368 z) (r 5 (r 27 (r 4 (c44 z) (r 7 (r 13 (r 37 (c116 z) (r 17 (r 19 (r 20 (c152 z) (r 21 (r 22 (c154 z) (r 24 (c24 z) (r 36 (c50 z) (r 26 (r 34 (c90 z) (c283 z)) (c109 z))))) (c159 z))) (c145 z)) (c127 z))) (c95 z)) (c1 z))) (c56 z)) (c52 z)))) (c312 z)) (c67 z)))) (c61 z))) (c99 z))) (c125 z)))) (c512 z))) (c2 z))) (c453 z))) (c498 z)) (c521 z)) (c147 z))
lemma c526 : Ban A (1099511629824,2199560389888) := (r 39 (r 42 (r 33 (c84 z) (r 9 (r 15 (r 32 (c345 z) (r 28 (r 0 (c524 z) (r 1 (c525 z) (r 7 (r 23 (r 30 (c60 z) (r 2 (r 31 (r 3 (c30 z) (r 4 (c330 z) (r 6 (c0 z) (r 25 (c32 z) (r 5 (r 43 (r 12 (c88 z) (r 13 (r 14 (c112 z) (r 16 (c522 z) (r 37 (c116 z) (r 17 (r 19 (r 20 (c152 z) (r 21 (r 22 (c154 z) (r 24 (r 26 (r 27 (r 34 (c90 z) (r 35 (r 36 (c50 z) (r 38 (c275 z) (c77 z))) (c15 z))) (c56 z)) (c39 z)) (c25 z))) (c159 z))) (c145 z)) (c127 z))))) (c95 z))) (c453 z)) (c52 z)))))) (c67 z)) (c23 z))) (c13 z)) (c1 z)))) (c495 z))) (c2 z)) (c63 z))) (c521 z)) (c147 z))
lemma c527 : Ban A (1099511629824,2199023518976) := (r 1 (c525 z) (r 15 (r 42 (r 14 (c112 z) (r 39 (r 28 (r 0 (c524 z) (r 9 (r 29 (r 7 (r 23 (r 30 (c60 z) (r 4 (c335 z) (r 5 (r 25 (c54 z) (r 31 (c68 z) (r 3 (r 24 (r 26 (c40 z) (c167 z)) (c25 z)) (c35 z)))) (c429 z)))) (c13 z)) (c1 z)) (c526 z)) (c512 z))) (c498 z)) (c147 z))) (c521 z)) (c2 z)))
lemma c528 : Ban A (1099511629824,263424) := (r 15 (r 43 (r 12 (c88 z) (r 16 (c522 z) (r 42 (r 37 (c116 z) (r 39 (r 41 (r 19 (c148 z) (r 20 (c162 z) (r 21 (c164 z) (r 33 (c84 z) (c209 z))))) (c527 z)) (c131 z))) (c521 z)))) (c458 z)) (c2 z))
lemma c529 : Ban A (1099511627776,263424) := (r 15 (r 11 (c528 z) (r 33 (r 16 (c118 z) (r 42 (r 37 (c116 z) (r 39 (r 28 (r 0 (c524 z) (r 17 (r 34 (c138 z) (r 12 (r 32 (r 35 (c98 z) (r 1 (r 38 (c122 z) (r 9 (r 23 (r 13 (c94 z) (r 14 (c112 z) (r 26 (r 36 (c220 z) (c105 z)) (c103 z)))) (c17 z)) (c73 z))) (c15 z))) (c488 z)) (c87 z))) (c127 z))) (c498 z)) (c131 z))) (c521 z))) (c79 z))) (c2 z))
lemma c530 : Ban A (1099511627776,1280) := (r 18 (r 17 (c136 z) (r 15 (r 42 (r 37 (c116 z) (r 39 (r 28 (r 43 (r 0 (c187 z) (r 41 (c146 z) (r 19 (c142 z) (r 11 (c514 z) (c515 z))))) (c458 z)) (c498 z)) (c133 z))) (c521 z)) (c2 z))) (c529 z))
lemma c531 : Ban A (16384,785) := (r 29 (r 28 (r 31 (r 30 (c510 z) (r 7 (r 27 (c57 z) (r 5 (r 25 (c54 z) (r 1 (c363 z) (r 2 (r 3 (c30 z) (r 26 (r 36 (c108 z) (c49 z)) (c39 z))) (c23 z)))) (c429 z))) (c1 z))) (c65 z)) (c483 z)) (c63 z))
lemma c532 : Ban A (4112,68719476739) := (r 7 (r 23 (r 30 (c60 z) (r 24 (r 35 (r 13 (c96 z) (r 26 (c42 z) (c107 z))) (c15 z)) (c25 z))) (c13 z)) (c1 z))
lemma c533 : Ban A (549756145664,33536) := (r 29 (r 28 (r 42 (r 43 (r 0 (c187 z) (r 37 (c130 z) (r 14 (r 4 (r 5 (r 36 (c46 z) (r 31 (r 1 (r 3 (c361 z) (r 25 (c54 z) (r 7 (r 27 (c57 z) (c362 z)) (c1 z)))) (c532 z)) (c65 z))) (c429 z)) (c531 z)) (c111 z)))) (c442 z)) (c521 z)) (c483 z)) (c63 z))
lemma c534 : Ban A (4096,17153) := (r 29 (r 13 (r 35 (c96 z) (r 2 (c441 z) (c423 z))) (c511 z)) (c63 z))
lemma c535 : Ban A (4098,17152) := (r 0 (r 23 (c12 z) (r 30 (r 31 (r 3 (r 29 (r 28 (r 4 (r 26 (c38 z) (r 5 (r 36 (c46 z) (c109 z)) (c429 z))) (c364 z)) (c483 z)) (c63 z)) (c312 z)) (c65 z)) (c61 z))) (c534 z))
lemma c536 : Ban A (2214592520,2) := (r 2 (c30 z) (r 24 (c40 z) (c21 z)))
lemma c537 : Ban A (2952790016,24578) := (r 26 (r 3 (c536 z) (r 5 (r 36 (r 4 (c46 z) (r 24 (c338 z) (c37 z))) (c105 z)) (c429 z))) (c103 z))
lemma c538 : Ban A (1099511889920,256) := (r 10 (r 15 (c3 z) (r 33 (c82 z) (r 9 (c356 z) (r 29 (r 11 (c80 z) (r 34 (c140 z) (r 12 (r 17 (c136 z) (r 16 (r 39 (c533 z) (r 37 (r 42 (r 14 (c114 z) (r 1 (c535 z) (r 31 (r 28 (r 13 (r 35 (c96 z) (r 2 (c441 z) (c425 z))) (c537 z)) (c498 z)) (c431 z)))) (c521 z)) (c133 z))) (c119 z))) (c87 z)))) (c63 z))))) (c530 z))
lemma c539 : Ban A (4673192924160,262144) := (r 9 (c72 z) (r 43 (r 34 (c92 z) (r 17 (r 39 (c128 z) (r 19 (r 41 (r 0 (c178 z) (r 21 (c164 z) (r 22 (c154 z) (c5 z)))) (c147 z)) (c143 z))) (c135 z))) (c442 z)))
lemma c540 : Ban A (4400999325696,393218) := (r 7 (r 37 (c114 z) (r 39 (r 0 (c524 z) (r 23 (r 30 (c60 z) (r 2 (r 24 (c205 z) (c25 z)) (c23 z))) (c13 z))) (c133 z))) (c1 z))
lemma c541 : Ban A (1236950582272,262144) := (r 15 (c3 z) (r 33 (c82 z) (r 16 (r 39 (c130 z) (r 19 (r 17 (c126 z) (r 34 (r 41 (c176 z) (c147 z)) (c135 z))) (c143 z))) (c119 z))))
lemma c542 : Ban A (1099511627776,256) := (r 10 (r 15 (c3 z) (r 18 (c538 z) (r 37 (c541 z) (r 14 (r 28 (r 42 (r 33 (c82 z) (r 38 (r 16 (r 12 (c539 z) (r 32 (c76 z) (r 13 (r 9 (c356 z) (r 29 (r 31 (r 11 (c80 z) (r 34 (r 17 (c138 z) (r 1 (r 7 (r 35 (r 23 (c18 z) (r 30 (c212 z) (c61 z))) (c99 z)) (c1 z)) (c540 z))) (c87 z))) (c431 z)) (c63 z))) (c95 z)))) (c119 z)) (c123 z))) (c521 z)) (c498 z)) (c111 z))))) (c530 z))
lemma c543 : Ban A (4398314946560,1099511889920) := (r 34 (r 43 (r 11 (c90 z) (r 10 (r 15 (c3 z) (r 16 (r 17 (r 39 (c128 z) (r 19 (r 41 (r 0 (c178 z) (r 21 (c164 z) (r 22 (c154 z) (c5 z)))) (c147 z)) (c143 z))) (c137 z)) (c505 z))) (c499 z))) (c475 z)) (c141 z))
lemma c544 : Ban A (16386,769) := (r 4 (r 29 (r 5 (r 36 (c46 z) (r 28 (r 31 (r 3 (c361 z) (r 25 (c54 z) (r 27 (c44 z) (c362 z)))) (c65 z)) (c483 z))) (c429 z)) (c63 z)) (c531 z))
lemma c545 : Ban A (394752,0) := (r 15 (c3 z) (r 11 (c444 z) (r 34 (c134 z) (r 12 (r 38 (c72 z) (r 33 (r 43 (c174 z) (c477 z)) (c123 z))) (c87 z)))))
lemma c546 : Ban A (197632,257) := (r 28 (r 42 (r 40 (c542 z) (r 18 (r 9 (c545 z) (r 15 (c3 z) (r 37 (c126 z) (r 14 (r 1 (c544 z) (r 7 (r 23 (r 30 (c60 z) (r 2 (r 4 (r 24 (r 26 (c42 z) (r 29 (r 5 (r 36 (c46 z) (r 13 (r 31 (c205 z) (c65 z)) (c107 z))) (c429 z)) (c63 z))) (c25 z)) (c531 z)) (c23 z))) (c13 z)) (c1 z))) (c111 z))))) (c543 z))) (c521 z)) (c498 z))
lemma c547 : Ban A (8589934592,49921) := (r 29 (r 13 (r 32 (r 35 (c100 z) (r 2 (c441 z) (c423 z))) (c391 z)) (c511 z)) (c63 z))
lemma c548 : Ban A (2199023517696,1649267572736) := (r 34 (r 43 (r 11 (c90 z) (r 12 (c92 z) (r 19 (c144 z) (r 20 (c162 z) (r 21 (c164 z) (c186 z)))))) (c471 z)) (c139 z))
lemma c549 : Ban A (66562,549755814149) := (r 17 (c546 z) (r 40 (c542 z) (r 34 (r 43 (r 12 (c92 z) (r 11 (c90 z) (r 28 (r 42 (r 18 (r 33 (r 15 (c3 z) (r 37 (r 14 (c114 z) (r 9 (r 32 (c70 z) (r 35 (r 23 (c18 z) (r 30 (r 29 (c468 z) (r 31 (r 3 (r 6 (c0 z) (r 25 (c368 z) (r 5 (r 27 (r 4 (c44 z) (r 7 (r 13 (r 41 (c548 z) (r 19 (r 20 (c152 z) (r 21 (r 22 (c154 z) (r 24 (c402 z) (r 36 (c50 z) (r 26 (r 38 (c72 z) (c282 z)) (c109 z))))) (c159 z))) (c149 z))) (c95 z)) (c1 z))) (c56 z)) (c52 z)))) (c312 z)) (c67 z))) (c61 z))) (c99 z))) (c547 z))) (c133 z))) (c507 z)) (c543 z)) (c521 z)) (c498 z)))) (c477 z)) (c139 z))))
lemma c550 : Ban A (66560,549755814149) := (r 7 (r 1 (c549 z) (r 23 (r 30 (c60 z) (c23 z)) (c13 z))) (c1 z))
lemma c551 : Ban A (66560,550292685059) := (r 2 (r 31 (r 3 (c30 z) (r 4 (c330 z) (r 6 (c0 z) (r 25 (c32 z) (r 5 (r 7 (r 9 (r 15 (c3 z) (r 11 (c444 z) (r 35 (r 12 (c489 z) (r 32 (c70 z) (r 13 (r 26 (r 14 (c102 z) (r 23 (r 30 (c60 z) (r 28 (r 42 (r 40 (c542 z) (r 18 (r 17 (c545 z) (r 41 (c548 z) (r 19 (r 20 (c152 z) (r 21 (r 22 (c154 z) (r 24 (r 27 (r 38 (c72 z) (r 33 (r 34 (r 36 (c50 z) (r 37 (r 43 (c276 z) (c476 z)) (c133 z))) (c87 z)) (c123 z))) (c56 z)) (c25 z))) (c159 z))) (c149 z)))) (c543 z))) (c521 z)) (c487 z))) (c13 z))) (c39 z)) (c95 z)))) (c15 z)))) (c63 z)) (c1 z)) (c52 z)))))) (c67 z)) (c550 z))
lemma c552 : Ban A (66560,549755813891) := (r 7 (r 23 (r 8 (c58 z) (r 17 (c546 z) (r 40 (c542 z) (r 34 (r 43 (r 11 (c90 z) (r 30 (c60 z) (r 28 (r 42 (r 18 (r 12 (c92 z) (r 33 (r 15 (c3 z) (r 37 (r 14 (c114 z) (r 9 (r 29 (r 4 (c335 z) (r 5 (r 25 (c54 z) (r 31 (c68 z) (r 3 (r 24 (r 26 (c40 z) (c167 z)) (c25 z)) (c35 z)))) (c429 z))) (c551 z)) (c547 z))) (c133 z))) (c507 z))) (c543 z)) (c521 z)) (c487 z)))) (c477 z)) (c139 z))))) (c13 z)) (c1 z))
lemma c553 : Ban A (66560,549755814145) := (r 17 (c546 z) (r 40 (c542 z) (r 34 (r 43 (r 11 (c90 z) (r 28 (r 42 (r 18 (r 12 (c92 z) (r 1 (r 2 (r 30 (c22 z) (r 23 (r 35 (c18 z) (r 13 (r 32 (r 37 (r 33 (c243 z) (c507 z)) (c133 z)) (c99 z)) (c97 z))) (c61 z))) (c550 z)) (c552 z))) (c543 z)) (c521 z)) (c498 z))) (c477 z)) (c139 z))))
lemma c554 : Ban A (4398046511104,2748781166592) := (r 19 (r 20 (c152 z) (c159 z)) (c149 z))
lemma c555 : Ban A (66560,549755814144) := (r 28 (r 42 (r 40 (c542 z) (r 18 (r 0 (r 21 (c6 z) (r 41 (r 19 (c144 z) (r 22 (c8 z) (r 20 (r 43 (c162 z) (c477 z)) (c151 z)))) (c554 z))) (c553 z)) (c543 z))) (c521 z)) (c498 z))
lemma c556 : Ban A (4947802605056,4096) := (r 32 (c70 z) (r 13 (r 35 (r 43 (c224 z) (c445 z)) (c99 z)) (c95 z)))
lemma c557 : Ban A (66560,256) := (r 28 (r 42 (r 40 (c542 z) (r 18 (r 39 (r 43 (r 0 (c187 z) (r 15 (c3 z) (r 37 (c130 z) (r 14 (r 17 (c128 z) (r 34 (r 12 (c92 z) (r 9 (c556 z) (r 1 (c544 z) (r 23 (r 41 (c146 z) (r 19 (c142 z) (r 11 (c514 z) (r 33 (r 38 (c124 z) (r 32 (r 35 (r 13 (c100 z) (r 4 (r 29 (r 5 (r 36 (c46 z) (r 26 (r 27 (c44 z) (r 24 (c316 z) (r 3 (c320 z) (r 25 (c54 z) (c439 z))))) (c107 z))) (c429 z)) (c63 z)) (c531 z))) (c15 z)) (c75 z))) (c85 z))))) (c13 z))))) (c139 z))) (c111 z))))) (c477 z)) (c555 z)) (c543 z))) (c521 z)) (c498 z))
lemma c558 : Ban A (65536,256) := (r 10 (c557 z) (r 15 (r 40 (c542 z) (r 33 (c118 z) (c83 z))) (c2 z)))
lemma c559 : Ban A (0,1280) := (r 16 (c558 z) (r 28 (r 42 (r 40 (c530 z) (r 18 (r 15 (r 37 (c116 z) (r 39 (r 19 (c142 z) (r 11 (r 43 (r 34 (c90 z) (r 41 (c146 z) (c177 z))) (c458 z)) (c81 z))) (c131 z))) (c2 z)) (c543 z))) (c521 z)) (c498 z)))
lemma c560 : Ban A (0,256) := (r 10 (r 16 (c558 z) (r 15 (c3 z) (r 40 (c542 z) (r 11 (r 33 (c78 z) (c119 z)) (c505 z))))) (c559 z))
lemma c561 : Ban A (1024,65536) := (r 15 (c3 z) (r 38 (r 9 (c72 z) (r 33 (r 11 (c78 z) (r 32 (c76 z) (r 40 (c82 z) (c173 z)))) (c119 z))) (c121 z)))
lemma c562 : Ban A (2147483664,8192) := (r 6 (c0 z) (r 8 (r 29 (c66 z) (r 27 (r 5 (c44 z) (r 25 (r 2 (c32 z) (r 36 (c48 z) (r 26 (r 24 (c42 z) (r 7 (r 30 (c59 z) (c27 z)) (c1 z))) (c107 z)))) (c52 z))) (c56 z))) (c560 z)))
lemma c563 : Ban A (2147500032,48) := (r 6 (c0 z) (r 25 (r 3 (c34 z) (r 36 (r 26 (c108 z) (c39 z)) (c47 z))) (c52 z)))
lemma c564 : Ban A (33554464,512) := (r 28 (c54 z) (r 31 (r 3 (c34 z) (r 2 (c32 z) (r 7 (r 8 (r 30 (c59 z) (r 29 (c483 z) (c394 z))) (c498 z)) (c1 z)))) (c431 z)))
lemma c565 : Ban A (16384,8704) := (r 8 (r 1 (r 31 (r 4 (c562 z) (r 5 (r 25 (c564 z) (r 3 (r 2 (c30 z) (r 6 (c0 z) (r 29 (c66 z) (r 27 (r 24 (c402 z) (r 7 (r 30 (c59 z) (c27 z)) (c1 z))) (c56 z))))) (c396 z))) (c563 z))) (c431 z)) (c340 z)) (c560 z))
lemma c566 : Ban A (558345749504,1099511627776) := (r 6 (c0 z) (r 7 (r 11 (c78 z) (r 15 (c3 z) (r 16 (r 8 (r 23 (c58 z) (r 37 (c130 z) (r 14 (r 17 (c128 z) (r 18 (r 42 (r 34 (r 43 (r 12 (c92 z) (r 9 (c556 z) (r 13 (r 38 (c124 z) (r 32 (r 35 (c100 z) (r 0 (r 28 (c187 z) (r 25 (r 5 (c564 z) (c53 z)) (c55 z))) (c17 z))) (c75 z))) (c565 z)))) (c477 z)) (c139 z)) (c117 z)) (c137 z))) (c111 z)))) (c557 z)) (c505 z)))) (c1 z)))
lemma c567 : Ban A (2147483648,33554448) := (r 8 (r 1 (r 3 (r 2 (c30 z) (r 6 (c0 z) (r 29 (c66 z) (r 27 (r 24 (c402 z) (r 7 (r 30 (c59 z) (c27 z)) (c1 z))) (c56 z))))) (c396 z)) (c340 z)) (c560 z))
lemma c568 : Ban A (1024,1099511630352) := (r 15 (c3 z) (r 16 (r 31 (r 25 (r 3 (c34 z) (r 26 (r 5 (c564 z) (r 36 (r 14 (c108 z) (r 37 (r 17 (c126 z) (r 33 (r 39 (c566 z) (r 18 (r 41 (c548 z) (r 42 (r 21 (r 2 (c32 z) (r 7 (r 8 (r 30 (c59 z) (r 29 (c66 z) (r 28 (r 0 (c6 z) (r 1 (r 6 (c0 z) (r 34 (r 43 (r 12 (c92 z) (r 13 (c106 z) (r 19 (r 20 (c152 z) (r 22 (c10 z) (r 23 (c58 z) (r 24 (r 27 (r 32 (r 35 (r 38 (c76 z) (c270 z)) (c17 z)) (c391 z)) (c45 z)) (c37 z))))) (c149 z)))) (c442 z)) (c139 z))) (c340 z))) (c394 z)))) (c557 z)) (c1 z))) (c554 z)) (c113 z))) (c137 z))) (c85 z))) (c111 z))) (c47 z))) (c39 z))) (c567 z)) (c431 z)) (c505 z)))
lemma c569 : Ban A (1024,1099511630336) := (r 4 (r 6 (c0 z) (r 15 (c3 z) (r 16 (r 8 (r 31 (r 29 (c66 z) (r 27 (r 5 (c44 z) (r 25 (r 2 (c32 z) (r 7 (r 30 (c59 z) (r 24 (r 23 (c58 z) (r 13 (r 33 (r 32 (r 35 (c100 z) (r 0 (r 28 (r 21 (c6 z) (r 22 (c8 z) (r 36 (c48 z) (r 26 (c42 z) (c238 z))))) (c53 z)) (c17 z))) (c391 z)) (c85 z)) (c562 z))) (c27 z))) (c1 z))) (c52 z))) (c56 z))) (c431 z)) (c557 z)) (c505 z)))) (c568 z))
lemma c570 : Ban A (50340864,1099511629856) := (r 15 (c3 z) (r 16 (r 8 (r 1 (r 2 (c20 z) (r 9 (r 31 (c64 z) (r 3 (r 4 (c36 z) (r 36 (r 14 (c104 z) (r 37 (r 17 (c126 z) (r 33 (r 39 (c566 z) (r 18 (r 41 (c548 z) (r 42 (r 21 (r 6 (c0 z) (r 28 (r 0 (c6 z) (r 7 (r 34 (r 43 (r 12 (c92 z) (r 19 (r 20 (c152 z) (r 22 (c10 z) (r 23 (c58 z) (r 26 (c40 z) (r 29 (c429 z) (r 27 (r 30 (c59 z) (r 32 (c70 z) (r 35 (r 38 (c72 z) (c252 z)) (c17 z)))) (c56 z))))))) (c149 z))) (c473 z)) (c139 z)) (c1 z))) (c53 z))) (c554 z)) (c113 z))) (c137 z))) (c85 z))) (c111 z))) (c47 z))) (c31 z))) (c569 z))) (c340 z)) (c557 z)) (c505 z)))
lemma c571 : Ban A (50340864,1099511629824) := (r 15 (c3 z) (r 16 (r 8 (r 1 (r 2 (c20 z) (r 9 (r 31 (c64 z) (r 3 (r 5 (r 6 (c0 z) (r 29 (c62 z) (r 27 (r 14 (c171 z) (r 26 (c40 z) (r 36 (c50 z) (c109 z)))) (c56 z)))) (c570 z)) (c31 z))) (c569 z))) (c340 z)) (c557 z)) (c505 z)))
lemma c572 : Ban A (512,4294975488) := (r 12 (r 35 (c489 z) (c101 z)) (c95 z))
lemma c573 : Ban A (33555456,1099511629824) := (r 15 (c3 z) (r 16 (r 9 (r 32 (c70 z) (r 13 (r 24 (c571 z) (r 7 (r 8 (r 30 (c59 z) (r 2 (r 3 (c28 z) (r 26 (r 14 (c102 z) (r 37 (r 17 (c126 z) (r 33 (r 39 (c566 z) (r 18 (r 41 (c548 z) (r 42 (r 21 (r 4 (r 6 (c0 z) (r 29 (c62 z) (r 27 (r 5 (c44 z) (r 28 (r 0 (c6 z) (r 1 (r 23 (c58 z) (r 31 (c64 z) (r 35 (r 12 (c489 z) (r 19 (r 20 (c152 z) (r 22 (c10 z) (r 34 (r 36 (c48 z) (r 38 (c72 z) (r 43 (c281 z) (c477 z)))) (c139 z)))) (c149 z))) (c443 z)))) (c340 z))) (c53 z))) (c56 z)))) (c37 z)) (c554 z)) (c113 z))) (c137 z))) (c85 z))) (c111 z))) (c41 z))) (c27 z))) (c557 z)) (c1 z))) (c572 z))) (c569 z)) (c505 z)))
lemma c574 : Ban A (1024,1099511629824) := (r 6 (c0 z) (r 25 (c573 z) (r 5 (r 15 (c3 z) (r 16 (r 8 (r 9 (r 31 (c64 z) (r 29 (c62 z) (r 28 (r 3 (c469 z) (c35 z)) (c55 z)))) (c569 z)) (c557 z)) (c505 z))) (c52 z))))
lemma c575 : Ban A (2147483648,33554432) := (r 8 (r 6 (c0 z) (r 4 (r 5 (r 27 (c44 z) (r 29 (c66 z) (c56 z))) (c52 z)) (c567 z))) (c560 z))
lemma c576 : Ban A (2098176,1099511627776) := (r 15 (c3 z) (r 11 (r 33 (c78 z) (r 9 (c356 z) (r 31 (r 25 (r 3 (c34 z) (r 2 (c32 z) (r 7 (r 8 (r 30 (c59 z) (r 29 (c373 z) (r 28 (r 0 (c6 z) (r 1 (r 5 (c54 z) (r 16 (r 43 (r 34 (c90 z) (r 17 (r 37 (c126 z) (r 14 (r 4 (r 6 (c0 z) (r 12 (c88 z) (r 38 (r 32 (c76 z) (r 13 (r 18 (r 41 (c164 z) (r 19 (r 20 (c160 z) (r 39 (c128 z) (r 42 (r 22 (c484 z) (r 23 (c58 z) (r 24 (r 26 (c42 z) (r 27 (r 35 (r 36 (c48 z) (c273 z)) (c99 z)) (c56 z))) (c27 z)))) (c285 z)))) (c509 z))) (c141 z)) (c95 z))) (c123 z)))) (c563 z)) (c111 z))) (c139 z))) (c477 z)) (c561 z))) (c340 z))) (c394 z)))) (c560 z)) (c1 z)))) (c575 z)) (c431 z)))) (c574 z)))
lemma c577 : Ban A (1024,1099511627776) := (r 15 (c3 z) (r 11 (r 33 (c78 z) (r 9 (c356 z) (r 43 (r 12 (c88 z) (r 34 (c90 z) (r 18 (r 21 (c576 z) (r 16 (r 17 (r 37 (c126 z) (r 39 (c128 z) (r 42 (r 41 (r 19 (c144 z) (r 20 (c162 z) (r 38 (r 32 (c76 z) (c229 z)) (c123 z)))) (c554 z)) (c285 z)))) (c139 z)) (c561 z))) (c141 z)))) (c477 z)))) (c574 z)))
lemma c578 : Ban A (2199023518720,0) := (r 19 (c144 z) (r 43 (r 20 (c162 z) (r 22 (r 15 (c3 z) (r 40 (r 33 (c82 z) (r 9 (c356 z) (r 31 (r 25 (r 3 (c34 z) (r 2 (c32 z) (r 7 (r 8 (r 30 (c59 z) (r 29 (c373 z) (r 28 (r 0 (c8 z) (r 1 (r 11 (c80 z) (r 12 (r 23 (c58 z) (r 35 (r 13 (c96 z) (r 4 (c562 z) (r 5 (c54 z) (r 6 (c0 z) (r 17 (c136 z) (r 39 (c146 z) (r 37 (r 42 (r 14 (c114 z) (r 16 (r 21 (c164 z) (r 24 (r 26 (r 27 (r 38 (r 32 (c76 z) (r 34 (c140 z) (r 36 (c271 z) (c47 z)))) (c123 z)) (c56 z)) (c39 z)) (c27 z))) (c561 z))) (c153 z)) (c133 z)))))))) (c17 z))) (c507 z))) (c340 z))) (c394 z)))) (c560 z)) (c1 z)))) (c575 z)) (c431 z)))) (c577 z))) (c151 z))) (c471 z)))
lemma c579 : Ban A (2199023256576,0) := (r 15 (c3 z) (r 40 (r 33 (c82 z) (r 9 (c356 z) (r 31 (r 25 (r 3 (c34 z) (r 2 (c32 z) (r 7 (r 8 (r 30 (c59 z) (r 29 (c373 z) (r 28 (r 18 (c578 z) (r 37 (c541 z) (r 42 (r 38 (r 16 (r 12 (c539 z) (r 43 (r 20 (c162 z) (r 21 (c164 z) (r 32 (c76 z) (r 19 (r 11 (c80 z) (r 34 (r 17 (c138 z) (r 39 (c148 z) (c133 z))) (c87 z))) (c229 z))))) (c471 z))) (c561 z)) (c123 z)) (c117 z)))) (c394 z)))) (c560 z)) (c1 z)))) (c575 z)) (c431 z)))) (c577 z)))
lemma c580 : Ban A (1024,4096) := (r 15 (c3 z) (r 40 (r 33 (c82 z) (r 9 (c356 z) (r 31 (r 25 (r 3 (c34 z) (r 2 (c32 z) (r 7 (r 8 (r 30 (c59 z) (r 29 (c373 z) (r 28 (r 5 (c54 z) (r 11 (c80 z) (r 34 (r 18 (c140 z) (r 41 (c579 z) (r 39 (r 37 (c541 z) (r 42 (r 0 (c524 z) (r 1 (r 6 (c0 z) (r 38 (r 32 (c76 z) (r 13 (r 14 (r 16 (r 17 (c138 z) (r 19 (r 20 (c152 z) (r 21 (r 22 (c154 z) (r 23 (c58 z) (r 24 (r 26 (c102 z) (r 27 (r 35 (r 36 (c104 z) (r 43 (r 4 (c274 z) (c563 z)) (c477 z))) (c99 z)) (c56 z))) (c27 z)))) (c159 z))) (c145 z))) (c561 z)) (c111 z)) (c95 z))) (c123 z))) (c340 z))) (c117 z))) (c147 z)))) (c87 z)))) (c394 z)))) (c560 z)) (c1 z)))) (c575 z)) (c431 z)))) (c577 z)))
lemma c581 : Ban A (2101248,2203318225408) := (r 31 (r 25 (r 3 (c34 z) (r 2 (c32 z) (r 7 (r 8 (r 30 (c59 z) (r 29 (c66 z) (r 28 (r 5 (c54 z) (r 0 (c6 z) (r 23 (c58 z) (r 35 (r 13 (c96 z) (r 4 (c562 z) (r 43 (r 20 (c160 z) (r 22 (c10 z) (r 34 (c92 z) (r 14 (c563 z) (c227 z))))) (c442 z)))) (c17 z))))) (c394 z)))) (c560 z)) (c1 z)))) (c575 z)) (c431 z))
lemma c582 : Ban A (1025,0) := (r 16 (r 12 (r 15 (c3 z) (r 40 (r 33 (c82 z) (r 9 (c356 z) (r 31 (r 25 (r 3 (c34 z) (r 2 (c32 z) (r 7 (r 8 (r 30 (c59 z) (r 29 (c373 z) (r 28 (r 38 (r 14 (c245 z) (r 37 (r 41 (c579 z) (r 11 (c80 z) (r 32 (c76 z) (r 21 (c581 z) (r 42 (r 39 (c130 z) (c554 z)) (c508 z)))))) (c111 z))) (c123 z)) (c394 z)))) (c560 z)) (c1 z)))) (c575 z)) (c431 z)))) (c577 z))) (c580 z)) (c561 z))
lemma c583 : Ban A (1024,0) := (r 16 (r 12 (r 0 (c582 z) (r 7 (r 8 (r 23 (c58 z) (r 35 (r 13 (c96 z) (r 15 (c3 z) (r 40 (r 33 (c82 z) (r 9 (c356 z) (r 14 (c565 z) (r 37 (r 39 (c130 z) (r 41 (c579 z) (r 19 (r 11 (c80 z) (r 38 (r 32 (c76 z) (r 21 (c581 z) (r 22 (r 42 (c154 z) (c113 z)) (c5 z)))) (c123 z))) (c149 z)))) (c111 z))))) (c577 z)))) (c17 z))) (c560 z)) (c1 z))) (c580 z)) (c561 z))
lemma c584 : Ban A (0,2199023781888) := (r 39 (r 18 (r 10 (c583 z) (c515 z)) (c145 z)) (c149 z))
lemma c585 : Ban A (549756338177,2199025352704) := (r 10 (c582 z) (r 15 (r 20 (r 42 (c152 z) (r 28 (c502 z) (c497 z))) (c159 z)) (c2 z)))
lemma c586 : Ban A (2097153,2216203126784) := (r 10 (c582 z) (r 15 (r 43 (r 20 (c160 z) (r 42 (r 14 (c112 z) (r 22 (c4 z) (r 33 (r 38 (c122 z) (c217 z)) (c79 z)))) (c496 z))) (c91 z)) (c2 z)))
lemma c587 : Ban A (1,2216203126784) := (r 10 (c582 z) (r 15 (r 33 (r 16 (c118 z) (r 21 (c586 z) (r 19 (r 39 (c585 z) (r 17 (r 40 (r 18 (c136 z) (c147 z)) (c81 z)) (c129 z))) (c584 z)))) (c79 z)) (c2 z)))
lemma c588 : Ban A (528384,0) := (r 10 (c583 z) (r 15 (r 43 (r 11 (c88 z) (r 33 (r 16 (c118 z) (r 38 (c122 z) (r 9 (r 32 (r 7 (r 8 (r 23 (c58 z) (r 35 (c98 z) (r 0 (r 34 (c92 z) (r 41 (r 37 (c215 z) (r 39 (c148 z) (c131 z))) (c587 z))) (c17 z)))) (c560 z)) (c1 z)) (c488 z)) (c73 z)))) (c79 z))) (c477 z)) (c2 z)))
lemma c589 : Ban A (4096,0) := (r 10 (c583 z) (r 43 (r 11 (c88 z) (r 32 (r 13 (c94 z) (r 15 (r 19 (c588 z) (r 41 (r 20 (c162 z) (r 42 (r 14 (c112 z) (r 6 (c0 z) (r 7 (r 8 (r 23 (c58 z) (r 35 (c98 z) (r 0 (r 22 (r 28 (c8 z) (r 5 (r 29 (c373 z) (r 27 (r 36 (c50 z) (c105 z)) (c56 z))) (c53 z))) (c151 z)) (c17 z)))) (c560 z)) (c1 z)))) (c153 z))) (c584 z))) (c2 z))) (c488 z))) (c477 z)))
lemma c590 : Ban A (0,268451840) := (r 8 (r 1 (r 6 (c0 z) (r 5 (r 29 (c483 z) (r 27 (r 4 (c44 z) (r 25 (r 7 (r 30 (c59 z) (r 24 (r 2 (c20 z) (r 36 (c50 z) (r 26 (r 3 (c40 z) (r 9 (r 31 (c64 z) (c31 z)) (c564 z))) (c109 z)))) (c371 z))) (c1 z)) (c55 z))) (c56 z))) (c53 z))) (c340 z)) (c498 z))
lemma c591 : Ban A (0,137438955520) := (r 10 (c583 z) (r 15 (r 33 (r 16 (c118 z) (r 17 (r 12 (c589 z) (r 34 (r 40 (c138 z) (c81 z)) (c87 z))) (c127 z))) (c79 z)) (c2 z)))
lemma c592 : Ban A (2199023255552,589824) := (r 10 (c561 z) (r 15 (r 43 (r 20 (c162 z) (r 42 (r 37 (c116 z) (r 11 (r 12 (c589 z) (r 21 (c164 z) (r 22 (r 33 (r 39 (r 18 (c146 z) (r 40 (c84 z) (c499 z))) (c131 z)) (c493 z)) (c151 z)))) (c591 z))) (c153 z))) (c471 z)) (c2 z)))
lemma c593 : Ban A (2199023255552,524288) := (r 10 (c579 z) (r 15 (r 16 (r 38 (c120 z) (r 9 (r 33 (c118 z) (r 11 (r 32 (r 40 (c172 z) (c83 z)) (c77 z)) (c79 z))) (c73 z))) (c592 z)) (c2 z)))
lemma c594 : Ban A (2336462209536,8589934592) := (r 32 (c354 z) (r 13 (r 15 (r 19 (r 12 (c589 z) (r 35 (r 43 (c225 z) (c458 z)) (c99 z))) (c593 z)) (c356 z)) (c572 z)))
lemma c595 : Ban A (2199023257600,0) := (r 43 (r 20 (c162 z) (r 10 (c579 z) (r 15 (r 19 (r 18 (c144 z) (r 40 (r 16 (c522 z) (r 39 (c148 z) (r 37 (r 42 (c116 z) (r 22 (r 14 (c110 z) (r 28 (r 0 (c8 z) (r 8 (r 1 (r 33 (c84 z) (r 9 (c594 z) (r 29 (c373 z) (r 31 (r 25 (r 2 (c32 z) (r 3 (c34 z) (r 32 (r 7 (r 23 (c58 z) (r 35 (r 13 (c100 z) (r 4 (c562 z) (r 5 (c54 z) (r 6 (c0 z) (r 12 (c589 z) (r 17 (r 21 (c164 z) (r 30 (c59 z) (r 24 (r 26 (r 27 (r 34 (c90 z) (r 36 (r 38 (c269 z) (c125 z)) (c105 z))) (c56 z)) (c103 z)) (c27 z)))) (c129 z))))))) (c17 z))) (c1 z)) (c71 z)))) (c575 z)) (c69 z))))) (c340 z)) (c560 z))) (c590 z))) (c157 z))) (c131 z)))) (c499 z))) (c593 z)) (c2 z)))) (c471 z))
lemma c596 : Ban A (2199023255552,0) := (r 10 (c579 z) (r 15 (r 11 (c595 z) (r 33 (r 16 (c118 z) (r 12 (c589 z) (r 34 (r 40 (r 17 (c138 z) (r 19 (r 39 (c148 z) (c129 z)) (c593 z))) (c81 z)) (c87 z)))) (c79 z))) (c2 z)))
lemma c597 : Ban A (268435456,4398047559680) := (r 22 (r 21 (c10 z) (r 41 (c596 z) (c159 z))) (c157 z))
lemma c598 : Ban A (524288,2048) := (r 10 (c583 z) (r 12 (c588 z) (r 15 (r 37 (r 14 (c110 z) (r 28 (r 42 (c116 z) (r 20 (r 43 (r 21 (c160 z) (r 22 (c150 z) (r 33 (r 38 (c122 z) (c237 z)) (c79 z)))) (c477 z)) (c597 z))) (c590 z))) (c591 z)) (c2 z))))
lemma c599 : Ban A (1572864,0) := (r 10 (c583 z) (r 15 (r 42 (c152 z) (r 43 (r 21 (c160 z) (r 22 (c150 z) (r 0 (r 41 (c596 z) (r 28 (c504 z) (c11 z))) (c5 z)))) (c401 z))) (c2 z)))
lemma c600 : Ban A (0,4398047559680) := (r 6 (c0 z) (r 28 (c597 z) (r 25 (r 5 (r 8 (r 29 (c373 z) (r 27 (r 4 (c44 z) (r 9 (r 14 (r 41 (c596 z) (r 21 (r 22 (r 0 (c496 z) (r 7 (r 23 (c58 z) (r 35 (r 13 (c249 z) (r 1 (r 30 (c59 z) (r 24 (r 2 (c20 z) (r 31 (c64 z) (r 3 (r 26 (c40 z) (r 36 (c50 z) (c107 z))) (c31 z)))) (c371 z))) (c340 z))) (c17 z))) (c1 z))) (c157 z)) (c159 z))) (c590 z)) (c564 z))) (c56 z))) (c521 z)) (c53 z)) (c55 z))))
lemma c601 : Ban A (17302016,0) := (r 20 (c599 z) (r 41 (c596 z) (r 21 (r 10 (c583 z) (r 15 (r 42 (r 14 (c112 z) (r 28 (r 0 (c6 z) (r 8 (r 1 (r 2 (c20 z) (r 31 (c64 z) (r 3 (r 4 (c36 z) (r 25 (r 5 (c54 z) (r 6 (c0 z) (r 7 (r 11 (r 12 (c588 z) (r 26 (c40 z) (r 13 (r 23 (c58 z) (r 35 (r 32 (c100 z) (r 38 (r 16 (c120 z) (r 37 (c116 z) (r 17 (r 39 (r 18 (c142 z) (r 22 (c154 z) (r 29 (c62 z) (r 27 (r 30 (c59 z) (r 33 (c122 z) (r 43 (r 34 (c90 z) (r 36 (r 40 (c255 z) (c499 z)) (c109 z))) (c477 z)))) (c56 z))))) (c131 z)) (c127 z)))) (c77 z))) (c17 z))) (c103 z)))) (c598 z)) (c1 z)))) (c33 z))) (c31 z)))) (c340 z)) (c560 z))) (c590 z))) (c600 z)) (c2 z))) (c159 z))))
lemma c602 : Ban A (268435968,16777232) := (r 8 (r 31 (c64 z) (r 3 (r 29 (c62 z) (r 5 (c469 z) (r 6 (c0 z) (r 7 (r 30 (c59 z) (r 25 (c371 z) (c52 z))) (c1 z))))) (c37 z))) (c560 z))
lemma c603 : Ban A (524800,0) := (r 20 (c599 z) (r 41 (c596 z) (r 21 (r 10 (c583 z) (r 15 (r 42 (r 14 (c112 z) (r 28 (r 0 (c6 z) (r 8 (r 1 (r 24 (c601 z) (r 7 (r 30 (c59 z) (r 2 (r 4 (r 6 (c0 z) (r 29 (c62 z) (r 27 (r 5 (c44 z) (r 25 (r 3 (c28 z) (r 11 (r 12 (c588 z) (r 36 (c48 z) (r 13 (r 23 (c58 z) (r 35 (r 32 (c100 z) (r 38 (r 16 (c120 z) (r 37 (c116 z) (r 17 (r 39 (r 18 (c142 z) (r 22 (c154 z) (r 26 (r 31 (c64 z) (r 33 (c122 z) (r 43 (r 34 (c90 z) (r 40 (c266 z) (c499 z))) (c477 z)))) (c109 z)))) (c131 z)) (c127 z)))) (c77 z))) (c17 z))) (c105 z)))) (c598 z))) (c52 z))) (c56 z)))) (c602 z)) (c27 z))) (c1 z))) (c340 z)) (c560 z))) (c590 z))) (c600 z)) (c2 z))) (c159 z))))
lemma c604 : Ban A (524288,0) := (r 20 (c599 z) (r 41 (c596 z) (r 21 (r 10 (c583 z) (r 15 (r 42 (r 14 (c112 z) (r 28 (r 0 (c6 z) (r 8 (r 1 (r 9 (c603 z) (r 31 (r 25 (r 2 (c32 z) (r 3 (c34 z) (r 32 (r 7 (r 23 (c58 z) (r 35 (r 13 (c100 z) (r 4 (c562 z) (r 5 (c54 z) (r 6 (c0 z) (r 11 (r 12 (c588 z) (r 38 (r 16 (c120 z) (r 37 (c116 z) (r 17 (r 39 (r 18 (c142 z) (r 22 (c154 z) (r 30 (c59 z) (r 24 (r 26 (r 29 (c289 z) (r 27 (r 33 (c122 z) (r 43 (r 34 (c90 z) (r 36 (r 40 (c267 z) (c418 z)) (c105 z))) (c477 z))) (c56 z))) (c103 z)) (c27 z))))) (c131 z)) (c127 z)))) (c73 z))) (c598 z)))))) (c17 z))) (c1 z)) (c71 z)))) (c575 z)) (c431 z))) (c340 z)) (c560 z))) (c590 z))) (c600 z)) (c2 z))) (c159 z))))
lemma c605 : Ban A (33554432,512) := (r 19 (c604 z) (r 41 (c596 z) (r 39 (r 10 (c583 z) (r 15 (r 38 (r 16 (c120 z) (r 18 (r 40 (r 17 (c136 z) (r 37 (r 42 (c116 z) (r 31 (r 3 (c34 z) (r 2 (c32 z) (r 7 (r 8 (r 30 (c59 z) (r 29 (c66 z) (r 28 (r 20 (r 43 (r 21 (c160 z) (r 0 (c502 z) (r 1 (r 5 (c54 z) (r 6 (c0 z) (r 12 (c589 z) (r 33 (c122 z) (r 11 (r 32 (r 23 (c58 z) (r 35 (r 13 (c100 z) (r 14 (c110 z) (r 22 (r 24 (r 26 (r 27 (r 34 (c90 z) (r 36 (r 4 (c562 z) (c268 z)) (c105 z))) (c56 z)) (c103 z)) (c27 z)) (c155 z)))) (c17 z))) (c71 z)) (c507 z)))))) (c340 z)))) (c442 z)) (c153 z)) (c394 z)))) (c560 z)) (c1 z)))) (c431 z))) (c127 z))) (c418 z)) (c145 z))) (c73 z)) (c2 z))) (c149 z))))
lemma c606 : Ban A (512,0) := (r 10 (c583 z) (r 19 (c603 z) (r 41 (c596 z) (r 39 (r 18 (r 11 (r 43 (r 34 (c90 z) (r 40 (r 33 (c84 z) (r 15 (r 32 (c345 z) (r 13 (r 16 (c522 z) (r 38 (r 35 (r 17 (c136 z) (r 37 (c214 z) (c127 z))) (c485 z)) (c125 z))) (c572 z))) (c2 z))) (c509 z))) (c477 z)) (c515 z)) (c145 z)) (c149 z)))))
lemma c607 : Ban A (0,0) := (r 9 (c606 z) (r 31 (r 25 (c605 z) (c575 z)) (c431 z)))

lemma impossible : False := endBan (c607 z)
end Pinned

structure Switched (A : Col) : Prop where
  row : full (two (false,21) (true,13)) A
  conn : cuts (two (false,21) (true,13)) A (fun k d =>
    side k (port A d (false,21)) ≠ side k (port A d (true,13)))
  a : A (false,21)=false

namespace Switched
variable {A : Col} (z : Switched A)
include z

lemma c0 : Ban A (2097152,0) := by
  intro h
  exact Bool.false_ne_true (z.a.symm.trans (seen h (false,21) true rfl))
lemma c1 : Ban A (4194305,2097152) := by
  intro h
  exact three z.row 0 true (false,0) (false,21) (true,0) (by decide)
    (seen h (false,0) true rfl) (congrArg Bool.not (seen h (false,21) false rfl)) (seen h (true,0) true rfl)
lemma c2 : Ban A (268435457,2097152) := by
  intro h
  exact three z.row 0 true (false,0) (false,21) (true,6) (by decide)
    (seen h (false,0) true rfl) (congrArg Bool.not (seen h (false,21) false rfl)) (seen h (true,6) true rfl)
lemma c3 : Ban A (0,272629761) := by
  intro h
  exact three z.row 0 false (false,0) (true,0) (true,6) (by decide)
    (seen h (false,0) false rfl) (seen h (true,0) false rfl) (seen h (true,6) false rfl)
lemma c4 : Ban A (272629760,2097152) := by
  intro h
  exact three z.row 0 true (false,21) (true,0) (true,6) (by decide)
    (congrArg Bool.not (seen h (false,21) false rfl)) (seen h (true,0) true rfl) (seen h (true,6) true rfl)
lemma c5 : Ban A (8388611,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,1) true rfl)
lemma c6 : Ban A (0,8388611) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,1) false rfl)
lemma c7 : Ban A (3,34359738368) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,13) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (congrArg Bool.not (seen h (true,13) false rfl))
lemma c8 : Ban A (34359738368,3) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,13) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (congrArg Bool.not (seen h (true,13) true rfl))
lemma c9 : Ban A (8388609,34359738368) := by
  intro h
  exact three z.row 1 true (false,0) (true,1) (true,13) (by decide)
    (seen h (false,0) true rfl) (seen h (true,1) true rfl) (congrArg Bool.not (seen h (true,13) false rfl))
lemma c10 : Ban A (34359738368,8388609) := by
  intro h
  exact three z.row 1 false (false,0) (true,1) (true,13) (by decide)
    (seen h (false,0) false rfl) (seen h (true,1) false rfl) (congrArg Bool.not (seen h (true,13) true rfl))
lemma c11 : Ban A (8388610,34359738368) := by
  intro h
  exact three z.row 1 true (false,1) (true,1) (true,13) (by decide)
    (seen h (false,1) true rfl) (seen h (true,1) true rfl) (congrArg Bool.not (seen h (true,13) false rfl))
lemma c12 : Ban A (34359738368,8388610) := by
  intro h
  exact three z.row 1 false (false,1) (true,1) (true,13) (by decide)
    (seen h (false,1) false rfl) (seen h (true,1) false rfl) (congrArg Bool.not (seen h (true,13) true rfl))
lemma c13 : Ban A (16777222,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,2) true rfl)
lemma c14 : Ban A (0,16777222) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,2) false rfl)
lemma c15 : Ban A (1073741830,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,8) true rfl)
lemma c16 : Ban A (0,1073741830) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,8) false rfl)
lemma c17 : Ban A (1090519042,0) := by
  intro h
  exact three z.row 2 true (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c18 : Ban A (0,1090519042) := by
  intro h
  exact three z.row 2 false (false,1) (true,2) (true,8) (by decide)
    (seen h (false,1) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c19 : Ban A (1090519044,0) := by
  intro h
  exact three z.row 2 true (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) true rfl) (seen h (true,2) true rfl) (seen h (true,8) true rfl)
lemma c20 : Ban A (0,1090519044) := by
  intro h
  exact three z.row 2 false (false,2) (true,2) (true,8) (by decide)
    (seen h (false,2) false rfl) (seen h (true,2) false rfl) (seen h (true,8) false rfl)
lemma c21 : Ban A (33554444,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,3) true rfl)
lemma c22 : Ban A (0,33554444) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,3) false rfl)
lemma c23 : Ban A (2147483660,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,9) true rfl)
lemma c24 : Ban A (0,2147483660) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,9) false rfl)
lemma c25 : Ban A (2181038084,0) := by
  intro h
  exact three z.row 3 true (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c26 : Ban A (0,2181038084) := by
  intro h
  exact three z.row 3 false (false,2) (true,3) (true,9) (by decide)
    (seen h (false,2) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c27 : Ban A (2181038088,0) := by
  intro h
  exact three z.row 3 true (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) true rfl) (seen h (true,3) true rfl) (seen h (true,9) true rfl)
lemma c28 : Ban A (0,2181038088) := by
  intro h
  exact three z.row 3 false (false,3) (true,3) (true,9) (by decide)
    (seen h (false,3) false rfl) (seen h (true,3) false rfl) (seen h (true,9) false rfl)
lemma c29 : Ban A (16777240,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,2) true rfl)
lemma c30 : Ban A (0,16777240) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,2) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,2) false rfl)
lemma c31 : Ban A (67108888,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,4) true rfl)
lemma c32 : Ban A (0,67108888) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,4) false rfl)
lemma c33 : Ban A (83886088,0) := by
  intro h
  exact three z.row 4 true (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c34 : Ban A (0,83886088) := by
  intro h
  exact three z.row 4 false (false,3) (true,2) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c35 : Ban A (83886096,0) := by
  intro h
  exact three z.row 4 true (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c36 : Ban A (0,83886096) := by
  intro h
  exact three z.row 4 false (false,4) (true,2) (true,4) (by decide)
    (seen h (false,4) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c37 : Ban A (134217776,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,5) true rfl)
lemma c38 : Ban A (0,134217776) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,5) false rfl)
lemma c39 : Ban A (68719476784,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,14) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,14) true rfl)
lemma c40 : Ban A (0,68719476784) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,14) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,14) false rfl)
lemma c41 : Ban A (68853694480,0) := by
  intro h
  exact three z.row 5 true (false,4) (true,5) (true,14) (by decide)
    (seen h (false,4) true rfl) (seen h (true,5) true rfl) (seen h (true,14) true rfl)
lemma c42 : Ban A (0,68853694480) := by
  intro h
  exact three z.row 5 false (false,4) (true,5) (true,14) (by decide)
    (seen h (false,4) false rfl) (seen h (true,5) false rfl) (seen h (true,14) false rfl)
lemma c43 : Ban A (68853694496,0) := by
  intro h
  exact three z.row 5 true (false,5) (true,5) (true,14) (by decide)
    (seen h (false,5) true rfl) (seen h (true,5) true rfl) (seen h (true,14) true rfl)
lemma c44 : Ban A (0,68853694496) := by
  intro h
  exact three z.row 5 false (false,5) (true,5) (true,14) (by decide)
    (seen h (false,5) false rfl) (seen h (true,5) false rfl) (seen h (true,14) false rfl)
lemma c45 : Ban A (33554528,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,3) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,3) true rfl)
lemma c46 : Ban A (0,33554528) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,3) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,3) false rfl)
lemma c47 : Ban A (268435552,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,6) true rfl)
lemma c48 : Ban A (0,268435552) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,6) false rfl)
lemma c49 : Ban A (301989920,0) := by
  intro h
  exact three z.row 6 true (false,5) (true,3) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (true,3) true rfl) (seen h (true,6) true rfl)
lemma c50 : Ban A (0,301989920) := by
  intro h
  exact three z.row 6 false (false,5) (true,3) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (true,3) false rfl) (seen h (true,6) false rfl)
lemma c51 : Ban A (301989952,0) := by
  intro h
  exact three z.row 6 true (false,6) (true,3) (true,6) (by decide)
    (seen h (false,6) true rfl) (seen h (true,3) true rfl) (seen h (true,6) true rfl)
lemma c52 : Ban A (0,301989952) := by
  intro h
  exact three z.row 6 false (false,6) (true,3) (true,6) (by decide)
    (seen h (false,6) false rfl) (seen h (true,3) false rfl) (seen h (true,6) false rfl)
lemma c53 : Ban A (134217920,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,5) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,5) true rfl)
lemma c54 : Ban A (0,134217920) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,5) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,5) false rfl)
lemma c55 : Ban A (536871104,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,7) true rfl)
lemma c56 : Ban A (0,536871104) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,7) false rfl)
lemma c57 : Ban A (671088704,0) := by
  intro h
  exact three z.row 7 true (false,6) (true,5) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (true,5) true rfl) (seen h (true,7) true rfl)
lemma c58 : Ban A (0,671088704) := by
  intro h
  exact three z.row 7 false (false,6) (true,5) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (true,5) false rfl) (seen h (true,7) false rfl)
lemma c59 : Ban A (671088768,0) := by
  intro h
  exact three z.row 7 true (false,7) (true,5) (true,7) (by decide)
    (seen h (false,7) true rfl) (seen h (true,5) true rfl) (seen h (true,7) true rfl)
lemma c60 : Ban A (0,671088768) := by
  intro h
  exact three z.row 7 false (false,7) (true,5) (true,7) (by decide)
    (seen h (false,7) false rfl) (seen h (true,5) false rfl) (seen h (true,7) false rfl)
lemma c61 : Ban A (8388992,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,1) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,1) true rfl)
lemma c62 : Ban A (0,8388992) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,1) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,1) false rfl)
lemma c63 : Ban A (1073742208,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,8) true rfl)
lemma c64 : Ban A (0,1073742208) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,8) false rfl)
lemma c65 : Ban A (1082130560,0) := by
  intro h
  exact three z.row 8 true (false,7) (true,1) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (true,1) true rfl) (seen h (true,8) true rfl)
lemma c66 : Ban A (0,1082130560) := by
  intro h
  exact three z.row 8 false (false,7) (true,1) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (true,1) false rfl) (seen h (true,8) false rfl)
lemma c67 : Ban A (1082130688,0) := by
  intro h
  exact three z.row 8 true (false,8) (true,1) (true,8) (by decide)
    (seen h (false,8) true rfl) (seen h (true,1) true rfl) (seen h (true,8) true rfl)
lemma c68 : Ban A (0,1082130688) := by
  intro h
  exact three z.row 8 false (false,8) (true,1) (true,8) (by decide)
    (seen h (false,8) false rfl) (seen h (true,1) false rfl) (seen h (true,8) false rfl)
lemma c69 : Ban A (536871680,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,7) true rfl)
lemma c70 : Ban A (0,536871680) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,7) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,7) false rfl)
lemma c71 : Ban A (2147484416,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,9) true rfl)
lemma c72 : Ban A (0,2147484416) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,9) false rfl)
lemma c73 : Ban A (2684354816,0) := by
  intro h
  exact three z.row 9 true (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c74 : Ban A (0,2684354816) := by
  intro h
  exact three z.row 9 false (false,8) (true,7) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c75 : Ban A (2684355072,0) := by
  intro h
  exact three z.row 9 true (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) true rfl) (seen h (true,7) true rfl) (seen h (true,9) true rfl)
lemma c76 : Ban A (0,2684355072) := by
  intro h
  exact three z.row 9 false (false,9) (true,7) (true,9) (by decide)
    (seen h (false,9) false rfl) (seen h (true,7) false rfl) (seen h (true,9) false rfl)
lemma c77 : Ban A (4294968832,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,10) true rfl)
lemma c78 : Ban A (0,4294968832) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,10) false rfl)
lemma c79 : Ban A (274877908480,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,16) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,16) true rfl)
lemma c80 : Ban A (0,274877908480) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,16) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,16) false rfl)
lemma c81 : Ban A (279172874752,0) := by
  intro h
  exact three z.row 10 true (false,9) (true,10) (true,16) (by decide)
    (seen h (false,9) true rfl) (seen h (true,10) true rfl) (seen h (true,16) true rfl)
lemma c82 : Ban A (0,279172874752) := by
  intro h
  exact three z.row 10 false (false,9) (true,10) (true,16) (by decide)
    (seen h (false,9) false rfl) (seen h (true,10) false rfl) (seen h (true,16) false rfl)
lemma c83 : Ban A (279172875264,0) := by
  intro h
  exact three z.row 10 true (false,10) (true,10) (true,16) (by decide)
    (seen h (false,10) true rfl) (seen h (true,10) true rfl) (seen h (true,16) true rfl)
lemma c84 : Ban A (0,279172875264) := by
  intro h
  exact three z.row 10 false (false,10) (true,10) (true,16) (by decide)
    (seen h (false,10) false rfl) (seen h (true,10) false rfl) (seen h (true,16) false rfl)
lemma c85 : Ban A (8589937664,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,11) true rfl)
lemma c86 : Ban A (0,8589937664) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,11) false rfl)
lemma c87 : Ban A (1099511630848,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,18) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,18) true rfl)
lemma c88 : Ban A (0,1099511630848) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,18) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,18) false rfl)
lemma c89 : Ban A (1108101563392,0) := by
  intro h
  exact three z.row 11 true (false,10) (true,11) (true,18) (by decide)
    (seen h (false,10) true rfl) (seen h (true,11) true rfl) (seen h (true,18) true rfl)
lemma c90 : Ban A (0,1108101563392) := by
  intro h
  exact three z.row 11 false (false,10) (true,11) (true,18) (by decide)
    (seen h (false,10) false rfl) (seen h (true,11) false rfl) (seen h (true,18) false rfl)
lemma c91 : Ban A (1108101564416,0) := by
  intro h
  exact three z.row 11 true (false,11) (true,11) (true,18) (by decide)
    (seen h (false,11) true rfl) (seen h (true,11) true rfl) (seen h (true,18) true rfl)
lemma c92 : Ban A (0,1108101564416) := by
  intro h
  exact three z.row 11 false (false,11) (true,11) (true,18) (by decide)
    (seen h (false,11) false rfl) (seen h (true,11) false rfl) (seen h (true,18) false rfl)
lemma c93 : Ban A (17179875328,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,12) true rfl)
lemma c94 : Ban A (0,17179875328) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,12) false rfl)
lemma c95 : Ban A (8796093028352,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,21) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,21) true rfl)
lemma c96 : Ban A (0,8796093028352) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,21) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,21) false rfl)
lemma c97 : Ban A (8813272893440,0) := by
  intro h
  exact three z.row 12 true (false,11) (true,12) (true,21) (by decide)
    (seen h (false,11) true rfl) (seen h (true,12) true rfl) (seen h (true,21) true rfl)
lemma c98 : Ban A (0,8813272893440) := by
  intro h
  exact three z.row 12 false (false,11) (true,12) (true,21) (by decide)
    (seen h (false,11) false rfl) (seen h (true,12) false rfl) (seen h (true,21) false rfl)
lemma c99 : Ban A (8813272895488,0) := by
  intro h
  exact three z.row 12 true (false,12) (true,12) (true,21) (by decide)
    (seen h (false,12) true rfl) (seen h (true,12) true rfl) (seen h (true,21) true rfl)
lemma c100 : Ban A (0,8813272895488) := by
  intro h
  exact three z.row 12 false (false,12) (true,12) (true,21) (by decide)
    (seen h (false,12) false rfl) (seen h (true,12) false rfl) (seen h (true,21) false rfl)
lemma c101 : Ban A (4294979584,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,10) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,10) true rfl)
lemma c102 : Ban A (0,4294979584) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,10) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,10) false rfl)
lemma c103 : Ban A (34359750656,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,13) true rfl)
lemma c104 : Ban A (0,34359750656) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,13) false rfl)
lemma c105 : Ban A (38654709760,0) := by
  intro h
  exact three z.row 13 true (false,12) (true,10) (true,13) (by decide)
    (seen h (false,12) true rfl) (seen h (true,10) true rfl) (seen h (true,13) true rfl)
lemma c106 : Ban A (38654713856,0) := by
  intro h
  exact three z.row 13 true (false,13) (true,10) (true,13) (by decide)
    (seen h (false,13) true rfl) (seen h (true,10) true rfl) (seen h (true,13) true rfl)
lemma c107 : Ban A (0,38654713856) := by
  intro h
  exact three z.row 13 false (false,13) (true,10) (true,13) (by decide)
    (seen h (false,13) false rfl) (seen h (true,10) false rfl) (seen h (true,13) false rfl)
lemma c108 : Ban A (67133440,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,4) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,4) true rfl)
lemma c109 : Ban A (0,67133440) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,4) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,4) false rfl)
lemma c110 : Ban A (68719501312,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,14) true rfl)
lemma c111 : Ban A (0,68719501312) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,14) false rfl)
lemma c112 : Ban A (68786593792,0) := by
  intro h
  exact three z.row 14 true (false,13) (true,4) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (true,4) true rfl) (seen h (true,14) true rfl)
lemma c113 : Ban A (0,68786593792) := by
  intro h
  exact three z.row 14 false (false,13) (true,4) (true,14) (by decide)
    (seen h (false,13) false rfl) (seen h (true,4) false rfl) (seen h (true,14) false rfl)
lemma c114 : Ban A (68786601984,0) := by
  intro h
  exact three z.row 14 true (false,14) (true,4) (true,14) (by decide)
    (seen h (false,14) true rfl) (seen h (true,4) true rfl) (seen h (true,14) true rfl)
lemma c115 : Ban A (0,68786601984) := by
  intro h
  exact three z.row 14 false (false,14) (true,4) (true,14) (by decide)
    (seen h (false,14) false rfl) (seen h (true,4) false rfl) (seen h (true,14) false rfl)
lemma c116 : Ban A (137439002624,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,15) true rfl)
lemma c117 : Ban A (0,137439002624) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,15) false rfl)
lemma c118 : Ban A (4398046560256,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,20) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,20) true rfl)
lemma c119 : Ban A (0,4398046560256) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,20) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,20) false rfl)
lemma c120 : Ban A (4535485480960,0) := by
  intro h
  exact three z.row 15 true (false,14) (true,15) (true,20) (by decide)
    (seen h (false,14) true rfl) (seen h (true,15) true rfl) (seen h (true,20) true rfl)
lemma c121 : Ban A (0,4535485480960) := by
  intro h
  exact three z.row 15 false (false,14) (true,15) (true,20) (by decide)
    (seen h (false,14) false rfl) (seen h (true,15) false rfl) (seen h (true,20) false rfl)
lemma c122 : Ban A (4535485497344,0) := by
  intro h
  exact three z.row 15 true (false,15) (true,15) (true,20) (by decide)
    (seen h (false,15) true rfl) (seen h (true,15) true rfl) (seen h (true,20) true rfl)
lemma c123 : Ban A (0,4535485497344) := by
  intro h
  exact three z.row 15 false (false,15) (true,15) (true,20) (by decide)
    (seen h (false,15) false rfl) (seen h (true,15) false rfl) (seen h (true,20) false rfl)
lemma c124 : Ban A (8590032896,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,11) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,11) true rfl)
lemma c125 : Ban A (0,8590032896) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,11) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,11) false rfl)
lemma c126 : Ban A (274878005248,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,16) true rfl)
lemma c127 : Ban A (0,274878005248) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,16) false rfl)
lemma c128 : Ban A (283467874304,0) := by
  intro h
  exact three z.row 16 true (false,15) (true,11) (true,16) (by decide)
    (seen h (false,15) true rfl) (seen h (true,11) true rfl) (seen h (true,16) true rfl)
lemma c129 : Ban A (0,283467874304) := by
  intro h
  exact three z.row 16 false (false,15) (true,11) (true,16) (by decide)
    (seen h (false,15) false rfl) (seen h (true,11) false rfl) (seen h (true,16) false rfl)
lemma c130 : Ban A (283467907072,0) := by
  intro h
  exact three z.row 16 true (false,16) (true,11) (true,16) (by decide)
    (seen h (false,16) true rfl) (seen h (true,11) true rfl) (seen h (true,16) true rfl)
lemma c131 : Ban A (0,283467907072) := by
  intro h
  exact three z.row 16 false (false,16) (true,11) (true,16) (by decide)
    (seen h (false,16) false rfl) (seen h (true,11) false rfl) (seen h (true,16) false rfl)
lemma c132 : Ban A (137439150080,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,15) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,15) true rfl)
lemma c133 : Ban A (0,137439150080) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,15) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,15) false rfl)
lemma c134 : Ban A (549756010496,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,17) true rfl)
lemma c135 : Ban A (0,549756010496) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,17) false rfl)
lemma c136 : Ban A (687194832896,0) := by
  intro h
  exact three z.row 17 true (false,16) (true,15) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (true,15) true rfl) (seen h (true,17) true rfl)
lemma c137 : Ban A (0,687194832896) := by
  intro h
  exact three z.row 17 false (false,16) (true,15) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (true,15) false rfl) (seen h (true,17) false rfl)
lemma c138 : Ban A (687194898432,0) := by
  intro h
  exact three z.row 17 true (false,17) (true,15) (true,17) (by decide)
    (seen h (false,17) true rfl) (seen h (true,15) true rfl) (seen h (true,17) true rfl)
lemma c139 : Ban A (0,687194898432) := by
  intro h
  exact three z.row 17 false (false,17) (true,15) (true,17) (by decide)
    (seen h (false,17) false rfl) (seen h (true,15) false rfl) (seen h (true,17) false rfl)
lemma c140 : Ban A (17180262400,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,12) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,12) true rfl)
lemma c141 : Ban A (0,17180262400) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,12) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,12) false rfl)
lemma c142 : Ban A (1099512020992,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,18) true rfl)
lemma c143 : Ban A (0,1099512020992) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,18) false rfl)
lemma c144 : Ban A (1116691628032,0) := by
  intro h
  exact three z.row 18 true (false,17) (true,12) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (true,12) true rfl) (seen h (true,18) true rfl)
lemma c145 : Ban A (0,1116691628032) := by
  intro h
  exact three z.row 18 false (false,17) (true,12) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (true,12) false rfl) (seen h (true,18) false rfl)
lemma c146 : Ban A (1116691759104,0) := by
  intro h
  exact three z.row 18 true (false,18) (true,12) (true,18) (by decide)
    (seen h (false,18) true rfl) (seen h (true,12) true rfl) (seen h (true,18) true rfl)
lemma c147 : Ban A (0,1116691759104) := by
  intro h
  exact three z.row 18 false (false,18) (true,12) (true,18) (by decide)
    (seen h (false,18) false rfl) (seen h (true,12) false rfl) (seen h (true,18) false rfl)
lemma c148 : Ban A (549756600320,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,17) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,17) true rfl)
lemma c149 : Ban A (0,549756600320) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,17) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,17) false rfl)
lemma c150 : Ban A (2199024041984,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,19) true rfl)
lemma c151 : Ban A (0,2199024041984) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,19) false rfl)
lemma c152 : Ban A (2748779331584,0) := by
  intro h
  exact three z.row 19 true (false,18) (true,17) (true,19) (by decide)
    (seen h (false,18) true rfl) (seen h (true,17) true rfl) (seen h (true,19) true rfl)
lemma c153 : Ban A (0,2748779331584) := by
  intro h
  exact three z.row 19 false (false,18) (true,17) (true,19) (by decide)
    (seen h (false,18) false rfl) (seen h (true,17) false rfl) (seen h (true,19) false rfl)
lemma c154 : Ban A (2748779593728,0) := by
  intro h
  exact three z.row 19 true (false,19) (true,17) (true,19) (by decide)
    (seen h (false,19) true rfl) (seen h (true,17) true rfl) (seen h (true,19) true rfl)
lemma c155 : Ban A (0,2748779593728) := by
  intro h
  exact three z.row 19 false (false,19) (true,17) (true,19) (by decide)
    (seen h (false,19) false rfl) (seen h (true,17) false rfl) (seen h (true,19) false rfl)
lemma c156 : Ban A (5767168,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,0) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,0) true rfl)
lemma c157 : Ban A (0,5767168) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,0) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,0) false rfl)
lemma c158 : Ban A (4398048083968,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,20) true rfl)
lemma c159 : Ban A (0,4398048083968) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,20) false rfl)
lemma c160 : Ban A (4398051229696,0) := by
  intro h
  exact three z.row 20 true (false,19) (true,0) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (true,0) true rfl) (seen h (true,20) true rfl)
lemma c161 : Ban A (0,4398051229696) := by
  intro h
  exact three z.row 20 false (false,19) (true,0) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (true,0) false rfl) (seen h (true,20) false rfl)
lemma c162 : Ban A (4398051753984,0) := by
  intro h
  exact three z.row 20 true (false,20) (true,0) (true,20) (by decide)
    (seen h (false,20) true rfl) (seen h (true,0) true rfl) (seen h (true,20) true rfl)
lemma c163 : Ban A (0,4398051753984) := by
  intro h
  exact three z.row 20 false (false,20) (true,0) (true,20) (by decide)
    (seen h (false,20) false rfl) (seen h (true,0) false rfl) (seen h (true,20) false rfl)
lemma c164 : Ban A (0,2199026401280) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,19) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,19) false rfl)
lemma c165 : Ban A (0,8796096167936) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,21) false rfl)
lemma c166 : Ban A (10995117326336,0) := by
  intro h
  exact three z.row 21 true (false,20) (true,19) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (true,19) true rfl) (seen h (true,21) true rfl)
lemma c167 : Ban A (0,10995118374912) := by
  intro h
  exact three z.row 21 false (false,21) (true,19) (true,21) (by decide)
    (seen h (false,21) false rfl) (seen h (true,19) false rfl) (seen h (true,21) false rfl)
lemma c168 : Ban A (0,34642853890) := by
  intro h
  exact shut h z.conn 3 0 2 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c169 : Ban A (3321888786,0) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c170 : Ban A (0,3321888786) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c171 : Ban A (69558337680,0) := by
  intro h
  exact shut h z.conn 224 5 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c172 : Ban A (0,69558337680) := by
  intro h
  exact shut h z.conn 224 5 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c173 : Ban A (3363832384,0) := by
  intro h
  exact shut h z.conn 896 7 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c174 : Ban A (0,3363832384) := by
  intro h
  exact shut h z.conn 896 7 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c175 : Ban A (151019560,0) := by
  intro h
  exact shut h z.conn 16432 4 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c176 : Ban A (0,151019560) := by
  intro h
  exact shut h z.conn 16432 4 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c177 : Ban A (1103806695936,0) := by
  intro h
  exact shut h z.conn 68608 10 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c178 : Ban A (5231270313984,0) := by
  intro h
  exact shut h z.conn 229376 15 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c179 : Ban A (0,5231270313984) := by
  intro h
  exact shut h z.conn 229376 15 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c180 : Ban A (8804683355136,0) := by
  intro h
  exact shut h z.conn 268288 11 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c181 : Ban A (0,8804683355136) := by
  intro h
  exact shut h z.conn 268288 11 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c182 : Ban A (3453154295808,0) := by
  intro h
  exact shut h z.conn 917504 17 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c183 : Ban A (0,3453154295808) := by
  intro h
  exact shut h z.conn 917504 17 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c184 : Ban A (0,13743901900800) := by
  intro h
  exact shut h z.conn 3670016 19 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c185 : Ban A (402654124,0) := by
  intro h
  exact shut h z.conn 712 3 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c186 : Ban A (0,402654124) := by
  intro h
  exact shut h z.conn 712 3 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c187 : Ban A (10230612107776,0) := by
  intro h
  exact shut h z.conn 15360 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c188 : Ban A (2199029006336,0) := by
  intro h
  exact shut h z.conn 1736704 15 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c189 : Ban A (0,1649271248896) := by
  intro h
  exact shut h z.conn 2887680 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c190 : Ban A (15427799875586,0) := by
  intro h
  exact shut h z.conn 3145731 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c191 : Ban A (3250585704,34361835520) := by
  intro h
  exact shut h z.conn 79 0 4 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c192 : Ban A (0,37612421224) := by
  intro h
  exact shut h z.conn 79 0 4 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c193 : Ban A (71756152964,0) := by
  intro h
  exact shut h z.conn 248 3 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c194 : Ban A (0,71756152964) := by
  intro h
  exact shut h z.conn 248 3 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c195 : Ban A (69331845486,0) := by
  intro h
  exact shut h z.conn 436 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c196 : Ban A (1782579490,34361835520) := by
  intro h
  exact shut h z.conn 451 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c197 : Ban A (0,36144415010) := by
  intro h
  exact shut h z.conn 451 0 2 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c198 : Ban A (68987913116,0) := by
  intro h
  exact shut h z.conn 744 3 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c199 : Ban A (0,68987913116) := by
  intro h
  exact shut h z.conn 744 3 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c200 : Ban A (645923474,0) := by
  intro h
  exact shut h z.conn 796 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c201 : Ban A (1484784172,0) := by
  intro h
  exact shut h z.conn 968 3 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c202 : Ban A (0,1484784172) := by
  intro h
  exact shut h z.conn 968 3 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c203 : Ban A (9947144364544,0) := by
  intro h
  exact shut h z.conn 80896 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c204 : Ban A (4647221794304,0) := by
  intro h
  exact shut h z.conn 123904 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c205 : Ban A (9113921004032,0) := by
  intro h
  exact shut h z.conn 277504 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c206 : Ban A (2482496749568,0) := by
  intro h
  exact shut h z.conn 1802240 15 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c207 : Ban A (3315720110080,0) := by
  intro h
  exact shut h z.conn 1998848 15 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c208 : Ban A (0,558349554688) := by
  intro h
  exact shut h z.conn 2889728 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c209 : Ban A (0,1236954322944) := by
  intro h
  exact shut h z.conn 3018752 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c210 : Ban A (34359738368,6618813573121) := by
  intro h
  exact shut h z.conn 3158017 0 1 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c211 : Ban A (13778532171778,0) := by
  intro h
  exact shut h z.conn 3670019 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c212 : Ban A (0,8796099821568) := by
  intro h
  exact shut h z.conn 3833856 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c213 : Ban A (0,6047320381440) := by
  intro h
  exact shut h z.conn 3936256 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c214 : Ban A (3300917360,34361835520) := by
  intro h
  exact shut h z.conn 95 0 5 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c215 : Ban A (0,37662752880) := by
  intro h
  exact shut h z.conn 95 0 5 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c216 : Ban A (72813117570,0) := by
  intro h
  exact shut h z.conn 252 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c217 : Ban A (0,72813117570) := by
  intro h
  exact shut h z.conn 252 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c218 : Ban A (2168455656,34361835520) := by
  intro h
  exact shut h z.conn 335 0 4 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c219 : Ban A (0,36530291176) := by
  intro h
  exact shut h z.conn 335 0 4 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c220 : Ban A (725614884,34361835520) := by
  intro h
  exact shut h z.conn 455 0 3 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c221 : Ban A (0,35087450404) := by
  intro h
  exact shut h z.conn 455 0 3 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c222 : Ban A (70367838482,34361835520) := by
  intro h
  exact shut h z.conn 483 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c223 : Ban A (0,104729674002) := by
  intro h
  exact shut h z.conn 483 0 2 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c224 : Ban A (34359738368,637534865) := by
  intro h
  exact shut h z.conn 798 1 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c225 : Ban A (243270226,0) := by
  intro h
  exact shut h z.conn 924 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c226 : Ban A (70070043164,0) := by
  intro h
  exact shut h z.conn 1000 3 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c227 : Ban A (0,70070043164) := by
  intro h
  exact shut h z.conn 1000 3 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c228 : Ban A (378544346388,0) := by
  intro h
  exact shut h z.conn 26136 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c229 : Ban A (311452259824,0) := by
  intro h
  exact shut h z.conn 26272 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c230 : Ban A (5738143488512,0) := by
  intro h
  exact shut h z.conn 125952 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c231 : Ban A (5059538720256,0) := by
  intro h
  exact shut h z.conn 254976 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c232 : Ban A (8830453260800,0) := by
  intro h
  exact shut h z.conn 343040 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c233 : Ban A (3599187853312,0) := by
  intro h
  exact shut h z.conn 2064384 15 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c234 : Ban A (0,146032628736) := by
  intro h
  exact shut h z.conn 3020800 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c235 : Ban A (34359738368,4969545869313) := by
  intro h
  exact shut h z.conn 3682305 0 1 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c236 : Ban A (0,9079567564800) := by
  intro h
  exact shut h z.conn 3899392 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c237 : Ban A (0,4956398687232) := by
  intro h
  exact shut h z.conn 3938304 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c238 : Ban A (0,5635003455488) := by
  intro h
  exact shut h z.conn 4067328 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c239 : Ban A (0,9912790925312) := by
  intro h
  exact shut h z.conn 4096000 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c240 : Ban A (2218787312,34361835520) := by
  intro h
  exact shut h z.conn 351 0 5 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c241 : Ban A (0,36580622832) := by
  intro h
  exact shut h z.conn 351 0 5 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c242 : Ban A (69310873876,34361835520) := by
  intro h
  exact shut h z.conn 487 0 3 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c243 : Ban A (0,103672709396) := by
  intro h
  exact shut h z.conn 487 0 3 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c244 : Ban A (0,4026556546) := by
  intro h
  exact shut h z.conn 16636 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c245 : Ban A (379601310994,0) := by
  intro h
  exact shut h z.conn 26140 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c246 : Ban A (309959087396,0) := by
  intro h
  exact shut h z.conn 26168 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c247 : Ban A (311401928168,0) := by
  intro h
  exact shut h z.conn 26288 4 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c248 : Ban A (312534389872,0) := by
  intro h
  exact shut h z.conn 26528 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c249 : Ban A (6150460414464,0) := by
  intro h
  exact shut h z.conn 257024 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c250 : Ban A (9517647831552,0) := by
  intro h
  exact shut h z.conn 474112 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c251 : Ban A (0,412320568320) := by
  intro h
  exact shut h z.conn 3086336 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c252 : Ban A (15430769442920,0) := by
  intro h
  exact shut h z.conn 3145807 0 4 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c253 : Ban A (15429301436706,0) := by
  intro h
  exact shut h z.conn 3146179 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c254 : Ban A (8830730092546,0) := by
  intro h
  exact shut h z.conn 3833859 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c255 : Ban A (34359738368,6051877496833) := by
  intro h
  exact shut h z.conn 3944449 0 1 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c256 : Ban A (0,4544081761280) := by
  intro h
  exact shut h z.conn 4069376 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c257 : Ban A (0,10196258668544) := by
  intro h
  exact shut h z.conn 4161536 15 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c258 : Ban A (69063410178,0) := by
  intro h
  exact shut h z.conn 1020 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c259 : Ban A (0,69063410178) := by
  intro h
  exact shut h z.conn 1020 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c260 : Ban A (311016052002,0) := by
  intro h
  exact shut h z.conn 26172 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c261 : Ban A (312484058216,0) := by
  intro h
  exact shut h z.conn 26544 4 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c262 : Ban A (10299918795028,0) := by
  intro h
  exact shut h z.conn 32280 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c263 : Ban A (10232826708464,0) := by
  intro h
  exact shut h z.conn 32416 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c264 : Ban A (13778255372800,0) := by
  intro h
  exact shut h z.conn 506880 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c265 : Ban A (11166915535360,0) := by
  intro h
  exact shut h z.conn 998400 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c266 : Ban A (2220503353856,0) := by
  intro h
  exact shut h z.conn 2067456 10 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c267 : Ban A (15430819774576,0) := by
  intro h
  exact shut h z.conn 3145823 0 5 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c268 : Ban A (15429687312872,0) := by
  intro h
  exact shut h z.conn 3146063 0 4 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c269 : Ban A (15428244472100,0) := by
  intro h
  exact shut h z.conn 3146183 0 3 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c270 : Ban A (15497886695698,0) := by
  intro h
  exact shut h z.conn 3146211 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c271 : Ban A (13781501739112,0) := by
  intro h
  exact shut h z.conn 3670095 0 4 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c272 : Ban A (13780033732898,0) := by
  intro h
  exact shut h z.conn 3670467 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c273 : Ban A (9114197835778,0) := by
  intro h
  exact shut h z.conn 3899395 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c274 : Ban A (34359738368,4960955802625) := by
  intro h
  exact shut h z.conn 3946497 0 1 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c275 : Ban A (34359738368,5639560570881) := by
  intro h
  exact shut h z.conn 4075521 0 1 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c276 : Ban A (9947421196290,0) := by
  intro h
  exact shut h z.conn 4096003 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c277 : Ban A (34359738368,69055021569) := by
  intro h
  exact shut h z.conn 1022 1 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c278 : Ban A (276849154,0) := by
  intro h
  exact shut h z.conn 17404 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c279 : Ban A (0,276849154) := by
  intro h
  exact shut h z.conn 17404 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c35 : A (true,13) <;> cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c280 : Ban A (10300975759634,0) := by
  intro h
  exact shut h z.conn 32284 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c281 : Ban A (10231333536036,0) := by
  intro h
  exact shut h z.conn 32312 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c282 : Ban A (10232776376808,0) := by
  intro h
  exact shut h z.conn 32432 4 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c283 : Ban A (10233908838512,0) := by
  intro h
  exact shut h z.conn 32672 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c284 : Ban A (10016451051796,0) := by
  intro h
  exact shut h z.conn 97816 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c285 : Ban A (9949358965232,0) := by
  intro h
  exact shut h z.conn 97952 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c286 : Ban A (9183227691284,0) := by
  intro h
  exact shut h z.conn 294424 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c287 : Ban A (9116135604720,0) := by
  intro h
  exact shut h z.conn 294560 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c288 : Ban A (13847041933824,0) := by
  intro h
  exact shut h z.conn 523264 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c289 : Ban A (15427523076608,0) := by
  intro h
  exact shut h z.conn 1031168 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c290 : Ban A (15429737644528,0) := by
  intro h
  exact shut h z.conn 3146079 0 5 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c291 : Ban A (15496829731092,0) := by
  intro h
  exact shut h z.conn 3146215 0 3 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c292 : Ban A (13781552070768,0) := by
  intro h
  exact shut h z.conn 3670111 0 5 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c293 : Ban A (13780419609064,0) := by
  intro h
  exact shut h z.conn 3670351 0 4 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c294 : Ban A (13778976768292,0) := by
  intro h
  exact shut h z.conn 3670471 0 3 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c295 : Ban A (13848618991890,0) := by
  intro h
  exact shut h z.conn 3670499 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c296 : Ban A (34359738368,4548638876673) := by
  intro h
  exact shut h z.conn 4077569 0 1 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c297 : Ban A (10230888939522,0) := by
  intro h
  exact shut h z.conn 4161539 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c298 : Ban A (0,274884219904) := by
  intro h
  exact shut h z.conn 4167680 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c299 : Ban A (68790780416,34361835520) := by
  intro h
  exact shut h z.conn 1023 0 10 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c300 : Ban A (0,103152615936) := by
  intro h
  exact shut h z.conn 1023 0 10 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c301 : Ban A (34359738368,268460545) := by
  intro h
  exact shut h z.conn 17406 1 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c302 : Ban A (10232390500642,0) := by
  intro h
  exact shut h z.conn 32316 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c303 : Ban A (10233858506856,0) := by
  intro h
  exact shut h z.conn 32688 4 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c304 : Ban A (10017508016402,0) := by
  intro h
  exact shut h z.conn 97820 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c305 : Ban A (9947865792804,0) := by
  intro h
  exact shut h z.conn 97848 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c306 : Ban A (9949308633576,0) := by
  intro h
  exact shut h z.conn 97968 4 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c307 : Ban A (9950441095280,0) := by
  intro h
  exact shut h z.conn 98208 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c308 : Ban A (9184284655890,0) := by
  intro h
  exact shut h z.conn 294428 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c309 : Ban A (9114642432292,0) := by
  intro h
  exact shut h z.conn 294456 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c310 : Ban A (9116085273064,0) := by
  intro h
  exact shut h z.conn 294576 4 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c311 : Ban A (9117217734768,0) := by
  intro h
  exact shut h z.conn 294816 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c312 : Ban A (8899759948052,0) := by
  intro h
  exact shut h z.conn 359960 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c313 : Ban A (8832667861488,0) := by
  intro h
  exact shut h z.conn 360096 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c314 : Ban A (15496309637632,0) := by
  intro h
  exact shut h z.conn 1047552 10 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c315 : Ban A (13780469940720,0) := by
  intro h
  exact shut h z.conn 3670367 0 5 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c316 : Ban A (13847562027284,0) := by
  intro h
  exact shut h z.conn 3670503 0 3 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c317 : Ban A (8833699659880,0) := by
  intro h
  exact shut h z.conn 3833935 0 4 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c318 : Ban A (8832231653666,0) := by
  intro h
  exact shut h z.conn 3834307 0 2 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c319 : Ban A (0,4301279744) := by
  intro h
  exact shut h z.conn 4168704 10 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,21) false rfl]; cases c35 : A (true,13) <;> decide) (by decide +kernel)
lemma c320 : Ban A (4219392,34361835520) := by
  intro h
  exact shut h z.conn 17407 0 10 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c321 : Ban A (0,34366054912) := by
  intro h
  exact shut h z.conn 17407 0 10 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,13) false rfl]; rw [seen h (false,21) false rfl]; decide) (by decide +kernel)
lemma c322 : Ban A (309514490882,0) := by
  intro h
  exact shut h z.conn 26620 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c323 : Ban A (9948922757410,0) := by
  intro h
  exact shut h z.conn 97852 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c324 : Ban A (9950390763624,0) := by
  intro h
  exact shut h z.conn 98224 4 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c325 : Ban A (9115699396898,0) := by
  intro h
  exact shut h z.conn 294460 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c326 : Ban A (9117167403112,0) := by
  intro h
  exact shut h z.conn 294832 4 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c327 : Ban A (8900816912658,0) := by
  intro h
  exact shut h z.conn 359964 2 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c328 : Ban A (8831174689060,0) := by
  intro h
  exact shut h z.conn 359992 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c329 : Ban A (8832617529832,0) := by
  intro h
  exact shut h z.conn 360112 4 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c330 : Ban A (8833749991536,0) := by
  intro h
  exact shut h z.conn 360352 5 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,13) true rfl]; cases c21 : A (false,21) <;> decide) (by decide +kernel)
lemma c331 : Ban A (0,13743895609344) := (r 19 (r 21 (c0 z) (r 20 (r 22 (c156 z) (c184 z)) (c165 z))) (c149 z))
lemma c332 : Ban A (2199024680960,4947802324992) := (r 37 (c116 z) (r 17 (r 19 (c150 z) (r 22 (c188 z) (c161 z))) (c139 z)))
lemma c333 : Ban A (136,553648640) := (r 31 (r 2 (c23 z) (r 8 (r 30 (c63 z) (c20 z)) (c70 z))) (c76 z))
lemma c334 : Ban A (4210848,620756992) := (r 21 (c0 z) (r 0 (c1 z) (r 3 (r 9 (r 4 (r 36 (c39 z) (r 13 (r 35 (r 23 (r 30 (c65 z) (r 2 (r 8 (c61 z) (r 31 (c23 z) (c74 z))) (c20 z))) (c10 z)) (c320 z)) (c113 z))) (c36 z)) (c333 z)) (c34 z))))
lemma c335 : Ban A (2168472100,67108864) := (r 21 (c0 z) (r 0 (c1 z) (r 1 (c13 z) (r 3 (c23 z) (r 4 (r 36 (c39 z) (r 13 (r 35 (c8 z) (c320 z)) (c113 z))) (c32 z))))))
lemma c336 : Ban A (17179869696,1133871374336) := (r 32 (r 10 (c77 z) (r 11 (r 12 (c93 z) (c104 z)) (c88 z))) (c107 z))
lemma c337 : Ban A (34359742464,6047582527489) := (r 32 (c105 z) (r 11 (r 34 (c93 z) (c145 z)) (c255 z)))
lemma c338 : Ban A (16896,14843407114240) := (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 28 (c4 z) (r 0 (c1 z) (r 34 (r 35 (r 12 (c337 z) (r 11 (r 20 (r 32 (c266 z) (c102 z)) (c165 z)) (c96 z))) (c336 z)) (c145 z)))) (c161 z))) (c167 z)) (c143 z)))
lemma c339 : Ban A (16794112,14843574878208) := (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 0 (c1 z) (r 13 (r 35 (r 1 (r 2 (c13 z) (r 3 (r 4 (c29 z) (r 36 (c110 z) (c42 z))) (c22 z))) (c8 z)) (c320 z)) (c338 z))) (c161 z))) (c167 z)) (c143 z)))
lemma c340 : Ban A (16384,14844178857984) := (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 0 (c1 z) (r 7 (r 28 (c4 z) (r 5 (r 24 (r 9 (c339 z) (r 8 (r 23 (c61 z) (r 1 (r 2 (c13 z) (r 3 (r 6 (r 31 (r 35 (c10 z) (c218 z)) (c76 z)) (c58 z)) (c22 z))) (c6 z))) (c70 z))) (c334 z)) (c50 z))) (c60 z))) (c161 z))) (c167 z)) (c143 z)))
lemma c341 : Ban A (33570816,14844078194688) := (r 6 (r 5 (c45 z) (r 36 (r 13 (c110 z) (r 9 (c338 z) (r 31 (r 2 (c25 z) (r 3 (c27 z) (r 7 (r 8 (r 23 (c61 z) (r 28 (c51 z) (r 30 (c63 z) (c202 z)))) (c70 z)) (c60 z)))) (c76 z)))) (c44 z))) (c58 z))
lemma c342 : Ban A (16384,14844078194688) := (r 7 (r 25 (c341 z) (r 26 (r 13 (c108 z) (r 9 (c338 z) (r 8 (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 0 (c1 z) (r 36 (c114 z) (r 4 (r 28 (c4 z) (r 5 (r 6 (r 31 (r 35 (r 23 (c61 z) (c10 z)) (c240 z)) (c76 z)) (c58 z)) (c50 z))) (c42 z)))) (c161 z))) (c167 z)) (c143 z))) (c70 z)))) (c340 z))) (c60 z))
lemma c343 : Ban A (134217728,838860928) := (r 5 (r 4 (c37 z) (r 36 (c43 z) (c172 z))) (c50 z))
lemma c344 : Ban A (16777216,68719484960) := (r 4 (r 26 (c35 z) (c113 z)) (c40 z))
lemma c345 : Ban A (71001194496,268435456) := (r 5 (c43 z) (r 25 (r 3 (c27 z) (r 4 (c41 z) (r 26 (c114 z) (c32 z)))) (c50 z)))
lemma c346 : Ban A (16777216,8388737) := (r 1 (r 30 (c17 z) (c66 z)) (c6 z))
lemma c347 : Ban A (256,69055021709) := (r 24 (r 23 (r 35 (c277 z) (r 1 (c11 z) (r 30 (c67 z) (c16 z)))) (c346 z)) (c34 z))
lemma c348 : Ban A (2315256064,68987912737) := (r 2 (c25 z) (r 4 (r 6 (r 7 (c53 z) (r 3 (c27 z) (r 26 (r 24 (c35 z) (r 1 (r 30 (c169 z) (c20 z)) (c14 z))) (c347 z)))) (c48 z)) (c40 z)))
lemma c349 : Ban A (167772160,69524783617) := (r 31 (r 2 (c25 z) (r 3 (c27 z) (r 8 (r 5 (r 4 (c37 z) (r 6 (c45 z) (r 7 (r 23 (c61 z) (r 30 (c63 z) (c227 z))) (c56 z)))) (c348 z)) (c70 z)))) (c76 z))
lemma c350 : Ban A (134217728,838860800) := (r 6 (r 7 (c53 z) (c343 z)) (c52 z))
lemma c351 : Ban A (16416,14843943976960) := (r 27 (r 4 (c37 z) (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 28 (c4 z) (r 25 (r 36 (c43 z) (r 0 (c1 z) (r 9 (r 13 (r 26 (c108 z) (r 3 (r 6 (c45 z) (r 7 (r 24 (c175 z) (c334 z)) (c56 z))) (c32 z))) (c338 z)) (c349 z)))) (c350 z))) (c161 z))) (c167 z)) (c143 z)))) (c342 z))
lemma c352 : Ban A (33554456,69591892096) := (r 2 (c21 z) (r 24 (c29 z) (r 31 (c27 z) (c194 z))))
lemma c353 : Ban A (16896,14843943976960) := (r 5 (c351 z) (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 28 (c4 z) (r 6 (r 27 (r 7 (c53 z) (r 0 (c1 z) (r 13 (r 35 (r 1 (r 26 (c108 z) (r 36 (c110 z) (r 25 (r 4 (r 3 (c352 z) (r 24 (r 30 (c17 z) (r 8 (r 2 (c13 z) (r 31 (c71 z) (c24 z))) (c64 z))) (c34 z))) (c40 z)) (c50 z)))) (c8 z)) (c320 z)) (c338 z)))) (c342 z)) (c48 z))) (c161 z))) (c167 z)) (c143 z))))
lemma c354 : Ban A (16384,14843943976960) := (r 5 (c351 z) (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 28 (c4 z) (r 25 (r 9 (c353 z) (r 31 (r 8 (r 0 (c1 z) (r 27 (r 36 (c345 z) (c348 z)) (c342 z))) (c70 z)) (c76 z))) (c50 z))) (c161 z))) (c167 z)) (c143 z))))
lemma c355 : Ban A (2717908992,402653736) := (r 2 (c25 z) (r 6 (r 7 (c55 z) (r 8 (c73 z) (c186 z))) (c48 z)))
lemma c356 : Ban A (69294096384,67109384) := (r 21 (c0 z) (r 0 (c1 z) (r 4 (r 5 (c39 z) (r 27 (c41 z) (r 28 (c4 z) (r 31 (c355 z) (r 2 (r 8 (r 24 (r 35 (r 1 (c13 z) (c8 z)) (c242 z)) (c34 z)) (c72 z)) (c24 z)))))) (c32 z))))
lemma c357 : Ban A (69294096664,0) := (r 21 (c0 z) (r 0 (c1 z) (r 2 (c21 z) (r 24 (c29 z) (r 30 (r 23 (c67 z) (r 1 (r 35 (c10 z) (c222 z)) (c14 z))) (c20 z))))))
lemma c358 : Ban A (33554432,2281701904) := (r 5 (r 6 (c45 z) (r 7 (r 8 (r 23 (c61 z) (r 30 (c63 z) (c174 z))) (c72 z)) (c54 z))) (c38 z))
lemma c359 : Ban A (68753047552,14843407106048) := (r 13 (c110 z) (r 9 (c338 z) (r 29 (r 18 (r 21 (c0 z) (r 41 (r 19 (c150 z) (r 22 (r 26 (c114 z) (r 3 (r 31 (c27 z) (r 8 (r 4 (c357 z) (r 27 (r 5 (c43 z) (r 28 (c4 z) (r 6 (c57 z) (c48 z)))) (c358 z))) (c72 z))) (c356 z))) (c161 z))) (c167 z))) (c143 z)) (c354 z))))
lemma c360 : Ban A (16392,68786585616) := (r 5 (r 13 (r 24 (r 27 (c175 z) (c42 z)) (c36 z)) (c113 z)) (c40 z))
lemma c361 : Ban A (33570824,14843407106064) := (r 36 (c359 z) (r 26 (r 13 (c108 z) (r 9 (c338 z) (r 31 (c27 z) (r 8 (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 0 (c1 z) (r 2 (c21 z) (r 24 (c33 z) (r 1 (r 5 (r 27 (r 29 (r 30 (r 35 (r 23 (c67 z) (c10 z)) (c196 z)) (c20 z)) (c354 z)) (c42 z)) (c40 z)) (c14 z))))) (c161 z))) (c167 z)) (c143 z))) (c72 z))))) (c360 z)))
lemma c362 : Ban A (725614880,8) := (r 21 (c0 z) (r 0 (c1 z) (r 31 (c73 z) (r 2 (r 35 (r 1 (c13 z) (c8 z)) (c220 z)) (c24 z)))))
lemma c363 : Ban A (33570816,14843407106064) := (r 3 (c361 z) (r 36 (c359 z) (r 27 (r 29 (r 7 (c59 z) (r 24 (r 18 (r 21 (c0 z) (r 41 (r 19 (c150 z) (r 22 (r 5 (r 8 (c362 z) (r 26 (r 13 (c108 z) (r 9 (c338 z) (r 28 (c49 z) (r 2 (r 30 (c19 z) (c64 z)) (c199 z))))) (c32 z))) (c40 z)) (c161 z))) (c167 z))) (c143 z)) (c30 z))) (c354 z)) (c42 z))))
lemma c364 : Ban A (671088656,268435456) := (r 5 (c37 z) (r 6 (c57 z) (c48 z)))
lemma c365 : Ban A (1090519168,1) := (r 1 (c17 z) (r 23 (c65 z) (c6 z)))
lemma c366 : Ban A (16777360,68987912965) := (r 30 (c365 z) (r 1 (r 23 (r 26 (c35 z) (r 35 (c277 z) (c11 z))) (c68 z)) (c16 z)))
lemma c367 : Ban A (33554576,68987912969) := (r 31 (r 2 (c25 z) (r 24 (c366 z) (r 1 (r 26 (r 30 (c169 z) (c20 z)) (c34 z)) (c14 z)))) (c72 z))
lemma c368 : Ban A (33570816,14843407106312) := (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 0 (c1 z) (r 4 (r 28 (c4 z) (r 29 (r 27 (c364 z) (r 36 (c359 z) (r 5 (r 6 (c45 z) (r 7 (r 9 (r 13 (r 35 (r 1 (r 31 (c75 z) (r 2 (r 24 (c13 z) (r 26 (c108 z) (c34 z))) (c24 z))) (c8 z)) (c320 z)) (c338 z)) (c367 z)) (c54 z))) (c44 z)))) (c354 z))) (c363 z))) (c161 z))) (c167 z)) (c143 z)))
lemma c369 : Ban A (33570816,14843407106304) := (r 4 (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 28 (c4 z) (r 29 (r 27 (c364 z) (r 36 (c359 z) (r 5 (r 6 (c45 z) (r 0 (c1 z) (r 3 (r 31 (c27 z) (r 9 (r 26 (c31 z) (r 13 (r 35 (r 23 (r 2 (c21 z) (r 24 (c29 z) (r 30 (r 7 (c65 z) (c54 z)) (c20 z)))) (c10 z)) (c320 z)) (c113 z))) (c72 z))) (c368 z)))) (c44 z)))) (c354 z))) (c161 z))) (c167 z)) (c143 z))) (c363 z))
lemma c370 : Ban A (33570816,14843407106048) := (r 4 (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 28 (c4 z) (r 29 (r 27 (c364 z) (r 36 (c359 z) (r 5 (r 6 (c45 z) (r 8 (r 9 (c69 z) (r 7 (r 23 (c61 z) (r 30 (c63 z) (r 31 (c73 z) (c174 z)))) (c54 z))) (c369 z))) (c44 z)))) (c354 z))) (c161 z))) (c167 z)) (c143 z))) (c363 z))
lemma c371 : Ban A (0,35450257536) := (r 1 (r 23 (c11 z) (c66 z)) (c18 z))
lemma c372 : Ban A (536871184,301990401) := (r 31 (c73 z) (r 2 (r 3 (r 26 (c31 z) (r 5 (r 36 (c39 z) (r 35 (c277 z) (r 24 (c29 z) (r 6 (r 7 (c55 z) (r 30 (r 1 (c15 z) (r 23 (c67 z) (c259 z))) (c371 z))) (c52 z))))) (c50 z))) (c28 z)) (c26 z)))
lemma c373 : Ban A (3233808496,16777218) := (r 2 (r 3 (c23 z) (r 26 (r 21 (c0 z) (r 0 (c1 z) (r 35 (c8 z) (c214 z)))) (c34 z))) (c14 z))
lemma c374 : Ban A (1082130450,301990401) := (r 5 (r 2 (c15 z) (r 3 (r 26 (c31 z) (r 35 (r 36 (c39 z) (c277 z)) (c11 z))) (c22 z))) (c50 z))
lemma c375 : Ban A (541065232,33554944) := (r 21 (c0 z) (r 0 (c1 z) (r 28 (c4 z) (r 6 (r 7 (c55 z) (r 8 (c372 z) (r 30 (r 23 (r 1 (c374 z) (r 31 (r 5 (r 24 (r 2 (c19 z) (r 3 (c29 z) (c22 z))) (c373 z)) (c50 z)) (c72 z))) (c62 z)) (c64 z)))) (c52 z)))))
lemma c376 : Ban A (1103102056,512) := (r 21 (c0 z) (r 0 (c1 z) (r 1 (c17 z) (r 8 (c67 z) (r 31 (r 35 (c8 z) (c191 z)) (c72 z))))))
lemma c377 : Ban A (541081600,33554944) := (r 4 (c375 z) (r 21 (c0 z) (r 28 (c4 z) (r 6 (r 27 (c57 z) (r 36 (r 26 (c114 z) (r 3 (r 5 (r 24 (r 7 (c55 z) (r 0 (c1 z) (r 23 (r 30 (c376 z) (r 8 (r 31 (c73 z) (r 1 (r 2 (c13 z) (c26 z)) (c170 z))) (c64 z))) (c346 z)))) (c36 z)) (c50 z)) (c32 z))) (c42 z))) (c52 z)))))
lemma c378 : Ban A (81920,14843406974976) := (r 21 (c0 z) (r 18 (r 41 (r 19 (c150 z) (r 22 (r 0 (c1 z) (r 20 (r 15 (c332 z) (r 37 (r 17 (c132 z) (r 25 (c370 z) (r 29 (r 9 (r 13 (r 35 (r 1 (r 31 (c75 z) (r 2 (r 28 (c4 z) (r 6 (r 7 (c55 z) (r 8 (c69 z) (r 30 (c15 z) (c64 z)))) (c52 z))) (c26 z))) (c8 z)) (c320 z)) (c338 z)) (c377 z)) (c354 z)))) (c123 z))) (c165 z))) (c161 z))) (c167 z)) (c331 z)))
lemma c379 : Ban A (65536,14843406974976) := (r 14 (c378 z) (r 37 (r 17 (c132 z) (r 15 (r 33 (c124 z) (r 38 (c126 z) (c179 z))) (c119 z))) (c121 z)))
lemma c380 : Ban A (570425408,16) := (r 5 (c45 z) (r 27 (c57 z) (c38 z)))
lemma c381 : Ban A (570425352,268460160) := (r 26 (r 4 (c31 z) (r 6 (c380 z) (r 5 (r 27 (r 36 (c43 z) (c111 z)) (c54 z)) (c48 z)))) (c109 z))
lemma c382 : Ban A (2336467861504,65536) := (r 15 (c116 z) (r 33 (r 38 (c206 z) (c127 z)) (c125 z)))
lemma c383 : Ban A (100663304,2) := (r 2 (c21 z) (r 24 (c33 z) (c14 z)))
lemma c384 : Ban A (33558560,2147500496) := (r 23 (r 27 (r 36 (c43 z) (r 13 (r 35 (c103 z) (r 1 (c11 z) (r 26 (r 3 (c383 z) (r 2 (r 24 (r 30 (c19 z) (c64 z)) (c30 z)) (c24 z))) (c115 z)))) (c111 z))) (c54 z)) (c62 z))
lemma c385 : Ban A (68723671552,2147483672) := (r 21 (c0 z) (r 0 (c1 z) (r 26 (r 35 (r 1 (r 2 (r 24 (c13 z) (c30 z)) (c24 z)) (c8 z)) (c299 z)) (c32 z))))
lemma c386 : Ban A (128,7) := (r 23 (r 30 (c65 z) (c16 z)) (c6 z))
lemma c387 : Ban A (4226,67125521) := (r 24 (r 30 (c365 z) (r 23 (r 13 (r 35 (c103 z) (c11 z)) (c109 z)) (c68 z))) (c36 z))
lemma c388 : Ban A (541069824,16464) := (r 31 (c75 z) (r 21 (c0 z) (r 28 (c4 z) (r 25 (r 5 (r 8 (c69 z) (r 7 (r 0 (c1 z) (r 27 (c59 z) (r 36 (r 3 (r 2 (c21 z) (r 1 (r 26 (r 35 (r 23 (r 24 (c33 z) (r 30 (c65 z) (c20 z))) (c10 z)) (c299 z)) (c387 z)) (c386 z))) (c385 z)) (c42 z)))) (c384 z))) (c48 z)) (c52 z)))))
lemma c389 : Ban A (641728554,528) := (r 21 (c0 z) (r 0 (c1 z) (r 31 (c27 z) (r 8 (r 2 (c21 z) (r 24 (c33 z) (r 30 (r 23 (c67 z) (r 27 (r 35 (c10 z) (c196 z)) (c358 z))) (c20 z)))) (c72 z)))))
lemma c390 : Ban A (34359742464,268452353) := (r 13 (c103 z) (c301 z))
lemma c391 : Ban A (536870914,8388632) := (r 24 (r 30 (c17 z) (r 8 (r 2 (c13 z) (r 31 (c73 z) (c24 z))) (c68 z))) (c30 z))
lemma c392 : Ban A (574619682,34359755280) := (r 23 (c11 z) (r 3 (r 26 (c389 z) (r 31 (c27 z) (r 27 (r 36 (c43 z) (c115 z)) (c358 z)))) (c391 z)))
lemma c393 : Ban A (41943048,514) := (r 31 (c27 z) (r 8 (r 2 (c21 z) (r 30 (c67 z) (c16 z))) (c72 z)))
lemma c394 : Ban A (574619680,2147484184) := (r 8 (r 24 (r 27 (c362 z) (c358 z)) (c30 z)) (c72 z))
lemma c395 : Ban A (541069312,16464) := (r 21 (c0 z) (r 28 (c4 z) (r 5 (r 9 (c388 z) (r 25 (r 0 (c1 z) (r 35 (c390 z) (r 1 (c392 z) (r 23 (r 3 (c393 z) (r 31 (r 2 (c25 z) (r 7 (c386 z) (r 27 (r 8 (c73 z) (r 36 (c43 z) (c199 z))) (c54 z)))) (c394 z))) (c6 z))))) (c52 z))) (c48 z))))
lemma c396 : Ban A (2181038592,35433480192) := (r 2 (c25 z) (r 1 (r 8 (c71 z) (r 23 (c11 z) (c68 z))) (c16 z)))
lemma c397 : Ban A (33555072,34896609305) := (r 24 (r 30 (c365 z) (r 31 (c396 z) (r 2 (r 1 (c13 z) (r 8 (r 23 (c61 z) (c6 z)) (c74 z))) (c24 z)))) (c30 z))
lemma c398 : Ban A (4198400,16464) := (r 29 (c395 z) (r 7 (r 21 (c0 z) (r 0 (c1 z) (r 28 (c4 z) (r 5 (r 27 (r 36 (c43 z) (r 13 (r 35 (c103 z) (r 25 (r 9 (r 3 (r 31 (c27 z) (r 8 (r 2 (c21 z) (r 26 (r 24 (c33 z) (r 30 (c63 z) (c20 z))) (c115 z))) (c74 z))) (c397 z)) (c349 z)) (c52 z))) (c111 z))) (c58 z)) (c48 z))))) (c56 z)))
lemma c399 : Ban A (1073741956,1) := (r 1 (c15 z) (r 23 (c65 z) (c6 z)))
lemma c400 : Ban A (536871552,16777225) := (r 31 (c75 z) (r 2 (r 30 (c399 z) (r 1 (r 4 (r 8 (c69 z) (r 23 (r 25 (r 26 (c200 z) (c34 z)) (c28 z)) (c68 z))) (c30 z)) (c18 z))) (c24 z)))
lemma c401 : Ban A (4198400,16448) := (r 4 (r 21 (c0 z) (r 28 (c4 z) (r 5 (r 36 (c39 z) (r 26 (r 24 (c35 z) (r 0 (c1 z) (r 27 (c37 z) (r 7 (r 3 (c31 z) (r 29 (r 9 (c400 z) (r 25 (r 8 (r 23 (c61 z) (r 30 (c63 z) (r 31 (c73 z) (c174 z)))) (c367 z)) (c52 z))) (c58 z))) (c54 z))))) (c115 z))) (c48 z)))) (c398 z))
lemma c402 : Ban A (4194368,37580964360) := (r 2 (r 25 (r 29 (r 4 (r 8 (r 7 (c55 z) (r 24 (r 5 (c45 z) (r 27 (c57 z) (r 36 (r 21 (c0 z) (c242 z)) (c44 z)))) (c371 z))) (c72 z)) (c380 z)) (c76 z)) (c28 z)) (c24 z))
lemma c403 : Ban A (2147483648,35701915776) := (r 23 (r 1 (c11 z) (r 2 (r 25 (c25 z) (r 8 (r 29 (c73 z) (r 27 (c343 z) (c60 z))) (c64 z))) (c16 z))) (c66 z))
lemma c404 : Ban A (2181038144,1484784136) := (r 2 (c25 z) (r 5 (c45 z) (c202 z)))
lemma c405 : Ban A (4194368,35433480712) := (r 21 (c0 z) (r 0 (c1 z) (r 31 (r 28 (c4 z) (r 7 (r 29 (c55 z) (r 8 (r 23 (c61 z) (r 1 (r 27 (c53 z) (r 25 (c404 z) (r 2 (r 24 (c13 z) (r 4 (r 5 (r 26 (c240 z) (c34 z)) (c50 z)) (c30 z))) (c22 z)))) (c6 z))) (c70 z))) (c403 z))) (c402 z))))
lemma c406 : Ban A (1077936128,33554440) := (r 2 (r 24 (c19 z) (r 4 (r 21 (c0 z) (r 0 (c1 z) (r 7 (c399 z) (r 28 (c4 z) (r 5 (r 27 (c37 z) (r 29 (r 31 (r 9 (c75 z) (c375 z)) (c28 z)) (c60 z))) (c50 z)))))) (c30 z))) (c22 z))
lemma c407 : Ban A (1107296260,513) := (r 31 (c25 z) (r 8 (r 1 (c15 z) (r 23 (c67 z) (c6 z))) (c72 z)))
lemma c408 : Ban A (1082130496,268436012) := (r 7 (c65 z) (r 8 (c67 z) (r 27 (r 29 (r 4 (c364 z) (r 25 (c380 z) (c22 z))) (c70 z)) (c186 z))))
lemma c409 : Ban A (4194368,34359738888) := (r 21 (c0 z) (r 0 (c1 z) (r 30 (r 25 (r 5 (c45 z) (r 2 (c407 z) (r 28 (c4 z) (r 23 (c408 z) (r 1 (r 24 (c17 z) (r 4 (r 26 (r 31 (c169 z) (c24 z)) (c34 z)) (c30 z))) (c6 z)))))) (c406 z)) (c405 z))))
lemma c410 : Ban A (37748808,512) := (r 5 (c45 z) (r 31 (c27 z) (r 29 (r 27 (c57 z) (r 4 (r 8 (r 36 (c357 z) (c44 z)) (c72 z)) (c380 z))) (c76 z))))
lemma c411 : Ban A (56,16384) := (r 26 (c31 z) (r 36 (c39 z) (c115 z)))
lemma c412 : Ban A (4,8388737) := (r 1 (r 30 (c15 z) (c66 z)) (c6 z))
lemma c413 : Ban A (72,36540776977) := (r 8 (r 2 (r 29 (r 7 (c55 z) (r 23 (r 30 (c67 z) (r 24 (r 1 (c11 z) (r 26 (c33 z) (c170 z))) (c371 z))) (c412 z))) (c76 z)) (c26 z)) (c72 z))
lemma c414 : Ban A (12582976,34359738884) := (r 3 (r 25 (c410 z) (r 21 (c0 z) (r 28 (c4 z) (r 5 (r 1 (c11 z) (r 24 (r 30 (r 8 (c67 z) (r 31 (c191 z) (c72 z))) (c16 z)) (c14 z))) (c50 z))))) (c409 z))
lemma c415 : Ban A (2147483648,310378624) := (r 8 (r 29 (c73 z) (r 27 (c343 z) (c60 z))) (c62 z))
lemma c416 : Ban A (4198400,16896) := (r 6 (r 21 (c0 z) (r 28 (c4 z) (r 0 (c1 z) (r 35 (c390 z) (r 3 (r 25 (c410 z) (r 5 (r 4 (c411 z) (r 31 (r 2 (c23 z) (r 23 (c414 z) (r 7 (r 29 (c55 z) (r 8 (r 24 (c218 z) (c333 z)) (c70 z))) (c415 z)))) (c413 z))) (c50 z))) (c409 z)))))) (c401 z))
lemma c417 : Ban A (16777792,8388609) := (r 1 (r 2 (c13 z) (r 30 (c17 z) (r 8 (r 31 (c71 z) (r 3 (r 4 (c29 z) (r 25 (r 5 (c45 z) (r 7 (r 27 (c53 z) (c38 z)) (c66 z))) (c26 z))) (c24 z))) (c68 z)))) (c6 z))
lemma c418 : Ban A (1073742016,2147483648) := (r 8 (c63 z) (r 29 (c55 z) (c74 z)))
lemma c419 : Ban A (134217752,16384) := (r 26 (c31 z) (r 36 (c41 z) (c115 z)))
lemma c420 : Ban A (1111491144,8404992) := (r 31 (c27 z) (r 7 (c418 z) (r 8 (r 29 (c69 z) (r 27 (r 4 (c419 z) (r 21 (c0 z) (r 0 (c1 z) (r 1 (r 24 (c17 z) (r 26 (r 5 (c45 z) (r 36 (r 35 (c10 z) (c299 z)) (c40 z))) (c36 z))) (c6 z))))) (c60 z))) (c62 z))))
lemma c421 : Ban A (4194888,8404996) := (r 21 (c0 z) (r 0 (c1 z) (r 24 (c417 z) (r 30 (r 25 (c420 z) (r 28 (c4 z) (r 5 (r 4 (c411 z) (r 26 (r 31 (r 29 (c75 z) (r 27 (c350 z) (r 36 (r 35 (c10 z) (c299 z)) (c42 z)))) (c26 z)) (c36 z))) (c50 z)))) (c20 z)))))
lemma c422 : Ban A (4194888,8404992) := (r 2 (r 25 (c21 z) (r 21 (c0 z) (r 28 (c4 z) (r 5 (r 4 (c411 z) (r 0 (c1 z) (r 24 (c417 z) (r 26 (r 1 (r 30 (c15 z) (r 8 (r 29 (c69 z) (r 27 (c350 z) (r 36 (r 35 (c10 z) (c299 z)) (c42 z)))) (c68 z))) (c6 z)) (c36 z))))) (c50 z))))) (c421 z))
lemma c423 : Ban A (4194816,41943048) := (r 31 (r 8 (c71 z) (r 30 (c406 z) (c68 z))) (c28 z))
lemma c424 : Ban A (4194880,8404992) := (r 3 (c422 z) (r 25 (r 5 (c45 z) (r 21 (c0 z) (r 0 (c1 z) (r 24 (c417 z) (r 26 (r 35 (c10 z) (r 36 (c299 z) (r 27 (r 7 (c53 z) (r 2 (c412 z) (r 8 (r 31 (c71 z) (c24 z)) (c62 z)))) (c44 z)))) (c34 z)))))) (c423 z)))
lemma c425 : Ban A (142611024,16384) := (r 36 (c41 z) (r 13 (r 35 (c103 z) (r 26 (r 24 (c35 z) (r 7 (c53 z) (r 30 (r 8 (c67 z) (r 29 (c57 z) (r 31 (c173 z) (c74 z)))) (c371 z)))) (c115 z))) (c111 z)))
lemma c426 : Ban A (64,2298478600) := (r 25 (r 5 (c45 z) (r 26 (r 36 (r 13 (c112 z) (r 14 (c114 z) (c176 z))) (c44 z)) (c34 z))) (c28 z))
lemma c427 : Ban A (1077940240,16793600) := (r 6 (r 9 (r 23 (r 27 (c425 z) (r 7 (c65 z) (r 29 (r 31 (c75 z) (r 3 (r 26 (c31 z) (r 13 (r 35 (c103 z) (r 1 (c11 z) (r 2 (r 5 (c411 z) (r 21 (c0 z) (r 28 (c4 z) (r 25 (c21 z) (c50 z))))) (c14 z)))) (c109 z))) (c426 z))) (c60 z)))) (c424 z)) (c416 z)) (c401 z))
lemma c428 : Ban A (1077940240,16384) := (r 9 (r 6 (r 23 (r 7 (c65 z) (r 27 (c425 z) (r 29 (r 24 (r 2 (c19 z) (r 3 (c29 z) (r 31 (c75 z) (c24 z)))) (c427 z)) (c60 z)))) (c424 z)) (c401 z)) (c416 z))
lemma c429 : Ban A (512,1207959680) := (r 8 (r 29 (c69 z) (c60 z)) (c64 z))
lemma c430 : Ban A (2147488272,1409302528) := (r 13 (r 35 (c103 z) (r 36 (r 5 (c39 z) (r 25 (c396 z) (c50 z))) (c115 z))) (c109 z))
lemma c431 : Ban A (4198416,16384) := (r 30 (c428 z) (r 9 (r 6 (r 23 (r 27 (c425 z) (r 7 (r 8 (c61 z) (r 29 (c55 z) (r 31 (r 21 (c0 z) (r 28 (c4 z) (r 26 (r 24 (c35 z) (r 1 (r 35 (r 13 (c103 z) (r 2 (r 25 (c25 z) (r 5 (r 36 (c39 z) (c111 z)) (c50 z))) (c20 z))) (c11 z)) (c18 z))) (c430 z)))) (c74 z)))) (c429 z))) (c424 z)) (c401 z)) (c416 z)))
lemma c432 : Ban A (2147483648,1090519056) := (r 2 (r 3 (c23 z) (c30 z)) (c20 z))
lemma c433 : Ban A (70887932420,16) := (r 21 (c0 z) (r 0 (c1 z) (r 1 (c13 z) (r 3 (c23 z) (r 26 (r 35 (c8 z) (c299 z)) (c32 z))))))
lemma c434 : Ban A (2151682048,1073758208) := (r 4 (c431 z) (r 6 (r 9 (r 8 (c71 z) (r 7 (r 27 (c53 z) (r 36 (r 24 (r 2 (c433 z) (r 5 (r 25 (c45 z) (r 3 (r 26 (c33 z) (r 1 (r 21 (c0 z) (r 0 (c1 z) (c387 z))) (c16 z))) (c22 z))) (c38 z))) (c432 z)) (c42 z))) (c64 z))) (c416 z)) (c401 z)))
lemma c435 : Ban A (25169920,3221241860) := (r 3 (r 26 (c33 z) (r 13 (r 1 (r 35 (c103 z) (c11 z)) (c16 z)) (c109 z))) (c24 z))
lemma c436 : Ban A (4,3288334354) := (r 3 (r 25 (c21 z) (c170 z)) (c32 z))
lemma c437 : Ban A (20975616,1073758208) := (r 4 (c431 z) (r 9 (r 6 (r 21 (c0 z) (r 0 (c1 z) (r 23 (r 31 (c434 z) (r 2 (r 1 (c13 z) (r 26 (r 35 (c8 z) (r 36 (c299 z) (r 5 (r 3 (c33 z) (r 25 (c45 z) (c28 z))) (c40 z)))) (c436 z))) (c435 z))) (c417 z)))) (c401 z)) (c416 z)))
lemma c438 : Ban A (4198400,1073758208) := (r 9 (r 24 (c437 z) (r 2 (r 4 (c431 z) (r 3 (r 25 (c21 z) (r 21 (c0 z) (r 28 (c4 z) (r 5 (r 1 (r 6 (r 23 (r 35 (r 13 (c103 z) (r 36 (r 27 (c43 z) (r 7 (r 8 (c61 z) (r 29 (c55 z) (r 31 (c434 z) (c74 z)))) (c429 z))) (c111 z))) (c11 z)) (c424 z)) (c401 z)) (c18 z)) (c50 z))))) (c30 z))) (c20 z))) (c416 z))
lemma c439 : Ban A (1077936704,2147483920) := (r 21 (c0 z) (r 0 (c1 z) (r 29 (r 25 (c380 z) (r 2 (r 1 (c15 z) (r 24 (c19 z) (r 26 (r 27 (c57 z) (r 36 (r 35 (c8 z) (c299 z)) (c42 z))) (c36 z)))) (c26 z))) (c74 z))))
lemma c440 : Ban A (0,14843406974976) := (r 16 (c379 z) (r 17 (r 18 (r 34 (c140 z) (r 12 (r 21 (c0 z) (r 20 (r 41 (r 19 (c150 z) (r 22 (r 37 (r 14 (c382 z) (r 6 (r 9 (r 23 (r 30 (r 7 (c65 z) (r 4 (c431 z) (r 8 (c67 z) (r 31 (r 27 (c173 z) (r 29 (c75 z) (c60 z))) (c439 z))))) (c438 z)) (c424 z)) (c416 z)) (c401 z))) (c137 z)) (c161 z))) (c167 z)) (c165 z))) (c100 z))) (c331 z)) (c135 z)))
lemma c441 : Ban A (3229614656,0) := (r 7 (c65 z) (r 27 (c173 z) (r 29 (c75 z) (c60 z))))
lemma c442 : Ban A (17184080384,1133871366144) := (r 21 (c0 z) (r 13 (c320 z) (c336 z)))
lemma c443 : Ban A (20405305856,1099511627776) := (r 21 (c0 z) (r 0 (c1 z) (r 35 (r 23 (r 6 (c441 z) (r 7 (c65 z) (r 29 (c75 z) (c56 z)))) (c10 z)) (c442 z))))
lemma c444 : Ban A (3229630464,268436032) := (r 25 (r 2 (c25 z) (r 3 (c27 z) (r 7 (c65 z) (r 27 (r 8 (c67 z) (r 29 (r 4 (c364 z) (r 36 (c345 z) (c199 z))) (c70 z))) (c54 z))))) (c52 z))
lemma c445 : Ban A (3221241856,268436033) := (r 23 (c444 z) (r 1 (r 25 (r 3 (c27 z) (r 24 (c17 z) (r 4 (r 26 (c169 z) (c34 z)) (c30 z)))) (c52 z)) (c6 z)))
lemma c446 : Ban A (3233824768,512) := (r 21 (c0 z) (r 0 (c1 z) (r 8 (c67 z) (r 29 (r 25 (r 2 (c407 z) (r 3 (c27 z) (r 28 (c4 z) (r 6 (r 5 (c45 z) (r 7 (c65 z) (r 27 (c57 z) (c186 z)))) (c444 z))))) (c377 z)) (c70 z)))))
lemma c447 : Ban A (20405305344,1099511627776) := (r 9 (c443 z) (r 21 (c0 z) (r 0 (c1 z) (r 28 (c4 z) (r 6 (r 23 (c446 z) (r 35 (c10 z) (r 3 (r 25 (c410 z) (r 7 (r 8 (c63 z) (r 29 (c55 z) (c70 z))) (c415 z))) (c409 z)))) (c445 z))))))
lemma c448 : Ban A (2168471560,512) := (r 25 (c27 z) (r 21 (c0 z) (r 28 (c4 z) (r 5 (r 26 (c33 z) (r 4 (c29 z) (r 36 (r 27 (c43 z) (r 29 (c377 z) (r 7 (r 8 (r 0 (c1 z) (r 6 (r 35 (r 23 (c61 z) (c10 z)) (c218 z)) (c52 z))) (c70 z)) (c60 z)))) (c360 z)))) (c50 z)))))
lemma c449 : Ban A (51539611648,5635265601537) := (r 11 (c93 z) (r 32 (c105 z) (c275 z)))
lemma c450 : Ban A (2147483656,14293651161088) := (r 2 (c23 z) (r 39 (r 21 (c0 z) (r 41 (r 18 (c152 z) (r 17 (r 37 (c138 z) (r 14 (r 19 (c154 z) (r 22 (r 34 (r 30 (c447 z) (r 24 (r 9 (r 26 (c33 z) (r 4 (c29 z) (r 36 (r 13 (c110 z) (r 16 (c134 z) (r 28 (c4 z) (r 0 (c1 z) (r 35 (r 12 (c449 z) (r 11 (r 20 (r 32 (c266 z) (c102 z)) (c165 z)) (c96 z))) (c336 z)))))) (c360 z)))) (c448 z)) (c20 z))) (c147 z)) (c161 z))) (c121 z))) (c143 z))) (c167 z))) (c440 z)))
lemma c451 : Ban A (512,14293651169280) := (r 39 (r 21 (c0 z) (r 41 (r 18 (c152 z) (r 17 (r 16 (c134 z) (r 19 (c154 z) (r 22 (r 28 (c4 z) (r 0 (c1 z) (r 34 (r 35 (r 37 (c138 z) (r 12 (c449 z) (r 11 (r 14 (r 20 (r 32 (c266 z) (c102 z)) (c165 z)) (c121 z)) (c96 z)))) (c336 z)) (c147 z)))) (c161 z)))) (c143 z))) (c167 z))) (c440 z))
lemma c452 : Ban A (33554624,68719476736) := (r 5 (c45 z) (r 27 (c53 z) (c44 z)))
lemma c453 : Ban A (2147484160,14293651161088) := (r 3 (c450 z) (r 13 (r 39 (r 21 (c0 z) (r 41 (r 18 (c152 z) (r 17 (r 37 (c138 z) (r 14 (r 26 (c108 z) (r 4 (r 36 (c110 z) (r 19 (c154 z) (r 22 (r 0 (c1 z) (r 35 (r 1 (r 24 (r 2 (c13 z) (r 25 (r 8 (c71 z) (r 34 (r 30 (c443 z) (r 7 (r 6 (c452 z) (r 28 (c4 z) (r 5 (r 29 (c75 z) (r 27 (c37 z) (c58 z))) (c48 z)))) (c64 z))) (c147 z))) (c22 z))) (c34 z)) (c8 z)) (c320 z))) (c161 z)))) (c32 z))) (c121 z))) (c143 z))) (c167 z))) (c440 z)) (c451 z)))
lemma c454 : Ban A (36540776448,70061654529) := (r 2 (c25 z) (r 24 (r 26 (r 4 (c35 z) (r 27 (r 29 (r 7 (c59 z) (r 22 (r 5 (r 3 (c27 z) (r 8 (c362 z) (c64 z))) (c40 z)) (c3 z))) (c349 z)) (c42 z))) (c277 z)) (c20 z)))
lemma c455 : Ban A (70875365376,268435976) := (r 27 (c345 z) (r 26 (c114 z) (r 4 (r 5 (c39 z) (r 25 (r 29 (c355 z) (r 7 (r 8 (c61 z) (c70 z)) (c60 z))) (c50 z))) (c32 z))))
lemma c456 : Ban A (36511432704,1073742344) := (r 21 (c0 z) (r 0 (c1 z) (r 1 (r 23 (r 28 (c4 z) (r 36 (c455 z) (r 25 (c454 z) (r 2 (r 24 (c13 z) (r 4 (r 5 (r 27 (c37 z) (r 29 (c377 z) (r 7 (r 8 (c61 z) (c70 z)) (c60 z)))) (c50 z)) (c30 z))) (c22 z))))) (c10 z)) (c8 z))))
lemma c457 : Ban A (2147483648,14293651161088) := (r 39 (r 21 (c0 z) (r 41 (r 18 (c152 z) (r 17 (r 37 (c138 z) (r 14 (r 19 (c154 z) (r 22 (r 34 (r 30 (c447 z) (r 3 (c450 z) (r 9 (c453 z) (r 35 (c456 z) (r 6 (c405 z) (r 28 (c4 z) (r 25 (r 7 (r 2 (c25 z) (r 0 (c1 z) (r 1 (r 23 (c11 z) (r 8 (r 29 (c73 z) (r 27 (r 36 (c345 z) (c349 z)) (c58 z))) (c68 z))) (c386 z)))) (c403 z)) (c52 z)))))))) (c147 z)) (c161 z))) (c121 z))) (c143 z))) (c167 z))) (c440 z))
lemma c458 : Ban A (138428416,106300441088) := (r 29 (r 7 (c59 z) (r 23 (r 1 (c11 z) (r 2 (r 21 (c0 z) (r 28 (c4 z) (r 4 (c364 z) (r 5 (r 25 (r 3 (c21 z) (c394 z)) (c377 z)) (c40 z))))) (c16 z))) (c66 z))) (c76 z))
lemma c459 : Ban A (4210688,106300441088) := (r 27 (c458 z) (r 5 (r 29 (r 25 (r 6 (c45 z) (r 7 (r 8 (r 23 (c61 z) (c174 z)) (c72 z)) (c54 z))) (c377 z)) (c76 z)) (c44 z)))
lemma c460 : Ban A (17184079872,1204738326528) := (r 21 (c0 z) (r 0 (c1 z) (r 9 (c442 z) (r 8 (r 30 (r 23 (c67 z) (r 1 (r 29 (r 25 (r 2 (c407 z) (r 3 (r 6 (c410 z) (r 28 (c4 z) (r 5 (r 7 (c63 z) (r 27 (c196 z) (c54 z))) (c48 z)))) (c24 z))) (c377 z)) (c76 z)) (c6 z))) (c459 z)) (c72 z)))))
lemma c461 : Ban A (239075330,2147484160) := (r 29 (r 21 (c0 z) (r 28 (c4 z) (r 4 (c364 z) (r 6 (c380 z) (r 5 (r 3 (c389 z) (c394 z)) (c48 z)))))) (c76 z))
lemma c462 : Ban A (34363949056,70866960896) := (r 29 (r 25 (r 21 (c0 z) (r 0 (c1 z) (r 1 (r 28 (c4 z) (r 26 (r 27 (c461 z) (r 5 (r 6 (c45 z) (r 7 (r 8 (r 23 (c61 z) (c10 z)) (c72 z)) (c54 z))) (c44 z))) (c277 z))) (c8 z)))) (c377 z)) (c76 z))
lemma c463 : Ban A (2,2214592520) := (r 2 (r 24 (c13 z) (c34 z)) (c24 z))
lemma c464 : Ban A (41943080,150994944) := (r 2 (c21 z) (r 6 (c45 z) (r 7 (r 30 (c65 z) (c20 z)) (c54 z))))
lemma c465 : Ban A (12583426,71068286976) := (r 3 (r 4 (r 24 (c29 z) (r 5 (r 25 (c464 z) (r 2 (r 30 (c15 z) (r 7 (r 8 (c61 z) (r 21 (c0 z) (r 28 (c4 z) (r 6 (r 29 (c55 z) (c74 z)) (c52 z))))) (c429 z))) (c26 z))) (c44 z))) (c42 z)) (c463 z))
lemma c466 : Ban A (0,14362370637824) := (r 21 (c0 z) (r 39 (r 41 (r 19 (c154 z) (r 22 (r 0 (c1 z) (r 31 (c457 z) (r 18 (c152 z) (r 17 (r 37 (c138 z) (r 14 (r 34 (r 35 (r 1 (r 9 (r 13 (r 26 (c108 z) (r 3 (r 4 (r 23 (r 27 (r 5 (c37 z) (r 28 (c4 z) (r 6 (r 7 (c53 z) (r 29 (c364 z) (r 25 (c352 z) (c50 z)))) (c48 z)))) (c465 z)) (c10 z)) (c360 z)) (c463 z))) (c451 z)) (c462 z)) (c8 z)) (c460 z)) (c147 z)) (c121 z))) (c143 z))))) (c161 z))) (c167 z)) (c440 z)))
lemma c467 : Ban A (0,14293651161088) := (r 39 (r 21 (c0 z) (r 41 (r 18 (c152 z) (r 17 (r 37 (c138 z) (r 14 (r 36 (r 13 (c110 z) (r 9 (c451 z) (r 31 (c457 z) (r 29 (r 19 (c154 z) (r 22 (r 25 (r 8 (r 26 (c114 z) (r 3 (r 4 (c357 z) (r 27 (r 5 (c43 z) (r 6 (c380 z) (r 28 (c4 z) (c48 z)))) (c358 z))) (c356 z))) (c72 z)) (c377 z)) (c161 z))) (c76 z))))) (c466 z)) (c121 z))) (c143 z))) (c167 z))) (c440 z))
lemma c468 : Ban A (524288,13194139533312) := (r 21 (c0 z) (r 41 (r 18 (c150 z) (r 20 (r 22 (c156 z) (r 39 (c154 z) (c184 z))) (c165 z))) (c167 z)))
lemma c469 : Ban A (8,68786585616) := (r 5 (r 13 (r 14 (r 24 (r 27 (c175 z) (c42 z)) (c36 z)) (c115 z)) (c113 z)) (c40 z))
lemma c470 : Ban A (171966472,512) := (r 21 (c0 z) (r 28 (c4 z) (r 31 (c27 z) (r 29 (r 4 (c364 z) (r 6 (c380 z) (r 5 (r 36 (c43 z) (r 26 (r 1 (c389 z) (c383 z)) (c469 z))) (c48 z)))) (c76 z)))))
lemma c471 : Ban A (3315720011776,4535485464576) := (r 15 (r 16 (c207 z) (r 17 (c144 z) (c133 z))) (c123 z))
lemma c472 : Ban A (3865475825664,4398046511104) := (r 37 (r 15 (c116 z) (r 16 (c136 z) (r 33 (r 38 (c233 z) (c127 z)) (c125 z)))) (c471 z))
lemma c473 : Ban A (34359754752,13194139803648) := (r 21 (c0 z) (r 19 (c468 z) (r 22 (r 0 (c1 z) (r 39 (r 40 (r 41 (r 20 (r 34 (c472 z) (r 11 (r 10 (c87 z) (r 17 (r 16 (c134 z) (r 28 (c4 z) (r 12 (r 32 (c105 z) (r 33 (c91 z) (r 37 (c138 z) (c296 z)))) (c100 z)))) (c141 z))) (c98 z))) (c165 z)) (c167 z)) (c467 z)) (c331 z))) (c161 z))))
lemma c474 : Ban A (34426863616,13194139533312) := (r 21 (c0 z) (r 19 (c468 z) (r 22 (r 0 (c1 z) (r 13 (c108 z) (r 18 (r 36 (c114 z) (r 40 (r 34 (c146 z) (r 11 (r 10 (c87 z) (r 17 (c142 z) (r 28 (c4 z) (r 12 (r 32 (c105 z) (r 33 (c91 z) (r 41 (r 39 (c152 z) (c274 z)) (c167 z)))) (c100 z))))) (c98 z))) (c466 z))) (c473 z)))) (c161 z))))
lemma c475 : Ban A (1099511627776,8796093026304) := (r 11 (r 10 (c87 z) (r 34 (r 17 (c144 z) (r 18 (c146 z) (r 33 (c91 z) (c181 z)))) (c100 z))) (c96 z))
lemma c476 : Ban A (4198400,16384) := (r 6 (r 9 (r 23 (r 30 (r 31 (c441 z) (r 4 (c431 z) (r 8 (c67 z) (c439 z)))) (c438 z)) (c424 z)) (c416 z)) (c401 z))
lemma c477 : Ban A (17179869184,13194139533312) := (r 40 (r 18 (c146 z) (r 19 (c468 z) (r 39 (r 22 (r 21 (c0 z) (r 41 (r 20 (r 14 (c472 z) (r 12 (c476 z) (c475 z))) (c165 z)) (c167 z))) (c161 z)) (c149 z)))) (c467 z))
lemma c478 : Ban A (67108864,13198434500608) := (r 19 (c468 z) (r 22 (r 40 (r 12 (r 14 (r 13 (c108 z) (r 35 (c474 z) (c107 z))) (c476 z)) (c475 z)) (c467 z)) (c161 z)))
lemma c479 : Ban A (0,13748190314512) := (r 19 (c468 z) (r 22 (r 40 (r 12 (r 14 (r 26 (c478 z) (r 3 (r 36 (r 13 (c110 z) (r 21 (c0 z) (r 0 (c1 z) (r 34 (c477 z) (r 11 (r 10 (c87 z) (r 18 (r 17 (c142 z) (r 28 (c4 z) (r 33 (c91 z) (r 35 (c274 z) (c107 z))))) (c331 z))) (c98 z)))))) (c469 z)) (c32 z))) (c476 z)) (c475 z)) (c440 z)) (c161 z)))
lemma c480 : Ban A (0,13746042830864) := (r 32 (r 19 (c468 z) (r 22 (r 40 (r 12 (r 14 (r 18 (r 17 (c142 z) (r 16 (r 21 (c0 z) (r 20 (r 41 (r 15 (c332 z) (r 34 (c477 z) (r 11 (r 33 (c91 z) (r 38 (r 9 (c81 z) (r 29 (r 25 (r 6 (c380 z) (r 28 (c4 z) (r 5 (r 3 (r 27 (c470 z) (c358 z)) (c394 z)) (c48 z)))) (c377 z)) (c76 z))) (c129 z))) (c98 z)))) (c167 z)) (c165 z))) (c135 z))) (c331 z)) (c476 z)) (c475 z)) (c440 z)) (c161 z))) (c479 z))
lemma c481 : Ban A (279177072640,67108872) := (r 4 (r 13 (c101 z) (r 36 (r 5 (c39 z) (r 9 (c81 z) (r 35 (c105 z) (r 6 (c409 z) (r 21 (c0 z) (r 28 (c4 z) (c48 z))))))) (c113 z))) (c32 z))
lemma c482 : Ban A (274882105344,2214593544) := (r 32 (c481 z) (r 9 (r 21 (c0 z) (r 0 (c1 z) (r 1 (c463 z) (r 35 (c8 z) (r 13 (r 4 (r 14 (c320 z) (c431 z)) (c32 z)) (c107 z)))))) (c78 z)))
lemma c483 : Ban A (274877906944,13196287016968) := (r 2 (r 21 (c0 z) (r 19 (c468 z) (r 22 (r 0 (c1 z) (r 34 (c477 z) (r 11 (r 40 (r 10 (c87 z) (r 12 (r 26 (r 32 (r 9 (c81 z) (r 25 (r 30 (c407 z) (r 14 (r 36 (c114 z) (r 35 (c474 z) (c459 z))) (c476 z))) (c28 z))) (c478 z)) (c482 z)) (c475 z))) (c467 z)) (c98 z)))) (c161 z)))) (c24 z))
lemma c484 : Ban A (279177072664,2147483648) := (r 9 (c81 z) (r 8 (r 13 (c101 z) (r 26 (c31 z) (r 36 (r 5 (c39 z) (r 21 (c0 z) (r 28 (c4 z) (r 25 (r 29 (c357 z) (c76 z)) (c50 z))))) (c113 z)))) (c72 z)))
lemma c485 : Ban A (4211200,38654705664) := (r 13 (r 21 (c0 z) (c320 z)) (c107 z))
lemma c486 : Ban A (4198400,4960687358976) := (r 21 (c0 z) (r 0 (c1 z) (r 9 (r 14 (r 35 (r 13 (c103 z) (r 28 (c4 z) (c274 z))) (c485 z)) (c476 z)) (c78 z))))
lemma c487 : Ban A (8,13746042830848) := (r 18 (r 40 (r 17 (c142 z) (r 34 (c477 z) (r 11 (r 10 (c87 z) (r 33 (c91 z) (r 12 (r 19 (c468 z) (r 22 (r 32 (r 4 (r 14 (r 16 (r 21 (c0 z) (r 20 (r 41 (r 15 (c332 z) (r 38 (c484 z) (c129 z))) (c167 z)) (c165 z))) (c135 z)) (c431 z)) (c480 z)) (c486 z)) (c161 z))) (c475 z)))) (c98 z)))) (c440 z)) (c331 z))
lemma c488 : Ban A (8,13743895347200) := (r 31 (r 25 (c27 z) (r 21 (c0 z) (r 19 (c468 z) (r 22 (r 28 (c4 z) (r 18 (r 40 (r 17 (c142 z) (r 34 (c477 z) (r 11 (r 10 (c87 z) (r 33 (c91 z) (r 12 (r 32 (r 14 (r 16 (r 20 (r 41 (r 15 (c332 z) (r 38 (r 9 (c81 z) (r 6 (r 2 (c23 z) (r 35 (c105 z) (r 23 (c414 z) (r 7 (r 24 (c448 z) (r 30 (r 8 (c63 z) (r 29 (c377 z) (c70 z))) (c20 z))) (c415 z))))) (c52 z))) (c129 z))) (c167 z)) (c165 z)) (c135 z)) (c476 z)) (c486 z)) (c475 z)))) (c98 z)))) (c440 z)) (c331 z))) (c161 z))))) (c487 z))
lemma c489 : Ban A (0,13743895347200) := (r 3 (c488 z) (r 18 (r 40 (r 17 (c142 z) (r 34 (c477 z) (r 11 (r 10 (c87 z) (r 33 (c91 z) (r 12 (r 19 (c468 z) (r 22 (r 32 (r 14 (r 16 (r 21 (c0 z) (r 20 (r 41 (r 15 (c332 z) (r 38 (r 9 (c81 z) (r 35 (c105 z) (r 6 (c409 z) (r 28 (c4 z) (r 25 (r 31 (r 0 (c1 z) (r 30 (c445 z) (r 7 (r 2 (c25 z) (r 1 (r 23 (c11 z) (r 8 (r 29 (c73 z) (r 27 (r 36 (c345 z) (c349 z)) (c58 z))) (c68 z))) (c386 z))) (c403 z)))) (c483 z)) (c52 z)))))) (c129 z))) (c167 z)) (c165 z))) (c135 z)) (c476 z)) (c486 z)) (c161 z))) (c475 z)))) (c98 z)))) (c440 z)) (c331 z)))
lemma c490 : Ban A (0,13228499272200) := (r 19 (c468 z) (r 22 (r 6 (c409 z) (r 21 (c0 z) (r 28 (c4 z) (r 25 (r 34 (c477 z) (r 11 (r 40 (r 10 (c87 z) (r 38 (r 31 (r 2 (c25 z) (r 0 (c1 z) (r 12 (r 14 (r 30 (c445 z) (r 1 (r 23 (c11 z) (r 8 (r 29 (c73 z) (r 27 (r 36 (c345 z) (c349 z)) (c58 z))) (c68 z))) (c16 z))) (c416 z)) (c475 z)))) (c483 z)) (c80 z))) (c467 z)) (c98 z))) (c52 z))))) (c161 z)))
lemma c491 : Ban A (2151694344,512) := (r 24 (c448 z) (r 25 (c27 z) (r 29 (c377 z) (r 7 (c333 z) (r 21 (c0 z) (r 28 (c4 z) (r 23 (r 2 (c23 z) (r 30 (c446 z) (c20 z))) (c415 z))))))))
lemma c492 : Ban A (4294967296,13194139533312) := (r 39 (r 21 (c0 z) (r 41 (r 18 (c152 z) (r 34 (c477 z) (r 17 (r 16 (c134 z) (r 11 (r 40 (r 33 (c91 z) (r 38 (r 9 (c81 z) (r 12 (r 35 (c105 z) (r 3 (r 19 (c468 z) (r 22 (r 14 (r 31 (c491 z) (r 29 (r 25 (r 6 (c410 z) (r 27 (c470 z) (r 7 (r 8 (r 23 (c61 z) (r 30 (c63 z) (c174 z))) (c72 z)) (c54 z)))) (c377 z)) (c76 z))) (c476 z)) (c161 z))) (c490 z))) (c475 z))) (c131 z))) (c467 z)) (c98 z))) (c141 z)))) (c167 z))) (c489 z))
lemma c493 : Ban A (0,13194139533312) := (r 21 (c0 z) (r 19 (c468 z) (r 22 (r 0 (c1 z) (r 34 (c477 z) (r 11 (r 40 (r 10 (c87 z) (r 12 (r 32 (c492 z) (r 9 (r 14 (r 35 (r 13 (c103 z) (r 39 (r 41 (r 18 (c152 z) (r 17 (r 16 (c134 z) (r 28 (c4 z) (r 33 (c91 z) (r 37 (c138 z) (c296 z))))) (c141 z))) (c167 z)) (c489 z))) (c485 z)) (c476 z)) (c78 z))) (c475 z))) (c467 z)) (c98 z)))) (c161 z))))
lemma c494 : Ban A (713031688,272629760) := (r 0 (r 1 (c5 z) (r 26 (c383 z) (r 4 (c364 z) (r 36 (r 5 (c43 z) (r 6 (c57 z) (c48 z))) (c469 z))))) (c3 z))
lemma c495 : Ban A (16384,16777264) := (r 26 (r 36 (c114 z) (c40 z)) (c36 z))
lemma c496 : Ban A (35064398344,4194304) := (r 21 (c0 z) (r 7 (c59 z) (r 8 (c69 z) (r 23 (r 28 (r 0 (c2 z) (r 1 (r 13 (c278 z) (r 30 (r 24 (c17 z) (r 5 (c49 z) (r 4 (r 26 (c31 z) (r 36 (c41 z) (c113 z))) (c495 z)))) (c64 z))) (c8 z))) (c494 z)) (c62 z)))))
lemma c497 : Ban A (35735470080,134217728) := (r 6 (c51 z) (r 7 (r 21 (c0 z) (r 0 (c2 z) (r 23 (c65 z) (c10 z)))) (c54 z)))
lemma c498 : Ban A (4672924434944,1099511627776) := (r 10 (c79 z) (r 33 (r 16 (c130 z) (r 37 (c120 z) (r 17 (r 39 (c178 z) (c137 z)) (c133 z)))) (c90 z)))
lemma c499 : Ban A (34359763456,8796093022208) := (r 32 (c106 z) (r 12 (c103 z) (r 40 (c475 z) (r 42 (r 38 (c498 z) (r 10 (r 11 (r 15 (c118 z) (r 33 (c85 z) (c129 z))) (c96 z)) (c84 z))) (c493 z)))))
lemma c500 : Ban A (536871442,276832256) := (r 8 (c69 z) (r 7 (r 31 (c75 z) (r 30 (r 6 (c418 z) (r 5 (r 2 (c15 z) (r 3 (r 26 (c31 z) (r 36 (c39 z) (c113 z))) (c24 z))) (c48 z))) (c68 z))) (c62 z)))
lemma c501 : Ban A (33554648,0) := (r 2 (c21 z) (r 24 (c29 z) (r 31 (c27 z) (r 30 (c418 z) (c20 z)))))
lemma c502 : Ban A (34393309712,411049984) := (r 1 (r 29 (c500 z) (r 7 (r 6 (r 3 (c501 z) (r 36 (r 26 (c114 z) (r 31 (r 8 (c71 z) (r 24 (r 30 (c17 z) (c68 z)) (c34 z))) (c463 z))) (c452 z))) (c58 z)) (c60 z))) (c12 z))
lemma c503 : Ban A (41943568,1476403202) := (r 7 (r 8 (c61 z) (r 24 (r 26 (c35 z) (r 36 (r 5 (c39 z) (r 6 (r 29 (c55 z) (r 2 (r 31 (c25 z) (c74 z)) (c16 z))) (c48 z))) (c113 z))) (c18 z))) (c429 z))
lemma c504 : Ban A (1073741824,2214592520) := (r 2 (r 24 (c19 z) (c34 z)) (c24 z))
lemma c505 : Ban A (34393309713,402661376) := (r 23 (r 1 (c5 z) (r 30 (r 7 (c65 z) (r 6 (r 5 (c45 z) (r 36 (r 26 (c114 z) (r 29 (r 31 (c75 z) (r 3 (r 2 (c21 z) (r 24 (c29 z) (c14 z))) (c504 z))) (c60 z))) (c44 z))) (c54 z))) (c503 z))) (c502 z))
lemma c506 : Ban A (35433480192,2684354568) := (r 2 (r 1 (c15 z) (r 8 (r 23 (c67 z) (c12 z)) (c74 z))) (c24 z))
lemma c507 : Ban A (35534143504,553648128) := (r 3 (c31 z) (r 31 (r 1 (c169 z) (r 2 (c25 z) (c14 z))) (c506 z)))
lemma c508 : Ban A (34393309713,268443648) := (r 27 (r 36 (c41 z) (r 5 (c37 z) (r 24 (c344 z) (r 26 (r 6 (r 29 (c57 z) (r 30 (c507 z) (r 1 (r 7 (c53 z) (r 23 (c225 z) (c66 z))) (c18 z)))) (c48 z)) (c113 z))))) (c505 z))
lemma c509 : Ban A (1,1090519296) := (r 1 (r 23 (c5 z) (c68 z)) (c18 z))
lemma c510 : Ban A (34359755280,272637952) := (r 0 (r 25 (c508 z) (r 5 (r 36 (c39 z) (r 26 (r 3 (c31 z) (r 2 (r 31 (r 8 (c71 z) (r 24 (c35 z) (r 30 (r 1 (c15 z) (r 27 (c37 z) (r 29 (c75 z) (r 7 (r 23 (c65 z) (c12 z)) (c60 z))))) (c509 z)))) (c28 z)) (c22 z))) (c113 z))) (c50 z))) (c3 z))
lemma c511 : Ban A (1082130944,536870912) := (r 8 (c67 z) (r 31 (r 6 (c441 z) (r 7 (c65 z) (c56 z))) (c74 z)))
lemma c512 : Ban A (35701932544,4194304) := (r 21 (c0 z) (r 0 (c2 z) (r 1 (r 2 (c15 z) (r 23 (r 29 (r 31 (c75 z) (r 25 (r 6 (c51 z) (r 7 (c65 z) (r 27 (r 3 (c496 z) (c24 z)) (c54 z)))) (c26 z))) (c511 z)) (c10 z))) (c8 z))))
lemma c513 : Ban A (24,1073750080) := (r 26 (c31 z) (r 36 (r 5 (c39 z) (r 24 (c29 z) (r 2 (r 25 (c21 z) (c46 z)) (c20 z)))) (c113 z)))
lemma c514 : Ban A (545260050,1073750016) := (r 8 (c69 z) (r 7 (r 6 (c55 z) (r 3 (c513 z) (r 31 (c75 z) (r 25 (r 26 (c200 z) (c463 z)) (c28 z))))) (c64 z)))
lemma c515 : Ban A (310378500,536870912) := (r 6 (c51 z) (r 7 (r 8 (c61 z) (r 31 (c25 z) (c74 z))) (c56 z)))
lemma c516 : Ban A (16,570425408) := (r 5 (r 27 (c37 z) (c58 z)) (c46 z))
lemma c517 : Ban A (343933458,1610612736) := (r 24 (c35 z) (r 2 (r 25 (c515 z) (r 6 (r 5 (c47 z) (r 36 (c258 z) (r 27 (r 7 (c53 z) (r 3 (c31 z) (r 31 (r 8 (c71 z) (c64 z)) (c28 z)))) (c44 z)))) (c516 z))) (c20 z)))
lemma c518 : Ban A (2147483654,67108864) := (r 3 (c23 z) (r 24 (c13 z) (c34 z)))
lemma c519 : Ban A (34359755280,4202496) := (r 28 (r 21 (c0 z) (r 0 (c2 z) (r 23 (r 1 (r 30 (c512 z) (r 29 (c514 z) (r 26 (c517 z) (r 36 (r 27 (c41 z) (r 7 (r 8 (c61 z) (r 31 (r 2 (c518 z) (r 24 (r 3 (c29 z) (r 6 (r 25 (c51 z) (c22 z)) (c58 z))) (c20 z))) (c74 z))) (c60 z))) (c113 z))))) (c8 z)) (c10 z)))) (c510 z))
lemma c520 : Ban A (16777282,4194576) := (r 30 (c17 z) (r 7 (r 27 (c53 z) (r 5 (r 23 (r 0 (c5 z) (r 28 (c47 z) (c3 z))) (c68 z)) (c38 z))) (c64 z)))
lemma c521 : Ban A (34359738880,536870918) := (r 30 (r 23 (c511 z) (c12 z)) (c16 z))
lemma c522 : Ban A (285213250,4194324) := (r 8 (r 25 (c51 z) (r 31 (c71 z) (c26 z))) (c520 z))
lemma c523 : Ban A (68744643082,541065236) := (r 0 (c5 z) (r 28 (r 6 (c522 z) (r 27 (r 5 (c43 z) (r 7 (r 8 (c61 z) (r 31 (r 25 (c27 z) (c46 z)) (c74 z))) (c56 z))) (c58 z))) (c3 z)))
lemma c524 : Ban A (68719476736,805306432) := (r 5 (r 27 (c43 z) (c58 z)) (c48 z))
lemma c525 : Ban A (103095992840,541065236) := (r 1 (r 23 (c523 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 6 (r 30 (c17 z) (r 8 (r 31 (c71 z) (r 25 (r 5 (c45 z) (r 7 (r 27 (c53 z) (c38 z)) (c66 z))) (c26 z))) (c68 z))) (c524 z)))) (c10 z))) (c521 z))
lemma c526 : Ban A (34359738880,608182288) := (r 36 (r 3 (r 24 (r 2 (r 1 (c13 z) (r 25 (c21 z) (r 30 (c19 z) (r 31 (c23 z) (c170 z))))) (c525 z)) (c36 z)) (c32 z)) (c113 z))
lemma c527 : Ban A (34493956640,536870914) := (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 25 (r 6 (c45 z) (r 7 (r 23 (r 8 (c61 z) (r 2 (r 31 (c25 z) (c74 z)) (c521 z))) (c12 z)) (c56 z))) (c350 z)))) (c8 z))
lemma c528 : Ban A (33554438,16) := (r 3 (c21 z) (r 24 (c13 z) (c30 z)))
lemma c529 : Ban A (33554560,553648148) := (r 3 (r 30 (r 8 (c63 z) (r 31 (c27 z) (c74 z))) (c20 z)) (c30 z))
lemma c530 : Ban A (100663842,541065232) := (r 2 (c528 z) (r 6 (c45 z) (r 7 (r 24 (r 3 (c33 z) (r 28 (c49 z) (r 0 (r 23 (c5 z) (r 30 (c17 z) (r 8 (r 31 (c71 z) (c24 z)) (c68 z)))) (c3 z)))) (c529 z)) (c56 z))))
lemma c531 : Ban A (34359755264,541073408) := (r 4 (c519 z) (r 26 (r 36 (c114 z) (r 5 (r 27 (r 1 (r 25 (c530 z) (r 28 (r 6 (c47 z) (r 7 (r 21 (c0 z) (r 0 (c2 z) (r 23 (r 8 (c61 z) (r 31 (r 30 (c512 z) (r 24 (r 2 (c13 z) (r 3 (c33 z) (c22 z))) (c432 z))) (c74 z))) (c10 z)))) (c56 z))) (c350 z))) (c527 z)) (c42 z)) (c40 z))) (c526 z)))
lemma c532 : Ban A (16777219,256) := (r 23 (c5 z) (r 30 (c17 z) (c68 z)))
lemma c533 : Ban A (34913403392,4194324) := (r 31 (c75 z) (r 25 (r 6 (c380 z) (r 3 (r 27 (c496 z) (r 7 (r 5 (r 28 (c49 z) (r 0 (r 8 (c69 z) (r 1 (c532 z) (r 23 (r 30 (c65 z) (c16 z)) (c12 z)))) (c3 z))) (c38 z)) (c54 z))) (c24 z))) (c26 z)))
lemma c534 : Ban A (34913403392,4194320) := (r 8 (c69 z) (r 2 (r 30 (c19 z) (r 7 (r 27 (c59 z) (r 31 (c75 z) (r 1 (c13 z) (r 26 (r 36 (c114 z) (c42 z)) (c436 z))))) (c64 z))) (c533 z)))
lemma c535 : Ban A (34359755264,8796093022208) := (r 13 (c499 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 4 (c519 z) (r 29 (r 24 (c534 z) (r 26 (r 36 (c114 z) (r 27 (r 6 (c57 z) (r 3 (r 25 (c496 z) (r 7 (c59 z) (r 8 (c69 z) (r 30 (r 28 (c512 z) (c52 z)) (c64 z))))) (c30 z))) (c42 z))) (c36 z))) (c531 z)))) (c493 z)) (c165 z))))
lemma c536 : Ban A (7258561840640,1099511627776) := (r 13 (c112 z) (r 32 (c77 z) (r 12 (r 18 (c152 z) (r 17 (c231 z) (c143 z))) (c102 z))))
lemma c537 : Ban A (111736260096,9895604649984) := (r 11 (c85 z) (r 12 (r 21 (c0 z) (r 20 (r 13 (c103 z) (r 42 (r 19 (c158 z) (r 41 (r 39 (c536 z) (r 18 (r 34 (r 17 (c140 z) (r 16 (r 37 (c204 z) (c139 z)) (c135 z))) (c98 z)) (c149 z))) (c167 z))) (c451 z))) (c165 z))) (c96 z)))
lemma c538 : Ban A (103146325504,10170482556928) := (r 33 (c537 z) (r 11 (r 13 (c112 z) (r 32 (c77 z) (r 12 (r 14 (c114 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 34 (c93 z) (c257 z))) (c451 z)) (c165 z)))) (c102 z)))) (c92 z)))
lemma c539 : Ban A (103146324480,10170482556928) := (r 10 (c538 z) (r 32 (r 12 (c105 z) (r 14 (c114 z) (r 21 (c0 z) (r 20 (r 13 (c112 z) (r 42 (r 22 (c162 z) (c298 z)) (c451 z))) (c165 z))))) (c84 z)))
lemma c540 : Ban A (103146324480,9895604649984) := (r 38 (r 10 (c79 z) (r 11 (r 13 (c112 z) (r 32 (c81 z) (r 12 (r 14 (c114 z) (r 33 (r 15 (c128 z) (r 16 (c130 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 34 (c93 z) (c239 z))) (c451 z)) (c165 z))))) (c90 z))) (c102 z)))) (c88 z))) (c539 z))
lemma c541 : Ban A (1382979469312,8796093038592) := (r 15 (c128 z) (r 16 (c130 z) (r 11 (c91 z) (r 34 (r 17 (c144 z) (r 18 (c146 z) (r 21 (c0 z) (r 22 (r 12 (c476 z) (c96 z)) (c212 z))))) (c98 z)))))
lemma c542 : Ban A (5600704469504,8590000128) := (r 15 (r 37 (c122 z) (r 17 (r 39 (c249 z) (c137 z)) (c133 z))) (c125 z))
lemma c543 : Ban A (103146324480,8796093023232) := (r 14 (c114 z) (r 40 (r 12 (r 32 (c105 z) (r 38 (r 33 (c541 z) (r 11 (r 42 (r 16 (r 15 (c126 z) (r 37 (c230 z) (c117 z))) (c542 z)) (c493 z)) (c86 z))) (c84 z))) (c475 z)) (c540 z)))
lemma c544 : Ban A (34359738880,8796109799442) := (r 14 (c535 z) (r 26 (r 3 (r 25 (c383 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 6 (r 30 (r 23 (r 29 (r 27 (c57 z) (r 36 (r 10 (r 40 (r 11 (c87 z) (r 34 (r 17 (c144 z) (r 18 (c146 z) (r 22 (c1 z) (r 33 (c89 z) (r 38 (c79 z) (c236 z)))))) (c98 z))) (c540 z)) (c543 z)) (c42 z))) (c511 z)) (c12 z)) (c18 z)) (c52 z)))) (c8 z))) (c30 z)) (c36 z)))
lemma c545 : Ban A (16,151019520) := (r 26 (r 3 (c31 z) (r 36 (r 5 (c39 z) (c176 z)) (c111 z))) (c109 z))
lemma c546 : Ban A (34426847824,9897886351360) := (r 36 (c540 z) (r 5 (r 3 (c31 z) (r 25 (c45 z) (c28 z))) (c44 z)))
lemma c547 : Ban A (34359738880,8796109799426) := (r 4 (r 23 (r 30 (r 7 (c65 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 29 (r 27 (c364 z) (r 6 (r 31 (c75 z) (r 14 (c535 z) (r 13 (r 12 (c103 z) (r 40 (c475 z) (r 26 (c546 z) (r 3 (r 5 (c411 z) (r 2 (r 25 (c21 z) (c50 z)) (c14 z))) (c34 z))))) (c545 z)))) (c54 z))) (c511 z)))) (c8 z))) (c18 z)) (c12 z)) (c544 z))
lemma c548 : Ban A (536871490,33554432) := (r 7 (c55 z) (r 27 (c57 z) (r 30 (r 2 (c15 z) (r 31 (c75 z) (c26 z))) (c429 z))))
lemma c549 : Ban A (34359738882,251658272) := (r 6 (r 29 (c548 z) (r 7 (r 21 (c0 z) (r 28 (r 0 (c2 z) (r 23 (r 8 (c61 z) (r 31 (r 2 (c518 z) (r 30 (c65 z) (c20 z))) (c74 z))) (c10 z))) (c50 z))) (c60 z))) (c46 z))
lemma c550 : Ban A (34359738882,88096768) := (r 3 (r 4 (r 27 (c419 z) (r 5 (c411 z) (r 25 (r 31 (c27 z) (r 2 (c21 z) (r 30 (r 28 (c497 z) (r 6 (r 7 (c418 z) (r 0 (r 23 (c5 z) (r 8 (r 29 (c69 z) (c60 z)) (c62 z))) (c3 z))) (c48 z))) (c20 z)))) (c549 z)))) (c36 z)) (c34 z))
lemma c551 : Ban A (67109378,2151678336) := (r 30 (r 2 (c15 z) (r 3 (r 4 (c31 z) (r 25 (r 23 (r 0 (c5 z) (r 28 (r 5 (c49 z) (r 36 (c258 z) (c40 z))) (c3 z))) (c62 z)) (c26 z))) (c24 z))) (c64 z))
lemma c552 : Ban A (103146324480,8796093022208) := (r 14 (c114 z) (r 10 (r 40 (r 11 (c87 z) (r 34 (r 17 (c144 z) (r 18 (c146 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 33 (c89 z) (r 38 (c79 z) (c236 z)))) (c493 z)) (c165 z))))) (c98 z))) (c540 z)) (c543 z)))
lemma c553 : Ban A (603980416,68719476740) := (r 31 (c75 z) (r 3 (r 4 (c31 z) (r 27 (c59 z) (c42 z))) (c24 z)))
lemma c554 : Ban A (1174405762,68736253952) := (r 2 (c15 z) (r 29 (c553 z) (r 8 (c63 z) (r 31 (r 4 (c169 z) (c529 z)) (c74 z)))))
lemma c555 : Ban A (34359738512,2684354624) := (r 21 (c0 z) (r 27 (r 5 (c37 z) (r 28 (r 0 (c2 z) (r 8 (r 23 (c61 z) (c10 z)) (c74 z))) (c48 z))) (c58 z)))
lemma c556 : Ban A (34460402306,68736253952) := (r 30 (c554 z) (r 6 (c452 z) (r 2 (r 3 (c21 z) (r 4 (r 31 (c25 z) (r 29 (r 8 (c69 z) (r 0 (c509 z) (r 23 (c200 z) (c10 z)))) (c555 z))) (c30 z))) (c20 z))))
lemma c557 : Ban A (603980416,68753031168) := (r 31 (c75 z) (r 3 (r 4 (c31 z) (r 27 (c59 z) (c42 z))) (c28 z)))
lemma c558 : Ban A (67109522,68774002688) := (r 3 (c31 z) (r 2 (r 30 (c15 z) (r 31 (r 8 (c71 z) (r 0 (c509 z) (r 29 (c557 z) (r 23 (r 28 (c517 z) (c3 z)) (c68 z))))) (c28 z))) (c22 z)))
lemma c559 : Ban A (34426847874,68740448256) := (r 21 (c0 z) (r 25 (c556 z) (r 4 (c558 z) (r 27 (r 29 (c557 z) (r 28 (r 0 (c2 z) (r 23 (r 8 (c61 z) (r 31 (r 30 (c65 z) (c432 z)) (c74 z))) (c10 z))) (c350 z))) (c42 z)))))
lemma c560 : Ban A (67109378,69260542096) := (r 5 (r 25 (c530 z) (r 6 (r 28 (c47 z) (c172 z)) (c56 z))) (c40 z))
lemma c561 : Ban A (514,33554568) := (r 31 (r 8 (c71 z) (r 2 (r 30 (c15 z) (c64 z)) (c22 z))) (c28 z))
lemma c562 : Ban A (34426847746,69277319168) := (r 7 (c559 z) (r 4 (r 6 (r 3 (c31 z) (r 25 (r 27 (r 23 (c225 z) (r 30 (c507 z) (c66 z))) (c60 z)) (c561 z))) (c56 z)) (c560 z)))
lemma c563 : Ban A (34359738880,8796109799424) := (r 1 (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 14 (c535 z) (r 26 (r 36 (c552 z) (r 7 (c559 z) (r 29 (r 31 (c75 z) (r 8 (c69 z) (c551 z))) (c562 z)))) (c550 z)))) (c493 z)) (c165 z))) (c547 z))
lemma c564 : Ban A (34913386496,2151678336) := (r 30 (r 1 (c17 z) (r 0 (r 21 (c0 z) (r 2 (c19 z) (r 3 (r 4 (c29 z) (r 25 (r 6 (c380 z) (r 27 (r 23 (r 28 (c2 z) (c494 z)) (c62 z)) (c54 z))) (c26 z))) (c24 z)))) (c8 z))) (c64 z))
lemma c565 : Ban A (34359738880,8799448465426) := (r 36 (r 2 (r 26 (c552 z) (c436 z)) (c16 z)) (c42 z))
lemma c566 : Ban A (34359739008,8798374723650) := (r 23 (r 30 (c65 z) (r 4 (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 14 (c535 z) (r 8 (c61 z) (r 24 (r 26 (c35 z) (r 36 (c39 z) (c115 z))) (c509 z)))) (c48 z)))) (c8 z)) (c565 z))) (c12 z))
lemma c567 : Ban A (34896609792,8796093022208) := (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 24 (r 31 (c75 z) (r 8 (c69 z) (r 7 (r 27 (c59 z) (r 6 (c55 z) (r 1 (r 0 (c532 z) (r 2 (c13 z) (r 3 (r 4 (c29 z) (r 5 (r 25 (r 28 (c49 z) (c3 z)) (c26 z)) (c38 z))) (c24 z)))) (c566 z)))) (c564 z)))) (c563 z))) (c493 z)) (c165 z)))
lemma c568 : Ban A (34376516104,541081604) := (r 26 (c33 z) (r 36 (r 4 (c29 z) (c525 z)) (c115 z)))
lemma c569 : Ban A (34359738880,8796093022264) := (r 36 (r 26 (c552 z) (c32 z)) (c40 z))
lemma c570 : Ban A (34359738882,8796093022208) := (r 14 (c535 z) (r 24 (r 2 (c13 z) (r 29 (c567 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 3 (c568 z) (r 25 (r 31 (r 8 (c71 z) (r 0 (c532 z) (r 28 (r 5 (c49 z) (r 4 (r 26 (c35 z) (r 6 (c51 z) (r 27 (r 36 (c41 z) (c115 z)) (c58 z)))) (c569 z))) (c3 z)))) (c24 z)) (c22 z)))) (c493 z)) (c165 z))))) (c563 z)))
lemma c571 : Ban A (25165844,805322752) := (r 26 (c35 z) (r 36 (r 5 (c39 z) (r 25 (r 27 (c41 z) (r 7 (r 8 (c61 z) (r 31 (c25 z) (c74 z))) (c60 z))) (c50 z))) (c115 z)))
lemma c572 : Ban A (4,1140850706) := (r 3 (r 31 (c23 z) (c436 z)) (c32 z))
lemma c573 : Ban A (34359738880,8796093022208) := (r 1 (c570 z) (r 29 (c567 z) (r 2 (r 23 (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 14 (c535 z) (r 24 (r 4 (c571 z) (r 30 (c511 z) (r 26 (r 3 (c33 z) (r 5 (r 36 (c552 z) (r 27 (c527 z) (c42 z))) (c569 z))) (c572 z)))) (c563 z))))) (c8 z)) (c12 z)) (c521 z))))
lemma c574 : Ban A (134217732,805306880) := (r 25 (r 31 (c25 z) (c76 z)) (c350 z))
lemma c575 : Ban A (34359738368,68723687936) := (r 13 (r 12 (c103 z) (r 32 (c106 z) (r 21 (c0 z) (c319 z)))) (c111 z))
lemma c576 : Ban A (4294970368,32768) := (r 33 (c85 z) (r 38 (c83 z) (c129 z)))
lemma c577 : Ban A (16384,8796093035008) := (r 32 (r 34 (r 42 (r 15 (c118 z) (r 11 (r 10 (c576 z) (r 40 (c475 z) (r 33 (r 38 (r 16 (c130 z) (r 37 (c120 z) (r 17 (r 39 (c178 z) (c137 z)) (c133 z)))) (c80 z)) (c90 z)))) (c96 z))) (c477 z)) (c100 z)) (c102 z))
lemma c578 : Ban A (35064401956,528) := (r 31 (c25 z) (r 8 (r 32 (c105 z) (r 10 (r 3 (c21 z) (r 24 (r 38 (c246 z) (c82 z)) (c30 z))) (c78 z))) (c72 z)))
lemma c579 : Ban A (309506102272,0) := (r 21 (c0 z) (r 0 (c2 z) (r 1 (r 23 (c322 z) (c10 z)) (c8 z))))
lemma c580 : Ban A (34426847236,8864812498960) := (r 9 (c573 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 14 (r 13 (c108 z) (r 12 (r 32 (c105 z) (r 10 (r 38 (r 28 (c579 z) (r 27 (r 29 (r 5 (r 25 (c578 z) (r 6 (c57 z) (c52 z))) (c40 z)) (c574 z)) (c42 z))) (c82 z)) (c78 z))) (c577 z))) (c575 z))) (c493 z)) (c165 z))))
lemma c581 : Ban A (7,128) := (r 23 (c5 z) (r 30 (c15 z) (c66 z)))
lemma c582 : Ban A (603979776,1107296386) := (r 24 (r 3 (c33 z) (r 8 (r 31 (c73 z) (c28 z)) (c64 z))) (c18 z))
lemma c583 : Ban A (34963718149,301990416) := (r 6 (r 7 (c55 z) (r 1 (c581 z) (r 30 (r 24 (c19 z) (r 3 (r 23 (r 8 (c67 z) (r 31 (c23 z) (c72 z))) (c12 z)) (c30 z))) (c582 z)))) (c52 z))
lemma c584 : Ban A (103683194885,268435984) := (r 25 (r 31 (c25 z) (r 27 (r 5 (c43 z) (r 6 (c380 z) (c48 z))) (c358 z))) (c583 z))
lemma c585 : Ban A (103146323972,272630288) := (r 13 (c112 z) (r 14 (c114 z) (r 0 (r 29 (c584 z) (r 27 (c574 z) (r 7 (r 8 (r 23 (c61 z) (r 1 (r 31 (r 3 (c23 z) (r 24 (c13 z) (c30 z))) (c76 z)) (c279 z))) (c70 z)) (c60 z)))) (c3 z))))
lemma c586 : Ban A (268435456,134217872) := (r 5 (r 6 (c47 z) (c54 z)) (c38 z))
lemma c587 : Ban A (34426847236,8796093022224) := (r 9 (c573 z) (r 36 (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 28 (r 0 (c2 z) (r 1 (r 24 (c13 z) (r 30 (c15 z) (r 31 (c432 z) (r 8 (r 23 (r 7 (c61 z) (r 27 (r 5 (c43 z) (r 25 (c528 z) (r 6 (r 29 (c57 z) (c76 z)) (c46 z)))) (c586 z))) (c10 z)) (c72 z))))) (c8 z))) (c585 z))) (c493 z)) (c165 z))) (c580 z)))
lemma c588 : Ban A (34561064960,8798240505860) := (r 3 (r 25 (r 1 (r 4 (c31 z) (r 24 (c33 z) (r 9 (c563 z) (r 29 (r 6 (c380 z) (r 8 (r 30 (r 23 (c67 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 36 (c43 z) (r 20 (r 42 (r 22 (c162 z) (r 14 (r 13 (c108 z) (r 12 (r 32 (c105 z) (r 10 (r 38 (c260 z) (c82 z)) (c78 z))) (c577 z))) (c575 z))) (c493 z)) (c165 z))) (c48 z)))) (c10 z))) (c20 z)) (c72 z))) (c76 z))))) (c383 z)) (c26 z)) (c24 z))
lemma c589 : Ban A (134217730,276824604) := (r 24 (r 30 (c17 z) (r 36 (r 29 (c391 z) (r 6 (r 7 (c53 z) (c66 z)) (c524 z))) (c227 z))) (c30 z))
lemma c590 : Ban A (2281701378,272630292) := (r 0 (r 23 (c5 z) (r 3 (r 25 (c27 z) (r 6 (r 7 (c53 z) (r 29 (c57 z) (c343 z))) (c52 z))) (c589 z))) (c3 z))
lemma c591 : Ban A (34695299074,8796093022208) := (r 9 (c535 z) (r 13 (c108 z) (r 12 (r 32 (c105 z) (r 10 (r 21 (c0 z) (r 0 (c2 z) (r 23 (r 38 (c322 z) (c82 z)) (c10 z)))) (c78 z))) (c577 z))))
lemma c592 : Ban A (2818572290,48) := (r 6 (c57 z) (r 25 (r 3 (c27 z) (r 7 (c59 z) (r 8 (c73 z) (r 30 (r 24 (c17 z) (c30 z)) (c64 z))))) (c46 z)))
lemma c593 : Ban A (34561064962,8796093022224) := (r 9 (c570 z) (r 2 (c587 z) (r 31 (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 28 (r 14 (c591 z) (r 36 (r 5 (c43 z) (r 29 (c592 z) (r 8 (r 0 (c2 z) (r 23 (r 7 (c61 z) (r 6 (r 30 (c67 z) (r 24 (r 3 (c33 z) (r 25 (c51 z) (c22 z))) (c432 z))) (c56 z))) (c10 z))) (c70 z)))) (c575 z))) (c590 z))) (c493 z)) (c165 z))) (c588 z))))
lemma c594 : Ban A (34561064960,8796093022224) := (r 2 (c587 z) (r 1 (c593 z) (r 24 (r 3 (c33 z) (r 23 (r 30 (r 7 (c65 z) (r 8 (c67 z) (r 9 (c573 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 36 (r 5 (c43 z) (r 29 (r 6 (c57 z) (c48 z)) (c70 z))) (c199 z)))) (c8 z))))) (c16 z)) (c12 z))) (c14 z))))
lemma c595 : Ban A (34426847264,134217734) := (r 24 (r 3 (c33 z) (r 25 (r 6 (c45 z) (r 23 (r 30 (r 7 (c65 z) (c54 z)) (c16 z)) (c12 z))) (c22 z))) (c14 z))
lemma c596 : Ban A (536870946,4194332) := (r 31 (r 8 (c73 z) (r 24 (r 0 (c532 z) (r 25 (r 28 (c49 z) (c3 z)) (c22 z))) (c30 z))) (c24 z))
lemma c597 : Ban A (1082130434,138412048) := (r 0 (c5 z) (r 7 (c65 z) (r 28 (c586 z) (c3 z))))
lemma c598 : Ban A (536870920,276848772) := (r 25 (c381 z) (r 8 (r 31 (c73 z) (c26 z)) (c62 z)))
lemma c599 : Ban A (34963718144,138412564) := (r 5 (r 1 (r 3 (r 24 (c33 z) (r 30 (r 23 (c597 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 36 (r 13 (c112 z) (r 14 (c114 z) (r 7 (r 6 (c55 z) (r 8 (c63 z) (r 31 (r 25 (c27 z) (c52 z)) (c72 z)))) (c598 z)))) (c42 z)))) (c10 z))) (c20 z))) (c596 z)) (c595 z)) (c38 z))
lemma c600 : Ban A (34426847232,8796093022224) := (r 2 (c587 z) (r 27 (c594 z) (r 5 (r 9 (c573 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 29 (c599 z) (r 6 (r 25 (c45 z) (r 3 (r 31 (r 7 (r 8 (r 30 (c63 z) (r 24 (c33 z) (c432 z))) (c70 z)) (c60 z)) (c76 z)) (c22 z))) (c58 z)))) (c493 z)) (c165 z)))) (c38 z))))
lemma c601 : Ban A (34359738368,71320064) := (r 13 (r 12 (c103 z) (r 32 (c106 z) (r 21 (c0 z) (c319 z)))) (c109 z))
lemma c602 : Ban A (34376536200,536871424) := (r 31 (r 25 (c27 z) (r 32 (c105 z) (r 10 (r 38 (r 28 (c579 z) (r 5 (r 6 (r 8 (c247 z) (c70 z)) (c52 z)) (c50 z))) (c82 z)) (c78 z)))) (c76 z))
lemma c603 : Ban A (34376536200,528) := (r 29 (r 6 (c55 z) (r 32 (c105 z) (r 10 (r 38 (r 28 (c579 z) (r 25 (r 27 (c59 z) (r 31 (c27 z) (c358 z))) (c52 z))) (c82 z)) (c78 z)))) (c602 z))
lemma c604 : Ban A (311401927689,128) := (r 25 (c27 z) (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 6 (r 23 (r 1 (c5 z) (r 2 (c23 z) (r 30 (c261 z) (c16 z)))) (c415 z)) (c52 z)) (c50 z)))))
lemma c605 : Ban A (5,2214592656) := (r 1 (c581 z) (r 3 (r 25 (c21 z) (r 24 (r 30 (c19 z) (c170 z)) (c36 z))) (c32 z)))
lemma c606 : Ban A (34359738368,8796093022224) := (r 9 (c573 z) (r 26 (c600 z) (r 3 (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 14 (r 36 (r 13 (c110 z) (r 12 (r 32 (c105 z) (r 10 (r 24 (r 38 (r 28 (c579 z) (r 0 (r 7 (c603 z) (r 31 (c604 z) (r 2 (c605 z) (r 25 (r 27 (r 5 (c43 z) (r 29 (r 6 (c380 z) (c48 z)) (c76 z))) (c358 z)) (c26 z))))) (c3 z))) (c82 z)) (c36 z)) (c78 z))) (c577 z))) (c469 z)) (c601 z))) (c493 z)) (c165 z))) (c32 z))))
lemma c607 : Ban A (41943058,2214593024) := (r 3 (r 2 (c21 z) (r 24 (c29 z) (r 8 (r 30 (c67 z) (c20 z)) (c72 z)))) (c463 z))
lemma c608 : Ban A (34359738368,8796093022400) := (r 29 (r 4 (r 27 (r 5 (c37 z) (r 25 (r 21 (c0 z) (r 28 (r 0 (c2 z) (r 23 (r 1 (r 36 (c41 z) (r 20 (r 42 (r 22 (c162 z) (r 9 (c567 z) (r 14 (r 26 (c591 z) (r 31 (r 8 (c73 z) (r 3 (c27 z) (r 24 (r 30 (c17 z) (c64 z)) (c34 z)))) (c607 z))) (c575 z)))) (c493 z)) (c165 z))) (c8 z)) (c10 z))) (c48 z))) (c46 z))) (c54 z)) (c606 z)) (c56 z))
lemma c609 : Ban A (36775657616,67109384) := (r 21 (c0 z) (r 0 (c2 z) (r 1 (r 2 (c518 z) (r 25 (r 5 (c49 z) (r 23 (r 8 (c61 z) (r 29 (r 27 (c59 z) (r 36 (c171 z) (c44 z))) (c70 z))) (c10 z))) (c22 z))) (c8 z))))
lemma c610 : Ban A (36523999376,4194888) := (r 26 (c35 z) (r 28 (c609 z) (r 0 (r 5 (r 27 (c37 z) (r 29 (r 8 (c73 z) (r 1 (c532 z) (r 23 (r 25 (r 2 (c25 z) (r 30 (c65 z) (c16 z))) (c52 z)) (c12 z)))) (c58 z))) (c48 z)) (c3 z))))
lemma c611 : Ban A (2147483664,16777228) := (r 1 (r 25 (r 26 (r 30 (c169 z) (c20 z)) (c34 z)) (c22 z)) (c14 z))
lemma c612 : Ban A (36507222016,8796093022280) := (r 4 (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 9 (c573 z) (r 7 (r 24 (c610 z) (r 2 (r 25 (c25 z) (r 5 (r 36 (c39 z) (r 14 (r 28 (r 0 (c2 z) (r 1 (r 26 (c591 z) (c34 z)) (c8 z))) (c52 z)) (c575 z))) (c46 z))) (c611 z))) (c608 z)))) (c493 z)) (c165 z))) (c606 z))
lemma c613 : Ban A (36507222016,8796093022272) := (r 7 (r 21 (c0 z) (r 3 (r 25 (c27 z) (r 28 (r 0 (c2 z) (r 23 (r 2 (c23 z) (r 4 (r 24 (c29 z) (r 30 (c65 z) (c20 z))) (c606 z))) (c10 z))) (c52 z))) (c612 z))) (c608 z))
lemma c614 : Ban A (34359738368,8796093022272) := (r 9 (c573 z) (r 7 (r 31 (c613 z) (r 8 (r 23 (c61 z) (r 29 (r 27 (c59 z) (r 30 (c63 z) (c174 z))) (c76 z))) (c72 z))) (c608 z)))
lemma c615 : Ban A (34359738368,8798240505860) := (r 3 (r 4 (r 24 (c29 z) (r 1 (r 9 (c573 z) (r 8 (r 26 (c31 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 14 (r 6 (r 25 (r 5 (c45 z) (r 28 (c51 z) (r 29 (r 27 (c364 z) (r 36 (r 13 (c110 z) (r 12 (r 32 (c105 z) (r 10 (r 30 (r 38 (c245 z) (c82 z)) (c20 z)) (c78 z))) (c577 z))) (c44 z))) (c76 z)))) (c26 z)) (c614 z)) (c601 z))) (c493 z)) (c165 z)))) (c72 z))) (c14 z))) (c606 z)) (c24 z))
lemma c616 : Ban A (35433480452,0) := (r 1 (c15 z) (r 23 (c67 z) (c12 z)))
lemma c617 : Ban A (34376515584,8798240505856) := (r 2 (r 4 (r 9 (c573 z) (r 8 (r 26 (c35 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 14 (r 6 (r 3 (c29 z) (r 25 (r 5 (c45 z) (r 29 (r 27 (c57 z) (r 36 (r 13 (c110 z) (r 12 (r 32 (c105 z) (r 10 (r 38 (c228 z) (c82 z)) (c78 z))) (c577 z))) (c44 z))) (c76 z))) (c28 z))) (c614 z)) (c601 z))) (c493 z)) (c165 z)))) (c72 z))) (c606 z)) (c615 z))
lemma c618 : Ban A (34359738368,8798240505856) := (r 24 (c617 z) (r 9 (c573 z) (r 8 (r 2 (r 30 (c616 z) (r 1 (r 6 (r 29 (r 7 (c55 z) (r 0 (c581 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 28 (r 25 (c51 z) (r 3 (r 4 (r 26 (c31 z) (r 14 (r 5 (c47 z) (r 27 (c57 z) (r 36 (r 13 (c110 z) (r 12 (r 32 (c105 z) (r 10 (r 23 (r 38 (c322 z) (c82 z)) (c66 z)) (c78 z))) (c577 z))) (c44 z)))) (c601 z))) (c606 z)) (c28 z))) (c3 z))) (c493 z)) (c165 z))))) (c76 z)) (c614 z)) (c18 z))) (c615 z)) (c72 z))))
lemma c619 : Ban A (34426847616,8796126576640) := (r 4 (r 23 (c61 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 6 (r 9 (c573 z) (r 36 (c39 z) (r 20 (r 42 (r 22 (c162 z) (r 14 (r 13 (c108 z) (r 12 (r 32 (c105 z) (r 10 (r 31 (r 38 (c229 z) (c82 z)) (c618 z)) (c78 z))) (c577 z))) (c575 z))) (c493 z)) (c165 z)))) (c614 z)) (c50 z)))) (c10 z))) (c600 z))
lemma c620 : Ban A (34359738628,8796109799424) := (r 30 (c616 z) (r 1 (r 31 (r 25 (c25 z) (r 3 (c23 z) (r 26 (r 7 (c619 z) (r 29 (c73 z) (r 27 (r 28 (r 14 (c591 z) (r 4 (r 36 (c41 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 9 (c563 z) (c575 z))) (c493 z)) (c165 z)))) (c606 z))) (c343 z)) (c60 z)))) (c34 z)))) (c618 z)) (c18 z)))
lemma c621 : Ban A (34359738628,8796093022208) := (r 31 (r 25 (c25 z) (r 24 (r 1 (c13 z) (r 23 (r 7 (c61 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 29 (c73 z) (r 27 (c343 z) (c60 z))))) (c8 z))) (c12 z))) (c620 z))) (c618 z))
lemma c622 : Ban A (34359738372,8796093022208) := (r 4 (r 31 (r 25 (c25 z) (r 6 (r 8 (c621 z) (r 9 (c573 z) (r 29 (r 7 (c55 z) (r 30 (r 1 (c15 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 36 (c39 z) (r 20 (r 42 (r 22 (c162 z) (r 14 (r 3 (c23 z) (r 24 (c19 z) (r 26 (r 13 (c108 z) (r 12 (r 32 (c105 z) (r 10 (r 23 (r 38 (c248 z) (c82 z)) (c62 z)) (c78 z))) (c577 z))) (c34 z)))) (c575 z))) (c493 z)) (c165 z))) (c50 z)))) (c8 z))) (c64 z))) (c70 z)))) (c614 z))) (c618 z)) (c606 z))
lemma c623 : Ban A (1082130512,272630276) := (r 0 (r 1 (c5 z) (r 24 (r 3 (c29 z) (r 5 (r 25 (c45 z) (c22 z)) (c408 z))) (c14 z))) (c3 z))
lemma c624 : Ban A (34359754752,8796093022464) := (r 21 (c0 z) (r 6 (r 9 (c535 z) (r 29 (r 7 (c55 z) (r 30 (r 2 (c622 z) (r 23 (r 4 (r 20 (r 42 (r 22 (c162 z) (r 28 (r 0 (c2 z) (r 1 (r 5 (c47 z) (r 27 (c57 z) (r 36 (r 13 (c110 z) (r 12 (r 32 (c105 z) (r 10 (r 38 (c322 z) (c82 z)) (c78 z))) (c577 z))) (c44 z)))) (c8 z))) (c623 z))) (c493 z)) (c165 z)) (c606 z)) (c62 z))) (c64 z))) (c70 z))) (c614 z)))
lemma c625 : Ban A (34628174160,4) := (r 25 (c51 z) (r 3 (r 21 (c0 z) (r 0 (c2 z) (r 23 (r 30 (c67 z) (r 24 (c29 z) (c20 z))) (c10 z)))) (c22 z)))
lemma c626 : Ban A (8388865,4) := (r 1 (c5 z) (r 30 (c67 z) (c16 z)))
lemma c627 : Ban A (80,1350566404) := (r 24 (r 3 (c29 z) (r 25 (r 5 (c45 z) (r 7 (r 27 (c53 z) (c202 z)) (c66 z))) (c22 z))) (c20 z))
lemma c628 : Ban A (36507222352,4194820) := (r 28 (c625 z) (r 0 (r 23 (c626 z) (r 1 (r 30 (r 24 (c17 z) (r 3 (r 7 (c63 z) (r 25 (c27 z) (c415 z))) (c611 z))) (c627 z)) (c12 z))) (c3 z)))
lemma c629 : Ban A (34359738368,8796093022208) := (r 4 (r 31 (r 2 (c622 z) (r 9 (c573 z) (r 6 (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 8 (c628 z) (r 14 (c624 z) (r 26 (r 3 (c31 z) (r 36 (r 5 (c39 z) (r 13 (c112 z) (r 29 (r 7 (c55 z) (r 30 (r 23 (r 28 (r 0 (c2 z) (r 1 (r 24 (c17 z) (r 27 (c57 z) (c176 z))) (c8 z))) (c623 z)) (c62 z)) (c64 z))) (c70 z)))) (c575 z))) (c601 z))))) (c493 z)) (c165 z))) (c614 z)))) (c618 z)) (c606 z))
lemma c630 : Ban A (0,34632368128) := (r 0 (r 1 (c7 z) (r 23 (c9 z) (r 21 (c0 z) (c168 z)))) (c3 z))
lemma c631 : Ban A (16,34372321292) := (r 25 (r 28 (r 6 (c51 z) (r 21 (c0 z) (r 0 (c2 z) (r 1 (r 31 (r 24 (r 30 (c17 z) (r 8 (r 9 (c71 z) (r 26 (c35 z) (r 36 (r 27 (c41 z) (r 29 (c73 z) (c58 z))) (c300 z)))) (c68 z))) (c611 z)) (c24 z)) (c6 z))))) (c630 z)) (c22 z))
lemma c632 : Ban A (0,34372321292) := (r 31 (r 4 (c631 z) (r 24 (r 21 (c0 z) (r 28 (r 0 (c2 z) (r 7 (r 30 (c365 z) (r 25 (r 9 (c396 z) (r 26 (r 5 (c49 z) (r 36 (r 13 (c112 z) (r 14 (c114 z) (c321 z))) (c40 z))) (c32 z))) (c22 z))) (c346 z))) (c630 z))) (c30 z))) (c24 z))
lemma c633 : Ban A (68719476744,536871488) := (r 27 (r 5 (c43 z) (r 31 (r 25 (c27 z) (c46 z)) (c76 z))) (c58 z))
lemma c634 : Ban A (16777224,34372321856) := (r 4 (c29 z) (r 26 (c33 z) (r 21 (c0 z) (r 28 (r 0 (c2 z) (r 1 (r 30 (c17 z) (r 8 (r 36 (r 29 (r 31 (c73 z) (r 5 (r 27 (c43 z) (c174 z)) (c215 z))) (c633 z)) (c300 z)) (c68 z))) (c6 z))) (c630 z)))))
lemma c635 : Ban A (1946157186,528) := (r 27 (c59 z) (r 8 (c63 z) (r 31 (r 36 (c216 z) (c42 z)) (c72 z))))
lemma c636 : Ban A (0,34380710448) := (r 26 (r 36 (r 13 (c112 z) (r 14 (c114 z) (r 21 (c0 z) (c321 z)))) (c40 z)) (c36 z))
lemma c637 : Ban A (4093640704,8389136) := (r 21 (c0 z) (r 0 (c2 z) (r 1 (r 7 (c635 z) (r 8 (c73 z) (c62 z))) (c6 z))))
lemma c638 : Ban A (0,34372321876) := (r 3 (r 24 (c634 z) (r 5 (r 28 (r 25 (c49 z) (r 31 (r 26 (r 30 (r 29 (c637 z) (r 7 (r 8 (c63 z) (c70 z)) (c56 z))) (c20 z)) (c36 z)) (c26 z))) (c630 z)) (c636 z))) (c632 z))
lemma c639 : Ban A (0,34372321812) := (r 6 (r 28 (r 5 (c47 z) (r 27 (r 7 (c53 z) (r 21 (c0 z) (r 0 (c2 z) (r 1 (r 24 (r 30 (c17 z) (c66 z)) (c636 z)) (c6 z))))) (c38 z))) (c630 z)) (c638 z))
lemma c640 : Ban A (268435456,142606468) := (r 6 (r 8 (r 29 (r 31 (c73 z) (r 25 (c51 z) (c26 z))) (c60 z)) (c62 z)) (c54 z))
lemma c641 : Ban A (0,34372321796) := (r 4 (r 3 (r 26 (c31 z) (r 21 (c0 z) (r 36 (r 5 (c39 z) (r 27 (c41 z) (r 28 (r 7 (r 24 (c29 z) (r 30 (r 8 (c63 z) (r 29 (r 25 (c171 z) (r 6 (c55 z) (c46 z))) (c70 z))) (c20 z))) (c640 z)) (c630 z)))) (c300 z)))) (c632 z)) (c639 z))
lemma c642 : Ban A (805306880,8388612) := (r 31 (c75 z) (r 25 (r 5 (c49 z) (r 8 (c69 z) (r 7 (r 27 (c59 z) (r 4 (r 36 (c171 z) (c44 z)) (c38 z))) (c62 z)))) (c26 z)))
lemma c643 : Ban A (152,34900803588) := (r 24 (c29 z) (r 30 (r 8 (c63 z) (r 31 (r 25 (c27 z) (r 6 (r 28 (r 5 (c47 z) (r 27 (c53 z) (r 21 (c0 z) (c221 z)))) (c630 z)) (c516 z))) (c74 z))) (c20 z)))
lemma c644 : Ban A (268435648,16) := (r 5 (c47 z) (r 27 (c53 z) (c38 z)))
lemma c645 : Ban A (128,34372321316) := (r 28 (r 9 (r 29 (c642 z) (r 3 (r 4 (c643 z) (r 6 (c644 z) (r 25 (r 24 (r 26 (c33 z) (r 21 (c0 z) (r 0 (c2 z) (r 1 (r 30 (c17 z) (r 31 (c27 z) (c215 z))) (c6 z))))) (c529 z)) (c46 z)))) (c632 z))) (c641 z)) (c630 z))
lemma c646 : Ban A (128,34372321284) := (r 3 (r 28 (r 9 (r 29 (c642 z) (r 4 (c643 z) (r 5 (r 25 (c49 z) (r 31 (r 8 (c71 z) (r 6 (c644 z) (r 27 (r 36 (c43 z) (r 21 (c0 z) (r 24 (r 26 (c33 z) (c469 z)) (c243 z)))) (c58 z)))) (c26 z))) (c645 z)))) (c641 z)) (c630 z)) (c632 z))
lemma c647 : Ban A (0,34372321284) := (r 7 (c646 z) (r 28 (r 9 (r 29 (c642 z) (r 6 (r 8 (r 31 (c71 z) (r 25 (c51 z) (c26 z))) (c62 z)) (c56 z))) (c641 z)) (c630 z)))
lemma c648 : Ban A (68987912596,2717908992) := (r 3 (r 9 (c198 z) (c76 z)) (c28 z))
lemma c649 : Ban A (454,34363932672) := (r 28 (r 4 (r 5 (c47 z) (r 27 (c53 z) (r 36 (r 25 (c51 z) (r 29 (c55 z) (r 31 (r 3 (c23 z) (r 24 (c13 z) (r 26 (r 13 (c112 z) (r 14 (c114 z) (c176 z))) (c34 z)))) (c648 z)))) (c44 z)))) (c644 z)) (c630 z))
lemma c650 : Ban A (268435844,587202624) := (r 4 (c516 z) (r 3 (r 5 (r 27 (r 9 (c185 z) (c333 z)) (c58 z)) (c46 z)) (c30 z)))
lemma c651 : Ban A (33554432,34372321280) := (r 2 (r 3 (c21 z) (r 28 (r 5 (c49 z) (r 6 (c51 z) (r 21 (c0 z) (r 0 (c2 z) (r 1 (r 24 (c13 z) (r 30 (c15 z) (r 31 (c25 z) (c192 z)))) (c6 z)))))) (c630 z))) (c647 z))
lemma c652 : Ban A (0,34372321280) := (r 2 (r 21 (c0 z) (r 28 (r 0 (c2 z) (r 1 (r 30 (c15 z) (r 8 (r 7 (r 6 (c649 z) (r 25 (c651 z) (r 24 (c13 z) (r 29 (r 9 (c69 z) (r 27 (c59 z) (r 31 (c73 z) (c174 z)))) (c650 z))))) (c66 z)) (c68 z))) (c6 z))) (c630 z))) (c647 z))
lemma c653 : Ban A (0,3254779906) := (r 3 (r 24 (r 4 (c29 z) (r 26 (c33 z) (c170 z))) (c18 z)) (c28 z))
lemma c654 : Ban A (3036676228,16) := (r 27 (c59 z) (r 36 (c193 z) (c42 z)))
lemma c655 : Ban A (132,34397487184) := (r 5 (r 28 (r 23 (r 1 (c11 z) (r 30 (c65 z) (r 24 (r 31 (r 26 (r 29 (c654 z) (r 27 (r 8 (c61 z) (r 21 (c0 z) (r 36 (c43 z) (c223 z)))) (c58 z))) (c572 z)) (c653 z)) (c18 z)))) (c652 z)) (c52 z)) (c46 z))
lemma c656 : Ban A (132,34397487168) := (r 4 (r 5 (r 27 (c37 z) (r 29 (r 23 (r 30 (c65 z) (r 1 (c11 z) (r 31 (r 9 (c75 z) (r 24 (r 26 (c35 z) (r 36 (c39 z) (r 21 (c0 z) (c300 z)))) (c18 z))) (c653 z)))) (c652 z)) (c58 z))) (c46 z)) (c655 z))
lemma c657 : Ban A (2684354564,144) := (r 8 (c73 z) (r 3 (c23 z) (r 24 (r 30 (c19 z) (c64 z)) (c30 z))))
lemma c658 : Ban A (4,34397487168) := (r 7 (c656 z) (r 5 (r 27 (r 4 (c37 z) (r 29 (r 31 (c657 z) (r 3 (r 23 (r 36 (c43 z) (r 26 (r 1 (c11 z) (r 30 (r 8 (c67 z) (r 9 (r 28 (c201 z) (c52 z)) (c72 z))) (c582 z))) (c469 z))) (c652 z)) (c28 z))) (c56 z))) (c54 z)) (c46 z)))
lemma c659 : Ban A (1073741828,34363932736) := (r 25 (r 3 (c21 z) (r 28 (r 5 (c49 z) (r 23 (r 7 (c65 z) (r 8 (c67 z) (r 24 (c19 z) (r 31 (c25 z) (r 21 (c0 z) (c219 z)))))) (c652 z))) (c630 z))) (c658 z))
lemma c660 : Ban A (150994960,34363933184) := (r 26 (c35 z) (r 36 (c41 z) (r 21 (c0 z) (c300 z))))
lemma c661 : Ban A (536870912,35437674728) := (r 8 (r 9 (c69 z) (r 24 (r 27 (r 4 (c660 z) (r 26 (r 36 (r 13 (c112 z) (r 14 (c114 z) (r 21 (c0 z) (c321 z)))) (c40 z)) (c32 z))) (c54 z)) (c371 z))) (c64 z))
lemma c662 : Ban A (4,34363932736) := (r 25 (r 28 (r 5 (c49 z) (r 3 (c21 z) (r 23 (r 29 (r 30 (c659 z) (r 7 (r 27 (c59 z) (r 4 (r 36 (c171 z) (c44 z)) (c38 z))) (c661 z))) (c515 z)) (c652 z)))) (c630 z)) (c658 z))
lemma c663 : Ban A (671088656,34363932676) := (r 23 (r 1 (c11 z) (r 24 (r 26 (c35 z) (r 36 (c41 z) (r 21 (c0 z) (r 9 (r 3 (c29 z) (r 30 (r 31 (c75 z) (c504 z)) (c16 z))) (c300 z))))) (c14 z))) (c647 z))
lemma c664 : Ban A (536870912,34363932700) := (r 31 (r 9 (c75 z) (r 26 (r 25 (r 28 (r 5 (c49 z) (r 36 (r 13 (c112 z) (r 14 (c114 z) (r 21 (c0 z) (c321 z)))) (c40 z))) (c630 z)) (c22 z)) (c32 z))) (c24 z))
lemma c665 : Ban A (0,34363932736) := (r 23 (r 1 (c11 z) (r 2 (c662 z) (r 30 (r 7 (c65 z) (r 29 (r 27 (r 4 (c663 z) (r 3 (r 24 (r 26 (c33 z) (r 36 (r 5 (c43 z) (r 25 (r 8 (c67 z) (r 21 (c0 z) (r 31 (c27 z) (c241 z)))) (c46 z))) (c469 z))) (c14 z)) (c664 z))) (c54 z)) (c56 z))) (c16 z)))) (c652 z))
lemma c666 : Ban A (1082130432,536870912) := (r 8 (c67 z) (r 9 (c511 z) (c70 z)))
lemma c667 : Ban A (0,34363932688) := (r 6 (r 28 (r 7 (c644 z) (r 5 (c47 z) (r 27 (r 29 (c57 z) (r 23 (r 30 (c666 z) (r 8 (r 1 (c11 z) (r 2 (r 25 (c51 z) (r 31 (r 9 (c71 z) (r 26 (r 36 (r 13 (c112 z) (r 14 (c114 z) (r 21 (c0 z) (c321 z)))) (c40 z)) (c572 z))) (c653 z))) (c16 z))) (c64 z))) (c652 z))) (c38 z)))) (c630 z)) (c665 z))
lemma c668 : Ban A (0,34900804096) := (r 8 (r 23 (r 7 (c61 z) (r 4 (r 1 (c11 z) (r 30 (c666 z) (r 24 (r 27 (c660 z) (c60 z)) (c18 z)))) (c667 z))) (c652 z)) (c70 z))
lemma c669 : Ban A (0,34900803584) := (r 6 (r 23 (r 1 (c11 z) (r 28 (r 5 (c47 z) (r 9 (r 30 (c666 z) (r 25 (c51 z) (r 31 (r 8 (c71 z) (r 21 (c0 z) (r 27 (r 7 (c53 z) (c64 z)) (c197 z)))) (c653 z)))) (c668 z))) (c630 z))) (c652 z)) (c665 z))
lemma c670 : Ban A (69533172240,167772288) := (r 31 (c75 z) (r 2 (r 3 (r 30 (c226 z) (c429 z)) (c28 z)) (c26 z)))
lemma c671 : Ban A (67108864,34363932672) := (r 4 (r 3 (c31 z) (r 6 (r 28 (r 5 (c47 z) (r 29 (r 27 (c57 z) (r 36 (r 13 (c112 z) (r 14 (c114 z) (r 24 (c35 z) (c176 z)))) (c44 z))) (c669 z))) (c630 z)) (c665 z))) (c667 z))
lemma c672 : Ban A (3221225476,67108864) := (r 3 (c23 z) (r 24 (c19 z) (c34 z)))
lemma c673 : Ban A (16,33554438) := (r 3 (r 24 (c29 z) (c14 z)) (c22 z))
lemma c674 : Ban A (8388620,514) := (r 31 (c23 z) (r 8 (r 25 (c21 z) (r 30 (c67 z) (c653 z))) (c72 z)))
lemma c675 : Ban A (0,8796093022208) := (r 35 (c629 z) (r 21 (c0 z) (r 20 (r 42 (r 22 (c162 z) (r 6 (r 29 (r 7 (c55 z) (r 23 (r 4 (r 28 (r 5 (c47 z) (r 27 (c57 z) (r 36 (r 25 (c51 z) (r 9 (c670 z) (r 1 (c11 z) (r 2 (r 3 (c674 z) (r 31 (r 8 (c73 z) (r 26 (c671 z) (r 30 (c672 z) (c64 z)))) (c28 z))) (c673 z))))) (c44 z)))) (c630 z)) (c667 z)) (c652 z))) (c669 z)) (c665 z))) (c493 z)) (c165 z))))
lemma c676 : Ban A (2164260884,1073742600) := (r 7 (r 25 (c25 z) (r 29 (r 6 (c55 z) (r 22 (c375 z) (r 35 (c610 z) (c656 z)))) (c70 z))) (c64 z))
lemma c677 : Ban A (2155872276,1073742346) := (r 21 (c0 z) (r 25 (c25 z) (r 24 (r 8 (r 7 (c61 z) (r 29 (c73 z) (r 27 (r 28 (r 22 (c4 z) (r 26 (c35 z) (r 36 (c41 z) (r 0 (c2 z) (r 35 (c8 z) (c300 z)))))) (c343 z)) (c60 z)))) (c676 z)) (c18 z))))
lemma c678 : Ban A (4398324383746,0) := (r 19 (c158 z) (r 35 (r 43 (r 41 (c166 z) (r 18 (r 39 (c211 z) (c155 z)) (c151 z))) (c629 z)) (c11 z)))
lemma c679 : Ban A (4398054899714,4194304) := (r 0 (c5 z) (r 28 (r 20 (c678 z) (r 19 (r 21 (c0 z) (r 41 (r 35 (r 43 (c190 z) (c629 z)) (c11 z)) (c164 z))) (c157 z))) (c3 z)))
lemma c680 : Ban A (276844546,512) := (r 35 (r 32 (c105 z) (r 10 (r 38 (c322 z) (c82 z)) (c78 z))) (c11 z))
lemma c681 : Ban A (1099788469250,274877911040) := (r 33 (c89 z) (r 15 (r 16 (r 11 (c87 z) (r 34 (r 43 (r 35 (c276 z) (c11 z)) (c96 z)) (c94 z))) (c131 z)) (c129 z)))
lemma c682 : Ban A (276840450,1382979469312) := (r 15 (r 16 (r 11 (r 35 (r 43 (r 34 (c97 z) (r 17 (r 18 (c254 z) (c147 z)) (c145 z))) (c629 z)) (c11 z)) (c92 z)) (c131 z)) (c129 z))
lemma c683 : Ban A (8589983744,5497562339328) := (r 16 (c124 z) (r 37 (c116 z) (r 21 (c0 z) (c238 z))))
lemma c684 : Ban A (4303373314,4198400) := (r 38 (c83 z) (r 0 (c5 z) (r 28 (r 40 (c681 z) (r 33 (r 11 (c85 z) (r 42 (c679 z) (r 15 (c683 z) (r 16 (r 37 (r 17 (c132 z) (r 39 (c136 z) (r 21 (c0 z) (c213 z)))) (c123 z)) (c127 z))))) (c682 z))) (c3 z))))
lemma c685 : Ban A (275154747394,1099511628800) := (r 11 (r 35 (r 43 (r 34 (c97 z) (r 17 (r 18 (r 33 (c273 z) (c90 z)) (c147 z)) (c145 z))) (c629 z)) (c11 z)) (c88 z))
lemma c686 : Ban A (1383256309762,4096) := (r 11 (c91 z) (r 34 (r 43 (r 35 (c297 z) (c11 z)) (c96 z)) (c94 z)))
lemma c687 : Ban A (0,4406640677888) := (r 16 (r 37 (r 17 (c132 z) (r 39 (c136 z) (r 21 (c0 z) (c237 z)))) (c123 z)) (c125 z))
lemma c688 : Ban A (75513858,4194816) := (r 0 (c5 z) (r 28 (r 12 (c680 z) (r 13 (c108 z) (r 32 (r 10 (c684 z) (r 38 (r 40 (r 33 (c686 z) (r 42 (c679 z) (r 15 (r 16 (c126 z) (r 37 (c116 z) (r 21 (c0 z) (c256 z)))) (c687 z)))) (c685 z)) (c80 z))) (c102 z)))) (c3 z)))
lemma c689 : Ban A (75497490,20972032) := (r 3 (c31 z) (r 14 (c688 z) (r 35 (r 36 (r 5 (c39 z) (r 13 (c112 z) (r 27 (c41 z) (c176 z)))) (c575 z)) (c11 z))))
lemma c690 : Ban A (2155872276,1073742344) := (r 1 (r 24 (c13 z) (r 26 (r 22 (r 25 (c25 z) (r 29 (c375 z) (r 21 (c0 z) (r 28 (c4 z) (r 27 (c574 z) (r 7 (r 8 (c61 z) (c70 z)) (c60 z))))))) (c689 z)) (c34 z))) (c677 z))
lemma c691 : Ban A (4194368,8389128) := (r 21 (c0 z) (r 0 (c1 z) (r 35 (c10 z) (c409 z))))
lemma c692 : Ban A (279172907008,4544079597568) := (r 10 (c83 z) (r 16 (c126 z) (r 21 (c0 z) (c256 z))))
lemma c693 : Ban A (1136086074864,4096) := (r 11 (c87 z) (r 34 (r 43 (c285 z) (c96 z)) (c94 z)))
lemma c694 : Ban A (36574364144,8594133504) := (r 36 (c39 z) (r 14 (r 37 (c116 z) (r 42 (c118 z) (r 13 (c108 z) (r 32 (r 38 (c692 z) (r 16 (r 10 (r 40 (c693 z) (r 11 (r 25 (c45 z) (r 43 (r 34 (c97 z) (r 17 (r 18 (c313 z) (c147 z)) (c145 z))) (c619 z))) (c92 z))) (c80 z)) (c131 z))) (c102 z))))) (c575 z)))
lemma c695 : Ban A (36574351856,512) := (r 32 (c105 z) (r 10 (r 38 (c229 z) (c82 z)) (c78 z)))
lemma c696 : Ban A (5534132666864,0) := (r 18 (c142 z) (r 39 (c134 z) (r 19 (r 41 (r 20 (c158 z) (r 21 (c0 z) (r 43 (c290 z) (c165 z)))) (c153 z)) (c149 z))))
lemma c697 : Ban A (36574331376,8594129408) := (r 36 (c39 z) (r 14 (r 12 (c695 z) (r 15 (c694 z) (r 13 (c108 z) (r 32 (r 38 (r 10 (c83 z) (r 42 (r 40 (r 16 (r 17 (c696 z) (r 11 (r 25 (c45 z) (r 43 (r 34 (c97 z) (r 18 (r 37 (c120 z) (r 39 (c315 z) (c139 z))) (c141 z))) (c619 z))) (c86 z))) (c125 z)) (c90 z)) (c687 z))) (c129 z)) (c102 z))))) (c575 z)))
lemma c698 : Ban A (1144675910128,512) := (r 11 (c91 z) (r 10 (c89 z) (r 32 (r 12 (c105 z) (r 38 (r 25 (c45 z) (r 43 (r 34 (c263 z) (c94 z)) (c619 z))) (c80 z))) (c78 z))))
lemma c699 : Ban A (320042189296,1116691496960) := (r 17 (r 18 (r 43 (c287 z) (r 25 (c45 z) (c619 z))) (c147 z)) (c145 z))
lemma c700 : Ban A (320042189296,512) := (r 40 (c698 z) (r 34 (r 25 (c45 z) (r 43 (r 12 (c99 z) (r 13 (c108 z) (r 32 (r 10 (c83 z) (r 11 (c97 z) (c88 z))) (c102 z)))) (c619 z))) (c699 z)))
lemma c701 : Ban A (8589983744,1099515828224) := (r 16 (c124 z) (r 37 (c116 z) (r 42 (c118 z) (r 21 (c0 z) (c238 z)))))
lemma c702 : Ban A (65536,5497562372096) := (r 37 (r 17 (c132 z) (r 39 (c136 z) (r 21 (c0 z) (c213 z)))) (c123 z))
lemma c703 : Ban A (4434620842480,1236950712320) := (r 18 (r 39 (r 21 (c0 z) (r 41 (c152 z) (r 43 (c315 z) (c167 z)))) (c139 z)) (c143 z))
lemma c704 : Ban A (2147483668,1073742344) := (r 25 (c25 z) (r 23 (c690 z) (r 8 (r 29 (c73 z) (r 6 (r 22 (c691 z) (r 35 (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 7 (r 1 (r 24 (c13 z) (r 26 (r 36 (c39 z) (r 14 (r 33 (r 38 (c700 z) (r 32 (r 12 (c105 z) (r 10 (r 11 (c85 z) (r 40 (c698 z) (r 15 (c701 z) (r 16 (r 42 (r 37 (c120 z) (r 17 (r 34 (r 18 (c140 z) (r 39 (c134 z) (r 19 (r 41 (r 43 (c290 z) (c675 z)) (c153 z)) (c149 z)))) (c94 z)) (c703 z))) (c702 z)) (c127 z))))) (c80 z))) (c82 z))) (c697 z)) (c575 z))) (c34 z))) (c12 z)) (c66 z)) (c50 z)))) (c10 z)) (c652 z))) (c516 z))) (c68 z))))
lemma c705 : Ban A (637534272,16777224) := (r 5 (c45 z) (r 27 (c57 z) (r 36 (r 13 (c112 z) (r 14 (c114 z) (c176 z))) (c44 z))))
lemma c706 : Ban A (4432674684930,0) := (r 21 (c0 z) (r 22 (c4 z) (r 0 (c2 z) (r 23 (c679 z) (c10 z)))))
lemma c707 : Ban A (4432473358352,3221225992) := (r 24 (c35 z) (r 29 (r 25 (r 6 (c705 z) (r 1 (r 28 (c706 z) (r 27 (c364 z) (r 7 (r 8 (r 23 (c61 z) (c174 z)) (c72 z)) (c54 z)))) (c18 z))) (c28 z)) (c76 z)))
lemma c708 : Ban A (4510302994708,274877940224) := (r 10 (r 11 (c85 z) (r 32 (r 12 (c105 z) (r 34 (r 18 (c140 z) (r 16 (r 39 (c134 z) (r 19 (r 41 (r 13 (c106 z) (r 26 (c35 z) (r 14 (r 43 (c291 z) (c577 z)) (c109 z)))) (c153 z)) (c149 z))) (c127 z))) (c94 z))) (c82 z))) (c80 z))
lemma c709 : Ban A (4510303011092,512) := (r 15 (c118 z) (r 38 (r 16 (c130 z) (r 37 (c120 z) (r 39 (c178 z) (c137 z)))) (c708 z)))
lemma c710 : Ban A (103666434324,1108101595136) := (r 10 (r 38 (r 12 (c228 z) (r 13 (c110 z) (r 11 (r 32 (c576 z) (c102 z)) (c92 z)))) (c129 z)) (c90 z))
lemma c711 : Ban A (4432406249492,1100585370120) := (r 31 (c704 z) (r 8 (r 26 (c707 z) (r 24 (r 1 (c463 z) (r 0 (r 21 (c0 z) (r 22 (c1 z) (r 14 (r 25 (r 29 (r 23 (r 7 (c61 z) (r 28 (c2 z) (r 27 (c364 z) (r 6 (r 5 (c45 z) (r 36 (r 15 (c118 z) (r 33 (r 17 (c709 z) (r 18 (r 37 (c120 z) (r 39 (r 43 (c316 z) (c622 z)) (c139 z))) (c143 z))) (c710 z))) (c44 z))) (c54 z))))) (c12 z)) (c76 z)) (c28 z)) (c601 z)))) (c8 z))) (c34 z))) (c72 z)))
lemma c712 : Ban A (33554432,34363932672) := (r 6 (r 28 (c51 z) (c630 z)) (c665 z))
lemma c713 : Ban A (16,37580964360) := (r 25 (r 22 (r 6 (c402 z) (r 21 (c0 z) (r 28 (c4 z) (r 29 (r 27 (c364 z) (r 7 (r 8 (r 23 (c61 z) (c174 z)) (c72 z)) (c54 z))) (c76 z))))) (c712 z)) (c28 z))
lemma c714 : Ban A (34900803860,2147483656) := (r 21 (c0 z) (r 0 (c1 z) (r 1 (r 24 (c13 z) (r 26 (r 25 (r 6 (c705 z) (r 23 (r 7 (c61 z) (r 28 (c4 z) (r 27 (c364 z) (c54 z)))) (c10 z))) (c28 z)) (c34 z))) (c8 z))))
lemma c715 : Ban A (0,3355443776) := (r 7 (r 8 (r 23 (c61 z) (c174 z)) (c72 z)) (c54 z))
lemma c716 : Ban A (134217744,2151678472) := (r 36 (c41 z) (r 25 (r 35 (r 14 (r 21 (c0 z) (r 29 (r 28 (r 0 (c2 z) (r 1 (r 23 (r 2 (r 24 (c13 z) (r 26 (c688 z) (c34 z))) (c24 z)) (c10 z)) (c8 z))) (c364 z)) (c76 z))) (c575 z)) (c712 z)) (c28 z)))
lemma c717 : Ban A (549755944960,5497562333184) := (r 19 (r 18 (c148 z) (r 34 (r 43 (r 11 (c97 z) (r 12 (c99 z) (r 16 (c134 z) (r 37 (c138 z) (r 21 (c0 z) (c238 z)))))) (c467 z)) (c147 z))) (c161 z))
lemma c718 : Ban A (112256762132,512) := (r 31 (c25 z) (r 43 (r 38 (c286 z) (r 10 (r 11 (c85 z) (r 34 (c140 z) (r 12 (r 32 (c105 z) (c82 z)) (c94 z)))) (c80 z))) (c617 z)))
lemma c719 : Ban A (112256483604,4398050705920) := (r 26 (c35 z) (r 14 (r 18 (c718 z) (r 20 (r 19 (r 43 (r 41 (c166 z) (r 39 (r 40 (r 11 (c91 z) (r 34 (c144 z) (r 12 (r 10 (c89 z) (r 32 (c105 z) (c78 z))) (c94 z)))) (c717 z)) (c153 z))) (c468 z)) (c161 z)) (c163 z))) (c601 z)))
lemma c720 : Ban A (34359738368,4544079660544) := (r 32 (r 12 (c105 z) (r 21 (c0 z) (c256 z))) (c78 z))
lemma c721 : Ban A (653422362900,4398050705920) := (r 37 (c138 z) (r 16 (c134 z) (r 33 (c719 z) (r 10 (r 26 (c35 z) (r 14 (r 38 (r 12 (c228 z) (r 13 (c110 z) (r 15 (r 32 (c692 z) (c102 z)) (c123 z)))) (c131 z)) (c601 z))) (c720 z)))))
lemma c722 : Ban A (103666549012,4398050705920) := (r 26 (c35 z) (r 14 (r 33 (c719 z) (r 39 (c721 z) (r 20 (r 19 (r 43 (r 41 (c166 z) (r 18 (r 40 (c142 z) (r 15 (r 37 (c116 z) (r 16 (c312 z) (c137 z))) (c710 z))) (c153 z))) (c468 z)) (c161 z)) (c163 z)))) (c601 z)))
lemma c723 : Ban A (131092,1073742344) := (r 31 (c704 z) (r 8 (r 29 (r 35 (r 22 (c714 z) (r 27 (c716 z) (r 6 (r 25 (r 28 (c51 z) (r 0 (r 7 (c55 z) (r 23 (r 1 (c5 z) (r 24 (r 26 (c35 z) (r 14 (r 5 (c45 z) (r 36 (r 42 (r 33 (c709 z) (r 15 (c118 z) (r 40 (r 18 (c142 z) (r 16 (r 39 (c134 z) (r 19 (r 41 (r 43 (c291 z) (c675 z)) (c153 z)) (c149 z))) (c125 z))) (c710 z)))) (c722 z)) (c44 z))) (c601 z))) (c18 z))) (c66 z))) (c3 z))) (c28 z)) (c715 z)))) (c713 z)) (c76 z)) (c72 z)))
lemma c724 : Ban A (4501712945428,8590065664) := (r 37 (c120 z) (r 39 (r 31 (c25 z) (r 43 (r 18 (c316 z) (r 34 (r 12 (c99 z) (r 13 (c110 z) (r 32 (r 15 (c118 z) (r 38 (r 10 (c83 z) (r 11 (c97 z) (c86 z))) (c129 z))) (c102 z)))) (c141 z))) (c617 z))) (c139 z)))
lemma c725 : Ban A (1478055970068,17179869184) := (r 11 (c87 z) (r 12 (c228 z) (c94 z)))
lemma c726 : Ban A (103666417940,8594293248) := (r 16 (r 26 (c35 z) (r 14 (r 42 (c724 z) (r 37 (r 39 (c136 z) (r 20 (r 31 (c25 z) (r 43 (r 41 (c166 z) (r 18 (r 40 (r 34 (c146 z) (r 38 (r 10 (c725 z) (r 11 (r 12 (c95 z) (r 21 (c0 z) (c237 z))) (c86 z))) (c129 z))) (c710 z)) (c153 z))) (c617 z))) (c163 z))) (c123 z))) (c601 z))) (c125 z))
lemma c727 : Ban A (103666417940,8594260480) := (r 26 (c35 z) (r 14 (r 15 (r 37 (c116 z) (r 16 (r 42 (c724 z) (r 19 (r 39 (r 18 (c148 z) (r 34 (r 40 (r 31 (c25 z) (r 43 (c284 z) (c617 z))) (c143 z)) (c141 z))) (c139 z)) (c161 z))) (c133 z))) (c726 z)) (c601 z)))
lemma c728 : Ban A (1211767996692,512) := (r 11 (c91 z) (r 10 (c89 z) (r 32 (r 12 (c105 z) (r 38 (r 31 (c25 z) (r 43 (r 34 (c262 z) (c94 z)) (c617 z))) (c80 z))) (c78 z))))
lemma c729 : Ban A (20,1073742344) := (r 17 (c723 z) (r 31 (c704 z) (r 29 (r 8 (r 35 (r 22 (c714 z) (r 27 (c716 z) (r 6 (r 25 (r 28 (c51 z) (r 0 (r 7 (c55 z) (r 23 (r 1 (c5 z) (r 24 (r 26 (c35 z) (r 14 (r 5 (c45 z) (r 36 (r 33 (r 40 (c728 z) (r 18 (r 42 (c711 z) (r 19 (r 34 (r 43 (r 11 (c97 z) (r 12 (c99 z) (r 21 (c0 z) (r 39 (c148 z) (c213 z))))) (c675 z)) (c145 z)) (c161 z))) (c143 z))) (c727 z)) (c44 z))) (c601 z))) (c18 z))) (c66 z))) (c3 z))) (c28 z)) (c715 z)))) (c713 z)) (c72 z)) (c76 z))))
lemma c730 : Ban A (4435702972528,1236950712320) := (r 18 (r 39 (r 21 (c0 z) (r 41 (c152 z) (r 43 (c292 z) (c167 z)))) (c139 z)) (c143 z))
lemma c731 : Ban A (63426281584,1099515822080) := (r 24 (c35 z) (r 3 (c31 z) (r 2 (r 43 (r 12 (c99 z) (r 11 (c97 z) (r 15 (c701 z) (r 10 (r 13 (c108 z) (r 32 (r 38 (c83 z) (r 16 (r 42 (r 37 (c120 z) (r 17 (r 18 (c140 z) (r 39 (c134 z) (r 19 (r 41 (c267 z) (c153 z)) (c149 z)))) (c730 z))) (c702 z)) (c127 z))) (c102 z))) (c88 z))))) (c622 z)) (c611 z))))
lemma c732 : Ban A (46246412400,1099515822592) := (r 34 (c731 z) (r 17 (r 18 (r 24 (c35 z) (r 3 (c31 z) (r 2 (r 43 (r 38 (c311 z) (r 10 (r 11 (c85 z) (r 12 (r 32 (c105 z) (c82 z)) (c94 z))) (c80 z))) (c622 z)) (c611 z)))) (c147 z)) (c145 z)))
lemma c733 : Ban A (37656477808,1099515822592) := (r 33 (c732 z) (r 10 (r 11 (r 24 (c35 z) (r 3 (c31 z) (r 2 (r 43 (r 12 (c95 z) (r 13 (c108 z) (r 32 (r 15 (r 38 (c83 z) (r 16 (r 34 (c97 z) (r 17 (r 18 (c330 z) (c147 z)) (c145 z))) (c131 z))) (c576 z)) (c102 z)))) (c622 z)) (c611 z)))) (c92 z)) (c90 z)))
lemma c734 : Ban A (37656477808,4544079659520) := (r 10 (r 13 (c108 z) (r 38 (r 32 (c83 z) (r 12 (c248 z) (c102 z))) (c131 z))) (c720 z))
lemma c735 : Ban A (37656641648,4194816) := (r 37 (c116 z) (r 40 (r 18 (c142 z) (r 42 (c118 z) (r 20 (r 19 (r 43 (r 41 (c166 z) (r 39 (r 16 (c134 z) (r 33 (r 10 (c89 z) (r 11 (c91 z) (r 34 (c144 z) (r 12 (r 32 (c105 z) (c78 z)) (c94 z))))) (c734 z))) (c153 z))) (c468 z)) (c161 z)) (c163 z)))) (c733 z)))
lemma c736 : Ban A (1137168220272,4228608) := (r 32 (r 12 (c105 z) (r 34 (c144 z) (r 11 (r 33 (c91 z) (r 18 (c142 z) (r 16 (r 39 (c134 z) (r 19 (r 41 (r 43 (r 42 (c267 z) (c687 z)) (c475 z)) (c153 z)) (c149 z))) (c125 z)))) (c94 z)))) (c78 z))
lemma c737 : Ban A (37656608880,4194816) := (r 15 (c735 z) (r 40 (r 10 (r 11 (c87 z) (r 33 (c89 z) (r 38 (r 12 (c248 z) (r 34 (c144 z) (c94 z))) (c129 z)))) (c736 z)) (c733 z)))
lemma c738 : Ban A (312534385776,0) := (r 12 (c248 z) (r 13 (c108 z) (r 32 (c83 z) (c102 z))))
lemma c739 : Ban A (1137168106608,512) := (r 11 (c87 z) (r 38 (c738 z) (r 32 (r 12 (c105 z) (r 33 (c89 z) (r 15 (r 16 (r 24 (c35 z) (r 3 (c31 z) (r 2 (r 43 (r 34 (c307 z) (c94 z)) (c622 z)) (c611 z)))) (c131 z)) (c129 z)))) (c82 z))))
lemma c740 : Ban A (279172923392,8594132992) := (r 10 (c83 z) (r 16 (c126 z) (r 37 (c116 z) (r 42 (c118 z) (r 21 (c0 z) (c256 z))))))
lemma c741 : Ban A (316829352048,8594260992) := (r 11 (r 12 (c105 z) (r 40 (r 43 (r 34 (c97 z) (r 18 (r 15 (c740 z) (r 42 (r 37 (c120 z) (r 39 (c292 z) (c139 z))) (c687 z))) (c141 z))) (c475 z)) (c90 z))) (c86 z))
lemma c742 : Ban A (35500605460,512) := (r 8 (c616 z) (r 31 (r 25 (c25 z) (r 1 (c15 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 6 (r 23 (r 22 (c446 z) (r 17 (c737 z) (r 40 (r 10 (c739 z) (r 38 (r 32 (r 33 (r 11 (c91 z) (r 12 (c105 z) (r 34 (r 43 (c283 z) (c622 z)) (c94 z)))) (c741 z)) (c78 z)) (c80 z))) (c733 z)))) (c12 z)) (c52 z)) (c50 z)))) (c8 z)))) (c72 z)))
lemma c743 : Ban A (1073741828,34359738888) := (r 21 (c0 z) (r 24 (c19 z) (r 26 (r 22 (r 0 (c1 z) (r 4 (r 1 (c15 z) (r 23 (r 8 (c67 z) (r 29 (r 25 (c407 z) (c375 z)) (c70 z))) (c6 z))) (c30 z))) (c671 z)) (c34 z))))
lemma c744 : Ban A (20,520) := (r 30 (r 35 (r 8 (c616 z) (r 31 (r 25 (c25 z) (r 1 (c15 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 24 (c19 z) (r 26 (r 14 (c742 z) (r 22 (c1 z) (r 36 (c39 z) (c575 z)))) (c34 z))) (c50 z)))) (c8 z)))) (c72 z))) (c743 z)) (c729 z))
lemma c745 : Ban A (4681514369024,0) := (r 16 (c130 z) (r 37 (c120 z) (r 17 (r 39 (c178 z) (c137 z)) (c133 z))))
lemma c746 : Ban A (318549147684,2199023255552) := (r 7 (c59 z) (r 30 (c19 z) (r 8 (r 21 (c0 z) (r 43 (r 18 (c309 z) (r 15 (c128 z) (r 42 (c745 z) (r 37 (r 39 (c138 z) (c153 z)) (c123 z))))) (c167 z))) (c64 z))))
lemma c747 : Ban A (318549016612,4194304) := (r 7 (c59 z) (r 30 (c19 z) (r 8 (r 42 (c745 z) (r 20 (r 36 (c43 z) (r 4 (c37 z) (r 31 (c25 z) (r 1 (c13 z) (r 26 (r 43 (r 41 (c166 z) (r 17 (c746 z) (r 19 (r 16 (c130 z) (r 39 (r 18 (c148 z) (r 34 (r 40 (c281 z) (c143 z)) (c141 z))) (c135 z))) (c161 z)))) (c580 z)) (c436 z)))))) (c163 z))) (c64 z))))
lemma c748 : Ban A (4433127669796,1236950712320) := (r 7 (c59 z) (r 30 (c19 z) (r 8 (r 18 (r 39 (r 21 (c0 z) (r 41 (c152 z) (r 43 (c294 z) (c167 z)))) (c139 z)) (c143 z)) (c64 z))))
lemma c749 : Ban A (43134238756,4198912) := (r 31 (c25 z) (r 8 (r 29 (r 38 (c747 z) (r 10 (r 11 (c85 z) (r 40 (c89 z) (r 15 (c701 z) (r 16 (r 42 (r 37 (c120 z) (r 17 (r 34 (r 18 (c140 z) (r 39 (c134 z) (r 19 (r 41 (r 36 (c43 z) (r 4 (c37 z) (r 1 (c13 z) (r 30 (c19 z) (r 26 (r 43 (c269 z) (c580 z)) (c436 z)))))) (c153 z)) (c149 z)))) (c94 z)) (c748 z))) (c702 z)) (c127 z))))) (c80 z))) (c76 z)) (c72 z)))
lemma c750 : Ban A (5532639494180,0) := (r 7 (c59 z) (r 30 (c19 z) (r 8 (r 18 (c142 z) (r 39 (c134 z) (r 19 (r 41 (r 20 (c158 z) (r 21 (c0 z) (r 43 (c269 z) (c165 z)))) (c153 z)) (c149 z)))) (c64 z))))
lemma c751 : Ban A (4437422653476,8589934592) := (r 7 (c59 z) (r 30 (c19 z) (r 8 (r 15 (c118 z) (r 38 (r 10 (c83 z) (r 40 (r 16 (r 17 (c750 z) (r 11 (r 12 (c105 z) (r 9 (c69 z) (r 13 (c106 z) (r 43 (r 34 (c97 z) (r 18 (r 37 (c120 z) (r 39 (c294 z) (c139 z))) (c141 z))) (c577 z))))) (c86 z))) (c125 z)) (c90 z))) (c129 z))) (c64 z))))
lemma c752 : Ban A (39376142372,8590327808) := (r 7 (c59 z) (r 30 (c19 z) (r 8 (r 34 (r 12 (c105 z) (r 40 (r 43 (r 11 (c97 z) (r 10 (r 38 (c83 z) (r 15 (r 16 (c305 z) (c131 z)) (c129 z))) (c86 z))) (c475 z)) (c143 z))) (c141 z)) (c64 z))))
lemma c753 : Ban A (39376142372,8594264064) := (r 18 (r 42 (c751 z) (r 19 (r 39 (c148 z) (r 21 (c0 z) (r 10 (r 38 (c83 z) (r 15 (r 37 (c116 z) (c139 z)) (c129 z))) (c237 z)))) (c161 z))) (c752 z))
lemma c754 : Ban A (39376535588,8589934592) := (r 7 (c59 z) (r 30 (c19 z) (r 8 (r 40 (c142 z) (r 10 (r 11 (r 15 (r 3 (c21 z) (r 22 (c362 z) (r 12 (c105 z) (r 38 (c740 z) (r 16 (r 9 (c69 z) (r 13 (c106 z) (r 43 (c328 z) (c577 z)))) (c131 z)))))) (c576 z)) (c92 z)) (c90 z))) (c64 z))))
lemma c755 : Ban A (83886084,4194832) := (r 1 (c13 z) (r 35 (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 36 (c585 z) (r 5 (r 27 (r 29 (r 25 (r 14 (r 12 (c578 z) (r 33 (c749 z) (r 13 (c108 z) (r 32 (r 17 (r 18 (c754 z) (r 42 (c751 z) (r 20 (r 43 (r 41 (c166 z) (r 39 (r 16 (c134 z) (r 37 (c138 z) (r 10 (r 38 (c83 z) (c131 z)) (c256 z)))) (c153 z))) (c675 z)) (c163 z)))) (c753 z)) (c102 z))))) (c575 z)) (c583 z)) (c574 z)) (c42 z)) (c40 z))))) (c8 z)) (c667 z)))
lemma c756 : Ban A (4,520) := (r 4 (c744 z) (r 24 (r 30 (c19 z) (r 21 (c0 z) (r 26 (r 22 (r 0 (c1 z) (r 1 (c13 z) (r 35 (c8 z) (r 6 (c405 z) (r 28 (c4 z) (r 5 (r 25 (r 31 (c25 z) (r 8 (r 29 (r 27 (c220 z) (c358 z)) (c76 z)) (c72 z))) (c52 z)) (c48 z))))))) (c755 z)) (c32 z)))) (c30 z)))
lemma c757 : Ban A (16777228,0) := (r 1 (c13 z) (r 4 (c29 z) (r 25 (c21 z) (r 26 (c33 z) (r 30 (c19 z) (r 31 (c23 z) (c170 z)))))))
lemma c758 : Ban A (4194312,36540776960) := (r 8 (r 21 (c0 z) (r 28 (c4 z) (r 0 (c1 z) (r 29 (r 4 (c372 z) (r 6 (c413 z) (c52 z))) (c76 z))))) (c72 z))
lemma c759 : Ban A (4,34359738880) := (r 3 (r 25 (c21 z) (r 31 (c23 z) (r 22 (c758 z) (r 23 (r 1 (c11 z) (c674 z)) (c652 z))))) (c756 z))
lemma c760 : Ban A (34896625666,37749280) := (r 21 (c0 z) (r 28 (r 0 (c2 z) (r 23 (r 12 (c680 z) (r 6 (r 27 (c57 z) (r 36 (r 13 (c110 z) (r 32 (r 10 (c684 z) (r 38 (r 40 (r 33 (c686 z) (r 42 (c706 z) (r 15 (c740 z) (c687 z)))) (c685 z)) (c80 z))) (c102 z))) (c44 z))) (c46 z))) (c10 z))) (c50 z)))
lemma c761 : Ban A (20,512) := (r 3 (r 31 (c23 z) (r 8 (r 35 (r 30 (c616 z) (r 25 (c21 z) (r 1 (r 29 (r 22 (c375 z) (r 26 (c31 z) (r 14 (r 5 (r 27 (c37 z) (r 6 (r 7 (c55 z) (r 28 (c47 z) (r 36 (c39 z) (r 0 (c581 z) (c277 z))))) (c715 z))) (c760 z)) (c601 z)))) (c76 z)) (c653 z)))) (c759 z)) (c72 z))) (c744 z))
lemma c762 : Ban A (603996162,1077936656) := (r 36 (c114 z) (r 27 (r 7 (c59 z) (r 23 (c688 z) (c66 z))) (c42 z)))
lemma c763 : Ban A (4,4194816) := (r 35 (r 4 (c761 z) (r 3 (r 31 (c23 z) (r 8 (r 30 (c616 z) (r 25 (c21 z) (r 1 (r 24 (c757 z) (r 26 (r 29 (r 14 (c762 z) (r 36 (r 28 (r 21 (c0 z) (r 0 (c2 z) (r 23 (r 7 (c61 z) (r 27 (r 5 (c43 z) (r 6 (c57 z) (c46 z))) (c586 z))) (c10 z)))) (c585 z)) (c575 z))) (c76 z)) (c36 z))) (c653 z)))) (c72 z))) (c756 z))) (c759 z))
lemma c764 : Ban A (4,512) := (r 3 (r 25 (c21 z) (r 21 (c0 z) (r 22 (r 28 (c4 z) (r 6 (r 4 (c761 z) (r 0 (c1 z) (r 35 (r 1 (r 5 (r 31 (c23 z) (r 8 (r 23 (r 24 (c757 z) (r 26 (r 29 (r 36 (c195 z) (r 27 (c57 z) (c42 z))) (c76 z)) (c36 z))) (c10 z)) (c72 z))) (c50 z)) (c8 z)) (c759 z)))) (c52 z))) (c763 z)))) (c756 z))
lemma c765 : Ban A (4194310,16) := (r 24 (c13 z) (r 3 (r 30 (c15 z) (r 9 (r 25 (c528 z) (r 21 (c0 z) (r 28 (c4 z) (r 6 (r 29 (c548 z) (r 27 (c350 z) (r 7 (r 31 (c432 z) (r 8 (r 23 (c61 z) (r 26 (r 36 (r 14 (c114 z) (c422 z)) (c42 z)) (c36 z))) (c74 z))) (c429 z)))) (c52 z))))) (c764 z))) (c30 z)))
lemma c766 : Ban A (4194308,536870928) := (r 9 (r 1 (c765 z) (r 21 (c0 z) (r 0 (c1 z) (r 23 (r 30 (c511 z) (r 26 (r 35 (c8 z) (r 36 (c299 z) (r 5 (r 27 (r 28 (c4 z) (r 25 (r 6 (c45 z) (r 24 (r 3 (c33 z) (r 7 (c397 z) (c56 z))) (c18 z))) (c350 z))) (c42 z)) (c40 z)))) (c572 z))) (c6 z))))) (c764 z))
lemma c767 : Ban A (4194308,24) := (r 9 (r 26 (r 21 (c0 z) (r 0 (c1 z) (r 1 (c765 z) (r 35 (c8 z) (r 36 (c299 z) (r 27 (r 29 (r 7 (c59 z) (r 8 (c69 z) (r 24 (r 30 (c19 z) (c64 z)) (c30 z)))) (c766 z)) (c42 z))))))) (c32 z)) (c756 z))
lemma c768 : Ban A (4194308,16) := (r 3 (r 31 (c23 z) (r 9 (r 25 (c21 z) (r 21 (c0 z) (r 28 (c4 z) (r 6 (r 29 (r 7 (c55 z) (r 27 (c57 z) (r 30 (r 8 (c69 z) (c439 z)) (c429 z)))) (c766 z)) (c52 z))))) (c764 z))) (c767 z))
lemma c769 : Ban A (1077936132,2281701376) := (r 9 (r 24 (c19 z) (r 21 (c0 z) (r 0 (c1 z) (r 7 (c399 z) (r 6 (r 3 (r 4 (r 26 (c31 z) (r 25 (c21 z) (r 28 (c4 z) (r 5 (r 36 (c39 z) (r 13 (r 14 (r 1 (c15 z) (r 35 (c8 z) (c320 z))) (c411 z)) (c113 z))) (c50 z))))) (c768 z)) (c426 z)) (c54 z)))))) (c764 z))
lemma c770 : Ban A (4194832,69793218562) := (r 24 (r 26 (c35 z) (r 13 (r 14 (r 21 (c0 z) (r 0 (c1 z) (r 35 (c8 z) (c320 z)))) (c115 z)) (c113 z))) (c18 z))
lemma c771 : Ban A (541065220,0) := (r 4 (r 9 (r 8 (c69 z) (r 21 (c0 z) (r 28 (c4 z) (r 27 (c364 z) (r 31 (c75 z) (r 30 (c769 z) (r 7 (r 6 (c55 z) (r 5 (r 36 (c39 z) (r 23 (r 25 (r 1 (r 3 (c21 z) (r 24 (c13 z) (r 26 (c200 z) (c34 z)))) (c770 z)) (c52 z)) (c68 z))) (c48 z))) (c64 z)))))))) (c764 z)) (c768 z))
lemma c772 : Ban A (104857796,0) := (r 3 (c21 z) (r 5 (c45 z) (r 36 (r 13 (c112 z) (r 14 (c114 z) (r 29 (c55 z) (r 4 (r 24 (c35 z) (r 27 (c53 z) (c176 z))) (c766 z))))) (c452 z))))
lemma c773 : Ban A (1271310492160,0) := (r 18 (c142 z) (r 39 (c138 z) (r 42 (c122 z) (r 19 (r 41 (r 43 (c265 z) (c331 z)) (c153 z)) (c149 z)))))
lemma c774 : Ban A (446676640256,8589934592) := (r 10 (c79 z) (r 40 (r 17 (c773 z) (r 11 (r 12 (c103 z) (r 43 (r 34 (c97 z) (r 18 (r 16 (c126 z) (r 39 (c250 z) (c135 z))) (c141 z))) (c475 z))) (c86 z))) (c90 z)))
lemma c775 : Ban A (34359747072,4406636462080) := (r 15 (r 37 (r 38 (c774 z) (r 16 (r 17 (c132 z) (r 39 (c136 z) (c179 z))) (c131 z))) (c121 z)) (c119 z))
lemma c776 : Ban A (171798733312,1099511824384) := (r 18 (r 39 (r 21 (c0 z) (r 41 (c152 z) (r 43 (c250 z) (c167 z)))) (c135 z)) (c143 z))
lemma c777 : Ban A (34359747072,4398046531584) := (r 15 (r 37 (r 32 (c106 z) (r 33 (r 38 (c128 z) (r 10 (r 40 (c89 z) (r 16 (c124 z) (r 17 (r 11 (c85 z) (r 34 (r 18 (c140 z) (r 39 (c138 z) (r 19 (r 41 (r 43 (c265 z) (c493 z)) (c153 z)) (c149 z)))) (c94 z))) (c776 z)))) (c84 z))) (c775 z))) (c121 z)) (c119 z))
lemma c778 : Ban A (34359910912,687195291648) := (r 16 (r 18 (r 43 (c232 z) (c573 z)) (c149 z)) (c137 z))
lemma c779 : Ban A (0,1236952485888) := (r 21 (c0 z) (r 11 (r 34 (r 43 (c97 z) (c165 z)) (c147 z)) (c209 z)))
lemma c780 : Ban A (34359910912,137440530432) := (r 39 (r 21 (c0 z) (r 41 (r 18 (c152 z) (r 16 (c134 z) (r 40 (r 34 (c144 z) (r 11 (r 10 (c87 z) (r 33 (c91 z) (c234 z))) (c94 z))) (c779 z)))) (c164 z))) (c778 z))
lemma c781 : Ban A (4432406290944,1576960) := (r 37 (c122 z) (r 17 (c780 z) (r 16 (r 39 (r 21 (c0 z) (r 41 (r 18 (c152 z) (r 34 (r 40 (r 43 (c203 z) (c165 z)) (c143 z)) (c141 z))) (c164 z))) (c139 z)) (c133 z))))
lemma c782 : Ban A (1236950646784,1576960) := (r 39 (c136 z) (r 18 (r 34 (c146 z) (r 11 (r 10 (c87 z) (r 17 (c132 z) (r 33 (c91 z) (r 21 (c0 z) (c208 z))))) (c94 z))) (c149 z)))
lemma c783 : Ban A (1271310328320,1609728) := (r 16 (c782 z) (r 33 (r 11 (c91 z) (r 38 (r 21 (c0 z) (r 43 (r 34 (c187 z) (c94 z)) (c165 z))) (c127 z))) (c125 z)))
lemma c784 : Ban A (34359747072,1099511726080) := (r 38 (r 10 (c79 z) (r 11 (r 43 (r 34 (c97 z) (r 17 (r 18 (r 33 (c205 z) (c125 z)) (c147 z)) (c145 z))) (c573 z)) (c88 z))) (c127 z))
lemma c785 : Ban A (34363933184,68719493120) := (r 12 (c476 z) (r 13 (r 42 (r 20 (c162 z) (r 19 (c160 z) (r 15 (c781 z) (r 37 (r 40 (c783 z) (r 16 (r 17 (c132 z) (r 39 (c136 z) (r 21 (c0 z) (r 11 (r 34 (r 0 (c1 z) (r 1 (r 43 (c97 z) (c570 z)) (c8 z))) (c145 z)) (c189 z))))) (c784 z))) (c117 z))))) (c777 z)) (c111 z)))
lemma c786 : Ban A (4260352,1099511640064) := (r 32 (r 10 (c77 z) (r 33 (r 15 (c124 z) (r 11 (r 35 (r 43 (r 34 (c97 z) (r 17 (r 37 (c132 z) (r 42 (r 19 (c160 z) (r 20 (c162 z) (r 38 (c81 z) (r 21 (c0 z) (c251 z))))) (c123 z))) (c145 z))) (c573 z)) (c104 z)) (c88 z))) (c90 z))) (c102 z))
lemma c787 : Ban A (4260352,1099511635968) := (r 12 (r 43 (r 11 (c95 z) (r 10 (r 34 (c99 z) (r 17 (r 18 (r 33 (c180 z) (c92 z)) (c147 z)) (c145 z))) (c88 z))) (c675 z)) (c786 z))
lemma c788 : Ban A (1133875757056,21474846720) := (r 21 (c0 z) (r 0 (c1 z) (r 18 (c142 z) (r 28 (c4 z) (r 39 (c134 z) (r 19 (r 42 (c160 z) (c235 z)) (c149 z)))))))
lemma c789 : Ban A (4980736,0) := (r 20 (c156 z) (r 21 (c0 z) (r 41 (c150 z) (c164 z))))
lemma c790 : Ban A (278528,1703936) := (r 42 (r 37 (c120 z) (r 39 (r 21 (c0 z) (r 41 (c152 z) (c164 z))) (c139 z))) (c159 z))
lemma c791 : Ban A (1133875646464,8192) := (r 21 (c0 z) (r 0 (c1 z) (r 43 (r 11 (c95 z) (r 34 (c99 z) (r 32 (c105 z) (r 17 (c788 z) (r 18 (r 19 (c789 z) (r 28 (c4 z) (r 20 (r 41 (c166 z) (r 42 (c162 z) (c210 z))) (c790 z)))) (c141 z)))))) (c629 z))))
lemma c792 : Ban A (1103811904000,528384) := (r 43 (r 41 (c166 z) (r 18 (r 34 (c146 z) (r 11 (r 39 (r 37 (c136 z) (r 42 (c162 z) (r 15 (c177 z) (c123 z)))) (c155 z)) (c94 z))) (c151 z))) (c475 z))
lemma c793 : Ban A (1103810871808,528384) := (r 10 (c77 z) (r 20 (c792 z) (r 42 (r 15 (c118 z) (r 37 (c782 z) (r 38 (c81 z) (r 21 (c0 z) (c251 z))))) (c159 z))))
lemma c794 : Ban A (1103806693888,0) := (r 10 (c77 z) (r 11 (c177 z) (r 33 (c124 z) (c86 z))))
lemma c795 : Ban A (34364015104,8192) := (r 40 (r 12 (c791 z) (r 32 (r 19 (r 15 (c794 z) (r 38 (c81 z) (r 33 (r 11 (c91 z) (r 34 (r 42 (c160 z) (r 37 (r 20 (c156 z) (r 21 (c0 z) (r 41 (c182 z) (c164 z)))) (c123 z))) (c94 z))) (c129 z)))) (c793 z)) (c102 z))) (c787 z))
lemma c796 : Ban A (34364456960,4402341486592) := (r 21 (c0 z) (r 0 (c1 z) (r 12 (r 20 (c156 z) (r 43 (r 11 (c95 z) (r 18 (c789 z) (r 28 (c4 z) (r 34 (c99 z) (r 41 (r 39 (c154 z) (c235 z)) (c164 z)))))) (c165 z))) (c102 z))))
lemma c797 : Ban A (34363949568,40960) := (r 21 (c0 z) (r 0 (c1 z) (r 16 (c795 z) (r 38 (r 32 (c81 z) (r 12 (r 43 (r 11 (c95 z) (r 33 (r 42 (c745 z) (r 19 (c796 z) (r 28 (c4 z) (r 34 (c99 z) (r 20 (r 41 (c166 z) (c210 z)) (c159 z)))))) (c125 z))) (c535 z)) (c102 z))) (c127 z)))))
lemma c798 : Ban A (0,4535486054400) := (r 17 (r 20 (r 43 (r 41 (c166 z) (r 18 (r 34 (c140 z) (r 40 (c142 z) (c183 z))) (c151 z))) (c493 z)) (c159 z)) (c133 z))
lemma c799 : Ban A (71303364,0) := (r 29 (c55 z) (r 4 (r 24 (c35 z) (r 21 (c0 z) (r 0 (c1 z) (r 30 (c399 z) (r 1 (r 25 (c772 z) (r 9 (r 3 (c31 z) (r 23 (r 35 (r 28 (c4 z) (r 5 (r 36 (c39 z) (r 14 (r 13 (c108 z) (r 16 (c795 z) (r 15 (r 37 (c116 z) (r 42 (c118 z) (r 19 (r 20 (c156 z) (r 39 (r 41 (c154 z) (c164 z)) (c137 z))) (c798 z)))) (c797 z)))) (c785 z))) (c50 z))) (c11 z)) (c423 z))) (c764 z))) (c18 z)))))) (c766 z)))
lemma c800 : Ban A (33554564,603979777) := (r 31 (c25 z) (r 8 (r 3 (c21 z) (r 1 (c463 z) (r 23 (c61 z) (c6 z)))) (c74 z)))
lemma c801 : Ban A (4194308,134217728) := (r 29 (c771 z) (r 7 (r 21 (c0 z) (r 0 (c1 z) (r 6 (r 26 (c799 z) (r 25 (c800 z) (r 28 (c4 z) (r 5 (r 4 (r 36 (c39 z) (r 14 (r 9 (r 24 (r 31 (c335 z) (r 30 (c399 z) (r 23 (r 1 (c465 z) (c653 z)) (c417 z)))) (c334 z)) (c764 z)) (c115 z))) (c768 z)) (c50 z))))) (c58 z)))) (c60 z)))
lemma c802 : Ban A (176161362,2147483656) := (r 26 (c225 z) (c463 z))
lemma c803 : Ban A (4194308,0) := (r 27 (r 9 (r 4 (r 5 (c37 z) (r 21 (c0 z) (r 28 (c4 z) (r 6 (r 25 (r 7 (c53 z) (r 0 (c1 z) (r 23 (r 31 (c25 z) (r 3 (c21 z) (r 1 (c802 z) (r 29 (c771 z) (r 30 (c511 z) (r 24 (r 26 (c35 z) (r 36 (c41 z) (c217 z))) (c18 z))))))) (c412 z)))) (c50 z)) (c48 z))))) (c768 z)) (c764 z)) (c801 z))
lemma c804 : Ban A (100663360,3489660946) := (r 5 (c45 z) (r 27 (r 7 (c53 z) (r 36 (r 13 (c112 z) (r 14 (c114 z) (r 29 (c380 z) (c244 z)))) (c40 z))) (c38 z)))
lemma c805 : Ban A (34359738880,536870978) := (r 27 (r 5 (c527 z) (r 2 (r 7 (r 23 (r 8 (c61 z) (r 31 (r 25 (c25 z) (c46 z)) (c74 z))) (c12 z)) (c56 z)) (c521 z))) (c58 z))
lemma c806 : Ban A (512,4222976) := (r 32 (r 10 (c77 z) (r 38 (c81 z) (r 21 (c0 z) (c298 z)))) (c102 z))
lemma c807 : Ban A (8589939712,0) := (r 43 (r 34 (c99 z) (r 40 (c89 z) (r 17 (r 18 (c180 z) (c147 z)) (c145 z)))) (c675 z))
lemma c808 : Ban A (0,4681514500096) := (r 16 (r 37 (r 39 (c136 z) (c179 z)) (c121 z)) (c131 z))
lemma c809 : Ban A (68786848256,274882117632) := (r 13 (c112 z) (r 12 (r 43 (r 11 (c95 z) (r 35 (r 32 (c105 z) (r 10 (r 33 (c807 z) (r 40 (r 17 (c142 z) (r 15 (r 42 (r 37 (c122 z) (r 39 (c288 z) (c139 z))) (c808 z)) (c129 z))) (c92 z))) (c84 z))) (c671 z))) (c675 z)) (c806 z)))
lemma c810 : Ban A (68786586112,274882117632) := (r 13 (c112 z) (r 12 (r 35 (r 32 (c105 z) (r 10 (r 18 (c809 z) (r 43 (r 34 (c99 z) (r 40 (r 33 (c89 z) (r 16 (r 17 (r 37 (c132 z) (r 39 (c134 z) (r 19 (r 41 (r 42 (c314 z) (c121 z)) (c153 z)) (c149 z)))) (c141 z)) (c131 z))) (c147 z))) (c675 z))) (c84 z))) (c671 z)) (c806 z)))
lemma c811 : Ban A (4638631789056,17180131328) := (r 17 (r 39 (c138 z) (r 19 (r 41 (r 43 (c314 z) (c552 z)) (c153 z)) (c149 z))) (c141 z))
lemma c812 : Ban A (117440516,2) := (r 3 (c21 z) (r 9 (r 4 (c35 z) (r 30 (c19 z) (r 22 (c767 z) (r 35 (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 31 (c25 z) (r 6 (c804 z) (r 29 (r 8 (c69 z) (r 7 (r 27 (c59 z) (r 36 (r 14 (c534 z) (r 38 (r 10 (c79 z) (r 13 (c112 z) (r 12 (r 43 (r 11 (c95 z) (r 33 (r 16 (c130 z) (r 15 (c128 z) (r 42 (r 37 (r 34 (c99 z) (r 18 (r 40 (r 17 (c142 z) (r 39 (c288 z) (c135 z))) (c88 z)) (c811 z))) (c117 z)) (c119 z)))) (c86 z))) (c675 z)) (c806 z)))) (c810 z))) (c42 z))) (c564 z))) (c805 z)))))) (c8 z)) (c667 z))))) (c756 z)))
lemma c813 : Ban A (100663300,2) := (r 24 (c812 z) (r 3 (c21 z) (r 22 (c803 z) (r 35 (r 23 (r 30 (r 8 (c67 z) (r 31 (c25 z) (r 29 (r 6 (c705 z) (r 7 (c65 z) (r 27 (r 4 (r 0 (r 21 (c0 z) (r 28 (c2 z) (c364 z))) (c8 z)) (c30 z)) (c54 z)))) (c74 z)))) (c18 z)) (c12 z)) (c671 z)))))
lemma c814 : Ban A (637534738,3225419776) := (r 8 (c69 z) (r 7 (r 24 (c35 z) (r 0 (c509 z) (r 35 (r 23 (c200 z) (c10 z)) (c671 z)))) (c551 z)))
lemma c815 : Ban A (100663300,0) := (r 3 (c21 z) (r 1 (r 24 (c13 z) (r 4 (r 9 (r 22 (c803 z) (r 31 (c25 z) (r 30 (c15 z) (r 29 (c814 z) (r 35 (r 36 (r 5 (c39 z) (r 13 (c112 z) (r 14 (c114 z) (r 27 (c41 z) (c176 z))))) (c562 z)) (c671 z)))))) (c756 z)) (c30 z))) (c813 z)))
lemma c816 : Ban A (67108886,0) := (r 30 (c15 z) (r 3 (c31 z) (r 9 (r 25 (c815 z) (r 31 (r 8 (c71 z) (r 24 (c13 z) (r 0 (c509 z) (r 22 (c803 z) (r 28 (r 29 (c75 z) (r 35 (r 23 (c517 z) (c10 z)) (c669 z))) (c3 z)))))) (c28 z))) (c729 z))))
lemma c817 : Ban A (67108884,0) := (r 1 (c816 z) (r 3 (c31 z) (r 9 (r 25 (c815 z) (r 31 (r 29 (c75 z) (r 24 (c35 z) (r 30 (r 23 (c511 z) (r 22 (c803 z) (r 35 (c12 z) (c652 z)))) (c18 z)))) (c28 z))) (c744 z))))
lemma c818 : Ban A (68786586112,4194304) := (r 14 (c114 z) (r 38 (r 10 (c79 z) (r 13 (c112 z) (r 12 (r 43 (r 11 (c95 z) (r 33 (r 16 (c130 z) (r 35 (r 15 (c128 z) (r 42 (r 37 (r 34 (c99 z) (r 18 (r 40 (r 17 (c142 z) (r 39 (c288 z) (c135 z))) (c88 z)) (c811 z))) (c117 z)) (c119 z))) (c671 z))) (c86 z))) (c675 z)) (c806 z)))) (c810 z)))
lemma c819 : Ban A (67108868,536870912) := (r 21 (c0 z) (r 25 (c815 z) (r 4 (c817 z) (r 9 (r 22 (c803 z) (r 36 (c818 z) (r 27 (r 28 (r 0 (c2 z) (r 35 (r 1 (r 24 (c13 z) (r 5 (r 6 (c47 z) (r 7 (r 23 (r 8 (c61 z) (r 31 (r 30 (c15 z) (c432 z)) (c74 z))) (c10 z)) (c56 z))) (c40 z))) (c8 z)) (c667 z))) (c350 z)) (c42 z)))) (c764 z)))))
lemma c820 : Ban A (67108868,0) := (r 25 (c815 z) (r 9 (r 29 (r 31 (c75 z) (r 3 (r 4 (c817 z) (r 22 (c803 z) (r 36 (c818 z) (r 5 (r 27 (r 7 (c59 z) (r 8 (c69 z) (r 1 (c551 z) (r 6 (c57 z) (r 35 (r 23 (r 28 (r 30 (c201 z) (c582 z)) (c52 z)) (c12 z)) (c658 z)))))) (c42 z)) (c40 z))))) (c28 z))) (c819 z)) (c764 z)))
lemma c821 : Ban A (0,68786585616) := (r 3 (r 5 (r 13 (r 14 (r 24 (r 27 (c175 z) (c42 z)) (c36 z)) (c115 z)) (c113 z)) (c40 z)) (c32 z))
lemma c822 : Ban A (274878169088,4398050841600) := (r 19 (r 39 (c148 z) (r 21 (c0 z) (r 33 (r 16 (c130 z) (c135 z)) (c237 z)))) (c161 z))
lemma c823 : Ban A (309237932544,4325376) := (r 12 (c103 z) (r 10 (c79 z) (r 42 (r 37 (c120 z) (r 39 (r 43 (c264 z) (c499 z)) (c139 z))) (c822 z))))
lemma c824 : Ban A (309237932544,4194304) := (r 10 (c79 z) (r 17 (r 43 (r 33 (c205 z) (r 40 (c142 z) (c90 z))) (c499 z)) (c823 z)))
lemma c825 : Ban A (34360140288,274877906944) := (r 32 (c106 z) (r 10 (r 12 (c103 z) (r 34 (c140 z) (r 11 (r 33 (c85 z) (r 15 (r 16 (r 43 (c232 z) (c573 z)) (c131 z)) (c129 z))) (c94 z)))) (c84 z)))
lemma c826 : Ban A (311296,4325376) := (r 37 (c116 z) (r 39 (r 19 (c148 z) (r 42 (c118 z) (c161 z))) (c139 z)))
lemma c827 : Ban A (34360025600,4194304) := (r 38 (c824 z) (r 17 (c825 z) (r 12 (c103 z) (r 32 (c106 z) (r 10 (r 15 (c826 z) (r 33 (r 11 (c85 z) (r 40 (c89 z) (r 16 (r 42 (r 37 (c120 z) (r 39 (r 43 (c264 z) (c499 z)) (c139 z))) (c702 z)) (c127 z)))) (c129 z))) (c84 z))))))
lemma c828 : Ban A (1425929150976,0) := (r 10 (c79 z) (r 12 (c103 z) (r 43 (r 11 (c97 z) (r 33 (c187 z) (c86 z))) (c475 z))))
lemma c829 : Ban A (34359747072,393216) := (r 32 (c106 z) (r 34 (r 40 (r 38 (c828 z) (r 10 (r 33 (c89 z) (r 15 (r 16 (r 12 (c103 z) (r 43 (c203 z) (c475 z))) (c131 z)) (c129 z))) (c84 z))) (c143 z)) (c141 z)))
lemma c830 : Ban A (132096,4672928874496) := (r 20 (r 19 (r 43 (r 41 (c166 z) (r 39 (r 16 (c134 z) (r 33 (r 40 (c89 z) (c717 z)) (c131 z))) (c153 z))) (c468 z)) (c161 z)) (c163 z))
lemma c831 : Ban A (34359763456,274882101248) := (r 18 (c827 z) (r 32 (c106 z) (r 10 (r 17 (r 42 (r 15 (c118 z) (r 16 (r 39 (c134 z) (r 19 (r 41 (r 43 (c289 z) (c499 z)) (c153 z)) (c149 z))) (c127 z))) (c830 z)) (c829 z)) (c84 z))))
lemma c832 : Ban A (34359828992,294912) := (r 17 (r 37 (c132 z) (r 39 (c134 z) (r 19 (r 41 (r 43 (r 42 (c289 z) (c123 z)) (c499 z)) (c153 z)) (c149 z)))) (c829 z))
lemma c833 : Ban A (309237670400,294912) := (r 16 (c832 z) (r 33 (r 40 (r 11 (c91 z) (r 12 (c103 z) (r 34 (c828 z) (c94 z)))) (c784 z)) (c125 z)))
lemma c834 : Ban A (34359763456,4194304) := (r 38 (r 10 (c79 z) (r 12 (c103 z) (r 18 (c827 z) (r 15 (r 16 (c126 z) (r 33 (c128 z) (r 37 (c116 z) (r 42 (c118 z) (r 21 (c0 z) (c256 z)))))) (c833 z))))) (c831 z))
lemma c835 : Ban A (536871424,68790779904) := (r 14 (r 13 (r 35 (c834 z) (r 6 (r 28 (r 5 (c47 z) (r 27 (c57 z) (c44 z))) (c630 z)) (c665 z))) (c113 z)) (c115 z))
lemma c836 : Ban A (69256348160,34363932672) := (r 25 (c712 z) (r 31 (c75 z) (r 2 (r 3 (r 4 (r 23 (r 28 (r 6 (r 7 (c55 z) (r 8 (c69 z) (r 30 (c226 z) (c64 z)))) (c665 z)) (c630 z)) (c652 z)) (c667 z)) (c28 z)) (c26 z))))
lemma c837 : Ban A (536870916,128) := (r 22 (c771 z) (r 9 (r 31 (c75 z) (r 26 (c820 z) (r 36 (r 35 (r 8 (c69 z) (r 24 (c564 z) (r 4 (r 5 (c39 z) (r 3 (r 25 (c21 z) (r 23 (r 30 (r 28 (c226 z) (c50 z)) (c64 z)) (c62 z))) (c34 z))) (c36 z)))) (c836 z)) (c835 z)))) (c764 z)))
lemma c838 : Ban A (68719476740,268435520) := (r 25 (r 3 (c21 z) (r 26 (c815 z) (r 4 (r 5 (c39 z) (c48 z)) (c32 z)))) (c52 z))
lemma c839 : Ban A (536870916,0) := (r 21 (c0 z) (r 22 (c771 z) (r 9 (r 26 (c820 z) (r 36 (r 7 (r 6 (c55 z) (r 28 (r 0 (c2 z) (r 35 (r 1 (r 24 (c13 z) (r 4 (r 5 (c39 z) (r 25 (c171 z) (c46 z))) (c36 z))) (c8 z)) (c836 z))) (c838 z))) (c837 z)) (c835 z))) (c764 z))))
lemma c840 : Ban A (6,0) := (r 24 (c13 z) (r 26 (c820 z) (r 4 (r 29 (c839 z) (r 22 (c803 z) (r 35 (r 9 (r 14 (r 13 (c834 z) (c519 z)) (c550 z)) (c764 z)) (c669 z)))) (c36 z))))
lemma c841 : Ban A (4,0) := (r 1 (c840 z) (r 29 (c839 z) (r 22 (c803 z) (r 35 (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 26 (c820 z) (r 23 (r 9 (r 30 (c511 z) (r 4 (r 24 (r 14 (r 13 (c834 z) (c510 z)) (c571 z)) (c18 z)) (c572 z))) (c764 z)) (c12 z))))) (c8 z)) (c669 z)))))
lemma c842 : Ban A (34359738896,4202496) := (r 14 (c519 z) (r 36 (r 26 (c818 z) (c109 z)) (c111 z)))
lemma c843 : Ban A (16,24576) := (r 26 (r 3 (c31 z) (r 36 (r 5 (c39 z) (r 24 (c35 z) (r 27 (c41 z) (c176 z)))) (c111 z))) (c109 z))
lemma c844 : Ban A (34359738896,8192) := (r 14 (r 22 (r 16 (c795 z) (r 15 (r 37 (c116 z) (r 42 (c118 z) (r 19 (r 20 (c156 z) (r 21 (c0 z) (r 39 (r 41 (c154 z) (c164 z)) (c137 z)))) (c798 z)))) (c797 z))) (c842 z)) (c843 z))
lemma c845 : Ban A (34363949568,8192) := (r 16 (c795 z) (r 15 (r 37 (c116 z) (r 42 (c118 z) (r 19 (r 20 (c156 z) (r 21 (c0 z) (r 39 (r 41 (c154 z) (c164 z)) (c137 z)))) (c798 z)))) (c797 z)))
lemma c846 : Ban A (34359755264,8192) := (r 22 (c845 z) (r 29 (r 2 (c841 z) (r 4 (c844 z) (r 24 (c533 z) (r 26 (r 36 (c114 z) (r 31 (c75 z) (r 1 (r 8 (c69 z) (r 7 (c553 z) (c551 z))) (c14 z)))) (c36 z))))) (c531 z)))
lemma c847 : Ban A (8389122,16801808) := (r 26 (r 2 (c820 z) (r 30 (r 7 (c65 z) (r 36 (r 28 (c258 z) (r 29 (r 3 (r 25 (c381 z) (r 31 (c75 z) (c26 z))) (c30 z)) (c511 z))) (c111 z))) (c20 z))) (c36 z))
lemma c848 : Ban A (34359738880,8192) := (r 21 (c0 z) (r 14 (c846 z) (r 36 (r 26 (r 22 (r 28 (c4 z) (r 0 (c1 z) (r 1 (r 23 (r 4 (c844 z) (r 24 (r 3 (c33 z) (r 31 (r 29 (c75 z) (r 6 (r 8 (c71 z) (r 30 (c17 z) (r 7 (r 2 (c841 z) (r 25 (r 5 (c45 z) (r 27 (c53 z) (c38 z))) (c22 z))) (c64 z)))) (c524 z))) (c385 z))) (c847 z))) (c10 z)) (c8 z)))) (c818 z)) (c109 z)) (c111 z))))
lemma c849 : Ban A (34363933184,16384) := (r 12 (c476 z) (r 13 (r 42 (r 20 (c162 z) (r 19 (c160 z) (r 15 (c781 z) (r 37 (r 40 (c783 z) (r 16 (r 17 (c132 z) (r 39 (c136 z) (r 21 (c0 z) (r 11 (r 34 (r 0 (c1 z) (r 1 (r 43 (c97 z) (c570 z)) (c8 z))) (c145 z)) (c189 z))))) (c784 z))) (c117 z))))) (c777 z)) (c848 z)))
lemma c850 : Ban A (34376516096,536887296) := (r 2 (c841 z) (r 1 (r 22 (c849 z) (r 3 (c568 z) (r 31 (r 8 (c71 z) (r 0 (c532 z) (r 13 (r 12 (c103 z) (r 42 (r 28 (c706 z) (c3 z)) (c777 z))) (c848 z)))) (c24 z)))) (c521 z)))
lemma c851 : Ban A (34376516096,16400) := (r 29 (r 22 (c849 z) (r 31 (c75 z) (r 8 (c69 z) (r 7 (r 27 (c59 z) (r 5 (r 2 (c841 z) (r 25 (r 28 (c49 z) (r 0 (r 1 (c532 z) (r 23 (r 30 (c65 z) (c16 z)) (c12 z))) (c3 z))) (c26 z))) (c38 z))) (c564 z))))) (c850 z))
lemma c852 : Ban A (34359738880,16400) := (r 24 (c851 z) (r 13 (r 26 (r 36 (c112 z) (r 2 (c841 z) (r 1 (r 22 (c849 z) (r 7 (c559 z) (r 29 (r 31 (c75 z) (r 8 (c69 z) (c551 z))) (c560 z)))) (c14 z)))) (c36 z)) (c848 z)))
lemma c853 : Ban A (34896609794,16384) := (r 2 (c839 z) (r 31 (c75 z) (r 3 (r 4 (r 26 (c31 z) (r 22 (c849 z) (r 24 (c29 z) (c550 z)))) (c852 z)) (c24 z))))
lemma c854 : Ban A (34359738882,16384) := (r 29 (c853 z) (r 22 (c849 z) (r 24 (c850 z) (r 26 (r 36 (c818 z) (c562 z)) (c550 z)))))
lemma c855 : Ban A (34359738880,16384) := (r 1 (c854 z) (r 2 (c841 z) (r 30 (r 23 (r 29 (r 4 (r 24 (r 3 (c29 z) (r 26 (c35 z) (r 31 (c75 z) (c504 z)))) (c14 z)) (c852 z)) (c511 z)) (c12 z)) (c16 z))))
lemma c856 : Ban A (549454338,68786585600) := (r 31 (c75 z) (r 3 (r 4 (r 27 (r 5 (c37 z) (r 21 (c0 z) (r 28 (c4 z) (r 6 (c57 z) (c48 z))))) (c465 z)) (c469 z)) (c463 z)))
lemma c857 : Ban A (34359738880,0) := (r 13 (r 14 (r 36 (c110 z) (r 26 (c108 z) (r 4 (r 2 (c841 z) (r 22 (r 21 (c0 z) (r 0 (c1 z) (r 23 (r 1 (r 29 (c856 z) (r 30 (c511 z) (r 24 (r 3 (c29 z) (r 25 (r 31 (r 8 (c71 z) (r 7 (r 6 (c452 z) (r 28 (c4 z) (r 5 (r 27 (c37 z) (c58 z)) (c48 z)))) (c64 z))) (c463 z)) (c22 z))) (c20 z)))) (c8 z)) (c10 z)))) (c834 z))) (c821 z)))) (c855 z)) (c848 z))
lemma c858 : Ban A (68719477264,545259520) := (r 2 (c841 z) (r 27 (c41 z) (r 7 (r 6 (r 5 (c39 z) (r 21 (c0 z) (r 35 (c857 z) (r 22 (r 28 (c4 z) (r 25 (r 3 (c501 z) (r 0 (c1 z) (r 24 (c417 z) (r 31 (c611 z) (c24 z))))) (c50 z))) (c645 z))))) (c58 z)) (c60 z))))
lemma c859 : Ban A (16,16777224) := (r 26 (r 2 (c817 z) (r 1 (r 25 (r 30 (r 31 (c169 z) (c24 z)) (c20 z)) (c22 z)) (c14 z))) (c34 z))
lemma c860 : Ban A (4194816,68786585600) := (r 13 (r 14 (r 21 (c0 z) (r 35 (c857 z) (c320 z))) (c115 z)) (c113 z))
lemma c861 : Ban A (528,545259520) := (r 36 (c858 z) (r 2 (c841 z) (r 35 (c857 z) (r 22 (r 26 (r 3 (c31 z) (r 24 (c35 z) (c859 z))) (c860 z)) (c647 z)))))
lemma c862 : Ban A (512,553648144) := (r 26 (r 2 (c819 z) (r 30 (r 23 (c511 z) (r 35 (c857 z) (r 22 (r 21 (c0 z) (r 36 (c299 z) (r 5 (r 27 (r 28 (c4 z) (r 25 (r 6 (c45 z) (r 7 (c529 z) (c56 z))) (c350 z))) (c42 z)) (c40 z)))) (c647 z)))) (c20 z))) (c36 z))
lemma c863 : Ban A (512,545259520) := (r 2 (c841 z) (r 21 (c0 z) (r 35 (c857 z) (r 22 (r 0 (c1 z) (r 1 (r 4 (c861 z) (r 24 (r 30 (c17 z) (r 8 (r 31 (c71 z) (r 3 (r 6 (c417 z) (r 28 (c4 z) (r 36 (c524 z) (r 26 (c33 z) (c821 z))))) (c24 z))) (c68 z))) (c862 z))) (c6 z))) (c647 z)))))
lemma c864 : Ban A (512,536870912) := (r 23 (r 35 (c857 z) (r 1 (c11 z) (r 2 (c841 z) (r 30 (c511 z) (c16 z))))) (c863 z))
lemma c865 : Ban A (512,68719476736) := (r 2 (c841 z) (r 29 (r 31 (c75 z) (r 3 (r 35 (c857 z) (r 25 (r 22 (r 26 (r 1 (r 4 (c31 z) (r 27 (r 7 (c59 z) (r 8 (c69 z) (r 23 (c11 z) (c62 z)))) (c42 z))) (c383 z)) (c860 z)) (c712 z)) (c26 z))) (c24 z))) (c864 z)))
lemma c866 : Ban A (69256347648,343933185) := (r 30 (r 7 (r 24 (c365 z) (r 4 (r 5 (c39 z) (r 6 (c55 z) (c48 z))) (c36 z))) (c62 z)) (c68 z))
lemma c867 : Ban A (512,0) := (r 2 (c841 z) (r 29 (r 31 (c75 z) (r 3 (r 36 (r 35 (c857 z) (r 22 (r 21 (c0 z) (r 26 (c299 z) (r 28 (c4 z) (r 8 (c69 z) (r 0 (c1 z) (r 23 (r 1 (c11 z) (r 24 (r 4 (c29 z) (r 25 (r 6 (c380 z) (r 5 (r 30 (r 7 (c65 z) (r 27 (c43 z) (c54 z))) (c16 z)) (c48 z))) (c26 z))) (c14 z))) (c866 z))))))) (c836 z))) (c865 z)) (c24 z))) (c864 z)))
lemma c868 : Ban A (8388616,34359738384) := (r 9 (c867 z) (r 22 (r 2 (c768 z) (r 6 (c414 z) (r 1 (c11 z) (r 25 (c393 z) (r 21 (c0 z) (r 28 (c4 z) (c52 z))))))) (c667 z)))
lemma c869 : Ban A (34917580808,144) := (r 21 (c0 z) (r 0 (c1 z) (r 1 (r 30 (c17 z) (r 8 (r 9 (c69 z) (r 2 (c13 z) (r 31 (c73 z) (r 25 (r 27 (c470 z) (c358 z)) (c26 z))))) (c64 z))) (c8 z))))
lemma c870 : Ban A (8404994,4202496) := (r 0 (c5 z) (r 28 (r 35 (r 9 (c846 z) (r 12 (c680 z) (r 32 (r 10 (c684 z) (r 38 (r 40 (r 33 (c686 z) (r 42 (c679 z) (r 15 (c740 z) (c687 z)))) (c685 z)) (c80 z))) (c102 z)))) (c11 z)) (c3 z)))
lemma c871 : Ban A (279172907008,4535489662976) := (r 10 (c83 z) (r 16 (c126 z) (r 33 (c128 z) (r 21 (c0 z) (c256 z)))))
lemma c872 : Ban A (1133896581128,4398050717696) := (r 1 (c870 z) (r 9 (c846 z) (r 25 (c393 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 6 (r 37 (c116 z) (r 32 (r 38 (c871 z) (r 10 (r 33 (c89 z) (r 16 (r 2 (c757 z) (r 30 (r 8 (c67 z) (r 31 (r 11 (c87 z) (r 34 (r 19 (r 43 (c324 z) (c468 z)) (c161 z)) (c94 z))) (c72 z))) (c16 z))) (c131 z))) (c80 z))) (c102 z))) (c52 z)) (c50 z)))) (c8 z)))))
lemma c873 : Ban A (36524019721,128) := (r 25 (c27 z) (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 6 (r 13 (c103 z) (r 9 (c846 z) (r 32 (c105 z) (r 10 (r 23 (r 22 (c1 z) (r 1 (c870 z) (r 2 (c23 z) (r 30 (r 38 (c261 z) (c82 z)) (c16 z))))) (c415 z)) (c78 z))))) (c52 z)) (c50 z)))))
lemma c874 : Ban A (279172923392,4198400) := (r 10 (c83 z) (r 16 (c126 z) (r 33 (c128 z) (r 37 (c116 z) (r 42 (c118 z) (r 21 (c0 z) (c256 z)))))))
lemma c875 : Ban A (4435653165160,0) := (r 20 (c158 z) (r 21 (c0 z) (r 41 (r 43 (c252 z) (c165 z)) (c164 z))))
lemma c876 : Ban A (4435652640872,4194304) := (r 19 (c875 z) (r 20 (r 4 (c29 z) (r 43 (r 41 (c166 z) (r 18 (r 39 (c271 z) (c155 z)) (c151 z))) (c606 z))) (c157 z)))
lemma c877 : Ban A (1008269279336,0) := (r 17 (c138 z) (r 18 (c148 z) (r 34 (r 40 (r 21 (c0 z) (r 41 (c154 z) (r 43 (c303 z) (c167 z)))) (c143 z)) (c141 z))))
lemma c878 : Ban A (316779020392,4198400) := (r 15 (c874 z) (r 10 (c83 z) (r 42 (c876 z) (r 33 (r 16 (c130 z) (r 19 (r 37 (r 39 (c877 z) (r 17 (r 20 (r 9 (c81 z) (r 13 (c106 z) (r 43 (r 41 (c166 z) (r 18 (c326 z) (c153 z))) (c577 z)))) (c163 z)) (c135 z))) (c123 z)) (c161 z))) (c687 z)))))
lemma c879 : Ban A (8589950976,4672928616448) := (r 9 (c867 z) (r 10 (r 11 (c85 z) (r 40 (c89 z) (r 15 (c683 z) (r 16 (c702 z) (c127 z))))) (c80 z)))
lemma c880 : Ban A (69281513472,67109008) := (r 3 (r 35 (r 22 (c869 z) (r 9 (c867 z) (r 14 (r 13 (c110 z) (r 1 (c870 z) (r 25 (c393 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 5 (r 6 (r 2 (c757 z) (r 30 (r 8 (c67 z) (r 31 (r 42 (c876 z) (r 12 (c873 z) (r 32 (r 38 (c878 z) (r 33 (c879 z) (r 15 (r 16 (r 40 (c872 z) (r 11 (r 43 (r 34 (c97 z) (r 17 (r 18 (c317 z) (c147 z)) (c145 z))) (c675 z)) (c92 z))) (c131 z)) (c129 z)))) (c102 z)))) (c72 z))) (c16 z))) (c52 z)) (c50 z)))) (c8 z))))) (c601 z)))) (c868 z)) (c32 z))
lemma c881 : Ban A (69281513472,67108992) := (r 2 (c837 z) (r 4 (r 3 (c29 z) (r 5 (c39 z) (r 31 (r 8 (c73 z) (r 9 (c867 z) (r 27 (c41 z) (r 6 (r 25 (r 28 (c51 z) (c186 z)) (c22 z)) (c54 z))))) (c24 z)))) (c880 z)))
lemma c882 : Ban A (69264736256,83886080) := (r 4 (r 5 (c39 z) (r 9 (c867 z) (r 3 (r 2 (c839 z) (r 30 (r 8 (c67 z) (r 31 (r 25 (c27 z) (r 22 (c375 z) (r 1 (r 35 (r 14 (c760 z) (c601 z)) (c11 z)) (c14 z)))) (c72 z))) (c20 z))) (c34 z)))) (c36 z))
lemma c883 : Ban A (68727865346,71303168) := (r 35 (r 9 (c857 z) (r 14 (r 13 (c110 z) (c870 z)) (c601 z))) (c11 z))
lemma c884 : Ban A (69264736256,67108864) := (r 24 (r 7 (r 6 (c55 z) (r 21 (c0 z) (r 2 (c839 z) (r 30 (c65 z) (r 1 (r 22 (r 28 (c4 z) (r 25 (r 9 (c867 z) (r 3 (r 8 (c61 z) (r 31 (c27 z) (c72 z))) (c356 z))) (c52 z))) (c883 z)) (c16 z)))))) (c881 z)) (c882 z))
lemma c885 : Ban A (69260541952,67108864) := (r 9 (c867 z) (r 21 (c0 z) (r 0 (c1 z) (r 23 (c884 z) (r 35 (c10 z) (r 28 (c4 z) (r 8 (r 31 (c73 z) (r 1 (r 3 (r 25 (r 4 (c357 z) (r 27 (c470 z) (c358 z))) (c758 z)) (c463 z)) (c6 z))) (c866 z))))))))
lemma c886 : Ban A (69256347648,2415919120) := (r 9 (c867 z) (r 2 (c839 z) (r 25 (r 27 (r 5 (c43 z) (r 6 (c380 z) (c48 z))) (c358 z)) (c26 z))))
lemma c887 : Ban A (104723497234,1108101562368) := (r 11 (r 42 (c118 z) (r 43 (r 34 (c97 z) (r 17 (r 18 (c327 z) (c147 z)) (c145 z))) (c467 z))) (c92 z))
lemma c888 : Ban A (104723398930,283467841536) := (r 15 (r 16 (r 9 (c69 z) (r 10 (r 40 (r 11 (c87 z) (r 32 (r 12 (c105 z) (r 34 (r 13 (c106 z) (r 43 (c304 z) (c577 z))) (c94 z))) (c82 z))) (c887 z)) (c80 z))) (c131 z)) (c129 z))
lemma c889 : Ban A (379601306898,0) := (r 12 (c245 z) (r 13 (c110 z) (r 32 (c83 z) (c102 z))))
lemma c890 : Ban A (4502769959186,17180131328) := (r 17 (r 39 (c134 z) (r 19 (r 41 (r 2 (c15 z) (r 31 (c73 z) (r 43 (c270 z) (c615 z)))) (c153 z)) (c149 z))) (c141 z))
lemma c891 : Ban A (104723398930,8594128896) := (r 38 (r 10 (c889 z) (r 11 (r 2 (c15 z) (r 31 (c73 z) (r 43 (r 12 (c95 z) (r 9 (c69 z) (r 32 (r 15 (c740 z) (r 42 (r 16 (r 34 (c97 z) (r 18 (r 40 (r 17 (c142 z) (r 37 (c120 z) (r 39 (c295 z) (c139 z)))) (c90 z)) (c890 z))) (c125 z)) (c687 z))) (c78 z)))) (c615 z)))) (c86 z))) (c888 z))
lemma c892 : Ban A (4519950024978,137438953472) := (r 17 (c140 z) (r 39 (r 2 (c15 z) (r 31 (c73 z) (r 43 (c295 z) (c615 z)))) (c139 z)))
lemma c893 : Ban A (4511359844626,32768) := (r 37 (c120 z) (r 9 (c69 z) (r 38 (c745 z) (r 10 (r 11 (c85 z) (r 32 (r 12 (c105 z) (r 34 (r 18 (c892 z) (r 16 (r 40 (c89 z) (r 17 (r 39 (c134 z) (r 19 (r 41 (r 2 (c15 z) (r 31 (c73 z) (r 43 (c270 z) (c615 z)))) (c153 z)) (c149 z))) (c143 z))) (c127 z))) (c94 z))) (c82 z))) (c80 z)))))
lemma c894 : Ban A (405371109650,0) := (r 10 (c889 z) (r 2 (c15 z) (r 31 (c73 z) (r 43 (r 11 (c97 z) (r 40 (c280 z) (c88 z))) (c615 z)))))
lemma c895 : Ban A (388191240466,0) := (r 34 (c894 z) (r 9 (c69 z) (r 10 (c889 z) (r 32 (r 12 (c105 z) (r 11 (r 40 (c91 z) (r 17 (r 18 (r 2 (c15 z) (r 31 (c73 z) (r 43 (c308 z) (c615 z)))) (c147 z)) (c145 z))) (c94 z))) (c78 z)))))
lemma c896 : Ban A (103616102402,2420113408) := (r 4 (r 5 (c39 z) (r 6 (r 7 (c55 z) (r 0 (r 23 (c5 z) (r 8 (r 2 (c839 z) (r 25 (r 30 (r 33 (r 13 (c110 z) (r 9 (c846 z) (r 38 (c895 z) (r 32 (r 12 (c105 z) (r 42 (r 10 (r 40 (c89 z) (r 11 (c85 z) (r 15 (c701 z) (c893 z)))) (c80 z)) (c879 z))) (c82 z))))) (c891 z)) (c66 z)) (c26 z))) (c62 z))) (c3 z))) (c48 z))) (c886 z))
lemma c897 : Ban A (69256364040,12582912) := (r 35 (r 1 (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 31 (r 25 (c27 z) (r 6 (r 7 (c55 z) (r 8 (c73 z) (c62 z))) (c52 z))) (c896 z)))) (c10 z)) (c12 z)) (c652 z))
lemma c898 : Ban A (69256347648,67108864) := (r 23 (c884 z) (r 22 (c885 z) (r 9 (c867 z) (r 2 (c839 z) (r 35 (r 14 (r 3 (c897 z) (r 4 (r 5 (c39 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 6 (r 7 (c55 z) (r 8 (r 31 (c73 z) (c24 z)) (c62 z))) (c48 z)))) (c10 z))) (c32 z))) (c601 z)) (c641 z))))))
lemma c899 : Ban A (68786585616,0) := (r 3 (c31 z) (r 5 (c39 z) (r 13 (c112 z) (r 14 (c114 z) (r 24 (c35 z) (r 27 (c41 z) (c176 z)))))))
lemma c900 : Ban A (34930163714,24848) := (r 2 (c528 z) (r 9 (c848 z) (r 21 (c0 z) (r 31 (r 3 (c27 z) (r 24 (r 0 (c532 z) (r 28 (r 22 (c4 z) (r 30 (c17 z) (r 7 (r 27 (c59 z) (r 26 (c599 z) (c109 z))) (c64 z)))) (c301 z))) (c30 z))) (c72 z)))))
lemma c901 : Ban A (103616086017,64) := (r 21 (c0 z) (r 28 (c2 z) (r 2 (c838 z) (r 9 (c857 z) (r 26 (r 4 (c899 z) (r 22 (c1 z) (r 5 (r 27 (c43 z) (c599 z)) (c48 z)))) (c898 z))))))
lemma c902 : Ban A (103649640448,0) := (r 2 (c839 z) (r 26 (r 4 (c899 z) (r 6 (c380 z) (r 0 (c901 z) (r 1 (r 13 (c112 z) (r 14 (c114 z) (r 8 (r 31 (c73 z) (r 3 (r 23 (r 30 (c67 z) (r 24 (c33 z) (c20 z))) (c10 z)) (c24 z))) (c900 z)))) (c8 z))))) (c898 z)))
lemma c903 : Ban A (71538049026,0) := (r 4 (c41 z) (r 5 (c43 z) (c592 z)))
lemma c904 : Ban A (103616086016,0) := (r 21 (c0 z) (r 2 (c839 z) (r 9 (c857 z) (r 26 (r 4 (c899 z) (r 25 (c902 z) (r 31 (r 3 (r 24 (c33 z) (r 1 (r 27 (c903 z) (r 22 (r 0 (c1 z) (r 13 (c112 z) (r 14 (c114 z) (r 28 (c4 z) (c301 z))))) (c599 z))) (c14 z))) (c22 z)) (c26 z)))) (c898 z)))))
lemma c905 : Ban A (69256347648,0) := (r 9 (c867 z) (r 26 (r 13 (c112 z) (r 14 (c114 z) (r 21 (c0 z) (r 35 (c904 z) (r 22 (r 12 (c416 z) (c104 z)) (c321 z)))))) (c898 z)))
lemma c906 : Ban A (541065216,16) := (r 2 (c768 z) (r 9 (c867 z) (r 36 (c905 z) (r 27 (r 6 (c57 z) (r 21 (c0 z) (r 28 (c4 z) (r 25 (r 3 (c470 z) (r 7 (c59 z) (r 31 (r 8 (c73 z) (c199 z)) (c24 z)))) (c52 z))))) (c42 z)))))
lemma c907 : Ban A (536870912,24) := (r 26 (r 2 (c820 z) (r 36 (c905 z) (r 27 (r 7 (c59 z) (r 31 (r 8 (c73 z) (r 9 (c867 z) (r 5 (r 25 (r 28 (c49 z) (c199 z)) (c22 z)) (c40 z)))) (c24 z))) (c42 z)))) (c32 z))
lemma c908 : Ban A (36138144034,0) := (r 9 (c69 z) (r 32 (c105 z) (r 10 (r 38 (c260 z) (c82 z)) (c78 z))))
lemma c909 : Ban A (319605981474,17179869184) := (r 12 (c908 z) (r 11 (r 40 (c91 z) (r 17 (r 18 (r 31 (c73 z) (r 4 (c37 z) (r 23 (c67 z) (r 3 (r 36 (c43 z) (r 26 (r 2 (c15 z) (r 43 (c325 z) (c588 z))) (c469 z))) (c391 z))))) (c147 z)) (c145 z))) (c94 z)))
lemma c910 : Ban A (319605981474,1024) := (r 34 (r 9 (c69 z) (r 32 (r 12 (c105 z) (r 13 (c106 z) (r 43 (r 11 (c97 z) (r 40 (c302 z) (c88 z))) (c577 z)))) (c78 z))) (c909 z))
lemma c911 : Ban A (5533696524578,137438953472) := (r 17 (c142 z) (r 39 (r 31 (c73 z) (r 4 (c37 z) (r 23 (c67 z) (r 3 (r 36 (c43 z) (r 26 (r 2 (c15 z) (r 43 (c272 z) (c588 z))) (c469 z))) (c391 z))))) (c139 z)))
lemma c912 : Ban A (315310997794,4194304) := (r 13 (c106 z) (r 36 (c43 z) (r 14 (r 12 (c105 z) (r 15 (c874 z) (r 10 (c83 z) (r 33 (c910 z) (r 42 (r 37 (c120 z) (r 40 (r 18 (c911 z) (r 16 (r 11 (r 9 (c69 z) (r 43 (r 34 (c97 z) (r 17 (r 39 (c134 z) (r 19 (r 41 (c253 z) (c153 z)) (c149 z))) (c141 z))) (c577 z))) (c86 z)) (c125 z))) (c90 z))) (c687 z)))))) (c111 z))))
lemma c913 : Ban A (1135649767714,274877906944) := (r 9 (c69 z) (r 10 (r 33 (c89 z) (r 15 (r 16 (r 11 (c87 z) (r 32 (r 12 (c105 z) (r 34 (r 43 (c323 z) (c475 z)) (c94 z))) (c82 z))) (c131 z)) (c129 z))) (c80 z)))
lemma c914 : Ban A (36138139938,283467841536) := (r 15 (r 16 (r 40 (c913 z) (r 11 (r 9 (c69 z) (r 32 (r 12 (c105 z) (r 13 (c106 z) (r 43 (r 34 (c97 z) (r 17 (r 18 (c318 z) (c147 z)) (c145 z))) (c577 z)))) (c82 z))) (c92 z))) (c131 z)) (c129 z))
lemma c915 : Ban A (4451364765986,137438953472) := (r 17 (c140 z) (r 39 (r 31 (c73 z) (r 4 (c37 z) (r 23 (c67 z) (r 3 (r 36 (c43 z) (r 26 (r 2 (c15 z) (r 43 (c272 z) (c588 z))) (c469 z))) (c391 z))))) (c139 z)))
lemma c916 : Ban A (536870912,16) := (r 2 (c839 z) (r 3 (r 36 (c905 z) (r 26 (r 24 (c33 z) (r 1 (r 5 (r 27 (r 7 (c59 z) (r 22 (c906 z) (r 6 (c57 z) (r 35 (r 9 (c867 z) (r 14 (r 23 (c688 z) (r 8 (r 31 (c73 z) (r 25 (r 30 (r 12 (c908 z) (r 13 (c108 z) (r 32 (r 38 (c912 z) (r 33 (r 42 (r 37 (c120 z) (r 10 (r 11 (c85 z) (r 34 (r 18 (c915 z) (r 40 (c913 z) (r 15 (c701 z) (r 16 (r 17 (r 39 (c134 z) (r 19 (r 41 (r 43 (c253 z) (c675 z)) (c153 z)) (c149 z))) (c143 z)) (c127 z))))) (c94 z))) (c80 z))) (c879 z)) (c914 z))) (c102 z)))) (c20 z)) (c26 z))) (c62 z))) (c575 z))) (c665 z))))) (c42 z)) (c40 z)) (c14 z))) (c469 z))) (c907 z)))
lemma c917 : Ban A (704643072,0) := (r 7 (c59 z) (r 4 (r 21 (c0 z) (r 5 (c37 z) (r 6 (c57 z) (r 28 (r 0 (c2 z) (r 2 (c837 z) (r 22 (c4 z) (r 35 (r 23 (r 1 (r 36 (c905 z) (r 9 (c867 z) (r 14 (r 26 (c688 z) (r 31 (r 8 (c73 z) (r 3 (c27 z) (r 24 (r 30 (c17 z) (c64 z)) (c34 z)))) (c607 z))) (c575 z)))) (c8 z)) (c10 z)) (c663 z))))) (c48 z))))) (c916 z)))
lemma c918 : Ban A (34393292944,68987912512) := (r 2 (c841 z) (r 9 (c857 z) (r 31 (r 3 (c27 z) (r 24 (r 0 (r 21 (c0 z) (r 22 (c1 z) (c610 z))) (c367 z)) (c611 z))) (c72 z))))
lemma c919 : Ban A (536871168,134217792) := (r 9 (c69 z) (r 7 (r 23 (c61 z) (r 30 (c63 z) (r 31 (c73 z) (c174 z)))) (c54 z)))
lemma c920 : Ban A (570425344,0) := (r 9 (c867 z) (r 27 (c917 z) (r 36 (c905 z) (r 5 (r 6 (c45 z) (r 8 (c919 z) (r 31 (r 3 (c27 z) (r 4 (r 7 (r 28 (c49 z) (r 0 (r 21 (c0 z) (r 35 (c918 z) (r 22 (c1 z) (c630 z)))) (c367 z))) (c54 z)) (c916 z))) (c72 z)))) (c44 z)))))
lemma c921 : Ban A (536871040,0) := (r 21 (c0 z) (r 6 (c55 z) (r 25 (c920 z) (r 28 (r 0 (c2 z) (r 4 (r 9 (c867 z) (r 22 (c375 z) (r 35 (r 23 (r 2 (c839 z) (r 3 (r 24 (c29 z) (r 30 (c65 z) (c20 z))) (c22 z))) (c10 z)) (c665 z)))) (c916 z))) (c52 z)))))
lemma c922 : Ban A (536870912,0) := (r 4 (r 9 (c867 z) (r 25 (c920 z) (r 22 (c375 z) (r 2 (c839 z) (r 3 (r 26 (c31 z) (r 36 (c905 z) (r 14 (r 1 (r 21 (c0 z) (r 35 (r 5 (r 7 (c921 z) (r 27 (c37 z) (r 6 (r 31 (r 8 (c73 z) (r 23 (r 0 (c5 z) (r 28 (c47 z) (c277 z))) (c62 z))) (c26 z)) (c54 z)))) (c760 z)) (c300 z))) (c673 z)) (c115 z)))) (c22 z)))))) (c916 z))
lemma c923 : Ban A (0,33554560) := (r 21 (c0 z) (r 29 (c922 z) (r 27 (r 28 (r 0 (c2 z) (r 9 (c867 z) (r 8 (r 2 (c841 z) (r 22 (c4 z) (r 35 (r 6 (r 4 (c625 z) (r 3 (r 23 (r 30 (c67 z) (r 24 (r 26 (c33 z) (c224 z)) (c20 z))) (c10 z)) (c22 z))) (c56 z)) (c668 z)))) (c70 z)))) (c343 z)) (c60 z))))
lemma c924 : Ban A (51539738792,262144) := (r 29 (c921 z) (r 9 (c857 z) (r 24 (r 26 (c33 z) (r 4 (c29 z) (r 36 (r 6 (r 8 (r 23 (c61 z) (r 0 (r 21 (c0 z) (r 22 (c1 z) (r 40 (c144 z) (r 43 (r 12 (c99 z) (r 11 (c97 z) (r 14 (r 33 (r 15 (c701 z) (r 10 (r 13 (c110 z) (r 32 (r 38 (c83 z) (r 16 (r 39 (c134 z) (r 19 (r 31 (r 41 (r 42 (c268 z) (c702 z)) (c153 z)) (c76 z)) (c149 z))) (c127 z))) (c102 z))) (c88 z))) (c92 z)) (c601 z)))) (c629 z))))) (c10 z))) (c70 z)) (c633 z)) (c469 z)))) (c333 z))))
lemma c925 : Ban A (1159641170088,0) := (r 29 (c921 z) (r 9 (c857 z) (r 10 (c89 z) (r 32 (r 13 (c106 z) (r 24 (r 26 (c33 z) (r 36 (r 8 (r 14 (r 31 (r 38 (r 43 (r 6 (c282 z) (c633 z)) (c629 z)) (c80 z)) (c76 z)) (c109 z)) (c70 z)) (c113 z))) (c333 z))) (c78 z)))))
lemma c926 : Ban A (1151051235496,0) := (r 29 (c921 z) (r 9 (c857 z) (r 24 (r 26 (c33 z) (r 4 (c29 z) (r 36 (r 6 (r 8 (r 23 (c61 z) (r 0 (r 21 (c0 z) (r 22 (c1 z) (r 14 (r 33 (c925 z) (r 43 (r 11 (c97 z) (r 10 (r 12 (c99 z) (r 13 (c110 z) (r 32 (r 38 (c83 z) (r 15 (r 16 (r 31 (c306 z) (c76 z)) (c131 z)) (c129 z))) (c102 z)))) (c86 z))) (c629 z))) (c601 z)))) (c10 z))) (c70 z)) (c633 z)) (c469 z)))) (c333 z))))
lemma c927 : Ban A (51539607720,262144) := (r 17 (c924 z) (r 40 (c926 z) (c143 z)))
lemma c928 : Ban A (51539607720,0) := (r 29 (c921 z) (r 9 (c857 z) (r 24 (r 26 (c33 z) (r 4 (c29 z) (r 36 (r 6 (r 8 (r 18 (r 31 (r 17 (c140 z) (r 23 (c61 z) (r 0 (r 21 (c0 z) (r 22 (c1 z) (r 14 (r 43 (r 12 (c99 z) (r 11 (c97 z) (r 40 (c926 z) (r 33 (r 15 (c701 z) (r 10 (r 13 (c110 z) (r 32 (r 38 (c83 z) (r 16 (r 42 (r 37 (c120 z) (r 39 (c293 z) (c139 z))) (c702 z)) (c127 z))) (c102 z))) (c88 z))) (c92 z))))) (c629 z)) (c601 z)))) (c10 z)))) (c76 z)) (c927 z)) (c70 z)) (c633 z)) (c469 z)))) (c333 z))))
lemma c929 : Ban A (34359738536,1099511628800) := (r 29 (c921 z) (r 9 (c857 z) (r 32 (r 13 (c106 z) (r 24 (r 26 (c33 z) (r 36 (r 8 (r 14 (r 34 (c928 z) (r 17 (r 18 (r 31 (r 33 (r 38 (r 43 (r 6 (c310 z) (c633 z)) (c629 z)) (c80 z)) (c90 z)) (c76 z)) (c147 z)) (c145 z))) (c109 z)) (c70 z)) (c113 z))) (c333 z))) (c78 z))))
lemma c930 : Ban A (34359738536,1099511627776) := (r 29 (c921 z) (r 9 (c857 z) (r 24 (r 26 (c33 z) (r 4 (c29 z) (r 36 (r 6 (r 8 (r 23 (c61 z) (r 0 (r 21 (c0 z) (r 22 (c1 z) (r 14 (r 10 (r 12 (c602 z) (r 13 (c110 z) (r 32 (r 34 (c928 z) (r 11 (r 15 (r 33 (c85 z) (r 38 (c740 z) (r 16 (r 17 (r 18 (r 31 (r 43 (c329 z) (c629 z)) (c76 z)) (c147 z)) (c145 z)) (c131 z)))) (c576 z)) (c94 z))) (c102 z)))) (c929 z)) (c601 z)))) (c10 z))) (c70 z)) (c633 z)) (c469 z)))) (c333 z))))
lemma c931 : Ban A (34360000680,0) := (r 29 (c921 z) (r 9 (c857 z) (r 24 (r 26 (c33 z) (r 4 (c29 z) (r 36 (r 6 (r 8 (r 31 (r 40 (r 17 (c142 z) (r 23 (c61 z) (r 0 (r 21 (c0 z) (r 22 (c1 z) (r 14 (r 15 (c826 z) (r 12 (c602 z) (r 34 (c928 z) (r 11 (r 10 (c87 z) (r 33 (c91 z) (r 42 (r 37 (c120 z) (r 39 (r 43 (c293 z) (c629 z)) (c139 z))) (c687 z)))) (c94 z))))) (c601 z)))) (c10 z)))) (c930 z)) (c76 z)) (c70 z)) (c633 z)) (c469 z)))) (c333 z))))
lemma c932 : Ban A (34359738536,0) := (r 29 (c921 z) (r 9 (c857 z) (r 24 (r 26 (c33 z) (r 8 (r 23 (c61 z) (r 0 (r 21 (c0 z) (r 22 (c1 z) (r 14 (r 4 (c29 z) (r 36 (r 12 (c602 z) (r 34 (c928 z) (r 11 (r 40 (r 33 (c91 z) (r 10 (c87 z) (r 38 (r 13 (c110 z) (r 32 (r 15 (c740 z) (r 6 (r 18 (c931 z) (r 16 (r 17 (r 39 (c134 z) (r 19 (r 31 (r 41 (r 43 (r 42 (c268 z) (c687 z)) (c629 z)) (c153 z)) (c76 z)) (c149 z))) (c141 z)) (c125 z))) (c633 z))) (c102 z))) (c80 z)))) (c930 z)) (c94 z)))) (c469 z))) (c601 z)))) (c10 z))) (c70 z))) (c333 z))))
lemma c933 : Ban A (0,33554432) := (r 29 (c922 z) (r 2 (c841 z) (r 3 (r 9 (c867 z) (r 7 (r 24 (r 26 (c33 z) (r 4 (c29 z) (r 36 (r 6 (r 28 (c644 z) (r 5 (r 8 (r 31 (r 21 (c0 z) (r 35 (c932 z) (r 22 (c218 z) (c630 z)))) (c26 z)) (c70 z)) (c50 z))) (c633 z)) (c469 z)))) (c333 z)) (c923 z))) (c22 z))))
lemma c934 : Ban A (0,35433480192) := (r 25 (r 9 (c867 z) (r 21 (c0 z) (r 29 (c922 z) (r 22 (r 28 (c4 z) (r 31 (r 3 (c27 z) (r 6 (c405 z) (r 36 (c524 z) (r 27 (r 0 (c1 z) (c349 z)) (c58 z))))) (c76 z))) (c668 z))))) (c933 z))
lemma c935 : Ban A (128,64) := (r 2 (c841 z) (r 9 (c867 z) (r 29 (c921 z) (r 8 (r 30 (c63 z) (r 24 (r 25 (r 31 (r 3 (c27 z) (r 35 (r 23 (c61 z) (r 0 (r 21 (c0 z) (r 28 (c2 z) (r 27 (r 1 (r 4 (r 22 (c1 z) (c610 z)) (c589 z)) (c12 z)) (c58 z)))) (c10 z))) (c934 z))) (c76 z)) (c933 z)) (c20 z))) (c70 z)))))
lemma c936 : Ban A (128,0) := (r 2 (c841 z) (r 25 (r 9 (c867 z) (r 29 (c921 z) (r 31 (r 3 (c27 z) (r 6 (r 5 (c45 z) (r 8 (r 23 (c61 z) (r 27 (c53 z) (r 28 (c51 z) (r 30 (c63 z) (c202 z))))) (c70 z))) (c935 z))) (c76 z)))) (c933 z)))
lemma c937 : Ban A (34359738368,4194304) := (r 9 (c857 z) (r 29 (c922 z) (r 8 (r 7 (c936 z) (r 6 (r 25 (r 28 (c51 z) (r 31 (r 2 (c841 z) (r 4 (c628 z) (r 27 (r 1 (c590 z) (r 23 (r 30 (c67 z) (c16 z)) (c12 z))) (c60 z)))) (c76 z))) (c933 z)) (c56 z))) (c70 z))))
lemma c938 : Ban A (34359738368,0) := (r 21 (c0 z) (r 22 (r 0 (c1 z) (r 9 (c857 z) (r 25 (r 28 (c4 z) (r 29 (c922 z) (r 7 (c936 z) (r 27 (r 36 (r 23 (r 6 (r 3 (c410 z) (r 31 (r 14 (c455 z) (r 13 (r 4 (c41 z) (r 26 (c112 z) (c32 z))) (c301 z))) (c76 z))) (c56 z)) (c10 z)) (c349 z)) (c60 z))))) (c933 z)))) (c937 z)))
lemma c939 : Ban A (0,0) := (r 25 (r 9 (c867 z) (r 29 (c922 z) (r 31 (r 3 (c27 z) (r 7 (c936 z) (r 6 (r 35 (c938 z) (r 22 (c409 z) (c668 z))) (c56 z)))) (c76 z)))) (c933 z))

lemma impossible : False := endBan (c939 z)
end Switched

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

lemma odd : probe (stars s) root pins (false,10) (false,15) = 1 := by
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

lemma pos : 0 < dimension s (false,10) := by
  let T := space (stars s) (false,10)
  let f := probe (stars s) root pins (false,10)
  have mem : f ∈ T := Submodule.subset_span ⟨root,pins,pins_mem,rfl⟩
  apply Module.finrank_pos_iff.mpr
  refine ⟨⟨⟨f,mem⟩,0,?_⟩⟩
  intro eq
  have e : f (false,15) = 0 := congrFun (congrArg Subtype.val eq) (false,15)
  exact one_ne_zero (odd.symm.trans e)

lemma blocked (H : V → E → Bool)
    (t : Flag.Turn (stars s) {((false,21),(true,13))} Prod.fst Prod.snd H) : False := by
  obtain ⟨A,hr,hc⟩ := extract t
  cases a : A (false,21)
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

end OP3440.Check22

open Finset OP3440.Cord OP3440.Trace in
theorem not_op3440_positive_rank_simple_switch :
    ∃ (n : ℕ) (_ : 3 ≤ n) (s : Bool → Fin n → Fin n) (z : Bool × Fin n) (u v : Fin n),
      Orders s ∧ 0 < dimension s z ∧
      (∀ b : Fin n → Bool, (∀ d, 2 ≤ (univ.filter fun i => b i=d).card) →
        (univ.filter fun e : Bool × Fin n => b e.2 ≠ b (s e.1 e.2)).card ≠ 4) ∧
      ∀ H, ¬ OP3440.Flag.Turn (stars s) {((false,u),(true,v))} Prod.fst Prod.snd H := by
  exact ⟨22,by decide,OP3440.Check22.s,(false,10),21,13,OP3440.Check22.orders,
    OP3440.Check22.pos,OP3440.Check22.simple,OP3440.Check22.blocked⟩
