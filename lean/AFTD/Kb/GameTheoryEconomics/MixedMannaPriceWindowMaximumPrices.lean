import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfBundlePrices
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_manna_price_window_maximum_prices

Topic: fair_division   Node: c084ce511f69

Provenance: helper lemma. OP-13, arXiv:1807.10684. Testing the relaxation of mixed_manna_price_window_static_prices that drops winner constraints and permits any subset of bidders. Experiments 85422, 85430, 85431, 85435.

The three additive rows (251,−472,0,−4,0,−8,1), (245,−287,55,−11,37,−62,0) and (251,−287,27,−685,27,−35,20) with 00 assignment 2210102 satisfy the price-window hypotheses, moving items 0 and 1 as the two pivots. There exists an EF1 Pareto-efficient allocation meeting the corner floors. Say that prices work if some assignment meets these floors, is EF1 with all rows equal to these prices, and for each agent every weakly preferred bundle costs at least its own price, strictly more on strict preference. No vector of maximum bids from any fixed nonempty subset of the three agents works, even allowing arbitrary ownership. Maximum bids from all three agents after multiplying row 1 by three do work, with preferences and floors still evaluated on the original rows.
-/

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 3800
namespace MannaBidSet
open Finset MixedManna MannaSplit MannaWindow
abbrev I := Fin 3
abbrev G := Fin 7
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![251,-472,0,-4,0,-8,1],![245,-287,55,-11,37,-62,0],![251,-287,27,-685,27,-35,20]]
def sets : Fin 7 → Finset I :=
  ![{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}]
def q : Fin 7 → G → ℤ :=
  ![![251,-472,0,-4,0,-8,1],
    ![245,-287,55,-11,37,-62,0],
    ![251,-287,27,-685,27,-35,20],
    ![251,-287,55,-4,37,-8,1],
    ![251,-287,27,-4,27,-8,20],
    ![251,-287,55,-11,37,-35,20],
    ![251,-287,55,-4,37,-8,20]]
def a : Corners 7 := fun r s => ![if r then 0 else 2,if s then 1 else 2,1,0,1,0,2]
def e : Alloc := ![1,2,2,1,2,1,0]
def p : G → ℤ := ![735,-287,165,-4,111,-8,20]
noncomputable def v (i : I) (t : G) : ℝ := u i t
noncomputable def bidQuote (k : Fin 7) (t : G) : ℝ := q k t
def bundleBill (r : G → ℤ) (B : Alloc) (i : I) := ∑ t ∈ allocation_bundle B i, r t
def bad (r : G → ℤ) (B : Alloc) (i j : I) :=
  bundleBill r B i < bundleBill r B j ∧ ∀ t : G,
    bundleBill r B i - (if B t = i then r t else 0) < bundleBill r B j - (if B t = j then r t else 0)
def need (r : G → ℤ) (B : Alloc) (i : I) (S : Finset G) :=
  (bundleBill (u i) B i ≤ ∑ t ∈ S, u i t → bundleBill r B i ≤ ∑ t ∈ S, r t) ∧
  (bundleBill (u i) B i < ∑ t ∈ S, u i t → bundleBill r B i < ∑ t ∈ S, r t)



def subtotal (r : G → ℤ) (B : Alloc) (i : I) :=
  (if B 0 = i then r 0 else 0) +
  (if B 1 = i then r 1 else 0) +
  (if B 2 = i then r 2 else 0) +
  (if B 3 = i then r 3 else 0) +
  (if B 4 = i then r 4 else 0) +
  (if B 5 = i then r 5 else 0) +
  (if B 6 = i then r 6 else 0)

theorem subtotal_eq (r : G → ℤ) (B : Alloc) (i : I) : subtotal r B i = bundleBill r B i := by
  unfold subtotal bundleBill allocation_bundle
  rw [sum_filter]
  simp [G,Fin.sum_univ_succ,add_assoc]


-- Each bundle has a seven-bit field, one bit per choice of bidders.
-- A zero bit above the floor is justified by one alternative bundle.
def candidates : I → ℕ :=
  ![253878514358324301011026402060900048545867346739948458461005414593106924619081586677692214062176116455626567699489504122641970646998925340707698259928461362706851576053132141525501910190985571182771517990004722658423001274887116189876676667236409134144731989688057,
    8255109836774275168196999434739325809524339016963038522985360214716581824320267007973069372328037690085859113530032358445848743570788111980880984325813269995615819736956999648726085567623389505361878397243747391725872817830838038435773169313718865534633888845179927914,
    289546083486137052830387945219524794345406060177257860077534083243181568313648830344117233616866105548439246287323620728761060551326874552084963852845657104422601226108182954132483735770585528415992332251677319360015971448497602602805255705230577778300]
def challenges : Fin 7 → I → ℕ :=
  ![![0,
    260035377315441992425279862020376390471294398749224858173344100661240107740892154400515090669980515755528902880182153633047197418303380954991196269449940315652713051216019053223032210823767643547931725636035423006329574709416163442833058432040333241393659532532420446871,
    25393331557778959276821114541849109426324673219036117399876868015600188868289342789760281950935602481271093175108085043509371573938374126157029345775077433516625767821093351940446479099982481499394371069969882162281438234300919731437329853713111],
    ![26655275957125149839204067670120417115448284596132454641123293923421126815510736134322622276177284416460853625664674282501856698364434868421593428636826365456161327795253295618588850027435000133904169810144040019513183449820381990613610773599744554321495868548587712,
    0,
    6415114477738391309789807601143164881003575831048756614752245228586157813544417026631326288872657403091664274863240452087975172552872654233922845532617732735297257977481907141657056092905642640061606880502672442739694997773552681266489157787813586942192],
    ![26655275957125149530057420540277495166930157347155710928764838911821620393577463326384212234097203571544515846406469669545067195956476742079748447484290015911030775543718736775020769603610152797590477325525079276387679122133750030719980525584145200115724606551097385,
    61912851935729863743750250275771016582024345622636400657003205658451259339773460555652014438108647958147810739209437793061605969354705787956873818145254421445968946739511649408841376643873253588394218309643326573964938689212910720809513562805798213076076979926949957276,
    0],
    ![16500135382792177826949188797508418658980844403271484766323776996152600148896692683057603447397326300326697357578456227626323899650106219627844972949159076131289801077905866913849069013298651333774466475151315039807837019503544439682407604249801554162637361073094656,
    66038083862601849741777750094981607460522820433369479483338894547690511835080084203631182533364926221750683575512988419223039876950604767190910229527719211450662206856664577417047714408798556037601600848081113511364665343258856673844735592160960469494115252988014493696,
    3702758669238416268132515364984954464325419374102662059321766847095144490198518999241023128749567347988474834854943574137939547993394036959554127512456383872515053550339866842260420479093612086671191692825433152235012831828504481243001608614070504652800],
    ![251910463859422562243499065610815552045509255595999994979720435049886608783704753215146513679394837588620637982633196366164923374843879172884303914531154447024509499491252954067877980877059152052665152363101630011525347977729019085228024781756934527701744892248064,
    94933253151803644398672883357745569669684834307019078831807399495719713723009721340373045056699808844472297949994502259582550573059829705073219810802811072323462315644775509502506882358327343228423157520332801098149727162702466595288456837653073124654165713859603595271,
    239029815972562468256103718394689498948051957175782491186811581693751731162385059367347607538837683357683857173360915464149377909027575469077445107397503315448547473343998556099590906699643184578439175158558250080806102484823897437482658859587496574976],
    ![8376022923325800420085761610151644988450337847741131478029380019037996206679365731779603764757117794303205048005184749247150985196879511626370401568378841391881595827512805039617793610369350866159780574682516552619192902644962944004033892486980219217188925388881920,
    99056492058580927638798986652263901727456022468313093764201063321237930929343023967071034057683975330712416593024382241121838049047685361267015376810665337876014149139513731085018418642377751446352020134092453480130878779747219992517260916597440927145588817761019101184,
    3702758675426333661845020131331056220111256932798623545153719068785905901677067593041404520270973714723819626364757554700165346319679602170110513460004925835769728374393230530590503390207684826015167042670172134422372735282987052852932842094906069483520],
    ![251910463859422562243499065610815552045509255595999994979720435049886608783704753215146513679394837588620637982633196366164923374843879172884303914531154447024509499491252954067877980877059152052665152363101630011525347977729019085228024781756934527701744892248064,
    16514533578736782001552298785019902655062733873179993621955551808963573922224734258485638003840918896903463227722647821100367508625683995905299517137682506111315006871856642971144520147846933322891721655266125251780655282823407436579035908701758240617530180889946882048,
    3702758654942193324038107801357752225019042780311243637071520386493985421184956399673624478748456436682972609937427268191004522492222469065211682103928762388933995028028513667165071705459013071221993987225901682176410239065531093681213919414477373046784]]

def fld (n j : ℕ) : ℕ := (n >>> (7*j)) % 128
def indexOfBundle (S : Finset G) : ℕ := ∑ t ∈ S, 2^t.val
def alternative (k : Fin 7) (i : I) (S : Finset G) :=
  (univ : Finset G).filter fun x => (fld (challenges k i) (indexOfBundle S)).testBit x.val

def limits : I → ℤ := ![-12,-195,-267]
def prefers (k : Fin 7) (i : I) (S T : Finset G) :=
  ((∑ t ∈ S, u i t) ≤ ∑ t ∈ T, u i t → (∑ t ∈ S, q k t) ≤ ∑ t ∈ T, q k t) ∧
  ((∑ t ∈ S, u i t) < ∑ t ∈ T, u i t → (∑ t ∈ S, q k t) < ∑ t ∈ T, q k t)

theorem verifyFields : ∀ i, ∀ S ∈ (univ : Finset G).powerset,
    limits i ≤ ∑ t ∈ S, u i t → ∀ k : Fin 7,
    (fld (candidates i) (indexOfBundle S)).testBit k.val = true ∨
    ¬ prefers k i S (alternative k i S) := by
  unfold prefers
  decide +kernel

def tag (B : Alloc) (i : I) : ℕ :=
  (if B 0 = i then 1 else 0) +
  (if B 1 = i then 2 else 0) +
  (if B 2 = i then 4 else 0) +
  (if B 3 = i then 8 else 0) +
  (if B 4 = i then 16 else 0) +
  (if B 5 = i then 32 else 0) +
  (if B 6 = i then 64 else 0)

theorem tag_eq (B : Alloc) (i : I) : tag B i = indexOfBundle (allocation_bundle B i) := by
  unfold tag indexOfBundle allocation_bundle
  rw [sum_filter]
  norm_num [G,Fin.sum_univ_succ,add_assoc] <;> rfl

def shared (B : Alloc) :=
  (fld (candidates 0) (tag B 0)) &&& (fld (candidates 1) (tag B 1)) &&&
    (fld (candidates 2) (tag B 2))

def blocks (B : Alloc) :=
  shared B = 0 ∨ ∀ k : Fin 7, (shared B).testBit k.val = true →
    ∃ i j, subtotal (q k) B i < subtotal (q k) B j ∧ ∀ t : G,
      subtotal (q k) B i - (if B t = i then q k t else 0) <
      subtotal (q k) B j - (if B t = j then q k t else 0)

theorem bulk : ∀ r s t z d f g : I, blocks ![r,s,t,z,d,f,g] := by
  unfold blocks
  decide +kernel

theorem checks (k : Fin 7) (B : Alloc)
    (lo : ∀ i, limits i ≤ bundleBill (u i) B i)
    (buy : ∀ i S, need (q k) B i S) : ∃ i j, bad (q k) B i j := by
  have ok (i : I) :
      (fld (candidates i) (tag B i)).testBit k.val = true := by
    rw [tag_eq]
    have t := verifyFields i _ (mem_powerset.mpr (subset_univ _)) (lo i) k
    exact t.resolve_right (fun h => h (buy i _))
  have valid : (shared B).testBit k.val = true := by
    simp only [shared,Nat.testBit_and,ok,Bool.and_self]
  have h : B = ![B 0,B 1,B 2,B 3,B 4,B 5,B 6] := by funext i; fin_cases i <;> rfl
  have c : blocks B := by rw [h]; exact bulk _ _ _ _ _ _ _
  rcases c with z|c
  · simp [z] at valid
  have ans := c k valid
  simp only [subtotal_eq] at ans
  exact ans

theorem badOf (w : I → G → ℝ) (r : G → ℤ) (B : Alloc) (i j : I)
    (eq : ∀ t, w i t = (r t : ℝ)) (h : bad r B i j) : fails w B i j := by
  have conv (k) : value w B i k = (bundleBill r B k : ℝ) := by simp [value,bundleBill,eq]
  refine ⟨by rw [conv,conv]; exact_mod_cast h.1,?_⟩
  intro t _
  rw [erase_value,erase_value,conv,conv,eq]
  have z := h.2 t
  split_ifs at z ⊢ <;> exact_mod_cast z


def works (r : G → ℝ) : Prop :=
  ∃ B : Alloc,
    value v (a false false) 0 0 ≤ value v B 0 0 ∧
    value v (a true true) 1 1 ≤ value v B 1 1 ∧
    value v (a true false) 2 2 ≤ value v B 2 2 ∧
    fair (fun _ => r) B ∧
    ∀ i (S : Finset G),
      (value v B i i ≤ ∑ t ∈ S, v i t →
        (∑ t ∈ allocation_bundle B i, r t) ≤ ∑ t ∈ S, r t) ∧
      (value v B i i < ∑ t ∈ S, v i t →
        (∑ t ∈ allocation_bundle B i, r t) < ∑ t ∈ S, r t)

theorem weighted : works (fun t => (p t : ℝ)) := by
  have lo : bundleBill (u 0) (a false false) 0 ≤ bundleBill (u 0) e 0 ∧
      bundleBill (u 1) (a true true) 1 ≤ bundleBill (u 1) e 1 ∧
      bundleBill (u 2) (a true false) 2 ≤ bundleBill (u 2) e 2 := by decide +kernel
  have cv (B : Alloc) (i) : value v B i i = (bundleBill (u i) B i : ℝ) := by simp [value,v,bundleBill]
  refine ⟨e,?_,?_,?_,?_,?_⟩
  · rw [cv,cv]; exact_mod_cast lo.1
  · rw [cv,cv]; exact_mod_cast lo.2.1
  · rw [cv,cv]; exact_mod_cast lo.2.2
  · have ok : ∀ i j : I, bundleBill p e j ≤ bundleBill p e i ∨
        ∃ t ∈ allocation_bundle e i ∪ allocation_bundle e j,
          (∑ x ∈ (allocation_bundle e j).erase t, p x) ≤
          ∑ x ∈ (allocation_bundle e i).erase t, p x := by decide +kernel
    intro i j
    rcases ok i j with h|⟨t,mem,h⟩
    · left
      unfold value
      unfold bundleBill at h
      dsimp only
      exact_mod_cast h
    refine Or.inr ⟨t,mem,?_⟩
    dsimp only
    exact_mod_cast h
  have buys : ∀ i, ∀ S ∈ (univ : Finset G).powerset, need p e i S := by
    unfold need
    decide +kernel
  intro i S
  obtain ⟨w,s⟩ := buys i S (mem_powerset.mpr (subset_univ _))
  unfold value v
  unfold bundleBill at w s
  dsimp only
  constructor
  · exact_mod_cast w
  exact_mod_cast s

theorem premise : MannaCycle.same v ∧ cell v 0 1 a ∧ 0 < v 2 0 ∧ v 2 1 < 0 ∧ pattern v a := by
  refine ⟨?_,?_,by unfold v; exact_mod_cast (show 0 < u 2 0 by decide),by unfold v; exact_mod_cast (show u 2 1 < 0 by decide),?_⟩
  · let b : G → Bool := ![true,false,true,false,true,false,true]
    have h : ∀ i t, if b t then 0 ≤ u i t else u i t ≤ 0 := by decide +kernel
    refine ⟨b,?_⟩
    intro i t
    have l := h i t
    unfold v
    split_ifs at l ⊢ <;> exact_mod_cast l
  · refine ⟨by decide,by decide,by decide,by decide,?_⟩
    have h : ∀ x y t i, u i t ≤ u (a x y t) t := by decide +kernel
    intro x y t i
    unfold v
    exact_mod_cast h x y t i
  refine ⟨?_,Or.inr ?_,Or.inr ?_,Or.inl ?_⟩
  all_goals
    apply badOf _ (u _) _ _ _ (fun _ => rfl)
    unfold bad
    decide +kernel

theorem ruled (k : Fin 7) : ¬ works (bidQuote k) := by
  rintro ⟨B,h0,h1,h2,fair,demand⟩
  have base : bundleBill (u 0) (a false false) 0 = -12 ∧
      bundleBill (u 1) (a true true) 1 = -195 ∧
      bundleBill (u 2) (a true false) 2 = -267 := by decide +kernel
  have cv (D : Alloc) (i) : value v D i i = (bundleBill (u i) D i : ℝ) := by simp [value,bundleBill,v]
  rw [cv,cv,base.1] at h0
  rw [cv,cv,base.2.1] at h1
  rw [cv,cv,base.2.2] at h2

  have lows : ∀ i, limits i ≤ bundleBill (u i) B i := by
    intro i
    fin_cases i
    · change -12 ≤ bundleBill (u 0) B 0
      exact_mod_cast h0
    · change -195 ≤ bundleBill (u 1) B 1
      exact_mod_cast h1
    change -267 ≤ bundleBill (u 2) B 2
    exact_mod_cast h2
  have ht : ∀ i S, need (q k) B i S := by
    intro i S
    obtain ⟨h,l⟩ := demand i S
    unfold value v bidQuote at h l
    unfold need bundleBill
    constructor
    · exact_mod_cast h
    exact_mod_cast l
  obtain ⟨i,j,z⟩ := checks k B lows ht
  have fail := badOf (fun _ => bidQuote k) (q k) _ _ _ (fun _ => rfl) z
  rcases fair i j with ok|⟨t,mem,ok⟩
  · exact fail.1.not_ge ok
  exact (fail.2 t mem).not_ge ok

theorem maximum (S : Finset I) (ne : S.Nonempty) (r : G → ℝ)
    (priceMax : ∀ t, (∀ i ∈ S, v i t ≤ r t) ∧ ∃ i ∈ S, v i t = r t) : ¬ works r := by
  have all : ∀ T ∈ (univ : Finset I).powerset, T.Nonempty → ∃ k, sets k = T := by decide +kernel
  obtain ⟨k,rfl⟩ := all _ (mem_powerset.mpr (subset_univ S)) ne
  have qm : ∀ k t, (∀ i ∈ sets k, u i t ≤ q k t) ∧ ∃ i ∈ sets k, u i t = q k t := by
    decide +kernel
  have eq : r = bidQuote k := by
    funext t
    obtain ⟨h,i,hi,e⟩ := priceMax t
    obtain ⟨l,j,hj,f⟩ := qm k t
    apply le_antisymm
    · rw [← e]
      unfold v bidQuote
      exact_mod_cast l i hi
    apply le_trans _ (h j hj)
    unfold bidQuote v
    exact_mod_cast f.ge
  rw [eq]
  exact ruled k
end MannaBidSet

open MannaBidSet

theorem mixed_manna_price_window_maximum_prices :
    MannaCycle.same MannaBidSet.v ∧ MannaWindow.cell MannaBidSet.v 0 1 MannaBidSet.a ∧
    0 < MannaBidSet.v 2 0 ∧ MannaBidSet.v 2 1 < 0 ∧ MannaWindow.pattern MannaBidSet.v MannaBidSet.a ∧
    MannaWindow.rescue MannaBidSet.v MannaBidSet.a ∧
    MannaBidSet.works (fun t => max (MannaBidSet.v 0 t)
      (max (3 * MannaBidSet.v 1 t) (MannaBidSet.v 2 t))) ∧
    ∀ S : Finset (Fin 3), S.Nonempty → ∀ r : Fin 7 → ℝ,
      (∀ t, (∀ i ∈ S, MannaBidSet.v i t ≤ r t) ∧ ∃ i ∈ S, MannaBidSet.v i t = r t) →
      ¬ MannaBidSet.works r := by
  obtain ⟨s,c,g,b,f⟩ := MannaBidSet.premise
  have w := MannaBidSet.weighted
  refine ⟨s,c,g,b,f,?_,?_,MannaBidSet.maximum⟩
  · obtain ⟨B,h0,h1,h2,hf,d⟩ := w
    exact mixed_manna_window_of_bundle_prices _ _ _ _ _ h0 h1 h2 hf d
  have z : ∀ t, max (MannaBidSet.u 0 t) (max (3 * MannaBidSet.u 1 t) (MannaBidSet.u 2 t)) =
      MannaBidSet.p t := by decide +kernel
  have eq : (fun t => max (MannaBidSet.v 0 t) (max (3 * MannaBidSet.v 1 t) (MannaBidSet.v 2 t))) =
      (fun t => (MannaBidSet.p t : ℝ)) := by
    funext t
    unfold MannaBidSet.v
    exact_mod_cast z t
  rw [eq]
  exact w
