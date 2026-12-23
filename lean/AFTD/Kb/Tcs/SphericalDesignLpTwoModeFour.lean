import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252RemainderTest
import AFTD.Kb.Tcs.Op4252TwoModeParameters
import AFTD.Kb.Tcs.SphericalDesignLpTwoModeSignTest
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.SphericalDesignLpTwoZeroRule
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.Op4252MomentBranch
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTerm

/-!
# spherical_design_lp_two_mode_four

Topic: combinatorics   Node: 04eb6c014c40

Provenance: original. Related work: OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

For every natural dimension d between 8 and 14 inclusive there exists a real sequence f indexed by naturals with f_0=1, f_k≥0 for 1≤k≤8, f_9=f_10=0 and f_11,f_12 strictly negative. The spherical zonal series in dimension d through degree 12 with these coefficients is nonnegative on [−1,1], and its value at 1 is the greatest element of spherical_design_lp_values d 8, allowing all finite degrees.
-/

namespace FourBand
open RemCert
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def prec : ℕ := 2^360
def ta : ℕ → ℕ
  | 8 => 1142212786177586344476027539946603681685928975650773725843568256527994891720298498617038130652021730698076971
  | 9 => 1125288947543488392384848077577828744592157333522310720514831219988505625474414519849739276832977468166112285
  | 10 => 1125364951022814508028805331335669258247856654068223568552168873645896194903273104626966174755637142556029180
  | 11 => 1146674449295964050178527861903095968157708925082779244457615409808481615573636161997516189856004784087145877
  | 12 => 1197617019095244649796495060914730432096845907793221881042898057874792422430157455855309711609095720025304166
  | 13 => 1294887253310813636159947768861610971083415974108817032389806731352808611064358322499174474811624688386893370
  | 14 => 1473556608401526178329707887264451944557101891938014762786336496259370040277868720243537367988393358057290491
  | _ => 0
def tb : ℕ → ℕ
  | 8 => 1142212786177586344476027539946603681685928975650773725843568256527994891720298498617038130652021730698076978
  | 9 => 1125288947543488392384848077577828744592157333522310720514831219988505625474414519849739276832977468166112292
  | 10 => 1125364951022814508028805331335669258247856654068223568552168873645896194903273104626966174755637142556029187
  | 11 => 1146674449295964050178527861903095968157708925082779244457615409808481615573636161997516189856004784087145884
  | 12 => 1197617019095244649796495060914730432096845907793221881042898057874792422430157455855309711609095720025304173
  | 13 => 1294887253310813636159947768861610971083415974108817032389806731352808611064358322499174474811624688386893377
  | 14 => 1473556608401526178329707887264451944557101891938014762786336496259370040277868720243537367988393358057290498
  | _ => 0
def pa : ℕ → ℕ
  | 8 => 1154948087592977444451932613538000342743136709288433688585470732043602525440694395351797437149698241529839840
  | 9 => 1204845599731612640197603023963066914114961976332383701060503455545569945893519458922046225672667747182271417
  | 10 => 1262354858784002282526771296755813293289422271245157494864513871202664860655140926721663894844060146653891594
  | 11 => 1326927121589542520402089148034005116855379747970555671707345980940186928466169122344303252915963985931783747
  | 12 => 1397688507264764726802487580577967471007128879870759072335178864797604142815457142566981645127556159359042287
  | 13 => 1472570739640213521470517542587696534079964910887091999096833177115144319563451001774739645128052553553597135
  | 14 => 1545700774474865259264140086898359682547918141373047579066807204859506481102745450462012306200176913266179302
  | _ => 0
def pb : ℕ → ℕ
  | 8 => 1154948087592977444451932613538000342743136709288433688585470732043602525440694395351797437149698241529839847
  | 9 => 1204845599731612640197603023963066914114961976332383701060503455545569945893519458922046225672667747182271424
  | 10 => 1262354858784002282526771296755813293289422271245157494864513871202664860655140926721663894844060146653891601
  | 11 => 1326927121589542520402089148034005116855379747970555671707345980940186928466169122344303252915963985931783754
  | 12 => 1397688507264764726802487580577967471007128879870759072335178864797604142815457142566981645127556159359042294
  | 13 => 1472570739640213521470517542587696534079964910887091999096833177115144319563451001774739645128052553553597142
  | 14 => 1545700774474865259264140086898359682547918141373047579066807204859506481102745450462012306200176913266179309
  | _ => 0
def J4 : ℕ → I
  | 8 => ⟨514*prec,517*prec⟩
  | 9 => ⟨757*prec,760*prec⟩
  | 10 => ⟨1070*prec,1073*prec⟩
  | 11 => ⟨1462*prec,1465*prec⟩
  | 12 => ⟨1939*prec,1942*prec⟩
  | 13 => ⟨2511*prec,2514*prec⟩
  | 14 => ⟨3189*prec,3192*prec⟩
  | _ => ⟨0,0⟩
def T4 : ℕ → ℕ → I
  | 8,0 => ⟨7813472359763822411319592358791170151119271037208188484452513566570059242044193516900801251026258408938492,7813472359763822411319592358791170151119271037208188484452513566570059242044193516900801251026258408938493⟩
  | 8,1 => ⟨62507778878110579290556738870329361208954168297665507875620108532560473936353548135206410008210067271507940,62507778878110579290556738870329361208954168297665507875620108532560473936353548135206410008210067271507941⟩
  | 8,2 => ⟨273471532591733784396185732557690955289174486302286596955837974829952073471546773091528043785919044312847239,273471532591733784396185732557690955289174486302286596955837974829952073471546773091528043785919044312847242⟩
  | 8,3 => ⟨875108904293548110067794344184611056925358356167317110258681519455846635108949673892889740114940941801111166,875108904293548110067794344184611056925358356167317110258681519455846635108949673892889740114940941801111172⟩
  | 8,4 => ⟨1142212786177586344476027539946603681685928975650773725843568256527994891720298498617038130652021730698076971,1142212786177586344476027539946603681685928975650773725843568256527994891720298498617038130652021730698076978⟩
  | 9,0 => ⟨5178076771722446739072113558979768130460265133010432047945188167853501269706519952826190005568100478551963,5178076771722446739072113558979768130460265133010432047945188167853501269706519952826190005568100478551964⟩
  | 9,1 => ⟨46602690945502020651649022030817913174142386197093888431506693510681511427358679575435710050112904306967674,46602690945502020651649022030817913174142386197093888431506693510681511427358679575435710050112904306967675⟩
  | 9,2 => ⟨227835377955787656519172996595109797740251665852459010109588279385554055867086877924352360244996421056286406,227835377955787656519172996595109797740251665852459010109588279385554055867086877924352360244996421056286408⟩
  | 9,3 => ⟨807779976388701691295249715200843828351801360749627399479449354185146198074217112640885640868623674654106350,807779976388701691295249715200843828351801360749627399479449354185146198074217112640885640868623674654106355⟩
  | 9,4 => ⟨1125288947543488392384848077577828744592157333522310720514831219988505625474414519849739276832977468166112285,1125288947543488392384848077577828744592157333522310720514831219988505625474414519849739276832977468166112292⟩
  | 10,0 => ⟨3617757287586086046296328224381034168995877159565728883964670825528122811452142471740348590302571650318061,3617757287586086046296328224381034168995877159565728883964670825528122811452142471740348590302571650318062⟩
  | 10,1 => ⟨36177572875860860462963282243810341689958771595657288839646708255281228114521424717403485903025716503180617,36177572875860860462963282243810341689958771595657288839646708255281228114521424717403485903025716503180618⟩
  | 10,2 => ⟨195358893529648646500001724116575845125777366616549359734092224578518631818415693473978823876338869117175336,195358893529648646500001724116575845125777366616549359734092224578518631818415693473978823876338869117175338⟩
  | 10,3 => ⟨759729030393078069722228927120017175489134203508803065632580873360905790404949919065473203963540046566792973,759729030393078069722228927120017175489134203508803065632580873360905790404949919065473203963540046566792978⟩
  | 10,4 => ⟨1125364951022814508028805331335669258247856654068223568552168873645896194903273104626966174755637142556029180,1125364951022814508028805331335669258247856654068223568552168873645896194903273104626966174755637142556029187⟩
  | 11,0 => ⟨2645563177417654086182478085494225759372287350859181728518675284223174913411556453841518120611731304833079,2645563177417654086182478085494225759372287350859181728518675284223174913411556453841518120611731304833080⟩
  | 11,1 => ⟨29101194951594194948007258940436483353095160859450999013705428126454924047527120992256699326729044353163877,29101194951594194948007258940436483353095160859450999013705428126454924047527120992256699326729044353163879⟩
  | 11,2 => ⟨171961606532147515601861075557124674359198677805846812353713893474506369371751169499698677839762534814150187,171961606532147515601861075557124674359198677805846812353713893474506369371751169499698677839762534814150189⟩
  | 11,3 => ⟨727529873789854873700181473510912083827379021486274975342635703161373101188178024806417483168226108829096948,727529873789854873700181473510912083827379021486274975342635703161373101188178024806417483168226108829096953⟩
  | 11,4 => ⟨1146674449295964050178527861903095968157708925082779244457615409808481615573636161997516189856004784087145877,1146674449295964050178527861903095968157708925082779244457615409808481615573636161997516189856004784087145884⟩
  | 12,0 => ⟨2016554410536137821755231267671093941805730215745128945903711672628124759320601863575983960168338678620315,2016554410536137821755231267671093941805730215745128945903711672628124759320601863575983960168338678620316⟩
  | 12,1 => ⟨24198652926433653861062775212053127301668762588941547350844540071537497111847222362911807522020064143443789,24198652926433653861062775212053127301668762588941547350844540071537497111847222362911807522020064143443790⟩
  | 12,2 => ⟨155274689611282612275152807610674233519041226612374928834585798792365606467686343495350764932962078253764317,155274689611282612275152807610674233519041226612374928834585798792365606467686343495350764932962078253764319⟩
  | 12,3 => ⟨709827152508720513257841406220225067515617035942285388958106508765099915280851855978746353979255214874351166,709827152508720513257841406220225067515617035942285388958106508765099915280851855978746353979255214874351171⟩
  | 12,4 => ⟨1197617019095244649796495060914730432096845907793221881042898057874792422430157455855309711609095720025304166,1197617019095244649796495060914730432096845907793221881042898057874792422430157455855309711609095720025304173⟩
  | 13,0 => ⟨1600611910324480715807093875910530656543308782530890128101006309119695159414580291656399143978992042764887,1600611910324480715807093875910530656543308782530890128101006309119695159414580291656399143978992042764888⟩
  | 13,1 => ⟨20807954834218249305492220386836898535063014172901571665313082018556037072389543791533188871726896555943537,20807954834218249305492220386836898535063014172901571665313082018556037072389543791533188871726896555943538⟩
  | 13,2 => ⟨144055071929203264422638448831947759088897790427780111529090567820772564347312226249075922958109283848839875,144055071929203264422638448831947759088897790427780111529090567820772564347312226249075922958109283848839877⟩
  | 13,3 => ⟨707470464363420476386735493152454550192142481878653436620644788630905260461244488912128421638714482902080279,707470464363420476386735493152454550192142481878653436620644788630905260461244488912128421638714482902080284⟩
  | 13,4 => ⟨1294887253310813636159947768861610971083415974108817032389806731352808611064358322499174474811624688386893370,1294887253310813636159947768861610971083415974108817032389806731352808611064358322499174474811624688386893377⟩
  | 14,0 => ⟨1327146102363248983557735373258378737189019794862005424990392835656649020387083151958483373269701218164162,1327146102363248983557735373258378737189019794862005424990392835656649020387083151958483373269701218164163⟩
  | 14,1 => ⟨18580045433085485769808295225617302320646277128068075949865499699193086285419164127418767225775817054298275,18580045433085485769808295225617302320646277128068075949865499699193086285419164127418767225775817054298276⟩
  | 14,2 => ⟨138023194645777894290004478818871388667658058665648564199000854908291498120256647803682270820048926689072904,138023194645777894290004478818871388667658058665648564199000854908291498120256647803682270820048926689072906⟩
  | 14,3 => ⟨724621771890333945022523513799074790505204807994654962044754488268530365131347400969331921805256865117632750,724621771890333945022523513799074790505204807994654962044754488268530365131347400969331921805256865117632754⟩
  | 14,4 => ⟨1473556608401526178329707887264451944557101891938014762786336496259370040277868720243537367988393358057290491,1473556608401526178329707887264451944557101891938014762786336496259370040277868720243537367988393358057290498⟩
  | _,_ => ⟨0,0⟩
def steps : ℕ → ℕ
  | 8 => 155
  | 9 => 136
  | 10 => 96
  | 11 => 85
  | 12 => 78
  | 13 => 64
  | 14 => 61
  | _ => 0

end FourBand
namespace FourBand
open FiniteMoment SecondBand RemCert
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 4000000

def Rect (n d l T z w : ℝ) :=
  let A := a n d
  let B := e n d
  let s := s n d
  let test := P A B (D n d-A-u n d)
  0< z ∧ z< w ∧ w< A ∧ s< l ∧ l< T ∧ T<1 ∧ (T≤1/2 ∨ 1/2≤ l) ∧
  test l z<0 ∧ test T z<0 ∧ 0< test l w ∧ 0< test T w ∧
  lin n d l z<0 ∧ lin n d l w<0 ∧ 0< lin n d T z ∧ 0< lin n d T w ∧
  4/5 < D n d-u n d+2*B*s ∧
  3*T^2 < D n d-u n d+2*B*(z+T) ∧
  0 < u n d-2*B+b0 n d+3*B*s+s^2 ∧
  T^2 < D n d-b n d-u n d-(u n d-b0 n d)

def rectQ (n d l T z w : ℚ) : Prop :=
  let A := (d+n-2)/(d+2*n-2)
  let B := n/(d+2*n-2)
  let k := -(d-2)/((d+2*n-4)*(d+2*n-2))
  let D := (2*n+4)*(2*n+3)/(2*(d+4*n+4))-n*(n+1)/(d+2*n-2)
  let b := (n+1)*(d+n-2)/((d+2*n)*(d+2*n-2))
  let f := (n+2)*(d+n-1)/((d+2*n+2)*(d+2*n))
  let u := (2*n+3)*(d+2*n)/((d+4*n+4)*(d+4*n+2))
  let b0 := n*(d+n-3)/((d+2*n-2)*(d+2*n-4))
  let lin := fun t v => (D-b+B*v-A*t)*(A*(v+t)-t*v-b) + b*f - (1-t)*(D-b-u)*v - B*(A-k)*v^2 -
    (k-t)*(B*v^2 + (D-A-u+t*(1-t))*v-A*t*(1-t))
  let s := (n+1)/(d+2*n)
  let test := fun t p => B*p^2 + (D-A-u+t*(1-t))*p-A*t*(1-t)
  0< z ∧ z< w ∧ w< A ∧ s< l ∧ l< T ∧ T<1 ∧ (T≤1/2 ∨ 1/2≤ l) ∧
  test l z<0 ∧ test T z<0 ∧ 0< test l w ∧ 0< test T w ∧
  lin l z<0 ∧ lin l w<0 ∧ 0< lin T z ∧ 0< lin T w ∧
  4/5 < D-u+2*B*s ∧
  3*T^2 < D-u+2*B*(z+T) ∧
  0 < u-2*B+b0+3*B*s+s^2 ∧
  T^2 < D-b-u-(u-b0)

lemma liftQ (n d l T z w : ℚ) (h : rectQ n d l T z w) : Rect n d l T z w := by
  have ml (x y : ℚ) : x < y ↔ (x:ℝ)<(y:ℝ) := by norm_cast
  have me (x y : ℚ) : x ≤ y ↔ (x:ℝ)≤(y:ℝ) := by norm_cast
  simp only [rectQ,ml,me] at h
  push_cast at h
  exact h

instance (n d l T z w : ℚ) : Decidable (rectQ n d l T z w) := by
  unfold rectQ
  dsimp only
  infer_instance

def unitQ (f : ℕ → ℕ) (d : ℕ) : ℚ := (f d:ℚ) / prec
lemma smallRect : ∀ d : Fin 15, 8≤ d.val → rectQ 4 d.val (unitQ ta d.val)
    (unitQ tb d.val) (unitQ pa d.val) (unitQ pb d.val) := by decide +kernel

lemma sandwich (a e k D b f u s T z w : ℝ) (ha : 0< a) (he : 0< e)
    (hc : 0< D-a-u+e*a) (hs : 0< s) (st : s< T) (ht : T<1) (zp : 0< z) (zw : z< w) (wa : w< a)
    (side : T≤1/2 ∨ 1/2≤ s)
    (p0 : P a e (D-a-u) s z<0) (p1 : P a e (D-a-u) T z<0)
    (p2 : 0< P a e (D-a-u) s w) (p3 : 0< P a e (D-a-u) T w)
    (h00 : L a e k D b f u s z<0) (h0a : L a e k D b f u s w<0)
    (h10 : 0 < L a e k D b f u T z) (h1a : 0 < L a e k D b f u T w) :
    ∃ t p : ℝ, s< t ∧ t< T ∧ z< p ∧ p< w ∧ P a e (D-a-u) t p = 0 ∧
      J a e k D b f u t p = 0 := by
  let C := D-a-u
  let x := fun t : ℝ => t*(1-t)
  let r := fun t : ℝ => Real.sqrt ((C+x t)^2+4*e*a*x t)
  let y := fun t : ℝ => (r t-(C+x t))/(2*e)
  have rt (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ y t ∧ y t < a ∧ P a e C t (y t) = 0 := by
    have xp : 0 ≤ x t := mul_nonneg h.1 (sub_nonneg.mpr h.2)
    have rp : 0 ≤ r t := Real.sqrt_nonneg _
    have sr : r t^2 = (C+x t)^2+4*e*a*x t := Real.sq_sqrt (by positivity)
    have l : C+x t ≤ r t := by
      nlinarith [show 0 ≤ 4*e*a*x t by positivity]
    have p : 0 < C + x t + 2*e*a := by unfold C; nlinarith
    have g : r t < C+x t+2*e*a := by
      have hC : 0< C+e*a := hc
      nlinarith [show 0 < 4*e*a*(C+e*a) by positivity]
    refine ⟨div_nonneg (sub_nonneg.mpr l) (by positivity),
      (div_lt_iff₀ (by positivity : 0 < 2*e)).mpr (by linarith),?_⟩
    unfold P y
    unfold x at *
    field_simp
    <;> linarith only [sr]
  let H := fun t => L a e k D b f u t (y t)
  have affine (t : ℝ) :
      (w-z)*H t = (w-y t)*L a e k D b f u t z + (y t-z)*L a e k D b f u t w := by
    unfold H L J P
    ring
  have locate (t : ℝ) (l : s ≤ t) (v : t ≤ T) :
      z < y t ∧ y t < w ∧ P a e C t (y t) = 0 := by
    obtain ⟨lo,up,eq⟩ := rt t ⟨hs.le.trans l,v.trans ht.le⟩
    have bd : x s ≤ x t ∧ x t ≤ x T ∨ x T ≤ x t ∧ x t ≤ x s := by
      unfold x
      rcases side with m|m
      · left
        constructor
        · nlinarith only [mul_nonneg (sub_nonneg.mpr l) (show 0≤1-s-t by linarith)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr v) (show 0≤1-T-t by linarith)]
      right
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.mpr v) (show 0≤ T+t-1 by linarith)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr l) (show 0≤ s+t-1 by linarith)]
    have zz : P a e C t z < 0 := by
      unfold P at *
      unfold x at bd
      unfold C
      rcases bd with m|m
      · linarith only [p0,mul_le_mul_of_nonneg_left m.1 (sub_pos.mpr (zw.trans wa)).le]
      linarith only [p1,mul_le_mul_of_nonneg_left m.1 (sub_pos.mpr (zw.trans wa)).le]
    have ww : 0 < P a e C t w := by
      unfold P at *
      unfold x at bd
      unfold C
      rcases bd with m|m
      · linarith only [p3,mul_le_mul_of_nonneg_left m.2 (sub_pos.mpr wa).le]
      linarith only [p2,mul_le_mul_of_nonneg_left m.2 (sub_pos.mpr wa).le]
    have xp : 0 < a*t*(1-t) := mul_pos (mul_pos ha (hs.trans_le l)) (sub_pos.mpr (v.trans_lt ht))
    have yp : 0 < y t := by
      by_contra! h
      have yz := le_antisymm h lo
      rw [yz] at eq
      unfold P at eq
      linarith only [eq,xp]
    refine ⟨?_,?_,eq⟩
    · have m := mul_neg_of_pos_of_neg yp zz
      have j := congrArg (fun x => z*x) eq
      unfold P at m j
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ e*z*y t+a*t*(1-t) from add_nonneg (by positivity) xp.le)
      linarith only [m,j]
    have m := mul_pos yp ww
    have j := congrArg (fun x => w*x) eq
    unfold P at m j
    have wp := zp.trans zw
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ e*w*y t+a*t*(1-t) from add_nonneg (by positivity) xp.le)
    linarith only [m,j]
  have neg : H s < 0 := by
    obtain ⟨l,v,_⟩ := locate s le_rfl st.le
    apply neg_of_mul_neg_right _ (sub_pos.mpr zw).le
    rw [affine]
    exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr v) h00) (mul_neg_of_pos_of_neg (sub_pos.mpr l) h0a)
  have pos : 0 < H T := by
    obtain ⟨l,v,_⟩ := locate T st.le le_rfl
    apply pos_of_mul_pos_right _ (sub_pos.mpr zw).le
    rw [affine]
    exact add_pos (mul_pos (sub_pos.mpr v) h10) (mul_pos (sub_pos.mpr l) h1a)
  have cont : Continuous H := by
    unfold H L J P y r x
    fun_prop (disch := positivity)
  obtain ⟨t,vt,et⟩ := intermediate_value_Ioo st.le cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (H s) (H T) from ⟨neg,pos⟩)
  obtain ⟨l,v⟩ := vt
  obtain ⟨zlo,up,eq⟩ := locate t l.le v.le
  refine ⟨t,y t,l,v,zlo,up,eq,?_⟩
  unfold H L at et
  unfold C at eq
  rw [eq,mul_zero,sub_zero] at et
  exact et
end
end FourBand

namespace FourBand
open EvenZonal SecondBand
open FiniteMoment hiding b D G P
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
lemma scalar {n d : ℕ} (hd : 8 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) (eqn : n=4) :
    ∃ p t r : ℝ, 0 < p ∧ p < A d n ∧ 0 < t ∧ t < 1 ∧ B d n ≤ t ∧ 0 ≤ r ∧ B d (n+1) < t ∧
    ((unitQ ta d:ℝ)< t ∧ t<(unitQ tb d:ℝ) ∧ (unitQ pa d:ℝ)< p ∧ p<(unitQ pb d:ℝ)) ∧
    let D := R d (2*n+4)-2*R d (n+1)
    let q := A d n*(p+t)-t*p-EvenZonal.b d (n+1)
    let L := (p+t)*B d n
    let u := EvenZonal.b d (n+1)+L-t
    let e := D+2*L+t^2+2*t*r-1-r
    0 < q ∧
    (D-EvenZonal.b d (2*n+3)+B d n*p-A d n*t)*p = (1-t)*(q+EvenZonal.b d (n+1)) ∧
    (D-EvenZonal.b d (n+1)+B d n*p-A d n*t)*q+EvenZonal.b d (n+1)*EvenZonal.b d (n+2) =
      (1-t)*(D-EvenZonal.b d (n+1)-EvenZonal.b d (2*n+3))*p+EvenZonal.b d n*p^2 ∧
    (D-EvenZonal.b d (2*n+3)+2*L-3*t^2)*r =
      2*(t*(t^2+L+EvenZonal.b d (2*n+3)-EvenZonal.b d n)-L*B d (n-1)) ∧
    0 < e ∧ u ≤ (1+r)*p ∧ 0 ≤ e*t+p*EvenZonal.b d n-(1+r)*u-(t-1)*EvenZonal.b d (n+1) := by
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have d8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hb' : (n:ℝ)^2 ≤ 2*d := by exact_mod_cast hb
  have hu' : (d:ℝ) ≤ (n:ℝ)^2-2 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show d+2 ≤ n^2 by omega)
  have np : (0:ℝ) < n := by linarith
  have dp : (0:ℝ) < d := by linarith
  have d2 : 0 < (d:ℝ)-2 := by linarith
  have d3 : 0 < (d:ℝ)+n-2 := by linarith
  have d4 : 0 < (d:ℝ)+2*n-2 := by linarith
  have d5 : 0 < (d:ℝ)+2*n-1 := by linarith
  have d6 : 0 < (d:ℝ)+2*n-4 := by linarith
  have d7 : 0 < (n:ℝ)^2+2-d := by linarith
  have dc : 0 < FiniteMoment.D n d-a n d-u n d+e n d*a n d := by
    rw [disc n4 d8]; positivity
  have bp : 0 < e n d := div_pos np d4
  have sp : 0 < s n d := by unfold s; positivity
  have d15 : d < 15 := by subst n; omega
  have box := liftQ _ _ _ _ _ _ (smallRect ⟨d,d15⟩ hd)
  simp only [Rat.cast_natCast, Rat.cast_ofNat] at box
  have box' : Rect n d (unitQ ta d) (unitQ tb d) (unitQ pa d) (unitQ pb d) := by
    rw [eqn, Nat.cast_ofNat]
    exact box
  obtain ⟨zn,zw,wa,st,lt',tu,side,p0,p1,p2,p3,l0,lA,h0,hA,low,high,elp,gg⟩ := box'
  obtain ⟨t,p,ts',tt,zl,pw,h₁,h₂⟩ :=
    sandwich (a n d) (e n d) (k n d) (FiniteMoment.D n d) (FiniteMoment.b n d) (f n d) (u n d)
      _ _ _ _ (div_pos d3 d4) bp dc (sp.trans st) lt' tu zn zw wa side p0 p1 p2 p3 l0 lA h0 hA
  have pl := zn.trans zl
  have ph := pw.trans wa
  have ts := st.trans ts'
  have tl := sp.trans ts
  have th := tt.trans tu
  have st0 : B d (n+1) < t := by
    rw [show B d (n+1) = s n d by unfold B s; push_cast; ring]
    exact ts
  have eq0 : e n d * (a n d - k n d) = b0 n d := by
    unfold e a k b0
    field_simp (disch := (first | positivity | linarith))
    ring
  have h1 : (FiniteMoment.D n d-u n d+e n d*p-a n d*t)*p=(1-t)*(a n d*(p+t)-t*p) := by
    unfold FiniteMoment.P at h₁
    linear_combination h₁
  have h2 : (FiniteMoment.D n d-FiniteMoment.b n d+e n d*p-a n d*t)*(a n d*(p+t)-t*p-FiniteMoment.b n d)+FiniteMoment.b n d*f n d =
      (1-t)*(FiniteMoment.D n d-FiniteMoment.b n d-u n d)*p+b0 n d*p^2 := by
    unfold J at h₂
    rw [eq0] at h₂
    linarith only [h₂]
  have pos := FiniteMoment.signq n4 d8 hb' hu' pl ph tl h1 h2
  have A0 : A d n = FiniteMoment.a n d := by unfold A FiniteMoment.a; ring
  have B0 : B d n = FiniteMoment.e n d := by unfold B FiniteMoment.e; ring
  have bv : EvenZonal.b d n = (n:ℝ)*(d+n-3)/((d+2*n-2)*(d+2*n-4)) := by
    unfold EvenZonal.b A B
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,div_mul_div_comm]
    ring
  have b1 : EvenZonal.b d (n+1) = FiniteMoment.b n d := by
    unfold EvenZonal.b A B FiniteMoment.b
    rw [Nat.add_sub_cancel]; push_cast; rw [div_mul_div_comm]; ring
  have b2 : EvenZonal.b d (n+2) = FiniteMoment.f n d := by
    unfold EvenZonal.b A B FiniteMoment.f
    rw [show n+2-1=n+1 by omega]; push_cast; rw [div_mul_div_comm]; ring
  have b3 : EvenZonal.b d (2*n+3) = FiniteMoment.u n d := by
    unfold EvenZonal.b A B FiniteMoment.u
    rw [show 2*n+3-1=2*n+2 by omega]; push_cast; rw [div_mul_div_comm]; ring
  have D0 : R d (2*n+4)-2*R d (n+1) = FiniteMoment.D n d := by
    unfold FiniteMoment.D R
    push_cast
    field_simp (disch := (first | positivity | linarith))
    ring
  have C0 : B d (n-1) = ((n:ℝ)-1)/(d+2*n-4) := by
    unfold B
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    ring
  have ab : a n d + e n d = 1 := by unfold a e; field_simp (disch := (first | positivity | linarith)); ring
  have cp : 0 ≤ B d (n-1) := by rw [C0]; exact div_nonneg (by linarith) d6.le
  have cb : B d (n-1) ≤ e n d := by
    rw [C0]; unfold e; rw [div_le_div_iff₀ d6 d4]; linarith
  have bs : e n d ≤ s n d := by
    unfold e s
    rw [div_le_div_iff₀ d4 (by positivity)]
    linarith
  have be : FiniteMoment.b n d = a n d * s n d := by unfold FiniteMoment.b a s; rw [div_mul_div_comm]; ring
  have ve : b0 n d = e n d * (1-B d (n-1)) := by
    rw [C0]; unfold b0 e; field_simp (disch := (first | positivity | linarith)); ring
  have vu := MonicOrder.bmono (show 5 ≤ d by omega) (show n ≤ 2*n+3 by omega)
  rw [bv,b3] at vu
  obtain ⟨r,rp,eq,ep,up,gp⟩ :=
    finishSigns ab bp cp cb bs be ve vu pl ph tl ts tt th zl low high elp gg h1
  refine ⟨p,t,r,pl,by rw [A0]; exact ph,tl,th,by rw [B0]; exact bs.trans ts.le,rp,st0,⟨ts',tt,zl,pw⟩,?_⟩
  dsimp only
  rw [D0,A0,B0,b1,b2,b3,bv,sub_add_cancel]
  exact ⟨pos,h1,h2,eq,ep,up,gp⟩
end
end FourBand

namespace FourBand
open EvenZonal RemCert Finset CompactRule MonicOrder
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 6400
def qa (d k : ℕ) : ℚ := ((k:ℚ)+d-2)/(2*k+d-2)
def qh (d : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => qa d k * qh d k
def qm (d : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => ((k+1:ℕ):ℚ)/(2*((k+1:ℕ):ℚ)+d-2)*qa d k * qm d k
def qv (d k : ℕ) := qh d k ^ 2 / qm d k
def mult (d k : ℕ) := h d k ^ 2 / mass d k
lemma qa_eq (d k : ℕ) : (qa d k:ℝ) = A d k := by unfold qa A; push_cast; rfl
lemma qv_eq (d k : ℕ) : (qv d k:ℝ) = mult d k := by
  have e : (qh d k:ℝ)=h d k := by
    induction k with
    | zero => simp [qh,h]
    | succ k ih => rw [qh,h,Rat.cast_mul,qa_eq,ih]
  have f : (qm d k:ℝ)=mass d k := by
    clear e
    induction k with
    | zero => simp [qm,mass]
    | succ k ih =>
      rw [qm,mass,b,Nat.add_sub_cancel,Rat.cast_mul,Rat.cast_mul,qa_eq,ih]
      simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,B]
  simp only [qv,mult,Rat.cast_div,Rat.cast_pow,e,f]
lemma mvpos {d : ℕ} (hd : 5≤ d) (i : ℕ) : 0 < mult d i :=
  div_pos (pow_pos (hpos hd _) _) (mpos hd _)

def RowTest (d i : ℕ) :=
  let lo := unitQ ta d
  let hi := unitQ tb d
  let a := unitQ pa d
  let b := unitQ pb d
  let u := T4 d i
  ((u.l:ℚ) ≤ (prec:ℚ)*((a+lo)*qv d i/qv d 4)) ∧
    ((prec:ℚ)*((b+hi)*qv d i/qv d 4) ≤ (u.u:ℚ))
def Test (d : ℕ) :=
  let lo := unitQ ta d
  let hi := unitQ tb d
  let a := unitQ pa d
  let b := unitQ pb d
  let m := qv d 4
  let v := qv d 0 + qv d 1 + qv d 2 + qv d 3
  0< a ∧ 0< lo ∧
  (T4 d 4).l ≤ (prec:ℚ)*lo ∧ (prec:ℚ)*hi ≤ (T4 d 4).u ∧
  (J4 d).l ≤ (prec:ℚ)*((qa d 4+lo)*m/(b+hi)+v-1) ∧
  (prec:ℚ)*((qa d 4+hi)*m/(a+lo)+v-1) ≤ (J4 d).u
instance (d i : ℕ) : Decidable (RowTest d i) := by unfold RowTest; dsimp only; infer_instance
instance (d : ℕ) : Decidable (Test d) := by unfold Test; dsimp only; infer_instance
lemma allRows : ∀ d : Fin 15, 8≤ d.val → Test d.val ∧ ∀ i : Fin 4, RowTest d.val i.val := by
  decide +kernel

def weights (d n : ℕ) (t p : ℝ) (i : ℕ) :=
  if i=n then t else (p+t)*mult d i / mult d n
lemma weights_pos {d n : ℕ} (hd : 5≤ d) {t p : ℝ} (tp : 0< t) (pp : 0< p) :
    ∀ i≤ n, 0≤ weights d n t p i := by
  intro i _
  unfold weights
  split_ifs
  · exact tp.le
  exact (div_pos (mul_pos (add_pos pp tp) (mvpos hd _)) (mvpos hd _)).le

lemma inputs {d : ℕ} (hd : 8≤ d) (hu : d<15) {t p : ℝ} (tp : 0< t) (pp : 0< p)
    (bds : (unitQ ta d:ℝ)< t ∧ t<(unitQ tb d:ℝ) ∧ (unitQ pa d:ℝ)< p ∧ p<(unitQ pb d:ℝ)) :
    enclRow prec 4 (T4 d) (weights d 4 t p) ∧
    Encl prec (J4 d) ((A d 4+t)*mult d 4/(p+t)+K d 4-1) := by
  have h5 : 5≤ d := by omega
  have ml (x y : ℚ) : x < y ↔ (x:ℝ)<(y:ℝ) := by norm_cast
  have me (x y : ℚ) : x ≤ y ↔ (x:ℝ)≤(y:ℝ) := by norm_cast
  obtain ⟨a,b⟩ := allRows ⟨d,hu⟩ hd
  change Test d at a
  simp only [Test,ml,me,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_div,
    Rat.cast_zero,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_one,qa_eq,qv_eq] at a
  obtain ⟨lp,lt',i,j,l,r⟩ := a
  obtain ⟨t0,t1,p0,p1⟩ := bds
  have s : (0:ℝ) ≤ prec := Nat.cast_nonneg _
  have m := mvpos h5 4
  constructor
  · intro k hk
    unfold weights
    split_ifs with e
    · subst k
      exact ⟨i.trans (mul_le_mul_of_nonneg_left t0.le s),(mul_le_mul_of_nonneg_left t1.le s).trans j⟩
    have h : RowTest d k := b ⟨k,by omega⟩
    simp only [RowTest,me,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_intCast,qv_eq] at h
    have u := (mvpos h5 k).le
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add p0.le t0.le) u) m.le) s),
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add p1.le t1.le) u) m.le) s).trans h.2⟩
  have k : K d 4 = mult d 0+mult d 1+mult d 2+mult d 3 := by
    norm_num [K,mult,Finset.sum_range_succ]
  rw [k]
  have ea : 0< A d 4 := by
    have : (5:ℝ) ≤ d := by exact_mod_cast h5
    unfold A
    exact div_pos (by push_cast; linarith) (by push_cast; linarith)
  constructor
  · refine l.trans (mul_le_mul_of_nonneg_left ?_ s)
    have h := div_le_div₀ (mul_pos (add_pos ea tp) m).le (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (A d 4)) t0.le) m.le)
      (add_pos pp tp) (add_le_add p1.le t1.le)
    linarith only [h]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ s) r
  have h := div_le_div₀ (mul_pos (add_pos ea (tp.trans t1)) m).le (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (A d 4)) t1.le) m.le)
      (add_pos lp lt') (add_le_add p0.le t0.le)
  linarith only [h]

lemma eqRoot {d n : ℕ} (hd : 5≤ d) {p t v x : ℝ} (vl : v*(h d n/mass d n)=p+t)
    (contact : P d (n+1) x+t*P d n x+v*CompactRule.ker d n x=0) :
    Root d n (weights d n t p) x := by
  have hp := hpos hd n
  have mp := mpos hd n
  have e : h d n * (∑ i ∈ range n,weights d n t p i * phi d i x) = v * CompactRule.ker d n x := by
    unfold CompactRule.ker
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [weights,if_neg (ne_of_lt (mem_range.mp hi)),← vl]
    unfold P phi mult
    have mi := mpos hd i
    field_simp
  unfold Root atRow
  rw [sum_range_succ,show weights d n t p n=t by simp [weights]]
  apply (mul_right_inj' hp.ne').mp
  rw [mul_zero]
  rw [mul_add,mul_add,e]
  unfold P at contact
  rw [h] at contact
  unfold phi
  linarith only [contact]

lemma eqJ {d n : ℕ} (hd : 5≤ d) {p t : ℝ} (pp : 0< p) (tp : 0< t) :
    let v := (p+t)*mass d n/h d n
    let α := v/(h d (n+1)+t*h d n+v*K d n)
    1/α-1=(A d n+t)*mult d n/(p+t)+K d n-1 := by
  intro v α
  have hp := hpos hd n
  have mp := mpos hd n
  unfold α v mult
  rw [one_div,inv_div,h]
  field_simp
  <;> ring

lemma checked {d : ℕ} (hd : 8≤ d) (hu : d<15) :
    certify prec d 4 (T4 d) (J4 d) (steps d)=true := by
  interval_cases d <;> decide +kernel
end
end FourBand

open EvenZonal CompactRule MonicOrder Finset Filter Topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 6400

theorem spherical_design_lp_two_mode_four (d : ℕ) (hd : 8 ≤ d) (hu : d ≤ 14) :
      ∃ f : ℕ → ℝ, f 0 = 1 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 8 → 0 ≤ f k) ∧
        f 9 = 0 ∧ f 10 = 0 ∧ f 11 < 0 ∧ f 12 < 0 ∧
        (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d 12 f z) ∧
        IsGreatest (spherical_design_lp_values d 8)
          (spherical_zonal_series d 12 f 1) := by
  let n : ℕ := 4
  have hn : 4≤ n := le_rfl
  have h5 : 5≤ d := by omega
  have hb : n^2 ≤ 2*d := by unfold n; omega
  have hu' : d ≤ n^2-2 := by unfold n; omega
  obtain ⟨p,t,r,pp,pa,tp,tu,tb,rp,tl,tc,qp,first,second,eq,ep,up,gp⟩ :=
    FourBand.scalar hd hn hb hu' rfl
  let D := R d (2*n+4)-2*R d (n+1)
  let q := A d n*(p+t)-t*p-b d (n+1)
  let L := (p+t)*B d n
  let u := b d (n+1)+L-t
  let e := D+2*L+t^2+2*t*r-1-r
  have D0 : D = R d (2*n+4)-2*R d (n+1) := rfl
  have q0 : q = A d n*(p+t)-t*p-b d (n+1) := rfl
  have mp := mpos h5 n
  have hp := hpos h5 n
  have hn1 := hpos h5 (n+1)
  have kp : 0 ≤ K d n := sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (mpos h5 i).le)
  let v := (p+t)*mass d n/h d n
  have vp : 0 < v := by unfold v; positivity
  have vl : v*(h d n/mass d n) = p+t := by unfold v; field_simp
  let Z := h d (n+1)+t*h d n+v*K d n
  have zp : 0 < Z := by unfold Z; positivity
  let α := v/Z
  have ap : 0 < α := div_pos vp zp
  have small : α*K d (n+1) < 1 := by
    rw [K,sum_range_succ]
    change v/Z * (K d n+h d n^2/mass d n) < 1
    rw [div_mul_eq_mul_div,div_lt_iff₀ zp,one_mul,mul_add]
    have e : v*(h d n^2/mass d n) = (p+t)*h d n := by
      linear_combination h d n * vl
    unfold Z
    rw [show h d (n+1)=A d n*h d n by rfl,e]
    linarith [mul_lt_mul_of_pos_right pa hp]
  have hv : v*(1-α*K d n) = α*(h d (n+1)+t*h d n) := by
    unfold α
    field_simp
    unfold Z
    ring
  obtain ⟨w,x,wp,base,last,roots,sq⟩ := rule (n:=n) h5 α t v ap.le small hv
  have rr := last n le_rfl
  rw [if_pos rfl] at rr
  obtain ⟨low,lows⟩ := exactLow w x α h5 base
  obtain ⟨m1,m2,m3,m4⟩ := finite_moments h5 hn w x α vl base rr roots D0 q0 first second
  have nodes := fun i hi => inside h5 hn pp pa tp tu vp vl (roots i hi)
  have conv (k : ℕ) : μ w x α d k = h d k * moment w x α d k := convertμ h5 k
  rw [conv,h,one_mul] at low
  have zero (k : ℕ) (z : μ w x α d k = 0) : moment w x α d k = 0 := by
    rw [conv] at z
    exact (mul_eq_zero.mp z).resolve_left (hpos h5 _).ne'
  have ml := fun k hk hl => zero k (lows k hk hl)
  have z3 := zero _ m3
  have z4 := zero _ m4
  have l1 : 0 < moment w x α d (2*n+1) := by
    apply pos_of_mul_pos_right _ (hpos h5 (2*n+1)).le
    rw [← conv,m1]; positivity
  have l2 : 0 < moment w x α d (2*n+2) := by
    apply pos_of_mul_pos_right _ (hpos h5 (2*n+2)).le
    rw [← conv,m2]; positivity
  let F := fun z => (e+1+r-r*z-z^2)*nodal d n t v z ^ 2
  have Fp (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ F z := by
    have za := abs_le.mp hz
    have z2 : z^2 ≤ 1 := by nlinarith
    exact mul_nonneg (by nlinarith [mul_le_mul_of_nonneg_left za.2 rp] :
      0 ≤ e+1+r-r*z-z^2) (sq_nonneg _)
  have F1 : 0 < F 1 := by
    have h : nodal d n t v 1 = Z := by
      rw [nodal,pone h5,pone h5]
      have c : CompactRule.ker d n 1 = K d n := by
        unfold CompactRule.ker K
        apply sum_congr rfl
        intro i _
        rw [pone h5]; ring
      rw [c]
    unfold F
    rw [h,show e+1+r-r*1-1^2=e by ring]
    positivity
  have F0 (i : Fin (n+1)) (hi : w i≠0) : F (x i)=0 := by
    simp only [F,nodal,roots i hi,zero_pow (by decide : 2≠0),mul_zero]
  have rep := primal h5 (by omega : 2 ≤ n) vp pp tp (show coeff d v n = p+t from vl)
    D0 (show L=(p+t)*B d n from rfl) (show u=b d (n+1)+L-t from rfl)
    (show e=D+2*L+t^2+2*t*r-1-r from rfl) rfl eq tb rp ep gp up
  obtain ⟨f,f0,fp,f1,f2,f3,f4,fz,contact,fv⟩ :=
    MonicOrder.normalize h5 ap low ml z3 z4 (show 0 < 2*t+r by positivity)
      (F:=F) rep Fp F1 F0
  have small (k : ℕ) (hk : 2*n< k) (hu : k ≤ 2*n+4) : 0 ≤ moment w x α d k := by
    rcases (by omega : k=2*n+1 ∨ k=2*n+2 ∨ k=2*n+3 ∨ k=2*n+4) with rfl|rfl|rfl|rfl
    · exact l1.le
    · exact l2.le
    · exact z3.ge
    · exact z4.ge
  obtain ⟨bounds,ja⟩ := FourBand.inputs hd (by omega) tp pp tc
  have hj : RemCert.Encl FourBand.prec (FourBand.J4 d) (1/α-1) := by
    rw [show 1/α-1=(A d n+t)*FourBand.mult d n/(p+t)+K d n-1 from FourBand.eqJ h5 pp tp]
    exact ja
  have au : α≤1 := by
    have z := sum_nonneg (s:=univ) (fun i _ => wp i)
    simp only [moment,(spherical_zonal_term_one d 0 (by omega)).2,mul_one] at low
    linarith
  have mh := op4252_remainder_test (show 0< FourBand.prec by decide +kernel) h5 hn ap au hj
    (FourBand.weights_pos h5 tp pp) bounds wp nodes
    (fun i hi => FourBand.eqRoot h5 vl (roots i hi)) low
    (fun i h1 h2 => ml i h1 (by omega)) _ (FourBand.checked hd (by omega))
  refine ⟨f,f0,fp,f1,f2,f3,f4,fz,?_⟩
  constructor
  · refine ⟨2*n+4,f,f0,?_,fz,rfl⟩
    intro k hk hu
    rcases (by omega : k=2*n+1 ∨ k=2*n+2 ∨ k=2*n+3 ∨ k=2*n+4) with rfl|rfl|rfl|rfl
    · exact f1.le
    · exact f2.le
    · exact f3.le
    · exact f4.le
  · rintro _ ⟨j,g,g0,gt,gz,rfl⟩
    apply le_of_mul_le_mul_left _ ap
    change _ ≤ α*spherical_zonal_series d (2*n+4) f 1
    rw [fv]
    exact MonicOrder.upper h5 wp nodes low ml
      (fun k hk _ => if h : k ≤ 2*n+4 then small k hk h else mh k (by omega)) g g0 gt gz
