import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourScanPrices
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_four_fractional_prices

Topic: social_choice   Node: f56329855a2a

Provenance: helper lemma. OP-4157, IN-2704. Independent extension of the adaptive scan by interpolation of slot prices with simultaneous roles at three levels. Experiments 76947, 76955 and 76962. See state/campaigns/condorcet_four_tools/fractional_scan.md and the AFTD tool condorcet_fractional_scan.

For at most four groups each with at most four slots, the table price is nonnegative and at most .51714 less .00545 for every missing slot out of sixteen. Increasing by one in each of a set T of rows adds at least .00545 per row. At any larger initial counts still permitting this increase, after deleting a set H of rows the gain from the increase is at most max(1, twice the size of H) times the original gain. Finally, for every y in [0,1] the expected gain in the pass test on rows H with positive counts is bounded by the full gain of the corresponding slots times the specified piecewise linear charge at 1−y.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset
namespace Third
open TwoScan
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

abbrev L : ℕ := 1000000000

lemma tangent (F V G a b c d x z Q : ℝ)
    (hx : 0 ≤ x) (h1 : x ≤ 1) (fv : F ≤ V) (gf : G ≤ F)
    (ca : 0 ≤ c) (dc : d ≤ c) (dz : 0 ≤ d) (bz : 0 ≤ b) (zz : 0 ≤ z)
    (mz : 1000*(a+b-F)+d*(V-F) ≤ z)
    (test : z^2 ≤ 4000*b*c*(V-F))
    (ctl : Q ≤ G ∨ Q ≤ a+b*(1-x)) :
    1000*x*(Q-F) ≤ (c-d*x)*(V-F) := by
  rcases ctl with h|h
  · apply le_trans (b:=0)
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (h.trans gf))
    apply mul_nonneg _ (sub_nonneg.mpr fv)
    nlinarith only [dc,mul_le_mul_of_nonneg_left h1 dz]
  have ff := sub_nonneg.mpr fv
  have mid : x*z ≤ 1000*b*x^2+c*(V-F) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left test (sq_nonneg x),
      sq_nonneg (1000*b*x^2-c*(V-F))]
  linarith only [mid,mul_le_mul_of_nonneg_left h hx,mul_le_mul_of_nonneg_left mz hx]

def test (m v f g h c d : ℕ) : Prop :=
  let w := R^(m+2)
  let a := (m+1)*h^(m+2)*L - m*h^(m+1)*g*R
  let l := L*w + (m+1)*h^m*g*R^2
  let r := (m+2)*h^(m+1)*L*R
  let z := 1000*(a+(l-r))+d*(v*w-f*w) - 1000*(f*w)
  f ≤ v ∧ g ≤ f ∧ d ≤ c ∧ r ≤ l ∧ z^2 ≤ 4000*(l-r)*c*(v*w-f*w)

instance (m v f g h c d : ℕ) : Decidable (Third.test m v f g h c d) := by
  unfold Third.test
  infer_instance

lemma natural (v f g a l r c d : ℕ) (fv : f ≤ v) (gf : g ≤ f) (dc : d ≤ c) (rl : r ≤ l)
    (ok : (1000*(a+(l-r))+d*(v-f) - 1000*f)^2 ≤ 4000*(l-r)*c*(v-f))
    (y : ℝ) (hy : 0 ≤ y) (h1 : y ≤ 1) (Q : ℝ)
    (ctl : Q ≤ g ∨ Q ≤ (a:ℝ) + ((l:ℝ)-r)*y) :
    1000*(1-y)*(Q-f) ≤ ((c:ℝ)-d*(1-y))*(v-f:ℝ) := by
  let z := 1000*(a+(l-r))+d*(v-f)-1000*f
  have cover : 1000*(a+(l-r))+d*(v-f) ≤ 1000*f+z := by unfold z; omega
  have cz : 1000*((a:ℝ)+((l-r:ℕ):ℝ))+(d:ℝ)*((v-f:ℕ):ℝ) ≤ 1000*f+(z:ℝ) := by exact_mod_cast cover
  have cc : (z:ℝ)^2 ≤ 4000*((l-r:ℕ):ℝ)*c*((v-f:ℕ):ℝ) := by exact_mod_cast ok
  rw [Nat.cast_sub rl,Nat.cast_sub fv] at cc cz
  apply tangent _ _ g a ((l:ℝ)-r) _ _ _ z Q (by linarith) (by linarith) (by exact_mod_cast fv)
    (by exact_mod_cast gf) (by positivity) (by exact_mod_cast dc) (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast rl)) (by positivity) (by linarith only [cz]) cc
  rwa [sub_sub_cancel]

lemma scaled (m v f g h c d : ℕ) (ok : Third.test m v f g h c d)
    (y : ℝ) (hy : 0 ≤ y) (h1 : y ≤ 1) :
    1000*(1-y)*((1-y^(m+1))*y*L + y^(m+1)*g - f) ≤
      ((c:ℝ)-d*(1-y))*(v-f:ℝ) := by
  let w := R^(m+2)
  let a := (m+1)*h^(m+2)*L - m*h^(m+1)*g*R
  let l := L*w + (m+1)*h^m*g*R^2
  let r := (m+2)*h^(m+1)*L*R
  let U : ℝ := (h:ℝ)/R
  let Q : ℝ := ((1-y^(m+1))*y*L + y^(m+1)*g) * w
  obtain ⟨fv,gf,dc,rl,z⟩ := ok
  have dr : 0 < (L:ℝ) := by norm_num [L]
  have rr : 0 < (R:ℝ) := by norm_num [R]
  have wp : 0 < (w:ℝ) := by unfold w; push_cast; positivity
  have hpow (j : ℕ) : U^j*(R:ℝ)^j = (h:ℝ)^j := by
    rw [← mul_pow]
    unfold U
    rw [div_mul_cancel₀ _ rr.ne']
  have b : 1000*(1-y)*(Q-((f*w:ℕ):ℝ)) ≤ ((c:ℝ)-d*(1-y))*(((v*w:ℕ):ℝ)-((f*w:ℕ):ℝ)) := by
    apply Third.natural (v*w) (f*w) (g*w) a l r c d (Nat.mul_le_mul_right _ fv)
      (Nat.mul_le_mul_right _ gf) dc rl z y hy h1
    have lift : Q = ((1-y^(m+1))*y + y^(m+1)*((g:ℝ)/L))*((L:ℝ)*w) := by
      unfold Q
      field_simp
    rw [lift]
    rcases touch U y ((g:ℝ)/L) (div_nonneg (by positivity) rr.le) hy h1 m with j|j
    · left
      apply (mul_le_mul_of_nonneg_right j (mul_pos dr wp).le).trans_eq
      push_cast
      field_simp
    right
    apply (mul_le_mul_of_nonneg_right j (mul_pos dr wp).le).trans
    have ha : (m+1)*h^(m+2)*L ≤ a + m*h^(m+1)*g*R := by unfold a; exact Nat.sub_le_iff_le_add.mp le_rfl
    have ha' : ((m:ℝ)+1)*h^(m+2)*L ≤ (a:ℝ) + m*(h:ℝ)^(m+1)*g*R := by exact_mod_cast ha
    have E : (w:ℝ) = (R:ℝ)^(m+2) := by simp [w]
    have e0 : U^m*w = (h:ℝ)^m*(R:ℝ)^2 := by rw [E,pow_add (R:ℝ) m 2,← mul_assoc,hpow]
    have e1 : U^(m+1)*w = (h:ℝ)^(m+1)*R := by rw [E,pow_succ (R:ℝ) (m+1),← mul_assoc,hpow]
    have e2 : U^(m+2)*w = (h:ℝ)^(m+2) := by rw [E,hpow]
    have can : (g:ℝ)/L * L = g := div_mul_cancel₀ _ dr.ne'
    unfold l r
    simp only [Nat.cast_add, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    norm_num [L,R] at ha' e0 e1 e2 ⊢
    have u0 := congrArg (fun u => u * (((m:ℝ)+1)*g*y)) e0
    have u1 := congrArg (fun u => u * ((m:ℝ)*g+((m:ℝ)+2)*1000000000*y)) e1
    have u2 := congrArg (fun u => u * (((m:ℝ)+1)*1000000000)) e2
    linarith only [ha',u0,u1,u2]
  apply le_of_mul_le_mul_right _ wp
  unfold Q at b
  simp only [Nat.cast_mul] at b
  linarith only [b]

def val (n : ℕ) := (517139264511672697505815171499573524492944721503193142496919354490247222483170665487250870480154374472623918469275626461270112449047330489146435482581163475357304467506092471651814463759946455619895451832058443249050429883054453244321445216448436609186432315715423114115408454186410352392400484531384337220356955935456987941450422640443198751435347508439493261431601363423054869418687754409467717394560311419843740411727132402381340396746868386233654369648965370228524359503295341020693307826559371707147363590508354244687348610215338096970319481889318354988307629730285053332243664950239758897229033609206013773152661000000000000 / L^(ix n))%L
def tg (a b j : ℕ) := (([0,
  6207685648816537894260437935790026210505293676107061615128399585203801698419390824247734177433825566321273402807211011796925590913776076343494247690719003223696698064308151822937646613360892420115368168244914122171000214868855893702021298376157632685487813084085108574259637504481690655001487514666221761086526285129547767425283106238777082821236919438951038197919229994625539760855449675712239261215758437755142889197400070978549891275847300798361689753940817098780256687350727837245276513929560219156816893124076654557818273897771898687437318242216298186968514433614767344844150572100811696552979598020632876702470154651457623506293265516361603208176970132599257896522907796158456999150975895546262,
  6599733753396512199565483416017734738403694278694258896047018112219210014044509758277739453134262289417678998659230431801708019091512938578451760978953279891553346017879772881217102443408134381560601690468108718234676102775552750315290798060018138533517666611738763675866901541842460317604724665567227403710365947642451098433049642234237262315122652092839756667221036255893564701886963459530313353112726212470620602441366390044820995486148027249926451330679680127464063778303770698425270805183970227367368038155582936392833104033709970471788468877182224128687736062182409357308967985922057772081423395280940619105802779063968491467536363349711236662719242243824688620458178077715202647808515393862543,
  6799513065345299143787189723589821774230273501580151899885089700427499472966079670146143951506696626197328899980130333380015053885594518001418279400605332398793664698331036017872910182437423411035432611251722269409154307415683786272066372302037481709105104003569729943811502730359281803083795269871148191012214641631833303413204992892585751559200385579531161394507677838798690962419983165836639879051979446525902311477185876298135835552589000853741299806015716329052911771542889820159991481007593565270722786487600213386233649429246766901900311229164207507905231429483819273691791631764113818194985807754456384641146635449787793727000294394184259723743490500731641507720404652986635989324786753012114,
  6933500394423698928305777236810276490140759364183060533190359880398968806199317879619743465013200909621886667033947739331169847758688646629117148170147208450219033313851361347539789068117451741182862963922384639855658184863347742212984997956892237925940260060770775943050376536330467020115223170215703077423479449205059582324866468909023076305345525148670784289345904193783064217489472447566397048745006473401644668231280412126382008604049574523747436161678443033241064147214130553880492618012398653857001765129551613053019500904094558411117094629927772759071247442174973690300993183870303375755146159509640497387383976320523268359871249829760990258379732451263840134383636503794839172342211134841148,
  573494145858961822903033984547282483509397480032944265473176929095166313386905907924421886717759559340638217087182928519152463482995569903463314600927924999812007095757973806511640013772958511367428266777893648419472669430857997943307587786169176146723992400668306325046953386023942149662268044458924,
  607614569870851592327666576707623510110723204750174321772529147700833795739776676292362548902630537067276793924903481925987469290425229504336804638049426342069654196130659452963627639656026721222366034112810355486654974146847245015719654767878707082225460653455297124770392901440738162626111342283566,
  622403423377248464519253064565412090138988908940002262690715315309589382420086237252083601047629300568768822600294445807641303611828443623779801988826119457115225869325438311496307270773068698188333945860104601835522462375713441904968042433024025362505026792144702031745995864102168495605044019688727,
  630898509474678399881243471428323066344646049983069398764049268682984440863971718224930111882690838416403217522891390575048679185410673813404544551950378731585575087939465240987997148768326693196299604354485712218321790880041308464428023407221390985946972162205368640524306904512999816413286350348757,
  633159863273229296116461867371990143939801070783724096429325334120171852061266829245575180168368200118880485745685065375146558365648207471218322560506212436624964885973548167203545845567613840075517956983870922019641754841148055452873613346539931896286325031862389863544922480895874183497646266255522,
  648168849919221885476580299315775100955332259093539456226317738898679070763477826267087075368612047854498025468262073160890192733978575063733054216226346102846027493729505092716325620187929682164189843102621544724565532336661458234817174060847102720235128800127451190251249104767888205031376515453151,
  657494434163585224565556895961156147792992431587261824482245573017505302552476907968609734849418564401373092470716835234953288649287547982296131738683547793879721061326760935672690732761617425351573034811346797388159004563139697568478482769843306362106911685518697096230252957034581895733841503813742,
  661596890586870800678135204622607589106782363537101520408500611511208371881874794230826343561369210595711043407554152166107639283966452005054188372944266535587939839802163526895268363721981445679710085426707958980355338315149497632691917071135356546952302618312130283048511631207385668970089050343409,
  670352133130563701830807886142397005745054136484440854054241644461232063010525406816781836514953208789060198080118369485944731850356607074231107518221023930013666599387378475458923619479203298031776108657844435111970598963152467127841369883961684369588160634287587303200798930783886219022396389700733,
  678727148407458736136743538510484121354402003320899634238347541975227403812321490934443587258890031922412876304658455720163145940159400658841242315725574160524415601693125250621781739854689331682560649453825077708367152972247755494778047380092382051209134652720792383278135095244975669428399190856160,
  5003803342581331585084695455376348853036627265177162703232817117943754214288320271739834478576571402,
  5470595886292979282366040179293990471143291525174279263358482636509730126145494866035228236511864239,
  5651631812678370675248655092582235233589984638124270428161888699976793910074854591028628288448601505,
  5742149779371771438994061729387453629386443329623729003292553890015047096582696490208246455216620500,
  5782357766125076293584959716653340854325520244370034267897656758877025373428961988724494750175326401,
  5945190103174547848538474560511599453093853845312803946616873208568081513219677174754009238364658203,
  6038508641923452012731386011889485546650588035701193890978439289134287382373747188111755664953376634,
  6082417365746511037999074652337072527738782634454052895111812018979116944177312115109369772995585952,
  6164733724290253013479236865783188265221399649886511756700262434922270205517294650799010767759102288,
  6239748636697966910019627322973335842207484180718344701246513743338946105481118592115984461464917448,
  6030006951763892502830035260042904255379897314805655158879730892908335292982705166575725903195075034,
  6169434658378378261900501882646786293963261017163503598299546437309743815570092949027120277722202439,
  6253051278947211755045670191275604290414132782706586260672995667171710019238922039089872152628718893,
  6296459907761730297794152259139915925974637195693569361567175057177293992722978117726292870122027297,
  6376275774259519565461384927899088655636940971545204825558276847139381584416486930142607004235042775,
  6455291482742517960792258457770423540980584583938405740319202752146358131925850387690751247971957809,
  6413483171958001204419068777595215974533841017442786301108575955562878011599974462413459050776450084,
  6488498086366145144062122348168890534458429009454549985546187928005413695170486579196311844100364654,
  6559512207699654650218724017166673609621672550515167854222236388845973994327884730791774486753678440,
  6626825592963620007200022111035976933716518723760065560948073301749581204403378022384870028814391568,
  34966463953181765608,
  45013837258262194964,
  48169956269913104765,
  49492006380612508953,
  50322037911054111611,
  52642126252294819111,
  53892174032969223212,
  54545199023322325367,
  55569238263878228766,
  56454272274361231730,
  53902174402974323244,
  55730244453965929303,
  56745283424519132698,
  57302304834823734573,
  58214339945323637652,
  59107374365814640684,
  58674357675576439212,
  59500389496030242017,
  60257418736448244605,
  60947445386829546971,
  56604278014442432228,
  58110335955267037304,
  59002370315756840328,
  59444387345999641827,
  60262418916450644618,
  61020448176869147215,
  60640433526659845917,
  61395462677076648503,
  62100489927466950926,
  62782516337845753285,
  61724475397258849634,
  62422502417646352046,
  63080527878011454316,
  63697551768354156451,
  64274574148675858457] : List ℕ).getD (ix a) 0 / 100001^(4*ix b+j))%100001
def checkLine (m a b j c d : ℕ) : Bool :=
  decide (Third.test m (val (a+b)) (val (a/5+b)) (val b) (tg a b j) c d)

def allLines (m a b : ℕ) : Bool :=
  checkLine m a b 0 1000 0 && checkLine m a b 1 1070 140 &&
  checkLine m a b 2 1250 410 && checkLine m a b 3 1825 1200

def priceCheck (m : ℕ) : Bool :=
  (bucket (m+1)).all fun a => (pool (3-m)).all fun b => allLines m a b

lemma checked (m : ℕ) (hm : m < 4) : priceCheck m = true := by
  interval_cases m <;> decide +kernel

def gains (n j : ℕ) := val (n+cost (j+1)) - val (n+cost j)
def levelOK : Bool :=
  (pool 3).all fun n => (List.range 4).all fun j =>
    decide (5450000 ≤ gains n j ∧ (j < 3 → gains n (j+1) ≤ gains n j))
def crossOK : Bool :=
  (pool 2).all fun n => (List.range 4).all fun j => (List.range 4).all fun k =>
    decide (gains (n+cost (k+1)) j ≤ gains (n+cost k) j)
def dropOK : Bool :=
  (List.range 3).all fun m => (pool (m+1)).all fun d => (pool (2-m)).all fun n =>
    (List.range 4).all fun j => decide (gains n j ≤ 2*(m+1)*gains (n+d) j)
lemma levels : levelOK = true := by decide +kernel
lemma crosses : crossOK = true := by decide +kernel
lemma drops : dropOK = true := by decide +kernel
lemma cap_table : val 500 ≤ 517140000 := by decide +kernel

noncomputable def q (x : ℝ) :=
  min 1 (min (1.07-0.14*x) (min (1.25-0.41*x) (1.825-1.2*x)))

noncomputable def fee (n : ℕ) := (val n:ℝ)/L
noncomputable def delta (n j : ℕ) := fee (n+cost (j+1)) - fee (n+cost j)

lemma act_cost (m a b : ℕ) (am : a ∈ bucket (m+1)) (bm : b ∈ pool (3-m))
    (hm : m < 4) (y : ℝ) (hy : 0 ≤ y) (hi : y ≤ 1) :
    (1-y)*((1-y^(m+1))*y + y^(m+1)*fee b - fee (a/5+b)) ≤
      q (1-y) * (fee (a+b) - fee (a/5+b)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Third.checked m hm) _ am) _ bm
  simp only [allLines,checkLine,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := h
  have t0 := Third.scaled _ _ _ _ _ _ _ h0 y hy hi
  have t1 := Third.scaled _ _ _ _ _ _ _ h1 y hy hi
  have t2 := Third.scaled _ _ _ _ _ _ _ h2 y hy hi
  have t3 := Third.scaled _ _ _ _ _ _ _ h3 y hy hi
  unfold fee
  norm_num [L] at t0 t1 t2 t3 ⊢
  unfold q
  rcases le_total (1:ℝ) (min (1.07-0.14*(1-y)) (min (1.25-0.41*(1-y)) (1.825-1.2*(1-y)))) with e|e
  · rw [min_eq_left e]
    linarith only [t0]
  rw [min_eq_right e]
  rcases le_total (1.07-0.14*(1-y)) (min (1.25-0.41*(1-y)) (1.825-1.2*(1-y))) with d|d
  · rw [min_eq_left d]
    linarith only [t1]
  rw [min_eq_right d]
  rcases le_total (1.25-0.41*(1-y)) (1.825-1.2*(1-y)) with k|k
  · rw [min_eq_left k]
    linarith only [t2]
  rw [min_eq_right k]
  linarith only [t3]

lemma stats (n j : ℕ) (hn : n ∈ pool 3) (hj : j < 4) :
    delta n j = (gains n j:ℝ)/L ∧ 0.00545 ≤ delta n j := by
  have h := (of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp levels _ hn) j (List.mem_range.mpr hj))).1
  have e : (val (n+cost j)+5450000) ≤ val (n+cost (j+1)) := by unfold gains at h; omega
  have r : (val (n+cost j):ℝ)+5450000 ≤ val (n+cost (j+1)) := by exact_mod_cast e
  unfold delta fee gains
  rw [Nat.cast_sub (by omega)]
  norm_num [L]
  constructor <;> linarith

lemma down_self (n i j : ℕ) (hn : n ∈ pool 3) (h : i ≤ j) (hj : j < 4) :
    delta n j ≤ delta n i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m le ih =>
    have e := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp levels _ hn)
      m (List.mem_range.mpr (by omega)))).2 (by omega)
    apply le_trans _ (ih (by omega))
    rw [(stats _ _ hn hj).1,(stats _ _ hn (show m < 4 by omega)).1]
    gcongr

lemma down_other (n i j k : ℕ) (hn : n ∈ pool 2) (hi : i < 4) (h : j ≤ k) (hk : k ≤ 4) :
    delta (n+cost k) i ≤ delta (n+cost j) i := by
  have t (u) (hu : u ≤ 4) : n+cost u ∈ pool 3 := by
    rw [Nat.add_comm]
    exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp (List.all_eq_true.mp extendPool 2 (by decide)) n hn)
        u (List.mem_range.mpr (by omega)))
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m le ih =>
    have e := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp crosses _ hn) i (List.mem_range.mpr hi))
        m (List.mem_range.mpr (by omega)))
    apply le_trans _ (ih (by omega))
    rw [(stats _ i (t _ hk) hi).1,(stats _ i (t m (by omega)) hi).1]
    gcongr

lemma remove_ratio (n d j s : ℕ) (hs : 1 ≤ s) (lim : s ≤ 3)
    (hn : n ∈ pool (3-s)) (hd : d ∈ pool s) (hj : j < 4) (hnd : n+d ∈ pool 3) :
    delta n j ≤ 2*s*delta (n+d) j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [show 3-(m+1) = 2-m by omega] at hn
  have e := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp drops m (List.mem_range.mpr (by omega))) d hd) n hn)
    j (List.mem_range.mpr hj))
  rw [(stats _ _ (pool_mono (by omega : 2-m ≤ 3) hn) hj).1,(stats _ _ hnd hj).1,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)

variable {X : Type} [DecidableEq X]
noncomputable def price (S : Finset X) (f : X → ℕ) :=
  fee (∑ i ∈ S, cost (f i))

lemma pointwise (S : Finset X) (f g : X → ℕ) (k : ℕ) (lim : S.card ≤ 3) (hk : k < 4)
    (h : ∀ i ∈ S, f i ≤ g i) (cap : ∀ i ∈ S, g i ≤ 4) :
    delta (∑ i ∈ S, cost (g i)) k ≤ delta (∑ i ∈ S, cost (f i)) k := by
  let b (T : Finset X) (i : X) := if i ∈ T then g i else f i
  let v (T : Finset X) := delta (∑ i ∈ S, cost (b T i)) k
  have fall (T : Finset X) (st : T ⊆ S) : v T ≤ v ∅ := by
    induction T using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i T hit ih =>
      obtain ⟨hi,sub⟩ := insert_subset_iff.mp st
      apply le_trans _ (ih sub)
      have size : (S.erase i).card ≤ 2 := by rw [card_erase_of_mem hi]; omega
      have mem := pool_mono size (inPool (S.erase i) (b T) (by omega) (fun j hj => by
        have hj := mem_of_mem_erase hj
        unfold b
        split
        · exact cap j hj
        exact (h j hj).trans (cap j hj)))
      have eq : (∑ j ∈ S.erase i, cost (b (insert i T) j)) =
          ∑ j ∈ S.erase i, cost (b T j) := by
        exact sum_congr rfl fun j hj => by simp [b,(mem_erase.mp hj).1]
      unfold v
      rw [← sum_erase_add _ _ hi,← sum_erase_add S (fun j => cost (b T j)) hi,eq,
        show b (insert i T) i = g i by simp [b],show b T i = f i by simp [b,hit]]
      exact down_other _ _ _ _ mem hk (h _ hi) (cap _ hi)
  have aux := fall S (by exact subset_rfl)
  have eq : (∑ i ∈ S, cost (b S i)) = ∑ i ∈ S, cost (g i) := by
    exact sum_congr rfl fun i hi => by simp [b,hi]
  unfold v at aux
  rw [eq] at aux
  simpa only [b,notMem_empty,if_false] using aux

def inc (T : Finset X) (f : X → ℕ) (i : X) := if i ∈ T then f i+1 else f i

lemma row (S : Finset X) (f : X → ℕ) (i : X) (hi : i ∈ S) :
    price S (inc {i} f) - price S f = delta (∑ j ∈ S.erase i, cost (f j)) (f i) := by
  have eq : (∑ j ∈ S.erase i, cost (inc {i} f j)) = ∑ j ∈ S.erase i, cost (f j) :=
    sum_congr rfl fun j hj => by simp [inc,(mem_erase.mp hj).1]
  unfold price
  rw [← sum_erase_add _ _ hi,← sum_erase_add S (fun j => cost (f j)) hi,eq,
    show inc {i} f i = f i+1 by simp [inc]]
  rfl

lemma discount_row (S H : Finset X) (hs : H ⊆ S) (lim : S.card ≤ 4)
    (f g : X → ℕ) (h : ∀ j ∈ S, f j ≤ g j) (cap : ∀ j ∈ S, g j ≤ 4)
    (i : X) (hi : i ∈ S) (ki : g i < 4) :
    0.00545 ≤ price S (inc {i} f) - price S f ∧
    price (S \ H) (inc {i} g) - price (S \ H) g ≤
      (if H.card = 0 then 1 else 2*(H.card:ℝ)) * (price S (inc {i} f) - price S f) := by
  let n (T : Finset X) (p : X → ℕ) := ∑ j ∈ T, cost (p j)
  have sz : (S.erase i).card ≤ 3 := by rw [card_erase_of_mem hi]; omega
  have s : S.erase i ⊆ S := erase_subset _ _
  have mem : n (S.erase i) g ∈ pool 3 :=
    pool_mono sz (inPool _ _ (by omega) (fun j hj => cap j (s hj)))
  have bound : delta (n (S.erase i) g) (g i) ≤ delta (n (S.erase i) f) (f i) :=
    (down_self _ _ _ mem (h _ hi) ki).trans
      (pointwise _ f g _ sz (lt_of_le_of_lt (h _ hi) ki)
        (fun j hj => h j (s hj)) (fun j hj => cap j (s hj)))
  rw [row S f i hi]
  have low := (stats _ _ mem ki).2.trans bound
  refine ⟨low,?_⟩
  by_cases yes : H.card = 0
  · rw [if_pos yes,one_mul,card_eq_zero.mp yes,sdiff_empty,row _ g i hi]
    exact bound
  rw [if_neg yes]
  by_cases del : i ∈ H
  · have eq : price (S \ H) (inc {i} g) = price (S \ H) g := by
      unfold price
      apply congrArg fee
      apply sum_congr rfl
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact (mem_sdiff.mp hj).2 del
      simp [inc,ne]
    rw [eq,sub_self]
    exact mul_nonneg (by positivity) (le_trans (by norm_num) low)
  have sub : H ⊆ S.erase i := fun j hj => mem_erase.mpr
    ⟨by rintro rfl; contradiction,hs hj⟩
  have q := (card_le_card sub).trans sz
  have ne : i ∈ S \ H := mem_sdiff.mpr ⟨hi,del⟩
  rw [row _ _ _ ne]
  have es : (S \ H).erase i = (S.erase i) \ H := by ext; simp [and_assoc]
  rw [es]
  let B := (S.erase i) \ H
  have bs : B ⊆ S := Subset.trans sdiff_subset s
  have bd : B.card ≤ 3-H.card := by unfold B; rw [card_sdiff_of_subset sub]; omega
  have mb : n B g ∈ pool (3-H.card) :=
    pool_mono bd (inPool _ _ (by omega) (fun j hj => cap j (bs hj)))
  have md : n H g ∈ pool H.card := inPool _ _ (by omega) (fun j hj => cap j (hs hj))
  have eq : n B g + n H g = n (S.erase i) g := by
    rw [Nat.add_comm]
    exact split_sum sub _
  have tmp := remove_ratio _ _ _ _ (by omega) q mb md ki (eq.symm ▸ mem)
  rw [eq] at tmp
  exact tmp.trans (mul_le_mul_of_nonneg_left bound (by positivity))

noncomputable def ratio (s : ℕ) : ℝ := if s=0 then 1 else 2*(s:ℝ)

lemma rows (S H T : Finset X) (hs : H ⊆ S) (ht : T ⊆ S) (lim : S.card ≤ 4)
    (f g : X → ℕ) (h : ∀ j ∈ S, f j ≤ g j) (cap : ∀ j ∈ S, inc T g j ≤ 4) :
    0.00545*(T.card:ℝ) ≤ price S (inc T f) - price S f ∧
    price (S \ H) (inc T g) - price (S \ H) g ≤
      ratio H.card * (price S (inc T f) - price S f) := by
  induction T using Finset.induction_on with
  | empty => simp [show ∀ g : X → ℕ, inc ∅ g = g by intro g; funext; simp [inc]]
  | @insert i T hit ih =>
    obtain ⟨hi,sub⟩ := insert_subset_iff.mp ht
    have c (j) (hj : j ∈ S) : inc T g j ≤ 4 := by
      have := cap j hj
      simp only [inc,mem_insert] at this ⊢
      split_ifs at * <;> grind
    have d (j) (hj : j ∈ S) : inc T f j ≤ inc T g j := by
      unfold inc
      split <;> have := h j hj <;> omega
    have e : inc T g i < 4 := by
      have := cap i hi
      simp [inc,hit] at this ⊢
      omega
    have eq (p : X → ℕ) : inc (insert i T) p = inc {i} (inc T p) := by
      funext j
      by_cases a : j=i
      · subst j; simp [inc,hit]
      simp [inc,a]
    obtain ⟨a,b⟩ := ih sub c
    obtain ⟨u,v⟩ := discount_row S H hs lim _ _ d c i hi e
    rw [eq,eq,card_insert_of_notMem hit]
    push_cast
    change _ ≤ ratio H.card * _ at v
    constructor
    · linarith only [a,u]
    linarith only [b,v]

lemma linear (S : Finset X) (f : X → ℕ) (lim : S.card ≤ 4) (hf : ∀ i ∈ S, f i ≤ 4) :
    price S f ≤ 0.51714 - 0.00545*(16 - ∑ i ∈ S, (f i:ℝ)) := by
  let w (a : X → ℕ) := ∑ i ∈ S, (a i:ℝ)
  let t (j : ℕ) := fun i => min 4 (f i+j)
  have up (j : ℕ) : price S f - 0.00545*w f ≤ price S (t j) - 0.00545*w (t j) := by
    induction j with
    | zero =>
      have e : ∀ i ∈ S, t 0 i = f i := fun i hi => by simp [t,Nat.min_eq_right (hf i hi)]
      have q : w (t 0) = w f := sum_congr rfl (fun i hi => by rw [e i hi])
      have z : price S (t 0) = price S f := congrArg fee (sum_congr rfl fun i hi => by rw [e i hi])
      rw [q,z]
    | succ j ih =>
      let T := S.filter fun i => t j i < 4
      have e : ∀ i ∈ S, inc T (t j) i = t (j+1) i := by
        intro i hi
        simp [inc,T,hi,t]
        split <;> omega
      have r := (rows S ∅ T (empty_subset _) (filter_subset _ _) lim (t j) (t j)
        (fun _ _ => le_rfl) (fun i hi => by rw [e _ hi]; exact min_le_left _ _)).1
      have eq : price S (inc T (t j)) = price S (t (j+1)) :=
        congrArg fee (sum_congr rfl fun i hi => by rw [e i hi])
      have plus : w (t (j+1)) = w (t j)+T.card := by
        have add : ∀ i ∈ S, (t (j+1) i:ℝ) = (t j i:ℝ) + if i ∈ T then (1:ℝ) else 0 := by
          intro i hi
          rw [← e i hi]
          unfold inc
          split <;> simp
        unfold w
        rw [sum_congr rfl add,sum_add_distrib,← sum_filter,
          show S.filter (fun i => i ∈ T) = T by ext i; simp [T],sum_const,nsmul_eq_mul,mul_one]
      rw [eq] at r
      linarith only [ih,r,plus]
  have eq : (∑ i ∈ S, cost (t 4 i)) = S.card*125 := by
    have e (i) : t 4 i = 4 := by unfold t; omega
    simp [e,cost]
  have mass : w (t 4) = (S.card:ℝ)*4 := by
    have e (i) : t 4 i = 4 := by unfold t; omega
    simp [w,e]
  have b : fee (S.card*125) ≤ 0.51714 - 0.00545*(16-(S.card:ℝ)*4) := by
    have k : ∀ n : ℕ, n ≤ 4 → val (n*125) + 5450000*(16-4*n) ≤ 517140000 := by
      intro n hn; interval_cases n <;> decide +kernel
    have p : 4*S.card ≤ 16 := by omega
    have v : (val (S.card*125):ℝ)+5450000*((16-4*S.card:ℕ):ℝ) ≤ 517140000 :=
      by exact_mod_cast k _ lim
    rw [Nat.cast_sub p] at v
    norm_num [fee,L] at v ⊢
    linarith
  have a := up 4
  unfold price at a
  rw [eq,mass] at a
  change price S f ≤ 0.51714-0.00545*(16-w f)
  unfold price
  linarith only [a,b]

lemma pay (S : Finset X) (f : X → ℕ) (lim : S.card ≤ 4) (hf : ∀ i ∈ S, f i ≤ 4)
    (H : Finset X) (hs : H ⊆ S) (pos : ∀ i ∈ H, 0 < f i)
    (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    let F := price S (fun i => if i ∈ H then f i-1 else f i)
    (1-y) * ((1-y^H.card)*y+y^H.card*price (S \ H) f - F) ≤
      q (1-y) * (price S f-F) := by
  by_cases yes : H.Nonempty
  · dsimp only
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
    have eq : ∑ i ∈ S, cost (if i ∈ H then f i-1 else f i) = a/5+b := by
      rw [← split_sum hs,← show ∑ i ∈ H, cost (f i - 1) = a/5 from lowered H f h]
      exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [if_pos hi])
        (sum_congr rfl fun i hi => by rw [if_neg (mem_sdiff.mp hi).2])
    have other : ∑ i ∈ S, cost (f i) = a+b := (split_sum hs (fun i => cost (f i))).symm
    have res := act_cost _ _ _ ha hb (by omega) y hy hy1
    rw [em] at res
    unfold price
    rw [eq,other]
    exact res
  rw [not_nonempty_iff_eq_empty.mp yes]
  simp

end Third

open Third

theorem condorcet_four_fractional_prices {X : Type} [DecidableEq X]
    (S : Finset X) (f : X → ℕ) (lim : S.card ≤ 4) (hf : ∀ i ∈ S, f i ≤ 4) :
    (0 ≤ price S f ∧ price S f ≤ 0.51714 - 0.00545*(16 - ∑ i ∈ S, (f i:ℝ))) ∧
    (∀ H T : Finset X, H ⊆ S → T ⊆ S → ∀ g : X → ℕ, (∀ i ∈ S, f i ≤ g i) →
      (∀ i ∈ S, inc T g i ≤ 4) →
      0.00545*(T.card:ℝ) ≤ price S (inc T f) - price S f ∧
      price (S \ H) (inc T g) - price (S \ H) g ≤
        ratio H.card * (price S (inc T f) - price S f)) ∧
    ∀ H : Finset X, H ⊆ S → (∀ i ∈ H, 0 < f i) →
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      let F := price S (fun i => if i ∈ H then f i-1 else f i)
      (1-y)*((1-y^H.card)*y + y^H.card*price (S \ H) f - F) ≤
        q (1-y)*(price S f-F) := by
  refine ⟨⟨?_,Third.linear S f lim hf⟩,fun H T hs ht g h cap => rows S H T hs ht lim f g h cap,
    Third.pay S f lim hf⟩
  unfold price fee
  positivity
