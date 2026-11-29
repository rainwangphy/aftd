import AFTD.Prelude
import AFTD.Kb.Tcs.Op309SourceForestOddCycleKernel
import AFTD.Kb.Tcs.Op309Girth9BlockRingGraphProperties
import AFTD.Kb.Tcs.Op309TripleStarForestProperties
import AFTD.Kb.Tcs.Op309TripleStarForestDegrees
import AFTD.Kb.Tcs.Op309Girth9BlockRingRichColoring
import AFTD.Kb.Tcs.Op309Girth9BlockRingUntouchedBlockObstruction
import AFTD.Kb.Tcs.Op309Girth9BlockRingUnchangedBlockKeepsPairs
import AFTD.Kb.Tcs.SimpleGraphIsAcyclicOfUniqueLowerNeighbor
import AFTD.Kb.Tcs.Op309PaddedAlmostStarPortGraphValid
import AFTD.Kb.Tcs.Op309CanonicalPaddedPortClasses
import AFTD.Kb.Tcs.Op309PaddedBoundaryPort
import AFTD.Kb.Tcs.Op309SelectedEdgeGraph
import AFTD.Kb.Tcs.SimpleGraphIsRichNeighborColoring
import AFTD.Kb.Tcs.Op309Girth9ExampleGraphProperties
import AFTD.Kb.Tcs.Op309UncoloredAlmostStarForest
import AFTD.Kb.Tcs.SimpleGraphEdgeIsRich
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# op309_girth9_acyclic_source_unbounded_switch_cost

Topic: graphs   Node: 0588c47bd5ca

Provenance: helper lemma. OP-309 independent girth-nine source-forest quotient obstructions, experiments 42423–42424.

For every k at least two, a connected cubic girth-nine graph has a spanning P3 forest with a selected-rich five-coloring and an acyclic-source clique-five canonical pairing whose five-color repair requires changing at least k P3 pairings.
-/

set_option maxRecDepth 100000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000

def in1267_QC : ℕ := 16708010492761643375402624498809252432151972613860701312190529191404441979925712034629406506825851099541007390435526846373520488116812235388278308480476120570936572749932961325387472948744276042935396545657329891327226650332118228151026096250910221811096067844901460131442096341709675607283864394465082000539327899386799122587790730091837598209981001629367313775808516954452221773183838668400294212707265464213309397856346039143165600414190991257794845398967258313235046380489714705722594101243935560892782675156108076225292321957364440916654693180589670791473983595405717421496768735878317056
def in1267_qt (u i : ℕ) : ℕ := (in1267_QC >>> (5 * (3 * u + i))) % 32
def in1267_qab (a b : ℕ) : ℕ :=
  if b = in1267_nb a 0 then in1267_qt a 0
  else if b = in1267_nb a 1 then in1267_qt a 1 else in1267_qt a 2
def in1267_cls (a b : ℕ) : ℕ := in1267_qab (min a b) (max a b) % 24
def in1267_WM : ℕ := 486487372821558859679427318160276140656201551946493545988656690104144724169985996878530866715424489979816266112017571864299776379168266176629391633642406576502618456062
def in1267_W (a b : ℕ) : Bool := Nat.testBit in1267_WM (24 * a + b)
def in1267_SM : ℕ := 374144463758202873349543841492428797575235075309740
def in1267_S0 (a b : ℕ) : Bool := Nat.testBit in1267_SM (24 * a + b)
def in1267_HM : ℕ := 984818244535754528103548937387967648
def in1267_H (a : ℕ) : ℕ := (in1267_HM >>> (5 * a)) % 32
def in1267_Q0 (a b : ℕ) : Bool :=
  in1267_W a b || (a == 8 && (b == 0 || b == 5)) || (b == 8 && (a == 0 || a == 5))
def in1267_NB : ℕ := 12059077046208159279532122555119294186298805195488054459255930350814058870307854130848718132040351155358125952528713755858256619516472033462317178066204153349783619161388424124508397582128570297672669873595372839943278961966317299665024639390203175230918328263941572336553705094975992834139940766209114910711138391543338601005566771131129905418007866098797176493788120891015911996102577096269965934406161169387602990654630574316519541488204617123726652919102723043729914205646794848456051775446799917301157316664981962518465383038250975884855210771369091272028256987477094900663664609189279672766659398702493838735947153025716172062029977127804129642358286901160548196369209552099352855922404444961775947371165037144098940758533409976197492145603330953308749981116202291223823412162054696675899513170793067517591281926167375517509817703507865580689478437932442936262529728716533479736312181940705946168294433781548400748660085841356249146941261743840132116401246318871680711773499080584604953240055021733075821491999024758237230182572984866231335893195041682055725356961475212554251468150251570949608774482801862297391607649922414086368277870850635513744915135040801924215181480963446049986308694392369622402703960340371457837674324429694578264147459349282599755631589583628839023652108845312192542649244420152007306039048859220287602652348525543901155689486051085731500679191579441775336971330819124401185210730297735341115405486800640504547186494543546538900315268095998622335825232564123556360815284209706107450896597950693768162829861886384378268986164251907712803086387965015853318583318909690769117026456654358151190032754798167059001060180524832583137861762299836459276283749300049148965959950739487329174745186553327929944158839149597771894210601791550870867476393381729886535321959327956539009227427583701480202011707229746482571636250993107548230500450141851754784994797360649482604876845388964215955724792493230630561580595544398761741449694345680710160768674386216931459528322305449610783769779254505162657536273448397222033364158318615659631984092060854032672738447895783067441661788744161452098298583823334264506620510245748736
def in1267_nw (v i : ℕ) : ℕ := (in1267_NB >>> (18 * (3 * v + i))) % 262144
def in1267_dp (v i : ℕ) : ℕ := in1267_nw v i % 128
def in1267_fl (v i : ℕ) : ℕ := (in1267_nw v i / 128) % 2
def in1267_pv (v i : ℕ) : ℕ := (in1267_nw v i / 256) % 256
def in1267_pi (v i : ℕ) : ℕ := in1267_nw v i / 65536
def in1267_RB : ℕ := 1101894491289566312658771628129635339190879812515803801490395179293082113
def in1267_r0 (c : ℕ) : ℕ := (in1267_RB >>> (10 * c)) % 256
def in1267_ri (c : ℕ) : ℕ := ((in1267_RB >>> (10 * c)) / 256) % 4

theorem in1267_cls_comm (a b : ℕ) : in1267_cls a b = in1267_cls b a := by
  unfold in1267_cls; rw [min_comm, max_comm]

theorem in1267_cls_lt (a b : ℕ) : in1267_cls a b < 24 := Nat.mod_lt _ (by norm_num)

theorem in1267_nc_pair : ∀ t, t < 44 → ∀ s, s < 2 → ∀ i, i < 3 → ∀ i', i' < 3 → ∀ l, l < 3 →
    ∀ l', l' < 3 → i ≠ i' → l ≠ l' →
    in1267_nb (3 * t + 1 + s) i / 3 ≠ t → in1267_nb (3 * t + 1 + s) i' / 3 ≠ t →
    in1267_nb (3 * t + 2 - s) l / 3 ≠ t → in1267_nb (3 * t + 2 - s) l' / 3 ≠ t →
    (in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i) =
        in1267_cls (3 * t + 2 - s) (in1267_nb (3 * t + 2 - s) l) ∧
      in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i') =
        in1267_cls (3 * t + 2 - s) (in1267_nb (3 * t + 2 - s) l')) ∨
    (in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i) =
        in1267_cls (3 * t + 2 - s) (in1267_nb (3 * t + 2 - s) l') ∧
      in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i') =
        in1267_cls (3 * t + 2 - s) (in1267_nb (3 * t + 2 - s) l)) := by
  decide +kernel

theorem in1267_nc_tri : ∀ t, t < 44 → ∀ s, s < 2 → ∀ i, i < 3 → ∀ i', i' < 3 → ∀ m, m < 3 →
    i ≠ i' → in1267_nb (3 * t + 1 + s) i / 3 ≠ t → in1267_nb (3 * t + 1 + s) i' / 3 ≠ t →
    in1267_nb (3 * t) m / 3 ≠ t →
    in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i) ≠
      in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i') ∧
    in1267_W (in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i))
      (in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i')) = true ∧
    (3 * t = 39 → m = 0 →
      (in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i) = 0 ∨
        in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i) = 5) ∧
      (in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i') = 0 ∨
        in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i') = 5)) ∧
    (¬ (3 * t = 39 ∧ m = 0) →
      in1267_cls (3 * t) (in1267_nb (3 * t) m) ≠
        in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i) ∧
      in1267_cls (3 * t) (in1267_nb (3 * t) m) ≠
        in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i') ∧
      in1267_W (in1267_cls (3 * t) (in1267_nb (3 * t) m))
        (in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i)) = true ∧
      in1267_W (in1267_cls (3 * t) (in1267_nb (3 * t) m))
        (in1267_cls (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i')) = true) := by
  decide +kernel

def in1267_cl4 (a b c d : ℕ) : Prop :=
  ∀ e, e < 24 → in1267_Q0 a e = true → in1267_Q0 b e = true → in1267_Q0 c e = true →
      in1267_Q0 d e = true →
    ∀ f, f < 24 → in1267_Q0 a f = true → in1267_Q0 b f = true → in1267_Q0 c f = true →
      in1267_Q0 d f = true → in1267_Q0 e f = true → False

instance (a b c d : ℕ) : Decidable (in1267_cl4 a b c d) :=
  inferInstanceAs (Decidable (∀ e, e < 24 → in1267_Q0 a e = true → in1267_Q0 b e = true →
    in1267_Q0 c e = true → in1267_Q0 d e = true →
    ∀ f, f < 24 → in1267_Q0 a f = true → in1267_Q0 b f = true → in1267_Q0 c f = true →
      in1267_Q0 d f = true → in1267_Q0 e f = true → False))

theorem in1267_nc_cl4 : ∀ a, a < 24 → ∀ b, b < 24 → in1267_Q0 a b = true →
    ∀ c, c < 24 → in1267_Q0 a c = true → in1267_Q0 b c = true →
    ∀ d, d < 24 → in1267_Q0 a d = true → in1267_Q0 b d = true → in1267_Q0 c d = true →
    in1267_cl4 a b c d := by
  decide +kernel

theorem in1267_nc_clique : ∀ a, a < 24 → ∀ b, b < 24 → in1267_Q0 a b = true →
    ∀ c, c < 24 → in1267_Q0 a c = true → in1267_Q0 b c = true →
    ∀ d, d < 24 → in1267_Q0 a d = true → in1267_Q0 b d = true → in1267_Q0 c d = true →
    ∀ e, e < 24 → in1267_Q0 a e = true → in1267_Q0 b e = true → in1267_Q0 c e = true →
      in1267_Q0 d e = true →
    ∀ f, f < 24 → in1267_Q0 a f = true → in1267_Q0 b f = true → in1267_Q0 c f = true →
      in1267_Q0 d f = true → in1267_Q0 e f = true → False :=
  fun a ha b hb hab c hc hac hbc d hd had hbd hcd =>
    in1267_nc_cl4 a ha b hb hab c hc hac hbc d hd had hbd hcd

theorem in1267_nc_W_irrefl : ∀ a, a < 24 → in1267_W a a = false := by decide +kernel

theorem in1267_nc_S1 : ∀ v, v < 132 → v % 3 ≠ 0 → ∀ i, i < 3 → ∀ i', i' < 3 → i ≠ i' →
    in1267_nb v i / 3 ≠ v / 3 → in1267_nb v i' / 3 ≠ v / 3 →
    in1267_S0 (in1267_cls v (in1267_nb v i)) (in1267_cls v (in1267_nb v i')) = true := by
  decide +kernel

theorem in1267_nc_S2 : ∀ a, a < 24 → ∀ b, b < 24 → in1267_S0 a b = true →
    in1267_H a ≠ in1267_H b := by decide +kernel

theorem in1267_nc_S3 : ∀ v, v < 24 → ∀ u, u < 24 → ∀ w, w < 24 → in1267_S0 v u = true →
    in1267_S0 v w = true → in1267_H u < in1267_H v → in1267_H w < in1267_H v → u = w := by
  decide +kernel

theorem in1267_nc_pairs : ∀ t ∈ ([(1,6,2,10), (1,67,2,91), (4,29,5,23), (4,88,5,71), (7,21,8,30), (7,65,8,125), (2,10,11,13), (10,116,11,113), (11,13,14,16), (13,79,14,85), (14,16,17,18), (16,106,17,115), (19,28,20,22), (19,124,20,38), (20,22,5,23), (22,46,23,110), (25,94,26,104), (25,97,26,89), (19,28,4,29), (28,112,29,62), (3,31,32,35), (9,31,24,32), (0,34,32,35), (27,34,15,35), (12,37,38,88), (37,53,20,38), (40,61,41,44), (40,71,41,116), (43,62,44,73), (43,103,41,44), (22,46,47,95), (46,80,47,118), (49,77,50,92), (49,115,50,98), (52,124,53,104), (52,128,37,53), (55,103,56,113), (55,119,56,64), (58,89,59,76), (58,127,59,67), (40,61,29,62), (61,128,43,62), (56,64,7,65), (64,100,65,85), (1,67,68,109), (59,67,68,131), (70,80,5,71), (70,122,40,71), (44,73,74,119), (73,121,74,131), (59,76,49,77), (76,94,77,79), (13,79,70,80), (77,79,46,80), (82,97,83,127), (82,110,83,91), (14,85,86,122), (65,85,86,92), (4,88,58,89), (38,88,26,89), (2,91,50,92), (83,91,86,92), (25,94,47,95), (76,94,95,109), (25,97,50,98), (82,97,98,107), (64,100,101,125), (100,130,101,118), (43,103,26,104), (55,103,53,104), (16,106,98,107), (106,121,107,112), (68,109,23,110), (95,109,82,110), (28,112,11,113), (107,112,56,113), (17,115,10,116), (49,115,41,116), (47,118,74,119), (101,118,55,119), (73,121,86,122), (106,121,70,122), (19,124,8,125), (52,124,101,125), (58,127,61,128), (83,127,52,128), (33,130,68,131), (100,130,74,131)] : List (ℕ × ℕ × ℕ × ℕ)),
    in1267_cls t.1 t.2.1 = in1267_cls t.2.2.1 t.2.2.2 ∧ t.1 < 132 ∧ t.2.1 < 132 ∧ t.2.2.1 < 132 ∧
      t.2.2.2 < 132 ∧ ¬ (t.1 = 39 ∧ t.2.1 = 36) ∧ ¬ (t.1 = 36 ∧ t.2.1 = 39) ∧
      ¬ (t.2.2.1 = 39 ∧ t.2.2.2 = 36) ∧ ¬ (t.2.2.1 = 36 ∧ t.2.2.2 = 39) := by
  decide +kernel

theorem in1267_nc_nb : ∀ a, a < 132 → ∀ i, i < 3 → in1267_nb a i / 3 = a / 3 →
    (a % 3 = 0 ∨ in1267_nb a i % 3 = 0) ∧ in1267_nb a i ≠ a := by decide +kernel

theorem in1267_nc_39 : ∀ i, i < 3 → in1267_nb 39 i = 36 → i = 0 := by decide +kernel

theorem in1267_nc_36 : in1267_cls 36 39 = 8 := by decide +kernel

theorem in1267_nc_8 : ∀ a, a < 132 → ∀ i, i < 3 → in1267_nb a i / 3 ≠ a / 3 →
    ¬ (a = 36 ∧ in1267_nb a i = 39) → ¬ (a = 39 ∧ in1267_nb a i = 36) →
    in1267_cls a (in1267_nb a i) ≠ 8 := by decide +kernel

theorem in1267_nc_canon : ∀ v, v < 132 → ∀ i, i < 3 → in1267_nb v i / 3 ≠ v / 3 →
    ¬ (v = 36 ∧ in1267_nb v i = 39) → ¬ (v = 39 ∧ in1267_nb v i = 36) →
    (in1267_dp v i = 0 → v = in1267_r0 (in1267_cls v (in1267_nb v i)) ∧
      i = in1267_ri (in1267_cls v (in1267_nb v i))) ∧
    (in1267_dp v i ≠ 0 → in1267_fl v i = 1 →
      in1267_pv v i = in1267_nb v i ∧ in1267_pi v i < 3 ∧
      in1267_nb (in1267_nb v i) (in1267_pi v i) = v ∧
      in1267_dp (in1267_nb v i) (in1267_pi v i) < in1267_dp v i) ∧
    (in1267_dp v i ≠ 0 → in1267_fl v i ≠ 1 →
      v % 3 ≠ 0 ∧ in1267_pv v i < 132 ∧ in1267_pv v i % 3 ≠ 0 ∧ in1267_pv v i ≠ v ∧
      in1267_pv v i / 3 = v / 3 ∧ in1267_pi v i < 3 ∧
      in1267_nb (in1267_pv v i) (in1267_pi v i) / 3 ≠ v / 3 ∧
      in1267_cls (in1267_pv v i) (in1267_nb (in1267_pv v i) (in1267_pi v i)) =
        in1267_cls v (in1267_nb v i) ∧
      in1267_dp (in1267_pv v i) (in1267_pi v i) < in1267_dp v i) := by
  decide +kernel

theorem in1267_nc_rep : ∀ c, c < 24 → c ≠ 8 → in1267_r0 c < 132 ∧ in1267_ri c < 3 ∧
    in1267_nb (in1267_r0 c) (in1267_ri c) / 3 ≠ in1267_r0 c / 3 ∧
    ¬ (in1267_r0 c = 36 ∧ in1267_nb (in1267_r0 c) (in1267_ri c) = 39) ∧
    ¬ (in1267_r0 c = 39 ∧ in1267_nb (in1267_r0 c) (in1267_ri c) = 36) ∧
    in1267_cls (in1267_r0 c) (in1267_nb (in1267_r0 c) (in1267_ri c)) = c := by decide +kernel

theorem in1267_nc_leafdist : ∀ v, v < 132 → v % 3 ≠ 0 → ∀ i, i < 3 → ∀ i', i' < 3 → i ≠ i' →
    in1267_nb v i / 3 ≠ v / 3 → in1267_nb v i' / 3 ≠ v / 3 →
    in1267_cls v (in1267_nb v i) ≠ in1267_cls v (in1267_nb v i') := by
  decide +kernel

theorem in1267_nc_Ssymm : ∀ a, a < 24 → ∀ b, b < 24 → in1267_S0 a b = true →
    in1267_S0 b a = true := by decide +kernel

theorem in1267_nc_Wsymm : ∀ a, a < 24 → ∀ b, b < 24 → in1267_W a b = true →
    in1267_W b a = true := by decide +kernel

def in1267_F (u w : ℕ) : ℕ :=
  if u % 132 = 39 ∧ w % 132 = 36 then 24 * (w / 132) + 8
  else if u % 132 = 36 ∧ w % 132 = 39 then 24 * (u / 132) + 8
  else 24 * min (u / 132) (w / 132) + in1267_cls (u % 132) (w % 132)

theorem in1267_F_comm (u w : ℕ) : in1267_F u w = in1267_F w u := by
  unfold in1267_F
  by_cases h1 : u % 132 = 39 ∧ w % 132 = 36
  · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
  · by_cases h2 : u % 132 = 36 ∧ w % 132 = 39
    · rw [if_neg h1, if_pos h2, if_pos (by omega)]
    · rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by omega), min_comm, in1267_cls_comm]

theorem in1267_F_lt {k u w : ℕ} (hu : u < 132 * k) (hw : w < 132 * k) : in1267_F u w < 132 * k := by
  have := in1267_cls_lt (u % 132) (w % 132)
  unfold in1267_F; split_ifs <;> omega

theorem in1267_F_in {j v w : ℕ} (hv : v < 132) (hw : w < 132) (h1 : ¬ (v = 39 ∧ w = 36))
    (h2 : ¬ (v = 36 ∧ w = 39)) :
    in1267_F (132 * j + v) (132 * j + w) = 24 * j + in1267_cls v w := by
  have e1 : (132 * j + v) % 132 = v := by omega
  have e2 : (132 * j + v) / 132 = j := by omega
  have e3 : (132 * j + w) % 132 = w := by omega
  have e4 : (132 * j + w) / 132 = j := by omega
  unfold in1267_F
  rw [e1, e2, e3, e4, if_neg h1, if_neg h2, min_self]

def in1267_qv {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) : ℕ :=
  Sym2.lift ⟨fun u w : Fin n => in1267_F u.val w.val, fun _ _ => in1267_F_comm _ _⟩ e.1

theorem in1267_qv_eq {n : ℕ} {G : SimpleGraph (Fin n)} {e : G.edgeSet} {u w : Fin n}
    (h : e.1 = s(u, w)) : in1267_qv G e = in1267_F u.val w.val := by
  simp only [in1267_qv, h, Sym2.lift_mk]

def in1267_qbad {k : ℕ} (hk : 0 < k) (G : SimpleGraph (Fin (132 * k))) :
    Sum G.edgeSet (Fin (132 * k) × Fin 3) → Fin (132 * k)
  | .inl e => ⟨in1267_qv G e % (132 * k), Nat.mod_lt _ (by omega)⟩
  | .inr _ => ⟨0, by omega⟩

theorem in1267_qbad_val {k : ℕ} {hk : 0 < k} {G : SimpleGraph (Fin (132 * k))} (e : G.edgeSet) :
    (in1267_qbad hk G (.inl e)).val = in1267_qv G e := by
  show in1267_qv G e % (132 * k) = _
  apply Nat.mod_eq_of_lt
  have key : ∀ z : Sym2 (Fin (132 * k)), ∀ he : z ∈ G.edgeSet,
      in1267_qv G ⟨z, he⟩ < 132 * k := by
    intro z
    induction z using Sym2.ind with
    | h u w =>
      intro he
      rw [in1267_qv_eq (e := ⟨s(u, w), he⟩) rfl]
      exact in1267_F_lt u.isLt w.isLt
  exact key e.1 e.2

def in1267_Qrel (k : ℕ) (x y : Fin (132 * k)) : Prop :=
  (x.val / 24 = y.val / 24 ∧ in1267_W (x.val % 24) (y.val % 24) = true) ∨
  (x.val % 24 = 8 ∧ (y.val % 24 = 0 ∨ y.val % 24 = 5) ∧ y.val / 24 = (x.val / 24 + 1) % k)

def in1267_Srel (k : ℕ) (x y : Fin (132 * k)) : Prop :=
  x.val / 24 = y.val / 24 ∧ x.val / 24 < k ∧ ∃ v, v < 132 ∧ v % 3 ≠ 0 ∧ ∃ i, i < 3 ∧ ∃ i', i' < 3 ∧
    i ≠ i' ∧ in1267_nb v i / 3 ≠ v / 3 ∧ in1267_nb v i' / 3 ≠ v / 3 ∧
    in1267_cls v (in1267_nb v i) = x.val % 24 ∧ in1267_cls v (in1267_nb v i') = y.val % 24

theorem in1267_Qadj_in {k : ℕ} {x y : Fin (132 * k)} {j p p' : ℕ} (hx : x.val = 24 * j + p)
    (hy : y.val = 24 * j + p') (hp : p < 24) (hp' : p' < 24) (hne : p ≠ p')
    (hW : in1267_W p p' = true) : (SimpleGraph.fromRel (in1267_Qrel k)).Adj x y := by
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => hne (by rw [h] at hx; omega), Or.inl (Or.inl ⟨by omega, ?_⟩)⟩
  rw [show x.val % 24 = p by omega, show y.val % 24 = p' by omega]
  exact hW

theorem in1267_Qadj_cross {k : ℕ} {x y : Fin (132 * k)} {j j' p : ℕ} (hx : x.val = 24 * j' + 8)
    (hy : y.val = 24 * j + p) (hp : p = 0 ∨ p = 5) (hj : j = (j' + 1) % k) :
    (SimpleGraph.fromRel (in1267_Qrel k)).Adj x y := by
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => by rw [h] at hx; omega, Or.inl (Or.inr ⟨by omega, by omega, ?_⟩)⟩
  rw [show y.val / 24 = j by omega, show x.val / 24 = j' by omega]
  exact hj

theorem in1267_pw3 {α : Type*} {r : α → α → Prop} {x y z : α} (h1 : r x y) (h2 : r x z)
    (h3 : r y z) : [x, y, z].Pairwise r := by
  simp [h1, h2, h3]

theorem in1267_port {k : ℕ} {G : SimpleGraph (Fin (132 * k))} {R : Finset G.edgeSet}
    (hA : ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k))
    (hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0))
    {v : Fin (132 * k)} {e : G.edgeSet} (he : e ∉ R) (hv : v ∈ e.1) :
    ∃ y : Fin (132 * k), e.1 = s(v, y) ∧ G.Adj v y ∧ ∃ i, i < 3 ∧
      y.val % 132 = in1267_nb (v.val % 132) i ∧
      in1267_nb (v.val % 132) i / 3 ≠ (v.val % 132) / 3 ∧
      (¬ (v.val % 132 = 36 ∧ y.val % 132 = 39) → ¬ (v.val % 132 = 39 ∧ y.val % 132 = 36) →
        y.val / 132 = v.val / 132) ∧
      (v.val % 132 = 36 → y.val % 132 = 39 → y.val / 132 = (v.val / 132 + 1) % k) ∧
      ((¬ (v.val % 132 = 39 ∧ y.val % 132 = 36) ∧
          in1267_qv G e = 24 * (v.val / 132) + in1267_cls (v.val % 132) (in1267_nb (v.val % 132) i)) ∨
        (v.val % 132 = 39 ∧ y.val % 132 = 36 ∧ i = 0 ∧ v.val / 132 = (y.val / 132 + 1) % k ∧
          in1267_qv G e = 24 * (y.val / 132) + 8)) := by
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hv
  have hadj : G.Adj v y := by
    have := e.2
    rw [hy] at this
    exact this
  have hmv := Nat.mod_lt v.val (show 0 < 132 by norm_num)
  obtain ⟨i, hi, hyi⟩ := in1267_nb_ex (in1267_ring_hom k G hA v y hadj)
  have hcases := (hA v y).1 hadj
  refine ⟨y, hy, hadj, i, hi, hyi, ?_, ?_, ?_, ?_⟩
  · -- different triples
    intro h3
    obtain ⟨hc1, hc2⟩ := in1267_nc_nb _ hmv i hi h3
    rw [← hyi] at h3 hc1 hc2
    rcases hcases with ⟨hb, -, -, -⟩ | ⟨a1, b1, -⟩ | ⟨a1, b1, -⟩
    · apply he
      rw [hR]
      have hne : v ≠ y := fun h => hc2 (by rw [h])
      exact ⟨v, y, hy, hne, by omega, by omega⟩
    · omega
    · omega
  · intro h1 h2
    rcases hcases with ⟨hb, -, -, -⟩ | ⟨a1, b1, -⟩ | ⟨a1, b1, -⟩
    · exact hb.symm
    · exact absurd ⟨a1, b1⟩ h1
    · exact absurd ⟨a1, b1⟩ h2
  · intro h1 h2
    rcases hcases with ⟨-, -, h3, -⟩ | ⟨-, -, c1⟩ | ⟨a1, -, -⟩
    · exact absurd ⟨h1, h2⟩ h3
    · exact c1
    · omega
  · rw [in1267_qv_eq hy]
    by_cases hx : v.val % 132 = 39 ∧ y.val % 132 = 36
    · right
      have hi0 : i = 0 := in1267_nc_39 i hi (by rw [← hx.1, ← hyi]; exact hx.2)
      have hc : v.val / 132 = (y.val / 132 + 1) % k := by
        rcases hcases with ⟨-, -, -, h4⟩ | ⟨a1, -, -⟩ | ⟨-, -, c1⟩
        · exact absurd hx h4
        · omega
        · exact c1
      refine ⟨hx.1, hx.2, hi0, hc, ?_⟩
      unfold in1267_F
      rw [if_pos hx]
    · left
      refine ⟨hx, ?_⟩
      unfold in1267_F
      rw [if_neg hx, ← hyi]
      by_cases hx2 : v.val % 132 = 36 ∧ y.val % 132 = 39
      · rw [if_pos hx2, hx2.1, hx2.2, in1267_nc_36]
      · rw [if_neg hx2]
        have hb : v.val / 132 = y.val / 132 := by
          rcases hcases with ⟨hb, -, -, -⟩ | ⟨a1, b1, -⟩ | ⟨a1, b1, -⟩
          · exact hb
          · exact absurd ⟨a1, b1⟩ hx2
          · exact absurd ⟨a1, b1⟩ hx
        rw [hb, min_self]

theorem in1267_leafdata {k : ℕ} {G : SimpleGraph (Fin (132 * k))} {R : Finset G.edgeSet}
    (hA : ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k))
    (hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0))
    (hstar : ∀ a b : Fin (132 * k), a ≠ b → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → G.Adj a b)
    {a : Fin (132 * k)} (ha : a.val % 3 ≠ 0) {e e' : G.edgeSet} (pe : e ∉ R ∧ a ∈ e.1)
    (pe' : e' ∉ R ∧ a ∈ e'.1) (hne : e ≠ e') :
    ∃ i, i < 3 ∧ ∃ i', i' < 3 ∧ i ≠ i' ∧ in1267_nb (a.val % 132) i / 3 ≠ (a.val % 132) / 3 ∧
      in1267_nb (a.val % 132) i' / 3 ≠ (a.val % 132) / 3 ∧
      in1267_qv G e = 24 * (a.val / 132) + in1267_cls (a.val % 132) (in1267_nb (a.val % 132) i) ∧
      in1267_qv G e' = 24 * (a.val / 132) + in1267_cls (a.val % 132) (in1267_nb (a.val % 132) i') := by
  have hinj := in1267_ring_inj k G hA
  obtain ⟨y, hy, hay, i, hi, hyi, hri, -, -, hl⟩ := in1267_port hA hR pe.1 pe.2
  obtain ⟨y', hy', hay', i', hi', hyi', hri', -, -, hl'⟩ := in1267_port hA hR pe'.1 pe'.2
  have h39 : ¬ a.val % 132 = 39 := by omega
  have hq : in1267_qv G e = 24 * (a.val / 132) + in1267_cls (a.val % 132) (in1267_nb (a.val % 132) i) := by
    rcases hl with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h h39
  have hq' : in1267_qv G e' = 24 * (a.val / 132) + in1267_cls (a.val % 132) (in1267_nb (a.val % 132) i') := by
    rcases hl' with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h h39
  refine ⟨i, hi, i', hi', ?_, hri, hri', hq, hq'⟩
  intro hii
  apply hne
  have : y = y' := hinj a y y' hay hay' (by rw [hyi, hyi', hii])
  apply Subtype.ext
  rw [hy, hy', this]

theorem in1267_valid {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin (132 * k))} [DecidableRel G.Adj]
    {R : Finset G.edgeSet}
    (hA : ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k))
    (hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0))
    (hstar : ∀ a b : Fin (132 * k), a ≠ b → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → G.Adj a b)
    (h3 : ∀ v, (G.neighborSet v).ncard = 3) :
    op309_padded_almost_star_port_graph_valid G R (SimpleGraph.fromRel (in1267_Qrel k))
      (in1267_qbad hk G) := by
  have hdeg := op309_triple_star_forest_degrees (132 * k) ⟨44 * k, by ring⟩ G hstar R hR
  have hdeg3 : ∀ v, G.degree v = 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
    exact h3 v
  have hport : ∀ v p, op309_padded_boundary_port G R v p → ∃ e, p = .inl e ∧ e ∉ R ∧ v ∈ e.1 := by
    intro v p hp
    cases p with
    | inl e => exact ⟨e, rfl, hp⟩
    | inr x =>
      obtain ⟨w, j⟩ := x
      simp only [op309_padded_boundary_port] at hp
      rw [hdeg3] at hp
      omega
  have hblk : ∀ x : Fin (132 * k), x.val / 132 < k := fun x => by have := x.isLt; omega
  unfold op309_padded_almost_star_port_graph_valid
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v h0
    rw [hdeg] at h0
    split_ifs at h0 <;> omega
  · intro a b c habc hab hbc ha hb hc ea ea' eb ec ec' pa pa' hne pb pc pc' hne'
    obtain ⟨hab1, hab2, hab3⟩ := in1267_mem_image hR hab
    obtain ⟨hbc1, hbc2, hbc3⟩ := in1267_mem_image hR hbc
    rw [hdeg] at ha hb hc
    have ha3 : a.val % 3 ≠ 0 := by intro h; rw [if_pos h] at ha; omega
    have hb3 : b.val % 3 = 0 := by by_contra h; rw [if_neg h] at hb; omega
    have hc3 : c.val % 3 ≠ 0 := by intro h; rw [if_pos h] at hc; omega
    obtain ⟨Ea, rfl, pEa⟩ := hport a ea pa
    obtain ⟨Ea', rfl, pEa'⟩ := hport a ea' pa'
    obtain ⟨Eb, rfl, pEb⟩ := hport b eb pb
    obtain ⟨Ec, rfl, pEc⟩ := hport c ec pc
    obtain ⟨Ec', rfl, pEc'⟩ := hport c ec' pc'
    have hne1 : Ea ≠ Ea' := fun h => hne (by rw [h])
    have hne2 : Ec ≠ Ec' := fun h => hne' (by rw [h])
    have hac : a.val ≠ c.val := by
      intro h
      have : a = c := Fin.ext h
      subst this
      simp at habc
    obtain ⟨t, s, ht, hs, hA0, hC0, hB0⟩ : ∃ t s, t < 44 ∧ s < 2 ∧ a.val % 132 = 3 * t + 1 + s ∧
        c.val % 132 = 3 * t + 2 - s ∧ b.val % 132 = 3 * t := by
      rcases (show a.val % 132 = 3 * (b.val % 132 / 3) + 1 ∨ a.val % 132 = 3 * (b.val % 132 / 3) + 2 by omega) with h | h
      · exact ⟨b.val % 132 / 3, 0, by omega, by norm_num, by omega, by omega, by omega⟩
      · exact ⟨b.val % 132 / 3, 1, by omega, by norm_num, by omega, by omega, by omega⟩
    have hja : a.val / 132 = b.val / 132 := by omega
    have hjc : c.val / 132 = b.val / 132 := by omega
    have ht3 : (3 * t + 1 + s) / 3 = t := by omega
    have ht3' : (3 * t + 2 - s) / 3 = t := by omega
    have ht3'' : 3 * t / 3 = t := by omega
    obtain ⟨i, hi, i', hi', hii, hri, hri', hqa, hqa'⟩ := in1267_leafdata hA hR hstar ha3 pEa pEa' hne1
    obtain ⟨l, hl, l', hl', hll, hrl, hrl', hqc, hqc'⟩ := in1267_leafdata hA hR hstar hc3 pEc pEc' hne2
    obtain ⟨yb, -, -, m, hm, hym, hrm, -, -, hlb⟩ := in1267_port hA hR pEb.1 pEb.2
    rw [hA0] at hri hri' hqa hqa'
    rw [hC0] at hrl hrl' hqc hqc'
    rw [hB0] at hrm hlb
    rw [hja] at hqa hqa'
    rw [hjc] at hqc hqc'
    rw [ht3] at hri hri'
    rw [ht3'] at hrl hrl'
    rw [ht3''] at hrm
    have hP := in1267_nc_pair t ht s hs i hi i' hi' l hl l' hl' hii hll hri hri' hrl hrl'
    obtain ⟨hT1, hT2, hT3, hT4⟩ := in1267_nc_tri t ht s hs i hi i' hi' m hm hii hri hri' hrm
    have v1 := in1267_qbad_val (hk := hk) Ea
    have v2 := in1267_qbad_val (hk := hk) Ea'
    have v3 := in1267_qbad_val (hk := hk) Eb
    have v4 := in1267_qbad_val (hk := hk) Ec
    have v5 := in1267_qbad_val (hk := hk) Ec'
    have cl1 := in1267_cls_lt (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i)
    have cl2 := in1267_cls_lt (3 * t + 1 + s) (in1267_nb (3 * t + 1 + s) i')
    refine ⟨?_, ?_⟩
    · rcases hP with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · left
        exact ⟨Fin.ext (by rw [v1, v4, hqa, hqc, p1]), Fin.ext (by rw [v2, v5, hqa', hqc', p2])⟩
      · right
        exact ⟨Fin.ext (by rw [v1, v5, hqa, hqc', p1]), Fin.ext (by rw [v2, v4, hqa', hqc, p2])⟩
    · have hin : (SimpleGraph.fromRel (in1267_Qrel k)).Adj (in1267_qbad hk G (.inl Ea))
          (in1267_qbad hk G (.inl Ea')) :=
        in1267_Qadj_in (by rw [v1, hqa]) (by rw [v2, hqa']) cl1 cl2 hT1 hT2
      rcases hlb with ⟨hn, hqb⟩ | ⟨hb39, hy36, hm0, hjb, hqb⟩
      · have hn' : ¬ (3 * t = 39 ∧ m = 0) := by
          rintro ⟨h1, h2⟩
          apply hn
          refine ⟨h1, ?_⟩
          rw [hym, hB0, h1, h2]
          exact in1267_nb_36.2
        obtain ⟨d1, d2, w1, w2⟩ := hT4 hn'
        have cl0 := in1267_cls_lt (3 * t) (in1267_nb (3 * t) m)
        exact in1267_pw3 (in1267_Qadj_in (by rw [v3, hqb]) (by rw [v1, hqa]) cl0 cl1 d1 w1)
          (in1267_Qadj_in (by rw [v3, hqb]) (by rw [v2, hqa']) cl0 cl2 d2 w2) hin
      · obtain ⟨c1, c2⟩ := hT3 hb39 hm0
        exact in1267_pw3 (in1267_Qadj_cross (by rw [v3, hqb]) (by rw [v1, hqa]) c1 hjb)
          (in1267_Qadj_cross (by rw [v3, hqb]) (by rw [v2, hqa']) c2 hjb) hin
  · intro a b c d _ _ hbc _ _ hb hc _
    exfalso
    obtain ⟨h1, h2, -⟩ := in1267_mem_image hR hbc
    rw [hdeg] at hb hc
    have hb3 : b.val % 3 = 0 := by by_contra h; rw [if_neg h] at hb; omega
    have hc3 : c.val % 3 = 0 := by by_contra h; rw [if_neg h] at hc; omega
    omega
  · intro x _ _ _ _ _ _ _ hx
    exfalso
    rw [hdeg] at hx
    split_ifs at hx <;> omega

theorem in1267_mkleaf {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin (132 * k))} [DecidableRel G.Adj]
    {R : Finset G.edgeSet}
    (hA : ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k))
    (hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0))
    (hstar : ∀ a b : Fin (132 * k), a ≠ b → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → G.Adj a b)
    {j v i i' : ℕ} (hj : j < k) (hv : v < 132) (hv3 : v % 3 ≠ 0) (hi : i < 3) (hi' : i' < 3)
    (hii : i ≠ i') (hr : in1267_nb v i / 3 ≠ v / 3) (hr' : in1267_nb v i' / 3 ≠ v / 3) :
    ∃ (a b c : Fin (132 * k)) (ea ea' : Sum G.edgeSet (Fin (132 * k) × Fin 3)),
      [a,b,c].Nodup ∧ s(a,b) ∈ R.image Subtype.val ∧
      s(b,c) ∈ R.image Subtype.val ∧
      (R.filter fun e => a ∈ e.1).card = 1 ∧
      (R.filter fun e => b ∈ e.1).card = 2 ∧
      (R.filter fun e => c ∈ e.1).card = 1 ∧
      op309_padded_boundary_port G R a ea ∧
      op309_padded_boundary_port G R a ea' ∧ ea ≠ ea' ∧
      (in1267_qbad hk G ea).val = 24 * j + in1267_cls v (in1267_nb v i) ∧
      (in1267_qbad hk G ea').val = 24 * j + in1267_cls v (in1267_nb v i') := by
  have hdeg := op309_triple_star_forest_degrees (132 * k) ⟨44 * k, by ring⟩ G hstar R hR
  have hsel : ∀ u w : Fin (132 * k), u.val ≠ w.val → u.val / 3 = w.val / 3 →
      (u.val % 3 = 0 ∨ w.val % 3 = 0) → s(u, w) ∈ R.image Subtype.val := by
    intro u w hne h3 h0
    have hne' : u ≠ w := fun h => hne (congrArg Fin.val h)
    exact Finset.mem_image.2 ⟨⟨s(u, w), hstar u w hne' h3 h0⟩, (hR _).2 ⟨u, w, rfl, hne', h3, h0⟩, rfl⟩
  have hnb := in1267_nb_facts v hv
  have hyl : in1267_nb v i < 132 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega
  have hyl' : in1267_nb v i' < 132 := by
    rcases (show i' = 0 ∨ i' = 1 ∨ i' = 2 by omega) with rfl | rfl | rfl <;> omega
  have hne : in1267_nb v i ≠ in1267_nb v i' := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show i' = 0 ∨ i' = 1 ∨ i' = 2 by omega) with rfl | rfl | rfl <;> omega
  clear hnb
  have hmem : ∀ i, i < 3 → (in1267_nb v i = in1267_nb v 0 ∨ in1267_nb v i = in1267_nb v 1 ∨
      in1267_nb v i = in1267_nb v 2) := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp
  have hA' := in1267_ring_adj_intra hA hj hv hyl (hmem i hi) (by omega) (by omega)
  have hA'' := in1267_ring_adj_intra hA hj hv hyl' (hmem i' hi') (by omega) (by omega)
  let a : Fin (132 * k) := in1267_mk k j v (in1267_lt hj hv)
  let b : Fin (132 * k) := ⟨132 * j + 3 * (v / 3), by omega⟩
  let c : Fin (132 * k) := ⟨132 * j + (3 * (v / 3) + 3 - v % 3), by omega⟩
  let E : G.edgeSet := ⟨_, (SimpleGraph.mem_edgeSet G).2 hA'⟩
  let E' : G.edgeSet := ⟨_, (SimpleGraph.mem_edgeSet G).2 hA''⟩
  have hE : E.1 = s(a, in1267_mk k j (in1267_nb v i) (in1267_lt hj hyl)) := rfl
  have hE' : E'.1 = s(a, in1267_mk k j (in1267_nb v i') (in1267_lt hj hyl')) := rfl
  have ha : a.val = 132 * j + v := rfl
  have hb : b.val = 132 * j + 3 * (v / 3) := rfl
  have hc : c.val = 132 * j + (3 * (v / 3) + 3 - v % 3) := rfl
  have hmk : ∀ x (h : 132 * j + x < 132 * k), (in1267_mk k j x h).val = 132 * j + x := fun _ _ => rfl
  refine ⟨a, b, c, .inl E, .inl E', in1267_nodup3 (by omega) (by omega) (by omega),
    hsel a b (by omega) (by omega) (by omega), hsel b c (by omega) (by omega) (by omega),
    by rw [hdeg, if_neg (by omega)], by rw [hdeg, if_pos (by omega)],
    by rw [hdeg, if_neg (by omega)],
    ⟨in1267_notR hR hE (by rw [ha, hmk]; omega), by rw [hE]; exact Sym2.mem_mk_left _ _⟩,
    ⟨in1267_notR hR hE' (by rw [ha, hmk]; omega), by rw [hE']; exact Sym2.mem_mk_left _ _⟩,
    fun h => ?_, ?_, ?_⟩
  · have h2 : E = E' := Sum.inl_injective h
    exact in1267_edge_ne hE hE'
      (by show ¬ (132 * j + v = 132 * j + v ∧ 132 * j + in1267_nb v i = 132 * j + in1267_nb v i'); omega)
      (by show ¬ (132 * j + v = 132 * j + in1267_nb v i' ∧ 132 * j + in1267_nb v i = 132 * j + v); omega) h2
  · rw [in1267_qbad_val, in1267_qv_eq hE, ha, hmk, in1267_F_in hv hyl (by omega) (by omega)]
  · rw [in1267_qbad_val, in1267_qv_eq hE', ha, hmk, in1267_F_in hv hyl' (by omega) (by omega)]

theorem in1267_Siff {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin (132 * k))} [DecidableRel G.Adj]
    {R : Finset G.edgeSet}
    (hA : ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k))
    (hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0))
    (hstar : ∀ a b : Fin (132 * k), a ≠ b → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → G.Adj a b)
    (h3 : ∀ v, (G.neighborSet v).ncard = 3) (x y : Fin (132 * k)) :
    (SimpleGraph.fromRel (in1267_Srel k)).Adj x y ↔
      ∃ (a b c : Fin (132 * k)) (ea ea' : Sum G.edgeSet (Fin (132 * k) × Fin 3)),
        [a,b,c].Nodup ∧ s(a,b) ∈ R.image Subtype.val ∧
        s(b,c) ∈ R.image Subtype.val ∧
        (R.filter fun e => a ∈ e.1).card = 1 ∧
        (R.filter fun e => b ∈ e.1).card = 2 ∧
        (R.filter fun e => c ∈ e.1).card = 1 ∧
        op309_padded_boundary_port G R a ea ∧
        op309_padded_boundary_port G R a ea' ∧ ea ≠ ea' ∧
        in1267_qbad hk G ea = x ∧ in1267_qbad hk G ea' = y := by
  have hdeg := op309_triple_star_forest_degrees (132 * k) ⟨44 * k, by ring⟩ G hstar R hR
  have hdeg3 : ∀ v, G.degree v = 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
    exact h3 v
  have hport : ∀ v p, op309_padded_boundary_port G R v p → ∃ e, p = .inl e ∧ e ∉ R ∧ v ∈ e.1 := by
    intro v p hp
    cases p with
    | inl e => exact ⟨e, rfl, hp⟩
    | inr x =>
      obtain ⟨w, j⟩ := x
      simp only [op309_padded_boundary_port] at hp
      rw [hdeg3] at hp
      omega
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨hb, hjk, v, hv, hv3, i, hi, i', hi', hii, hr, hr', hc, hc'⟩ |
        ⟨hb, hjk, v, hv, hv3, i, hi, i', hi', hii, hr, hr', hc, hc'⟩⟩
    · obtain ⟨a, b, c, ea, ea', h1, h2, h3, h4, h5, h6, h7, h8, h9, q1, q2⟩ :=
        in1267_mkleaf hk hA hR hstar hjk hv hv3 hi hi' hii hr hr'
      exact ⟨a, b, c, ea, ea', h1, h2, h3, h4, h5, h6, h7, h8, h9,
        Fin.ext (by rw [q1, hc]; omega), Fin.ext (by rw [q2, hc']; omega)⟩
    · obtain ⟨a, b, c, ea, ea', h1, h2, h3, h4, h5, h6, h7, h8, h9, q1, q2⟩ :=
        in1267_mkleaf hk hA hR hstar hjk hv hv3 hi' hi (Ne.symm hii) hr' hr
      exact ⟨a, b, c, ea, ea', h1, h2, h3, h4, h5, h6, h7, h8, h9,
        Fin.ext (by rw [q1, hc']; omega), Fin.ext (by rw [q2, hc]; omega)⟩
  · rintro ⟨a, b, c, ea, ea', habc, hab, hbc, ha, hb, hc, pa, pa', hne, rfl, rfl⟩
    obtain ⟨hab1, hab2, hab3⟩ := in1267_mem_image hR hab
    rw [hdeg] at ha hb
    have ha3 : a.val % 3 ≠ 0 := by intro h; rw [if_pos h] at ha; omega
    obtain ⟨Ea, rfl, pEa⟩ := hport a ea pa
    obtain ⟨Ea', rfl, pEa'⟩ := hport a ea' pa'
    have hne1 : Ea ≠ Ea' := fun h => hne (by rw [h])
    obtain ⟨i, hi, i', hi', hii, hri, hri', hqa, hqa'⟩ := in1267_leafdata hA hR hstar ha3 pEa pEa' hne1
    have hm := Nat.mod_lt a.val (show 0 < 132 by norm_num)
    have hd := in1267_nc_leafdist _ hm (by omega) i hi i' hi' hii hri hri'
    have cl1 := in1267_cls_lt (a.val % 132) (in1267_nb (a.val % 132) i)
    have cl2 := in1267_cls_lt (a.val % 132) (in1267_nb (a.val % 132) i')
    have v1 := in1267_qbad_val (hk := hk) Ea
    have v2 := in1267_qbad_val (hk := hk) Ea'
    have hblk : a.val / 132 < k := by have := a.isLt; omega
    refine ⟨fun h => hd (by have := congrArg Fin.val h; rw [v1, v2, hqa, hqa'] at this; omega), Or.inl
      ⟨by rw [v1, v2, hqa, hqa']; omega, by rw [v1, hqa]; omega, a.val % 132, hm, by omega,
        i, hi, i', hi', hii, hri, hri', by rw [v1, hqa]; omega, by rw [v2, hqa']; omega⟩⟩

theorem in1267_acyc (k : ℕ) : (SimpleGraph.fromRel (in1267_Srel k)).IsAcyclic := by
  have key : ∀ u v : Fin (132 * k), (SimpleGraph.fromRel (in1267_Srel k)).Adj u v →
      u.val / 24 = v.val / 24 ∧ in1267_S0 (u.val % 24) (v.val % 24) = true := by
    intro u v h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h with ⟨-, ⟨hb, -, w, hw, hw3, i, hi, i', hi', hii, hr, hr', hc, hc'⟩ |
        ⟨hb, -, w, hw, hw3, i, hi, i', hi', hii, hr, hr', hc, hc'⟩⟩
    · have := in1267_nc_S1 w hw hw3 i hi i' hi' hii hr hr'
      rw [hc, hc'] at this
      exact ⟨hb, this⟩
    · have := in1267_nc_S1 w hw hw3 i hi i' hi' hii hr hr'
      rw [hc, hc'] at this
      exact ⟨hb.symm, in1267_nc_Ssymm _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) this⟩
  apply simple_graph_isAcyclic_of_unique_lower_neighbor _
    (fun x : Fin (132 * k) => 24 * (x.val / 24) + in1267_H (x.val % 24))
  · intro u v h
    obtain ⟨hb, hs⟩ := key u v h
    have := in1267_nc_S2 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) hs
    omega
  · intro v u w hu hw h1 h2
    obtain ⟨hb1, hs1⟩ := key v u hu
    obtain ⟨hb2, hs2⟩ := key v w hw
    have := in1267_nc_S3 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) _
      (Nat.mod_lt _ (by norm_num)) hs1 hs2 (by omega) (by omega)
    exact Fin.ext (by omega)

theorem in1267_Q0_of_adj {k : ℕ} {x y : Fin (132 * k)}
    (h : (SimpleGraph.fromRel (in1267_Qrel k)).Adj x y) :
    in1267_Q0 (x.val % 24) (y.val % 24) = true := by
  rw [SimpleGraph.fromRel_adj] at h
  have hx := Nat.mod_lt x.val (show 0 < 24 by norm_num)
  have hy := Nat.mod_lt y.val (show 0 < 24 by norm_num)
  unfold in1267_Q0
  rcases h with ⟨-, (⟨-, hW⟩ | ⟨h8, h05, -⟩) | (⟨-, hW⟩ | ⟨h8, h05, -⟩)⟩
  · rw [hW]; rfl
  · rw [h8]; rcases h05 with h | h <;> rw [h] <;> simp
  · rw [in1267_nc_Wsymm _ hy _ hx hW]; rfl
  · rw [h8]; rcases h05 with h | h <;> rw [h] <;> simp

theorem in1267_clique (k : ℕ) : ∀ t : Finset (Fin (132 * k)),
    (SimpleGraph.fromRel (in1267_Qrel k)).IsClique t → t.card ≤ 5 := by
  intro t ht
  by_contra hlt
  push_neg at hlt
  have hl : 6 ≤ t.toList.length := by rw [Finset.length_toList]; omega
  have hnd := t.nodup_toList
  have mem : ∀ i (hi : i < t.toList.length), t.toList[i] ∈ t :=
    fun i hi => Finset.mem_toList.1 (List.getElem_mem hi)
  have adj : ∀ i j (hi : i < t.toList.length) (hj : j < t.toList.length), i ≠ j →
      in1267_Q0 ((t.toList[i]).val % 24) ((t.toList[j]).val % 24) = true := by
    intro i j hi hj hij
    have hne : t.toList[i] ≠ t.toList[j] := fun h => hij ((hnd.getElem_inj_iff).1 h)
    exact in1267_Q0_of_adj (ht (Finset.mem_coe.2 (mem i hi)) (Finset.mem_coe.2 (mem j hj)) hne)
  have m : ∀ i (hi : i < t.toList.length), (t.toList[i]).val % 24 < 24 :=
    fun _ _ => Nat.mod_lt _ (by norm_num)
  exact in1267_nc_clique _ (m 0 (by omega)) _ (m 1 (by omega)) (adj 0 1 _ _ (by omega))
    _ (m 2 (by omega)) (adj 0 2 _ _ (by omega)) (adj 1 2 _ _ (by omega))
    _ (m 3 (by omega)) (adj 0 3 _ _ (by omega)) (adj 1 3 _ _ (by omega)) (adj 2 3 _ _ (by omega))
    _ (m 4 (by omega)) (adj 0 4 _ _ (by omega)) (adj 1 4 _ _ (by omega)) (adj 2 4 _ _ (by omega))
      (adj 3 4 _ _ (by omega))
    _ (m 5 (by omega)) (adj 0 5 _ _ (by omega)) (adj 1 5 _ _ (by omega)) (adj 2 5 _ _ (by omega))
      (adj 3 5 _ _ (by omega)) (adj 4 5 _ _ (by omega))

def in1267_repA (L : ℕ) : ℕ :=
  if L % 24 = 8 then 132 * (L / 24) + 36 else 132 * (L / 24) + in1267_r0 (L % 24)

def in1267_repB (k L : ℕ) : ℕ :=
  if L % 24 = 8 then 132 * ((L / 24 + 1) % k) + 39
  else 132 * (L / 24) + in1267_nb (in1267_r0 (L % 24)) (in1267_ri (L % 24))

def in1267_isRep {n : ℕ} {G : SimpleGraph (Fin n)} (k L : ℕ) (r : G.edgeSet) : Prop :=
  ∃ u w : Fin n, r.1 = s(u, w) ∧ u.val = in1267_repA L ∧ w.val = in1267_repB k L

theorem in1267_isRep_uniq {n : ℕ} {G : SimpleGraph (Fin n)} {k L : ℕ} {r r' : G.edgeSet}
    (h : in1267_isRep k L r) (h' : in1267_isRep k L r') : r = r' := by
  obtain ⟨u, w, hr, hu, hw⟩ := h
  obtain ⟨u', w', hr', hu', hw'⟩ := h'
  have e1 : u = u' := Fin.ext (by omega)
  have e2 : w = w' := Fin.ext (by omega)
  apply Subtype.ext
  rw [hr, hr', e1, e2]

theorem in1267_sel_reach {n : ℕ} {G : SimpleGraph (Fin n)} {R : Finset G.edgeSet}
    (hsel : ∀ u w : Fin n, u.val ≠ w.val → u.val / 3 = w.val / 3 →
      (u.val % 3 = 0 ∨ w.val % 3 = 0) → s(u, w) ∈ R.image Subtype.val)
    {a c : Fin n} (h3 : a.val / 3 = c.val / 3) (ha : a.val % 3 ≠ 0) (hc : c.val % 3 ≠ 0) :
    (op309_selected_edge_graph G R).Reachable a c := by
  have hlt := a.isLt
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = 3 * (a.val / 3) := ⟨⟨3 * (a.val / 3), by omega⟩, rfl⟩
  have a1 : (op309_selected_edge_graph G R).Adj a b := by
    unfold op309_selected_edge_graph
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Finset.mem_coe.2 (hsel a b (by omega) (by omega) (by omega)),
      fun h => by have := congrArg Fin.val h; omega⟩
  have a2 : (op309_selected_edge_graph G R).Adj b c := by
    unfold op309_selected_edge_graph
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Finset.mem_coe.2 (hsel b c (by omega) (by omega) (by omega)),
      fun h => by have := congrArg Fin.val h; omega⟩
  exact a1.reachable.trans a2.reachable

theorem in1267_canon {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin (132 * k))} [DecidableRel G.Adj]
    {R : Finset G.edgeSet}
    (hA : ∀ u v : Fin (132 * k), G.Adj u v ↔
      (u.val / 132 = v.val / 132 ∧ (v.val % 132 = in1267_nb (u.val % 132) 0 ∨
          v.val % 132 = in1267_nb (u.val % 132) 1 ∨ v.val % 132 = in1267_nb (u.val % 132) 2) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k))
    (hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0))
    (hstar : ∀ a b : Fin (132 * k), a ≠ b → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → G.Adj a b) :
    op309_canonical_padded_port_classes G R (in1267_qbad hk G) := by
  have hdeg := op309_triple_star_forest_degrees (132 * k) ⟨44 * k, by ring⟩ G hstar R hR
  have hsel : ∀ u w : Fin (132 * k), u.val ≠ w.val → u.val / 3 = w.val / 3 →
      (u.val % 3 = 0 ∨ w.val % 3 = 0) → s(u, w) ∈ R.image Subtype.val := by
    intro u w hne h3 h0
    have hne' : u ≠ w := fun h => hne (congrArg Fin.val h)
    exact Finset.mem_image.2 ⟨⟨s(u, w), hstar u w hne' h3 h0⟩, (hR _).2 ⟨u, w, rfl, hne', h3, h0⟩, rfl⟩
  have hne0 : ∀ v : Fin (132 * k), (R.filter fun g => v ∈ g.1).Nonempty := by
    intro v
    apply Finset.card_pos.1
    rw [hdeg]
    split_ifs <;> norm_num
  have hmk : ∀ j x (h : 132 * j + x < 132 * k), (in1267_mk k j x h).val = 132 * j + x :=
    fun _ _ _ => rfl
  unfold op309_canonical_padded_port_classes
  -- the step relation
  let step : G.edgeSet → G.edgeSet → Prop := fun x y =>
    x ∉ R ∧ y ∉ R ∧ in1267_qbad hk G (.inl x) = in1267_qbad hk G (.inl y) ∧
      ∃ a b : Fin (132 * k), a ∈ x.1 ∧ b ∈ y.1 ∧
        (R.filter fun g => a ∈ g.1).Nonempty ∧
        (R.filter fun g => b ∈ g.1).Nonempty ∧
        (op309_selected_edge_graph G R).Reachable a b
  have hsymm : ∀ x y, step x y → step y x := by
    rintro x y ⟨h1, h2, h3, a, b, h4, h5, h6, h7, h8⟩
    exact ⟨h2, h1, h3.symm, b, a, h5, h4, h7, h6, h8.symm⟩
  have hrev : ∀ x y, Relation.ReflTransGen step x y → Relation.ReflTransGen step y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  -- every in-block non-R edge reaches its representative
  have claim : ∀ n, ∀ v, v < 132 → ∀ i, i < 3 → in1267_dp v i ≤ n →
      in1267_nb v i / 3 ≠ v / 3 → ¬ (v = 36 ∧ in1267_nb v i = 39) →
      ¬ (v = 39 ∧ in1267_nb v i = 36) → ∀ j, j < k → ∀ (e : G.edgeSet) (u y : Fin (132 * k)),
      e.1 = s(u, y) → u.val = 132 * j + v → y.val = 132 * j + in1267_nb v i →
      ∃ r, Relation.ReflTransGen step e r ∧ in1267_isRep k (in1267_qv G e) r := by
    intro n
    induction n with
    | zero =>
      intro v hv i hi hd hr h36 h39 j hj e u y he hu hy
      have hnb := in1267_nb_facts v hv
      have hyl : in1267_nb v i < 132 := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega
      clear hnb
      obtain ⟨hr0, hri⟩ := (in1267_nc_canon v hv i hi hr h36 h39).1 (by omega)
      have h8 := in1267_nc_8 v hv i hi hr h36 h39
      have hcl := in1267_cls_lt v (in1267_nb v i)
      have hq : in1267_qv G e = 24 * j + in1267_cls v (in1267_nb v i) := by
        rw [in1267_qv_eq he, hu, hy, in1267_F_in hv hyl h39 h36]
      refine ⟨e, Relation.ReflTransGen.refl, u, y, he, ?_, ?_⟩
      · rw [hq, in1267_repA, if_neg (by omega), show (24 * j + in1267_cls v (in1267_nb v i)) / 24 = j by omega,
          show (24 * j + in1267_cls v (in1267_nb v i)) % 24 = in1267_cls v (in1267_nb v i) by omega, ← hr0, hu]
      · rw [hq, in1267_repB, if_neg (by omega), show (24 * j + in1267_cls v (in1267_nb v i)) / 24 = j by omega,
          show (24 * j + in1267_cls v (in1267_nb v i)) % 24 = in1267_cls v (in1267_nb v i) by omega, ← hr0, ← hri, hy]
    | succ n ih =>
      intro v hv i hi hd hr h36 h39 j hj e u y he hu hy
      by_cases hdn : in1267_dp v i ≤ n
      · exact ih v hv i hi hdn hr h36 h39 j hj e u y he hu hy
      have hd0 : in1267_dp v i ≠ 0 := by omega
      have hc := in1267_nc_canon v hv i hi hr h36 h39
      have hnb := in1267_nb_facts v hv
      have hyl : in1267_nb v i < 132 := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega
      clear hnb
      by_cases hfl : in1267_fl v i = 1
      · obtain ⟨-, hpi, hback, hdlt⟩ := hc.2.1 hd0 hfl
        have he' : e.1 = s(y, u) := by rw [he, Sym2.eq_swap]
        exact ih (in1267_nb v i) hyl (in1267_pi v i) hpi (by omega) (by rw [hback]; omega)
          (by rw [hback]; omega) (by rw [hback]; omega) j hj e y u he' hy (by rw [hback, hu])
      · obtain ⟨hv3, hz, hz3, hzv, hzt, hpi, hzr, hcls, hdlt⟩ := hc.2.2 hd0 hfl
        clear hc
        generalize in1267_pv v i = z at hz hz3 hzv hzt hzr hcls hdlt
        generalize in1267_pi v i = l at hpi hzr hcls hdlt
        have hnbz := in1267_nb_facts z hz
        have hyz : in1267_nb z l < 132 := by
          rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with h | h | h <;> rw [h] <;> omega
        clear hnbz
        have hmemz : in1267_nb z l = in1267_nb z 0 ∨ in1267_nb z l = in1267_nb z 1 ∨
            in1267_nb z l = in1267_nb z 2 := by
          rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with h | h | h <;> rw [h] <;> simp
        have hadj := in1267_ring_adj_intra hA hj hz hyz hmemz (by omega) (by omega)
        obtain ⟨e', he'⟩ : ∃ e' : G.edgeSet, e'.1 = s(in1267_mk k j z (in1267_lt hj hz),
            in1267_mk k j (in1267_nb z l) (in1267_lt hj hyz)) :=
          ⟨⟨_, (SimpleGraph.mem_edgeSet G).2 hadj⟩, rfl⟩
        obtain ⟨r, hch, hrep⟩ := ih z hz l hpi (by omega) (by omega) (by omega) (by omega) j hj e' _ _ he'
          (hmk _ _ _) (hmk _ _ _)
        have hq : in1267_qv G e = 24 * j + in1267_cls v (in1267_nb v i) := by
          rw [in1267_qv_eq he, hu, hy, in1267_F_in hv hyl h39 h36]
        have hq' : in1267_qv G e' = 24 * j + in1267_cls v (in1267_nb v i) := by
          rw [in1267_qv_eq he', hmk, hmk, in1267_F_in hz hyz (by omega) (by omega), hcls]
        refine ⟨r, Relation.ReflTransGen.head ?_ hch, by rw [hq]; rw [hq'] at hrep; exact hrep⟩
        have hmz := hmk j z (in1267_lt hj hz)
        refine ⟨in1267_notR hR he (by omega), in1267_notR hR he' (by rw [hmz, hmk]; omega),
          Fin.ext (by rw [in1267_qbad_val, in1267_qbad_val, hq, hq']), u,
          in1267_mk k j z (in1267_lt hj hz), by rw [he]; exact Sym2.mem_mk_left _ _,
          by rw [he']; exact Sym2.mem_mk_left _ _, hne0 _, hne0 _, ?_⟩
        exact in1267_sel_reach hsel (by rw [hmz]; omega) (by omega) (by rw [hmz]; omega)
  -- every non-R edge reaches its representative
  have claim2 : ∀ e : G.edgeSet, e ∉ R →
      ∃ r, Relation.ReflTransGen step e r ∧ in1267_isRep k (in1267_qv G e) r := by
    intro e he
    obtain ⟨u, y, huy⟩ : ∃ u y, e.1 = s(u, y) := ⟨_, _, (Quot.out_eq e.1).symm⟩
    obtain ⟨y', hy', hadj, i, hi, hyi, hri, hblk, h36, -⟩ :=
      in1267_port hA hR he (show u ∈ e.1 by rw [huy]; exact Sym2.mem_mk_left _ _)
    have hmu := Nat.mod_lt u.val (show 0 < 132 by norm_num)
    have hku : u.val / 132 < k := by have := u.isLt; omega
    have hky : y'.val / 132 < k := by have := y'.isLt; omega
    by_cases c1 : u.val % 132 = 36 ∧ y'.val % 132 = 39
    · have hb := h36 c1.1 c1.2
      refine ⟨e, Relation.ReflTransGen.refl, u, y', hy', ?_, ?_⟩
      · rw [in1267_qv_eq hy', in1267_F, if_neg (by omega), if_pos c1, in1267_repA,
          if_pos (by omega), show (24 * (u.val / 132) + 8) / 24 = u.val / 132 by omega]
        omega
      · rw [in1267_qv_eq hy', in1267_F, if_neg (by omega), if_pos c1, in1267_repB,
          if_pos (by omega), show (24 * (u.val / 132) + 8) / 24 = u.val / 132 by omega, ← hb]
        omega
    by_cases c2 : u.val % 132 = 39 ∧ y'.val % 132 = 36
    · obtain ⟨-, -, -, -, -, -, -, hb', -⟩ := in1267_port hA hR he
        (show y' ∈ e.1 by rw [hy']; exact Sym2.mem_mk_right _ _)
      -- use the other endpoint
      have hadj' : G.Adj y' u := hadj.symm
      have hc := (hA y' u).1 hadj'
      have hb : u.val / 132 = (y'.val / 132 + 1) % k := by
        rcases hc with ⟨-, -, h4, -⟩ | ⟨-, -, c⟩ | ⟨a1, -, -⟩
        · exact absurd ⟨c2.2, c2.1⟩ h4
        · exact c
        · omega
      have hy2 : e.1 = s(y', u) := by rw [hy', Sym2.eq_swap]
      refine ⟨e, Relation.ReflTransGen.refl, y', u, hy2, ?_, ?_⟩
      · rw [in1267_qv_eq hy2, in1267_F, if_neg (by omega), if_pos ⟨c2.2, c2.1⟩, in1267_repA,
          if_pos (by omega), show (24 * (y'.val / 132) + 8) / 24 = y'.val / 132 by omega]
        omega
      · rw [in1267_qv_eq hy2, in1267_F, if_neg (by omega), if_pos ⟨c2.2, c2.1⟩, in1267_repB,
          if_pos (by omega), show (24 * (y'.val / 132) + 8) / 24 = y'.val / 132 by omega, ← hb]
        omega
    have hb := hblk c1 c2
    exact claim _ (u.val % 132) hmu i hi le_rfl hri (fun h => c1 ⟨h.1, by rw [hyi]; exact h.2⟩)
      (fun h => c2 ⟨h.1, by rw [hyi]; exact h.2⟩) (u.val / 132) hku e u y' hy' (by omega)
      (by rw [← hyi]; omega)
  intro e f he hf hq
  obtain ⟨r, hr, hrep⟩ := claim2 e he
  obtain ⟨r', hr', hrep'⟩ := claim2 f hf
  have hqv : in1267_qv G e = in1267_qv G f := by
    have := congrArg Fin.val hq
    rwa [in1267_qbad_val, in1267_qbad_val] at this
  rw [hqv] at hrep
  have := in1267_isRep_uniq hrep hrep'
  subst this
  exact hr.trans (hrev _ _ hr')

def in1267_ringP (k : ℕ) (u v : Fin (132 * k)) : Prop :=
      let outside : List (ℕ × ℕ) := [(0,34), (1,6), (1,67), (2,10), (2,91), (3,31), (4,29), (4,88), (5,23), (5,71), (7,21), (7,65), (8,30), (8,125), (9,31), (10,116), (11,13), (11,113), (12,37), (13,79), (14,16), (14,85), (15,35), (16,106), (17,18), (17,115), (19,28), (19,124), (20,22), (20,38), (22,46), (23,110), (24,32), (25,94), (25,97), (26,89), (26,104), (27,34), (28,112), (29,62), (32,35), (33,130), (36,39), (37,53), (38,88), (40,61), (40,71), (41,44), (41,116), (42,45), (43,62), (43,103), (44,73), (46,80), (47,95), (47,118), (48,51), (49,77), (49,115), (50,92), (50,98), (52,124), (52,128), (53,104), (54,57), (55,103), (55,119), (56,64), (56,113), (58,89), (58,127), (59,67), (59,76), (60,63), (61,128), (64,100), (65,85), (66,69), (68,109), (68,131), (70,80), (70,122), (72,75), (73,121), (74,119), (74,131), (76,94), (77,79), (78,81), (82,97), (82,110), (83,91), (83,127), (84,87), (86,92), (86,122), (90,93), (95,109), (96,99), (98,107), (100,130), (101,118), (101,125), (102,105), (106,121), (107,112), (108,111), (114,117), (120,123), (126,129)]
      let base : ℕ → ℕ → Prop := fun a b =>
        (a ≠ b ∧ a / 3 = b / 3 ∧ (a % 3 = 0 ∨ b % 3 = 0)) ∨ (a, b) ∈ outside ∨ (b, a) ∈ outside
      (u.val / 132 = v.val / 132 ∧ base (u.val % 132) (v.val % 132) ∧
        ¬ (u.val % 132 = 36 ∧ v.val % 132 = 39) ∧ ¬ (u.val % 132 = 39 ∧ v.val % 132 = 36)) ∨
      (u.val % 132 = 36 ∧ v.val % 132 = 39 ∧ v.val / 132 = (u.val / 132 + 1) % k) ∨
      (u.val % 132 = 39 ∧ v.val % 132 = 36 ∧ u.val / 132 = (v.val / 132 + 1) % k)

theorem in1267_outside_irrefl : ∀ p ∈ in1267_outside, p.1 ≠ p.2 := by decide

theorem in1267_ringP_symm (k : ℕ) (u v : Fin (132 * k)) (h : in1267_ringP k u v) :
    in1267_ringP k v u := by
  unfold in1267_ringP at h ⊢
  dsimp only at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨h1.symm, ?_, fun h => h4 ⟨h.2, h.1⟩, fun h => h3 ⟨h.2, h.1⟩⟩
    rcases h2 with ⟨a, b, c⟩ | h | h
    · exact Or.inl ⟨Ne.symm a, b.symm, c.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
  · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)

theorem in1267_ringP_irrefl (k : ℕ) (u : Fin (132 * k)) (h : in1267_ringP k u u) : False := by
  unfold in1267_ringP at h
  dsimp only at h
  rw [← in1267_outside_def] at h
  rcases h with ⟨-, h2, -, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rcases h2 with ⟨a, -, -⟩ | h | h
    · exact a rfl
    · exact in1267_outside_irrefl _ h rfl
    · exact in1267_outside_irrefl _ h rfl
  · omega
  · omega

theorem in1267_qbad_pairs {k : ℕ} (hk : 0 < k) (G : SimpleGraph (Fin (132 * k))) (j : ℕ) :
    let pairs : List (ℕ × ℕ × ℕ × ℕ) := [(1,6,2,10), (1,67,2,91), (4,29,5,23), (4,88,5,71), (7,21,8,30), (7,65,8,125), (2,10,11,13), (10,116,11,113), (11,13,14,16), (13,79,14,85), (14,16,17,18), (16,106,17,115), (19,28,20,22), (19,124,20,38), (20,22,5,23), (22,46,23,110), (25,94,26,104), (25,97,26,89), (19,28,4,29), (28,112,29,62), (3,31,32,35), (9,31,24,32), (0,34,32,35), (27,34,15,35), (12,37,38,88), (37,53,20,38), (40,61,41,44), (40,71,41,116), (43,62,44,73), (43,103,41,44), (22,46,47,95), (46,80,47,118), (49,77,50,92), (49,115,50,98), (52,124,53,104), (52,128,37,53), (55,103,56,113), (55,119,56,64), (58,89,59,76), (58,127,59,67), (40,61,29,62), (61,128,43,62), (56,64,7,65), (64,100,65,85), (1,67,68,109), (59,67,68,131), (70,80,5,71), (70,122,40,71), (44,73,74,119), (73,121,74,131), (59,76,49,77), (76,94,77,79), (13,79,70,80), (77,79,46,80), (82,97,83,127), (82,110,83,91), (14,85,86,122), (65,85,86,92), (4,88,58,89), (38,88,26,89), (2,91,50,92), (83,91,86,92), (25,94,47,95), (76,94,95,109), (25,97,50,98), (82,97,98,107), (64,100,101,125), (100,130,101,118), (43,103,26,104), (55,103,53,104), (16,106,98,107), (106,121,107,112), (68,109,23,110), (95,109,82,110), (28,112,11,113), (107,112,56,113), (17,115,10,116), (49,115,41,116), (47,118,74,119), (101,118,55,119), (73,121,86,122), (106,121,70,122), (19,124,8,125), (52,124,101,125), (58,127,61,128), (83,127,52,128), (33,130,68,131), (100,130,74,131)]
    ∀ t ∈ pairs, ∀ e e' : G.edgeSet, ∀ u w u' w' : Fin (132 * k),
      e.1 = s(u, w) → e'.1 = s(u', w') → u.val = 132 * j + t.1 → w.val = 132 * j + t.2.1 →
      u'.val = 132 * j + t.2.2.1 → w'.val = 132 * j + t.2.2.2 →
      in1267_qbad hk G (.inl e) = in1267_qbad hk G (.inl e') := by
  intro pairs t ht e e' u w u' w' he he' hu hw hu' hw'
  obtain ⟨hc, b1, b2, b3, b4, n1, n2, n3, n4⟩ := in1267_nc_pairs t ht
  apply Fin.ext
  rw [in1267_qbad_val, in1267_qbad_val, in1267_qv_eq he, in1267_qv_eq he', hu, hw, hu', hw',
    in1267_F_in b1 b2 n1 n2, in1267_F_in b3 b4 n3 n4, hc]

theorem op309_girth9_acyclic_source_unbounded_switch_cost
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin (132 * k))) (inst : DecidableRel G.Adj),
    letI : DecidableRel G.Adj := inst
    G.Connected ∧ (∀ v, (G.neighborSet v).ncard = 3) ∧ (9 : ℕ∞) ≤ G.egirth ∧
    ∃ R : Finset G.edgeSet,
      op309_uncolored_almost_star_forest G R ∧
      (∀ v, (R.filter fun e => v ∈ e.1).card ≤ 2) ∧
      (∀ e ∈ R, ¬ ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧
        (R.filter fun f => a ∈ f.1).card = 2 ∧
        (R.filter fun f => b ∈ f.1).card = 2) ∧
      (∀ e : G.edgeSet, ∃ f ∈ R, G.lineGraph.Adj e f) ∧
      (∃ c : G.lineGraph.Coloring (Fin 5),
        simple_graph_is_rich_neighbor_coloring G c ∧
        ∀ e ∈ R, simple_graph_edge_is_rich G c e) ∧
      ∃ (Qbad Sbad : SimpleGraph (Fin (132 * k)))
        (qbad : Sum G.edgeSet (Fin (132 * k) × Fin 3) → Fin (132 * k)),
        op309_padded_almost_star_port_graph_valid G R Qbad qbad ∧
        op309_canonical_padded_port_classes G R qbad ∧
        Sbad.IsAcyclic ∧
        (∀ x y : Fin (132 * k), Sbad.Adj x y ↔
          ∃ (a b c : Fin (132 * k))
            (ea ea' : Sum G.edgeSet (Fin (132 * k) × Fin 3)),
            [a,b,c].Nodup ∧ s(a,b) ∈ R.image Subtype.val ∧
            s(b,c) ∈ R.image Subtype.val ∧
            (R.filter fun e => a ∈ e.1).card = 1 ∧
            (R.filter fun e => b ∈ e.1).card = 2 ∧
            (R.filter fun e => c ∈ e.1).card = 1 ∧
            op309_padded_boundary_port G R a ea ∧
            op309_padded_boundary_port G R a ea' ∧ ea ≠ ea' ∧
            qbad ea = x ∧ qbad ea' = y) ∧
        (∀ t : Finset (Fin (132 * k)), Qbad.IsClique t → t.card ≤ 5) ∧
        IsEmpty (Qbad.Coloring (Fin 5)) ∧
        (∀ (A : Type) [DecidableEq A] (Q : SimpleGraph A)
          (q : Sum G.edgeSet (Fin (132 * k) × Fin 3) → A)
          (changed : Finset (Fin (132 * k))),
          op309_padded_almost_star_port_graph_valid G R Q q →
          op309_canonical_padded_port_classes G R q →
          (∀ (a b c : Fin (132 * k))
            (ea ec : Sum G.edgeSet (Fin (132 * k) × Fin 3)),
              [a,b,c].Nodup → s(a,b) ∈ R.image Subtype.val →
              s(b,c) ∈ R.image Subtype.val →
              (R.filter fun e => a ∈ e.1).card = 1 →
              (R.filter fun e => b ∈ e.1).card = 2 →
              (R.filter fun e => c ∈ e.1).card = 1 → b ∉ changed →
              op309_padded_boundary_port G R a ea →
              op309_padded_boundary_port G R c ec →
              (qbad ea = qbad ec ↔ q ea = q ec)) →
          Nonempty (Q.Coloring (Fin 5)) → k ≤ changed.card) := by
  classical
  have hk0 : 0 < k := by omega
  let G : SimpleGraph (Fin (132 * k)) :=
    { Adj := in1267_ringP k
      symm := ⟨fun u v h => in1267_ringP_symm k u v h⟩
      loopless := ⟨fun u h => in1267_ringP_irrefl k u h⟩ }
  have hG : ∀ u v : Fin (132 * k), G.Adj u v ↔ in1267_ringP k u v := fun u v => Iff.rfl
  let inst : DecidableRel G.Adj := Classical.decRel _
  refine ⟨G, inst, ?_⟩
  obtain ⟨hconn, h3, hgirth⟩ := op309_girth9_block_ring_graph_properties k hk G hG
  have hA := in1267_ring_hA k G hG
  have hm : ∀ v : Fin (132 * k), v.val % 132 < 132 := fun v => Nat.mod_lt _ (by norm_num)
  have hstar : ∀ a b : Fin (132 * k), a ≠ b → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → G.Adj a b := by
    intro a b hab h3 h0
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rw [hA]
    refine Or.inl ⟨by omega, ?_, by omega, by omega⟩
    exact in1267_blk_fwd _ (hm a) _ (hm b) ⟨by omega, by omega, by omega⟩
  let R : Finset G.edgeSet := Finset.univ.filter (fun e => ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧
    a ≠ b ∧ a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0))
  have hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin (132 * k), e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0) := by
    intro e
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨f1, f2, f3, f4⟩ := op309_triple_star_forest_properties (132 * k) ⟨44 * k, by ring⟩ G hstar R hR
  obtain ⟨col, hcol1, hcol2⟩ := op309_girth9_block_ring_rich_coloring k G hG R hR
  have hvalid := in1267_valid hk0 hA hR hstar h3
  refine ⟨hconn, h3, hgirth, R, f1, f2, f3, f4, ⟨col, hcol1, hcol2⟩,
    SimpleGraph.fromRel (in1267_Qrel k), SimpleGraph.fromRel (in1267_Srel k), in1267_qbad hk0 G,
    hvalid, in1267_canon hk0 hA hR hstar, in1267_acyc k,
    fun x y => in1267_Siff hk0 hA hR hstar h3 x y, in1267_clique k,
    op309_girth9_block_ring_untouched_block_obstruction k G hG R hR _ _ hvalid 0 hk0
      (in1267_qbad_pairs hk0 G 0), ?_⟩
  intro A _ Q q changed hvalidQ _ hkeep hcol
  by_contra hlt
  push_neg at hlt
  obtain ⟨j, hj, hfree⟩ : ∃ j, j < k ∧ ∀ v ∈ changed, v.val / 132 ≠ j := by
    by_contra hno
    push_neg at hno
    have hsub : Finset.range k ⊆ changed.image (fun v : Fin (132 * k) => v.val / 132) := by
      intro j hj
      obtain ⟨v, hv, hvj⟩ := hno j (Finset.mem_range.1 hj)
      exact Finset.mem_image.2 ⟨v, hv, hvj⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 := Finset.card_image_le (s := changed) (f := fun v : Fin (132 * k) => v.val / 132)
    omega
  obtain ⟨c⟩ := hcol
  exact (op309_girth9_block_ring_untouched_block_obstruction k G hG R hR Q q hvalidQ j hj
    (op309_girth9_block_ring_unchanged_block_keeps_pairs k G hG R hR (in1267_qbad hk0 G) q changed
      hkeep j hj hfree (in1267_qbad_pairs hk0 G j))).elim c
