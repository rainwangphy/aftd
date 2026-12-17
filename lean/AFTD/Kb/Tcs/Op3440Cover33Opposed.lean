import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ProperCutSwitch
import AFTD.Kb.Tcs.Op3440ComponentSignatureObstruction
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Op3440Cover33Orders
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# op3440_cover33_opposed

Topic: graphs   Node: 4ceeab5b711f

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Internal certificate for not_op3440_simple_exclusive_covers from 65546–51.

The marked blue and red tracks in the 33-site system have opposite colors in every complementary pair.
-/

set_option maxHeartbeats 13500000
set_option maxRecDepth 5500
namespace OP3440.Check33
open Finset Shade Trace Cord

structure Pinned (A : Col) : Prop where
  row : full plain A
  conn : cuts plain A (fun _ _ => False)
  a : A (true,23)=false
  b : A (false,32)=false

namespace Pinned
variable {A : Col} (z : Pinned A)
include z

lemma c0 : Ban A (72057594037927936,0) := by
  intro h
  exact Bool.false_ne_true (z.a.symm.trans (seen h (true,23) true rfl))
lemma c1 : Ban A (4294967296,0) := by
  intro h
  exact Bool.false_ne_true (z.b.symm.trans (seen h (false,32) true rfl))
lemma c2 : Ban A (0,12884901889) := by
  intro h
  exact three z.row 0 false (false,0) (false,32) (true,0) (by decide)
    (seen h (false,0) false rfl) (seen h (false,32) false rfl) (seen h (true,0) false rfl)
lemma c3 : Ban A (0,279172874241) := by
  intro h
  exact three z.row 0 false (false,0) (false,32) (true,5) (by decide)
    (seen h (false,0) false rfl) (seen h (false,32) false rfl) (seen h (true,5) false rfl)
lemma c4 : Ban A (283467841537,0) := by
  intro h
  exact three z.row 0 true (false,0) (true,0) (true,5) (by decide)
    (seen h (false,0) true rfl) (seen h (true,0) true rfl) (seen h (true,5) true rfl)
lemma c5 : Ban A (0,287762808832) := by
  intro h
  exact three z.row 0 false (false,32) (true,0) (true,5) (by decide)
    (seen h (false,32) false rfl) (seen h (true,0) false rfl) (seen h (true,5) false rfl)
lemma c6 : Ban A (17179869187,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,1) true rfl)
lemma c7 : Ban A (0,17179869187) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,1) false rfl)
lemma c8 : Ban A (1099511627779,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,7) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,7) true rfl)
lemma c9 : Ban A (0,1099511627779) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,7) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,7) false rfl)
lemma c10 : Ban A (1116691496961,0) := by
  intro h
  exact three z.row 1 true (false,0) (true,1) (true,7) (by decide)
    (seen h (false,0) true rfl) (seen h (true,1) true rfl) (seen h (true,7) true rfl)
lemma c11 : Ban A (0,1116691496961) := by
  intro h
  exact three z.row 1 false (false,0) (true,1) (true,7) (by decide)
    (seen h (false,0) false rfl) (seen h (true,1) false rfl) (seen h (true,7) false rfl)
lemma c12 : Ban A (1116691496962,0) := by
  intro h
  exact three z.row 1 true (false,1) (true,1) (true,7) (by decide)
    (seen h (false,1) true rfl) (seen h (true,1) true rfl) (seen h (true,7) true rfl)
lemma c13 : Ban A (0,1116691496962) := by
  intro h
  exact three z.row 1 false (false,1) (true,1) (true,7) (by decide)
    (seen h (false,1) false rfl) (seen h (true,1) false rfl) (seen h (true,7) false rfl)
lemma c14 : Ban A (34359738374,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,2) true rfl)
lemma c15 : Ban A (0,34359738374) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,2) false rfl)
lemma c16 : Ban A (137438953478,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,4) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,4) true rfl)
lemma c17 : Ban A (0,137438953478) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,4) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,4) false rfl)
lemma c18 : Ban A (171798691842,0) := by
  intro h
  exact three z.row 2 true (false,1) (true,2) (true,4) (by decide)
    (seen h (false,1) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c19 : Ban A (0,171798691842) := by
  intro h
  exact three z.row 2 false (false,1) (true,2) (true,4) (by decide)
    (seen h (false,1) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c20 : Ban A (171798691844,0) := by
  intro h
  exact three z.row 2 true (false,2) (true,2) (true,4) (by decide)
    (seen h (false,2) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c21 : Ban A (0,171798691844) := by
  intro h
  exact three z.row 2 false (false,2) (true,2) (true,4) (by decide)
    (seen h (false,2) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c22 : Ban A (68719476748,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,3) true rfl)
lemma c23 : Ban A (0,68719476748) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,3) false rfl)
lemma c24 : Ban A (36028797018963980,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,22) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,22) true rfl)
lemma c25 : Ban A (0,36028797018963980) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,22) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,22) false rfl)
lemma c26 : Ban A (36028865738440712,0) := by
  intro h
  exact three z.row 3 true (false,3) (true,3) (true,22) (by decide)
    (seen h (false,3) true rfl) (seen h (true,3) true rfl) (seen h (true,22) true rfl)
lemma c27 : Ban A (0,36028865738440712) := by
  intro h
  exact three z.row 3 false (false,3) (true,3) (true,22) (by decide)
    (seen h (false,3) false rfl) (seen h (true,3) false rfl) (seen h (true,22) false rfl)
lemma c28 : Ban A (137438953496,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,4) true rfl)
lemma c29 : Ban A (0,137438953496) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,4) false rfl)
lemma c30 : Ban A (549755813912,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,6) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,6) true rfl)
lemma c31 : Ban A (0,549755813912) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,6) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,6) false rfl)
lemma c32 : Ban A (687194767368,0) := by
  intro h
  exact three z.row 4 true (false,3) (true,4) (true,6) (by decide)
    (seen h (false,3) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c33 : Ban A (0,687194767368) := by
  intro h
  exact three z.row 4 false (false,3) (true,4) (true,6) (by decide)
    (seen h (false,3) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c34 : Ban A (687194767376,0) := by
  intro h
  exact three z.row 4 true (false,4) (true,4) (true,6) (by decide)
    (seen h (false,4) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c35 : Ban A (0,687194767376) := by
  intro h
  exact three z.row 4 false (false,4) (true,4) (true,6) (by decide)
    (seen h (false,4) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c36 : Ban A (274877906992,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,5) true rfl)
lemma c37 : Ban A (0,274877906992) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,5) false rfl)
lemma c38 : Ban A (4398046511152,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,9) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,9) true rfl)
lemma c39 : Ban A (0,4398046511152) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,9) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,9) false rfl)
lemma c40 : Ban A (4672924418064,0) := by
  intro h
  exact three z.row 5 true (false,4) (true,5) (true,9) (by decide)
    (seen h (false,4) true rfl) (seen h (true,5) true rfl) (seen h (true,9) true rfl)
lemma c41 : Ban A (0,4672924418064) := by
  intro h
  exact three z.row 5 false (false,4) (true,5) (true,9) (by decide)
    (seen h (false,4) false rfl) (seen h (true,5) false rfl) (seen h (true,9) false rfl)
lemma c42 : Ban A (4672924418080,0) := by
  intro h
  exact three z.row 5 true (false,5) (true,5) (true,9) (by decide)
    (seen h (false,5) true rfl) (seen h (true,5) true rfl) (seen h (true,9) true rfl)
lemma c43 : Ban A (0,4672924418080) := by
  intro h
  exact three z.row 5 false (false,5) (true,5) (true,9) (by decide)
    (seen h (false,5) false rfl) (seen h (true,5) false rfl) (seen h (true,9) false rfl)
lemma c44 : Ban A (549755813984,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,6) true rfl)
lemma c45 : Ban A (0,549755813984) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,6) false rfl)
lemma c46 : Ban A (2199023255648,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,8) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,8) true rfl)
lemma c47 : Ban A (0,2199023255648) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,8) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,8) false rfl)
lemma c48 : Ban A (2748779069472,0) := by
  intro h
  exact three z.row 6 true (false,5) (true,6) (true,8) (by decide)
    (seen h (false,5) true rfl) (seen h (true,6) true rfl) (seen h (true,8) true rfl)
lemma c49 : Ban A (0,2748779069472) := by
  intro h
  exact three z.row 6 false (false,5) (true,6) (true,8) (by decide)
    (seen h (false,5) false rfl) (seen h (true,6) false rfl) (seen h (true,8) false rfl)
lemma c50 : Ban A (2748779069504,0) := by
  intro h
  exact three z.row 6 true (false,6) (true,6) (true,8) (by decide)
    (seen h (false,6) true rfl) (seen h (true,6) true rfl) (seen h (true,8) true rfl)
lemma c51 : Ban A (0,2748779069504) := by
  intro h
  exact three z.row 6 false (false,6) (true,6) (true,8) (by decide)
    (seen h (false,6) false rfl) (seen h (true,6) false rfl) (seen h (true,8) false rfl)
lemma c52 : Ban A (34359738560,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,2) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,2) true rfl)
lemma c53 : Ban A (0,34359738560) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,2) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,2) false rfl)
lemma c54 : Ban A (1099511627968,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,7) true rfl)
lemma c55 : Ban A (0,1099511627968) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,7) false rfl)
lemma c56 : Ban A (1133871366208,0) := by
  intro h
  exact three z.row 7 true (false,6) (true,2) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (true,2) true rfl) (seen h (true,7) true rfl)
lemma c57 : Ban A (0,1133871366208) := by
  intro h
  exact three z.row 7 false (false,6) (true,2) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (true,2) false rfl) (seen h (true,7) false rfl)
lemma c58 : Ban A (1133871366272,0) := by
  intro h
  exact three z.row 7 true (false,7) (true,2) (true,7) (by decide)
    (seen h (false,7) true rfl) (seen h (true,2) true rfl) (seen h (true,7) true rfl)
lemma c59 : Ban A (0,1133871366272) := by
  intro h
  exact three z.row 7 false (false,7) (true,2) (true,7) (by decide)
    (seen h (false,7) false rfl) (seen h (true,2) false rfl) (seen h (true,7) false rfl)
lemma c60 : Ban A (2199023255936,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,8) true rfl)
lemma c61 : Ban A (0,2199023255936) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,8) false rfl)
lemma c62 : Ban A (8796093022592,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,10) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,10) true rfl)
lemma c63 : Ban A (0,8796093022592) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,10) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,10) false rfl)
lemma c64 : Ban A (10995116277888,0) := by
  intro h
  exact three z.row 8 true (false,7) (true,8) (true,10) (by decide)
    (seen h (false,7) true rfl) (seen h (true,8) true rfl) (seen h (true,10) true rfl)
lemma c65 : Ban A (0,10995116277888) := by
  intro h
  exact three z.row 8 false (false,7) (true,8) (true,10) (by decide)
    (seen h (false,7) false rfl) (seen h (true,8) false rfl) (seen h (true,10) false rfl)
lemma c66 : Ban A (10995116278016,0) := by
  intro h
  exact three z.row 8 true (false,8) (true,8) (true,10) (by decide)
    (seen h (false,8) true rfl) (seen h (true,8) true rfl) (seen h (true,10) true rfl)
lemma c67 : Ban A (0,10995116278016) := by
  intro h
  exact three z.row 8 false (false,8) (true,8) (true,10) (by decide)
    (seen h (false,8) false rfl) (seen h (true,8) false rfl) (seen h (true,10) false rfl)
lemma c68 : Ban A (17179869952,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,1) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,1) true rfl)
lemma c69 : Ban A (0,17179869952) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,1) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,1) false rfl)
lemma c70 : Ban A (4398046511872,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,9) true rfl)
lemma c71 : Ban A (0,4398046511872) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,9) false rfl)
lemma c72 : Ban A (4415226380544,0) := by
  intro h
  exact three z.row 9 true (false,8) (true,1) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (true,1) true rfl) (seen h (true,9) true rfl)
lemma c73 : Ban A (0,4415226380544) := by
  intro h
  exact three z.row 9 false (false,8) (true,1) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (true,1) false rfl) (seen h (true,9) false rfl)
lemma c74 : Ban A (4415226380800,0) := by
  intro h
  exact three z.row 9 true (false,9) (true,1) (true,9) (by decide)
    (seen h (false,9) true rfl) (seen h (true,1) true rfl) (seen h (true,9) true rfl)
lemma c75 : Ban A (0,4415226380800) := by
  intro h
  exact three z.row 9 false (false,9) (true,1) (true,9) (by decide)
    (seen h (false,9) false rfl) (seen h (true,1) false rfl) (seen h (true,9) false rfl)
lemma c76 : Ban A (8796093023744,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,10) true rfl)
lemma c77 : Ban A (0,8796093023744) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,10) false rfl)
lemma c78 : Ban A (281474976712192,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,15) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,15) true rfl)
lemma c79 : Ban A (0,281474976712192) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,15) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,15) false rfl)
lemma c80 : Ban A (290271069733376,0) := by
  intro h
  exact three z.row 10 true (false,9) (true,10) (true,15) (by decide)
    (seen h (false,9) true rfl) (seen h (true,10) true rfl) (seen h (true,15) true rfl)
lemma c81 : Ban A (0,290271069733376) := by
  intro h
  exact three z.row 10 false (false,9) (true,10) (true,15) (by decide)
    (seen h (false,9) false rfl) (seen h (true,10) false rfl) (seen h (true,15) false rfl)
lemma c82 : Ban A (290271069733888,0) := by
  intro h
  exact three z.row 10 true (false,10) (true,10) (true,15) (by decide)
    (seen h (false,10) true rfl) (seen h (true,10) true rfl) (seen h (true,15) true rfl)
lemma c83 : Ban A (0,290271069733888) := by
  intro h
  exact three z.row 10 false (false,10) (true,10) (true,15) (by decide)
    (seen h (false,10) false rfl) (seen h (true,10) false rfl) (seen h (true,15) false rfl)
lemma c84 : Ban A (17592186047488,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,11) true rfl)
lemma c85 : Ban A (0,17592186047488) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,11) false rfl)
lemma c86 : Ban A (1152921504606850048,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,27) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,27) true rfl)
lemma c87 : Ban A (0,1152921504606850048) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,27) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,27) false rfl)
lemma c88 : Ban A (1152939096792892416,0) := by
  intro h
  exact three z.row 11 true (false,10) (true,11) (true,27) (by decide)
    (seen h (false,10) true rfl) (seen h (true,11) true rfl) (seen h (true,27) true rfl)
lemma c89 : Ban A (0,1152939096792892416) := by
  intro h
  exact three z.row 11 false (false,10) (true,11) (true,27) (by decide)
    (seen h (false,10) false rfl) (seen h (true,11) false rfl) (seen h (true,27) false rfl)
lemma c90 : Ban A (1152939096792893440,0) := by
  intro h
  exact three z.row 11 true (false,11) (true,11) (true,27) (by decide)
    (seen h (false,11) true rfl) (seen h (true,11) true rfl) (seen h (true,27) true rfl)
lemma c91 : Ban A (0,1152939096792893440) := by
  intro h
  exact three z.row 11 false (false,11) (true,11) (true,27) (by decide)
    (seen h (false,11) false rfl) (seen h (true,11) false rfl) (seen h (true,27) false rfl)
lemma c92 : Ban A (35184372094976,0) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (seen h (true,12) true rfl)
lemma c93 : Ban A (0,72057594037934080) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,23) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,23) false rfl)
lemma c94 : Ban A (0,72092778410018816) := by
  intro h
  exact three z.row 12 false (false,11) (true,12) (true,23) (by decide)
    (seen h (false,11) false rfl) (seen h (true,12) false rfl) (seen h (true,23) false rfl)
lemma c95 : Ban A (0,72092778410020864) := by
  intro h
  exact three z.row 12 false (false,12) (true,12) (true,23) (by decide)
    (seen h (false,12) false rfl) (seen h (true,12) false rfl) (seen h (true,23) false rfl)
lemma c96 : Ban A (70368744189952,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,13) true rfl)
lemma c97 : Ban A (0,70368744189952) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,13) false rfl)
lemma c98 : Ban A (1125899906854912,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,17) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,17) true rfl)
lemma c99 : Ban A (0,1125899906854912) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,17) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,17) false rfl)
lemma c100 : Ban A (1196268651024384,0) := by
  intro h
  exact three z.row 13 true (false,12) (true,13) (true,17) (by decide)
    (seen h (false,12) true rfl) (seen h (true,13) true rfl) (seen h (true,17) true rfl)
lemma c101 : Ban A (0,1196268651024384) := by
  intro h
  exact three z.row 13 false (false,12) (true,13) (true,17) (by decide)
    (seen h (false,12) false rfl) (seen h (true,13) false rfl) (seen h (true,17) false rfl)
lemma c102 : Ban A (1196268651028480,0) := by
  intro h
  exact three z.row 13 true (false,13) (true,13) (true,17) (by decide)
    (seen h (false,13) true rfl) (seen h (true,13) true rfl) (seen h (true,17) true rfl)
lemma c103 : Ban A (0,1196268651028480) := by
  intro h
  exact three z.row 13 false (false,13) (true,13) (true,17) (by decide)
    (seen h (false,13) false rfl) (seen h (true,13) false rfl) (seen h (true,17) false rfl)
lemma c104 : Ban A (140737488379904,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,14) true rfl)
lemma c105 : Ban A (0,140737488379904) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,14) false rfl)
lemma c106 : Ban A (4503599627395072,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,19) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,19) true rfl)
lemma c107 : Ban A (0,4503599627395072) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,19) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,19) false rfl)
lemma c108 : Ban A (4644337115734016,0) := by
  intro h
  exact three z.row 14 true (false,13) (true,14) (true,19) (by decide)
    (seen h (false,13) true rfl) (seen h (true,14) true rfl) (seen h (true,19) true rfl)
lemma c109 : Ban A (0,4644337115734016) := by
  intro h
  exact three z.row 14 false (false,13) (true,14) (true,19) (by decide)
    (seen h (false,13) false rfl) (seen h (true,14) false rfl) (seen h (true,19) false rfl)
lemma c110 : Ban A (4644337115742208,0) := by
  intro h
  exact three z.row 14 true (false,14) (true,14) (true,19) (by decide)
    (seen h (false,14) true rfl) (seen h (true,14) true rfl) (seen h (true,19) true rfl)
lemma c111 : Ban A (0,4644337115742208) := by
  intro h
  exact three z.row 14 false (false,14) (true,14) (true,19) (by decide)
    (seen h (false,14) false rfl) (seen h (true,14) false rfl) (seen h (true,19) false rfl)
lemma c112 : Ban A (68719525888,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,3) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,3) true rfl)
lemma c113 : Ban A (0,68719525888) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,3) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,3) false rfl)
lemma c114 : Ban A (281474976759808,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,15) true rfl)
lemma c115 : Ban A (0,281474976759808) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,15) false rfl)
lemma c116 : Ban A (281543696203776,0) := by
  intro h
  exact three z.row 15 true (false,14) (true,3) (true,15) (by decide)
    (seen h (false,14) true rfl) (seen h (true,3) true rfl) (seen h (true,15) true rfl)
lemma c117 : Ban A (0,281543696203776) := by
  intro h
  exact three z.row 15 false (false,14) (true,3) (true,15) (by decide)
    (seen h (false,14) false rfl) (seen h (true,3) false rfl) (seen h (true,15) false rfl)
lemma c118 : Ban A (281543696220160,0) := by
  intro h
  exact three z.row 15 true (false,15) (true,3) (true,15) (by decide)
    (seen h (false,15) true rfl) (seen h (true,3) true rfl) (seen h (true,15) true rfl)
lemma c119 : Ban A (0,281543696220160) := by
  intro h
  exact three z.row 15 false (false,15) (true,3) (true,15) (by decide)
    (seen h (false,15) false rfl) (seen h (true,3) false rfl) (seen h (true,15) false rfl)
lemma c120 : Ban A (562949953519616,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,16) true rfl)
lemma c121 : Ban A (0,562949953519616) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,16) false rfl)
lemma c122 : Ban A (18014398509580288,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,21) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,21) true rfl)
lemma c123 : Ban A (0,18014398509580288) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,21) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,21) false rfl)
lemma c124 : Ban A (18577348462936064,0) := by
  intro h
  exact three z.row 16 true (false,15) (true,16) (true,21) (by decide)
    (seen h (false,15) true rfl) (seen h (true,16) true rfl) (seen h (true,21) true rfl)
lemma c125 : Ban A (0,18577348462936064) := by
  intro h
  exact three z.row 16 false (false,15) (true,16) (true,21) (by decide)
    (seen h (false,15) false rfl) (seen h (true,16) false rfl) (seen h (true,21) false rfl)
lemma c126 : Ban A (18577348462968832,0) := by
  intro h
  exact three z.row 16 true (false,16) (true,16) (true,21) (by decide)
    (seen h (false,16) true rfl) (seen h (true,16) true rfl) (seen h (true,21) true rfl)
lemma c127 : Ban A (0,18577348462968832) := by
  intro h
  exact three z.row 16 false (false,16) (true,16) (true,21) (by decide)
    (seen h (false,16) false rfl) (seen h (true,16) false rfl) (seen h (true,21) false rfl)
lemma c128 : Ban A (35184372285440,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,12) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,12) true rfl)
lemma c129 : Ban A (0,35184372285440) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,12) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,12) false rfl)
lemma c130 : Ban A (1125899907039232,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,17) true rfl)
lemma c131 : Ban A (0,1125899907039232) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,17) false rfl)
lemma c132 : Ban A (1161084278996992,0) := by
  intro h
  exact three z.row 17 true (false,16) (true,12) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (true,12) true rfl) (seen h (true,17) true rfl)
lemma c133 : Ban A (0,1161084278996992) := by
  intro h
  exact three z.row 17 false (false,16) (true,12) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (true,12) false rfl) (seen h (true,17) false rfl)
lemma c134 : Ban A (1161084279062528,0) := by
  intro h
  exact three z.row 17 true (false,17) (true,12) (true,17) (by decide)
    (seen h (false,17) true rfl) (seen h (true,12) true rfl) (seen h (true,17) true rfl)
lemma c135 : Ban A (0,1161084279062528) := by
  intro h
  exact three z.row 17 false (false,17) (true,12) (true,17) (by decide)
    (seen h (false,17) false rfl) (seen h (true,12) false rfl) (seen h (true,17) false rfl)
lemma c136 : Ban A (562949953814528,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,16) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,16) true rfl)
lemma c137 : Ban A (0,562949953814528) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,16) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,16) false rfl)
lemma c138 : Ban A (2251799814078464,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,18) true rfl)
lemma c139 : Ban A (0,2251799814078464) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,18) false rfl)
lemma c140 : Ban A (2814749767237632,0) := by
  intro h
  exact three z.row 18 true (false,17) (true,16) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (true,16) true rfl) (seen h (true,18) true rfl)
lemma c141 : Ban A (0,2814749767237632) := by
  intro h
  exact three z.row 18 false (false,17) (true,16) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (true,16) false rfl) (seen h (true,18) false rfl)
lemma c142 : Ban A (2814749767368704,0) := by
  intro h
  exact three z.row 18 true (false,18) (true,16) (true,18) (by decide)
    (seen h (false,18) true rfl) (seen h (true,16) true rfl) (seen h (true,18) true rfl)
lemma c143 : Ban A (0,2814749767368704) := by
  intro h
  exact three z.row 18 false (false,18) (true,16) (true,18) (by decide)
    (seen h (false,18) false rfl) (seen h (true,16) false rfl) (seen h (true,18) false rfl)
lemma c144 : Ban A (70368744964096,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,13) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,13) true rfl)
lemma c145 : Ban A (0,70368744964096) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,13) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,13) false rfl)
lemma c146 : Ban A (4503599628156928,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,19) true rfl)
lemma c147 : Ban A (0,4503599628156928) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,19) false rfl)
lemma c148 : Ban A (4573968371810304,0) := by
  intro h
  exact three z.row 19 true (false,18) (true,13) (true,19) (by decide)
    (seen h (false,18) true rfl) (seen h (true,13) true rfl) (seen h (true,19) true rfl)
lemma c149 : Ban A (0,4573968371810304) := by
  intro h
  exact three z.row 19 false (false,18) (true,13) (true,19) (by decide)
    (seen h (false,18) false rfl) (seen h (true,13) false rfl) (seen h (true,19) false rfl)
lemma c150 : Ban A (4573968372072448,0) := by
  intro h
  exact three z.row 19 true (false,19) (true,13) (true,19) (by decide)
    (seen h (false,19) true rfl) (seen h (true,13) true rfl) (seen h (true,19) true rfl)
lemma c151 : Ban A (0,4573968372072448) := by
  intro h
  exact three z.row 19 false (false,19) (true,13) (true,19) (by decide)
    (seen h (false,19) false rfl) (seen h (true,13) false rfl) (seen h (true,19) false rfl)
lemma c152 : Ban A (2251799815258112,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,18) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,18) true rfl)
lemma c153 : Ban A (0,2251799815258112) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,18) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,18) false rfl)
lemma c154 : Ban A (9007199256313856,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,20) true rfl)
lemma c155 : Ban A (0,9007199256313856) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,20) false rfl)
lemma c156 : Ban A (11258999068950528,0) := by
  intro h
  exact three z.row 20 true (false,19) (true,18) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (true,18) true rfl) (seen h (true,20) true rfl)
lemma c157 : Ban A (0,11258999068950528) := by
  intro h
  exact three z.row 20 false (false,19) (true,18) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (true,18) false rfl) (seen h (true,20) false rfl)
lemma c158 : Ban A (11258999069474816,0) := by
  intro h
  exact three z.row 20 true (false,20) (true,18) (true,20) (by decide)
    (seen h (false,20) true rfl) (seen h (true,18) true rfl) (seen h (true,20) true rfl)
lemma c159 : Ban A (0,11258999069474816) := by
  intro h
  exact three z.row 20 false (false,20) (true,18) (true,20) (by decide)
    (seen h (false,20) false rfl) (seen h (true,18) false rfl) (seen h (true,20) false rfl)
lemma c160 : Ban A (140737491501056,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,14) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,14) true rfl)
lemma c161 : Ban A (0,140737491501056) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,14) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,14) false rfl)
lemma c162 : Ban A (18014398512627712,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,21) true rfl)
lemma c163 : Ban A (0,18014398512627712) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,21) false rfl)
lemma c164 : Ban A (18155135998885888,0) := by
  intro h
  exact three z.row 21 true (false,20) (true,14) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (true,14) true rfl) (seen h (true,21) true rfl)
lemma c165 : Ban A (0,18155135998885888) := by
  intro h
  exact three z.row 21 false (false,20) (true,14) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (true,14) false rfl) (seen h (true,21) false rfl)
lemma c166 : Ban A (18155135999934464,0) := by
  intro h
  exact three z.row 21 true (false,21) (true,14) (true,21) (by decide)
    (seen h (false,21) true rfl) (seen h (true,14) true rfl) (seen h (true,21) true rfl)
lemma c167 : Ban A (0,18155135999934464) := by
  intro h
  exact three z.row 21 false (false,21) (true,14) (true,21) (by decide)
    (seen h (false,21) false rfl) (seen h (true,14) false rfl) (seen h (true,21) false rfl)
lemma c168 : Ban A (9007199261032448,0) := by
  intro h
  exact three z.row 22 true (false,21) (false,22) (true,20) (by decide)
    (seen h (false,21) true rfl) (seen h (false,22) true rfl) (seen h (true,20) true rfl)
lemma c169 : Ban A (36028797025255424,0) := by
  intro h
  exact three z.row 22 true (false,21) (false,22) (true,22) (by decide)
    (seen h (false,21) true rfl) (seen h (false,22) true rfl) (seen h (true,22) true rfl)
lemma c170 : Ban A (0,36028797025255424) := by
  intro h
  exact three z.row 22 false (false,21) (false,22) (true,22) (by decide)
    (seen h (false,21) false rfl) (seen h (false,22) false rfl) (seen h (true,22) false rfl)
lemma c171 : Ban A (0,45035996275802112) := by
  intro h
  exact three z.row 22 false (false,21) (true,20) (true,22) (by decide)
    (seen h (false,21) false rfl) (seen h (true,20) false rfl) (seen h (true,22) false rfl)
lemma c172 : Ban A (45035996277899264,0) := by
  intro h
  exact three z.row 22 true (false,22) (true,20) (true,22) (by decide)
    (seen h (false,22) true rfl) (seen h (true,20) true rfl) (seen h (true,22) true rfl)
lemma c173 : Ban A (0,45035996277899264) := by
  intro h
  exact three z.row 22 false (false,22) (true,20) (true,22) (by decide)
    (seen h (false,22) false rfl) (seen h (true,20) false rfl) (seen h (true,22) false rfl)
lemma c174 : Ban A (0,72057594050510848) := by
  intro h
  exact three z.row 23 false (false,22) (false,23) (true,23) (by decide)
    (seen h (false,22) false rfl) (seen h (false,23) false rfl) (seen h (true,23) false rfl)
lemma c175 : Ban A (288230376164294656,0) := by
  intro h
  exact three z.row 23 true (false,22) (false,23) (true,25) (by decide)
    (seen h (false,22) true rfl) (seen h (false,23) true rfl) (seen h (true,25) true rfl)
lemma c176 : Ban A (0,360287970193833984) := by
  intro h
  exact three z.row 23 false (false,22) (true,23) (true,25) (by decide)
    (seen h (false,22) false rfl) (seen h (true,23) false rfl) (seen h (true,25) false rfl)
lemma c177 : Ban A (0,360287970198028288) := by
  intro h
  exact three z.row 23 false (false,23) (true,23) (true,25) (by decide)
    (seen h (false,23) false rfl) (seen h (true,23) false rfl) (seen h (true,25) false rfl)
lemma c178 : Ban A (144115188101021696,0) := by
  intro h
  exact three z.row 24 true (false,23) (false,24) (true,24) (by decide)
    (seen h (false,23) true rfl) (seen h (false,24) true rfl) (seen h (true,24) true rfl)
lemma c179 : Ban A (0,144115188101021696) := by
  intro h
  exact three z.row 24 false (false,23) (false,24) (true,24) (by decide)
    (seen h (false,23) false rfl) (seen h (false,24) false rfl) (seen h (true,24) false rfl)
lemma c180 : Ban A (9223372036879941632,0) := by
  intro h
  exact three z.row 24 true (false,23) (false,24) (true,30) (by decide)
    (seen h (false,23) true rfl) (seen h (false,24) true rfl) (seen h (true,30) true rfl)
lemma c181 : Ban A (0,9223372036879941632) := by
  intro h
  exact three z.row 24 false (false,23) (false,24) (true,30) (by decide)
    (seen h (false,23) false rfl) (seen h (false,24) false rfl) (seen h (true,30) false rfl)
lemma c182 : Ban A (9367487224939020288,0) := by
  intro h
  exact three z.row 24 true (false,23) (true,24) (true,30) (by decide)
    (seen h (false,23) true rfl) (seen h (true,24) true rfl) (seen h (true,30) true rfl)
lemma c183 : Ban A (0,9367487224939020288) := by
  intro h
  exact three z.row 24 false (false,23) (true,24) (true,30) (by decide)
    (seen h (false,23) false rfl) (seen h (true,24) false rfl) (seen h (true,30) false rfl)
lemma c184 : Ban A (9367487224947408896,0) := by
  intro h
  exact three z.row 24 true (false,24) (true,24) (true,30) (by decide)
    (seen h (false,24) true rfl) (seen h (true,24) true rfl) (seen h (true,30) true rfl)
lemma c185 : Ban A (0,9367487224947408896) := by
  intro h
  exact three z.row 24 false (false,24) (true,24) (true,30) (by decide)
    (seen h (false,24) false rfl) (seen h (true,24) false rfl) (seen h (true,30) false rfl)
lemma c186 : Ban A (288230376202043392,0) := by
  intro h
  exact three z.row 25 true (false,24) (false,25) (true,25) (by decide)
    (seen h (false,24) true rfl) (seen h (false,25) true rfl) (seen h (true,25) true rfl)
lemma c187 : Ban A (0,288230376202043392) := by
  intro h
  exact three z.row 25 false (false,24) (false,25) (true,25) (by decide)
    (seen h (false,24) false rfl) (seen h (false,25) false rfl) (seen h (true,25) false rfl)
lemma c188 : Ban A (18446744073759883264,0) := by
  intro h
  exact three z.row 25 true (false,24) (false,25) (true,31) (by decide)
    (seen h (false,24) true rfl) (seen h (false,25) true rfl) (seen h (true,31) true rfl)
lemma c189 : Ban A (0,18446744073759883264) := by
  intro h
  exact three z.row 25 false (false,24) (false,25) (true,31) (by decide)
    (seen h (false,24) false rfl) (seen h (false,25) false rfl) (seen h (true,31) false rfl)
lemma c190 : Ban A (18734974449878040576,0) := by
  intro h
  exact three z.row 25 true (false,24) (true,25) (true,31) (by decide)
    (seen h (false,24) true rfl) (seen h (true,25) true rfl) (seen h (true,31) true rfl)
lemma c191 : Ban A (0,18734974449878040576) := by
  intro h
  exact three z.row 25 false (false,24) (true,25) (true,31) (by decide)
    (seen h (false,24) false rfl) (seen h (true,25) false rfl) (seen h (true,31) false rfl)
lemma c192 : Ban A (18734974449894817792,0) := by
  intro h
  exact three z.row 25 true (false,25) (true,25) (true,31) (by decide)
    (seen h (false,25) true rfl) (seen h (true,25) true rfl) (seen h (true,31) true rfl)
lemma c193 : Ban A (0,18734974449894817792) := by
  intro h
  exact three z.row 25 false (false,25) (true,25) (true,31) (by decide)
    (seen h (false,25) false rfl) (seen h (true,25) false rfl) (seen h (true,31) false rfl)
lemma c194 : Ban A (576460752404086784,0) := by
  intro h
  exact three z.row 26 true (false,25) (false,26) (true,26) (by decide)
    (seen h (false,25) true rfl) (seen h (false,26) true rfl) (seen h (true,26) true rfl)
lemma c195 : Ban A (0,576460752404086784) := by
  intro h
  exact three z.row 26 false (false,25) (false,26) (true,26) (by decide)
    (seen h (false,25) false rfl) (seen h (false,26) false rfl) (seen h (true,26) false rfl)
lemma c196 : Ban A (2305843009314357248,0) := by
  intro h
  exact three z.row 26 true (false,25) (false,26) (true,28) (by decide)
    (seen h (false,25) true rfl) (seen h (false,26) true rfl) (seen h (true,28) true rfl)
lemma c197 : Ban A (0,2305843009314357248) := by
  intro h
  exact three z.row 26 false (false,25) (false,26) (true,28) (by decide)
    (seen h (false,25) false rfl) (seen h (false,26) false rfl) (seen h (true,28) false rfl)
lemma c198 : Ban A (2882303761550671872,0) := by
  intro h
  exact three z.row 26 true (false,25) (true,26) (true,28) (by decide)
    (seen h (false,25) true rfl) (seen h (true,26) true rfl) (seen h (true,28) true rfl)
lemma c199 : Ban A (0,2882303761550671872) := by
  intro h
  exact three z.row 26 false (false,25) (true,26) (true,28) (by decide)
    (seen h (false,25) false rfl) (seen h (true,26) false rfl) (seen h (true,28) false rfl)
lemma c200 : Ban A (2882303761584226304,0) := by
  intro h
  exact three z.row 26 true (false,26) (true,26) (true,28) (by decide)
    (seen h (false,26) true rfl) (seen h (true,26) true rfl) (seen h (true,28) true rfl)
lemma c201 : Ban A (0,2882303761584226304) := by
  intro h
  exact three z.row 26 false (false,26) (true,26) (true,28) (by decide)
    (seen h (false,26) false rfl) (seen h (true,26) false rfl) (seen h (true,28) false rfl)
lemma c202 : Ban A (8791261184,0) := by
  intro h
  exact three z.row 27 true (false,26) (false,27) (true,0) (by decide)
    (seen h (false,26) true rfl) (seen h (false,27) true rfl) (seen h (true,0) true rfl)
lemma c203 : Ban A (0,8791261184) := by
  intro h
  exact three z.row 27 false (false,26) (false,27) (true,0) (by decide)
    (seen h (false,26) false rfl) (seen h (false,27) false rfl) (seen h (true,0) false rfl)
lemma c204 : Ban A (1152921504808173568,0) := by
  intro h
  exact three z.row 27 true (false,26) (false,27) (true,27) (by decide)
    (seen h (false,26) true rfl) (seen h (false,27) true rfl) (seen h (true,27) true rfl)
lemma c205 : Ban A (0,1152921504808173568) := by
  intro h
  exact three z.row 27 false (false,26) (false,27) (true,27) (by decide)
    (seen h (false,26) false rfl) (seen h (false,27) false rfl) (seen h (true,27) false rfl)
lemma c206 : Ban A (1152921513263890432,0) := by
  intro h
  exact three z.row 27 true (false,26) (true,0) (true,27) (by decide)
    (seen h (false,26) true rfl) (seen h (true,0) true rfl) (seen h (true,27) true rfl)
lemma c207 : Ban A (0,1152921513263890432) := by
  intro h
  exact three z.row 27 false (false,26) (true,0) (true,27) (by decide)
    (seen h (false,26) false rfl) (seen h (true,0) false rfl) (seen h (true,27) false rfl)
lemma c208 : Ban A (1152921513330999296,0) := by
  intro h
  exact three z.row 27 true (false,27) (true,0) (true,27) (by decide)
    (seen h (false,27) true rfl) (seen h (true,0) true rfl) (seen h (true,27) true rfl)
lemma c209 : Ban A (0,1152921513330999296) := by
  intro h
  exact three z.row 27 false (false,27) (true,0) (true,27) (by decide)
    (seen h (false,27) false rfl) (seen h (true,0) false rfl) (seen h (true,27) false rfl)
lemma c210 : Ban A (2305843009616347136,0) := by
  intro h
  exact three z.row 28 true (false,27) (false,28) (true,28) (by decide)
    (seen h (false,27) true rfl) (seen h (false,28) true rfl) (seen h (true,28) true rfl)
lemma c211 : Ban A (0,2305843009616347136) := by
  intro h
  exact three z.row 28 false (false,27) (false,28) (true,28) (by decide)
    (seen h (false,27) false rfl) (seen h (false,28) false rfl) (seen h (true,28) false rfl)
lemma c212 : Ban A (36893488147821756416,0) := by
  intro h
  exact three z.row 28 true (false,27) (false,28) (true,32) (by decide)
    (seen h (false,27) true rfl) (seen h (false,28) true rfl) (seen h (true,32) true rfl)
lemma c213 : Ban A (0,36893488147821756416) := by
  intro h
  exact three z.row 28 false (false,27) (false,28) (true,32) (by decide)
    (seen h (false,27) false rfl) (seen h (false,28) false rfl) (seen h (true,32) false rfl)
lemma c214 : Ban A (39199331156767014912,0) := by
  intro h
  exact three z.row 28 true (false,27) (true,28) (true,32) (by decide)
    (seen h (false,27) true rfl) (seen h (true,28) true rfl) (seen h (true,32) true rfl)
lemma c215 : Ban A (0,39199331156767014912) := by
  intro h
  exact three z.row 28 false (false,27) (true,28) (true,32) (by decide)
    (seen h (false,27) false rfl) (seen h (true,28) false rfl) (seen h (true,32) false rfl)
lemma c216 : Ban A (39199331156901232640,0) := by
  intro h
  exact three z.row 28 true (false,28) (true,28) (true,32) (by decide)
    (seen h (false,28) true rfl) (seen h (true,28) true rfl) (seen h (true,32) true rfl)
lemma c217 : Ban A (0,39199331156901232640) := by
  intro h
  exact three z.row 28 false (false,28) (true,28) (true,32) (by decide)
    (seen h (false,28) false rfl) (seen h (true,28) false rfl) (seen h (true,32) false rfl)
lemma c218 : Ban A (144115188881162240,0) := by
  intro h
  exact three z.row 29 true (false,28) (false,29) (true,24) (by decide)
    (seen h (false,28) true rfl) (seen h (false,29) true rfl) (seen h (true,24) true rfl)
lemma c219 : Ban A (0,144115188881162240) := by
  intro h
  exact three z.row 29 false (false,28) (false,29) (true,24) (by decide)
    (seen h (false,28) false rfl) (seen h (false,29) false rfl) (seen h (true,24) false rfl)
lemma c220 : Ban A (4611686019232694272,0) := by
  intro h
  exact three z.row 29 true (false,28) (false,29) (true,29) (by decide)
    (seen h (false,28) true rfl) (seen h (false,29) true rfl) (seen h (true,29) true rfl)
lemma c221 : Ban A (0,4611686019232694272) := by
  intro h
  exact three z.row 29 false (false,28) (false,29) (true,29) (by decide)
    (seen h (false,28) false rfl) (seen h (false,29) false rfl) (seen h (true,29) false rfl)
lemma c222 : Ban A (4755801206771679232,0) := by
  intro h
  exact three z.row 29 true (false,28) (true,24) (true,29) (by decide)
    (seen h (false,28) true rfl) (seen h (true,24) true rfl) (seen h (true,29) true rfl)
lemma c223 : Ban A (0,4755801206771679232) := by
  intro h
  exact three z.row 29 false (false,28) (true,24) (true,29) (by decide)
    (seen h (false,28) false rfl) (seen h (true,24) false rfl) (seen h (true,29) false rfl)
lemma c224 : Ban A (4755801207040114688,0) := by
  intro h
  exact three z.row 29 true (false,29) (true,24) (true,29) (by decide)
    (seen h (false,29) true rfl) (seen h (true,24) true rfl) (seen h (true,29) true rfl)
lemma c225 : Ban A (0,4755801207040114688) := by
  intro h
  exact three z.row 29 false (false,29) (true,24) (true,29) (by decide)
    (seen h (false,29) false rfl) (seen h (true,24) false rfl) (seen h (true,29) false rfl)
lemma c226 : Ban A (17593796657152,0) := by
  intro h
  exact three z.row 30 true (false,29) (false,30) (true,11) (by decide)
    (seen h (false,29) true rfl) (seen h (false,30) true rfl) (seen h (true,11) true rfl)
lemma c227 : Ban A (0,17593796657152) := by
  intro h
  exact three z.row 30 false (false,29) (false,30) (true,11) (by decide)
    (seen h (false,29) false rfl) (seen h (false,30) false rfl) (seen h (true,11) false rfl)
lemma c228 : Ban A (9223372038465388544,0) := by
  intro h
  exact three z.row 30 true (false,29) (false,30) (true,30) (by decide)
    (seen h (false,29) true rfl) (seen h (false,30) true rfl) (seen h (true,30) true rfl)
lemma c229 : Ban A (0,9223372038465388544) := by
  intro h
  exact three z.row 30 false (false,29) (false,30) (true,30) (by decide)
    (seen h (false,29) false rfl) (seen h (false,30) false rfl) (seen h (true,30) false rfl)
lemma c230 : Ban A (9223389629577691136,0) := by
  intro h
  exact three z.row 30 true (false,29) (true,11) (true,30) (by decide)
    (seen h (false,29) true rfl) (seen h (true,11) true rfl) (seen h (true,30) true rfl)
lemma c231 : Ban A (0,9223389629577691136) := by
  intro h
  exact three z.row 30 false (false,29) (true,11) (true,30) (by decide)
    (seen h (false,29) false rfl) (seen h (true,11) false rfl) (seen h (true,30) false rfl)
lemma c232 : Ban A (9223389630114562048,0) := by
  intro h
  exact three z.row 30 true (false,30) (true,11) (true,30) (by decide)
    (seen h (false,30) true rfl) (seen h (true,11) true rfl) (seen h (true,30) true rfl)
lemma c233 : Ban A (0,9223389630114562048) := by
  intro h
  exact three z.row 30 false (false,30) (true,11) (true,30) (by decide)
    (seen h (false,30) false rfl) (seen h (true,11) false rfl) (seen h (true,30) false rfl)
lemma c234 : Ban A (576460755524648960,0) := by
  intro h
  exact three z.row 31 true (false,30) (false,31) (true,26) (by decide)
    (seen h (false,30) true rfl) (seen h (false,31) true rfl) (seen h (true,26) true rfl)
lemma c235 : Ban A (0,576460755524648960) := by
  intro h
  exact three z.row 31 false (false,30) (false,31) (true,26) (by decide)
    (seen h (false,30) false rfl) (seen h (false,31) false rfl) (seen h (true,26) false rfl)
lemma c236 : Ban A (18446744076930777088,0) := by
  intro h
  exact three z.row 31 true (false,30) (false,31) (true,31) (by decide)
    (seen h (false,30) true rfl) (seen h (false,31) true rfl) (seen h (true,31) true rfl)
lemma c237 : Ban A (0,18446744076930777088) := by
  intro h
  exact three z.row 31 false (false,30) (false,31) (true,31) (by decide)
    (seen h (false,30) false rfl) (seen h (false,31) false rfl) (seen h (true,31) false rfl)
lemma c238 : Ban A (19023204827086716928,0) := by
  intro h
  exact three z.row 31 true (false,30) (true,26) (true,31) (by decide)
    (seen h (false,30) true rfl) (seen h (true,26) true rfl) (seen h (true,31) true rfl)
lemma c239 : Ban A (0,19023204827086716928) := by
  intro h
  exact three z.row 31 false (false,30) (true,26) (true,31) (by decide)
    (seen h (false,30) false rfl) (seen h (true,26) false rfl) (seen h (true,31) false rfl)
lemma c240 : Ban A (19023204828160458752,0) := by
  intro h
  exact three z.row 31 true (false,31) (true,26) (true,31) (by decide)
    (seen h (false,31) true rfl) (seen h (true,26) true rfl) (seen h (true,31) true rfl)
lemma c241 : Ban A (0,19023204828160458752) := by
  intro h
  exact three z.row 31 false (false,31) (true,26) (true,31) (by decide)
    (seen h (false,31) false rfl) (seen h (true,26) false rfl) (seen h (true,31) false rfl)
lemma c242 : Ban A (0,4611686024869838848) := by
  intro h
  exact three z.row 32 false (false,31) (false,32) (true,29) (by decide)
    (seen h (false,31) false rfl) (seen h (false,32) false rfl) (seen h (true,29) false rfl)
lemma c243 : Ban A (0,36893488153861554176) := by
  intro h
  exact three z.row 32 false (false,31) (false,32) (true,32) (by decide)
    (seen h (false,31) false rfl) (seen h (false,32) false rfl) (seen h (true,32) false rfl)
lemma c244 : Ban A (41505174167993974784,0) := by
  intro h
  exact three z.row 32 true (false,31) (true,29) (true,32) (by decide)
    (seen h (false,31) true rfl) (seen h (true,29) true rfl) (seen h (true,32) true rfl)
lemma c245 : Ban A (0,41505174170141458432) := by
  intro h
  exact three z.row 32 false (false,32) (true,29) (true,32) (by decide)
    (seen h (false,32) false rfl) (seen h (true,29) false rfl) (seen h (true,32) false rfl)
lemma c246 : Ban A (36029449853992978,0) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) false
    id (by decide +kernel)
lemma c247 : Ban A (0,36029449853992978) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) true
    id (by decide +kernel)
lemma c248 : Ban A (7009386627144,0) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) false
    id (by decide +kernel)
lemma c249 : Ban A (0,7009386627144) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) true
    id (by decide +kernel)
lemma c250 : Ban A (154618822853,0) := by
  intro h
  exact shut h z.conn 134 1 0 (by decide) false
    id (by decide +kernel)
lemma c251 : Ban A (0,154618822853) := by
  intro h
  exact shut h z.conn 134 1 0 (by decide) true
    id (by decide +kernel)
lemma c252 : Ban A (10479720202528,0) := by
  intro h
  exact shut h z.conn 448 6 0 (by decide) false
    id (by decide +kernel)
lemma c253 : Ban A (0,10479720202528) := by
  intro h
  exact shut h z.conn 448 6 0 (by decide) true
    id (by decide +kernel)
lemma c254 : Ban A (288089226347648,0) := by
  intro h
  exact shut h z.conn 1792 8 0 (by decide) false
    id (by decide +kernel)
lemma c255 : Ban A (0,288089226347648) := by
  intro h
  exact shut h z.conn 1792 8 0 (by decide) true
    id (by decide +kernel)
lemma c256 : Ban A (21427282602393600,0) := by
  intro h
  exact shut h z.conn 458752 16 0 (by decide) false
    id (by decide +kernel)
lemma c257 : Ban A (0,21427282602393600) := by
  intro h
  exact shut h z.conn 458752 16 0 (by decide) true
    id (by decide +kernel)
lemma c258 : Ban A (1266637396004864,0) := by
  intro h
  exact shut h z.conn 548864 13 0 (by decide) false
    id (by decide +kernel)
lemma c259 : Ban A (0,1266637396004864) := by
  intro h
  exact shut h z.conn 548864 13 0 (by decide) true
    id (by decide +kernel)
lemma c260 : Ban A (14144117580890112,0) := by
  intro h
  exact shut h z.conn 1835008 18 0 (by decide) false
    id (by decide +kernel)
lemma c261 : Ban A (0,14144117580890112) := by
  intro h
  exact shut h z.conn 1835008 18 0 (by decide) true
    id (by decide +kernel)
lemma c262 : Ban A (56435732835205120,0) := by
  intro h
  exact shut h z.conn 7340032 20 0 (by decide) false
    id (by decide +kernel)
lemma c263 : Ban A (0,27886288892715859968) := by
  intro h
  exact shut h z.conn 58720256 23 0 (by decide) true
    id (by decide +kernel)
lemma c264 : Ban A (38622870413221298176,0) := by
  intro h
  exact shut h z.conn 469762048 26 0 (by decide) false
    id (by decide +kernel)
lemma c265 : Ban A (0,38622870413221298176) := by
  intro h
  exact shut h z.conn 469762048 26 0 (by decide) true
    id (by decide +kernel)
lemma c266 : Ban A (4611703611980775424,0) := by
  intro h
  exact shut h z.conn 1627389952 24 0 (by decide) false
    id (by decide +kernel)
lemma c267 : Ban A (0,4611703611980775424) := by
  intro h
  exact shut h z.conn 1627389952 24 0 (by decide) true
    id (by decide +kernel)
lemma c268 : Ban A (2594073388670517248,0) := by
  intro h
  exact shut h z.conn 2248146944 25 0 (by decide) false
    id (by decide +kernel)
lemma c269 : Ban A (0,2594073388670517248) := by
  intro h
  exact shut h z.conn 2248146944 25 0 (by decide) true
    id (by decide +kernel)
lemma c270 : Ban A (0,2449958204403089408) := by
  intro h
  exact shut h z.conn 5100273664 28 0 (by decide) true
    id (by decide +kernel)
lemma c271 : Ban A (9637906612944,0) := by
  intro h
  exact shut h z.conn 864 5 0 (by decide) false
    id (by decide +kernel)
lemma c272 : Ban A (0,9637906612944) := by
  intro h
  exact shut h z.conn 864 5 0 (by decide) true
    id (by decide +kernel)
lemma c273 : Ban A (15427522527811,0) := by
  intro h
  exact shut h z.conn 898 1 0 (by decide) false
    id (by decide +kernel)
lemma c274 : Ban A (0,15427522527811) := by
  intro h
  exact shut h z.conn 898 1 0 (by decide) true
    id (by decide +kernel)
lemma c275 : Ban A (0,9147936746209280) := by
  intro h
  exact shut h z.conn 3473408 16 0 (by decide) true
    id (by decide +kernel)
lemma c276 : Ban A (0,29343766324469760) := by
  intro h
  exact shut h z.conn 3686400 14 0 (by decide) true
    id (by decide +kernel)
lemma c277 : Ban A (1008823911443333120,0) := by
  intro h
  exact shut h z.conn 3271557120 24 0 (by decide) false
    id (by decide +kernel)
lemma c278 : Ban A (0,65284197795112157184) := by
  intro h
  exact shut h z.conn 8053063680 29 0 (by decide) true
    id (by decide +kernel)
lemma c279 : Ban A (9225589752520,0) := by
  intro h
  exact shut h z.conn 880 4 0 (by decide) false
    id (by decide +kernel)
lemma c280 : Ban A (0,9225589752520) := by
  intro h
  exact shut h z.conn 880 4 0 (by decide) true
    id (by decide +kernel)
lemma c281 : Ban A (15530601742917,0) := by
  intro h
  exact shut h z.conn 902 1 0 (by decide) false
    id (by decide +kernel)
lemma c282 : Ban A (0,15530601742917) := by
  intro h
  exact shut h z.conn 902 1 0 (by decide) true
    id (by decide +kernel)
lemma c283 : Ban A (13778255086115,0) := by
  intro h
  exact shut h z.conn 962 1 0 (by decide) false
    id (by decide +kernel)
lemma c284 : Ban A (0,13778255086115) := by
  intro h
  exact shut h z.conn 962 1 0 (by decide) true
    id (by decide +kernel)
lemma c285 : Ban A (10771777978896,0) := by
  intro h
  exact shut h z.conn 992 5 0 (by decide) false
    id (by decide +kernel)
lemma c286 : Ban A (0,10771777978896) := by
  intro h
  exact shut h z.conn 992 5 0 (by decide) true
    id (by decide +kernel)
lemma c287 : Ban A (282316790301904,0) := by
  intro h
  exact shut h z.conn 1888 5 0 (by decide) false
    id (by decide +kernel)
lemma c288 : Ban A (0,282316790301904) := by
  intro h
  exact shut h z.conn 1888 5 0 (by decide) true
    id (by decide +kernel)
lemma c289 : Ban A (288106406216771,0) := by
  intro h
  exact shut h z.conn 1922 1 0 (by decide) false
    id (by decide +kernel)
lemma c290 : Ban A (0,288106406216771) := by
  intro h
  exact shut h z.conn 1922 1 0 (by decide) true
    id (by decide +kernel)
lemma c291 : Ban A (0,10309021024944128) := by
  intro h
  exact shut h z.conn 3604480 16 0 (by decide) true
    id (by decide +kernel)
lemma c292 : Ban A (0,30399297487130624) := by
  intro h
  exact shut h z.conn 3694592 13 0 (by decide) true
    id (by decide +kernel)
lemma c293 : Ban A (0,27654916464074752) := by
  intro h
  exact shut h z.conn 3948544 14 0 (by decide) true
    id (by decide +kernel)
lemma c294 : Ban A (0,13721905116971008) := by
  intro h
  exact shut h z.conn 3997696 16 0 (by decide) true
    id (by decide +kernel)
lemma c295 : Ban A (36169534512529408,0) := by
  intro h
  exact shut h z.conn 7667712 16 0 (by decide) false
    id (by decide +kernel)
lemma c296 : Ban A (56365364090789888,0) := by
  intro h
  exact shut h z.conn 7880704 14 0 (by decide) false
    id (by decide +kernel)
lemma c297 : Ban A (53178504409721605120,0) := by
  intro h
  exact shut h z.conn 2013267968 11 0 (by decide) false
    id (by decide +kernel)
lemma c298 : Ban A (29975959131220085760,0) := by
  intro h
  exact shut h z.conn 3422554112 11 0 (by decide) false
    id (by decide +kernel)
lemma c299 : Ban A (5476394741526429696,0) := by
  intro h
  exact shut h z.conn 3808428032 24 0 (by decide) false
    id (by decide +kernel)
lemma c300 : Ban A (0,18590859267925868544) := by
  intro h
  exact shut h z.conn 7314866176 26 0 (by decide) true
    id (by decide +kernel)
lemma c301 : Ban A (0,55916710570206691328) := by
  intro h
  exact shut h z.conn 8069840896 24 0 (by decide) true
    id (by decide +kernel)
lemma c302 : Ban A (0,30696552656772530176) := by
  intro h
  exact shut h z.conn 8321499136 28 0 (by decide) true
    id (by decide +kernel)
lemma c303 : Ban A (0,36036837197742210) := by
  intro h
  exact shut h z.conn 252 2 0 (by decide) true
    id (by decide +kernel)
lemma c304 : Ban A (14568529068302,0) := by
  intro h
  exact shut h z.conn 500 2 0 (by decide) false
    id (by decide +kernel)
lemma c305 : Ban A (13881334301221,0) := by
  intro h
  exact shut h z.conn 966 1 0 (by decide) false
    id (by decide +kernel)
lemma c306 : Ban A (0,13881334301221) := by
  intro h
  exact shut h z.conn 966 1 0 (by decide) true
    id (by decide +kernel)
lemma c307 : Ban A (10359461118472,0) := by
  intro h
  exact shut h z.conn 1008 4 0 (by decide) false
    id (by decide +kernel)
lemma c308 : Ban A (0,10359461118472) := by
  intro h
  exact shut h z.conn 1008 4 0 (by decide) true
    id (by decide +kernel)
lemma c309 : Ban A (281904473441480,0) := by
  intro h
  exact shut h z.conn 1904 4 0 (by decide) false
    id (by decide +kernel)
lemma c310 : Ban A (0,281904473441480) := by
  intro h
  exact shut h z.conn 1904 4 0 (by decide) true
    id (by decide +kernel)
lemma c311 : Ban A (288209485431877,0) := by
  intro h
  exact shut h z.conn 1926 1 0 (by decide) false
    id (by decide +kernel)
lemma c312 : Ban A (0,288209485431877) := by
  intro h
  exact shut h z.conn 1926 1 0 (by decide) true
    id (by decide +kernel)
lemma c313 : Ban A (286457138775075,0) := by
  intro h
  exact shut h z.conn 1986 1 0 (by decide) false
    id (by decide +kernel)
lemma c314 : Ban A (0,286457138775075) := by
  intro h
  exact shut h z.conn 1986 1 0 (by decide) true
    id (by decide +kernel)
lemma c315 : Ban A (283450661667856,0) := by
  intro h
  exact shut h z.conn 2016 5 0 (by decide) false
    id (by decide +kernel)
lemma c316 : Ban A (0,283450661667856) := by
  intro h
  exact shut h z.conn 2016 5 0 (by decide) true
    id (by decide +kernel)
lemma c317 : Ban A (0,28710447626735616) := by
  intro h
  exact shut h z.conn 3956736 13 0 (by decide) true
    id (by decide +kernel)
lemma c318 : Ban A (0,14882989395705856) := by
  intro h
  exact shut h z.conn 4128768 16 0 (by decide) true
    id (by decide +kernel)
lemma c319 : Ban A (37330618791264256,0) := by
  intro h
  exact shut h z.conn 7798784 16 0 (by decide) false
    id (by decide +kernel)
lemma c320 : Ban A (57420895253450752,0) := by
  intro h
  exact shut h z.conn 7888896 13 0 (by decide) false
    id (by decide +kernel)
lemma c321 : Ban A (54676514230394880,0) := by
  intro h
  exact shut h z.conn 8142848 14 0 (by decide) false
    id (by decide +kernel)
lemma c322 : Ban A (40743502883291136,0) := by
  intro h
  exact shut h z.conn 8192000 16 0 (by decide) false
    id (by decide +kernel)
lemma c323 : Ban A (43811017184816139264,0) := by
  intro h
  exact shut h z.conn 2030045184 11 0 (by decide) false
    id (by decide +kernel)
lemma c324 : Ban A (51449122152777780224,0) := by
  intro h
  exact shut h z.conn 2080376832 11 0 (by decide) false
    id (by decide +kernel)
lemma c325 : Ban A (11817445433645468672,0) := by
  intro h
  exact shut h z.conn 3456108544 11 0 (by decide) false
    id (by decide +kernel)
lemma c326 : Ban A (64563604269559712768,0) := by
  intro h
  exact shut h z.conn 3690989568 11 0 (by decide) false
    id (by decide +kernel)
lemma c327 : Ban A (0,432345570351251456) := by
  intro h
  exact shut h z.conn 7348420608 25 0 (by decide) true
    id (by decide +kernel)
lemma c328 : Ban A (0,19743780780921323520) := by
  intro h
  exact shut h z.conn 7449083904 26 0 (by decide) true
    id (by decide +kernel)
lemma c329 : Ban A (0,21329065431867064320) := by
  intro h
  exact shut h z.conn 8338276352 24 0 (by decide) true
    id (by decide +kernel)
lemma c330 : Ban A (286560217990181,0) := by
  intro h
  exact shut h z.conn 1990 1 0 (by decide) false
    id (by decide +kernel)
lemma c331 : Ban A (0,286560217990181) := by
  intro h
  exact shut h z.conn 1990 1 0 (by decide) true
    id (by decide +kernel)
lemma c332 : Ban A (283038344807432,0) := by
  intro h
  exact shut h z.conn 2032 4 0 (by decide) false
    id (by decide +kernel)
lemma c333 : Ban A (0,283038344807432) := by
  intro h
  exact shut h z.conn 2032 4 0 (by decide) true
    id (by decide +kernel)
lemma c334 : Ban A (55732045393055744,0) := by
  intro h
  exact shut h z.conn 8151040 13 0 (by decide) false
    id (by decide +kernel)
lemma c335 : Ban A (41904587162025984,0) := by
  intro h
  exact shut h z.conn 8323072 16 0 (by decide) false
    id (by decide +kernel)
lemma c336 : Ban A (42081634927872314368,0) := by
  intro h
  exact shut h z.conn 2097154048 11 0 (by decide) false
    id (by decide +kernel)
lemma c337 : Ban A (46405090571985095680,0) := by
  intro h
  exact shut h z.conn 3724544000 11 0 (by decide) false
    id (by decide +kernel)
lemma c338 : Ban A (0,1585267083346706432) := by
  intro h
  exact shut h z.conn 7482638336 25 0 (by decide) true
    id (by decide +kernel)
lemma c339 : Ban A (9042383628980224,0) := by
  intro h
  exact shut h z.conn 4153344 13 0 (by decide) false
    id (by decide +kernel)
lemma c340 : Ban A (0,9042383628980224) := by
  intro h
  exact shut h z.conn 4153344 13 0 (by decide) true
    id (by decide +kernel)
lemma c341 : Ban A (36037936709370369,0) := by
  intro h
  exact shut h z.conn 1022 1 0 (by decide) false
    id (by decide +kernel)
lemma c342 : Ban A (0,81064793294817280) := by
  intro h
  exact shut h z.conn 4157440 12 0 (by decide) true
    id (by decide +kernel)
lemma c343 : Ban A (36063981395300352,0) := by
  intro h
  exact shut h z.conn 8347648 13 0 (by decide) false
    id (by decide +kernel)
lemma c344 : Ban A (0,72075190724460544) := by
  intro h
  exact shut h z.conn 8447328256 23 0 (by decide) true
    id (by decide +kernel)
lemma c345 : Ban A (36345525091438592,0) := by
  intro h
  exact shut h z.conn 8380416 13 0 (by decide) false
    id (by decide +kernel)
lemma c346 : Ban A (1441169747830898689,0) := by
  intro h
  exact shut h z.conn 8573157377 0 1 (by decide) false
    id (by decide +kernel)
lemma c347 : Ban A (0,1224996703719915520) := by
  intro h
  exact shut h z.conn 8581545984 23 0 (by decide) true
    id (by decide +kernel)
lemma c348 : Ban A (0,36310353600054272) := by
  intro h
  exact shut h z.conn 2047 0 11 (by decide) true
    id (by decide +kernel)
lemma c349 : Ban A (316659352997900,0) := by
  intro h
  exact shut h z.conn 8380424 3 0 (by decide) false
    id (by decide +kernel)
lemma c350 : Ban A (324259173179115520,0) := by
  intro h
  exact shut h z.conn 16740352 12 0 (by decide) false
    id (by decide +kernel)
lemma c351 : Ban A (288230651038010369,0) := by
  intro h
  exact shut h z.conn 8573159425 0 1 (by decide) false
    id (by decide +kernel)
lemma c352 : Ban A (0,72057606927027200) := by
  intro h
  exact shut h z.conn 8581548032 11 0 (by decide) true
    id (by decide +kernel)
lemma c353 : Ban A (0,36028809903916032) := by
  intro h
  exact shut h z.conn 34815 0 11 (by decide) true
    id (by decide +kernel)
lemma c354 : Ban A (0,72339069018834956) := by
  intro h
  exact shut h z.conn 8384520 3 0 (by decide) true
    id (by decide +kernel)
lemma c355 : Ban A (324540716875253760,0) := by
  intro h
  exact shut h z.conn 16773120 12 0 (by decide) false
    id (by decide +kernel)
lemma c356 : Ban A (288511851136813068,0) := by
  intro h
  exact shut h z.conn 16773128 3 0 (by decide) false
    id (by decide +kernel)
lemma c357 : Ban A (0,288511851136813068) := by
  intro h
  exact shut h z.conn 16773128 3 0 (by decide) true
    id (by decide +kernel)
lemma c358 : Ban A (35459254195201,0) := by
  intro h
  exact shut h z.conn 8581552129 0 1 (by decide) false
    id (by decide +kernel)
lemma c359 : Ban A (288520664409704753,0) := by
  intro h
  exact shut h z.conn 8573160993 0 1 (by decide) false
    id (by decide +kernel)
lemma c360 : Ban A (4611686018695823360,9223372036854775808) := (r 57 (c222 z) (r 23 (r 24 (r 29 (c220 z) (r 30 (r 44 (c266 z) (c231 z)) (c229 z))) (c185 z)) (c183 z)))
lemma c361 : Ban A (2594073388603408384,0) := (r 25 (c186 z) (r 26 (c268 z) (r 59 (c234 z) (c195 z))))
lemma c362 : Ban A (1090519040,64563604257983430656) := (r 32 (c1 z) (r 62 (r 28 (c360 z) (r 56 (c0 z) (r 31 (r 61 (r 58 (c361 z) (r 23 (r 57 (c178 z) (r 29 (r 44 (c226 z) (r 59 (c234 z) (c278 z))) (c219 z))) (c177 z))) (c217 z)) (c243 z)))) (c245 z)))
lemma c363 : Ban A (6917529027641081856,27670116111638069248) := (r 59 (r 25 (c198 z) (r 56 (c0 z) (r 29 (r 57 (c224 z) (r 22 (r 23 (r 58 (c175 z) (c193 z)) (c183 z)) (c263 z))) (c229 z)))) (c239 z))
lemma c364 : Ban A (288511851136813056,721554505728) := (r 2 (r 3 (c356 z) (c33 z)) (c21 z))
lemma c365 : Ban A (288511988575766546,0) := (r 2 (c16 z) (r 3 (c28 z) (r 36 (r 55 (c355 z) (c25 z)) (c23 z))))
lemma c366 : Ban A (0,7009386627080) := (r 5 (r 39 (r 6 (c44 z) (c249 z)) (c33 z)) (c43 z))
lemma c367 : Ban A (288511859726747776,7713761263616) := (r 0 (r 38 (c4 z) (r 4 (r 1 (r 37 (c365 z) (r 3 (r 39 (c30 z) (r 6 (r 35 (c52 z) (c364 z)) (c51 z))) (c366 z))) (c13 z)) (c41 z))) (c11 z))
lemma c368 : Ban A (288511851136813088,171798691840) := (r 2 (r 3 (c356 z) (r 39 (r 6 (c44 z) (r 4 (r 38 (c36 z) (r 41 (c48 z) (r 42 (c38 z) (c249 z)))) (c29 z))) (c364 z))) (c21 z))
lemma c369 : Ban A (288511859726748160,15393162788864) := (r 7 (r 8 (r 34 (c68 z) (r 40 (r 6 (c54 z) (r 5 (r 35 (c58 z) (r 37 (r 39 (r 4 (c34 z) (r 38 (r 0 (c4 z) (r 1 (r 2 (c16 z) (r 3 (c32 z) (r 36 (r 55 (c355 z) (c25 z)) (c23 z)))) (c7 z))) (c41 z))) (c51 z)) (c368 z))) (c47 z))) (c367 z))) (c67 z)) (c65 z))
lemma c370 : Ban A (288511851136813056,12) := (r 36 (r 55 (c355 z) (c25 z)) (c23 z))
lemma c371 : Ban A (2199023255552,4398046511128) := (r 5 (r 39 (c48 z) (c31 z)) (c39 z))
lemma c372 : Ban A (2199023255600,4432406249472) := (r 32 (c1 z) (r 38 (c36 z) (r 0 (r 6 (c46 z) (r 7 (r 8 (c60 z) (r 34 (r 40 (c10 z) (c57 z)) (c73 z))) (c53 z))) (c3 z))))
lemma c373 : Ban A (2345052144148,13194139533312) := (r 35 (c20 z) (r 5 (c372 z) (r 39 (c34 z) (r 6 (r 38 (r 0 (c4 z) (r 1 (c16 z) (r 40 (r 7 (c54 z) (r 8 (r 34 (c68 z) (c7 z)) (c63 z))) (c9 z)))) (c43 z)) (c45 z)))))
lemma c374 : Ban A (2199023255552,4569845203008) := (r 1 (r 7 (r 8 (c60 z) (r 34 (r 40 (c12 z) (c57 z)) (c73 z))) (c53 z)) (c19 z))
lemma c375 : Ban A (288511859726748160,13194139533320) := (r 41 (r 4 (r 2 (r 37 (c373 z) (r 39 (r 6 (c50 z) (r 35 (r 5 (c48 z) (r 38 (r 0 (c4 z) (r 1 (c14 z) (r 40 (r 7 (c58 z) (r 8 (r 34 (c68 z) (c7 z)) (c63 z))) (c9 z)))) (c43 z))) (c374 z))) (c33 z))) (c370 z)) (c371 z)) (c369 z))
lemma c376 : Ban A (42949673472,13743895347232) := (r 38 (r 0 (c4 z) (r 6 (r 7 (c52 z) (r 8 (r 34 (c68 z) (r 40 (c56 z) (c11 z))) (c63 z))) (c45 z))) (c43 z))
lemma c377 : Ban A (2241972929048,13194139533316) := (r 39 (c30 z) (r 5 (r 6 (c46 z) (r 32 (c1 z) (r 38 (c36 z) (r 0 (r 37 (c28 z) (r 1 (r 40 (c8 z) (r 7 (r 8 (c60 z) (r 34 (c6 z) (c73 z))) (c55 z))) (c17 z))) (c3 z))))) (c376 z)))
lemma c378 : Ban A (2241972929032,13194139533316) := (r 4 (c377 z) (r 38 (r 0 (c4 z) (r 5 (r 39 (c48 z) (r 37 (r 1 (c18 z) (r 40 (r 7 (c58 z) (r 8 (r 34 (c68 z) (c7 z)) (c63 z))) (c9 z))) (c35 z))) (c39 z))) (c41 z)))
lemma c379 : Ban A (288511859726748160,13194139533312) := (r 3 (r 2 (c356 z) (r 41 (r 35 (c378 z) (r 1 (r 37 (r 4 (c28 z) (r 5 (r 6 (c46 z) (r 7 (r 8 (c60 z) (r 34 (r 40 (c12 z) (c57 z)) (c73 z))) (c53 z))) (c39 z))) (c21 z)) (c15 z))) (c369 z))) (c375 z))
lemma c380 : Ban A (288518448206579744,34359738368) := (r 32 (c1 z) (r 38 (c42 z) (r 0 (r 6 (c46 z) (r 40 (r 1 (c8 z) (r 2 (r 4 (c38 z) (r 39 (c48 z) (r 3 (c356 z) (c31 z)))) (c15 z))) (c57 z))) (c3 z))))
lemma c381 : Ban A (288512400892626952,34359738368) := (r 2 (c356 z) (r 37 (c32 z) (c21 z)))
lemma c382 : Ban A (5497558138880,171798691848) := (r 32 (c1 z) (r 4 (r 38 (c40 z) (r 0 (r 1 (c8 z) (c19 z)) (c3 z))) (c29 z)))
lemma c383 : Ban A (288517357284886656,51539607584) := (r 6 (c54 z) (r 39 (r 3 (c381 z) (r 37 (r 4 (c34 z) (r 38 (r 0 (c4 z) (r 1 (r 2 (c16 z) (c370 z)) (c7 z))) (c37 z))) (c382 z))) (c45 z)))
lemma c384 : Ban A (288516257773258752,8847632630016) := (r 41 (r 5 (c380 z) (r 7 (r 40 (c383 z) (r 6 (r 39 (c50 z) (c253 z)) (c57 z))) (c63 z))) (c67 z))
lemma c385 : Ban A (2748779069448,274877906944) := (r 4 (c30 z) (r 5 (c48 z) (c37 z)))
lemma c386 : Ban A (288230384750036992,8796093023232) := (r 9 (r 48 (r 42 (r 34 (c74 z) (r 8 (c70 z) (r 7 (r 35 (r 40 (c58 z) (r 1 (r 37 (c18 z) (r 0 (r 38 (c4 z) (r 2 (c14 z) (r 3 (r 41 (r 39 (c385 z) (r 4 (r 5 (c38 z) (r 6 (c52 z) (c45 z))) (c35 z))) (c67 z)) (c370 z)))) (c11 z))) (c13 z))) (c384 z)) (c63 z)))) (c379 z)) (c83 z)) (c77 z))
lemma c387 : Ban A (10995116277792,1099511627776) := (r 6 (c46 z) (r 7 (c64 z) (c55 z)))
lemma c388 : Ban A (288520647229835568,0) := (r 32 (c1 z) (r 38 (c36 z) (r 0 (r 9 (c80 z) (r 42 (c38 z) (r 34 (c359 z) (c75 z)))) (c3 z))))
lemma c389 : Ban A (288239206612863024,2748779070464) := (r 6 (r 7 (c52 z) (r 8 (r 48 (c388 z) (r 9 (r 42 (c38 z) (r 34 (c68 z) (c255 z))) (c79 z))) (c61 z))) (c51 z))
lemma c390 : Ban A (288239206612863024,549755814912) := (r 32 (c1 z) (r 38 (c36 z) (r 0 (r 41 (r 8 (c66 z) (r 42 (c38 z) (r 34 (r 40 (c10 z) (c387 z)) (c73 z)))) (c389 z)) (c3 z))))
lemma c391 : Ban A (10067403341832,4398046511376) := (r 9 (r 34 (r 38 (c307 z) (c41 z)) (c73 z)) (c71 z))
lemma c392 : Ban A (11029476016160,549755814928) := (r 6 (c46 z) (r 7 (c64 z) (r 32 (c1 z) (r 40 (r 3 (r 37 (r 8 (c66 z) (r 42 (r 38 (c42 z) (r 0 (r 34 (c10 z) (r 9 (r 48 (c80 z) (c288 z)) (c69 z))) (c3 z))) (c391 z))) (c35 z)) (c31 z)) (c387 z)))))
lemma c393 : Ban A (288230419109775392,549755814912) := (r 43 (r 4 (c390 z) (r 37 (r 1 (c18 z) (r 41 (c392 z) (r 6 (r 40 (c56 z) (r 0 (r 38 (c4 z) (r 7 (c52 z) (r 8 (r 34 (r 42 (c72 z) (c41 z)) (c13 z)) (c61 z)))) (c9 z))) (c51 z)))) (c35 z))) (c386 z))
lemma c394 : Ban A (0,549755813936) := (r 3 (r 6 (r 37 (r 38 (r 41 (r 42 (c248 z) (c39 z)) (c49 z)) (c37 z)) (c35 z)) (c45 z)) (c31 z))
lemma c395 : Ban A (288234946005305360,1099511628800) := (r 1 (c18 z) (r 34 (r 9 (c74 z) (r 2 (c20 z) (r 3 (c28 z) (r 48 (c370 z) (c79 z))))) (c13 z)))
lemma c396 : Ban A (288234791386482697,137438954496) := (r 1 (c6 z) (r 2 (r 9 (c74 z) (r 48 (c356 z) (c79 z))) (c17 z)))
lemma c397 : Ban A (288245803682629712,549755814912) := (r 32 (c1 z) (r 38 (c40 z) (r 0 (r 40 (c56 z) (r 37 (c395 z) (r 3 (r 34 (c396 z) (r 1 (r 8 (c66 z) (r 9 (c273 z) (c69 z))) (c13 z))) (c33 z)))) (c3 z))))
lemma c398 : Ban A (288230419109775360,549755814912) := (r 5 (c393 z) (r 6 (r 41 (r 43 (r 4 (r 42 (c397 z) (r 38 (r 0 (c4 z) (r 40 (c56 z) (r 1 (r 2 (c14 z) (r 37 (c18 z) (r 8 (c66 z) (r 9 (r 48 (c80 z) (c331 z)) (c71 z))))) (c9 z)))) (c43 z))) (c394 z)) (c386 z)) (c49 z)) (c45 z)))
lemma c399 : Ban A (8813272891410,584115552256) := (r 0 (c6 z) (r 32 (c1 z) (r 38 (r 5 (c36 z) (r 40 (c12 z) (r 7 (r 41 (c64 z) (c49 z)) (c59 z)))) (c3 z))))
lemma c400 : Ban A (288239172253124624,5119601017856) := (r 1 (r 34 (c399 z) (r 8 (r 7 (c62 z) (r 41 (c66 z) (r 2 (r 3 (r 48 (c356 z) (c255 z)) (c33 z)) (c21 z)))) (c73 z))) (c19 z))
lemma c401 : Ban A (8796093022208,4415226381312) := (r 8 (r 7 (c62 z) (r 41 (c66 z) (r 9 (r 48 (c80 z) (c255 z)) (c75 z)))) (c73 z))
lemma c402 : Ban A (154618822660,2748779069698) := (r 6 (r 7 (r 0 (c250 z) (r 40 (c54 z) (c9 z))) (c61 z)) (c51 z))
lemma c403 : Ban A (8933531975696,286457138775040) := (r 34 (r 1 (c399 z) (r 9 (r 8 (c68 z) (r 2 (r 41 (r 5 (c372 z) (r 0 (r 7 (c64 z) (r 40 (c10 z) (c59 z))) (c314 z))) (c402 z)) (c15 z))) (c79 z))) (c401 z))
lemma c404 : Ban A (288239172253124624,4982162064384) := (r 37 (r 48 (r 9 (c80 z) (r 8 (r 5 (c388 z) (r 41 (c66 z) (c49 z))) (c71 z))) (c403 z)) (c400 z))
lemma c405 : Ban A (288239172253124624,584115553280) := (r 32 (c1 z) (r 42 (r 38 (c40 z) (r 0 (r 5 (c38 z) (r 41 (r 7 (c64 z) (r 40 (r 1 (c8 z) (r 2 (r 6 (r 8 (c66 z) (r 34 (c10 z) (r 9 (r 37 (c281 z) (c19 z)) (c69 z)))) (c45 z)) (c15 z))) (c59 z))) (c49 z))) (c3 z))) (c404 z)))
lemma c406 : Ban A (10995116277792,34359738368) := (r 6 (c46 z) (r 7 (c64 z) (c53 z)))
lemma c407 : Ban A (288235873718241576,34359739392) := (r 32 (c1 z) (r 38 (c42 z) (r 0 (r 1 (c8 z) (r 9 (c70 z) (r 48 (r 2 (c356 z) (c15 z)) (c79 z)))) (c3 z))))
lemma c408 : Ban A (288239172253124648,34359739520) := (r 40 (r 41 (c406 z) (r 8 (r 42 (c407 z) (r 34 (r 1 (c12 z) (r 6 (r 39 (c44 z) (r 4 (c405 z) (r 2 (r 36 (c22 z) (r 55 (c24 z) (c247 z))) (c15 z)))) (c53 z))) (c401 z))) (c61 z))) (c59 z))
lemma c409 : Ban A (8933531975880,4398046511120) := (r 8 (c62 z) (r 9 (r 34 (r 38 (c279 z) (c41 z)) (c73 z)) (c71 z)))
lemma c410 : Ban A (154618822849,34359738368) := (r 1 (c6 z) (r 2 (c250 z) (c15 z)))
lemma c411 : Ban A (288230384750036992,549755814912) := (r 35 (c398 z) (r 43 (r 4 (c405 z) (r 32 (c1 z) (r 5 (r 37 (r 3 (r 7 (r 41 (c406 z) (r 6 (r 42 (r 38 (c42 z) (r 0 (r 34 (c410 z) (r 40 (c54 z) (r 8 (c62 z) (r 9 (r 48 (c80 z) (c316 z)) (c69 z))))) (c3 z))) (c409 z)) (c51 z))) (c408 z)) (c31 z)) (c35 z)) (c394 z)))) (c386 z)))
lemma c412 : Ban A (13743895347744,34359738368) := (r 32 (c1 z) (r 38 (c42 z) (r 0 (r 6 (c44 z) (r 40 (r 1 (c8 z) (r 2 (r 37 (c305 z) (c19 z)) (c15 z))) (c57 z))) (c3 z))))
lemma c413 : Ban A (13743895347360,17179869184) := (r 32 (c1 z) (r 38 (c42 z) (r 0 (r 8 (c62 z) (r 9 (r 35 (r 1 (c283 z) (r 40 (c58 z) (c13 z))) (c412 z)) (c69 z))) (c3 z))))
lemma c414 : Ban A (13743895347232,17179869184) := (r 7 (c413 z) (r 41 (c48 z) (r 8 (r 6 (c44 z) (r 35 (r 40 (c252 z) (c55 z)) (c53 z))) (c61 z))))
lemma c415 : Ban A (549755813888,281767034488032) := (r 41 (r 3 (c385 z) (r 4 (r 37 (c34 z) (c310 z)) (c37 z))) (c47 z))
lemma c416 : Ban A (9388798509056,17179870400) := (r 42 (r 5 (c414 z) (r 41 (r 8 (c66 z) (r 9 (r 48 (c80 z) (r 38 (r 0 (c4 z) (r 1 (r 2 (c14 z) (r 37 (c18 z) (c251 z))) (c7 z))) (c415 z))) (c69 z))) (c47 z))) (c401 z))
lemma c417 : Ban A (288230419109775360,17179870336) := (r 39 (r 43 (r 6 (r 40 (c56 z) (r 1 (r 2 (c14 z) (r 41 (c50 z) (r 8 (r 42 (r 9 (c70 z) (r 48 (r 3 (r 4 (c30 z) (r 5 (c414 z) (r 0 (r 38 (c4 z) (c37 z)) (c11 z)))) (c370 z)) (c79 z))) (c401 z)) (c61 z)))) (c13 z))) (c416 z)) (c386 z)) (c398 z))
lemma c418 : Ban A (288230419109775360,17179870208) := (r 43 (r 39 (r 42 (r 5 (c414 z) (r 7 (r 6 (c52 z) (r 41 (c64 z) (c47 z))) (c417 z))) (c401 z)) (c398 z)) (c386 z))
lemma c419 : Ban A (9354438770816,51539608576) := (r 8 (c62 z) (r 9 (r 42 (r 5 (c412 z) (r 41 (c64 z) (r 6 (r 40 (c54 z) (r 0 (r 38 (c4 z) (r 4 (r 3 (c30 z) (r 37 (c34 z) (r 48 (c80 z) (c333 z)))) (c37 z))) (c11 z))) (c47 z)))) (c73 z)) (c69 z)))
lemma c420 : Ban A (288230384750036992,17179870208) := (r 35 (c418 z) (r 39 (r 43 (r 7 (c419 z) (r 40 (r 42 (r 6 (r 41 (c50 z) (r 8 (r 9 (c70 z) (r 48 (r 3 (c381 z) (r 37 (r 4 (c34 z) (r 5 (c414 z) (r 38 (r 0 (c4 z) (r 1 (r 2 (c16 z) (c370 z)) (c7 z))) (c37 z)))) (c382 z))) (c79 z))) (c61 z))) (c53 z)) (c401 z)) (c59 z))) (c386 z)) (c411 z)))
lemma c421 : Ban A (17179869184,171798691968) := (r 1 (r 40 (c12 z) (c59 z)) (c19 z))
lemma c422 : Ban A (288230384750037056,1184) := (r 39 (r 41 (c50 z) (r 8 (r 34 (r 42 (c72 z) (r 38 (r 0 (c4 z) (r 4 (r 3 (c30 z) (r 9 (c68 z) (r 48 (r 2 (r 37 (c34 z) (r 35 (r 1 (c14 z) (r 40 (c56 z) (c9 z))) (c421 z))) (c370 z)) (c79 z)))) (c39 z))) (c43 z))) (c420 z)) (c61 z))) (c411 z))
lemma c423 : Ban A (10496900071440,256) := (r 0 (c10 z) (r 32 (c1 z) (r 38 (r 42 (c40 z) (r 9 (c285 z) (c71 z))) (c3 z))))
lemma c424 : Ban A (288511851136813056,137438953490) := (r 2 (r 3 (c356 z) (c29 z)) (c17 z))
lemma c425 : Ban A (288230384750036992,1184) := (r 6 (c422 z) (r 35 (r 34 (r 41 (r 43 (r 8 (c66 z) (r 40 (r 39 (r 4 (c423 z) (r 42 (r 9 (c74 z) (r 48 (r 1 (c12 z) (r 37 (r 2 (c20 z) (r 3 (c32 z) (c370 z))) (c424 z))) (c79 z))) (c39 z))) (c411 z)) (c55 z))) (c386 z)) (c47 z)) (c420 z)) (c53 z)))
lemma c426 : Ban A (288230384750036992,1072) := (r 38 (r 0 (c4 z) (r 7 (r 43 (r 41 (c64 z) (r 6 (r 40 (c54 z) (r 1 (r 39 (r 35 (c52 z) (r 34 (r 42 (r 9 (c74 z) (r 48 (r 3 (c381 z) (r 2 (r 37 (c16 z) (c29 z)) (c370 z))) (c79 z))) (c39 z)) (c420 z))) (c394 z)) (c9 z))) (c47 z))) (c386 z)) (c425 z))) (c37 z))
lemma c427 : Ban A (288230384750036992,1056) := (r 4 (r 7 (r 43 (r 41 (c64 z) (r 6 (r 8 (c62 z) (r 35 (c52 z) (r 39 (r 37 (c34 z) (r 1 (r 34 (r 0 (c6 z) (r 32 (c1 z) (r 38 (r 42 (c40 z) (r 9 (c271 z) (c71 z))) (c3 z)))) (c420 z)) (c19 z))) (c411 z)))) (c47 z))) (c386 z)) (c425 z)) (c426 z))
lemma c428 : Ban A (549755813936,0) := (r 3 (c30 z) (r 6 (c44 z) (r 37 (c34 z) (r 38 (c36 z) (r 41 (c48 z) (r 42 (c38 z) (c249 z)))))))
lemma c429 : Ban A (17179869184,171798691904) := (r 1 (r 40 (c12 z) (c57 z)) (c19 z))
lemma c430 : Ban A (8813272891426,2336462210112) := (r 0 (c6 z) (r 40 (c12 z) (r 35 (r 2 (c14 z) (r 32 (c1 z) (r 38 (r 42 (c42 z) (r 7 (r 8 (c62 z) (r 9 (r 48 (c80 z) (c312 z)) (c71 z))) (c55 z))) (c3 z)))) (c57 z))))
lemma c431 : Ban A (288230384750036992,137438954496) := (r 5 (r 39 (r 41 (c48 z) (r 43 (r 6 (c44 z) (r 34 (r 1 (c430 z) (r 2 (r 4 (c428 z) (r 3 (r 48 (c356 z) (r 9 (r 8 (c68 z) (r 7 (r 35 (r 42 (c74 z) (r 38 (r 0 (c4 z) (r 40 (c58 z) (c9 z))) (c41 z))) (c429 z)) (c61 z))) (c79 z))) (c29 z))) (c17 z))) (c420 z))) (c386 z))) (c411 z)) (c427 z))
lemma c432 : Ban A (288230419109775360,1024) := (r 37 (r 2 (c20 z) (r 39 (r 3 (c32 z) (r 48 (c370 z) (r 9 (r 34 (r 8 (c68 z) (r 5 (r 41 (c48 z) (r 7 (r 36 (r 4 (c428 z) (r 42 (c74 z) (r 38 (r 43 (r 55 (r 0 (c341 z) (r 1 (c18 z) (r 40 (c58 z) (c9 z)))) (c25 z)) (c386 z)) (c41 z)))) (c23 z)) (c61 z))) (c427 z))) (c418 z)) (c79 z)))) (c398 z))) (c431 z))
lemma c433 : Ban A (288247968346146816,67108864) := (r 60 (c90 z) (r 33 (r 10 (c84 z) (r 34 (r 5 (r 39 (r 6 (c44 z) (r 35 (c432 z) (r 40 (r 0 (c10 z) (r 1 (c12 z) (r 41 (c48 z) (r 32 (c1 z) (r 38 (r 42 (c42 z) (r 7 (r 43 (r 8 (c62 z) (r 9 (r 48 (c80 z) (c290 z)) (c71 z))) (c386 z)) (c53 z))) (c3 z)))))) (c57 z)))) (c411 z)) (c427 z)) (c420 z))) (c207 z)))
lemma c434 : Ban A (17179870720,2199023255552) := (r 8 (c68 z) (r 43 (c76 z) (c67 z)))
lemma c435 : Ban A (1099511627776,15427522527747) := (r 6 (r 7 (c54 z) (c65 z)) (c274 z))
lemma c436 : Ban A (12,281474980907008) := (r 56 (c0 z) (r 12 (r 36 (c22 z) (r 14 (r 15 (r 55 (c24 z) (r 21 (r 45 (r 53 (c339 z) (c173 z)) (c94 z)) (c170 z))) (c119 z)) (c117 z))) (c93 z)))
lemma c437 : Ban A (274877907040,8) := (r 4 (c36 z) (r 39 (c44 z) (c31 z)))
lemma c438 : Ban A (1116691497984,6631433701378) := (r 0 (c10 z) (r 9 (c434 z) (r 43 (r 48 (c82 z) (r 2 (r 3 (c436 z) (r 32 (c1 z) (r 38 (r 8 (r 7 (c62 z) (r 6 (r 5 (c437 z) (r 4 (r 37 (r 39 (c34 z) (c49 z)) (c19 z)) (c39 z))) (c53 z))) (c71 z)) (c3 z)))) (c15 z))) (c435 z))))
lemma c439 : Ban A (2199023255552,4432406249987) := (r 8 (r 7 (c60 z) (r 6 (r 5 (c46 z) (r 39 (c50 z) (r 43 (c66 z) (c284 z)))) (c53 z))) (c71 z))
lemma c440 : Ban A (1116825714688,4432410445826) := (r 37 (r 0 (c10 z) (r 32 (c1 z) (r 33 (r 60 (c208 z) (r 10 (r 41 (r 9 (r 43 (c76 z) (r 2 (r 4 (c373 z) (r 5 (r 48 (c78 z) (r 3 (c436 z) (r 39 (c48 z) (c31 z)))) (c39 z))) (c15 z))) (c439 z)) (c438 z)) (c87 z))) (c2 z)))) (c19 z))
lemma c441 : Ban A (17179869184,1133871366146) := (r 0 (r 2 (r 6 (r 7 (r 37 (c250 z) (c19 z)) (c59 z)) (c57 z)) (c15 z)) (c9 z))
lemma c442 : Ban A (1649267441728,256) := (r 7 (c54 z) (r 41 (c50 z) (c61 z)))
lemma c443 : Ban A (17314086912,34363934722) := (r 40 (r 42 (r 8 (c72 z) (r 0 (c10 z) (r 32 (c1 z) (r 38 (r 4 (c40 z) (r 5 (c42 z) (r 39 (r 6 (c442 z) (r 7 (r 9 (c74 z) (r 41 (r 43 (c64 z) (r 10 (r 48 (c254 z) (c81 z)) (c77 z))) (c47 z))) (c53 z))) (c394 z)))) (c3 z))))) (c440 z)) (c441 z))
lemma c444 : Ban A (841813591232,8796093022208) := (r 41 (c50 z) (r 8 (r 9 (c68 z) (r 48 (r 4 (c287 z) (r 5 (c44 z) (r 42 (c72 z) (c39 z)))) (c81 z))) (c67 z)))
lemma c445 : Ban A (2,281474980907032) := (r 56 (c0 z) (r 2 (r 37 (c16 z) (c29 z)) (c354 z)))
lemma c446 : Ban A (566935684098,34363934720) := (r 0 (c6 z) (r 32 (c1 z) (r 38 (r 40 (c12 z) (r 7 (r 6 (r 43 (r 8 (c62 z) (r 41 (c50 z) (r 9 (c434 z) (r 42 (r 4 (c40 z) (r 48 (c82 z) (r 3 (r 2 (c436 z) (r 37 (c32 z) (c21 z))) (c445 z)))) (c71 z))))) (c444 z)) (c57 z)) (c59 z))) (c3 z))))
lemma c447 : Ban A (9070970929280,549755814400) := (r 8 (c62 z) (r 42 (r 5 (c42 z) (r 41 (c64 z) (c49 z))) (c71 z)))
lemma c448 : Ban A (281767034488032,549755813888) := (r 3 (r 4 (c36 z) (r 37 (c309 z) (c35 z))) (c437 z))
lemma c449 : Ban A (292057777152,1683627180544) := (r 7 (r 43 (c447 z) (r 48 (r 6 (r 5 (c448 z) (r 41 (r 8 (c60 z) (c253 z)) (c49 z))) (c57 z)) (c81 z))) (c59 z))
lemma c450 : Ban A (17314086912,34363934720) := (r 1 (r 0 (c6 z) (r 32 (c1 z) (r 33 (r 60 (c208 z) (r 10 (r 39 (c446 z) (r 40 (c12 z) (r 38 (r 9 (r 8 (c68 z) (r 43 (c76 z) (r 5 (r 6 (r 41 (c46 z) (c434 z)) (c57 z)) (c253 z)))) (c449 z)) (c3 z)))) (c87 z))) (c2 z)))) (c443 z))
lemma c451 : Ban A (24,281509340645376) := (r 2 (c436 z) (r 37 (c28 z) (c21 z)))
lemma c452 : Ban A (17867063952912,584186857472) := (r 48 (c78 z) (r 3 (c451 z) (r 37 (r 60 (c88 z) (r 33 (r 42 (c40 z) (r 5 (c36 z) (r 41 (r 43 (c76 z) (r 56 (c0 z) (r 2 (c373 z) (c354 z)))) (c49 z)))) (c207 z))) (c33 z))))
lemma c453 : Ban A (134217728,4197376) := (r 32 (c1 z) (r 60 (r 33 (c208 z) (r 56 (c0 z) (c352 z))) (c87 z)))
lemma c454 : Ban A (281612415665168,601295421440) := (r 32 (c1 z) (r 9 (c78 z) (r 42 (r 38 (c40 z) (r 0 (r 8 (r 5 (c38 z) (r 41 (r 7 (c60 z) (r 40 (r 1 (c8 z) (r 6 (r 2 (c311 z) (c15 z)) (c45 z))) (c59 z))) (c49 z))) (c69 z)) (c3 z))) (c75 z))))
lemma c455 : Ban A (16,282041912394240) := (r 8 (r 42 (r 5 (c38 z) (r 41 (r 43 (c66 z) (c81 z)) (c49 z))) (c75 z)) (c69 z))
lemma c456 : Ban A (1099511627776,11544872091648) := (r 6 (r 7 (c54 z) (c65 z)) (c51 z))
lemma c457 : Ban A (8724152320,584119748616) := (r 4 (r 37 (r 10 (r 34 (c450 z) (r 48 (c454 z) (r 9 (r 56 (c0 z) (r 2 (r 1 (c16 z) (r 40 (r 43 (c76 z) (r 41 (r 42 (r 5 (c38 z) (r 6 (r 7 (c54 z) (r 8 (c70 z) (c63 z))) (c45 z))) (c373 z)) (c456 z))) (c13 z))) (c354 z))) (c455 z)))) (c453 z)) (c33 z)) (c31 z))
lemma c458 : Ban A (34359738384,566935683586) := (r 42 (r 5 (c38 z) (r 40 (r 6 (c56 z) (c45 z)) (c13 z))) (c75 z))
lemma c459 : Ban A (288089226347520,0) := (r 7 (c254 z) (r 8 (c72 z) (r 43 (c82 z) (c63 z))))
lemma c460 : Ban A (17179869200,549755814080) := (r 40 (r 0 (c10 z) (r 32 (c1 z) (r 5 (r 38 (c36 z) (c3 z)) (c45 z)))) (c55 z))
lemma c461 : Ban A (283716949640208,549755813890) := (r 9 (c78 z) (r 34 (r 42 (c459 z) (r 8 (r 7 (c60 z) (r 6 (r 40 (c56 z) (r 0 (r 5 (c46 z) (r 38 (c4 z) (c43 z))) (c9 z))) (c460 z))) (c71 z))) (c458 z)))
lemma c462 : Ban A (8724152320,549760010248) := (r 10 (r 35 (r 37 (r 1 (c18 z) (r 4 (r 2 (c20 z) (r 56 (c0 z) (r 48 (r 41 (c461 z) (r 6 (r 7 (c52 z) (r 43 (c82 z) (c65 z))) (c51 z))) (c354 z)))) (c31 z))) (c33 z)) (c457 z)) (c453 z))
lemma c463 : Ban A (128,1563368096264) := (r 8 (r 43 (c62 z) (c308 z)) (c69 z))
lemma c464 : Ban A (8724152464,2199027451912) := (r 39 (r 5 (c428 z) (r 6 (r 35 (c52 z) (r 34 (c450 z) (r 37 (c34 z) (r 40 (c54 z) (r 0 (r 38 (c4 z) (r 9 (r 42 (r 8 (c70 z) (r 10 (r 43 (c76 z) (c67 z)) (c453 z))) (c43 z)) (c463 z))) (c11 z)))))) (c47 z))) (c462 z))
lemma c465 : Ban A (8589936128,2216207321112) := (r 48 (c78 z) (r 1 (c445 z) (r 0 (r 38 (c4 z) (r 43 (c76 z) (r 8 (r 42 (c70 z) (c41 z)) (c67 z)))) (c7 z))))
lemma c466 : Ban A (4681514352768,2216203124736) := (r 5 (c42 z) (r 6 (r 0 (c4 z) (r 40 (c54 z) (c11 z))) (c47 z)))
lemma c467 : Ban A (1099511627905,4) := (r 1 (c8 z) (r 35 (c58 z) (c15 z)))
lemma c468 : Ban A (558345749632,2216207321112) := (r 9 (c465 z) (r 42 (r 38 (c466 z) (r 5 (r 6 (c44 z) (r 32 (c1 z) (r 0 (r 37 (r 8 (r 43 (c62 z) (r 48 (r 2 (c330 z) (r 40 (c467 z) (r 1 (r 35 (c18 z) (c57 z)) (c13 z)))) (c81 z))) (c69 z)) (c29 z)) (c3 z)))) (c37 z))) (c75 z)))
lemma c469 : Ban A (8724152448,2199027451912) := (r 10 (r 4 (c464 z) (r 39 (r 34 (r 35 (r 37 (r 2 (c20 z) (r 56 (c0 z) (r 48 (r 43 (c82 z) (r 8 (r 1 (c18 z) (r 40 (c58 z) (r 0 (r 38 (c4 z) (r 42 (c72 z) (c41 z))) (c9 z)))) (c67 z))) (c354 z)))) (c29 z)) (c450 z)) (c468 z)) (c462 z))) (c453 z))
lemma c470 : Ban A (6614249636992,0) := (r 9 (c74 z) (r 43 (c64 z) (r 48 (c254 z) (c81 z))))
lemma c471 : Ban A (42949673984,5497562335528) := (r 38 (r 0 (c4 z) (r 1 (r 9 (r 48 (c78 z) (r 56 (c0 z) (r 2 (c14 z) (c354 z)))) (c71 z)) (c9 z))) (c43 z))
lemma c472 : Ban A (2207613191296,1099515824232) := (r 35 (r 8 (c60 z) (r 42 (r 34 (c470 z) (r 1 (r 37 (c18 z) (r 4 (r 2 (c14 z) (r 36 (r 39 (r 55 (c246 z) (c25 z)) (c45 z)) (c23 z))) (c29 z))) (c13 z))) (c471 z))) (c57 z))
lemma c473 : Ban A (8724152448,4196360) := (r 10 (r 41 (r 39 (r 5 (c48 z) (r 6 (c50 z) (r 40 (r 8 (c60 z) (r 35 (c58 z) (r 34 (c450 z) (r 42 (r 37 (r 4 (c34 z) (r 38 (r 0 (c4 z) (r 9 (r 48 (c78 z) (r 56 (c0 z) (r 2 (r 1 (c16 z) (c7 z)) (c354 z)))) (c69 z))) (c37 z))) (c382 z)) (c73 z))))) (c472 z)))) (c462 z)) (c469 z)) (c453 z))
lemma c474 : Ban A (5506282291200,34363934728) := (r 37 (r 39 (r 4 (c34 z) (r 10 (r 7 (c473 z) (r 6 (r 41 (c50 z) (r 43 (r 48 (c82 z) (r 1 (c445 z) (r 34 (c450 z) (r 0 (r 5 (c44 z) (r 38 (c4 z) (c37 z))) (c7 z))))) (c65 z))) (c53 z))) (c453 z))) (c457 z)) (c382 z))
lemma c475 : Ban A (549755813920,128) := (r 41 (c48 z) (r 8 (r 6 (c44 z) (r 35 (r 40 (r 43 (c252 z) (c65 z)) (c55 z)) (c53 z))) (c61 z)))
lemma c476 : Ban A (10995116278784,17179869184) := (r 8 (c66 z) (r 9 (c76 z) (c69 z)))
lemma c477 : Ban A (4398046511104,8950711845064) := (r 8 (r 9 (c70 z) (r 4 (r 38 (c40 z) (c280 z)) (c29 z))) (c63 z))
lemma c478 : Ban A (4990751998976,17179869384) := (r 5 (c475 z) (r 41 (r 43 (c476 z) (r 37 (r 4 (c34 z) (r 38 (r 0 (c4 z) (r 1 (c18 z) (c7 z))) (c37 z))) (c477 z))) (c47 z)))
lemma c479 : Ban A (5506282291200,4196360) := (r 35 (r 39 (r 6 (c56 z) (r 7 (c473 z) (r 10 (r 34 (r 0 (c10 z) (r 32 (c1 z) (r 38 (r 4 (c40 z) (r 8 (c72 z) (r 43 (r 48 (c82 z) (r 56 (c0 z) (r 2 (r 37 (c20 z) (c29 z)) (c354 z)))) (c63 z)))) (c3 z)))) (c478 z)) (c453 z)))) (c462 z)) (c474 z))
lemma c480 : Ban A (4406770663424,4196360) := (r 7 (c473 z) (r 40 (c479 z) (r 6 (r 39 (r 41 (c50 z) (r 8 (r 34 (c72 z) (r 1 (r 10 (r 43 (r 48 (c82 z) (r 56 (c0 z) (r 2 (r 35 (c14 z) (c59 z)) (c354 z)))) (c65 z)) (c453 z)) (c13 z))) (c61 z))) (c462 z)) (c55 z))))
lemma c481 : Ban A (8804817174528,4196360) := (r 10 (r 48 (c82 z) (r 56 (c0 z) (r 2 (r 9 (c76 z) (r 42 (c480 z) (r 34 (r 35 (r 37 (c20 z) (r 4 (r 39 (r 5 (c428 z) (r 8 (r 41 (c66 z) (r 6 (r 38 (r 0 (c4 z) (r 1 (c14 z) (r 40 (c56 z) (c9 z)))) (c366 z)) (c47 z))) (c71 z))) (c462 z)) (c29 z))) (c450 z)) (c75 z)))) (c354 z)))) (c453 z))
lemma c482 : Ban A (1975684957456,8796093022208) := (r 9 (c68 z) (r 48 (c315 z) (c81 z)))
lemma c483 : Ban A (8724152320,4196360) := (r 7 (c473 z) (r 43 (c481 z) (r 41 (r 42 (c480 z) (r 4 (r 39 (r 5 (c428 z) (r 38 (r 0 (c4 z) (r 10 (r 6 (c50 z) (r 35 (r 40 (r 8 (r 34 (c482 z) (r 1 (r 2 (c14 z) (r 36 (r 55 (c246 z) (c25 z)) (c23 z))) (c7 z))) (c63 z)) (c55 z)) (c53 z))) (c453 z))) (c43 z))) (c462 z)) (c371 z))) (c65 z))))
lemma c484 : Ban A (17867063952400,9363100010496) := (r 5 (c36 z) (r 60 (c88 z) (r 33 (r 42 (c40 z) (r 9 (r 35 (c376 z) (c452 z)) (c75 z))) (c207 z))))
lemma c485 : Ban A (1049,51543803904) := (r 37 (c28 z) (r 1 (r 40 (c8 z) (r 7 (r 48 (r 9 (c78 z) (r 8 (r 42 (r 5 (c38 z) (r 39 (c30 z) (r 41 (c60 z) (c49 z)))) (c75 z)) (c69 z))) (c451 z)) (c59 z))) (c19 z)))
lemma c486 : Ban A (4432406250513,9363028705280) := (r 5 (c38 z) (r 6 (r 7 (c52 z) (r 8 (r 9 (c70 z) (r 41 (r 48 (r 1 (c289 z) (c458 z)) (c81 z)) (c49 z))) (c63 z))) (c45 z)))
lemma c487 : Ban A (17592186045464,8813344196608) := (r 39 (c30 z) (r 32 (c1 z) (r 38 (c484 z) (r 0 (r 35 (r 42 (c486 z) (r 60 (c88 z) (r 33 (r 9 (r 48 (c78 z) (r 2 (c436 z) (r 41 (c377 z) (r 6 (r 7 (c52 z) (c65 z)) (c51 z))))) (c75 z)) (c207 z)))) (c485 z)) (c3 z)))))
lemma c488 : Ban A (42949673984,11012296146960) := (r 7 (r 40 (c58 z) (r 0 (r 1 (r 6 (c52 z) (r 5 (r 37 (c18 z) (r 39 (r 38 (c4 z) (r 42 (r 8 (r 9 (c70 z) (r 48 (c313 z) (c81 z))) (c67 z)) (c41 z))) (c35 z))) (c47 z))) (c13 z)) (c11 z))) (c65 z))
lemma c489 : Ban A (2791728742408,17179869184) := (r 38 (r 0 (c4 z) (r 1 (r 2 (c14 z) (r 6 (c50 z) (r 40 (r 7 (c58 z) (r 37 (c32 z) (c251 z))) (c11 z)))) (c7 z))) (c385 z))
lemma c490 : Ban A (42949673992,8813272891408) := (r 41 (r 39 (c489 z) (r 5 (r 6 (c46 z) (r 37 (r 1 (c18 z) (r 40 (r 7 (c58 z) (r 8 (r 0 (r 38 (c4 z) (r 42 (r 9 (c70 z) (c272 z)) (c41 z))) (c7 z)) (c63 z))) (c13 z))) (c35 z))) (c394 z))) (c488 z))
lemma c491 : Ban A (2199023256617,51543803904) := (r 6 (c46 z) (r 40 (r 7 (r 8 (c60 z) (r 9 (r 48 (c78 z) (r 2 (c436 z) (c467 z))) (c69 z))) (c53 z)) (c57 z)))
lemma c492 : Ban A (9,2233382993984) := (r 40 (r 1 (c8 z) (r 37 (r 39 (c32 z) (c51 z)) (c19 z))) (c57 z))
lemma c493 : Ban A (1032,9122514733072) := (r 32 (c1 z) (r 0 (r 5 (r 41 (c491 z) (r 8 (r 42 (r 9 (c70 z) (r 6 (r 39 (c44 z) (r 40 (c456 z) (c286 z))) (c492 z))) (c41 z)) (c67 z))) (c37 z)) (c3 z)))
lemma c494 : Ban A (283467842568,11046660081664) := (r 7 (r 42 (c466 z) (r 9 (r 48 (c78 z) (r 2 (c436 z) (r 0 (c4 z) (r 40 (r 39 (r 37 (c32 z) (c21 z)) (c456 z)) (c11 z))))) (c75 z))) (c65 z))
lemma c495 : Ban A (2748779070472,51543803904) := (r 6 (c50 z) (r 7 (r 8 (c60 z) (r 9 (r 48 (c78 z) (r 2 (c436 z) (r 37 (c32 z) (c21 z)))) (c69 z))) (c53 z)))
lemma c496 : Ban A (17592186045448,8813344196608) := (r 4 (c487 z) (r 60 (c88 z) (r 33 (r 35 (c490 z) (r 38 (r 41 (r 39 (c495 z) (r 5 (r 6 (c46 z) (r 7 (r 8 (c60 z) (r 42 (c42 z) (c73 z))) (c53 z))) (c394 z))) (c494 z)) (c493 z))) (c207 z))))
lemma c497 : Ban A (2259152798856,8796097218560) := (r 8 (c60 z) (r 42 (c470 z) (r 9 (r 48 (c78 z) (r 2 (c436 z) (c378 z))) (c71 z))))
lemma c498 : Ban A (281526516319240,4947802325184) := (r 4 (c460 z) (r 37 (r 38 (r 40 (c332 z) (c55 z)) (c41 z)) (c35 z)))
lemma c499 : Ban A (2259152798728,9345853032448) := (r 7 (c497 z) (r 8 (r 9 (c68 z) (r 48 (r 42 (c72 z) (r 6 (r 5 (c46 z) (r 4 (r 1 (r 0 (c6 z) (r 2 (c14 z) (r 37 (c18 z) (c306 z)))) (c461 z)) (c394 z))) (c498 z))) (c81 z))) (c63 z)))
lemma c500 : Ban A (60129543176,9345853032448) := (r 41 (c499 z) (r 6 (r 7 (c52 z) (c65 z)) (c51 z)))
lemma c501 : Ban A (60129543304,8796097218560) := (r 39 (r 4 (c30 z) (r 41 (c497 z) (r 8 (r 42 (c72 z) (r 38 (r 0 (c4 z) (r 40 (c58 z) (r 1 (r 2 (c14 z) (r 6 (c52 z) (r 9 (c68 z) (r 37 (c32 z) (c282 z))))) (c9 z)))) (c41 z))) (c67 z)))) (c500 z))
lemma c502 : Ban A (17592320262144,8796164327424) := (r 10 (r 60 (c88 z) (r 33 (r 3 (r 34 (r 35 (r 39 (r 4 (c30 z) (r 7 (c501 z) (r 8 (r 42 (c72 z) (r 5 (r 41 (c48 z) (c65 z)) (c39 z))) (c63 z)))) (c500 z)) (c450 z)) (c496 z)) (c483 z)) (c207 z))) (c453 z))
lemma c503 : Ban A (2765958938632,132) := (r 6 (c50 z) (r 40 (r 1 (c12 z) (r 37 (c32 z) (c17 z))) (c55 z)))
lemma c504 : Ban A (4415226380288,549755814080) := (r 40 (r 0 (c10 z) (r 32 (c1 z) (r 5 (r 38 (c42 z) (c3 z)) (c45 z)))) (c55 z))
lemma c505 : Ban A (11012296146952,644) := (r 32 (c1 z) (r 8 (c66 z) (r 42 (r 39 (c503 z) (r 6 (r 5 (c46 z) (r 4 (r 38 (c40 z) (r 0 (r 1 (c6 z) (r 37 (c28 z) (c17 z))) (c3 z))) (c394 z))) (c504 z))) (c71 z))))
lemma c506 : Ban A (17179869240,4) := (r 32 (c1 z) (r 38 (c36 z) (r 0 (r 1 (c6 z) (r 37 (c28 z) (c17 z))) (c3 z))))
lemma c507 : Ban A (60129542152,7146825580548) := (r 5 (r 4 (c506 z) (r 38 (r 0 (c4 z) (r 6 (r 40 (c56 z) (r 1 (r 37 (c18 z) (c35 z)) (c9 z))) (c51 z))) (c41 z))) (c49 z))
lemma c508 : Ban A (8856222564360,644) := (r 41 (c505 z) (r 8 (r 42 (c72 z) (r 39 (r 4 (c30 z) (r 5 (r 6 (c44 z) (r 40 (c252 z) (c55 z))) (c39 z))) (c507 z))) (c61 z)))
lemma c509 : Ban A (8856222564360,516) := (r 32 (c1 z) (r 7 (r 6 (c52 z) (r 41 (c64 z) (r 5 (r 8 (c62 z) (r 42 (r 38 (c42 z) (r 0 (r 1 (c6 z) (r 39 (r 37 (c32 z) (c17 z)) (c51 z))) (c3 z))) (c71 z))) (c47 z)))) (c508 z)))
lemma c510 : Ban A (42949672960,2216203124784) := (r 38 (r 0 (c4 z) (r 6 (r 40 (c56 z) (c11 z)) (c47 z))) (c37 z))
lemma c511 : Ban A (13237089206272,2216203124752) := (r 5 (r 39 (c414 z) (r 6 (r 40 (c56 z) (r 1 (r 37 (c18 z) (c35 z)) (c13 z))) (c51 z))) (c510 z))
lemma c512 : Ban A (8839042696200,4) := (r 9 (c76 z) (r 34 (c509 z) (r 41 (c476 z) (r 42 (r 4 (r 5 (c38 z) (r 39 (c30 z) (c49 z))) (c511 z)) (c75 z)))))
lemma c513 : Ban A (0,64563604257983430656) := (r 32 (c1 z) (r 62 (r 28 (c360 z) (r 27 (r 61 (r 30 (r 24 (c362 z) (r 23 (r 58 (r 22 (c175 z) (r 25 (r 26 (c196 z) (r 57 (r 29 (c224 z) (r 44 (r 11 (c433 z) (r 10 (r 43 (r 9 (c76 z) (r 60 (c88 z) (r 33 (r 3 (r 48 (c82 z) (r 2 (c436 z) (r 35 (c512 z) (r 34 (c450 z) (r 8 (r 7 (c62 z) (r 37 (r 4 (c28 z) (r 39 (c32 z) (r 5 (r 42 (r 38 (c42 z) (r 0 (r 1 (r 40 (c8 z) (c59 z)) (c15 z)) (c3 z))) (c75 z)) (c394 z)))) (c21 z))) (c69 z)))))) (c481 z)) (c207 z)))) (c502 z)) (c453 z))) (c231 z))) (c185 z))) (c189 z))) (c191 z)) (c181 z))) (c363 z)) (c217 z)) (c213 z))) (c245 z)))
lemma c514 : Ban A (8796093022210,876173328400) := (r 32 (c1 z) (r 0 (r 40 (c8 z) (r 7 (r 8 (c62 z) (r 9 (r 10 (c76 z) (r 48 (c80 z) (c316 z))) (c69 z))) (c59 z))) (c3 z)))
lemma c515 : Ban A (8796093022208,4415226380288) := (r 9 (r 10 (c76 z) (c401 z)) (c75 z))
lemma c516 : Ban A (8796093022216,284275295388160) := (r 5 (r 42 (r 38 (c42 z) (r 4 (c455 z) (r 1 (c514 z) (r 2 (r 36 (c22 z) (r 55 (c24 z) (c247 z))) (c15 z))))) (c75 z)) (c49 z))
lemma c517 : Ban A (8796093023240,2250562863104) := (r 9 (c76 z) (r 8 (r 7 (c62 z) (r 48 (c82 z) (r 39 (r 37 (c32 z) (r 1 (r 2 (r 4 (c30 z) (r 42 (r 5 (c414 z) (r 38 (r 40 (c304 z) (c59 z)) (c37 z))) (c515 z))) (c21 z)) (c19 z))) (c516 z)))) (c69 z)))
lemma c518 : Ban A (13469017440526,34359738368) := (r 7 (c62 z) (r 40 (c304 z) (c59 z)))
lemma c519 : Ban A (8796093022216,2250562863152) := (r 38 (r 39 (r 37 (c32 z) (r 2 (r 1 (r 42 (r 8 (c518 z) (r 7 (r 10 (c517 z) (r 32 (c1 z) (r 36 (c22 z) (r 9 (r 48 (c80 z) (r 55 (c24 z) (r 33 (c419 z) (c348 z)))) (c69 z))))) (c61 z))) (c39 z)) (c19 z)) (c21 z))) (c49 z)) (c37 z))
lemma c520 : Ban A (8796093022216,2250562863120) := (r 5 (r 42 (r 38 (c42 z) (r 39 (c414 z) (r 1 (c514 z) (r 2 (r 36 (c22 z) (r 55 (c24 z) (c247 z))) (c15 z))))) (c515 z)) (c519 z))
lemma c521 : Ban A (8796093022216,2250562863104) := (r 4 (r 42 (r 5 (c38 z) (r 39 (c30 z) (c49 z))) (c515 z)) (c520 z))
lemma c522 : Ban A (4398046511104,11596411699200) := (r 5 (r 4 (c38 z) (r 8 (r 9 (c70 z) (r 38 (c42 z) (r 40 (c456 z) (c286 z)))) (c67 z))) (c49 z))
lemma c523 : Ban A (1152921504707510272,36893488147419103232) := (r 27 (c204 z) (r 61 (c196 z) (c215 z)))
lemma c524 : Ban A (0,39199348748885950464) := (r 28 (r 32 (c1 z) (r 62 (r 29 (c220 z) (r 30 (r 31 (r 59 (c234 z) (c201 z)) (c243 z)) (c227 z))) (c245 z))) (c217 z))
lemma c525 : Ban A (2305843009213693952,38046409660615884800) := (r 26 (r 25 (c196 z) (r 27 (r 28 (c210 z) (r 59 (c200 z) (c265 z))) (c209 z))) (c207 z))
lemma c526 : Ban A (2281701376,20896702280159461376) := (r 59 (r 30 (c234 z) (r 32 (c1 z) (r 26 (r 60 (c204 z) (c328 z)) (c197 z)))) (c199 z))
lemma c527 : Ban A (33554432,144115188084244480) := (r 24 (r 56 (c0 z) (r 58 (c186 z) (c177 z))) (c179 z))
lemma c528 : Ban A (9223372037089656832,18446744073709552640) := (r 59 (c194 z) (r 30 (r 60 (c204 z) (r 44 (c232 z) (c89 z))) (c239 z)))
lemma c529 : Ban A (2048,57646075238932283392) := (r 28 (r 32 (c1 z) (r 62 (r 29 (c220 z) (r 57 (c222 z) (r 27 (r 31 (r 25 (r 23 (r 63 (r 24 (c180 z) (r 58 (r 0 (r 38 (r 10 (c351 z) (r 26 (c528 z) (r 59 (r 44 (c299 z) (c524 z)) (c201 z)))) (c5 z)) (c2 z)) (c191 z))) (c360 z)) (c527 z)) (c526 z)) (c243 z)) (c215 z)))) (c245 z))) (c217 z))
lemma c530 : Ban A (0,39199348748818843648) := (r 26 (r 27 (r 60 (c204 z) (c91 z)) (c215 z)) (c524 z))
lemma c531 : Ban A (11529232638254514176,18446744073776660480) := (r 30 (c232 z) (r 59 (r 25 (c198 z) (r 29 (c230 z) (r 32 (c1 z) (r 24 (r 57 (c184 z) (r 27 (r 28 (c210 z) (c219 z)) (c300 z))) (c189 z))))) (c239 z)))
lemma c532 : Ban A (35184372088832,13721905116778496) := (r 50 (r 16 (c132 z) (r 17 (c134 z) (c294 z))) (c101 z))
lemma c533 : Ban A (54113564276842496,131072) := (r 50 (c102 z) (r 16 (r 49 (c126 z) (r 18 (r 51 (c296 z) (c141 z)) (c137 z))) (c131 z)))
lemma c534 : Ban A (36345456371957760,4644337115729920) := (r 14 (r 15 (c114 z) (r 13 (r 21 (c169 z) (r 53 (c172 z) (r 46 (r 54 (r 17 (r 16 (c128 z) (r 49 (c321 z) (c121 z))) (c533 z)) (c167 z)) (c532 z)))) (c109 z))) (c111 z))
lemma c535 : Ban A (54183933020995584,0) := (r 20 (c164 z) (r 53 (c172 z) (r 19 (r 51 (c262 z) (c159 z)) (c155 z))))
lemma c536 : Ban A (35184372219904,27021597766324224) := (r 50 (c134 z) (r 13 (r 47 (r 14 (c104 z) (r 16 (c128 z) (r 49 (r 18 (c136 z) (r 51 (c140 z) (c292 z))) (c127 z)))) (c167 z)) (c99 z)))
lemma c537 : Ban A (36486193860313088,4503599627567104) := (r 54 (c535 z) (r 15 (r 14 (c114 z) (r 13 (r 50 (r 46 (c102 z) (r 18 (r 19 (c319 z) (c151 z)) (c149 z))) (c131 z)) (c107 z))) (c123 z)))
lemma c538 : Ban A (36345456371957760,4503668346851328) := (r 47 (r 54 (c535 z) (r 21 (c169 z) (r 53 (c172 z) (r 17 (c536 z) (r 16 (r 50 (c132 z) (r 13 (r 14 (c104 z) (r 15 (r 49 (c120 z) (c317 z)) (c113 z))) (c99 z))) (c537 z)))))) (c534 z))
lemma c539 : Ban A (40708318510972928,68719480832) := (r 14 (c110 z) (r 15 (r 13 (c108 z) (r 46 (r 50 (c335 z) (c99 z)) (c97 z))) (c113 z)))
lemma c540 : Ban A (19175482788446208,0) := (r 17 (c134 z) (r 49 (c124 z) (r 18 (r 51 (c256 z) (c141 z)) (c137 z))))
lemma c541 : Ban A (22553182508941312,140806207852544) := (r 15 (r 50 (c540 z) (r 46 (r 18 (c148 z) (r 19 (c150 z) (c259 z))) (c101 z))) (c113 z))
lemma c542 : Ban A (281543696187400,8589935616) := (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (r 55 (c26 z) (c353 z)))))
lemma c543 : Ban A (18049582881572864,140806207848448) := (r 12 (c92 z) (r 52 (c541 z) (c111 z)))
lemma c544 : Ban A (18014398509484032,140806207848448) := (r 15 (r 16 (c122 z) (r 45 (c543 z) (r 56 (c0 z) (r 12 (r 13 (r 50 (c98 z) (c133 z)) (c105 z)) (c95 z))))) (c113 z))
lemma c545 : Ban A (1048576,633318697861120) := (r 19 (r 51 (c152 z) (c143 z)) (c145 z))
lemma c546 : Ban A (4503599628460032,9042383626829824) := (r 56 (c0 z) (r 12 (r 46 (c96 z) (r 50 (c98 z) (r 16 (r 49 (c120 z) (r 18 (r 19 (c146 z) (r 17 (r 51 (c138 z) (c157 z)) (c135 z))) (c545 z))) (c133 z)))) (c95 z)))
lemma c547 : Ban A (0,1266637395218432) := (r 46 (r 52 (r 18 (c148 z) (r 19 (c150 z) (c259 z))) (c111 z)) (c101 z))
lemma c548 : Ban A (1048576,70368744570880) := (r 19 (r 51 (c152 z) (c139 z)) (c145 z))
lemma c549 : Ban A (4196352,140806207848448) := (r 54 (c544 z) (r 20 (r 13 (r 21 (r 53 (c168 z) (r 52 (r 15 (r 45 (r 12 (c92 z) (r 50 (r 46 (c102 z) (r 17 (c134 z) (r 18 (r 19 (c146 z) (r 16 (c132 z) (r 49 (r 51 (c142 z) (c157 z)) (c127 z)))) (c548 z)))) (c547 z))) (c546 z)) (c113 z)) (c111 z))) (c167 z)) (c105 z)) (c165 z)))
lemma c550 : Ban A (140737489928192,36028797018963968) := (r 21 (c160 z) (r 53 (c154 z) (c171 z)))
lemma c551 : Ban A (1301821771778048,70368744177664) := (r 12 (c92 z) (r 13 (r 52 (c108 z) (r 19 (r 55 (c319 z) (r 20 (c550 z) (r 54 (c540 z) (r 21 (r 16 (c132 z) (r 49 (r 51 (c142 z) (r 53 (c168 z) (c159 z))) (c127 z))) (c163 z))))) (c151 z))) (c97 z)))
lemma c552 : Ban A (4489216,35184373661696) := (r 53 (r 21 (c168 z) (r 54 (r 16 (c122 z) (r 51 (r 17 (c138 z) (c129 z)) (c153 z))) (c163 z))) (c155 z))
lemma c553 : Ban A (1125899906940928,2251799813685248) := (r 17 (c130 z) (r 49 (c120 z) (c141 z)))
lemma c554 : Ban A (262144,18049582881636352) := (r 17 (r 49 (c136 z) (c127 z)) (c129 z))
lemma c555 : Ban A (1125899911301120,70437463670784) := (r 47 (r 15 (r 45 (c551 z) (r 56 (c0 z) (r 12 (r 13 (c98 z) (r 52 (r 19 (c146 z) (r 20 (r 54 (c164 z) (r 16 (r 17 (c130 z) (r 21 (c160 z) (r 49 (c120 z) (r 51 (r 53 (c158 z) (c293 z)) (c141 z))))) (c554 z))) (c552 z))) (c107 z))) (c95 z)))) (c113 z)) (c549 z))
lemma c556 : Ban A (1125899911301120,68719493120) := (r 46 (r 13 (c102 z) (r 52 (c148 z) (c107 z))) (c555 z))
lemma c557 : Ban A (2251799814998016,19703248371859456) := (r 17 (c138 z) (r 53 (c158 z) (r 12 (r 45 (c92 z) (c135 z)) (c317 z))))
lemma c558 : Ban A (140737492910080,11258999070523392) := (r 49 (c120 z) (r 17 (r 19 (r 55 (c295 z) (c171 z)) (c157 z)) (c141 z)))
lemma c559 : Ban A (70368744443904,16384) := (r 13 (c96 z) (r 52 (c148 z) (c107 z)))
lemma c560 : Ban A (140737493960704,1125899906859008) := (r 21 (c160 z) (r 49 (c120 z) (r 54 (c122 z) (r 51 (c557 z) (r 53 (r 19 (c154 z) (r 17 (r 45 (c128 z) (r 56 (c0 z) (r 12 (r 46 (c559 z) (r 13 (r 52 (c108 z) (c151 z)) (c103 z))) (c95 z)))) (c141 z))) (c558 z))))))
lemma c561 : Ban A (140737492912128,1125899906859008) := (r 20 (c560 z) (r 54 (c122 z) (r 21 (r 53 (c168 z) (r 51 (r 17 (c138 z) (r 19 (r 46 (c144 z) (r 49 (c120 z) (r 52 (c146 z) (c261 z)))) (c155 z))) (c159 z))) (c163 z))))
lemma c562 : Ban A (4458496,68719493120) := (r 50 (c556 z) (r 47 (r 15 (r 16 (c561 z) (r 45 (r 12 (c92 z) (r 46 (r 19 (c144 z) (r 17 (r 51 (c138 z) (r 20 (r 49 (c136 z) (r 54 (c164 z) (c127 z))) (c153 z))) (c131 z))) (c101 z))) (c133 z))) (c113 z)) (c549 z)))
lemma c563 : Ban A (4194304,20266198324215808) := (r 21 (r 53 (c168 z) (c159 z)) (c163 z))
lemma c564 : Ban A (9640517953519616,262144) := (r 19 (c154 z) (r 52 (c260 z) (c147 z)))
lemma c565 : Ban A (211106236727296,2251868533440512) := (r 17 (r 49 (r 15 (r 54 (c124 z) (r 20 (r 53 (c564 z) (r 19 (r 52 (c150 z) (r 13 (r 12 (c96 z) (r 21 (c160 z) (r 50 (c102 z) (c292 z)))) (c107 z))) (c157 z))) (c563 z))) (c113 z)) (c143 z)) (c139 z))
lemma c566 : Ban A (2392537307283456,65536) := (r 54 (c164 z) (r 15 (r 49 (r 17 (c140 z) (r 45 (r 18 (c142 z) (r 19 (c152 z) (r 46 (r 50 (r 52 (r 21 (c160 z) (r 53 (c158 z) (r 55 (c335 z) (c171 z)))) (c147 z)) (c131 z)) (c145 z)))) (c129 z))) (c127 z)) (c123 z)))
lemma c567 : Ban A (2744381027123200,9007267975348224) := (r 19 (r 52 (c150 z) (r 13 (r 50 (c102 z) (r 17 (r 49 (c140 z) (r 54 (r 21 (c166 z) (r 12 (c96 z) (r 45 (r 55 (c538 z) (c171 z)) (c133 z)))) (c127 z))) (c131 z))) (c107 z))) (c155 z))
lemma c568 : Ban A (18014398509514752,12288) := (r 56 (c0 z) (r 45 (r 50 (r 17 (c134 z) (r 49 (c124 z) (r 18 (r 51 (c256 z) (c141 z)) (c137 z)))) (c99 z)) (c95 z)))
lemma c569 : Ban A (351843725084672,68719558656) := (r 18 (c562 z) (r 47 (r 51 (r 20 (c566 z) (r 53 (r 21 (c168 z) (r 54 (r 15 (r 19 (c156 z) (r 52 (r 13 (c108 z) (r 12 (r 45 (c92 z) (r 50 (c100 z) (c133 z))) (c568 z))) (c147 z))) (c113 z)) (c163 z))) (c567 z))) (c565 z)) (c549 z)))
lemma c570 : Ban A (9007199259492352,262144) := (r 20 (c154 z) (r 51 (c156 z) (r 54 (r 49 (c124 z) (c143 z)) (c563 z))))
lemma c571 : Ban A (140737488355328,11329367812882432) := (r 20 (r 21 (c160 z) (r 54 (c164 z) (r 13 (r 52 (c108 z) (c149 z)) (c276 z)))) (c159 z))
lemma c572 : Ban A (281474980907008,68719558656) := (r 18 (c562 z) (r 46 (c569 z) (r 19 (r 47 (r 15 (r 53 (c570 z) (r 51 (r 52 (r 13 (c108 z) (r 12 (r 45 (c92 z) (r 17 (r 49 (c140 z) (r 54 (r 21 (c166 z) (r 55 (c262 z) (c171 z))) (c127 z))) (c129 z))) (c97 z))) (c149 z)) (c571 z))) (c113 z)) (c549 z)) (c145 z))))
lemma c573 : Ban A (140737492647936,9007199257100288) := (r 54 (c122 z) (r 20 (r 49 (c120 z) (r 51 (r 19 (c152 z) (r 17 (r 46 (r 55 (r 52 (c322 z) (c147 z)) (c171 z)) (c545 z)) (c137 z))) (c143 z))) (c163 z)))
lemma c574 : Ban A (70368744706048,16384) := (r 13 (c96 z) (r 52 (c150 z) (c107 z)))
lemma c575 : Ban A (140737488355328,1196268651282432) := (r 13 (r 52 (c108 z) (c149 z)) (c103 z))
lemma c576 : Ban A (140737492647936,9007199255527424) := (r 49 (c120 z) (r 17 (r 46 (r 52 (r 20 (r 21 (c160 z) (r 55 (c322 z) (c171 z))) (c155 z)) (c147 z)) (c145 z)) (c137 z)))
lemma c577 : Ban A (281474980907008,68719493120) := (r 18 (c562 z) (r 15 (r 16 (r 49 (c120 z) (r 51 (r 47 (r 17 (r 50 (c130 z) (r 46 (r 45 (c128 z) (r 56 (c0 z) (r 12 (r 13 (c96 z) (r 52 (r 19 (c150 z) (r 53 (r 20 (c158 z) (r 54 (c122 z) (r 21 (c168 z) (c163 z)))) (c576 z))) (c107 z))) (c95 z)))) (c575 z))) (c137 z)) (c549 z)) (c143 z))) (c572 z)) (c113 z)))
lemma c578 : Ban A (9077567998935040,2883584) := (r 52 (r 47 (c110 z) (r 20 (r 51 (c158 z) (r 17 (r 49 (c260 z) (c143 z)) (c139 z))) (c161 z))) (c147 z))
lemma c579 : Ban A (18577348463165440,1125899906842624) := (r 16 (c126 z) (r 17 (c136 z) (c131 z)))
lemma c580 : Ban A (9077567999180800,140737490485248) := (r 52 (c148 z) (r 13 (r 50 (c102 z) (r 54 (r 49 (c579 z) (r 16 (r 12 (c96 z) (r 56 (c0 z) (r 45 (r 17 (c128 z) (r 20 (r 51 (c158 z) (c141 z)) (c161 z))) (c95 z)))) (c121 z))) (c167 z))) (c109 z)))
lemma c581 : Ban A (2048,1125899906981888) := (r 12 (r 45 (c92 z) (c135 z)) (c99 z))
lemma c582 : Ban A (211106232797184,562949953986560) := (r 54 (r 20 (c164 z) (r 51 (r 17 (c138 z) (r 50 (r 12 (c100 z) (r 16 (r 45 (c132 z) (r 56 (c0 z) (c95 z))) (c121 z))) (c581 z))) (c153 z))) (c125 z))
lemma c583 : Ban A (9077567998937088,2654208) := (r 18 (r 47 (r 13 (c104 z) (r 49 (r 17 (c136 z) (r 50 (r 12 (c100 z) (r 51 (c142 z) (r 20 (r 54 (c164 z) (r 16 (r 45 (c132 z) (r 56 (c0 z) (c95 z))) (c123 z))) (c153 z)))) (c581 z))) (c582 z))) (c580 z)) (c578 z))
lemma c584 : Ban A (1196268651151360,0) := (r 12 (c100 z) (r 45 (c134 z) (r 56 (c0 z) (c95 z))))
lemma c585 : Ban A (9077567998937088,2129920) := (r 19 (r 20 (c154 z) (r 47 (r 13 (c104 z) (r 18 (c144 z) (r 51 (c156 z) (r 17 (r 50 (c584 z) (r 12 (r 49 (r 54 (r 16 (c126 z) (r 45 (c92 z) (c133 z))) (c163 z)) (c143 z)) (c99 z))) (c139 z))))) (c161 z))) (c583 z))
lemma c586 : Ban A (9007199254765568,70368746274816) := (r 52 (c106 z) (r 19 (r 20 (c154 z) (r 47 (c104 z) (c161 z))) (c151 z)))
lemma c587 : Ban A (1125899907235840,32768) := (r 16 (c130 z) (r 49 (c136 z) (c121 z)))
lemma c588 : Ban A (10133099161583616,246290606751744) := (r 20 (r 19 (c154 z) (r 18 (r 17 (c587 z) (r 16 (r 51 (c158 z) (r 49 (r 54 (c126 z) (c167 z)) (c141 z))) (c129 z))) (c145 z))) (c161 z))
lemma c589 : Ban A (9007199258953728,32768) := (r 21 (c168 z) (r 46 (c585 z) (r 13 (c586 z) (r 12 (r 45 (c92 z) (r 50 (r 47 (r 52 (c110 z) (r 18 (r 19 (c258 z) (c151 z)) (c149 z))) (c588 z)) (c103 z))) (c97 z)))))
lemma c590 : Ban A (1266637395214336,70368744177664) := (r 52 (c110 z) (r 18 (r 19 (r 12 (c258 z) (r 13 (c104 z) (c97 z))) (c151 z)) (c149 z)))
lemma c591 : Ban A (1548112376119296,9007199254740992) := (r 15 (c114 z) (r 46 (r 12 (c100 z) (r 56 (c0 z) (r 45 (r 16 (c132 z) (r 54 (r 21 (c166 z) (r 52 (c110 z) (r 17 (c584 z) (r 55 (c537 z) (c171 z))))) (c123 z))) (c95 z)))) (c590 z)))
lemma c592 : Ban A (1196268651020288,9147936743129088) := (r 13 (c102 z) (r 52 (r 19 (c150 z) (r 20 (r 12 (c100 z) (r 56 (c0 z) (r 45 (r 16 (c132 z) (r 17 (c584 z) (r 18 (c148 z) (r 21 (r 54 (c162 z) (c123 z)) (c275 z))))) (c95 z)))) (c155 z))) (c109 z)))
lemma c593 : Ban A (1125899906859008,9147936743133184) := (r 46 (c592 z) (r 13 (r 52 (c106 z) (r 18 (r 56 (c0 z) (r 45 (r 16 (c132 z) (r 49 (r 51 (c142 z) (r 20 (r 17 (c134 z) (r 21 (r 54 (c162 z) (c123 z)) (c294 z))) (c159 z))) (c121 z))) (c95 z))) (c149 z))) (c97 z)))
lemma c594 : Ban A (5629499538690048,9007199254773760) := (r 19 (c146 z) (r 51 (r 49 (c142 z) (r 54 (r 20 (r 21 (c162 z) (r 55 (c320 z) (c171 z))) (c155 z)) (c125 z))) (c157 z)))
lemma c595 : Ban A (1125899911057408,9218305489633280) := (r 20 (r 17 (r 49 (r 54 (r 55 (c334 z) (c171 z)) (c167 z)) (c545 z)) (c548 z)) (c161 z))
lemma c596 : Ban A (1125899909070848,9007199254773760) := (r 16 (c130 z) (r 49 (r 51 (c140 z) (r 20 (r 54 (c162 z) (c123 z)) (c159 z))) (c121 z)))
lemma c597 : Ban A (1407374887766016,0) := (r 15 (c114 z) (r 53 (c589 z) (r 47 (c591 z) (r 12 (r 46 (c592 z) (r 13 (c98 z) (r 52 (r 18 (c594 z) (r 21 (r 17 (c596 z) (r 45 (c92 z) (r 16 (r 49 (r 19 (r 51 (r 20 (c152 z) (r 54 (c126 z) (c165 z))) (c139 z)) (c145 z)) (c137 z)) (c129 z)))) (c595 z))) (c109 z)))) (c593 z)))))
lemma c598 : Ban A (70368744243200,9147936744275968) := (r 54 (r 49 (c126 z) (r 18 (r 19 (c144 z) (c155 z)) (c137 z))) (c165 z))
lemma c599 : Ban A (1048576,4503599627763712) := (r 19 (r 51 (c152 z) (c139 z)) (c147 z))
lemma c600 : Ban A (281474980923392,1125899906973696) := (r 15 (c114 z) (r 45 (r 12 (c92 z) (r 46 (r 16 (r 53 (c589 z) (r 13 (r 47 (c104 z) (r 20 (r 52 (c106 z) (r 18 (r 19 (c144 z) (r 51 (r 49 (c142 z) (r 55 (c534 z) (r 21 (r 54 (c162 z) (c125 z)) (c171 z)))) (c157 z))) (c599 z))) (c598 z))) (c581 z))) (c131 z)) (c101 z))) (c135 z)))
lemma c601 : Ban A (1441792,10133099161616384) := (r 49 (c136 z) (r 54 (r 21 (c162 z) (r 16 (r 45 (c128 z) (r 51 (c138 z) (r 19 (r 46 (c144 z) (r 47 (c164 z) (r 52 (c146 z) (c318 z)))) (c157 z)))) (c121 z))) (c125 z)))
lemma c602 : Ban A (16384,1196268651282432) := (r 13 (r 52 (c106 z) (c149 z)) (c103 z))
lemma c603 : Ban A (4503599628568576,10133099161616384) := (r 18 (c601 z) (r 46 (r 19 (c150 z) (r 13 (c106 z) (r 12 (r 45 (c92 z) (r 47 (c110 z) (r 21 (r 51 (r 49 (c140 z) (r 54 (c162 z) (c125 z))) (c157 z)) (c291 z)))) (c99 z)))) (c602 z)))
lemma c604 : Ban A (18647717212471296,13510798882111488) := (r 21 (c162 z) (r 55 (r 13 (c321 z) (r 47 (c164 z) (c109 z))) (c171 z)))
lemma c605 : Ban A (5392384,1125899906875392) := (r 53 (c589 z) (r 18 (c601 z) (r 46 (r 52 (c603 z) (r 19 (r 51 (c152 z) (r 49 (r 54 (c604 z) (r 16 (r 45 (c128 z) (c257 z)) (c123 z))) (c143 z))) (c147 z))) (c602 z))))
lemma c606 : Ban A (11817445433108596736,17592186044416) := (r 28 (c210 z) (r 57 (c184 z) (r 29 (r 10 (c325 z) (r 60 (c208 z) (c89 z))) (c219 z))))
lemma c607 : Ban A (54043195532640256,1048576) := (r 21 (c169 z) (r 47 (c535 z) (c161 z)))
lemma c608 : Ban A (138412032,17592186046464) := (r 32 (c1 z) (r 60 (r 33 (c208 z) (r 0 (r 10 (r 56 (c0 z) (r 12 (r 38 (r 45 (c358 z) (c94 z)) (c5 z)) (c93 z))) (c85 z)) (c2 z))) (c91 z)))
lemma c609 : Ban A (281474976710656,36028805608899592) := (r 36 (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (c353 z)))) (c27 z))
lemma c610 : Ban A (36028797023158272,1048576) := (r 21 (c169 z) (r 54 (c607 z) (c163 z)))
lemma c611 : Ban A (281474981971968,0) := (r 50 (c597 z) (r 17 (r 15 (c114 z) (c605 z)) (c600 z)))
lemma c612 : Ban A (140737492715520,10203467907858432) := (r 12 (r 13 (r 52 (c108 z) (r 18 (r 19 (r 55 (r 16 (c295 z) (r 54 (c535 z) (r 45 (c92 z) (c554 z)))) (c171 z)) (c151 z)) (c149 z))) (c103 z)) (c101 z))
lemma c613 : Ban A (140737492975616,27021597766320128) := (r 51 (c138 z) (r 19 (r 55 (r 16 (c295 z) (r 49 (c136 z) (c127 z))) (c171 z)) (c157 z)))
lemma c614 : Ban A (140737492713472,27021597766336512) := (r 18 (c613 z) (r 16 (c573 z) (r 49 (r 51 (c140 z) (r 46 (r 19 (r 12 (c574 z) (r 50 (c584 z) (c292 z))) (c157 z)) (c571 z))) (c127 z))))
lemma c615 : Ban A (36310271999870976,68719542272) := (r 20 (r 14 (c611 z) (r 47 (r 21 (c169 z) (r 53 (c172 z) (r 54 (c164 z) (r 15 (r 17 (c614 z) (r 45 (r 52 (r 12 (c92 z) (c539 z)) (c537 z)) (c129 z))) (c113 z))))) (c549 z))) (c610 z))
lemma c616 : Ban A (140737488623616,27021597766451200) := (r 45 (c92 z) (r 50 (r 13 (c98 z) (r 46 (c100 z) (r 14 (c590 z) (r 49 (r 52 (r 19 (c146 z) (r 51 (c142 z) (c157 z))) (c107 z)) (c293 z))))) (c135 z)))
lemma c617 : Ban A (36169534511843328,131072) := (r 53 (c172 z) (r 21 (c169 z) (r 54 (c535 z) (r 12 (c616 z) (r 56 (c0 z) (r 45 (r 50 (c132 z) (r 13 (r 14 (c104 z) (r 49 (r 46 (r 19 (c144 z) (r 51 (c142 z) (c157 z))) (c101 z)) (c317 z))) (c581 z))) (c95 z)))))))
lemma c618 : Ban A (0,55916710565886558208) := (r 30 (r 63 (r 29 (c228 z) (r 57 (r 23 (c182 z) (r 24 (c184 z) (r 32 (c1 z) (c301 z)))) (c219 z))) (c513 z)) (c239 z))
lemma c619 : Ban A (2305843009247248384,55340232221128654848) := (r 26 (c196 z) (r 63 (r 44 (c531 z) (r 59 (c198 z) (r 28 (r 32 (c1 z) (r 62 (r 57 (c222 z) (r 23 (r 24 (c180 z) (r 27 (c210 z) (r 56 (c0 z) (r 22 (r 58 (c175 z) (c191 z)) (c344 z))))) (c527 z))) (c245 z))) (c618 z)))) (c513 z)))
lemma c620 : Ban A (36169534511581184,131072) := (r 18 (c617 z) (r 20 (r 46 (r 52 (r 13 (c108 z) (r 50 (r 12 (c100 z) (r 14 (c110 z) (r 21 (c169 z) (r 53 (c172 z) (r 15 (c573 z) (r 45 (c132 z) (c340 z))))))) (c581 z))) (c599 z)) (c548 z)) (c610 z)))
lemma c621 : Ban A (36451009488226304,131072) := (r 16 (c620 z) (r 54 (c535 z) (r 15 (r 36 (c118 z) (c615 z)) (c123 z))))
lemma c622 : Ban A (36310271999870976,196608) := (r 20 (r 47 (c621 z) (r 36 (r 15 (c118 z) (r 53 (c172 z) (r 50 (r 46 (c592 z) (r 18 (r 45 (r 12 (c92 z) (r 52 (r 19 (c146 z) (r 49 (r 51 (c142 z) (c157 z)) (c121 z))) (c534 z))) (c129 z)) (c548 z))) (c131 z)))) (c615 z))) (c610 z))
lemma c623 : Ban A (5629499538735104,9147936743129088) := (r 45 (c132 z) (r 56 (c0 z) (r 12 (r 13 (c98 z) (r 14 (c594 z) (c105 z))) (c95 z))))
lemma c624 : Ban A (4524032,9218305487962112) := (r 52 (r 50 (c623 z) (r 12 (r 45 (c92 z) (c135 z)) (c101 z))) (c151 z))
lemma c625 : Ban A (36310271999870976,131072) := (r 16 (r 21 (c169 z) (r 47 (c621 z) (r 54 (r 15 (c122 z) (r 53 (c172 z) (r 49 (c126 z) (r 18 (r 20 (r 51 (r 19 (c152 z) (r 46 (r 50 (c592 z) (r 14 (c600 z) (r 52 (c148 z) (c111 z)))) (c624 z))) (c141 z)) (c610 z)) (c137 z))))) (c167 z)))) (c622 z))
lemma c626 : Ban A (281474982348800,10133099163680768) := (r 51 (c138 z) (r 19 (r 46 (c144 z) (r 15 (r 14 (c114 z) (r 36 (c118 z) (r 47 (c612 z) (c549 z)))) (c601 z))) (c157 z)))
lemma c627 : Ban A (18014398510532608,1266637395476480) := (r 12 (r 45 (c92 z) (r 16 (r 13 (r 46 (c96 z) (r 49 (c126 z) (c545 z))) (c105 z)) (c133 z))) (c547 z))
lemma c628 : Ban A (281474981971968,0) := (r 50 (c597 z) (r 17 (r 15 (c114 z) (c605 z)) (c600 z)))
lemma c629 : Ban A (281474982086656,10273836652036096) := (r 54 (r 18 (c626 z) (r 14 (c628 z) (c627 z))) (c167 z))
lemma c630 : Ban A (281474982086656,9147936745193472) := (r 50 (r 45 (c134 z) (r 56 (c0 z) (r 12 (r 14 (c628 z) (r 13 (c98 z) (c105 z))) (c95 z)))) (c629 z))
lemma c631 : Ban A (36310271999870976,0) := (r 17 (r 20 (r 14 (c628 z) (r 21 (c169 z) (r 53 (c172 z) (r 47 (r 54 (c164 z) (r 15 (c614 z) (r 49 (r 18 (c136 z) (r 16 (r 45 (c128 z) (r 50 (c130 z) (r 51 (c140 z) (c257 z)))) (c123 z))) (c125 z)))) (c630 z))))) (c610 z)) (c625 z))
lemma c632 : Ban A (2392606022172672,19140298416324608) := (r 49 (c140 z) (r 16 (r 45 (c128 z) (r 56 (c0 z) (r 12 (r 18 (c138 z) (r 46 (r 13 (c96 z) (r 52 (c150 z) (r 14 (r 15 (c112 z) (c125 z)) (c107 z)))) (c575 z))) (c95 z)))) (c127 z)))
lemma c633 : Ban A (2392606022043648,55169104025224192) := (r 17 (c632 z) (r 45 (r 12 (c92 z) (r 46 (r 18 (c144 z) (r 13 (r 14 (c104 z) (r 32 (c1 z) (r 15 (r 16 (r 49 (c120 z) (c137 z)) (c131 z)) (c353 z)))) (c581 z))) (c101 z))) (c135 z)))
lemma c634 : Ban A (1266637395206144,262144) := (r 46 (c102 z) (r 52 (c108 z) (c149 z)))
lemma c635 : Ban A (562949953947648,36028805609055232) := (r 52 (r 46 (c150 z) (r 12 (r 32 (c1 z) (r 15 (r 16 (c120 z) (r 45 (c92 z) (c129 z))) (c353 z))) (c97 z))) (c107 z))
lemma c636 : Ban A (1266706114691072,18014398509481984) := (r 15 (c112 z) (r 16 (r 45 (c132 z) (r 56 (c0 z) (r 12 (r 46 (c100 z) (c590 z)) (c95 z)))) (c123 z)))
lemma c637 : Ban A (1196268651544576,16384) := (r 13 (c102 z) (r 52 (c150 z) (c107 z)))
lemma c638 : Ban A (1266637395724288,36028805609309184) := (r 13 (c634 z) (r 49 (c635 z) (c137 z)))
lemma c639 : Ban A (3518437208885248,45036004864836608) := (r 19 (r 46 (c637 z) (r 18 (r 49 (c142 z) (r 52 (c146 z) (c261 z))) (c638 z))) (c155 z))
lemma c640 : Ban A (140806212028416,18014407100466176) := (r 21 (r 53 (c168 z) (r 51 (r 19 (r 55 (c169 z) (r 50 (r 14 (c636 z) (r 17 (r 16 (c130 z) (r 49 (c140 z) (c127 z))) (c639 z))) (c633 z))) (c155 z)) (c563 z))) (c163 z))
lemma c641 : Ban A (13510798886862848,0) := (r 18 (c146 z) (c570 z))
lemma c642 : Ban A (10133099165941760,1064960) := (r 45 (c134 z) (r 56 (c0 z) (r 12 (r 13 (c98 z) (r 52 (r 19 (c641 z) (r 46 (c584 z) (r 18 (c552 z) (c145 z)))) (c107 z))) (c95 z))))
lemma c643 : Ban A (131072,4503599628943360) := (r 18 (r 51 (c138 z) (c153 z)) (c147 z))
lemma c644 : Ban A (18155136002164736,8591000576) := (r 21 (c166 z) (r 55 (c535 z) (r 53 (r 32 (c1 z) (r 15 (r 16 (c122 z) (r 50 (c642 z) (r 45 (r 12 (c92 z) (r 13 (r 52 (c108 z) (r 19 (r 46 (r 18 (c144 z) (c570 z)) (c101 z)) (c643 z))) (c99 z))) (c133 z)))) (c353 z))) (c171 z))))
lemma c645 : Ban A (9007267978430464,0) := (r 15 (c112 z) (c589 z))
lemma c646 : Ban A (140806212028416,8590984192) := (r 54 (r 21 (c166 z) (r 55 (c610 z) (r 53 (r 14 (c645 z) (r 32 (c1 z) (r 15 (r 17 (c644 z) (r 49 (c124 z) (r 18 (r 16 (c122 z) (r 45 (r 50 (r 51 (c256 z) (c141 z)) (c131 z)) (c129 z))) (c137 z)))) (c353 z)))) (c171 z)))) (c640 z))
lemma c647 : Ban A (262144,9007199255789568) := (r 51 (r 17 (c138 z) (r 19 (r 46 (c144 z) (r 49 (c142 z) (r 52 (c146 z) (c261 z)))) (c155 z))) (c159 z))
lemma c648 : Ban A (18014398509484032,9429411720200192) := (r 49 (r 16 (c126 z) (r 45 (r 12 (c92 z) (r 15 (c124 z) (r 14 (r 50 (c593 z) (c131 z)) (c115 z)))) (c129 z))) (c137 z))
lemma c649 : Ban A (68720148480,703687442038784) := (r 15 (c112 z) (r 16 (r 50 (c130 z) (r 46 (r 45 (c128 z) (r 56 (c0 z) (r 12 (r 13 (c96 z) (r 52 (c150 z) (c109 z))) (c95 z)))) (c602 z))) (c121 z)))
lemma c650 : Ban A (2048,1266637395279872) := (r 12 (r 45 (c92 z) (c133 z)) (c547 z))
lemma c651 : Ban A (4196352,281483567694848) := (r 32 (c1 z) (r 55 (c610 z) (r 36 (r 47 (c646 z) (r 21 (r 53 (c168 z) (r 19 (r 54 (r 18 (c647 z) (r 17 (r 51 (r 49 (c140 z) (r 14 (c649 z) (r 13 (r 15 (r 16 (c122 z) (r 50 (r 12 (c98 z) (r 45 (c134 z) (r 56 (c0 z) (c95 z)))) (c650 z))) (c115 z)) (c105 z)))) (c159 z)) (c648 z))) (c165 z)) (c155 z))) (c161 z))) (c348 z))))
lemma c652 : Ban A (1125899907899392,262144) := (r 46 (c102 z) (r 17 (r 12 (c98 z) (r 56 (c0 z) (r 45 (c134 z) (c95 z)))) (c548 z)))
lemma c653 : Ban A (1125899907891200,36028797019242496) := (r 13 (c652 z) (r 47 (r 19 (c550 z) (r 46 (r 17 (c584 z) (r 21 (c160 z) (r 53 (r 51 (c158 z) (c139 z)) (c171 z)))) (c145 z))) (c105 z)))
lemma c654 : Ban A (32768,1125899907235840) := (r 16 (r 49 (c120 z) (c137 z)) (c131 z))
lemma c655 : Ban A (5472256,802816) := (r 45 (c128 z) (r 49 (c120 z) (r 51 (r 53 (c158 z) (r 52 (r 13 (c546 z) (r 47 (c576 z) (c105 z))) (c147 z))) (c143 z))))
lemma c656 : Ban A (5277696,1125899907645440) := (r 17 (r 16 (c655 z) (r 45 (r 12 (c92 z) (r 13 (r 47 (r 52 (c108 z) (c147 z)) (c650 z)) (c99 z))) (c133 z))) (c654 z))
lemma c657 : Ban A (5277696,36028797019242496) := (r 50 (c653 z) (r 19 (r 47 (c550 z) (r 16 (r 49 (c120 z) (r 51 (c152 z) (c143 z))) (c650 z))) (c656 z)))
lemma c658 : Ban A (4622336,140737488371712) := (r 13 (r 52 (r 19 (c146 z) (r 51 (c138 z) (r 53 (r 21 (c168 z) (r 54 (r 16 (c122 z) (r 50 (r 12 (c98 z) (r 45 (c134 z) (r 56 (c0 z) (c95 z)))) (c650 z))) (c167 z))) (c157 z)))) (c111 z)) (c105 z))
lemma c659 : Ban A (1125899911340032,140737488879616) := (r 12 (c98 z) (r 56 (c0 z) (r 45 (r 54 (c540 z) (r 21 (r 16 (c132 z) (r 49 (r 51 (c142 z) (r 53 (c168 z) (c157 z))) (c127 z))) (c167 z))) (c95 z))))
lemma c660 : Ban A (4491264,140737488371712) := (r 52 (r 46 (c148 z) (r 19 (c146 z) (r 13 (r 50 (c659 z) (r 12 (r 17 (c658 z) (r 45 (c92 z) (c135 z))) (c101 z))) (c105 z)))) (c111 z))
lemma c661 : Ban A (5539840,1125899906859008) := (r 47 (r 16 (c560 z) (r 17 (r 54 (c164 z) (r 49 (c136 z) (c127 z))) (c131 z))) (c660 z))
lemma c662 : Ban A (1266637395206144,524288) := (r 46 (c102 z) (r 52 (c108 z) (c151 z)))
lemma c663 : Ban A (9070976174593,281474976727040) := (r 15 (r 36 (r 55 (c341 z) (r 18 (r 47 (r 21 (c160 z) (r 53 (r 51 (c158 z) (r 50 (r 16 (c553 z) (r 54 (c164 z) (r 45 (r 12 (c92 z) (r 19 (c550 z) (r 13 (c662 z) (r 52 (r 46 (c148 z) (c97 z)) (c107 z))))) (c554 z)))) (c661 z))) (c171 z))) (c660 z)) (c657 z))) (c117 z)) (c115 z))
lemma c664 : Ban A (1266637399394304,281483566646272) := (r 20 (r 9 (r 32 (c1 z) (r 38 (r 0 (r 43 (r 14 (r 46 (r 17 (c584 z) (r 52 (c110 z) (r 18 (r 19 (c144 z) (r 54 (c164 z) (r 36 (c636 z) (r 55 (r 16 (c617 z) (r 49 (r 51 (c142 z) (r 53 (c172 z) (c157 z))) (c127 z))) (c348 z))))) (c599 z)))) (c590 z)) (c663 z)) (c83 z)) (c2 z)) (c5 z))) (c79 z)) (c651 z))
lemma c665 : Ban A (1196268651282432,140737488355328) := (r 13 (c102 z) (r 52 (c148 z) (c109 z)))
lemma c666 : Ban A (1125899912101888,4996189426549760) := (r 13 (r 12 (c98 z) (r 19 (r 53 (c154 z) (r 15 (r 56 (c0 z) (r 45 (r 54 (c540 z) (r 21 (r 32 (c1 z) (r 36 (c112 z) (r 55 (c169 z) (c348 z)))) (c167 z))) (c95 z))) (c593 z))) (c151 z))) (c109 z))
lemma c667 : Ban A (1125899911301120,281483566711808) := (r 20 (r 9 (r 32 (c1 z) (r 38 (r 0 (r 43 (r 14 (r 47 (c664 z) (r 46 (c665 z) (r 52 (r 19 (c146 z) (r 13 (c106 z) (r 12 (r 45 (c92 z) (r 17 (r 51 (c138 z) (r 53 (r 55 (c172 z) (r 36 (c645 z) (c348 z))) (c157 z))) (c129 z))) (c97 z)))) (c666 z)))) (c663 z)) (c83 z)) (c2 z)) (c5 z))) (c79 z)) (c651 z))
lemma c668 : Ban A (1125899912101888,492589799441408) := (r 32 (c1 z) (r 17 (r 13 (c652 z) (r 12 (r 19 (r 53 (c154 z) (r 21 (r 15 (r 36 (c112 z) (r 55 (c169 z) (c348 z))) (c596 z)) (c595 z))) (c145 z)) (c97 z))) (c548 z)))
lemma c669 : Ban A (1125899911038976,281483566908416) := (r 32 (c1 z) (r 20 (r 9 (r 38 (r 0 (r 43 (r 14 (r 47 (c664 z) (r 46 (r 17 (c584 z) (r 51 (r 53 (c158 z) (r 15 (r 36 (c112 z) (r 54 (c648 z) (r 21 (r 55 (c169 z) (c348 z)) (c167 z)))) (c592 z))) (c139 z))) (c668 z))) (c663 z)) (c83 z)) (c2 z)) (c5 z)) (c79 z)) (c651 z)))
lemma c670 : Ban A (4308992,422221055001600) := (r 32 (c1 z) (r 36 (c112 z) (r 54 (c122 z) (r 21 (r 55 (c169 z) (c348 z)) (c167 z)))))
lemma c671 : Ban A (1125899911038976,281483566646272) := (r 18 (r 20 (r 9 (r 32 (c1 z) (r 38 (r 0 (r 43 (r 14 (r 47 (c664 z) (r 16 (r 15 (c670 z) (r 53 (c589 z) (r 12 (r 46 (c665 z) (r 52 (c594 z) (c666 z))) (c593 z)))) (c667 z))) (c663 z)) (c83 z)) (c2 z)) (c5 z))) (c79 z)) (c651 z)) (c669 z))
lemma c672 : Ban A (9070976174593,1407374883586048) := (r 14 (r 17 (c605 z) (r 13 (r 52 (c106 z) (r 18 (r 45 (r 12 (c92 z) (r 46 (r 19 (c144 z) (r 53 (c589 z) (r 36 (r 55 (c341 z) (r 21 (r 54 (c162 z) (r 49 (r 51 (c142 z) (c157 z)) (c125 z))) (c171 z))) (c119 z)))) (c101 z))) (c135 z)) (c599 z))) (c581 z))) (c115 z))
lemma c673 : Ban A (4196352,281483566777344) := (r 50 (c671 z) (r 20 (r 9 (r 32 (c1 z) (r 38 (r 0 (r 43 (r 15 (r 16 (r 14 (r 36 (c112 z) (r 55 (r 47 (c620 z) (c670 z)) (c348 z))) (c663 z)) (c131 z)) (c672 z)) (c83 z)) (c2 z)) (c5 z))) (c79 z)) (c651 z)))
lemma c674 : Ban A (140737493778432,10133099163680768) := (r 54 (c164 z) (r 18 (c613 z) (r 16 (c573 z) (r 13 (c104 z) (r 12 (r 55 (r 45 (c343 z) (c133 z)) (c171 z)) (c99 z))))))
lemma c675 : Ban A (1048576,5066549581053952) := (r 19 (r 51 (c152 z) (c143 z)) (c147 z))
lemma c676 : Ban A (2048,55376542570433740800) := (r 61 (r 32 (c1 z) (r 10 (r 60 (c86 z) (c525 z)) (c348 z))) (c529 z))
lemma c677 : Ban A (8589934592,57646075230342348800) := (r 27 (r 26 (c202 z) (r 25 (r 28 (r 32 (c1 z) (r 62 (r 57 (c222 z) (r 23 (r 31 (r 44 (r 63 (r 24 (c180 z) (r 58 (r 59 (c299 z) (c201 z)) (c191 z))) (c360 z)) (c524 z)) (c243 z)) (c527 z))) (c245 z))) (c217 z)) (c197 z))) (c215 z))
lemma c678 : Ban A (8589936640,55340232221128654848) := (r 61 (r 25 (c619 z) (r 58 (r 32 (c1 z) (r 31 (r 24 (r 30 (c361 z) (r 59 (r 26 (c200 z) (r 63 (r 44 (c531 z) (r 27 (c606 z) (r 28 (r 62 (r 29 (c220 z) (c227 z)) (c245 z)) (c213 z)))) (c513 z))) (c239 z))) (c189 z)) (c243 z))) (c193 z))) (c677 z))
lemma c679 : Ban A (313344,55343750658337538048) := (r 33 (c678 z) (r 36 (c112 z) (r 48 (c114 z) (r 55 (r 61 (r 25 (c619 z) (r 58 (r 23 (c350 z) (r 56 (c0 z) (r 22 (r 60 (r 10 (c86 z) (r 16 (c670 z) (r 45 (r 12 (c343 z) (r 46 (r 19 (c144 z) (r 53 (c172 z) (c157 z))) (c101 z))) (c133 z)))) (c525 z)) (c174 z)))) (c193 z))) (c529 z)) (c676 z)))))
lemma c680 : Ban A (9042383631028224,281552286121984) := (r 32 (c1 z) (r 0 (r 55 (c172 z) (r 10 (r 38 (c358 z) (c5 z)) (c348 z))) (c2 z)))
lemma c681 : Ban A (0,55340232221132851200) := (r 56 (c0 z) (r 23 (r 63 (r 24 (c180 z) (r 25 (r 61 (c619 z) (r 28 (r 32 (c1 z) (r 31 (r 44 (r 58 (r 30 (c232 z) (r 59 (r 62 (c299 z) (c245 z)) (c239 z))) (c176 z)) (c530 z)) (c243 z))) (c217 z))) (c189 z))) (c513 z)) (c174 z)))
lemma c682 : Ban A (1490944,55341498858523852800) := (r 51 (c138 z) (r 11 (c679 z) (r 22 (r 36 (c112 z) (r 48 (c114 z) (r 56 (c0 z) (r 12 (r 45 (r 16 (c128 z) (r 49 (c136 z) (r 54 (r 21 (c162 z) (r 55 (c343 z) (r 53 (r 33 (r 61 (r 25 (c619 z) (r 58 (r 32 (c1 z) (r 31 (r 24 (r 30 (c361 z) (r 59 (r 26 (c200 z) (r 63 (r 44 (c531 z) (r 27 (c608 z) (r 28 (r 62 (r 29 (c220 z) (c227 z)) (c245 z)) (c213 z)))) (c513 z))) (c239 z))) (c189 z)) (c243 z))) (c193 z))) (c677 z)) (c680 z)) (c171 z)))) (c127 z)))) (c94 z)) (c93 z))))) (c681 z))))
lemma c683 : Ban A (2305843009215791104,55340531357010886656) := (r 25 (c619 z) (r 24 (r 63 (r 23 (c180 z) (r 56 (c0 z) (r 22 (r 55 (c169 z) (r 58 (r 32 (c1 z) (r 31 (r 30 (c361 z) (r 29 (r 62 (r 28 (c220 z) (r 27 (r 11 (r 33 (c678 z) (c676 z)) (c608 z)) (c213 z))) (c245 z)) (c227 z))) (c243 z))) (c193 z))) (c174 z)))) (c513 z)) (c189 z)))
lemma c684 : Ban A (11529232638254514176,18446744073709551616) := (r 26 (r 30 (c232 z) (r 59 (c200 z) (c239 z))) (c531 z))
lemma c685 : Ban A (8589934592,55340232221128654848) := (r 61 (r 25 (c619 z) (r 11 (c678 z) (r 63 (r 44 (c684 z) (r 60 (r 26 (c206 z) (r 27 (c208 z) (r 28 (r 32 (c1 z) (r 62 (r 29 (c220 z) (r 30 (r 31 (r 59 (c234 z) (c195 z)) (c243 z)) (c227 z))) (c245 z))) (c213 z)))) (c91 z))) (c513 z)))) (c677 z))
lemma c686 : Ban A (0,55340232221128656896) := (r 33 (c685 z) (r 32 (c1 z) (r 0 (r 56 (c0 z) (r 12 (r 22 (r 38 (r 45 (r 10 (c358 z) (r 44 (r 63 (r 29 (c230 z) (r 61 (c684 z) (r 28 (r 62 (r 57 (c222 z) (r 27 (r 31 (r 25 (r 23 (r 24 (c180 z) (r 58 (c175 z) (c191 z))) (c527 z)) (c526 z)) (c243 z)) (c215 z))) (c245 z)) (c217 z)))) (c513 z)) (c85 z))) (c94 z)) (c5 z)) (c681 z)) (c93 z))) (c2 z))))
lemma c687 : Ban A (0,55340513696105365504) := (r 11 (r 33 (c685 z) (r 61 (r 60 (r 10 (c86 z) (r 25 (c619 z) (r 24 (r 63 (r 23 (c180 z) (r 56 (c0 z) (r 22 (r 20 (r 9 (r 32 (c1 z) (r 38 (r 0 (r 43 (r 14 (r 50 (c671 z) (r 15 (r 36 (c112 z) (r 55 (r 53 (c172 z) (r 44 (c684 z) (r 21 (c683 z) (r 17 (r 47 (c674 z) (r 16 (c670 z) (r 45 (r 12 (c343 z) (r 54 (r 13 (r 18 (c682 z) (r 49 (c124 z) (r 52 (c106 z) (c675 z)))) (c568 z)) (c167 z))) (c133 z)))) (c673 z))))) (c348 z))) (c672 z))) (c663 z)) (c83 z)) (c2 z)) (c5 z))) (c79 z)) (c651 z)) (c174 z)))) (c513 z)) (c189 z)))) (c525 z)) (c529 z))) (c686 z))
lemma c688 : Ban A (0,55340232221128654848) := (r 11 (r 33 (c685 z) (r 61 (r 60 (r 10 (c86 z) (r 48 (r 25 (c619 z) (r 24 (r 63 (r 23 (c180 z) (r 56 (c0 z) (r 22 (r 55 (c631 z) (r 3 (r 36 (c542 z) (r 14 (r 15 (c114 z) (r 50 (c597 z) (r 17 (r 20 (c611 z) (r 53 (c589 z) (r 51 (r 49 (c140 z) (r 16 (r 45 (c128 z) (r 12 (r 18 (c647 z) (r 46 (r 13 (c96 z) (r 21 (r 54 (r 47 (c166 z) (r 19 (r 52 (c150 z) (c109 z)) (c155 z))) (c125 z)) (c171 z))) (c602 z))) (c95 z))) (c121 z))) (c159 z)))) (c600 z)))) (c577 z))) (c609 z))) (c174 z)))) (c513 z)) (c189 z))) (c687 z))) (c525 z)) (c529 z))) (c686 z))
lemma c689 : Ban A (4212736,36028874328376320) := (r 32 (c1 z) (r 48 (r 15 (c114 z) (r 50 (c597 z) (r 17 (r 20 (c611 z) (r 53 (c589 z) (r 51 (r 49 (c140 z) (r 16 (r 45 (c128 z) (r 56 (c0 z) (r 12 (r 18 (c647 z) (r 46 (r 13 (c96 z) (r 21 (r 54 (r 47 (c166 z) (r 19 (r 52 (c150 z) (c109 z)) (c155 z))) (c125 z)) (c171 z))) (c602 z))) (c95 z)))) (c121 z))) (c159 z)))) (c600 z)))) (c348 z)))
lemma c690 : Ban A (4212736,77309412352) := (r 55 (r 20 (r 48 (c611 z) (r 15 (r 21 (c169 z) (r 50 (c671 z) (r 53 (c172 z) (r 17 (r 47 (c674 z) (r 54 (r 49 (c124 z) (r 16 (c670 z) (r 45 (r 12 (c343 z) (r 13 (r 52 (c106 z) (r 18 (r 46 (r 19 (c144 z) (r 51 (c138 z) (c157 z))) (c101 z)) (c675 z))) (c568 z))) (c133 z)))) (c167 z))) (c673 z))))) (c119 z))) (c610 z)) (c689 z))
lemma c691 : Ban A (4196352,77309412352) := (r 14 (c690 z) (r 48 (c577 z) (c117 z)))
lemma c692 : Ban A (4196352,281483566646272) := (r 20 (r 9 (r 32 (c1 z) (r 38 (r 0 (r 43 (r 14 (r 50 (c671 z) (r 15 (r 36 (c112 z) (c690 z)) (c672 z))) (c663 z)) (c83 z)) (c2 z)) (c5 z))) (c79 z)) (c651 z))
lemma c693 : Ban A (2305843009217890304,36893488156009037824) := (r 60 (r 10 (c86 z) (r 36 (r 48 (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (r 55 (c631 z) (c353 z))))) (c692 z)) (c691 z))) (c525 z))
lemma c694 : Ban A (1152921513196783616,36893488147419103232) := (r 27 (c208 z) (r 28 (r 32 (c1 z) (r 62 (r 29 (c220 z) (r 44 (c90 z) (r 30 (r 31 (r 64 (c236 z) (c678 z)) (c243 z)) (c227 z)))) (c245 z))) (c213 z)))
lemma c695 : Ban A (4194304,144115188126187520) := (r 23 (r 58 (c175 z) (c187 z)) (c179 z))
lemma c696 : Ban A (2305843009217888256,38046409652160167936) := (r 26 (r 25 (c196 z) (r 28 (r 32 (c1 z) (r 62 (r 57 (c222 z) (r 24 (r 63 (r 23 (c180 z) (r 56 (c0 z) (r 33 (r 64 (r 58 (c190 z) (c177 z)) (c685 z)) (c209 z)))) (c360 z)) (c695 z))) (c245 z))) (c213 z))) (c205 z))
lemma c697 : Ban A (29975959130649659392,1152921504606846976) := (r 26 (c202 z) (r 59 (c240 z) (r 25 (r 28 (c210 z) (r 56 (c0 z) (r 58 (c192 z) (r 23 (r 57 (c182 z) (r 29 (r 10 (c298 z) (r 44 (c230 z) (c89 z))) (c219 z))) (c177 z))))) (c195 z))))
lemma c698 : Ban A (2305843009217890304,36893488147419103232) := (r 33 (r 60 (c694 z) (r 27 (r 26 (c202 z) (r 32 (c1 z) (r 31 (r 64 (r 59 (c240 z) (r 25 (r 24 (c188 z) (r 30 (c236 z) (r 63 (c697 z) (r 29 (r 62 (r 57 (c224 z) (c185 z)) (c245 z)) (c229 z))))) (c195 z))) (c688 z)) (c243 z)))) (c696 z))) (c693 z))
lemma c699 : Ban A (288230384750036992,36893488147419103232) := (r 64 (r 25 (c192 z) (r 32 (c1 z) (r 31 (r 59 (c240 z) (r 26 (r 27 (c202 z) (r 28 (r 62 (r 29 (c220 z) (r 30 (c236 z) (r 44 (r 10 (c84 z) (r 34 (r 5 (r 39 (r 6 (c44 z) (r 35 (c432 z) (r 40 (r 0 (c10 z) (r 1 (c12 z) (r 41 (c48 z) (r 38 (r 42 (c42 z) (r 7 (r 43 (r 8 (c62 z) (r 9 (r 48 (c80 z) (c290 z)) (c71 z))) (c386 z)) (c53 z))) (c3 z))))) (c57 z)))) (c411 z)) (c427 z)) (c420 z))) (c227 z)))) (c245 z)) (c213 z))) (c195 z))) (c243 z)))) (c678 z))
lemma c700 : Ban A (2305843009213696000,36893488147419103232) := (r 22 (c698 z) (r 56 (c0 z) (r 58 (r 64 (r 25 (c192 z) (r 32 (c1 z) (r 31 (r 59 (c240 z) (r 26 (r 23 (r 33 (c699 z) (r 60 (r 27 (c204 z) (r 28 (r 62 (r 29 (c220 z) (r 30 (c236 z) (r 44 (c90 z) (c227 z)))) (c245 z)) (c213 z))) (c525 z))) (c174 z)) (c195 z))) (c243 z)))) (c688 z)) (c176 z))))
lemma c701 : Ban A (0,39199331156632797184) := (r 32 (c1 z) (r 31 (r 64 (r 59 (c240 z) (r 25 (r 28 (r 62 (r 57 (c222 z) (r 23 (r 63 (r 24 (c180 z) (r 29 (c220 z) (r 30 (c236 z) (r 26 (r 27 (r 33 (c202 z) (r 58 (c192 z) (r 60 (c204 z) (c338 z)))) (c215 z)) (c201 z))))) (c360 z)) (c527 z))) (c245 z)) (c217 z)) (c199 z))) (c688 z)) (c243 z)))
lemma c702 : Ban A (8388608,1879048192) := (r 57 (r 63 (c182 z) (c229 z)) (c219 z))
lemma c703 : Ban A (26517194606091698176,576460753377167360) := (r 26 (c204 z) (r 25 (r 24 (c188 z) (r 56 (c0 z) (r 58 (c192 z) (r 23 (r 28 (c210 z) (r 29 (r 57 (c224 z) (r 22 (r 44 (r 63 (c230 z) (c185 z)) (c608 z)) (c176 z))) (c702 z))) (c177 z))))) (c195 z)))
lemma c704 : Ban A (0,36893488156009037824) := (r 61 (r 60 (r 32 (c1 z) (r 31 (r 64 (r 30 (c236 z) (r 11 (c700 z) (r 59 (c240 z) (r 62 (r 27 (c703 z) (r 26 (r 25 (c523 z) (r 28 (r 29 (c220 z) (r 44 (r 10 (c88 z) (r 56 (c0 z) (r 22 (r 57 (c222 z) (r 24 (r 63 (r 23 (c180 z) (r 58 (c190 z) (c177 z))) (c229 z)) (c695 z))) (c352 z)))) (c227 z))) (c213 z))) (c203 z))) (c245 z))))) (c688 z)) (c243 z))) (c525 z)) (c701 z))
lemma c705 : Ban A (27670116110581104640,0) := (r 23 (c180 z) (r 56 (c0 z) (r 58 (c190 z) (c177 z))))
lemma c706 : Ban A (0,36893488147444269056) := (r 56 (c0 z) (r 58 (r 64 (r 25 (c192 z) (r 32 (c1 z) (r 31 (r 59 (c240 z) (r 26 (r 33 (r 27 (c202 z) (r 57 (r 62 (r 28 (c222 z) (c213 z)) (c245 z)) (c179 z))) (c704 z)) (c195 z))) (c243 z)))) (c688 z)) (c177 z)))
lemma c707 : Ban A (17179870210,34363935232) := (r 0 (c6 z) (r 32 (c1 z) (r 39 (c446 z) (r 40 (c12 z) (r 38 (c449 z) (c3 z))))))
lemma c708 : Ban A (283691179836416,34359738370) := (r 9 (c78 z) (r 40 (r 0 (c10 z) (r 42 (c459 z) (c439 z))) (c441 z)))
lemma c709 : Ban A (281492156580864,34363934720) := (r 9 (c78 z) (r 1 (c707 z) (r 41 (c708 z) (r 43 (c82 z) (r 8 (r 42 (c72 z) (r 40 (c438 z) (c441 z))) (c67 z))))))
lemma c710 : Ban A (285890203091968,0) := (r 8 (c72 z) (r 41 (c459 z) (r 43 (c82 z) (c67 z))))
lemma c711 : Ban A (60129543168,15393166985216) := (r 7 (r 6 (c52 z) (r 39 (r 5 (r 4 (c428 z) (r 38 (r 0 (c4 z) (r 40 (c58 z) (r 1 (r 3 (c501 z) (r 37 (c18 z) (c29 z))) (c9 z)))) (c41 z))) (c47 z)) (c51 z))) (c65 z))
lemma c712 : Ban A (60129543168,13194143729680) := (r 41 (r 5 (r 39 (c48 z) (r 3 (c499 z) (c371 z))) (c39 z)) (c711 z))
lemma c713 : Ban A (60129543192,8796097218560) := (r 39 (c30 z) (c500 z))
lemma c714 : Ban A (283716949640208,549755813896) := (r 1 (r 37 (c18 z) (c33 z)) (c461 z))
lemma c715 : Ban A (281500746515456,4196352) := (r 35 (r 43 (c82 z) (r 42 (c710 z) (r 4 (r 3 (c713 z) (r 41 (r 39 (r 6 (c50 z) (r 9 (c78 z) (r 8 (r 7 (c60 z) (r 5 (c48 z) (r 38 (r 40 (c315 z) (c55 z)) (c43 z)))) (c71 z)))) (c714 z)) (c711 z))) (c712 z)))) (c709 z))
lemma c716 : Ban A (7146825580800,8950711844872) := (r 6 (c50 z) (r 7 (c60 z) (r 9 (c70 z) (r 4 (r 38 (c40 z) (c280 z)) (c29 z)))))
lemma c717 : Ban A (4432406250768,8813272891392) := (r 5 (c38 z) (r 32 (c1 z) (r 38 (c40 z) (r 0 (r 39 (r 3 (c30 z) (r 37 (c34 z) (r 41 (c716 z) (r 6 (r 7 (c52 z) (c65 z)) (c47 z))))) (c486 z)) (c3 z)))))
lemma c718 : Ban A (16,11046655885832) := (r 42 (r 39 (r 37 (c34 z) (r 38 (c40 z) (r 5 (c38 z) (r 6 (r 7 (r 40 (c54 z) (c308 z)) (c65 z)) (c47 z))))) (c522 z)) (c75 z))
lemma c719 : Ban A (281474976711696,17184065536) := (r 9 (c78 z) (r 8 (r 42 (r 43 (c82 z) (r 35 (c717 z) (r 32 (c1 z) (r 38 (c40 z) (r 0 (r 3 (c485 z) (r 41 (r 7 (c60 z) (r 40 (r 37 (r 39 (c34 z) (c454 z)) (c382 z)) (c59 z))) (c718 z))) (c3 z)))))) (c75 z)) (c69 z)))
lemma c720 : Ban A (6605659702272,17179869336) := (r 39 (r 6 (c50 z) (r 35 (c478 z) (c53 z))) (c31 z))
lemma c721 : Ban A (6605659702528,8813277087760) := (r 7 (c60 z) (r 3 (r 35 (c490 z) (r 38 (r 5 (c42 z) (r 39 (c495 z) (r 6 (r 37 (c248 z) (c35 z)) (c45 z)))) (c493 z))) (c720 z)))
lemma c722 : Ban A (281483566646272,4196352) := (r 34 (c715 z) (r 4 (c719 z) (r 9 (c78 z) (r 42 (r 43 (c82 z) (r 8 (r 41 (c721 z) (r 7 (r 38 (c466 z) (r 5 (r 35 (c488 z) (r 39 (r 6 (c44 z) (r 40 (r 32 (c1 z) (r 0 (r 3 (c493 z) (r 37 (r 2 (c330 z) (c467 z)) (c29 z))) (c3 z))) (c57 z))) (c522 z))) (c37 z))) (c65 z))) (c69 z))) (c75 z)))))
lemma c723 : Ban A (558345749504,2216207321112) := (r 48 (c722 z) (r 1 (c445 z) (r 0 (r 7 (c468 z) (r 43 (r 9 (c465 z) (r 42 (r 5 (c414 z) (r 38 (c4 z) (c37 z))) (c75 z))) (c65 z))) (c7 z))))
lemma c724 : Ban A (4398046511104,171798691976) := (r 40 (c382 z) (c59 z))
lemma c725 : Ban A (34359738436,17179869184) := (r 1 (c14 z) (r 40 (c56 z) (c13 z)))
lemma c726 : Ban A (0,2388001816712) := (r 40 (r 42 (c382 z) (r 43 (c515 z) (c65 z))) (c59 z))
lemma c727 : Ban A (558345749504,2216207321096) := (r 4 (r 37 (c34 z) (r 48 (c722 z) (r 56 (c0 z) (r 2 (r 5 (c428 z) (r 6 (r 35 (c725 z) (r 7 (r 40 (c54 z) (r 0 (r 38 (c4 z) (r 9 (r 42 (r 8 (c70 z) (r 43 (c76 z) (c67 z))) (c43 z)) (c463 z))) (c11 z))) (c726 z))) (c47 z))) (c354 z))))) (c723 z))
lemma c728 : Ban A (5514738008192,2199023255552) := (r 0 (c10 z) (r 32 (c1 z) (r 38 (r 5 (c42 z) (r 6 (c54 z) (c47 z))) (c3 z))))
lemma c729 : Ban A (17179870208,1133875563008) := (r 1 (c707 z) (c441 z))
lemma c730 : Ban A (8813272892548,2199027451912) := (r 8 (c62 z) (r 9 (c76 z) (r 42 (r 40 (c728 z) (r 35 (r 37 (c20 z) (r 4 (r 5 (c38 z) (r 6 (c52 z) (c47 z))) (c29 z))) (c729 z))) (c71 z))))
lemma c731 : Ban A (8589934596,7696581394568) := (r 35 (r 37 (c20 z) (r 38 (r 0 (c4 z) (r 1 (c14 z) (c9 z))) (c366 z))) (c59 z))
lemma c732 : Ban A (558345749504,2199027451912) := (r 48 (c722 z) (r 56 (c0 z) (r 2 (r 34 (r 9 (c434 z) (r 43 (r 7 (c730 z) (r 8 (r 42 (c72 z) (r 40 (r 1 (c12 z) (r 35 (r 37 (c20 z) (r 4 (r 0 (c10 z) (r 32 (c1 z) (r 38 (r 5 (c36 z) (r 6 (c56 z) (c47 z))) (c3 z)))) (c29 z))) (c438 z))) (c731 z))) (c61 z))) (c81 z))) (c727 z)) (c354 z))))
lemma c733 : Ban A (558345749504,2199027451904) := (r 3 (r 48 (c722 z) (r 2 (c436 z) (r 37 (c32 z) (r 35 (r 43 (c512 z) (r 4 (c30 z) (r 9 (r 34 (c434 z) (c488 z)) (c81 z)))) (c21 z))))) (c732 z))
lemma c734 : Ban A (2765958938624,281474980907140) := (r 56 (c0 z) (r 3 (c503 z) (c354 z)))
lemma c735 : Ban A (1700807050256,8796093022208) := (r 0 (c10 z) (r 32 (c1 z) (r 7 (c58 z) (r 8 (r 9 (c68 z) (r 48 (r 38 (c315 z) (c3 z)) (c81 z))) (c63 z)))))
lemma c736 : Ban A (3899830305792,281474980907008) := (r 7 (c58 z) (r 2 (r 3 (c436 z) (r 37 (c20 z) (r 4 (r 43 (r 8 (c66 z) (r 0 (c10 z) (r 32 (c1 z) (r 38 (r 42 (c40 z) (r 9 (c76 z) (c71 z))) (c3 z))))) (c735 z)) (c29 z)))) (c734 z)))
lemma c737 : Ban A (609885357056,4196352) := (r 41 (r 6 (c50 z) (r 48 (c715 z) (r 40 (c736 z) (r 7 (r 42 (c470 z) (r 5 (c48 z) (r 8 (c60 z) (r 3 (r 43 (c64 z) (c497 z)) (c471 z))))) (c55 z))))) (c733 z))
lemma c738 : Ban A (592705487872,4196352) := (r 41 (r 5 (c48 z) (r 34 (c737 z) (r 3 (c489 z) (r 48 (c722 z) (r 56 (c0 z) (r 2 (r 1 (c14 z) (r 0 (r 38 (c4 z) (r 40 (r 7 (c58 z) (r 43 (c476 z) (r 8 (r 9 (r 42 (c70 z) (c43 z)) (c81 z)) (c63 z)))) (c13 z))) (c7 z))) (c354 z))))))) (c733 z))
lemma c739 : Ban A (1657857376260,51539607848) := (r 42 (r 37 (r 4 (c34 z) (r 38 (r 0 (c4 z) (r 1 (c16 z) (c7 z))) (c37 z))) (c382 z)) (c73 z))
lemma c740 : Ban A (558345749504,4196360) := (r 41 (r 6 (c50 z) (r 35 (c738 z) (r 7 (r 43 (c64 z) (r 48 (c722 z) (r 9 (r 56 (c0 z) (r 2 (r 5 (c48 z) (r 40 (r 8 (c60 z) (r 34 (r 1 (c12 z) (r 37 (r 4 (c34 z) (r 42 (c74 z) (c39 z))) (c19 z))) (c739 z))) (c57 z))) (c354 z))) (c81 z)))) (c53 z)))) (c732 z))
lemma c741 : Ban A (558345749504,4196352) := (r 35 (c738 z) (r 3 (r 37 (c32 z) (r 41 (r 6 (c50 z) (r 34 (c429 z) (c495 z))) (c733 z))) (c740 z)))
lemma c742 : Ban A (17179870242,34363934720) := (r 9 (r 40 (c12 z) (r 6 (r 41 (c46 z) (c434 z)) (c57 z))) (c707 z))
lemma c743 : Ban A (2199023256616,51543803920) := (r 6 (c46 z) (r 7 (r 43 (c64 z) (r 38 (r 8 (c60 z) (r 42 (c42 z) (c73 z))) (c493 z))) (c53 z)))
lemma c744 : Ban A (8589935624,34363934720) := (r 48 (c722 z) (r 4 (c451 z) (r 39 (c741 z) (r 5 (r 2 (c436 z) (r 1 (r 34 (c742 z) (r 41 (c743 z) (r 43 (c517 z) (r 42 (c522 z) (r 38 (c494 z) (c41 z)))))) (c15 z))) (c394 z)))))
lemma c745 : Ban A (34359738368,11544872091648) := (r 6 (r 7 (c52 z) (c65 z)) (c51 z))
lemma c746 : Ban A (8589935624,4196352) := (r 35 (r 48 (c722 z) (r 2 (c436 z) (r 43 (c512 z) (r 39 (c741 z) (r 41 (r 34 (c499 z) (r 4 (r 9 (r 42 (r 5 (c38 z) (r 6 (r 7 (c52 z) (r 8 (c70 z) (c63 z))) (c45 z))) (c378 z)) (c81 z)) (c490 z))) (c745 z)))))) (c744 z))
lemma c747 : Ban A (4398046511632,9345848836098) := (r 5 (c38 z) (r 6 (r 34 (c74 z) (r 40 (r 7 (c54 z) (r 8 (c70 z) (c63 z))) (c13 z))) (c45 z)))
lemma c748 : Ban A (8589935616,8796097218560) := (r 3 (c746 z) (r 48 (c722 z) (r 56 (c0 z) (r 2 (r 39 (c741 z) (r 37 (r 1 (c16 z) (r 9 (r 4 (r 42 (c747 z) (r 41 (c373 z) (r 34 (c434 z) (r 40 (c456 z) (c13 z))))) (c31 z)) (c81 z))) (c33 z))) (c354 z)))))
lemma c749 : Ban A (18734974458459586560,576460752303425536) := (r 25 (c192 z) (r 26 (r 60 (c206 z) (r 10 (r 22 (c175 z) (r 3 (c746 z) (r 39 (c741 z) (r 4 (r 43 (r 9 (c76 z) (r 48 (c722 z) (r 34 (r 56 (c0 z) (r 2 (r 37 (r 1 (c16 z) (r 35 (c20 z) (r 40 (r 0 (c10 z) (r 32 (c1 z) (r 38 (r 5 (c36 z) (r 41 (r 8 (c66 z) (r 42 (c40 z) (c71 z))) (c49 z))) (c3 z)))) (c441 z)))) (c33 z)) (c354 z))) (c455 z)))) (c748 z)) (c31 z))))) (c87 z))) (c195 z)))
lemma c750 : Ban A (0,36893488147955974144) := (r 32 (c1 z) (r 31 (r 64 (r 30 (c236 z) (r 63 (r 24 (c705 z) (r 23 (r 33 (r 59 (c240 z) (r 61 (r 11 (c700 z) (r 58 (c749 z) (r 25 (r 26 (c196 z) (r 57 (c182 z) (r 27 (r 28 (c210 z) (c219 z)) (c327 z)))) (c187 z)))) (c701 z))) (c704 z)) (c706 z))) (c229 z))) (c688 z)) (c243 z)))
lemma c751 : Ban A (0,36893488147419103232) := (r 29 (r 32 (c1 z) (r 62 (r 57 (c224 z) (r 61 (r 11 (c700 z) (r 28 (c220 z) (r 27 (r 31 (r 64 (r 30 (c236 z) (r 59 (c240 z) (r 60 (c703 z) (r 44 (r 63 (c230 z) (r 24 (r 25 (c188 z) (r 33 (r 26 (c202 z) (c195 z)) (c704 z))) (c185 z))) (c91 z))))) (c688 z)) (c243 z)) (c213 z)))) (c701 z))) (c245 z))) (c750 z))
lemma c752 : Ban A (1116691497056,584115552256) := (r 1 (c12 z) (r 0 (c10 z) (r 32 (c1 z) (r 38 (r 4 (c36 z) (r 2 (r 3 (r 36 (c22 z) (r 55 (c24 z) (c247 z))) (c437 z)) (c15 z))) (c3 z)))))
lemma c753 : Ban A (8813272891488,584115552256) := (r 40 (c752 z) (r 1 (r 4 (c399 z) (r 3 (r 7 (r 8 (c62 z) (r 0 (c6 z) (r 32 (c1 z) (r 38 (r 42 (c42 z) (r 9 (r 37 (c279 z) (c35 z)) (c71 z))) (c3 z))))) (c59 z)) (c31 z))) (c441 z)))
lemma c754 : Ban A (8856222564354,549755814528) := (r 37 (c18 z) (r 3 (r 2 (c14 z) (c508 z)) (c33 z)))
lemma c755 : Ban A (0,720575940664492032) := (r 29 (r 63 (r 30 (c228 z) (r 31 (r 62 (r 65 (c244 z) (c751 z)) (c223 z)) (c235 z))) (c185 z)) (c219 z))
lemma c756 : Ban A (18446744073717941248,576460752387309568) := (r 61 (r 65 (r 27 (c214 z) (r 60 (r 44 (c88 z) (r 28 (c216 z) (r 57 (r 63 (c182 z) (r 29 (r 30 (r 31 (c236 z) (r 32 (c1 z) (r 62 (c224 z) (c242 z)))) (c233 z)) (c231 z))) (c755 z)))) (c205 z))) (c751 z)) (c201 z))
lemma c757 : Ban A (18446744073743107072,67108864) := (r 24 (c188 z) (r 56 (c0 z) (r 58 (c192 z) (r 23 (r 59 (r 30 (c238 z) (r 31 (c240 z) (r 61 (c198 z) (c269 z)))) (c756 z)) (c177 z)))))
lemma c758 : Ban A (144115188352679936,1073741824) := (r 29 (c218 z) (r 63 (c182 z) (c229 z)))
lemma c759 : Ban A (17592462868480,576460753393942528) := (r 57 (c758 z) (r 63 (r 29 (c230 z) (r 31 (r 65 (r 62 (c244 z) (c225 z)) (c751 z)) (c235 z))) (c185 z)))
lemma c760 : Ban A (18482772948071481344,2560) := (r 56 (c0 z) (r 12 (r 58 (c192 z) (r 22 (r 45 (r 48 (c345 z) (r 10 (r 26 (r 27 (c202 z) (r 61 (c196 z) (r 28 (r 60 (c206 z) (r 44 (r 24 (c188 z) (r 23 (r 59 (c194 z) (r 30 (r 63 (c232 z) (r 31 (c236 z) (r 32 (c1 z) (r 62 (c360 z) (c242 z))))) (c759 z))) (c177 z))) (c91 z))) (c211 z)))) (c757 z)) (c79 z))) (c94 z)) (c176 z))) (c93 z)))
lemma c761 : Ban A (18590859270383730688,576460752336979968) := (r 24 (c178 z) (r 58 (c749 z) (c187 z)))
lemma c762 : Ban A (18446744083373228032,33556480) := (r 59 (c238 z) (r 61 (r 31 (c236 z) (r 32 (c1 z) (r 65 (r 28 (c216 z) (r 26 (r 60 (c206 z) (r 44 (r 29 (c226 z) (r 57 (r 23 (c761 z) (r 63 (c232 z) (r 24 (r 56 (c0 z) (r 58 (c190 z) (c177 z))) (c181 z)))) (c219 z))) (c91 z))) (c195 z))) (c243 z)))) (c199 z)))
lemma c763 : Ban A (0,576460753435885568) := (r 61 (r 65 (r 28 (c216 z) (r 31 (r 62 (c244 z) (r 29 (r 44 (r 63 (c230 z) (c181 z)) (c267 z)) (c221 z))) (c235 z))) (c706 z)) (c199 z))
lemma c764 : Ban A (2882303761517117440,1152921504606846976) := (r 26 (c200 z) (r 27 (r 65 (c214 z) (c751 z)) (c205 z)))
lemma c765 : Ban A (18482808132410019840,1115685376) := (r 56 (c0 z) (r 22 (r 48 (c345 z) (r 10 (r 58 (r 24 (c190 z) (r 57 (r 59 (r 31 (c240 z) (r 32 (c1 z) (r 62 (r 29 (c224 z) (r 44 (r 60 (c88 z) (r 61 (c764 z) (r 26 (r 27 (c202 z) (r 28 (c222 z) (c211 z))) (c197 z)))) (c227 z))) (c242 z)))) (c763 z)) (c695 z))) (c177 z)) (c79 z))) (c174 z)))
lemma c766 : Ban A (8589934592,2305843011394732032) := (r 26 (r 27 (c202 z) (r 28 (r 32 (c1 z) (r 62 (r 29 (c220 z) (r 57 (c222 z) (c270 z))) (c242 z))) (c211 z))) (c197 z))
lemma c767 : Ban A (536870912,144115188327514112) := (r 32 (c1 z) (r 63 (r 44 (c230 z) (r 56 (c0 z) (r 22 (c695 z) (c344 z)))) (c185 z)))
lemma c768 : Ban A (19059268884713443328,1107296768) := (r 23 (r 31 (c240 z) (r 61 (r 32 (c1 z) (r 65 (r 28 (c216 z) (r 29 (r 26 (c200 z) (r 27 (c214 z) (r 62 (r 57 (c224 z) (r 24 (r 63 (c180 z) (r 44 (r 60 (r 10 (c88 z) (r 56 (c0 z) (r 58 (c190 z) (r 22 (r 48 (c345 z) (c79 z)) (c176 z))))) (c764 z)) (c233 z))) (c767 z))) (c242 z)))) (c702 z))) (c243 z))) (c766 z))) (c765 z))
lemma c769 : Ban A (18482772948037926912,2560) := (r 25 (c760 z) (r 30 (c762 z) (r 56 (c0 z) (r 12 (r 45 (r 59 (c768 z) (r 61 (r 65 (r 28 (c216 z) (r 23 (r 57 (c761 z) (r 31 (r 62 (c244 z) (c223 z)) (c235 z))) (c765 z))) (c751 z)) (c199 z))) (c94 z)) (c93 z)))))
lemma c770 : Ban A (2305843009213693952,18590859261785407488) := (r 65 (r 28 (c216 z) (r 62 (r 31 (c244 z) (r 59 (r 25 (c198 z) (r 56 (c0 z) (r 29 (r 30 (r 63 (c228 z) (r 22 (r 23 (r 58 (c175 z) (c193 z)) (c183 z)) (c263 z))) (c237 z)) (c219 z)))) (c241 z))) (c223 z))) (c688 z))
lemma c771 : Ban A (9663676416,2305843009247248384) := (r 59 (r 31 (c234 z) (c766 z)) (c199 z))
lemma c772 : Ban A (4611686028627935232,2305843009213696000) := (r 44 (c226 z) (r 60 (r 27 (c208 z) (r 28 (c220 z) (c211 z))) (c91 z)))
lemma c773 : Ban A (9663676416,2449958199437035520) := (r 32 (c1 z) (r 62 (r 29 (c772 z) (r 27 (r 28 (r 65 (c212 z) (c243 z)) (c219 z)) (c270 z))) (c242 z)))
lemma c774 : Ban A (9663676416,18590859261785409536) := (r 61 (c770 z) (r 31 (r 59 (c234 z) (r 26 (r 27 (c202 z) (r 32 (c1 z) (r 65 (r 62 (c244 z) (r 29 (r 44 (c226 z) (r 63 (c228 z) (c302 z))) (c225 z))) (c685 z)))) (c201 z))) (c773 z)))
lemma c775 : Ban A (1729382265768640512,2305843009213693952) := (r 27 (c208 z) (r 65 (r 25 (c264 z) (r 26 (c206 z) (c197 z))) (c215 z)))
lemma c776 : Ban A (8804682956800,18590859261785409548) := (r 61 (c770 z) (r 30 (c774 z) (r 59 (r 31 (r 65 (r 62 (c244 z) (r 28 (r 60 (c775 z) (r 10 (r 48 (c82 z) (r 56 (c0 z) (r 22 (r 29 (r 44 (r 63 (c230 z) (r 23 (r 58 (c175 z) (r 25 (r 27 (c212 z) (r 26 (c194 z) (c205 z))) (c193 z))) (c183 z))) (c91 z)) (c225 z)) (c354 z)))) (c87 z))) (c223 z))) (c685 z)) (c237 z)) (c239 z))))
lemma c777 : Ban A (144115196934225920,20752587083996987392) := (r 29 (c218 z) (r 63 (r 24 (c184 z) (r 25 (r 59 (r 26 (c194 z) (r 60 (c775 z) (r 27 (r 32 (c1 z) (r 62 (c222 z) (r 65 (c212 z) (c245 z)))) (c205 z)))) (c239 z)) (c189 z))) (c229 z)))
lemma c778 : Ban A (4194304,27670116110581104640) := (r 23 (r 58 (c175 z) (c191 z)) (c181 z))
lemma c779 : Ban A (8804951392256,20752587082923247628) := (r 57 (r 30 (r 32 (c1 z) (r 62 (c222 z) (r 31 (r 59 (c234 z) (r 26 (r 60 (c206 z) (r 10 (r 48 (c82 z) (r 56 (c0 z) (r 22 (r 44 (r 63 (c232 z) (r 24 (r 23 (c178 z) (r 25 (r 58 (c186 z) (c357 z)) (c771 z))) (c778 z))) (c91 z)) (c354 z)))) (c87 z))) (c201 z))) (c242 z)))) (c777 z)) (c776 z))
lemma c780 : Ban A (144115188126187520,0) := (r 23 (c178 z) (r 56 (c0 z) (r 58 (c186 z) (c177 z))))
lemma c781 : Ban A (8804682956800,20752587082923247628) := (r 28 (c779 z) (r 27 (r 22 (r 44 (r 26 (c202 z) (r 25 (r 57 (r 24 (c780 z) (r 63 (r 29 (c230 z) (r 30 (c232 z) (r 31 (r 65 (r 62 (c244 z) (c221 z)) (c677 z)) (c237 z)))) (c778 z))) (c776 z)) (c197 z))) (c608 z)) (c481 z)) (c211 z)))
lemma c782 : Ban A (2305843009213693952,18446744073726328832) := (r 25 (r 26 (c196 z) (r 65 (r 27 (c214 z) (r 32 (c1 z) (r 28 (c216 z) (r 59 (c198 z) (r 31 (r 62 (c244 z) (r 29 (r 30 (r 44 (c226 z) (r 56 (c0 z) (r 22 (r 63 (c228 z) (c778 z)) (c344 z)))) (c239 z)) (c221 z))) (c241 z)))))) (c619 z))) (c189 z))
lemma c783 : Ban A (2449958197289550848,18446744075857035264) := (r 32 (c1 z) (r 62 (r 29 (c224 z) (r 59 (r 60 (r 44 (c88 z) (r 24 (r 63 (c184 z) (c231 z)) (c782 z))) (c764 z)) (c241 z))) (c242 z)))
lemma c784 : Ban A (8804682956800,7696581397128) := (r 56 (c0 z) (r 12 (r 2 (c731 z) (r 36 (r 55 (r 64 (c769 z) (r 61 (r 24 (r 57 (r 23 (c178 z) (r 22 (r 45 (r 48 (c345 z) (r 10 (r 58 (r 31 (r 30 (c361 z) (r 63 (c184 z) (r 44 (r 59 (r 60 (c88 z) (c764 z)) (c239 z)) (c233 z)))) (c783 z)) (c177 z)) (c79 z))) (c94 z)) (c174 z))) (c776 z)) (c782 z)) (c781 z))) (c25 z)) (c23 z))) (c93 z)))
lemma c785 : Ban A (8821862825984,2748779071488) := (r 6 (r 5 (r 35 (r 7 (c52 z) (r 8 (r 9 (c68 z) (r 1 (c754 z) (r 42 (c72 z) (r 40 (c56 z) (r 3 (r 2 (r 36 (c22 z) (r 0 (r 38 (c4 z) (r 55 (c24 z) (c303 z))) (c9 z))) (c507 z)) (c784 z)))))) (c61 z))) (c753 z)) (c49 z)) (c51 z))
lemma c786 : Ban A (9371618639880,2199023256580) := (r 4 (c30 z) (r 37 (c32 z) (r 35 (r 9 (r 42 (c74 z) (r 5 (r 1 (r 0 (c6 z) (r 48 (c80 z) (r 6 (c44 z) (c312 z)))) (c17 z)) (c39 z))) (c509 z)) (c21 z))))
lemma c787 : Ban A (36029449853992962,8) := (r 37 (c18 z) (r 4 (c246 z) (c29 z)))
lemma c788 : Ban A (566935683074,4398046511116) := (r 55 (r 36 (r 35 (c787 z) (r 37 (r 4 (c34 z) (r 5 (r 6 (c44 z) (r 40 (c12 z) (c57 z))) (c39 z))) (c21 z))) (c23 z)) (c25 z))
lemma c789 : Ban A (44555994927104,2199023256580) := (r 3 (c786 z) (r 36 (r 55 (r 48 (c345 z) (r 9 (r 8 (c68 z) (r 7 (r 42 (c74 z) (r 1 (c788 z) (r 35 (r 37 (r 4 (c34 z) (r 38 (r 0 (c341 z) (r 40 (c58 z) (c9 z))) (c41 z))) (c17 z)) (c15 z)))) (c61 z))) (c79 z))) (c25 z)) (c23 z)))
lemma c790 : Ban A (609885356036,2199023255560) := (r 37 (c20 z) (r 4 (r 5 (c428 z) (r 6 (r 40 (c56 z) (r 7 (c52 z) (r 8 (r 42 (c72 z) (c731 z)) (c61 z)))) (c47 z))) (c29 z)))
lemma c791 : Ban A (4415226380292,2233382993928) := (r 8 (c72 z) (r 7 (r 40 (c728 z) (r 1 (r 0 (c6 z) (r 32 (c1 z) (r 37 (c16 z) (r 4 (r 38 (c40 z) (c3 z)) (c29 z))))) (c441 z))) (c61 z)))
lemma c792 : Ban A (9363028705286,4432406249480) := (r 37 (c16 z) (r 4 (r 40 (c12 z) (r 6 (r 7 (r 8 (c62 z) (r 9 (r 38 (c271 z) (r 41 (c64 z) (c366 z))) (c71 z))) (c59 z)) (c57 z))) (c29 z)))
lemma c793 : Ban A (9371618639876,2199023256584) := (r 35 (c790 z) (r 42 (c791 z) (r 1 (c792 z) (r 37 (r 4 (c34 z) (r 5 (r 6 (c44 z) (r 7 (r 8 (c62 z) (r 9 (r 48 (c80 z) (r 0 (r 38 (c4 z) (c41 z)) (c290 z))) (c71 z))) (c53 z))) (c39 z))) (c19 z)))))
lemma c794 : Ban A (44555994927104,2199023256576) := (r 2 (r 3 (r 48 (c349 z) (r 9 (r 8 (c68 z) (r 7 (r 37 (c32 z) (r 4 (c30 z) (r 42 (c74 z) (r 5 (r 6 (c44 z) (r 35 (r 38 (r 0 (c4 z) (r 1 (c430 z) (r 40 (c58 z) (c9 z)))) (c41 z)) (c429 z))) (c39 z))))) (c61 z))) (c79 z))) (c793 z)) (c789 z))
lemma c795 : Ban A (2305887565221203968,18446746272732807168) := (r 57 (r 23 (c178 z) (r 56 (c0 z) (r 22 (r 10 (r 25 (c780 z) (r 58 (r 31 (r 30 (c361 z) (r 63 (c184 z) (r 44 (r 59 (r 60 (c88 z) (c764 z)) (c239 z)) (c233 z)))) (c783 z)) (c193 z))) (c794 z)) (c174 z)))) (c770 z))
lemma c796 : Ban A (2305851831093297152,2199023257600) := (r 56 (c0 z) (r 39 (r 12 (r 45 (r 64 (r 58 (c190 z) (r 22 (r 10 (r 25 (c188 z) (r 30 (c762 z) (r 63 (c705 z) (r 44 (r 60 (c88 z) (r 65 (r 28 (c216 z) (r 23 (r 57 (c178 z) (r 62 (r 31 (c244 z) (r 59 (c764 z) (c235 z))) (c223 z))) (c177 z))) (c751 z))) (c233 z))))) (c794 z)) (c176 z))) (c795 z)) (c94 z)) (c93 z)) (c785 z)))
lemma c797 : Ban A (2305843009217889280,9223372037945294848) := (r 23 (r 58 (c175 z) (r 25 (r 26 (c196 z) (r 44 (r 60 (c88 z) (r 27 (r 65 (c214 z) (c751 z)) (c205 z))) (c233 z))) (c187 z))) (c181 z))
lemma c798 : Ban A (11529215046068469760,1152921505680590848) := (r 59 (c764 z) (r 31 (r 44 (r 29 (c230 z) (r 65 (r 28 (c216 z) (r 62 (c244 z) (c221 z))) (c750 z))) (c91 z)) (c235 z)))
lemma c799 : Ban A (2305843017807823872,1090521088) := (r 63 (r 60 (r 26 (c206 z) (r 64 (r 25 (c757 z) (r 59 (r 31 (c240 z) (r 32 (c1 z) (r 44 (c88 z) (r 29 (r 27 (c208 z) (r 57 (r 62 (c224 z) (c242 z)) (c767 z))) (c227 z))))) (c195 z))) (c782 z))) (c798 z)) (c797 z))
lemma c800 : Ban A (2305843567559443456,2199040034816) := (r 22 (r 30 (r 64 (r 25 (r 26 (c196 z) (c757 z)) (c762 z)) (c782 z)) (c799 z)) (c733 z))
lemma c801 : Ban A (2305851831076519936,2199023257600) := (r 24 (c796 z) (r 39 (r 10 (c800 z) (r 56 (c0 z) (r 12 (r 45 (r 22 (c794 z) (r 23 (r 65 (r 28 (c216 z) (r 58 (r 64 (r 25 (c192 z) (r 60 (r 26 (c206 z) (r 59 (r 30 (c238 z) (r 29 (r 27 (c208 z) (r 57 (r 31 (c240 z) (r 32 (c1 z) (r 62 (c224 z) (c242 z)))) (c767 z))) (c702 z))) (c195 z))) (c87 z))) (c782 z)) (c176 z))) (c751 z)) (c174 z))) (c94 z)) (c93 z)))) (c785 z)))
lemma c802 : Ban A (1152921513196781568,2305843009213693952) := (r 26 (c206 z) (r 27 (c208 z) (r 28 (r 59 (c775 z) (c201 z)) (c211 z))))
lemma c803 : Ban A (17592223793152,23058430092405374976) := (r 29 (r 63 (c230 z) (r 24 (r 57 (c780 z) (c223 z)) (c778 z))) (c221 z))
lemma c804 : Ban A (8627683328,2305843009280804864) := (r 60 (c802 z) (r 10 (r 64 (c757 z) (r 44 (r 27 (r 65 (r 28 (c212 z) (r 62 (r 31 (c244 z) (r 30 (r 57 (r 24 (c780 z) (r 63 (c232 z) (c778 z))) (c773 z)) (c237 z))) (c803 z))) (c701 z)) (c205 z)) (c91 z))) (c87 z)))
lemma c805 : Ban A (17592190238720,19023204826029752320) := (r 30 (r 63 (c232 z) (c778 z)) (c239 z))
lemma c806 : Ban A (17592492228608,576460752320200704) := (r 56 (c0 z) (r 64 (r 58 (c192 z) (r 23 (r 30 (r 63 (c232 z) (r 31 (c236 z) (r 32 (c1 z) (r 62 (c360 z) (c242 z))))) (c759 z)) (c177 z))) (c805 z)))
lemma c807 : Ban A (8627683328,2305843009213696000) := (r 26 (r 27 (c202 z) (r 28 (r 60 (c802 z) (r 44 (r 59 (c194 z) (r 24 (r 64 (c188 z) (r 30 (r 57 (c780 z) (c774 z)) (c239 z))) (c806 z))) (c91 z))) (c211 z))) (c804 z))
lemma c808 : Ban A (8821862825984,2199023257600) := (r 39 (r 61 (c801 z) (r 60 (c802 z) (r 10 (r 22 (r 25 (c807 z) (r 31 (r 59 (r 64 (c240 z) (r 58 (r 23 (c175 z) (r 30 (c771 z) (r 26 (r 27 (c202 z) (r 28 (r 57 (c777 z) (r 65 (r 62 (c244 z) (r 29 (r 44 (r 63 (c230 z) (c183 z)) (c91 z)) (c225 z))) (c751 z))) (c211 z))) (c197 z)))) (c193 z))) (c199 z)) (c766 z))) (c733 z)) (c87 z)))) (c785 z))
lemma c809 : Ban A (8594128896,18590859262892705792) := (r 61 (c770 z) (r 60 (c802 z) (r 44 (r 58 (r 23 (c175 z) (r 63 (r 29 (c230 z) (r 31 (r 65 (r 62 (c244 z) (c225 z)) (c685 z)) (c237 z))) (c183 z))) (c193 z)) (c91 z))))
lemma c810 : Ban A (18446744082299486208,2305843009247248384) := (r 59 (r 31 (c240 z) (c766 z)) (c199 z))
lemma c811 : Ban A (325515575562248,512) := (r 2 (c349 z) (c509 z))
lemma c812 : Ban A (46755018182656,1024) := (r 11 (c92 z) (r 6 (c50 z) (r 7 (c64 z) (r 35 (r 8 (c66 z) (r 40 (r 4 (c423 z) (r 5 (c48 z) (r 42 (r 9 (c74 z) (r 48 (r 3 (c811 z) (r 37 (r 2 (c20 z) (r 36 (r 14 (c116 z) (r 15 (c118 z) (r 55 (r 21 (c169 z) (r 53 (c172 z) (r 56 (c0 z) (c342 z)))) (c25 z)))) (c23 z))) (c29 z))) (c79 z))) (c39 z)))) (c55 z))) (c53 z)))))
lemma c813 : Ban A (10995116277760,549755814928) := (r 5 (r 35 (c392 z) (c406 z)) (c394 z))
lemma c814 : Ban A (11012296146944,584115553280) := (r 7 (c64 z) (r 40 (r 0 (c10 z) (r 4 (r 1 (c399 z) (r 5 (c406 z) (r 32 (c1 z) (r 38 (r 42 (c40 z) (r 8 (c66 z) (r 9 (r 48 (c80 z) (c314 z)) (c71 z)))) (c3 z))))) (c813 z))) (c59 z)))
lemma c815 : Ban A (8856222564864,1649267442720) := (r 42 (c74 z) (r 38 (r 0 (c4 z) (r 1 (r 2 (c14 z) (r 37 (c18 z) (r 48 (c80 z) (c331 z)))) (c9 z))) (c43 z)))
lemma c816 : Ban A (46205262368768,1024) := (r 11 (c92 z) (r 39 (c812 z) (r 35 (r 7 (c64 z) (r 4 (r 6 (r 5 (c46 z) (r 40 (c56 z) (r 9 (c815 z) (r 48 (r 3 (c811 z) (r 37 (r 2 (c20 z) (r 36 (r 14 (c116 z) (r 15 (c118 z) (r 55 (r 21 (c169 z) (r 53 (c172 z) (r 56 (c0 z) (c342 z)))) (c25 z)))) (c23 z))) (c33 z))) (c79 z))))) (c460 z)) (c813 z))) (c814 z))))
lemma c817 : Ban A (8976481649680,1073743872) := (r 2 (c20 z) (r 3 (c28 z) (r 36 (r 55 (r 9 (c76 z) (r 64 (c769 z) (r 61 (r 24 (r 57 (r 63 (c184 z) (r 44 (r 59 (r 60 (c88 z) (c764 z)) (c239 z)) (c233 z))) (c776 z)) (c782 z)) (c781 z)))) (c25 z)) (c23 z))))
lemma c818 : Ban A (2305843009213694976,18446744074783293440) := (r 59 (r 60 (r 44 (c88 z) (r 24 (r 57 (r 63 (c184 z) (c233 z)) (c770 z)) (c782 z))) (c764 z)) (c239 z))
lemma c819 : Ban A (8594129920,18446744074783295488) := (r 61 (c818 z) (r 25 (c807 z) (r 26 (r 27 (c202 z) (r 28 (r 57 (c777 z) (c809 z)) (c211 z))) (c197 z))))
lemma c820 : Ban A (18446744082303680512,2305843009213696000) := (r 25 (c807 z) (c810 z))
lemma c821 : Ban A (8821867020288,1073743872) := (r 56 (c0 z) (r 45 (r 12 (r 41 (r 10 (r 64 (r 61 (r 24 (r 63 (c705 z) (r 44 (r 60 (c88 z) (r 65 (r 28 (c216 z) (r 58 (c190 z) (r 23 (r 57 (c178 z) (r 62 (r 31 (c244 z) (r 59 (c764 z) (c235 z))) (c223 z))) (c177 z)))) (c751 z))) (c233 z))) (c799 z)) (c820 z)) (c819 z)) (c816 z)) (c808 z)) (c93 z)) (c94 z)))
lemma c822 : Ban A (21040817468210151424,2048) := (r 24 (c190 z) (r 59 (r 26 (c200 z) (r 60 (r 27 (c208 z) (r 25 (c192 z) (r 57 (r 31 (c240 z) (r 32 (c1 z) (r 62 (c224 z) (c242 z)))) (c767 z)))) (c764 z))) (c749 z)))
lemma c823 : Ban A (2594073393963728896,1073743872) := (r 65 (r 28 (c216 z) (r 29 (r 64 (c822 z) (r 24 (r 57 (c178 z) (c770 z)) (c782 z))) (c702 z))) (c751 z))
lemma c824 : Ban A (8821862825984,1073743872) := (r 41 (r 7 (c64 z) (r 22 (c821 z) (r 56 (c0 z) (r 23 (r 58 (r 61 (c823 z) (r 60 (c802 z) (r 10 (r 3 (c746 z) (r 39 (c741 z) (r 37 (r 4 (r 35 (c817 z) (r 40 (r 0 (c10 z) (r 32 (c1 z) (r 8 (c66 z) (r 9 (c76 z) (r 42 (r 38 (c40 z) (c3 z)) (c71 z)))))) (c59 z))) (c31 z)) (c33 z)))) (c87 z)))) (c176 z)) (c174 z))))) (c808 z))
lemma c825 : Ban A (8821862825984,2305843009213696000) := (r 32 (c1 z) (r 60 (c802 z) (r 10 (r 30 (r 25 (r 22 (c807 z) (r 3 (c746 z) (r 39 (c741 z) (r 4 (r 41 (r 8 (c66 z) (r 9 (c76 z) (r 42 (r 38 (c40 z) (r 0 (r 7 (c64 z) (r 56 (c0 z) (r 58 (r 64 (c192 z) (r 2 (r 37 (r 35 (c20 z) (r 40 (c10 z) (c59 z))) (c33 z)) (c781 z))) (c176 z)))) (c3 z))) (c71 z)))) (c808 z)) (c31 z))))) (c771 z)) (c824 z)) (c87 z))))
lemma c826 : Ban A (2305843018877370368,1152921504606849024) := (r 44 (r 29 (c226 z) (r 65 (r 28 (c216 z) (r 62 (r 31 (c244 z) (r 10 (r 57 (r 64 (r 25 (r 27 (c214 z) (r 26 (c196 z) (c205 z))) (c762 z)) (c783 z)) (c219 z)) (c87 z))) (c221 z))) (c750 z))) (c91 z))
lemma c827 : Ban A (144124009938681856,33556480) := (r 30 (r 61 (r 60 (r 26 (c206 z) (r 59 (r 31 (c234 z) (r 64 (c762 z) (r 10 (c783 z) (r 56 (c0 z) (r 45 (r 12 (r 41 (r 22 (c816 z) (r 24 (r 23 (c178 z) (c174 z)) (c782 z))) (c808 z)) (c93 z)) (c94 z)))))) (c195 z))) (c826 z)) (c825 z)) (c824 z))
lemma c828 : Ban A (144124009938681856,2048) := (r 25 (r 61 (r 26 (c196 z) (r 24 (c780 z) (r 64 (r 10 (c757 z) (r 56 (c0 z) (r 45 (r 12 (r 41 (r 22 (c816 z) (r 58 (c192 z) (c176 z))) (c808 z)) (c93 z)) (c94 z)))) (c782 z)))) (c825 z)) (c827 z))
lemma c829 : Ban A (8821862825984,2048) := (r 30 (r 57 (c828 z) (r 61 (r 65 (r 28 (c216 z) (r 29 (r 63 (c228 z) (r 24 (r 64 (r 25 (c188 z) (r 60 (r 26 (c206 z) (r 59 (c238 z) (c195 z))) (c826 z))) (c770 z)) (c185 z))) (c219 z))) (c751 z)) (c825 z))) (c824 z))
lemma c830 : Ban A (17592186044416,144115188361068544) := (r 29 (r 63 (c230 z) (c185 z)) (c219 z))
lemma c831 : Ban A (318866966188544,13743895347208) := (r 11 (c92 z) (r 37 (r 4 (r 2 (c373 z) (r 36 (r 14 (c116 z) (r 15 (c118 z) (r 55 (r 21 (c169 z) (r 53 (c172 z) (r 56 (c0 z) (c342 z)))) (c25 z)))) (c23 z))) (c31 z)) (c33 z)))
lemma c832 : Ban A (316685122802176,9345848836096) := (r 8 (c68 z) (r 41 (r 42 (c74 z) (r 3 (r 2 (c349 z) (r 35 (c378 z) (r 1 (r 37 (r 4 (c28 z) (r 5 (r 6 (c46 z) (r 40 (c12 z) (c57 z))) (c39 z))) (c21 z)) (c15 z)))) (c831 z))) (c67 z)))
lemma c833 : Ban A (2757369004160,4398046511104) := (r 5 (c48 z) (r 38 (r 0 (c4 z) (r 6 (c50 z) (r 4 (r 37 (c34 z) (r 35 (r 40 (c58 z) (r 1 (r 2 (c14 z) (r 3 (c30 z) (r 36 (r 55 (c246 z) (c25 z)) (c23 z)))) (c9 z))) (c374 z))) (c39 z)))) (c43 z)))
lemma c834 : Ban A (20752587091513180160,4196352) := (r 56 (c0 z) (r 23 (r 58 (r 25 (c192 z) (r 30 (c762 z) (c823 z))) (c176 z)) (c174 z)))
lemma c835 : Ban A (35210146091008,8796093023232) := (r 9 (r 48 (r 39 (r 42 (c74 z) (r 8 (c68 z) (r 7 (r 41 (c833 z) (c67 z)) (c63 z)))) (c832 z)) (c83 z)) (c77 z))
lemma c836 : Ban A (2199023255744,9380208574464) := (r 5 (c46 z) (r 8 (c60 z) (r 40 (c54 z) (c253 z))))
lemma c837 : Ban A (20752587082956801024,0) := (r 26 (c196 z) (c757 z))
lemma c838 : Ban A (20752587108693049344,2048) := (r 22 (r 43 (c829 z) (r 56 (c0 z) (r 12 (r 45 (r 10 (r 25 (c837 z) (r 30 (c762 z) (r 24 (r 63 (c705 z) (r 44 (r 60 (c88 z) (r 65 (r 28 (c216 z) (r 58 (c190 z) (r 23 (r 57 (c178 z) (r 62 (r 31 (c244 z) (r 59 (c764 z) (c235 z))) (c223 z))) (c177 z)))) (c751 z))) (c233 z))) (c799 z)))) (c835 z)) (c94 z)) (c93 z)))) (c834 z))
lemma c839 : Ban A (18446744099479355392,2048) := (r 61 (c838 z) (r 25 (r 22 (c820 z) (r 56 (c0 z) (r 58 (c192 z) (c176 z)))) (c810 z)))
lemma c840 : Ban A (9667870720,2305843009213696000) := (r 25 (c807 z) (c771 z))
lemma c841 : Ban A (8589935616,18446752869802575872) := (r 22 (r 30 (r 61 (r 24 (r 57 (r 23 (c178 z) (r 56 (c0 z) (r 31 (r 58 (c361 z) (c177 z)) (c783 z)))) (c770 z)) (c782 z)) (c840 z)) (c819 z)) (c748 z))
lemma c842 : Ban A (25769803776,2048) := (r 64 (c839 z) (r 43 (c829 z) (r 10 (c841 z) (r 56 (c0 z) (r 12 (r 45 (r 22 (c835 z) (r 23 (r 60 (r 61 (r 24 (r 57 (c178 z) (c770 z)) (c782 z)) (c802 z)) (c87 z)) (c174 z))) (c94 z)) (c93 z))))))
lemma c843 : Ban A (16777216,4194304) := (r 56 (c0 z) (r 58 (r 25 (c186 z) (r 23 (r 57 (c178 z) (r 63 (c180 z) (r 64 (c190 z) (c263 z)))) (c174 z))) (c176 z)))
lemma c844 : Ban A (8589934592,37750784) := (r 24 (c843 z) (r 64 (r 61 (r 56 (c0 z) (r 23 (r 58 (r 30 (c762 z) (c823 z)) (c176 z)) (c174 z))) (c810 z)) (c189 z)))
lemma c845 : Ban A (8589934592,4196352) := (r 24 (c843 z) (r 25 (r 56 (c0 z) (r 58 (r 64 (c192 z) (r 61 (c782 z) (r 60 (c802 z) (r 10 (r 43 (r 9 (c76 z) (r 48 (c722 z) (r 3 (c746 z) (r 39 (c741 z) (r 4 (r 34 (c842 z) (c455 z)) (c31 z)))))) (c748 z)) (c87 z))))) (c176 z))) (c844 z)))
lemma c846 : Ban A (8589934592,2305843009213696000) := (r 22 (r 25 (c807 z) (r 64 (c810 z) (r 60 (c802 z) (r 10 (r 30 (c840 z) (c819 z)) (c87 z))))) (c845 z))
lemma c847 : Ban A (171798691904,17179869184) := (r 1 (c18 z) (r 40 (c56 z) (c13 z)))
lemma c848 : Ban A (8796093022208,566935683080) := (r 32 (c1 z) (r 4 (r 42 (r 38 (c40 z) (r 0 (r 5 (c38 z) (r 41 (r 7 (c64 z) (r 6 (r 37 (r 35 (c847 z) (r 40 (r 1 (c8 z) (r 8 (c66 z) (r 9 (r 2 (c281 z) (c15 z)) (c69 z)))) (c59 z))) (c33 z)) (c45 z))) (c49 z))) (c3 z))) (c515 z)) (c31 z)))
lemma c849 : Ban A (8796093022208,601295422464) := (r 32 (c1 z) (r 3 (r 41 (r 4 (r 42 (r 38 (c40 z) (r 0 (r 37 (c28 z) (r 1 (r 7 (c64 z) (r 40 (c8 z) (c59 z))) (c19 z))) (c3 z))) (c401 z)) (c813 z)) (c521 z)) (c848 z)))
lemma c850 : Ban A (8830452760592,566935683072) := (r 32 (c1 z) (r 42 (r 38 (c40 z) (r 0 (r 5 (c38 z) (r 6 (r 40 (c56 z) (r 1 (r 41 (r 8 (c66 z) (r 9 (c273 z) (c69 z))) (c49 z)) (c13 z))) (c45 z))) (c3 z))) (c515 z)))
lemma c851 : Ban A (8804682956800,566935684096) := (r 35 (r 4 (c850 z) (r 42 (r 41 (c813 z) (c511 z)) (c401 z))) (c849 z))
lemma c852 : Ban A (11003706212352,17179870208) := (r 39 (r 6 (c50 z) (r 7 (c64 z) (r 35 (c416 z) (c53 z)))) (c851 z))
lemma c853 : Ban A (43989055049728,51547997184) := (r 11 (c92 z) (r 39 (r 7 (c419 z) (r 41 (c852 z) (r 3 (c521 z) (r 42 (r 37 (r 4 (c34 z) (r 5 (c414 z) (r 38 (r 0 (c4 z) (r 1 (r 2 (c16 z) (r 36 (r 8 (r 9 (c70 z) (r 48 (r 14 (c116 z) (r 15 (c118 z) (r 56 (c0 z) (r 22 (r 55 (r 21 (c169 z) (r 53 (c172 z) (c342 z))) (c25 z)) (c174 z))))) (c79 z))) (c61 z)) (c23 z))) (c7 z))) (c37 z)))) (c724 z)) (c401 z))))) (c849 z)))
lemma c854 : Ban A (43989055049728,17188258816) := (r 39 (r 42 (r 5 (c414 z) (r 41 (c852 z) (r 6 (r 35 (r 40 (c56 z) (r 1 (r 4 (r 2 (c725 z) (r 3 (c30 z) (r 36 (r 55 (c246 z) (c25 z)) (c23 z)))) (c510 z)) (c13 z))) (c853 z)) (c47 z)))) (c401 z)) (c851 z))
lemma c855 : Ban A (558345748624,6614249635840) := (r 5 (c428 z) (r 6 (r 3 (c30 z) (r 37 (c34 z) (r 38 (r 0 (c4 z) (r 40 (c54 z) (c11 z))) (c366 z)))) (c47 z)))
lemma c856 : Ban A (316659352997890,24) := (r 11 (c92 z) (r 37 (r 2 (c16 z) (r 36 (r 14 (c116 z) (r 15 (c118 z) (r 55 (r 21 (c169 z) (r 53 (c172 z) (r 56 (c0 z) (c342 z)))) (c25 z)))) (c23 z))) (c29 z)))
lemma c857 : Ban A (317217698746496,6614249635840) := (r 4 (c855 z) (r 38 (r 0 (c4 z) (r 1 (r 3 (r 2 (c349 z) (r 40 (r 35 (c58 z) (r 37 (c32 z) (c21 z))) (c11 z))) (c856 z)) (c7 z))) (c41 z)))
lemma c858 : Ban A (316659352997912,34359738368) := (r 2 (c349 z) (r 37 (c28 z) (c21 z)))
lemma c859 : Ban A (316667942932992,11012296146944) := (r 11 (c92 z) (r 7 (r 8 (r 42 (c70 z) (r 39 (c857 z) (r 6 (r 40 (c54 z) (r 1 (r 35 (c52 z) (r 0 (r 38 (c4 z) (r 4 (r 3 (c858 z) (r 37 (r 2 (c16 z) (r 36 (r 14 (c116 z) (r 15 (c118 z) (r 55 (r 21 (c169 z) (r 53 (c172 z) (r 56 (c0 z) (c342 z)))) (c25 z)))) (c23 z))) (c33 z))) (c41 z))) (c11 z))) (c13 z))) (c51 z)))) (c67 z)) (c65 z)))
lemma c860 : Ban A (318866966188560,9380208574464) := (r 32 (c1 z) (r 3 (c858 z) (r 42 (r 38 (c40 z) (r 0 (r 1 (r 5 (c38 z) (r 8 (c70 z) (r 40 (c8 z) (c253 z)))) (c747 z)) (c3 z))) (c831 z))))
lemma c861 : Ban A (316667942933008,8847632629760) := (r 41 (r 39 (r 37 (c34 z) (r 6 (c50 z) (r 40 (r 7 (r 8 (c60 z) (r 42 (r 3 (c858 z) (c382 z)) (c73 z))) (c53 z)) (c57 z)))) (c860 z)) (c859 z))
lemma c862 : Ban A (6631429505552,8813272891392) := (r 8 (c70 z) (r 7 (r 40 (c58 z) (r 1 (r 2 (c14 z) (r 5 (c38 z) (r 6 (c52 z) (r 39 (r 38 (c40 z) (r 3 (c385 z) (r 36 (r 55 (c246 z) (c25 z)) (c23 z)))) (c45 z))))) (c13 z))) (c63 z)))
lemma c863 : Ban A (2791728742416,4415226380288) := (r 5 (c48 z) (r 38 (r 0 (c4 z) (r 1 (r 2 (c14 z) (r 3 (c30 z) (r 36 (r 55 (c246 z) (c25 z)) (c23 z)))) (c7 z))) (c43 z)))
lemma c864 : Ban A (316667942933008,8813272891392) := (r 35 (r 41 (r 42 (c862 z) (r 39 (c863 z) (r 3 (r 2 (c349 z) (c377 z)) (c831 z)))) (c859 z)) (c861 z))
lemma c865 : Ban A (316667942932992,13211319402496) := (r 4 (c864 z) (r 5 (r 41 (r 6 (c46 z) (r 8 (r 7 (c60 z) (r 35 (r 3 (r 2 (c349 z) (c378 z)) (c371 z)) (c53 z))) (c73 z))) (c859 z)) (c39 z)))
lemma c866 : Ban A (2241972928648,17179869200) := (r 40 (c58 z) (r 1 (r 37 (c18 z) (r 39 (c489 z) (c35 z))) (c13 z)))
lemma c867 : Ban A (323265012699272,8813272891408) := (r 35 (c866 z) (r 2 (c349 z) (r 37 (r 39 (c32 z) (r 6 (c836 z) (r 40 (r 0 (c467 z) (r 32 (c1 z) (r 5 (r 38 (c42 z) (c3 z)) (c394 z)))) (c57 z)))) (c21 z))))
lemma c868 : Ban A (8589934592,50333696) := (r 64 (r 61 (r 34 (c838 z) (r 30 (c762 z) (r 22 (r 10 (c799 z) (r 58 (r 23 (c823 z) (r 56 (c0 z) (r 12 (r 45 (r 43 (c854 z) (r 9 (r 48 (r 42 (r 8 (c70 z) (r 7 (r 41 (r 4 (c864 z) (r 3 (c867 z) (r 1 (c856 z) (r 40 (r 0 (r 2 (r 39 (r 5 (c48 z) (r 35 (c58 z) (c739 z))) (c31 z)) (c467 z)) (c7 z)) (c13 z))))) (c859 z)) (c63 z))) (c865 z)) (c83 z)) (c77 z))) (c94 z)) (c93 z)))) (c187 z))) (c834 z)))) (c810 z)) (c189 z))
lemma c869 : Ban A (18446744082299486208,3100) := (r 36 (r 55 (r 9 (r 60 (r 61 (r 34 (c838 z) (r 56 (c0 z) (r 12 (r 22 (r 45 (r 48 (c345 z) (r 43 (r 39 (r 42 (r 5 (c414 z) (r 38 (r 0 (c341 z) (r 41 (c852 z) (r 6 (r 8 (c70 z) (r 40 (c442 z) (c11 z))) (c47 z)))) (c37 z))) (c401 z)) (c31 z)) (c83 z))) (c94 z)) (c834 z)) (c93 z)))) (c802 z)) (c87 z)) (c769 z)) (c25 z)) (c23 z))
lemma c870 : Ban A (18446744082299486208,3096) := (r 2 (r 37 (r 1 (c16 z) (r 60 (r 61 (r 34 (c838 z) (r 0 (r 38 (c4 z) (r 5 (r 39 (r 41 (c48 z) (r 6 (c44 z) (r 35 (c20 z) (r 7 (r 42 (r 43 (c413 z) (r 8 (r 9 (c70 z) (c77 z)) (c67 z))) (c41 z)) (c53 z))))) (c31 z)) (c37 z))) (c7 z))) (c802 z)) (c87 z))) (c29 z)) (c869 z))
lemma c871 : Ban A (35192966221840,8813272892416) := (r 9 (r 48 (c864 z) (c83 z)) (c77 z))
lemma c872 : Ban A (8804682956928,17179870208) := (r 39 (r 8 (c62 z) (r 42 (r 5 (c413 z) (r 41 (c64 z) (r 6 (r 35 (c52 z) (c419 z)) (c47 z)))) (c73 z))) (c851 z))
lemma c873 : Ban A (18446744082299486208,3080) := (r 4 (r 56 (c0 z) (r 12 (r 45 (r 60 (r 61 (r 22 (r 34 (c838 z) (r 43 (r 7 (c872 z) (r 39 (r 37 (c34 z) (r 42 (r 35 (r 5 (c38 z) (r 41 (c852 z) (r 6 (r 2 (c725 z) (r 1 (r 36 (r 55 (c246 z) (c25 z)) (c23 z)) (c17 z))) (c47 z)))) (c724 z)) (c401 z))) (c848 z))) (c871 z))) (c834 z)) (c802 z)) (c87 z)) (c94 z)) (c93 z))) (c870 z))
lemma c874 : Ban A (8839042695176,17179870208) := (r 39 (r 42 (r 5 (c414 z) (r 4 (c30 z) (r 41 (c852 z) (c510 z)))) (c401 z)) (c851 z))
lemma c875 : Ban A (35192966221832,8813272892416) := (r 9 (r 48 (r 42 (r 41 (r 4 (c864 z) (r 7 (c867 z) (r 8 (c70 z) (c63 z)))) (c859 z)) (c865 z)) (c83 z)) (c77 z))
lemma c876 : Ban A (8589934592,16779264) := (r 34 (c842 z) (r 25 (r 61 (r 64 (r 10 (c837 z) (r 3 (r 56 (c0 z) (r 12 (r 45 (r 22 (r 43 (r 39 (r 42 (r 5 (c414 z) (r 4 (c30 z) (r 35 (c874 z) (r 41 (c852 z) (c519 z))))) (c401 z)) (c851 z)) (c875 z)) (c845 z)) (c94 z)) (c93 z))) (c873 z))) (c782 z)) (c846 z)) (c868 z)))
lemma c877 : Ban A (8839042695168,2216203125760) := (r 42 (r 4 (r 5 (c38 z) (r 6 (r 40 (c56 z) (r 1 (r 2 (c725 z) (r 3 (c874 z) (r 36 (r 39 (r 55 (c246 z) (c25 z)) (c850 z)) (c23 z)))) (c13 z))) (c47 z))) (c511 z)) (c401 z))
lemma c878 : Ban A (35227325960192,2216203125760) := (r 43 (c877 z) (r 48 (r 9 (c859 z) (c77 z)) (c83 z)))
lemma c879 : Ban A (35227325960192,17179870208) := (r 41 (r 43 (c852 z) (r 3 (c875 z) (r 48 (r 4 (c871 z) (r 1 (c856 z) (r 40 (r 7 (c58 z) (r 8 (r 9 (r 42 (c70 z) (c371 z)) (c77 z)) (c63 z))) (c13 z)))) (c83 z)))) (c878 z))
lemma c880 : Ban A (18446744082299487232,2048) := (r 24 (r 25 (c188 z) (r 61 (r 30 (c762 z) (r 63 (c705 z) (r 44 (r 60 (c88 z) (r 65 (r 28 (c216 z) (r 56 (c0 z) (r 58 (c190 z) (r 23 (r 57 (c178 z) (r 62 (r 31 (c244 z) (r 59 (c764 z) (c235 z))) (c223 z))) (c177 z))))) (c751 z))) (c233 z)))) (c810 z))) (c876 z))
lemma c881 : Ban A (8589935616,2048) := (r 24 (r 64 (c880 z) (r 22 (r 30 (r 61 (r 57 (r 25 (c780 z) (r 58 (r 31 (c361 z) (c783 z)) (c193 z))) (c770 z)) (c840 z)) (c819 z)) (c845 z))) (c876 z))
lemma c882 : Ban A (48387105755136,17179870208) := (r 41 (c852 z) (r 35 (c877 z) (r 7 (c872 z) (r 3 (c521 z) (r 37 (r 39 (r 4 (c34 z) (r 5 (c414 z) (r 38 (r 0 (c4 z) (r 8 (r 9 (c70 z) (r 48 (r 1 (c856 z) (c7 z)) (c79 z))) (c61 z))) (c37 z)))) (c851 z)) (c724 z))))))
lemma c883 : Ban A (39591012732928,17179870208) := (r 43 (c882 z) (r 3 (c875 z) (r 48 (r 35 (c879 z) (r 9 (r 4 (c861 z) (r 1 (c856 z) (r 39 (r 41 (r 5 (c48 z) (r 6 (c50 z) (r 40 (r 7 (r 8 (c60 z) (r 2 (c739 z) (c15 z))) (c53 z)) (c57 z)))) (c859 z)) (c31 z)))) (c77 z))) (c83 z))))
lemma c884 : Ban A (8589934592,2048) := (r 10 (c881 z) (r 34 (c842 z) (r 56 (c0 z) (r 45 (r 22 (r 12 (r 42 (c883 z) (r 43 (c401 z) (r 9 (r 48 (c865 z) (c83 z)) (c75 z)))) (c93 z)) (c845 z)) (c94 z)))))
lemma c885 : Ban A (2305860601399738368,23058430100726874112) := (r 32 (c1 z) (r 65 (r 28 (c216 z) (r 29 (r 30 (c226 z) (r 59 (r 26 (c200 z) (r 27 (c214 z) (c203 z))) (c239 z))) (c221 z))) (c245 z)))
lemma c886 : Ban A (1152939096797085696,25364273101619068928) := (r 29 (r 63 (c230 z) (r 24 (r 57 (r 25 (c780 z) (r 26 (r 27 (c204 z) (c211 z)) (c197 z))) (c223 z)) (c778 z))) (c221 z))
lemma c887 : Ban A (17592991350784,8388608) := (r 57 (c218 z) (r 63 (c230 z) (c183 z)))
lemma c888 : Ban A (17592525783040,23058430093210681344) := (r 59 (r 25 (c194 z) (r 24 (r 58 (r 23 (c175 z) (r 29 (c887 z) (r 57 (r 63 (c184 z) (c229 z)) (c225 z)))) (c193 z)) (c189 z))) (c239 z))
lemma c889 : Ban A (1152939098944569344,18446744082299486208) := (r 11 (c90 z) (r 65 (r 62 (c244 z) (r 61 (c885 z) (r 28 (r 27 (c212 z) (r 26 (r 30 (r 63 (c232 z) (r 24 (r 59 (c234 z) (r 25 (r 29 (c226 z) (r 57 (c780 z) (c225 z))) (c199 z))) (c778 z))) (c888 z)) (c203 z))) (c886 z)))) (c686 z)))
lemma c890 : Ban A (1729382256977379328,268435456) := (r 27 (c204 z) (r 61 (c200 z) (c211 z)))
lemma c891 : Ban A (1152939096797085696,18446744082299486208) := (r 31 (c889 z) (r 30 (r 63 (c232 z) (r 24 (r 32 (c1 z) (r 62 (r 28 (c360 z) (r 29 (c226 z) (r 57 (r 25 (c780 z) (r 59 (r 26 (c890 z) (r 27 (r 11 (c90 z) (r 65 (r 61 (c214 z) (c197 z)) (c686 z))) (c203 z))) (c241 z))) (c219 z)))) (c242 z))) (c778 z))) (c237 z)))
lemma c892 : Ban A (0,8690597888) := (r 27 (r 61 (r 65 (c214 z) (c704 z)) (c197 z)) (c203 z))
lemma c893 : Ban A (17592186044416,720575940647714816) := (r 29 (r 30 (c226 z) (r 31 (r 62 (r 65 (c244 z) (c751 z)) (c223 z)) (c235 z))) (c219 z))
lemma c894 : Ban A (18590859261802184704,0) := (r 23 (c178 z) (r 56 (c0 z) (r 58 (c190 z) (c177 z))))
lemma c895 : Ban A (1152939096797085696,8891924480) := (r 26 (r 59 (c890 z) (r 32 (c1 z) (r 0 (r 38 (r 57 (r 64 (r 24 (c894 z) (r 58 (r 23 (c346 z) (r 30 (r 63 (c232 z) (c181 z)) (c763 z))) (c187 z))) (c891 z)) (c893 z)) (c5 z)) (c2 z)))) (c892 z))
lemma c896 : Ban A (1152921504707510272,268435456) := (r 27 (c204 z) (r 61 (c196 z) (c211 z)))
lemma c897 : Ban A (1152939096797085696,8858370048) := (r 25 (r 64 (r 24 (c188 z) (r 26 (c896 z) (r 27 (r 65 (r 61 (c214 z) (r 59 (r 30 (c238 z) (r 31 (c240 z) (r 58 (c192 z) (c269 z)))) (c201 z))) (c704 z)) (c203 z)))) (c891 z)) (c895 z))
lemma c898 : Ban A (18446761666268889088,0) := (r 24 (c188 z) (r 59 (c194 z) (c806 z)))
lemma c899 : Ban A (0,3072) := (r 60 (r 33 (c884 z) (r 32 (c1 z) (r 56 (c0 z) (r 22 (r 44 (r 28 (r 65 (r 27 (c212 z) (r 26 (r 64 (r 25 (c898 z) (r 61 (c216 z) (r 59 (r 31 (c240 z) (r 62 (r 29 (c220 z) (r 57 (c222 z) (c270 z))) (c242 z))) (c199 z)))) (c891 z)) (c203 z))) (c751 z)) (c897 z)) (c85 z)) (c352 z))))) (c87 z))
lemma c900 : Ban A (268435456,17592236376064) := (r 65 (r 61 (c216 z) (r 59 (r 64 (r 31 (c240 z) (r 32 (c1 z) (r 62 (r 29 (c220 z) (r 30 (c238 z) (c227 z))) (c242 z)))) (c189 z)) (c199 z))) (c751 z))
lemma c901 : Ban A (9223372037936906240,4611686018427387904) := (r 57 (c182 z) (r 29 (c228 z) (c225 z)))
lemma c902 : Ban A (288230376495644672,8606711808) := (r 32 (c1 z) (r 0 (r 38 (r 65 (r 27 (c212 z) (r 60 (r 44 (c346 z) (r 25 (r 59 (c194 z) (r 64 (c192 z) (r 31 (r 62 (c244 z) (r 30 (r 63 (c901 z) (r 57 (r 29 (c218 z) (c231 z)) (c185 z))) (c239 z))) (c241 z)))) (c900 z))) (c209 z))) (c704 z)) (c5 z)) (c2 z)))
lemma c903 : Ban A (100663296,2048) := (r 32 (c1 z) (r 33 (c884 z) (r 0 (r 10 (r 56 (c0 z) (r 12 (r 38 (r 45 (r 22 (c358 z) (r 23 (r 24 (c843 z) (r 58 (r 28 (c902 z) (r 59 (c194 z) (r 64 (c192 z) (r 31 (r 61 (c196 z) (r 65 (r 62 (c244 z) (r 29 (r 30 (r 44 (c226 z) (r 60 (c896 z) (c347 z))) (c239 z)) (c221 z))) (c701 z))) (c241 z))))) (c176 z))) (c174 z))) (c94 z)) (c5 z)) (c93 z))) (c899 z)) (c2 z))))
lemma c904 : Ban A (8388608,576460761212125184) := (r 32 (c1 z) (r 0 (r 38 (r 58 (r 61 (r 65 (r 27 (c214 z) (r 60 (r 44 (c346 z) (r 57 (r 63 (c182 z) (r 29 (r 30 (r 64 (r 31 (c236 z) (r 62 (c224 z) (c242 z))) (c189 z)) (c233 z)) (c231 z))) (c755 z))) (c209 z))) (c704 z)) (c199 z)) (c187 z)) (c5 z)) (c2 z)))
lemma c905 : Ban A (67108864,2048) := (r 32 (c1 z) (r 33 (c884 z) (r 0 (r 10 (r 56 (c0 z) (r 12 (r 38 (r 45 (r 22 (c358 z) (r 23 (r 24 (c843 z) (r 58 (r 28 (c902 z) (r 25 (c903 z) (r 59 (r 64 (r 30 (c238 z) (r 29 (r 31 (c240 z) (r 62 (r 57 (c224 z) (r 60 (c890 z) (r 44 (c830 z) (c91 z)))) (c242 z))) (c702 z))) (c189 z)) (c904 z)))) (c176 z))) (c174 z))) (c94 z)) (c5 z)) (c93 z))) (c899 z)) (c2 z))))
lemma c906 : Ban A (8388608,18446761667237773312) := (r 31 (r 63 (r 57 (c182 z) (r 62 (r 65 (c244 z) (c688 z)) (c223 z))) (c233 z)) (c237 z))
lemma c907 : Ban A (1073741824,144115188361068544) := (r 29 (r 63 (c228 z) (c185 z)) (c219 z))
lemma c908 : Ban A (0,2048) := (r 10 (r 26 (c905 z) (r 33 (c884 z) (r 60 (r 44 (c88 z) (r 32 (c1 z) (r 0 (r 56 (c0 z) (r 12 (r 38 (r 45 (r 22 (c358 z) (r 23 (r 27 (r 65 (r 28 (c212 z) (r 25 (r 58 (r 64 (c192 z) (r 30 (r 24 (c843 z) (r 57 (r 63 (c182 z) (r 29 (r 61 (c214 z) (r 59 (r 31 (c234 z) (r 62 (c224 z) (c242 z))) (c201 z))) (c231 z))) (c907 z))) (c906 z))) (c176 z)) (c892 z))) (c751 z)) (c203 z)) (c174 z))) (c94 z)) (c5 z)) (c93 z))) (c2 z)))) (c207 z)))) (c899 z))
lemma c909 : Ban A (1152921504611041280,2305843009213693952) := (r 11 (r 10 (c86 z) (r 33 (c802 z) (r 36 (r 48 (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (r 55 (c631 z) (c353 z))))) (c692 z)) (c691 z)))) (c908 z))
lemma c910 : Ban A (5332261959913963520,2305860601936609280) := (r 63 (r 23 (c182 z) (r 56 (c0 z) (r 22 (r 60 (c909 z) (r 10 (r 11 (r 26 (c194 z) (r 33 (r 31 (c234 z) (r 32 (c1 z) (r 65 (c324 z) (c243 z)))) (c207 z))) (c908 z)) (c89 z))) (c174 z)))) (c231 z))
lemma c911 : Ban A (4755801207576985600,18446744074263199744) := (r 25 (r 65 (r 31 (c244 z) (r 59 (r 61 (c782 z) (r 44 (r 63 (c232 z) (r 22 (c778 z) (r 11 (r 58 (r 26 (c194 z) (r 23 (c433 z) (r 56 (c0 z) (c174 z)))) (c191 z)) (c908 z)))) (c910 z))) (c241 z))) (c688 z)) (c189 z))
lemma c912 : Ban A (18590859261785407488,2882303762322423808) := (r 25 (r 26 (r 11 (r 56 (c0 z) (r 58 (c192 z) (r 23 (r 63 (c182 z) (r 44 (r 10 (c84 z) (r 27 (r 33 (c202 z) (r 22 (r 36 (r 48 (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (r 55 (c631 z) (c353 z))))) (c692 z)) (c691 z)) (c176 z))) (c211 z))) (c231 z))) (c177 z)))) (c903 z)) (c201 z)) (c199 z))
lemma c913 : Ban A (2449958197297938432,553648128) := (r 65 (r 27 (c214 z) (r 11 (r 63 (c182 z) (r 44 (r 60 (c90 z) (r 33 (r 26 (r 25 (c196 z) (r 58 (r 10 (c84 z) (r 34 (r 5 (r 39 (r 6 (c44 z) (r 35 (c432 z) (r 40 (r 1 (c12 z) (r 37 (r 3 (c32 z) (r 43 (r 41 (c48 z) (r 2 (c793 z) (c15 z))) (c386 z))) (c431 z))) (c57 z)))) (c411 z)) (c427 z)) (c420 z))) (c187 z))) (c205 z)) (c209 z))) (c231 z))) (c908 z))) (c750 z))
lemma c914 : Ban A (16285016262302498816,0) := (r 44 (c232 z) (r 60 (c206 z) (r 10 (r 11 (r 23 (c182 z) (r 24 (c184 z) (r 65 (c297 z) (c706 z)))) (c826 z)) (c89 z))))
lemma c915 : Ban A (144115189149597696,822083584) := (r 11 (r 62 (r 64 (r 59 (c238 z) (r 61 (r 65 (r 27 (c214 z) (r 23 (c913 z) (r 56 (c0 z) (r 58 (r 25 (c192 z) (r 26 (r 63 (r 33 (c914 z) (r 60 (r 10 (c86 z) (r 22 (r 36 (r 48 (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (r 55 (c631 z) (c353 z))))) (c692 z)) (c691 z)) (c174 z))) (c209 z))) (c181 z)) (c195 z))) (c177 z))))) (c750 z)) (c912 z))) (c911 z)) (c221 z)) (c908 z))
lemma c916 : Ban A (144115189149597696,805306368) := (r 11 (r 24 (r 63 (c184 z) (r 44 (r 10 (c84 z) (r 60 (c90 z) (r 62 (r 65 (r 31 (c244 z) (r 64 (c894 z) (r 59 (r 61 (c764 z) (r 25 (c780 z) (r 33 (c766 z) (r 22 (r 36 (r 48 (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (r 55 (c631 z) (c353 z))))) (c692 z)) (c691 z)) (c843 z))))) (c241 z)))) (c750 z)) (c221 z)))) (c231 z))) (c915 z)) (c908 z))
lemma c917 : Ban A (144115188075855872,30552437464535924736) := (r 25 (r 24 (c780 z) (r 32 (c1 z) (r 26 (r 27 (r 33 (c202 z) (r 56 (c0 z) (r 60 (c896 z) (r 22 (c778 z) (c347 z))))) (c211 z)) (c201 z)))) (c199 z))
lemma c918 : Ban A (144115189149597696,268435456) := (r 32 (c1 z) (r 29 (r 62 (c224 z) (r 31 (r 64 (c236 z) (r 44 (c226 z) (r 63 (c228 z) (r 59 (c234 z) (r 61 (r 24 (r 23 (c178 z) (r 56 (c0 z) (r 58 (c361 z) (c177 z)))) (c782 z)) (c917 z)))))) (c242 z))) (c916 z)))
lemma c919 : Ban A (4194304,8724152320) := (r 26 (r 11 (r 60 (r 10 (c86 z) (r 36 (r 48 (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (r 55 (c631 z) (c353 z))))) (c692 z)) (c691 z))) (c209 z)) (c905 z)) (c203 z))
lemma c920 : Ban A (6917529028739989504,144132780261900288) := (r 11 (r 64 (r 25 (c188 z) (r 59 (c238 z) (r 26 (r 65 (r 27 (c214 z) (r 22 (r 33 (r 10 (c323 z) (r 60 (c206 z) (c89 z))) (c919 z)) (c843 z))) (c751 z)) (c195 z)))) (c770 z)) (c908 z))
lemma c921 : Ban A (18446744074800070656,2305843009213693952) := (r 25 (c188 z) (r 59 (c238 z) (c199 z)))
lemma c922 : Ban A (1073741824,268435456) := (r 57 (c918 z) (r 29 (r 44 (c226 z) (r 24 (r 22 (r 63 (c228 z) (r 23 (r 62 (r 61 (c920 z) (r 60 (c909 z) (r 10 (r 11 (r 58 (c175 z) (r 64 (c921 z) (r 25 (r 65 (r 31 (c244 z) (r 59 (r 26 (c194 z) (r 33 (c336 z) (c207 z))) (c241 z))) (c751 z)) (c193 z)))) (c908 z)) (c89 z)))) (c223 z)) (c183 z))) (c843 z)) (c907 z))) (c219 z)))
lemma c923 : Ban A (720575940396056576,268435456) := (r 11 (r 30 (c918 z) (r 63 (c184 z) (r 44 (r 10 (c84 z) (r 25 (c780 z) (r 60 (c90 z) (r 61 (c764 z) (r 26 (r 27 (r 33 (c202 z) (r 22 (r 36 (r 48 (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (r 55 (c631 z) (c353 z))))) (c692 z)) (c691 z)) (c843 z))) (c211 z)) (c197 z)))))) (c233 z)))) (c908 z))
lemma c924 : Ban A (4194304,18446744073977987072) := (r 30 (c922 z) (r 31 (r 65 (r 62 (c244 z) (r 59 (r 57 (r 24 (c923 z) (r 25 (r 44 (c803 z) (r 23 (c906 z) (c267 z))) (c189 z))) (c223 z)) (c239 z))) (c688 z)) (c237 z)))
lemma c925 : Ban A (0,18446744073977987072) := (r 22 (c924 z) (r 56 (c0 z) (r 23 (r 24 (c843 z) (r 25 (r 30 (c922 z) (r 29 (r 31 (r 44 (r 65 (r 62 (c244 z) (r 57 (r 58 (r 59 (c277 z) (c239 z)) (c176 z)) (c223 z))) (c688 z)) (c906 z)) (c237 z)) (c702 z))) (c189 z))) (c174 z))))
lemma c926 : Ban A (4194304,8589935616) := (r 11 (r 36 (r 48 (r 14 (c116 z) (r 15 (c118 z) (r 32 (c1 z) (r 55 (c631 z) (c353 z))))) (c692 z)) (c691 z)) (c899 z))
lemma c927 : Ban A (8589934592,2882303761785552896) := (r 26 (r 27 (c202 z) (c211 z)) (c201 z))
lemma c928 : Ban A (17592219598848,268435456) := (r 11 (r 10 (c84 z) (r 56 (c0 z) (r 64 (r 58 (c192 z) (r 22 (r 33 (r 32 (c1 z) (r 30 (c922 z) (r 23 (r 24 (c188 z) (r 57 (r 63 (c182 z) (r 29 (r 62 (c224 z) (r 31 (r 59 (c240 z) (r 61 (r 26 (c196 z) (r 60 (c90 z) (r 27 (r 65 (c214 z) (c751 z)) (c205 z)))) (c927 z))) (c242 z))) (c229 z))) (c830 z))) (c177 z)))) (c926 z)) (c176 z))) (c925 z)))) (c908 z))
lemma c929 : Ban A (33554432,268435456) := (r 64 (r 24 (c188 z) (r 56 (c0 z) (r 58 (c192 z) (r 23 (r 30 (c922 z) (r 44 (c928 z) (r 63 (r 57 (c182 z) (r 59 (r 26 (c194 z) (r 62 (r 65 (r 31 (c244 z) (r 61 (c198 z) (c269 z))) (c751 z)) (c223 z))) (c755 z))) (c233 z)))) (c177 z))))) (c925 z))
lemma c930 : Ban A (0,1297036701557850112) := (r 32 (c1 z) (r 29 (r 63 (r 44 (c230 z) (r 56 (c0 z) (r 22 (r 25 (c929 z) (c695 z)) (c347 z)))) (c185 z)) (c219 z)))
lemma c931 : Ban A (0,2449958197557985280) := (r 30 (c922 z) (r 25 (c929 z) (r 26 (r 27 (r 33 (c202 z) (r 60 (c204 z) (r 24 (r 22 (r 10 (r 11 (r 44 (c84 z) (r 64 (r 63 (c705 z) (c233 z)) (c925 z))) (c908 z)) (c926 z)) (c843 z)) (c930 z)))) (c211 z)) (c197 z))))
lemma c932 : Ban A (576460752303423488,144115188344291328) := (r 29 (r 61 (r 26 (c200 z) (r 65 (r 27 (c214 z) (r 25 (c929 z) (r 24 (r 30 (c922 z) (r 11 (r 60 (r 44 (c90 z) (r 63 (r 64 (c705 z) (c925 z)) (c233 z))) (c764 z)) (c908 z))) (c767 z)))) (c751 z))) (c931 z)) (c219 z))
lemma c933 : Ban A (576460752303423488,268435456) := (r 11 (r 57 (r 64 (r 31 (c240 z) (r 32 (c1 z) (r 62 (r 29 (c224 z) (r 30 (c922 z) (r 44 (r 60 (c90 z) (r 61 (c764 z) (r 25 (c929 z) (r 33 (c766 z) (r 10 (c84 z) (r 23 (c702 z) (r 56 (c0 z) (r 22 (c926 z) (c174 z))))))))) (c227 z)))) (c242 z)))) (c925 z)) (c932 z)) (c908 z))
lemma c934 : Ban A (0,268435456) := (r 25 (c929 z) (r 59 (c933 z) (r 61 (r 65 (r 27 (c214 z) (r 11 (r 30 (c922 z) (r 31 (r 62 (c244 z) (r 57 (r 64 (r 24 (c894 z) (r 23 (r 63 (c182 z) (r 44 (r 60 (c90 z) (r 33 (r 58 (r 10 (c84 z) (r 34 (r 5 (r 39 (r 6 (c44 z) (r 35 (c432 z) (r 40 (r 1 (c12 z) (r 37 (r 3 (c32 z) (r 43 (r 41 (c48 z) (r 2 (c793 z) (c15 z))) (c386 z))) (c431 z))) (c57 z)))) (c411 z)) (c427 z)) (c420 z))) (c187 z)) (c209 z))) (c233 z))) (c763 z))) (c925 z)) (c223 z))) (c235 z))) (c908 z))) (c751 z)) (c199 z))))
lemma c935 : Ban A (8589934592,4195328) := (r 11 (r 56 (c0 z) (r 58 (r 23 (r 34 (r 5 (r 39 (r 6 (c44 z) (r 35 (c432 z) (r 40 (r 1 (c12 z) (r 37 (r 3 (c32 z) (r 43 (r 41 (c48 z) (r 2 (c793 z) (c15 z))) (c386 z))) (c431 z))) (c57 z)))) (c411 z)) (c427 z)) (c420 z)) (c174 z)) (c176 z))) (c845 z))
lemma c936 : Ban A (17601849720832,18446744073709551616) := (r 11 (r 10 (c84 z) (r 22 (r 63 (c232 z) (r 24 (r 28 (r 65 (r 61 (c216 z) (r 25 (r 29 (c226 z) (r 62 (c360 z) (r 57 (c780 z) (c225 z)))) (c771 z))) (c513 z)) (c922 z)) (c778 z))) (c935 z))) (c884 z))
lemma c937 : Ban A (17600843087872,18446744073709551616) := (r 30 (c936 z) (r 31 (r 65 (r 62 (c244 z) (r 28 (r 22 (c888 z) (r 11 (r 10 (c84 z) (c935 z)) (c884 z))) (c925 z))) (c685 z)) (c237 z)))
lemma c938 : Ban A (17600843087872,0) := (r 28 (r 65 (r 61 (c216 z) (r 64 (r 25 (r 22 (c898 z) (r 11 (r 10 (c84 z) (c935 z)) (c884 z))) (c810 z)) (c937 z))) (c751 z)) (c934 z))
lemma c939 : Ban A (18446744082299487232,576478345563209728) := (r 28 (r 65 (r 61 (c216 z) (r 63 (r 24 (c705 z) (r 11 (r 29 (r 31 (r 25 (c326 z) (c810 z)) (c235 z)) (c227 z)) (c876 z))) (c233 z))) (c751 z)) (c934 z))
lemma c940 : Ban A (0,2147483648) := (r 28 (r 32 (c1 z) (r 65 (r 27 (c212 z) (r 62 (r 29 (c220 z) (r 57 (c222 z) (r 61 (c216 z) (c270 z)))) (c242 z))) (c243 z))) (c934 z))
lemma c941 : Ban A (18446744082299486208,0) := (r 31 (r 30 (c236 z) (r 59 (c240 z) (r 28 (r 65 (r 61 (c216 z) (r 26 (r 44 (c938 z) (r 10 (c939 z) (r 60 (c802 z) (c89 z)))) (c201 z))) (c751 z)) (c934 z)))) (c940 z))
lemma c942 : Ban A (8589934592,1073741824) := (r 64 (c941 z) (r 28 (r 65 (r 27 (c212 z) (r 61 (c216 z) (r 59 (r 60 (c775 z) (r 26 (r 44 (c937 z) (r 10 (r 11 (r 25 (c194 z) (r 24 (r 57 (c777 z) (r 31 (r 62 (c244 z) (r 29 (r 58 (r 63 (c337 z) (c233 z)) (c193 z)) (c225 z))) (c940 z))) (c900 z))) (c884 z)) (c89 z))) (c205 z))) (c239 z)))) (c751 z)) (c934 z)))
lemma c943 : Ban A (1610612736,18446761665895596032) := (r 28 (r 63 (c228 z) (r 65 (r 27 (c212 z) (r 32 (c1 z) (r 57 (c218 z) (r 31 (r 59 (c234 z) (r 61 (c216 z) (c302 z))) (c940 z))))) (c513 z))) (c922 z))
lemma c944 : Ban A (8589934592,0) := (r 30 (r 64 (c941 z) (r 44 (c936 z) (r 29 (c943 z) (r 63 (r 31 (r 65 (r 62 (c244 z) (r 23 (c901 z) (r 28 (r 61 (c216 z) (r 25 (r 57 (r 24 (c780 z) (r 27 (c212 z) (r 32 (c1 z) (r 59 (c234 z) (c329 z))))) (c225 z)) (c771 z))) (c934 z)))) (c751 z)) (c940 z)) (c231 z))))) (c942 z))
lemma c945 : Ban A (0,0) := (r 32 (c1 z) (r 33 (c944 z) (r 0 (r 28 (r 65 (r 27 (c212 z) (r 22 (c919 z) (r 56 (c0 z) (r 23 (r 38 (r 58 (r 60 (r 44 (c346 z) (r 24 (c843 z) (r 25 (r 64 (c192 z) (r 26 (r 59 (c194 z) (r 30 (r 29 (c943 z) (r 31 (r 62 (c244 z) (r 63 (c901 z) (c231 z))) (c940 z))) (c239 z))) (c203 z))) (c900 z)))) (c209 z)) (c176 z)) (c5 z)) (c174 z))))) (c751 z)) (c934 z)) (c2 z))))

lemma impossible : False := endBan (c945 z)
end Pinned

lemma forced (A : Col) (v : Sig.valid s A) : A (true,23) ≠ A (false,32) := by
  obtain ⟨r,q,_,pair⟩ := v
  have good := ((Seam.pair_iff (twice orders) r q).mp pair).1
  obtain ⟨g,a⟩ := Seam.fam.mp (Seam.normal (true,23) good)
  let F := Seam.norm (true,23) A
  intro eq
  have b : F (false,32)=false := by
    unfold F Seam.norm
    cases hh : A (false,32) <;> simp [eq,hh]
  have hr : full plain F := by
    intro w d
    have he : face plain F w=F := by funext l;simp [face,plain]
    rw [he,g.deg]
  exact Pinned.impossible (A:=F) ⟨hr,pair_cuts g,a,b⟩

end OP3440.Check33

open Finset OP3440 OP3440.Check33 OP3440.Shade OP3440.Trace OP3440.Cord in
theorem op3440_cover33_opposed (A : Col) (v : Sig.valid s A) : A (true,23) ≠ A (false,32) := by
  exact forced A v
