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

/-!
# op3440_cover33_turn_implication

Topic: graphs   Node: 82dc8bfb86df

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Internal certificate for not_op3440_simple_exclusive_covers from 65546–51.

With the marked 33-site switch, balanced degrees, all required cuts and blue track 23 initially false, the assignment cannot be true at index 11 and false at index 50.
-/

set_option maxHeartbeats 13500000
set_option maxRecDepth 5500
namespace OP3440.Check33
open Finset Shade Trace Cord

structure Switched (A : Col) : Prop where
  row : full (two (true,23) (false,32)) A
  conn : cuts (two (true,23) (false,32)) A (fun k d =>
    side k (port A d (true,23)) ≠ side k (port A d (false,32)))
  a : A (true,23)=false

namespace Switched
variable {A : Col} (z : Switched A)
include z

lemma c0 : Ban A (72057594037927936,0) := by
  intro h
  exact Bool.false_ne_true (z.a.symm.trans (seen h (true,23) true rfl))
lemma c1 : Ban A (8589934593,4294967296) := by
  intro h
  exact three z.row 0 true (false,0) (false,32) (true,0) (by decide)
    (seen h (false,0) true rfl) (congrArg Bool.not (seen h (false,32) false rfl)) (seen h (true,0) true rfl)
lemma c2 : Ban A (4294967296,8589934593) := by
  intro h
  exact three z.row 0 false (false,0) (false,32) (true,0) (by decide)
    (seen h (false,0) false rfl) (congrArg Bool.not (seen h (false,32) true rfl)) (seen h (true,0) false rfl)
lemma c3 : Ban A (4294967296,274877906945) := by
  intro h
  exact three z.row 0 false (false,0) (false,32) (true,5) (by decide)
    (seen h (false,0) false rfl) (congrArg Bool.not (seen h (false,32) true rfl)) (seen h (true,5) false rfl)
lemma c4 : Ban A (283467841537,0) := by
  intro h
  exact three z.row 0 true (false,0) (true,0) (true,5) (by decide)
    (seen h (false,0) true rfl) (seen h (true,0) true rfl) (seen h (true,5) true rfl)
lemma c5 : Ban A (283467841536,4294967296) := by
  intro h
  exact three z.row 0 true (false,32) (true,0) (true,5) (by decide)
    (congrArg Bool.not (seen h (false,32) false rfl)) (seen h (true,0) true rfl) (seen h (true,5) true rfl)
lemma c6 : Ban A (4294967296,283467841536) := by
  intro h
  exact three z.row 0 false (false,32) (true,0) (true,5) (by decide)
    (congrArg Bool.not (seen h (false,32) true rfl)) (seen h (true,0) false rfl) (seen h (true,5) false rfl)
lemma c7 : Ban A (17179869187,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,1) true rfl)
lemma c8 : Ban A (0,17179869187) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,1) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,1) false rfl)
lemma c9 : Ban A (1099511627779,0) := by
  intro h
  exact three z.row 1 true (false,0) (false,1) (true,7) (by decide)
    (seen h (false,0) true rfl) (seen h (false,1) true rfl) (seen h (true,7) true rfl)
lemma c10 : Ban A (0,1099511627779) := by
  intro h
  exact three z.row 1 false (false,0) (false,1) (true,7) (by decide)
    (seen h (false,0) false rfl) (seen h (false,1) false rfl) (seen h (true,7) false rfl)
lemma c11 : Ban A (1116691496961,0) := by
  intro h
  exact three z.row 1 true (false,0) (true,1) (true,7) (by decide)
    (seen h (false,0) true rfl) (seen h (true,1) true rfl) (seen h (true,7) true rfl)
lemma c12 : Ban A (0,1116691496961) := by
  intro h
  exact three z.row 1 false (false,0) (true,1) (true,7) (by decide)
    (seen h (false,0) false rfl) (seen h (true,1) false rfl) (seen h (true,7) false rfl)
lemma c13 : Ban A (1116691496962,0) := by
  intro h
  exact three z.row 1 true (false,1) (true,1) (true,7) (by decide)
    (seen h (false,1) true rfl) (seen h (true,1) true rfl) (seen h (true,7) true rfl)
lemma c14 : Ban A (0,1116691496962) := by
  intro h
  exact three z.row 1 false (false,1) (true,1) (true,7) (by decide)
    (seen h (false,1) false rfl) (seen h (true,1) false rfl) (seen h (true,7) false rfl)
lemma c15 : Ban A (34359738374,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,2) true rfl)
lemma c16 : Ban A (0,34359738374) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,2) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,2) false rfl)
lemma c17 : Ban A (137438953478,0) := by
  intro h
  exact three z.row 2 true (false,1) (false,2) (true,4) (by decide)
    (seen h (false,1) true rfl) (seen h (false,2) true rfl) (seen h (true,4) true rfl)
lemma c18 : Ban A (0,137438953478) := by
  intro h
  exact three z.row 2 false (false,1) (false,2) (true,4) (by decide)
    (seen h (false,1) false rfl) (seen h (false,2) false rfl) (seen h (true,4) false rfl)
lemma c19 : Ban A (171798691842,0) := by
  intro h
  exact three z.row 2 true (false,1) (true,2) (true,4) (by decide)
    (seen h (false,1) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c20 : Ban A (0,171798691842) := by
  intro h
  exact three z.row 2 false (false,1) (true,2) (true,4) (by decide)
    (seen h (false,1) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c21 : Ban A (171798691844,0) := by
  intro h
  exact three z.row 2 true (false,2) (true,2) (true,4) (by decide)
    (seen h (false,2) true rfl) (seen h (true,2) true rfl) (seen h (true,4) true rfl)
lemma c22 : Ban A (0,171798691844) := by
  intro h
  exact three z.row 2 false (false,2) (true,2) (true,4) (by decide)
    (seen h (false,2) false rfl) (seen h (true,2) false rfl) (seen h (true,4) false rfl)
lemma c23 : Ban A (68719476748,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,3) true rfl)
lemma c24 : Ban A (0,68719476748) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,3) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,3) false rfl)
lemma c25 : Ban A (36028797018963980,0) := by
  intro h
  exact three z.row 3 true (false,2) (false,3) (true,22) (by decide)
    (seen h (false,2) true rfl) (seen h (false,3) true rfl) (seen h (true,22) true rfl)
lemma c26 : Ban A (0,36028797018963980) := by
  intro h
  exact three z.row 3 false (false,2) (false,3) (true,22) (by decide)
    (seen h (false,2) false rfl) (seen h (false,3) false rfl) (seen h (true,22) false rfl)
lemma c27 : Ban A (36028865738440708,0) := by
  intro h
  exact three z.row 3 true (false,2) (true,3) (true,22) (by decide)
    (seen h (false,2) true rfl) (seen h (true,3) true rfl) (seen h (true,22) true rfl)
lemma c28 : Ban A (0,36028865738440708) := by
  intro h
  exact three z.row 3 false (false,2) (true,3) (true,22) (by decide)
    (seen h (false,2) false rfl) (seen h (true,3) false rfl) (seen h (true,22) false rfl)
lemma c29 : Ban A (36028865738440712,0) := by
  intro h
  exact three z.row 3 true (false,3) (true,3) (true,22) (by decide)
    (seen h (false,3) true rfl) (seen h (true,3) true rfl) (seen h (true,22) true rfl)
lemma c30 : Ban A (0,36028865738440712) := by
  intro h
  exact three z.row 3 false (false,3) (true,3) (true,22) (by decide)
    (seen h (false,3) false rfl) (seen h (true,3) false rfl) (seen h (true,22) false rfl)
lemma c31 : Ban A (137438953496,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,4) true rfl)
lemma c32 : Ban A (0,137438953496) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,4) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,4) false rfl)
lemma c33 : Ban A (549755813912,0) := by
  intro h
  exact three z.row 4 true (false,3) (false,4) (true,6) (by decide)
    (seen h (false,3) true rfl) (seen h (false,4) true rfl) (seen h (true,6) true rfl)
lemma c34 : Ban A (0,549755813912) := by
  intro h
  exact three z.row 4 false (false,3) (false,4) (true,6) (by decide)
    (seen h (false,3) false rfl) (seen h (false,4) false rfl) (seen h (true,6) false rfl)
lemma c35 : Ban A (687194767368,0) := by
  intro h
  exact three z.row 4 true (false,3) (true,4) (true,6) (by decide)
    (seen h (false,3) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c36 : Ban A (0,687194767368) := by
  intro h
  exact three z.row 4 false (false,3) (true,4) (true,6) (by decide)
    (seen h (false,3) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c37 : Ban A (687194767376,0) := by
  intro h
  exact three z.row 4 true (false,4) (true,4) (true,6) (by decide)
    (seen h (false,4) true rfl) (seen h (true,4) true rfl) (seen h (true,6) true rfl)
lemma c38 : Ban A (0,687194767376) := by
  intro h
  exact three z.row 4 false (false,4) (true,4) (true,6) (by decide)
    (seen h (false,4) false rfl) (seen h (true,4) false rfl) (seen h (true,6) false rfl)
lemma c39 : Ban A (274877906992,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,5) true rfl)
lemma c40 : Ban A (0,274877906992) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,5) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,5) false rfl)
lemma c41 : Ban A (4398046511152,0) := by
  intro h
  exact three z.row 5 true (false,4) (false,5) (true,9) (by decide)
    (seen h (false,4) true rfl) (seen h (false,5) true rfl) (seen h (true,9) true rfl)
lemma c42 : Ban A (0,4398046511152) := by
  intro h
  exact three z.row 5 false (false,4) (false,5) (true,9) (by decide)
    (seen h (false,4) false rfl) (seen h (false,5) false rfl) (seen h (true,9) false rfl)
lemma c43 : Ban A (4672924418064,0) := by
  intro h
  exact three z.row 5 true (false,4) (true,5) (true,9) (by decide)
    (seen h (false,4) true rfl) (seen h (true,5) true rfl) (seen h (true,9) true rfl)
lemma c44 : Ban A (0,4672924418064) := by
  intro h
  exact three z.row 5 false (false,4) (true,5) (true,9) (by decide)
    (seen h (false,4) false rfl) (seen h (true,5) false rfl) (seen h (true,9) false rfl)
lemma c45 : Ban A (4672924418080,0) := by
  intro h
  exact three z.row 5 true (false,5) (true,5) (true,9) (by decide)
    (seen h (false,5) true rfl) (seen h (true,5) true rfl) (seen h (true,9) true rfl)
lemma c46 : Ban A (0,4672924418080) := by
  intro h
  exact three z.row 5 false (false,5) (true,5) (true,9) (by decide)
    (seen h (false,5) false rfl) (seen h (true,5) false rfl) (seen h (true,9) false rfl)
lemma c47 : Ban A (549755813984,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,6) true rfl)
lemma c48 : Ban A (0,549755813984) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,6) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,6) false rfl)
lemma c49 : Ban A (2199023255648,0) := by
  intro h
  exact three z.row 6 true (false,5) (false,6) (true,8) (by decide)
    (seen h (false,5) true rfl) (seen h (false,6) true rfl) (seen h (true,8) true rfl)
lemma c50 : Ban A (0,2199023255648) := by
  intro h
  exact three z.row 6 false (false,5) (false,6) (true,8) (by decide)
    (seen h (false,5) false rfl) (seen h (false,6) false rfl) (seen h (true,8) false rfl)
lemma c51 : Ban A (2748779069472,0) := by
  intro h
  exact three z.row 6 true (false,5) (true,6) (true,8) (by decide)
    (seen h (false,5) true rfl) (seen h (true,6) true rfl) (seen h (true,8) true rfl)
lemma c52 : Ban A (0,2748779069472) := by
  intro h
  exact three z.row 6 false (false,5) (true,6) (true,8) (by decide)
    (seen h (false,5) false rfl) (seen h (true,6) false rfl) (seen h (true,8) false rfl)
lemma c53 : Ban A (2748779069504,0) := by
  intro h
  exact three z.row 6 true (false,6) (true,6) (true,8) (by decide)
    (seen h (false,6) true rfl) (seen h (true,6) true rfl) (seen h (true,8) true rfl)
lemma c54 : Ban A (0,2748779069504) := by
  intro h
  exact three z.row 6 false (false,6) (true,6) (true,8) (by decide)
    (seen h (false,6) false rfl) (seen h (true,6) false rfl) (seen h (true,8) false rfl)
lemma c55 : Ban A (34359738560,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,2) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,2) true rfl)
lemma c56 : Ban A (0,34359738560) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,2) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,2) false rfl)
lemma c57 : Ban A (1099511627968,0) := by
  intro h
  exact three z.row 7 true (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (false,7) true rfl) (seen h (true,7) true rfl)
lemma c58 : Ban A (0,1099511627968) := by
  intro h
  exact three z.row 7 false (false,6) (false,7) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (false,7) false rfl) (seen h (true,7) false rfl)
lemma c59 : Ban A (1133871366208,0) := by
  intro h
  exact three z.row 7 true (false,6) (true,2) (true,7) (by decide)
    (seen h (false,6) true rfl) (seen h (true,2) true rfl) (seen h (true,7) true rfl)
lemma c60 : Ban A (0,1133871366208) := by
  intro h
  exact three z.row 7 false (false,6) (true,2) (true,7) (by decide)
    (seen h (false,6) false rfl) (seen h (true,2) false rfl) (seen h (true,7) false rfl)
lemma c61 : Ban A (1133871366272,0) := by
  intro h
  exact three z.row 7 true (false,7) (true,2) (true,7) (by decide)
    (seen h (false,7) true rfl) (seen h (true,2) true rfl) (seen h (true,7) true rfl)
lemma c62 : Ban A (0,1133871366272) := by
  intro h
  exact three z.row 7 false (false,7) (true,2) (true,7) (by decide)
    (seen h (false,7) false rfl) (seen h (true,2) false rfl) (seen h (true,7) false rfl)
lemma c63 : Ban A (2199023255936,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,8) true rfl)
lemma c64 : Ban A (0,2199023255936) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,8) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,8) false rfl)
lemma c65 : Ban A (8796093022592,0) := by
  intro h
  exact three z.row 8 true (false,7) (false,8) (true,10) (by decide)
    (seen h (false,7) true rfl) (seen h (false,8) true rfl) (seen h (true,10) true rfl)
lemma c66 : Ban A (0,8796093022592) := by
  intro h
  exact three z.row 8 false (false,7) (false,8) (true,10) (by decide)
    (seen h (false,7) false rfl) (seen h (false,8) false rfl) (seen h (true,10) false rfl)
lemma c67 : Ban A (10995116277888,0) := by
  intro h
  exact three z.row 8 true (false,7) (true,8) (true,10) (by decide)
    (seen h (false,7) true rfl) (seen h (true,8) true rfl) (seen h (true,10) true rfl)
lemma c68 : Ban A (0,10995116277888) := by
  intro h
  exact three z.row 8 false (false,7) (true,8) (true,10) (by decide)
    (seen h (false,7) false rfl) (seen h (true,8) false rfl) (seen h (true,10) false rfl)
lemma c69 : Ban A (10995116278016,0) := by
  intro h
  exact three z.row 8 true (false,8) (true,8) (true,10) (by decide)
    (seen h (false,8) true rfl) (seen h (true,8) true rfl) (seen h (true,10) true rfl)
lemma c70 : Ban A (0,10995116278016) := by
  intro h
  exact three z.row 8 false (false,8) (true,8) (true,10) (by decide)
    (seen h (false,8) false rfl) (seen h (true,8) false rfl) (seen h (true,10) false rfl)
lemma c71 : Ban A (17179869952,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,1) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,1) true rfl)
lemma c72 : Ban A (0,17179869952) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,1) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,1) false rfl)
lemma c73 : Ban A (4398046511872,0) := by
  intro h
  exact three z.row 9 true (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (false,9) true rfl) (seen h (true,9) true rfl)
lemma c74 : Ban A (0,4398046511872) := by
  intro h
  exact three z.row 9 false (false,8) (false,9) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (false,9) false rfl) (seen h (true,9) false rfl)
lemma c75 : Ban A (4415226380544,0) := by
  intro h
  exact three z.row 9 true (false,8) (true,1) (true,9) (by decide)
    (seen h (false,8) true rfl) (seen h (true,1) true rfl) (seen h (true,9) true rfl)
lemma c76 : Ban A (0,4415226380544) := by
  intro h
  exact three z.row 9 false (false,8) (true,1) (true,9) (by decide)
    (seen h (false,8) false rfl) (seen h (true,1) false rfl) (seen h (true,9) false rfl)
lemma c77 : Ban A (4415226380800,0) := by
  intro h
  exact three z.row 9 true (false,9) (true,1) (true,9) (by decide)
    (seen h (false,9) true rfl) (seen h (true,1) true rfl) (seen h (true,9) true rfl)
lemma c78 : Ban A (0,4415226380800) := by
  intro h
  exact three z.row 9 false (false,9) (true,1) (true,9) (by decide)
    (seen h (false,9) false rfl) (seen h (true,1) false rfl) (seen h (true,9) false rfl)
lemma c79 : Ban A (8796093023744,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,10) true rfl)
lemma c80 : Ban A (0,8796093023744) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,10) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,10) false rfl)
lemma c81 : Ban A (281474976712192,0) := by
  intro h
  exact three z.row 10 true (false,9) (false,10) (true,15) (by decide)
    (seen h (false,9) true rfl) (seen h (false,10) true rfl) (seen h (true,15) true rfl)
lemma c82 : Ban A (0,281474976712192) := by
  intro h
  exact three z.row 10 false (false,9) (false,10) (true,15) (by decide)
    (seen h (false,9) false rfl) (seen h (false,10) false rfl) (seen h (true,15) false rfl)
lemma c83 : Ban A (290271069733376,0) := by
  intro h
  exact three z.row 10 true (false,9) (true,10) (true,15) (by decide)
    (seen h (false,9) true rfl) (seen h (true,10) true rfl) (seen h (true,15) true rfl)
lemma c84 : Ban A (290271069733888,0) := by
  intro h
  exact three z.row 10 true (false,10) (true,10) (true,15) (by decide)
    (seen h (false,10) true rfl) (seen h (true,10) true rfl) (seen h (true,15) true rfl)
lemma c85 : Ban A (0,290271069733888) := by
  intro h
  exact three z.row 10 false (false,10) (true,10) (true,15) (by decide)
    (seen h (false,10) false rfl) (seen h (true,10) false rfl) (seen h (true,15) false rfl)
lemma c86 : Ban A (17592186047488,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,11) true rfl)
lemma c87 : Ban A (0,17592186047488) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,11) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,11) false rfl)
lemma c88 : Ban A (1152921504606850048,0) := by
  intro h
  exact three z.row 11 true (false,10) (false,11) (true,27) (by decide)
    (seen h (false,10) true rfl) (seen h (false,11) true rfl) (seen h (true,27) true rfl)
lemma c89 : Ban A (0,1152921504606850048) := by
  intro h
  exact three z.row 11 false (false,10) (false,11) (true,27) (by decide)
    (seen h (false,10) false rfl) (seen h (false,11) false rfl) (seen h (true,27) false rfl)
lemma c90 : Ban A (1152939096792892416,0) := by
  intro h
  exact three z.row 11 true (false,10) (true,11) (true,27) (by decide)
    (seen h (false,10) true rfl) (seen h (true,11) true rfl) (seen h (true,27) true rfl)
lemma c91 : Ban A (0,1152939096792892416) := by
  intro h
  exact three z.row 11 false (false,10) (true,11) (true,27) (by decide)
    (seen h (false,10) false rfl) (seen h (true,11) false rfl) (seen h (true,27) false rfl)
lemma c92 : Ban A (1152939096792893440,0) := by
  intro h
  exact three z.row 11 true (false,11) (true,11) (true,27) (by decide)
    (seen h (false,11) true rfl) (seen h (true,11) true rfl) (seen h (true,27) true rfl)
lemma c93 : Ban A (0,1152939096792893440) := by
  intro h
  exact three z.row 11 false (false,11) (true,11) (true,27) (by decide)
    (seen h (false,11) false rfl) (seen h (true,11) false rfl) (seen h (true,27) false rfl)
lemma c94 : Ban A (0,35184372094976) := by
  intro h
  exact three z.row 12 false (false,11) (false,12) (true,12) (by decide)
    (seen h (false,11) false rfl) (seen h (false,12) false rfl) (seen h (true,12) false rfl)
lemma c95 : Ban A (6144,72057594037927936) := by
  intro h
  exact three z.row 12 true (false,11) (false,12) (true,23) (by decide)
    (seen h (false,11) true rfl) (seen h (false,12) true rfl) (congrArg Bool.not (seen h (true,23) false rfl))
lemma c96 : Ban A (35184372090880,72057594037927936) := by
  intro h
  exact three z.row 12 true (false,11) (true,12) (true,23) (by decide)
    (seen h (false,11) true rfl) (seen h (true,12) true rfl) (congrArg Bool.not (seen h (true,23) false rfl))
lemma c97 : Ban A (35184372092928,72057594037927936) := by
  intro h
  exact three z.row 12 true (false,12) (true,12) (true,23) (by decide)
    (seen h (false,12) true rfl) (seen h (true,12) true rfl) (congrArg Bool.not (seen h (true,23) false rfl))
lemma c98 : Ban A (70368744189952,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,13) true rfl)
lemma c99 : Ban A (0,70368744189952) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,13) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,13) false rfl)
lemma c100 : Ban A (1125899906854912,0) := by
  intro h
  exact three z.row 13 true (false,12) (false,13) (true,17) (by decide)
    (seen h (false,12) true rfl) (seen h (false,13) true rfl) (seen h (true,17) true rfl)
lemma c101 : Ban A (0,1125899906854912) := by
  intro h
  exact three z.row 13 false (false,12) (false,13) (true,17) (by decide)
    (seen h (false,12) false rfl) (seen h (false,13) false rfl) (seen h (true,17) false rfl)
lemma c102 : Ban A (1196268651024384,0) := by
  intro h
  exact three z.row 13 true (false,12) (true,13) (true,17) (by decide)
    (seen h (false,12) true rfl) (seen h (true,13) true rfl) (seen h (true,17) true rfl)
lemma c103 : Ban A (0,1196268651024384) := by
  intro h
  exact three z.row 13 false (false,12) (true,13) (true,17) (by decide)
    (seen h (false,12) false rfl) (seen h (true,13) false rfl) (seen h (true,17) false rfl)
lemma c104 : Ban A (1196268651028480,0) := by
  intro h
  exact three z.row 13 true (false,13) (true,13) (true,17) (by decide)
    (seen h (false,13) true rfl) (seen h (true,13) true rfl) (seen h (true,17) true rfl)
lemma c105 : Ban A (0,1196268651028480) := by
  intro h
  exact three z.row 13 false (false,13) (true,13) (true,17) (by decide)
    (seen h (false,13) false rfl) (seen h (true,13) false rfl) (seen h (true,17) false rfl)
lemma c106 : Ban A (140737488379904,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,14) true rfl)
lemma c107 : Ban A (0,140737488379904) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,14) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,14) false rfl)
lemma c108 : Ban A (4503599627395072,0) := by
  intro h
  exact three z.row 14 true (false,13) (false,14) (true,19) (by decide)
    (seen h (false,13) true rfl) (seen h (false,14) true rfl) (seen h (true,19) true rfl)
lemma c109 : Ban A (0,4503599627395072) := by
  intro h
  exact three z.row 14 false (false,13) (false,14) (true,19) (by decide)
    (seen h (false,13) false rfl) (seen h (false,14) false rfl) (seen h (true,19) false rfl)
lemma c110 : Ban A (4644337115734016,0) := by
  intro h
  exact three z.row 14 true (false,13) (true,14) (true,19) (by decide)
    (seen h (false,13) true rfl) (seen h (true,14) true rfl) (seen h (true,19) true rfl)
lemma c111 : Ban A (0,4644337115734016) := by
  intro h
  exact three z.row 14 false (false,13) (true,14) (true,19) (by decide)
    (seen h (false,13) false rfl) (seen h (true,14) false rfl) (seen h (true,19) false rfl)
lemma c112 : Ban A (4644337115742208,0) := by
  intro h
  exact three z.row 14 true (false,14) (true,14) (true,19) (by decide)
    (seen h (false,14) true rfl) (seen h (true,14) true rfl) (seen h (true,19) true rfl)
lemma c113 : Ban A (0,4644337115742208) := by
  intro h
  exact three z.row 14 false (false,14) (true,14) (true,19) (by decide)
    (seen h (false,14) false rfl) (seen h (true,14) false rfl) (seen h (true,19) false rfl)
lemma c114 : Ban A (68719525888,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,3) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,3) true rfl)
lemma c115 : Ban A (0,68719525888) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,3) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,3) false rfl)
lemma c116 : Ban A (281474976759808,0) := by
  intro h
  exact three z.row 15 true (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) true rfl) (seen h (false,15) true rfl) (seen h (true,15) true rfl)
lemma c117 : Ban A (0,281474976759808) := by
  intro h
  exact three z.row 15 false (false,14) (false,15) (true,15) (by decide)
    (seen h (false,14) false rfl) (seen h (false,15) false rfl) (seen h (true,15) false rfl)
lemma c118 : Ban A (281543696203776,0) := by
  intro h
  exact three z.row 15 true (false,14) (true,3) (true,15) (by decide)
    (seen h (false,14) true rfl) (seen h (true,3) true rfl) (seen h (true,15) true rfl)
lemma c119 : Ban A (0,281543696203776) := by
  intro h
  exact three z.row 15 false (false,14) (true,3) (true,15) (by decide)
    (seen h (false,14) false rfl) (seen h (true,3) false rfl) (seen h (true,15) false rfl)
lemma c120 : Ban A (281543696220160,0) := by
  intro h
  exact three z.row 15 true (false,15) (true,3) (true,15) (by decide)
    (seen h (false,15) true rfl) (seen h (true,3) true rfl) (seen h (true,15) true rfl)
lemma c121 : Ban A (0,281543696220160) := by
  intro h
  exact three z.row 15 false (false,15) (true,3) (true,15) (by decide)
    (seen h (false,15) false rfl) (seen h (true,3) false rfl) (seen h (true,15) false rfl)
lemma c122 : Ban A (562949953519616,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,16) true rfl)
lemma c123 : Ban A (0,562949953519616) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,16) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,16) false rfl)
lemma c124 : Ban A (18014398509580288,0) := by
  intro h
  exact three z.row 16 true (false,15) (false,16) (true,21) (by decide)
    (seen h (false,15) true rfl) (seen h (false,16) true rfl) (seen h (true,21) true rfl)
lemma c125 : Ban A (0,18014398509580288) := by
  intro h
  exact three z.row 16 false (false,15) (false,16) (true,21) (by decide)
    (seen h (false,15) false rfl) (seen h (false,16) false rfl) (seen h (true,21) false rfl)
lemma c126 : Ban A (18577348462936064,0) := by
  intro h
  exact three z.row 16 true (false,15) (true,16) (true,21) (by decide)
    (seen h (false,15) true rfl) (seen h (true,16) true rfl) (seen h (true,21) true rfl)
lemma c127 : Ban A (0,18577348462936064) := by
  intro h
  exact three z.row 16 false (false,15) (true,16) (true,21) (by decide)
    (seen h (false,15) false rfl) (seen h (true,16) false rfl) (seen h (true,21) false rfl)
lemma c128 : Ban A (18577348462968832,0) := by
  intro h
  exact three z.row 16 true (false,16) (true,16) (true,21) (by decide)
    (seen h (false,16) true rfl) (seen h (true,16) true rfl) (seen h (true,21) true rfl)
lemma c129 : Ban A (0,18577348462968832) := by
  intro h
  exact three z.row 16 false (false,16) (true,16) (true,21) (by decide)
    (seen h (false,16) false rfl) (seen h (true,16) false rfl) (seen h (true,21) false rfl)
lemma c130 : Ban A (35184372285440,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,12) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,12) true rfl)
lemma c131 : Ban A (0,35184372285440) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,12) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,12) false rfl)
lemma c132 : Ban A (1125899907039232,0) := by
  intro h
  exact three z.row 17 true (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (false,17) true rfl) (seen h (true,17) true rfl)
lemma c133 : Ban A (0,1125899907039232) := by
  intro h
  exact three z.row 17 false (false,16) (false,17) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (false,17) false rfl) (seen h (true,17) false rfl)
lemma c134 : Ban A (1161084278996992,0) := by
  intro h
  exact three z.row 17 true (false,16) (true,12) (true,17) (by decide)
    (seen h (false,16) true rfl) (seen h (true,12) true rfl) (seen h (true,17) true rfl)
lemma c135 : Ban A (0,1161084278996992) := by
  intro h
  exact three z.row 17 false (false,16) (true,12) (true,17) (by decide)
    (seen h (false,16) false rfl) (seen h (true,12) false rfl) (seen h (true,17) false rfl)
lemma c136 : Ban A (1161084279062528,0) := by
  intro h
  exact three z.row 17 true (false,17) (true,12) (true,17) (by decide)
    (seen h (false,17) true rfl) (seen h (true,12) true rfl) (seen h (true,17) true rfl)
lemma c137 : Ban A (0,1161084279062528) := by
  intro h
  exact three z.row 17 false (false,17) (true,12) (true,17) (by decide)
    (seen h (false,17) false rfl) (seen h (true,12) false rfl) (seen h (true,17) false rfl)
lemma c138 : Ban A (562949953814528,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,16) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,16) true rfl)
lemma c139 : Ban A (0,562949953814528) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,16) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,16) false rfl)
lemma c140 : Ban A (2251799814078464,0) := by
  intro h
  exact three z.row 18 true (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (false,18) true rfl) (seen h (true,18) true rfl)
lemma c141 : Ban A (0,2251799814078464) := by
  intro h
  exact three z.row 18 false (false,17) (false,18) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (false,18) false rfl) (seen h (true,18) false rfl)
lemma c142 : Ban A (2814749767237632,0) := by
  intro h
  exact three z.row 18 true (false,17) (true,16) (true,18) (by decide)
    (seen h (false,17) true rfl) (seen h (true,16) true rfl) (seen h (true,18) true rfl)
lemma c143 : Ban A (0,2814749767237632) := by
  intro h
  exact three z.row 18 false (false,17) (true,16) (true,18) (by decide)
    (seen h (false,17) false rfl) (seen h (true,16) false rfl) (seen h (true,18) false rfl)
lemma c144 : Ban A (2814749767368704,0) := by
  intro h
  exact three z.row 18 true (false,18) (true,16) (true,18) (by decide)
    (seen h (false,18) true rfl) (seen h (true,16) true rfl) (seen h (true,18) true rfl)
lemma c145 : Ban A (0,2814749767368704) := by
  intro h
  exact three z.row 18 false (false,18) (true,16) (true,18) (by decide)
    (seen h (false,18) false rfl) (seen h (true,16) false rfl) (seen h (true,18) false rfl)
lemma c146 : Ban A (70368744964096,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,13) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,13) true rfl)
lemma c147 : Ban A (0,70368744964096) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,13) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,13) false rfl)
lemma c148 : Ban A (4503599628156928,0) := by
  intro h
  exact three z.row 19 true (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) true rfl) (seen h (false,19) true rfl) (seen h (true,19) true rfl)
lemma c149 : Ban A (0,4503599628156928) := by
  intro h
  exact three z.row 19 false (false,18) (false,19) (true,19) (by decide)
    (seen h (false,18) false rfl) (seen h (false,19) false rfl) (seen h (true,19) false rfl)
lemma c150 : Ban A (4573968371810304,0) := by
  intro h
  exact three z.row 19 true (false,18) (true,13) (true,19) (by decide)
    (seen h (false,18) true rfl) (seen h (true,13) true rfl) (seen h (true,19) true rfl)
lemma c151 : Ban A (0,4573968371810304) := by
  intro h
  exact three z.row 19 false (false,18) (true,13) (true,19) (by decide)
    (seen h (false,18) false rfl) (seen h (true,13) false rfl) (seen h (true,19) false rfl)
lemma c152 : Ban A (4573968372072448,0) := by
  intro h
  exact three z.row 19 true (false,19) (true,13) (true,19) (by decide)
    (seen h (false,19) true rfl) (seen h (true,13) true rfl) (seen h (true,19) true rfl)
lemma c153 : Ban A (0,4573968372072448) := by
  intro h
  exact three z.row 19 false (false,19) (true,13) (true,19) (by decide)
    (seen h (false,19) false rfl) (seen h (true,13) false rfl) (seen h (true,19) false rfl)
lemma c154 : Ban A (2251799815258112,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,18) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,18) true rfl)
lemma c155 : Ban A (0,2251799815258112) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,18) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,18) false rfl)
lemma c156 : Ban A (9007199256313856,0) := by
  intro h
  exact three z.row 20 true (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (false,20) true rfl) (seen h (true,20) true rfl)
lemma c157 : Ban A (0,9007199256313856) := by
  intro h
  exact three z.row 20 false (false,19) (false,20) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (false,20) false rfl) (seen h (true,20) false rfl)
lemma c158 : Ban A (11258999068950528,0) := by
  intro h
  exact three z.row 20 true (false,19) (true,18) (true,20) (by decide)
    (seen h (false,19) true rfl) (seen h (true,18) true rfl) (seen h (true,20) true rfl)
lemma c159 : Ban A (0,11258999068950528) := by
  intro h
  exact three z.row 20 false (false,19) (true,18) (true,20) (by decide)
    (seen h (false,19) false rfl) (seen h (true,18) false rfl) (seen h (true,20) false rfl)
lemma c160 : Ban A (11258999069474816,0) := by
  intro h
  exact three z.row 20 true (false,20) (true,18) (true,20) (by decide)
    (seen h (false,20) true rfl) (seen h (true,18) true rfl) (seen h (true,20) true rfl)
lemma c161 : Ban A (0,11258999069474816) := by
  intro h
  exact three z.row 20 false (false,20) (true,18) (true,20) (by decide)
    (seen h (false,20) false rfl) (seen h (true,18) false rfl) (seen h (true,20) false rfl)
lemma c162 : Ban A (140737491501056,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,14) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,14) true rfl)
lemma c163 : Ban A (0,140737491501056) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,14) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,14) false rfl)
lemma c164 : Ban A (18014398512627712,0) := by
  intro h
  exact three z.row 21 true (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (false,21) true rfl) (seen h (true,21) true rfl)
lemma c165 : Ban A (0,18014398512627712) := by
  intro h
  exact three z.row 21 false (false,20) (false,21) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (false,21) false rfl) (seen h (true,21) false rfl)
lemma c166 : Ban A (18155135998885888,0) := by
  intro h
  exact three z.row 21 true (false,20) (true,14) (true,21) (by decide)
    (seen h (false,20) true rfl) (seen h (true,14) true rfl) (seen h (true,21) true rfl)
lemma c167 : Ban A (0,18155135998885888) := by
  intro h
  exact three z.row 21 false (false,20) (true,14) (true,21) (by decide)
    (seen h (false,20) false rfl) (seen h (true,14) false rfl) (seen h (true,21) false rfl)
lemma c168 : Ban A (18155135999934464,0) := by
  intro h
  exact three z.row 21 true (false,21) (true,14) (true,21) (by decide)
    (seen h (false,21) true rfl) (seen h (true,14) true rfl) (seen h (true,21) true rfl)
lemma c169 : Ban A (0,18155135999934464) := by
  intro h
  exact three z.row 21 false (false,21) (true,14) (true,21) (by decide)
    (seen h (false,21) false rfl) (seen h (true,14) false rfl) (seen h (true,21) false rfl)
lemma c170 : Ban A (9007199261032448,0) := by
  intro h
  exact three z.row 22 true (false,21) (false,22) (true,20) (by decide)
    (seen h (false,21) true rfl) (seen h (false,22) true rfl) (seen h (true,20) true rfl)
lemma c171 : Ban A (0,9007199261032448) := by
  intro h
  exact three z.row 22 false (false,21) (false,22) (true,20) (by decide)
    (seen h (false,21) false rfl) (seen h (false,22) false rfl) (seen h (true,20) false rfl)
lemma c172 : Ban A (36028797025255424,0) := by
  intro h
  exact three z.row 22 true (false,21) (false,22) (true,22) (by decide)
    (seen h (false,21) true rfl) (seen h (false,22) true rfl) (seen h (true,22) true rfl)
lemma c173 : Ban A (0,36028797025255424) := by
  intro h
  exact three z.row 22 false (false,21) (false,22) (true,22) (by decide)
    (seen h (false,21) false rfl) (seen h (false,22) false rfl) (seen h (true,22) false rfl)
lemma c174 : Ban A (45035996275802112,0) := by
  intro h
  exact three z.row 22 true (false,21) (true,20) (true,22) (by decide)
    (seen h (false,21) true rfl) (seen h (true,20) true rfl) (seen h (true,22) true rfl)
lemma c175 : Ban A (0,45035996275802112) := by
  intro h
  exact three z.row 22 false (false,21) (true,20) (true,22) (by decide)
    (seen h (false,21) false rfl) (seen h (true,20) false rfl) (seen h (true,22) false rfl)
lemma c176 : Ban A (45035996277899264,0) := by
  intro h
  exact three z.row 22 true (false,22) (true,20) (true,22) (by decide)
    (seen h (false,22) true rfl) (seen h (true,20) true rfl) (seen h (true,22) true rfl)
lemma c177 : Ban A (0,45035996277899264) := by
  intro h
  exact three z.row 22 false (false,22) (true,20) (true,22) (by decide)
    (seen h (false,22) false rfl) (seen h (true,20) false rfl) (seen h (true,22) false rfl)
lemma c178 : Ban A (0,72057594050510848) := by
  intro h
  exact three z.row 23 false (false,22) (false,23) (true,23) (by decide)
    (seen h (false,22) false rfl) (seen h (false,23) false rfl) (seen h (true,23) false rfl)
lemma c179 : Ban A (288230376164294656,0) := by
  intro h
  exact three z.row 23 true (false,22) (false,23) (true,25) (by decide)
    (seen h (false,22) true rfl) (seen h (false,23) true rfl) (seen h (true,25) true rfl)
lemma c180 : Ban A (0,360287970193833984) := by
  intro h
  exact three z.row 23 false (false,22) (true,23) (true,25) (by decide)
    (seen h (false,22) false rfl) (seen h (true,23) false rfl) (seen h (true,25) false rfl)
lemma c181 : Ban A (0,360287970198028288) := by
  intro h
  exact three z.row 23 false (false,23) (true,23) (true,25) (by decide)
    (seen h (false,23) false rfl) (seen h (true,23) false rfl) (seen h (true,25) false rfl)
lemma c182 : Ban A (144115188101021696,0) := by
  intro h
  exact three z.row 24 true (false,23) (false,24) (true,24) (by decide)
    (seen h (false,23) true rfl) (seen h (false,24) true rfl) (seen h (true,24) true rfl)
lemma c183 : Ban A (0,144115188101021696) := by
  intro h
  exact three z.row 24 false (false,23) (false,24) (true,24) (by decide)
    (seen h (false,23) false rfl) (seen h (false,24) false rfl) (seen h (true,24) false rfl)
lemma c184 : Ban A (9223372036879941632,0) := by
  intro h
  exact three z.row 24 true (false,23) (false,24) (true,30) (by decide)
    (seen h (false,23) true rfl) (seen h (false,24) true rfl) (seen h (true,30) true rfl)
lemma c185 : Ban A (0,9223372036879941632) := by
  intro h
  exact three z.row 24 false (false,23) (false,24) (true,30) (by decide)
    (seen h (false,23) false rfl) (seen h (false,24) false rfl) (seen h (true,30) false rfl)
lemma c186 : Ban A (9367487224939020288,0) := by
  intro h
  exact three z.row 24 true (false,23) (true,24) (true,30) (by decide)
    (seen h (false,23) true rfl) (seen h (true,24) true rfl) (seen h (true,30) true rfl)
lemma c187 : Ban A (0,9367487224939020288) := by
  intro h
  exact three z.row 24 false (false,23) (true,24) (true,30) (by decide)
    (seen h (false,23) false rfl) (seen h (true,24) false rfl) (seen h (true,30) false rfl)
lemma c188 : Ban A (9367487224947408896,0) := by
  intro h
  exact three z.row 24 true (false,24) (true,24) (true,30) (by decide)
    (seen h (false,24) true rfl) (seen h (true,24) true rfl) (seen h (true,30) true rfl)
lemma c189 : Ban A (0,9367487224947408896) := by
  intro h
  exact three z.row 24 false (false,24) (true,24) (true,30) (by decide)
    (seen h (false,24) false rfl) (seen h (true,24) false rfl) (seen h (true,30) false rfl)
lemma c190 : Ban A (288230376202043392,0) := by
  intro h
  exact three z.row 25 true (false,24) (false,25) (true,25) (by decide)
    (seen h (false,24) true rfl) (seen h (false,25) true rfl) (seen h (true,25) true rfl)
lemma c191 : Ban A (0,288230376202043392) := by
  intro h
  exact three z.row 25 false (false,24) (false,25) (true,25) (by decide)
    (seen h (false,24) false rfl) (seen h (false,25) false rfl) (seen h (true,25) false rfl)
lemma c192 : Ban A (18446744073759883264,0) := by
  intro h
  exact three z.row 25 true (false,24) (false,25) (true,31) (by decide)
    (seen h (false,24) true rfl) (seen h (false,25) true rfl) (seen h (true,31) true rfl)
lemma c193 : Ban A (0,18446744073759883264) := by
  intro h
  exact three z.row 25 false (false,24) (false,25) (true,31) (by decide)
    (seen h (false,24) false rfl) (seen h (false,25) false rfl) (seen h (true,31) false rfl)
lemma c194 : Ban A (18734974449878040576,0) := by
  intro h
  exact three z.row 25 true (false,24) (true,25) (true,31) (by decide)
    (seen h (false,24) true rfl) (seen h (true,25) true rfl) (seen h (true,31) true rfl)
lemma c195 : Ban A (0,18734974449878040576) := by
  intro h
  exact three z.row 25 false (false,24) (true,25) (true,31) (by decide)
    (seen h (false,24) false rfl) (seen h (true,25) false rfl) (seen h (true,31) false rfl)
lemma c196 : Ban A (18734974449894817792,0) := by
  intro h
  exact three z.row 25 true (false,25) (true,25) (true,31) (by decide)
    (seen h (false,25) true rfl) (seen h (true,25) true rfl) (seen h (true,31) true rfl)
lemma c197 : Ban A (0,18734974449894817792) := by
  intro h
  exact three z.row 25 false (false,25) (true,25) (true,31) (by decide)
    (seen h (false,25) false rfl) (seen h (true,25) false rfl) (seen h (true,31) false rfl)
lemma c198 : Ban A (576460752404086784,0) := by
  intro h
  exact three z.row 26 true (false,25) (false,26) (true,26) (by decide)
    (seen h (false,25) true rfl) (seen h (false,26) true rfl) (seen h (true,26) true rfl)
lemma c199 : Ban A (0,576460752404086784) := by
  intro h
  exact three z.row 26 false (false,25) (false,26) (true,26) (by decide)
    (seen h (false,25) false rfl) (seen h (false,26) false rfl) (seen h (true,26) false rfl)
lemma c200 : Ban A (2305843009314357248,0) := by
  intro h
  exact three z.row 26 true (false,25) (false,26) (true,28) (by decide)
    (seen h (false,25) true rfl) (seen h (false,26) true rfl) (seen h (true,28) true rfl)
lemma c201 : Ban A (0,2305843009314357248) := by
  intro h
  exact three z.row 26 false (false,25) (false,26) (true,28) (by decide)
    (seen h (false,25) false rfl) (seen h (false,26) false rfl) (seen h (true,28) false rfl)
lemma c202 : Ban A (2882303761550671872,0) := by
  intro h
  exact three z.row 26 true (false,25) (true,26) (true,28) (by decide)
    (seen h (false,25) true rfl) (seen h (true,26) true rfl) (seen h (true,28) true rfl)
lemma c203 : Ban A (0,2882303761550671872) := by
  intro h
  exact three z.row 26 false (false,25) (true,26) (true,28) (by decide)
    (seen h (false,25) false rfl) (seen h (true,26) false rfl) (seen h (true,28) false rfl)
lemma c204 : Ban A (2882303761584226304,0) := by
  intro h
  exact three z.row 26 true (false,26) (true,26) (true,28) (by decide)
    (seen h (false,26) true rfl) (seen h (true,26) true rfl) (seen h (true,28) true rfl)
lemma c205 : Ban A (0,2882303761584226304) := by
  intro h
  exact three z.row 26 false (false,26) (true,26) (true,28) (by decide)
    (seen h (false,26) false rfl) (seen h (true,26) false rfl) (seen h (true,28) false rfl)
lemma c206 : Ban A (8791261184,0) := by
  intro h
  exact three z.row 27 true (false,26) (false,27) (true,0) (by decide)
    (seen h (false,26) true rfl) (seen h (false,27) true rfl) (seen h (true,0) true rfl)
lemma c207 : Ban A (0,8791261184) := by
  intro h
  exact three z.row 27 false (false,26) (false,27) (true,0) (by decide)
    (seen h (false,26) false rfl) (seen h (false,27) false rfl) (seen h (true,0) false rfl)
lemma c208 : Ban A (1152921504808173568,0) := by
  intro h
  exact three z.row 27 true (false,26) (false,27) (true,27) (by decide)
    (seen h (false,26) true rfl) (seen h (false,27) true rfl) (seen h (true,27) true rfl)
lemma c209 : Ban A (0,1152921504808173568) := by
  intro h
  exact three z.row 27 false (false,26) (false,27) (true,27) (by decide)
    (seen h (false,26) false rfl) (seen h (false,27) false rfl) (seen h (true,27) false rfl)
lemma c210 : Ban A (1152921513263890432,0) := by
  intro h
  exact three z.row 27 true (false,26) (true,0) (true,27) (by decide)
    (seen h (false,26) true rfl) (seen h (true,0) true rfl) (seen h (true,27) true rfl)
lemma c211 : Ban A (0,1152921513263890432) := by
  intro h
  exact three z.row 27 false (false,26) (true,0) (true,27) (by decide)
    (seen h (false,26) false rfl) (seen h (true,0) false rfl) (seen h (true,27) false rfl)
lemma c212 : Ban A (1152921513330999296,0) := by
  intro h
  exact three z.row 27 true (false,27) (true,0) (true,27) (by decide)
    (seen h (false,27) true rfl) (seen h (true,0) true rfl) (seen h (true,27) true rfl)
lemma c213 : Ban A (0,1152921513330999296) := by
  intro h
  exact three z.row 27 false (false,27) (true,0) (true,27) (by decide)
    (seen h (false,27) false rfl) (seen h (true,0) false rfl) (seen h (true,27) false rfl)
lemma c214 : Ban A (2305843009616347136,0) := by
  intro h
  exact three z.row 28 true (false,27) (false,28) (true,28) (by decide)
    (seen h (false,27) true rfl) (seen h (false,28) true rfl) (seen h (true,28) true rfl)
lemma c215 : Ban A (0,2305843009616347136) := by
  intro h
  exact three z.row 28 false (false,27) (false,28) (true,28) (by decide)
    (seen h (false,27) false rfl) (seen h (false,28) false rfl) (seen h (true,28) false rfl)
lemma c216 : Ban A (36893488147821756416,0) := by
  intro h
  exact three z.row 28 true (false,27) (false,28) (true,32) (by decide)
    (seen h (false,27) true rfl) (seen h (false,28) true rfl) (seen h (true,32) true rfl)
lemma c217 : Ban A (0,36893488147821756416) := by
  intro h
  exact three z.row 28 false (false,27) (false,28) (true,32) (by decide)
    (seen h (false,27) false rfl) (seen h (false,28) false rfl) (seen h (true,32) false rfl)
lemma c218 : Ban A (39199331156767014912,0) := by
  intro h
  exact three z.row 28 true (false,27) (true,28) (true,32) (by decide)
    (seen h (false,27) true rfl) (seen h (true,28) true rfl) (seen h (true,32) true rfl)
lemma c219 : Ban A (0,39199331156767014912) := by
  intro h
  exact three z.row 28 false (false,27) (true,28) (true,32) (by decide)
    (seen h (false,27) false rfl) (seen h (true,28) false rfl) (seen h (true,32) false rfl)
lemma c220 : Ban A (39199331156901232640,0) := by
  intro h
  exact three z.row 28 true (false,28) (true,28) (true,32) (by decide)
    (seen h (false,28) true rfl) (seen h (true,28) true rfl) (seen h (true,32) true rfl)
lemma c221 : Ban A (0,39199331156901232640) := by
  intro h
  exact three z.row 28 false (false,28) (true,28) (true,32) (by decide)
    (seen h (false,28) false rfl) (seen h (true,28) false rfl) (seen h (true,32) false rfl)
lemma c222 : Ban A (144115188881162240,0) := by
  intro h
  exact three z.row 29 true (false,28) (false,29) (true,24) (by decide)
    (seen h (false,28) true rfl) (seen h (false,29) true rfl) (seen h (true,24) true rfl)
lemma c223 : Ban A (0,144115188881162240) := by
  intro h
  exact three z.row 29 false (false,28) (false,29) (true,24) (by decide)
    (seen h (false,28) false rfl) (seen h (false,29) false rfl) (seen h (true,24) false rfl)
lemma c224 : Ban A (4611686019232694272,0) := by
  intro h
  exact three z.row 29 true (false,28) (false,29) (true,29) (by decide)
    (seen h (false,28) true rfl) (seen h (false,29) true rfl) (seen h (true,29) true rfl)
lemma c225 : Ban A (0,4611686019232694272) := by
  intro h
  exact three z.row 29 false (false,28) (false,29) (true,29) (by decide)
    (seen h (false,28) false rfl) (seen h (false,29) false rfl) (seen h (true,29) false rfl)
lemma c226 : Ban A (4755801206771679232,0) := by
  intro h
  exact three z.row 29 true (false,28) (true,24) (true,29) (by decide)
    (seen h (false,28) true rfl) (seen h (true,24) true rfl) (seen h (true,29) true rfl)
lemma c227 : Ban A (0,4755801206771679232) := by
  intro h
  exact three z.row 29 false (false,28) (true,24) (true,29) (by decide)
    (seen h (false,28) false rfl) (seen h (true,24) false rfl) (seen h (true,29) false rfl)
lemma c228 : Ban A (4755801207040114688,0) := by
  intro h
  exact three z.row 29 true (false,29) (true,24) (true,29) (by decide)
    (seen h (false,29) true rfl) (seen h (true,24) true rfl) (seen h (true,29) true rfl)
lemma c229 : Ban A (0,4755801207040114688) := by
  intro h
  exact three z.row 29 false (false,29) (true,24) (true,29) (by decide)
    (seen h (false,29) false rfl) (seen h (true,24) false rfl) (seen h (true,29) false rfl)
lemma c230 : Ban A (17593796657152,0) := by
  intro h
  exact three z.row 30 true (false,29) (false,30) (true,11) (by decide)
    (seen h (false,29) true rfl) (seen h (false,30) true rfl) (seen h (true,11) true rfl)
lemma c231 : Ban A (0,17593796657152) := by
  intro h
  exact three z.row 30 false (false,29) (false,30) (true,11) (by decide)
    (seen h (false,29) false rfl) (seen h (false,30) false rfl) (seen h (true,11) false rfl)
lemma c232 : Ban A (9223372038465388544,0) := by
  intro h
  exact three z.row 30 true (false,29) (false,30) (true,30) (by decide)
    (seen h (false,29) true rfl) (seen h (false,30) true rfl) (seen h (true,30) true rfl)
lemma c233 : Ban A (0,9223372038465388544) := by
  intro h
  exact three z.row 30 false (false,29) (false,30) (true,30) (by decide)
    (seen h (false,29) false rfl) (seen h (false,30) false rfl) (seen h (true,30) false rfl)
lemma c234 : Ban A (9223389629577691136,0) := by
  intro h
  exact three z.row 30 true (false,29) (true,11) (true,30) (by decide)
    (seen h (false,29) true rfl) (seen h (true,11) true rfl) (seen h (true,30) true rfl)
lemma c235 : Ban A (0,9223389629577691136) := by
  intro h
  exact three z.row 30 false (false,29) (true,11) (true,30) (by decide)
    (seen h (false,29) false rfl) (seen h (true,11) false rfl) (seen h (true,30) false rfl)
lemma c236 : Ban A (9223389630114562048,0) := by
  intro h
  exact three z.row 30 true (false,30) (true,11) (true,30) (by decide)
    (seen h (false,30) true rfl) (seen h (true,11) true rfl) (seen h (true,30) true rfl)
lemma c237 : Ban A (0,9223389630114562048) := by
  intro h
  exact three z.row 30 false (false,30) (true,11) (true,30) (by decide)
    (seen h (false,30) false rfl) (seen h (true,11) false rfl) (seen h (true,30) false rfl)
lemma c238 : Ban A (576460755524648960,0) := by
  intro h
  exact three z.row 31 true (false,30) (false,31) (true,26) (by decide)
    (seen h (false,30) true rfl) (seen h (false,31) true rfl) (seen h (true,26) true rfl)
lemma c239 : Ban A (0,576460755524648960) := by
  intro h
  exact three z.row 31 false (false,30) (false,31) (true,26) (by decide)
    (seen h (false,30) false rfl) (seen h (false,31) false rfl) (seen h (true,26) false rfl)
lemma c240 : Ban A (18446744076930777088,0) := by
  intro h
  exact three z.row 31 true (false,30) (false,31) (true,31) (by decide)
    (seen h (false,30) true rfl) (seen h (false,31) true rfl) (seen h (true,31) true rfl)
lemma c241 : Ban A (0,18446744076930777088) := by
  intro h
  exact three z.row 31 false (false,30) (false,31) (true,31) (by decide)
    (seen h (false,30) false rfl) (seen h (false,31) false rfl) (seen h (true,31) false rfl)
lemma c242 : Ban A (19023204827086716928,0) := by
  intro h
  exact three z.row 31 true (false,30) (true,26) (true,31) (by decide)
    (seen h (false,30) true rfl) (seen h (true,26) true rfl) (seen h (true,31) true rfl)
lemma c243 : Ban A (0,19023204827086716928) := by
  intro h
  exact three z.row 31 false (false,30) (true,26) (true,31) (by decide)
    (seen h (false,30) false rfl) (seen h (true,26) false rfl) (seen h (true,31) false rfl)
lemma c244 : Ban A (19023204828160458752,0) := by
  intro h
  exact three z.row 31 true (false,31) (true,26) (true,31) (by decide)
    (seen h (false,31) true rfl) (seen h (true,26) true rfl) (seen h (true,31) true rfl)
lemma c245 : Ban A (0,19023204828160458752) := by
  intro h
  exact three z.row 31 false (false,31) (true,26) (true,31) (by decide)
    (seen h (false,31) false rfl) (seen h (true,26) false rfl) (seen h (true,31) false rfl)
lemma c246 : Ban A (4611686024869838848,0) := by
  intro h
  exact three z.row 32 true (false,31) (false,32) (true,29) (by decide)
    (seen h (false,31) true rfl) (seen h (false,32) true rfl) (seen h (true,29) true rfl)
lemma c247 : Ban A (0,4611686024869838848) := by
  intro h
  exact three z.row 32 false (false,31) (false,32) (true,29) (by decide)
    (seen h (false,31) false rfl) (seen h (false,32) false rfl) (seen h (true,29) false rfl)
lemma c248 : Ban A (36893488153861554176,0) := by
  intro h
  exact three z.row 32 true (false,31) (false,32) (true,32) (by decide)
    (seen h (false,31) true rfl) (seen h (false,32) true rfl) (seen h (true,32) true rfl)
lemma c249 : Ban A (0,36893488153861554176) := by
  intro h
  exact three z.row 32 false (false,31) (false,32) (true,32) (by decide)
    (seen h (false,31) false rfl) (seen h (false,32) false rfl) (seen h (true,32) false rfl)
lemma c250 : Ban A (41505174167993974784,0) := by
  intro h
  exact three z.row 32 true (false,31) (true,29) (true,32) (by decide)
    (seen h (false,31) true rfl) (seen h (true,29) true rfl) (seen h (true,32) true rfl)
lemma c251 : Ban A (0,41505174167993974784) := by
  intro h
  exact three z.row 32 false (false,31) (true,29) (true,32) (by decide)
    (seen h (false,31) false rfl) (seen h (true,29) false rfl) (seen h (true,32) false rfl)
lemma c252 : Ban A (41505174170141458432,0) := by
  intro h
  exact three z.row 32 true (false,32) (true,29) (true,32) (by decide)
    (seen h (false,32) true rfl) (seen h (true,29) true rfl) (seen h (true,32) true rfl)
lemma c253 : Ban A (0,41505174170141458432) := by
  intro h
  exact three z.row 32 false (false,32) (true,29) (true,32) (by decide)
    (seen h (false,32) false rfl) (seen h (true,29) false rfl) (seen h (true,32) false rfl)
lemma c254 : Ban A (36029449853992978,0) := by
  intro h
  exact shut h z.conn 28 2 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c255 : Ban A (7009386627144,0) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c256 : Ban A (0,7009386627144) := by
  intro h
  exact shut h z.conn 112 4 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c257 : Ban A (154618822853,0) := by
  intro h
  exact shut h z.conn 134 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c258 : Ban A (0,154618822853) := by
  intro h
  exact shut h z.conn 134 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c259 : Ban A (10479720202528,0) := by
  intro h
  exact shut h z.conn 448 6 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c260 : Ban A (0,10479720202528) := by
  intro h
  exact shut h z.conn 448 6 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c261 : Ban A (288089226347648,0) := by
  intro h
  exact shut h z.conn 1792 8 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c262 : Ban A (0,288089226347648) := by
  intro h
  exact shut h z.conn 1792 8 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c263 : Ban A (70368744384512,72057594037927936) := by
  intro h
  exact shut h z.conn 143360 12 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c264 : Ban A (21427282602393600,0) := by
  intro h
  exact shut h z.conn 458752 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c265 : Ban A (0,21427282602393600) := by
  intro h
  exact shut h z.conn 458752 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c266 : Ban A (1266637396004864,0) := by
  intro h
  exact shut h z.conn 548864 13 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c267 : Ban A (0,1266637396004864) := by
  intro h
  exact shut h z.conn 548864 13 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c268 : Ban A (14144117580890112,0) := by
  intro h
  exact shut h z.conn 1835008 18 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c269 : Ban A (0,14144117580890112) := by
  intro h
  exact shut h z.conn 1835008 18 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c270 : Ban A (56435732835205120,0) := by
  intro h
  exact shut h z.conn 7340032 20 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c271 : Ban A (0,56435732835205120) := by
  intro h
  exact shut h z.conn 7340032 20 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c272 : Ban A (0,27886288892715859968) := by
  intro h
  exact shut h z.conn 58720256 23 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c273 : Ban A (38622870413221298176,0) := by
  intro h
  exact shut h z.conn 469762048 26 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c274 : Ban A (0,38622870413221298176) := by
  intro h
  exact shut h z.conn 469762048 26 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c275 : Ban A (4611703611980775424,0) := by
  intro h
  exact shut h z.conn 1627389952 24 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c276 : Ban A (0,4611703611980775424) := by
  intro h
  exact shut h z.conn 1627389952 24 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c277 : Ban A (2594073388670517248,0) := by
  intro h
  exact shut h z.conn 2248146944 25 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c278 : Ban A (0,2594073388670517248) := by
  intro h
  exact shut h z.conn 2248146944 25 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c279 : Ban A (2449958204403089408,0) := by
  intro h
  exact shut h z.conn 5100273664 28 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c280 : Ban A (0,2449958204403089408) := by
  intro h
  exact shut h z.conn 5100273664 28 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) false rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c281 : Ban A (9637906612944,0) := by
  intro h
  exact shut h z.conn 864 5 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c282 : Ban A (0,9637906612944) := by
  intro h
  exact shut h z.conn 864 5 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c283 : Ban A (15427522527811,0) := by
  intro h
  exact shut h z.conn 898 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c284 : Ban A (0,15427522527811) := by
  intro h
  exact shut h z.conn 898 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c285 : Ban A (9147936746209280,0) := by
  intro h
  exact shut h z.conn 3473408 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c286 : Ban A (0,9147936746209280) := by
  intro h
  exact shut h z.conn 3473408 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c287 : Ban A (29343766324469760,0) := by
  intro h
  exact shut h z.conn 3686400 14 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c288 : Ban A (0,29343766324469760) := by
  intro h
  exact shut h z.conn 3686400 14 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c289 : Ban A (46405090563399352320,72057598332895232) := by
  intro h
  exact shut h z.conn 4857004032 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c290 : Ban A (42081634919286571008,72057598332895232) := by
  intro h
  exact shut h z.conn 6484393984 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c291 : Ban A (65284197795112157184,0) := by
  intro h
  exact shut h z.conn 8053063680 29 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c292 : Ban A (0,65284197795112157184) := by
  intro h
  exact shut h z.conn 8053063680 29 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) false rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c293 : Ban A (9225589752520,0) := by
  intro h
  exact shut h z.conn 880 4 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c294 : Ban A (0,9225589752520) := by
  intro h
  exact shut h z.conn 880 4 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c295 : Ban A (15530601742917,0) := by
  intro h
  exact shut h z.conn 902 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c296 : Ban A (0,15530601742917) := by
  intro h
  exact shut h z.conn 902 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c297 : Ban A (13778255086115,0) := by
  intro h
  exact shut h z.conn 962 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c298 : Ban A (0,13778255086115) := by
  intro h
  exact shut h z.conn 962 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c299 : Ban A (10771777978896,0) := by
  intro h
  exact shut h z.conn 992 5 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c300 : Ban A (0,10771777978896) := by
  intro h
  exact shut h z.conn 992 5 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c301 : Ban A (282316790301904,0) := by
  intro h
  exact shut h z.conn 1888 5 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c302 : Ban A (0,282316790301904) := by
  intro h
  exact shut h z.conn 1888 5 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c303 : Ban A (288106406216771,0) := by
  intro h
  exact shut h z.conn 1922 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c304 : Ban A (0,288106406216771) := by
  intro h
  exact shut h z.conn 1922 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c305 : Ban A (10309021024944128,0) := by
  intro h
  exact shut h z.conn 3604480 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c306 : Ban A (0,10309021024944128) := by
  intro h
  exact shut h z.conn 3604480 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c307 : Ban A (30399297487130624,0) := by
  intro h
  exact shut h z.conn 3694592 13 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c308 : Ban A (0,30399297487130624) := by
  intro h
  exact shut h z.conn 3694592 13 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c309 : Ban A (27654916464074752,0) := by
  intro h
  exact shut h z.conn 3948544 14 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c310 : Ban A (0,27654916464074752) := by
  intro h
  exact shut h z.conn 3948544 14 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c311 : Ban A (13721905116971008,0) := by
  intro h
  exact shut h z.conn 3997696 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c312 : Ban A (0,13721905116971008) := by
  intro h
  exact shut h z.conn 3997696 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c313 : Ban A (36169534512529408,0) := by
  intro h
  exact shut h z.conn 7667712 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c314 : Ban A (0,36169534512529408) := by
  intro h
  exact shut h z.conn 7667712 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c315 : Ban A (56365364090789888,0) := by
  intro h
  exact shut h z.conn 7880704 14 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c316 : Ban A (0,56365364090789888) := by
  intro h
  exact shut h z.conn 7880704 14 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c317 : Ban A (64563604260973969408,72057598332895232) := by
  intro h
  exact shut h z.conn 4890558464 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c318 : Ban A (11817445425059725312,72057598332895232) := by
  intro h
  exact shut h z.conn 5125439488 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c319 : Ban A (51449122144192036864,72057598332895232) := by
  intro h
  exact shut h z.conn 6501171200 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c320 : Ban A (43811017176230395904,72057598332895232) := by
  intro h
  exact shut h z.conn 6551502848 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c321 : Ban A (55916710570206691328,0) := by
  intro h
  exact shut h z.conn 8069840896 24 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c322 : Ban A (0,55916710570206691328) := by
  intro h
  exact shut h z.conn 8069840896 24 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) false rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c323 : Ban A (30696552656772530176,0) := by
  intro h
  exact shut h z.conn 8321499136 28 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c324 : Ban A (0,30696552656772530176) := by
  intro h
  exact shut h z.conn 8321499136 28 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) false rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c325 : Ban A (0,36036837197742210) := by
  intro h
  exact shut h z.conn 252 2 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c326 : Ban A (0,8813272891709) := by
  intro h
  exact shut h z.conn 470 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c327 : Ban A (13881334301221,0) := by
  intro h
  exact shut h z.conn 966 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c328 : Ban A (0,13881334301221) := by
  intro h
  exact shut h z.conn 966 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c329 : Ban A (10359461118472,0) := by
  intro h
  exact shut h z.conn 1008 4 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c330 : Ban A (0,10359461118472) := by
  intro h
  exact shut h z.conn 1008 4 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c331 : Ban A (281904473441480,0) := by
  intro h
  exact shut h z.conn 1904 4 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c332 : Ban A (0,281904473441480) := by
  intro h
  exact shut h z.conn 1904 4 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c333 : Ban A (288209485431877,0) := by
  intro h
  exact shut h z.conn 1926 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c334 : Ban A (0,288209485431877) := by
  intro h
  exact shut h z.conn 1926 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c335 : Ban A (286457138775075,0) := by
  intro h
  exact shut h z.conn 1986 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c336 : Ban A (0,286457138775075) := by
  intro h
  exact shut h z.conn 1986 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c337 : Ban A (283450661667856,0) := by
  intro h
  exact shut h z.conn 2016 5 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c338 : Ban A (0,283450661667856) := by
  intro h
  exact shut h z.conn 2016 5 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c339 : Ban A (28710447626735616,0) := by
  intro h
  exact shut h z.conn 3956736 13 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c340 : Ban A (0,28710447626735616) := by
  intro h
  exact shut h z.conn 3956736 13 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c341 : Ban A (14882989395705856,0) := by
  intro h
  exact shut h z.conn 4128768 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c342 : Ban A (0,14882989395705856) := by
  intro h
  exact shut h z.conn 4128768 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c343 : Ban A (37330618791264256,0) := by
  intro h
  exact shut h z.conn 7798784 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c344 : Ban A (0,37330618791264256) := by
  intro h
  exact shut h z.conn 7798784 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c345 : Ban A (57420895253450752,0) := by
  intro h
  exact shut h z.conn 7888896 13 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c346 : Ban A (0,57420895253450752) := by
  intro h
  exact shut h z.conn 7888896 13 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c347 : Ban A (54676514230394880,0) := by
  intro h
  exact shut h z.conn 8142848 14 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c348 : Ban A (0,54676514230394880) := by
  intro h
  exact shut h z.conn 8142848 14 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c349 : Ban A (40743502883291136,0) := by
  intro h
  exact shut h z.conn 8192000 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c350 : Ban A (0,40743502883291136) := by
  intro h
  exact shut h z.conn 8192000 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c351 : Ban A (0,69823808623494561792) := by
  intro h
  exact shut h z.conn 931135488 23 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c352 : Ban A (0,5260221959408451584) := by
  intro h
  exact shut h z.conn 3816816640 23 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c353 : Ban A (29975959122634342400,72057598332895232) := by
  intro h
  exact shut h z.conn 5158993920 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c354 : Ban A (53178504401135861760,72057598332895232) := by
  intro h
  exact shut h z.conn 6568280064 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c355 : Ban A (19743780780921323520,0) := by
  intro h
  exact shut h z.conn 7449083904 26 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c356 : Ban A (21329065431867064320,0) := by
  intro h
  exact shut h z.conn 8338276352 24 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c357 : Ban A (0,21329065431867064320) := by
  intro h
  exact shut h z.conn 8338276352 24 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) false rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c358 : Ban A (286560217990181,0) := by
  intro h
  exact shut h z.conn 1990 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c359 : Ban A (0,286560217990181) := by
  intro h
  exact shut h z.conn 1990 1 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c360 : Ban A (283038344807432,0) := by
  intro h
  exact shut h z.conn 2032 4 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c361 : Ban A (0,283038344807432) := by
  intro h
  exact shut h z.conn 2032 4 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c362 : Ban A (55732045393055744,0) := by
  intro h
  exact shut h z.conn 8151040 13 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c363 : Ban A (0,55732045393055744) := by
  intro h
  exact shut h z.conn 8151040 13 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c364 : Ban A (41904587162025984,0) := by
  intro h
  exact shut h z.conn 8323072 16 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c365 : Ban A (0,41904587162025984) := by
  intro h
  exact shut h z.conn 8323072 16 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c366 : Ban A (0,6989604216352276480) := by
  intro h
  exact shut h z.conn 3883925504 23 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c367 : Ban A (9042383628980224,0) := by
  intro h
  exact shut h z.conn 4153344 13 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c368 : Ban A (0,9042383628980224) := by
  intro h
  exact shut h z.conn 4153344 13 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c369 : Ban A (288247972842438656,0) := by
  intro h
  exact shut h z.conn 8438939648 24 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c370 : Ban A (4294967296,8804682957324) := by
  intro h
  exact shut h z.conn 1015 0 3 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c371 : Ban A (0,9323927325118464) := by
  intro h
  exact shut h z.conn 4186112 13 0 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c372 : Ban A (17592391565312,72057598332895232) := by
  intro h
  exact shut h z.conn 8447328256 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c373 : Ban A (0,72075190724460544) := by
  intro h
  exact shut h z.conn 8447328256 23 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c374 : Ban A (1441169485837893632,0) := by
  intro h
  exact shut h z.conn 8573157376 24 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c375 : Ban A (36310615593059329,0) := by
  intro h
  exact shut h z.conn 2046 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c376 : Ban A (36028797023209472,72057594037927936) := by
  intro h
  exact shut h z.conn 8351744 12 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c377 : Ban A (36345525091438592,0) := by
  intro h
  exact shut h z.conn 8380416 13 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c378 : Ban A (288230389045005312,0) := by
  intro h
  exact shut h z.conn 8573159424 11 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c379 : Ban A (1152939105387020288,72057598332895232) := by
  intro h
  exact shut h z.conn 8581545984 23 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c380 : Ban A (0,1224996703719915520) := by
  intro h
  exact shut h z.conn 8581545984 23 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c381 : Ban A (36310349305086976,4294967296) := by
  intro h
  exact shut h z.conn 2047 0 11 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) false rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c382 : Ban A (36029071896921089,0) := by
  intro h
  exact shut h z.conn 34814 1 0 (by decide) false
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c383 : Ban A (36310340719347712,72057594037927936) := by
  intro h
  exact shut h z.conn 8384512 12 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c384 : Ban A (1152939371674992641,72057594037927936) := by
  intro h
  exact shut h z.conn 8581545985 0 1 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c385 : Ban A (0,72057606927027200) := by
  intro h
  exact shut h z.conn 8581548032 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; rw [seen h (false,32) false rfl]; decide) (by decide +kernel)
lemma c386 : Ban A (36028805608948736,4294967296) := by
  intro h
  exact shut h z.conn 34815 0 11 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (false,32) false rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c387 : Ban A (4294967296,36028805608948736) := by
  intro h
  exact shut h z.conn 34815 0 11 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c388 : Ban A (281474980907020,72057594037927936) := by
  intro h
  exact shut h z.conn 8384520 3 0 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c389 : Ban A (274882104321,72057594037927936) := by
  intro h
  exact shut h z.conn 8581548033 0 1 (by decide) false
    (by intro t; apply t; unfold port; rw [seen h (true,23) false rfl]; cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c390 : Ban A (4294967296,35192966222848) := by
  intro h
  exact shut h z.conn 8581552128 11 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c391 : Ban A (4294967296,36327933102524416) := by
  intro h
  exact shut h z.conn 134221823 0 12 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c392 : Ban A (0,35459254195201) := by
  intro h
  exact shut h z.conn 8581552129 0 1 (by decide) true
    (by intro t; apply t; unfold port; cases c56 : A (true,23) <;> cases c32 : A (false,32) <;> decide) (by decide +kernel)
lemma c393 : Ban A (4294967296,36046389406386176) := by
  intro h
  exact shut h z.conn 134254591 0 12 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c394 : Ban A (4294967296,46441400904110311424) := by
  intro h
  exact shut h z.conn 4865388544 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c395 : Ban A (4294967296,42117945259997530112) := by
  intro h
  exact shut h z.conn 6492778496 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c396 : Ban A (4294967296,53214814741846820864) := by
  intro h
  exact shut h z.conn 2013270015 0 12 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c397 : Ban A (4294967296,30012269463345301504) := by
  intro h
  exact shut h z.conn 3422556159 0 12 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c398 : Ban A (4294967296,64599914601684928512) := by
  intro h
  exact shut h z.conn 4898942976 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c399 : Ban A (4294967296,11853755765770684416) := by
  intro h
  exact shut h z.conn 5133824000 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c400 : Ban A (4294967296,51485432484902995968) := by
  intro h
  exact shut h z.conn 6509555712 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c401 : Ban A (4294967296,43847327516941355008) := by
  intro h
  exact shut h z.conn 6559887360 12 0 (by decide) true
    (by intro t; apply t; unfold port; rw [seen h (false,32) true rfl]; cases c56 : A (true,23) <;> decide) (by decide +kernel)
lemma c402 : Ban A (275951648769,24499581972895498240) := (r 56 (c0 z) (r 23 (r 24 (r 57 (c182 z) (r 29 (r 44 (c230 z) (r 10 (r 11 (r 22 (c389 z) (c180 z)) (c93 z)) (c91 z))) (c229 z))) (c195 z)) (c181 z)))
lemma c403 : Ban A (0,73210515542534782976) := (r 25 (r 32 (r 26 (r 27 (r 33 (c206 z) (r 0 (r 38 (r 30 (r 58 (r 24 (c190 z) (r 23 (r 28 (r 57 (r 29 (c222 z) (r 44 (c369 z) (c235 z))) (c189 z)) (c221 z)) (c185 z))) (c402 z)) (c243 z)) (c6 z)) (c2 z))) (c219 z)) (c205 z)) (c253 z)) (c203 z))
lemma c404 : Ban A (288230376176877568,0) := (r 22 (c179 z) (r 25 (c190 z) (r 57 (c182 z) (r 63 (c184 z) (r 64 (c194 z) (r 56 (c0 z) (c272 z)))))))
lemma c405 : Ban A (2199027451912,4569845203968) := (r 2 (r 56 (c0 z) (r 48 (c388 z) (r 43 (r 7 (c67 z) (r 1 (r 8 (c69 z) (r 34 (r 40 (c13 z) (c62 z)) (c76 z))) (c20 z))) (c85 z)))) (c22 z))
lemma c406 : Ban A (281474976710656,4398046511488) := (r 9 (r 43 (c83 z) (c66 z)) (c74 z))
lemma c407 : Ban A (274882103296,687194768385) := (r 4 (r 5 (c39 z) (r 6 (r 42 (c43 z) (r 41 (r 3 (r 35 (r 40 (c59 z) (r 1 (r 2 (c15 z) (r 48 (r 7 (c55 z) (r 8 (r 34 (r 9 (c71 z) (r 43 (c69 z) (c80 z))) (c12 z)) (c406 z))) (c359 z))) (c10 z))) (c405 z)) (c36 z)) (c52 z))) (c48 z))) (c38 z))
lemma c408 : Ban A (171798692096,549755814913) := (r 1 (c19 z) (r 40 (r 6 (c59 z) (r 41 (r 34 (r 9 (c71 z) (r 43 (c69 z) (c80 z))) (c8 z)) (c54 z))) (c10 z)))
lemma c409 : Ban A (1099515824136,4432406251008) := (r 34 (r 1 (c13 z) (r 48 (r 56 (c0 z) (r 2 (c388 z) (c16 z))) (c82 z))) (c78 z))
lemma c410 : Ban A (9070975125760,584115553280) := (r 7 (c65 z) (r 41 (c69 z) (r 5 (r 4 (c39 z) (r 3 (r 40 (r 42 (c45 z) (r 9 (r 34 (c71 z) (r 48 (c83 z) (c262 z))) (c409 z))) (c62 z)) (c34 z))) (c52 z))))
lemma c411 : Ban A (1099511627776,11544872091648) := (r 6 (r 7 (c57 z) (c68 z)) (c54 z))
lemma c412 : Ban A (274882103552,549755814913) := (r 56 (c0 z) (r 12 (c95 z) (r 37 (r 35 (c408 z) (r 43 (c410 z) (r 9 (r 34 (c71 z) (r 1 (r 2 (c17 z) (r 40 (r 41 (r 7 (c63 z) (r 6 (r 5 (c49 z) (r 42 (c73 z) (r 4 (r 3 (c31 z) (r 36 (r 48 (r 14 (c118 z) (r 15 (c120 z) (r 55 (r 21 (c172 z) (r 45 (c96 z) (r 53 (c176 z) (c368 z)))) (c26 z)))) (c85 z)) (c24 z))) (c42 z)))) (c56 z))) (c411 z)) (c12 z))) (c8 z))) (c80 z)))) (c407 z))))
lemma c413 : Ban A (1374393731072,9345848837376) := (r 7 (r 6 (c57 z) (r 5 (r 42 (c45 z) (r 34 (r 1 (c13 z) (r 35 (c61 z) (r 2 (r 4 (c39 z) (r 3 (r 48 (r 56 (c0 z) (c388 z)) (c85 z)) (c34 z))) (c16 z)))) (c76 z))) (c48 z))) (c66 z))
lemma c414 : Ban A (281749858813956,549755814272) := (r 56 (c0 z) (r 3 (c388 z) (r 4 (r 42 (c43 z) (c406 z)) (c34 z))))
lemma c415 : Ban A (1391573600256,584115553441) := (r 1 (c13 z) (r 2 (r 8 (c412 z) (r 48 (c414 z) (r 9 (r 42 (c77 z) (c336 z)) (c82 z)))) (c16 z)))
lemma c416 : Ban A (3573416986624,584115553281) := (r 8 (c412 z) (r 43 (r 7 (c67 z) (r 6 (r 37 (r 5 (c49 z) (r 34 (c415 z) (r 42 (r 3 (c255 z) (r 4 (c43 z) (c34 z))) (c76 z)))) (c407 z)) (c56 z))) (c413 z)))
lemma c417 : Ban A (3573416986624,549755814913) := (r 8 (c412 z) (r 35 (r 6 (c59 z) (r 5 (r 42 (c45 z) (r 9 (r 37 (r 1 (c19 z) (r 34 (r 43 (r 3 (c329 z) (r 4 (c39 z) (c34 z))) (c413 z)) (c8 z))) (c407 z)) (c74 z))) (c48 z))) (c416 z)))
lemma c418 : Ban A (2473905358848,549755814913) := (r 8 (c412 z) (r 40 (c417 z) (r 1 (r 37 (r 35 (c19 z) (r 7 (r 43 (c67 z) (r 5 (r 6 (c49 z) (c60 z)) (c260 z))) (c62 z))) (c407 z)) (c10 z))))
lemma c419 : Ban A (274882103296,549755814913) := (r 41 (c418 z) (r 6 (r 8 (c412 z) (r 7 (r 5 (r 42 (c45 z) (r 9 (r 34 (r 37 (r 43 (r 3 (c293 z) (r 4 (c39 z) (c34 z))) (c70 z)) (c407 z)) (c76 z)) (c74 z))) (c52 z)) (c64 z))) (c54 z)))
lemma c420 : Ban A (0,289171558106177) := (r 1 (r 35 (r 2 (c15 z) (r 37 (c19 z) (c334 z))) (c60 z)) (c10 z))
lemma c421 : Ban A (549755813920,4398046512385) := (r 34 (r 6 (c47 z) (r 41 (c51 z) (r 9 (r 43 (r 48 (c83 z) (r 40 (r 1 (c13 z) (r 7 (r 35 (c61 z) (c304 z)) (c64 z))) (c420 z))) (c70 z)) (c74 z)))) (c76 z))
lemma c422 : Ban A (841813590544,2199023255840) := (r 6 (r 7 (r 43 (c281 z) (c70 z)) (c64 z)) (c50 z))
lemma c423 : Ban A (1116691497088,137438953472) := (r 1 (c13 z) (r 35 (c61 z) (c20 z)))
lemma c424 : Ban A (17179869312,137438953545) := (r 40 (c423 z) (r 1 (r 4 (r 35 (r 2 (c15 z) (r 36 (r 39 (r 55 (c254 z) (c26 z)) (c36 z)) (c24 z))) (c60 z)) (c32 z)) (c10 z)))
lemma c425 : Ban A (274882103296,4398046512385) := (r 39 (r 5 (c421 z) (r 4 (r 9 (r 34 (r 41 (r 6 (c53 z) (r 3 (c33 z) (r 37 (c37 z) (r 7 (c424 z) (r 35 (r 40 (r 43 (c299 z) (c66 z)) (c58 z)) (c56 z)))))) (c422 z)) (c76 z)) (c74 z)) (c42 z))) (c419 z))
lemma c426 : Ban A (281474980907008,137438953490) := (r 2 (r 3 (r 56 (c0 z) (c388 z)) (c32 z)) (c18 z))
lemma c427 : Ban A (6098857756672,1040) := (r 56 (c0 z) (r 12 (c95 z) (r 9 (c77 z) (r 48 (r 1 (c13 z) (r 37 (r 2 (c21 z) (r 3 (c35 z) (r 36 (r 14 (c118 z) (r 15 (c120 z) (r 55 (r 21 (c172 z) (r 45 (c96 z) (r 53 (c176 z) (c368 z)))) (c26 z)))) (c24 z)))) (c426 z))) (c82 z)))))
lemma c428 : Ban A (6047318149120,1425) := (r 41 (r 6 (c53 z) (r 35 (r 34 (c427 z) (r 1 (r 2 (c15 z) (r 37 (c19 z) (c258 z))) (c8 z))) (c56 z))) (c64 z))
lemma c429 : Ban A (281474980907008,171798691856) := (r 2 (r 3 (r 56 (c0 z) (c388 z)) (c32 z)) (c22 z))
lemma c430 : Ban A (6047318149120,1329) := (r 7 (r 6 (c57 z) (r 41 (r 43 (c67 z) (r 9 (r 34 (c77 z) (r 1 (r 48 (r 35 (c61 z) (r 37 (r 3 (c35 z) (r 2 (c17 z) (c326 z))) (c429 z))) (c85 z)) (c8 z))) (c80 z))) (c50 z))) (c428 z))
lemma c431 : Ban A (282162175674370,0) := (r 56 (c0 z) (r 12 (c95 z) (r 2 (c17 z) (r 3 (c35 z) (r 36 (r 14 (c118 z) (r 15 (c120 z) (r 55 (r 21 (c172 z) (r 45 (c96 z) (r 53 (c176 z) (c368 z)))) (c26 z)))) (c24 z))))))
lemma c432 : Ban A (8830452760704,32) := (r 6 (c55 z) (r 41 (c67 z) (c50 z)))
lemma c433 : Ban A (274882103296,1281) := (r 42 (r 5 (c45 z) (r 4 (c43 z) (r 39 (r 40 (c430 z) (r 34 (r 9 (c77 z) (r 48 (r 1 (r 37 (c431 z) (r 35 (r 43 (r 7 (c432 z) (r 6 (r 41 (c53 z) (c64 z)) (c58 z))) (c80 z)) (c429 z))) (c10 z)) (c82 z))) (c12 z))) (c419 z)))) (c425 z))
lemma c434 : Ban A (2,137438953669) := (r 34 (r 40 (c13 z) (c58 z)) (c258 z))
lemma c435 : Ban A (584115552514,137438953601) := (r 2 (c15 z) (r 6 (r 5 (c47 z) (r 40 (c59 z) (r 34 (r 42 (c75 z) (r 4 (r 3 (c33 z) (r 36 (r 55 (c254 z) (c26 z)) (c24 z))) (c42 z))) (c12 z)))) (c434 z)))
lemma c436 : Ban A (584115552512,1027) := (r 40 (r 34 (r 9 (c71 z) (r 43 (r 5 (c259 z) (r 6 (c59 z) (r 41 (c69 z) (c50 z)))) (c80 z))) (c8 z)) (c10 z))
lemma c437 : Ban A (584115552512,1025) := (r 1 (r 37 (c19 z) (r 7 (r 43 (c65 z) (r 9 (r 40 (c61 z) (r 34 (c71 z) (c12 z))) (c80 z))) (c435 z))) (c436 z))
lemma c438 : Ban A (256,1133871367169) := (r 34 (r 9 (c71 z) (r 7 (r 43 (c65 z) (c80 z)) (c62 z))) (c12 z))
lemma c439 : Ban A (1666447311104,34359739392) := (r 1 (c13 z) (r 37 (r 4 (c37 z) (r 42 (c75 z) (r 5 (r 6 (c47 z) (r 7 (r 9 (c71 z) (r 43 (c65 z) (c80 z))) (c56 z))) (c42 z)))) (c20 z)))
lemma c440 : Ban A (824637917186,51539609088) := (r 48 (r 37 (c431 z) (r 42 (r 4 (c43 z) (c429 z)) (c78 z))) (c82 z))
lemma c441 : Ban A (687198963970,4398046512128) := (r 4 (c37 z) (r 5 (r 6 (c47 z) (r 35 (c19 z) (r 7 (r 43 (c65 z) (r 48 (c431 z) (c85 z))) (c56 z)))) (c42 z)))
lemma c442 : Ban A (549755814400,4449586119808) := (r 6 (r 41 (c53 z) (r 43 (r 48 (c83 z) (c262 z)) (c68 z))) (c56 z))
lemma c443 : Ban A (17867068147712,1) := (r 10 (c86 z) (r 39 (r 8 (r 35 (c437 z) (r 40 (r 34 (c439 z) (r 1 (r 9 (r 42 (c73 z) (r 37 (c441 z) (r 7 (r 43 (c65 z) (r 48 (r 4 (r 5 (c39 z) (r 6 (c57 z) (r 41 (c63 z) (c50 z)))) (c429 z)) (c85 z))) (c442 z)))) (c440 z)) (c8 z))) (c438 z))) (c433 z)) (c419 z)))
lemma c444 : Ban A (12,53034670688032524288) := (r 28 (r 29 (r 36 (c23 z) (r 55 (c25 z) (r 32 (r 57 (c222 z) (c396 z)) (c253 z)))) (c233 z)) (c221 z))
lemma c445 : Ban A (274877907088,17179869248) := (r 5 (c39 z) (r 41 (r 8 (c63 z) (r 42 (c43 z) (c76 z))) (c50 z)))
lemma c446 : Ban A (0,53034670859831216144) := (r 3 (r 2 (c444 z) (c22 z)) (c32 z))
lemma c447 : Ban A (40602765394903040,281474976735232) := (r 15 (r 47 (c349 z) (c107 z)) (c117 z))
lemma c448 : Ban A (36028865742635008,1407374884085760) := (r 12 (r 56 (c0 z) (r 45 (c97 z) (r 16 (r 46 (r 17 (r 53 (c176 z) (r 51 (r 18 (c140 z) (r 52 (r 14 (r 15 (c114 z) (r 21 (c172 z) (r 47 (c112 z) (c306 z)))) (c447 z)) (c149 z))) (c159 z))) (c137 z)) (c105 z)) (c135 z)))) (c101 z))
lemma c449 : Ban A (36028797023182848,524288) := (r 52 (c108 z) (r 18 (r 46 (r 53 (c176 z) (r 51 (r 21 (c172 z) (r 47 (c106 z) (r 54 (c315 z) (c169 z)))) (c159 z))) (c153 z)) (c149 z)))
lemma c450 : Ban A (0,14636698791596032) := (r 18 (r 51 (r 17 (c140 z) (r 49 (c144 z) (r 20 (r 47 (r 54 (c166 z) (c340 z)) (c113 z)) (c157 z)))) (c159 z)) (c149 z))
lemma c451 : Ban A (70368744185856,10133099164221440) := (r 12 (c98 z) (r 52 (r 18 (c150 z) (r 47 (c110 z) (c267 z))) (c450 z)))
lemma c452 : Ban A (36028865742635008,1407374884077568) := (r 13 (r 14 (c449 z) (r 21 (c172 z) (r 53 (c176 z) (r 46 (c451 z) (r 12 (r 56 (c0 z) (r 45 (c97 z) (r 17 (r 18 (r 51 (c140 z) (c159 z)) (c147 z)) (c137 z)))) (c103 z)))))) (c448 z))
lemma c453 : Ban A (3412884092911616,0) := (r 16 (c134 z) (r 49 (c144 z) (r 54 (c264 z) (c129 z))))
lemma c454 : Ban A (3377699720822784,9007199256856576) := (r 45 (c453 z) (r 12 (r 13 (c100 z) (r 17 (c140 z) (r 46 (c102 z) (r 49 (c144 z) (r 52 (r 19 (c148 z) (r 20 (r 47 (r 54 (c166 z) (c310 z)) (c107 z)) (c157 z))) (c109 z)))))) (c94 z)))
lemma c455 : Ban A (37154696930000896,281474977253376) := (r 21 (c172 z) (r 53 (c176 z) (r 15 (r 51 (r 18 (c454 z) (r 46 (r 12 (c102 z) (r 13 (c104 z) (r 47 (r 52 (r 45 (c364 z) (c94 z)) (c149 z)) (c107 z)))) (c147 z))) (c159 z)) (c117 z))))
lemma c456 : Ban A (1125899906859008,9007199257659392) := (r 46 (r 12 (c102 z) (r 45 (r 16 (c134 z) (r 17 (c136 z) (r 52 (r 47 (c112 z) (c286 z)) (c149 z)))) (c94 z))) (c147 z))
lemma c457 : Ban A (36028865742635008,281474977236992) := (r 50 (r 14 (r 15 (c114 z) (r 21 (c172 z) (r 53 (c176 z) (r 18 (r 51 (r 49 (c144 z) (r 54 (r 12 (c345 z) (r 16 (r 45 (c134 z) (c94 z)) (c123 z))) (c127 z))) (c159 z)) (c456 z))))) (c455 z)) (c452 z))
lemma c458 : Ban A (1125899907633152,0) := (r 13 (c100 z) (r 52 (c148 z) (r 14 (r 47 (c266 z) (c111 z)) (c109 z))))
lemma c459 : Ban A (68719493120,14742251907317760) := (r 15 (c114 z) (r 13 (r 47 (c106 z) (c342 z)) (c105 z)))
lemma c460 : Ban A (36028865742897152,316659348801536) := (r 19 (r 46 (c146 z) (r 21 (c172 z) (r 12 (r 50 (c458 z) (r 52 (c148 z) (r 53 (c176 z) (r 14 (c459 z) (r 15 (r 16 (r 17 (r 47 (c313 z) (c113 z)) (c137 z)) (c135 z)) (c117 z)))))) (c94 z)))) (c457 z))
lemma c461 : Ban A (36063981396033536,281474976727040) := (r 15 (r 52 (c148 z) (r 47 (r 56 (c0 z) (r 12 (c97 z) (r 46 (c146 z) (r 50 (c343 z) (c103 z))))) (c113 z))) (c117 z))
lemma c462 : Ban A (36028865742897152,281474976712704) := (r 19 (r 45 (r 14 (r 15 (c114 z) (r 56 (c0 z) (r 12 (c97 z) (r 46 (c146 z) (r 50 (r 16 (c134 z) (r 17 (c136 z) (r 21 (c172 z) (r 13 (r 47 (c106 z) (r 52 (c148 z) (r 53 (c176 z) (c312 z)))) (c99 z))))) (c103 z)))))) (c461 z)) (c460 z)) (c457 z))
lemma c463 : Ban A (37189881302614016,294912) := (r 17 (c136 z) (r 51 (r 20 (c154 z) (r 21 (c172 z) (r 47 (r 16 (c134 z) (r 54 (c270 z) (c125 z))) (c163 z)))) (c141 z)))
lemma c464 : Ban A (37154765650018304,264192) := (r 15 (c114 z) (r 45 (c463 z) (r 12 (r 21 (c172 z) (r 46 (c102 z) (r 52 (r 47 (c112 z) (r 20 (r 51 (c154 z) (r 17 (r 49 (r 54 (c362 z) (c169 z)) (c145 z)) (c141 z))) (c163 z))) (c151 z)))) (c94 z))))
lemma c465 : Ban A (0,11329367814987776) := (r 20 (r 47 (r 54 (c166 z) (c288 z)) (c107 z)) (c161 z))
lemma c466 : Ban A (37154696930529280,278528) := (r 13 (c100 z) (r 47 (r 46 (c102 z) (r 21 (c172 z) (r 53 (c176 z) (r 51 (r 20 (c154 z) (r 54 (c270 z) (c165 z))) (c465 z))))) (c107 z)))
lemma c467 : Ban A (37154765649477632,281474976712704) := (r 19 (r 18 (c462 z) (r 14 (c464 z) (r 12 (c466 z) (r 45 (r 17 (c136 z) (r 51 (r 20 (c154 z) (r 21 (c172 z) (r 47 (r 54 (c270 z) (c165 z)) (c163 z)))) (c141 z))) (c94 z))))) (c457 z))
lemma c468 : Ban A (38280596837367808,0) := (r 20 (c154 z) (r 21 (c172 z) (r 47 (r 54 (c270 z) (c165 z)) (c163 z))))
lemma c469 : Ban A (0,30680772463837184) := (r 15 (r 49 (r 16 (c122 z) (r 12 (r 56 (c0 z) (r 45 (c97 z) (c135 z))) (c308 z))) (c145 z)) (c117 z))
lemma c470 : Ban A (140806207832064,12666373954338816) := (r 20 (r 54 (c166 z) (r 14 (r 15 (c114 z) (r 16 (r 17 (r 45 (c130 z) (c265 z)) (c141 z)) (c125 z))) (c469 z))) (c161 z))
lemma c471 : Ban A (1154,53034393662641932368) := (r 9 (r 48 (c81 z) (r 37 (r 2 (c17 z) (r 8 (r 41 (c63 z) (r 40 (r 43 (c79 z) (r 39 (r 3 (c35 z) (r 36 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 55 (r 18 (c462 z) (r 19 (r 51 (c468 z) (r 49 (r 21 (c172 z) (r 50 (c467 z) (r 53 (c176 z) (r 47 (c470 z) (r 54 (r 16 (c128 z) (r 45 (r 12 (c97 z) (r 13 (r 15 (c126 z) (r 14 (r 17 (r 46 (c347 z) (c103 z)) (c141 z)) (c117 z))) (c101 z))) (c135 z))) (c169 z)))))) (c145 z))) (c457 z))) (c26 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c24 z))) (c411 z))) (c60 z))) (c76 z))) (c446 z))) (c78 z))
lemma c472 : Ban A (274877908096,53034389230235680769) := (r 1 (r 40 (r 6 (c57 z) (r 4 (c445 z) (r 44 (r 11 (c86 z) (r 35 (c61 z) (r 42 (r 5 (c45 z) (r 41 (r 8 (c63 z) (r 9 (r 48 (c81 z) (r 37 (r 2 (c17 z) (r 39 (r 3 (c35 z) (r 43 (c67 z) (c326 z))) (c48 z))) (c446 z))) (c72 z))) (c50 z))) (c471 z)))) (c237 z)))) (c12 z)) (c8 z))
lemma c473 : Ban A (18647717212479488,2359296) := (r 52 (c108 z) (r 19 (r 53 (c156 z) (r 55 (c347 z) (c175 z))) (c149 z)))
lemma c474 : Ban A (562949957746688,1266637397557248) := (r 54 (r 16 (c128 z) (r 45 (r 56 (c0 z) (r 12 (c97 z) (r 20 (r 13 (r 46 (r 14 (c473 z) (r 52 (r 19 (c152 z) (c267 z)) (c113 z))) (c103 z)) (c101 z)) (c163 z)))) (c135 z))) (c169 z))
lemma c475 : Ban A (0,21427282602360832) := (r 15 (r 16 (r 49 (c122 z) (c145 z)) (c135 z)) (c265 z))
lemma c476 : Ban A (0,53037907650264958976) := (r 17 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 49 (r 21 (r 53 (c170 z) (r 19 (r 20 (r 54 (c164 z) (r 45 (r 12 (c97 z) (r 46 (r 52 (c152 z) (r 14 (r 16 (c130 z) (r 15 (r 36 (c114 z) (r 48 (c116 z) (r 55 (c172 z) (r 32 (c396 z) (c253 z))))) (c125 z))) (c113 z))) (c103 z))) (c475 z))) (c161 z)) (c159 z))) (c474 z)) (c145 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c141 z))
lemma c477 : Ban A (140737494646784,2251799813685248) := (r 20 (c162 z) (r 53 (c170 z) (c161 z)))
lemma c478 : Ban A (524288,21392098232389632) := (r 20 (r 53 (c156 z) (c308 z)) (c165 z))
lemma c479 : Ban A (7009386627074,36028797018963968) := (r 2 (c17 z) (r 3 (r 5 (c45 z) (r 39 (c35 z) (r 6 (c255 z) (c48 z)))) (c26 z)))
lemma c480 : Ban A (141012370457600,3377716900663425) := (r 1 (r 13 (r 14 (c106 z) (r 49 (r 52 (c110 z) (r 19 (r 21 (c477 z) (r 54 (r 15 (c126 z) (r 48 (r 9 (c81 z) (r 42 (r 4 (c43 z) (r 43 (c84 z) (r 41 (r 20 (c166 z) (r 53 (r 55 (c176 z) (r 37 (c479 z) (r 39 (r 6 (c53 z) (r 2 (r 35 (c15 z) (c56 z)) (c258 z))) (c38 z)))) (c161 z))) (c68 z)))) (c78 z))) (c117 z))) (c478 z))) (c149 z))) (c145 z))) (c101 z)) (c8 z))
lemma c481 : Ban A (274877907968,53037766929956470785) := (r 44 (r 11 (c86 z) (r 47 (r 7 (c472 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 12 (r 45 (c97 z) (r 16 (r 49 (r 54 (c128 z) (c475 z)) (c145 z)) (c135 z))) (c480 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c476 z))) (c237 z))
lemma c482 : Ban A (1126174788948992,17180180609) := (r 1 (r 48 (r 9 (c81 z) (r 42 (r 4 (c43 z) (r 43 (c84 z) (r 41 (r 46 (c102 z) (r 19 (r 55 (c466 z) (r 37 (c479 z) (r 39 (r 6 (c53 z) (r 2 (r 35 (c15 z) (c56 z)) (c258 z))) (c38 z)))) (c147 z))) (c68 z)))) (c78 z))) (c117 z)) (c8 z))
lemma c483 : Ban A (524288,36169534509416448) := (r 20 (r 53 (c156 z) (c175 z)) (c163 z))
lemma c484 : Ban A (19140573298430976,2251816993816705) := (r 49 (r 15 (c126 z) (r 14 (r 17 (r 55 (c362 z) (r 46 (c102 z) (r 19 (r 52 (r 47 (c112 z) (r 21 (r 20 (c164 z) (r 53 (c170 z) (c161 z))) (c483 z))) (c151 z)) (c147 z)))) (c141 z)) (c482 z))) (c145 z))
lemma c485 : Ban A (2129920,53036641012869507072) := (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 47 (c477 z) (r 14 (r 36 (c114 z) (r 48 (c116 z) (r 55 (c172 z) (r 32 (c396 z) (c253 z))))) (c107 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))
lemma c486 : Ban A (274877907968,53036641030049628161) := (r 44 (r 11 (c86 z) (r 17 (r 50 (r 45 (c136 z) (r 12 (r 13 (c100 z) (r 16 (c132 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 7 (c472 z) (r 54 (c484 z) (r 15 (r 21 (c485 z) (r 47 (r 46 (c102 z) (r 52 (r 14 (c112 z) (r 19 (r 20 (r 53 (c156 z) (c288 z)) (c165 z)) (c147 z))) (c151 z))) (c169 z))) (c125 z)))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))))) (c94 z))) (c481 z)) (c141 z))) (c237 z))
lemma c487 : Ban A (1125899907235840,18014398509481984) := (r 16 (c132 z) (r 49 (c138 z) (c129 z)))
lemma c488 : Ban A (32768,2286984185905152) := (r 16 (r 49 (c122 z) (c143 z)) (c131 z))
lemma c489 : Ban A (262144,1125899906867200) := (r 46 (r 52 (c150 z) (c109 z)) (c105 z))
lemma c490 : Ban A (140737488367616,524288) := (r 46 (c98 z) (r 52 (c110 z) (c153 z)))
lemma c491 : Ban A (274877907968,36028814198882433) := (r 1 (r 48 (r 9 (c81 z) (r 42 (r 4 (c43 z) (r 43 (c84 z) (r 41 (r 37 (c479 z) (r 39 (r 6 (c53 z) (r 2 (r 35 (c15 z) (c56 z)) (c258 z))) (c38 z))) (c68 z)))) (c78 z))) (c117 z)) (c8 z))
lemma c492 : Ban A (294912,20266198323191808) := (r 52 (r 46 (c150 z) (r 12 (r 50 (r 17 (c487 z) (r 45 (r 56 (c0 z) (c97 z)) (c488 z))) (c489 z)) (c99 z))) (c109 z))
lemma c493 : Ban A (32768,3377699720658944) := (r 16 (r 49 (c122 z) (c143 z)) (c133 z))
lemma c494 : Ban A (141012366525440,56295012524116097) := (r 15 (r 13 (r 20 (r 53 (r 19 (c156 z) (r 52 (c110 z) (r 46 (r 50 (c104 z) (r 17 (r 12 (c490 z) (r 45 (r 16 (c130 z) (r 49 (c138 z) (c129 z))) (c94 z))) (c493 z))) (c153 z)))) (c175 z)) (c165 z)) (c492 z)) (c491 z))
lemma c495 : Ban A (36169534512463872,18014398509481984) := (r 16 (c313 z) (r 49 (c138 z) (c129 z)))
lemma c496 : Ban A (36169534511808512,20266198323167232) := (r 53 (c176 z) (r 19 (r 17 (c495 z) (r 45 (r 50 (c343 z) (c493 z)) (c488 z))) (c159 z)))
lemma c497 : Ban A (141012370719744,20266215503054977) := (r 1 (r 21 (c477 z) (r 55 (r 15 (c496 z) (r 36 (r 3 (c29 z) (r 48 (r 9 (c81 z) (r 42 (r 4 (c43 z) (r 39 (r 43 (c84 z) (r 41 (r 6 (c53 z) (r 35 (r 37 (c19 z) (c32 z)) (c56 z))) (c68 z))) (c34 z))) (c78 z))) (c117 z))) (c115 z))) (c494 z))) (c8 z))
lemma c498 : Ban A (1266637395542016,2048) := (r 45 (c134 z) (r 12 (r 46 (c102 z) (r 52 (c112 z) (r 19 (c266 z) (c153 z)))) (c94 z)))
lemma c499 : Ban A (140737488633856,18014398509516800) := (r 13 (c106 z) (r 16 (r 50 (c498 z) (r 12 (r 49 (r 17 (c138 z) (r 45 (r 56 (c0 z) (c97 z)) (c137 z))) (c127 z)) (c101 z))) (c125 z)))
lemma c500 : Ban A (141012366263296,53054655428558848001) := (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 18 (r 7 (c472 z) (r 44 (r 11 (c86 z) (r 14 (r 15 (r 36 (c114 z) (r 48 (c116 z) (r 32 (r 55 (c496 z) (c396 z)) (c253 z)))) (c499 z)) (c497 z))) (c237 z))) (c486 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))
lemma c501 : Ban A (49152,53070418010074777600) := (r 28 (r 29 (r 36 (c114 z) (r 48 (c116 z) (r 32 (r 57 (c222 z) (c396 z)) (c253 z)))) (c233 z)) (c221 z))
lemma c502 : Ban A (1125899906981888,2048) := (r 12 (c100 z) (r 45 (c136 z) (c94 z)))
lemma c503 : Ban A (18014398509514752,53077243778260011008) := (r 49 (c126 z) (r 17 (r 14 (c501 z) (r 13 (r 50 (c502 z) (r 12 (r 16 (c124 z) (r 45 (r 56 (c0 z) (c97 z)) (c135 z))) (c103 z))) (c109 z))) (c143 z)))
lemma c504 : Ban A (141012366263296,53036641030049366017) := (r 18 (r 54 (r 20 (c166 z) (r 19 (r 46 (c146 z) (r 44 (r 11 (c86 z) (r 52 (c148 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 53 (r 55 (c176 z) (r 15 (c503 z) (r 7 (c472 z) (r 14 (r 13 (c106 z) (r 12 (r 50 (c266 z) (c105 z)) (c99 z))) (c491 z))))) (c161 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))))) (c237 z))) (c155 z))) (c500 z)) (c486 z))
lemma c505 : Ban A (1125899907235840,32768) := (r 16 (c132 z) (r 49 (c138 z) (c123 z)))
lemma c506 : Ban A (1125899911303168,2392537302171648) := (r 13 (c100 z) (r 52 (r 19 (c148 z) (r 53 (r 21 (c170 z) (r 56 (c0 z) (r 45 (c97 z) (r 16 (r 49 (r 54 (c128 z) (c169 z)) (c143 z)) (c131 z))))) (c159 z))) (c111 z)))
lemma c507 : Ban A (262144,140737488367616) := (r 46 (r 52 (c150 z) (c111 z)) (c99 z))
lemma c508 : Ban A (18014398515773440,2251799813685248) := (r 20 (c164 z) (r 53 (c170 z) (c161 z)))
lemma c509 : Ban A (1125899911315456,2392537302075392) := (r 17 (c505 z) (r 12 (c506 z) (r 13 (r 46 (c104 z) (r 52 (c108 z) (r 19 (r 45 (r 16 (c134 z) (r 54 (r 21 (c508 z) (r 20 (r 53 (c156 z) (c312 z)) (c163 z))) (c125 z))) (c94 z)) (c153 z)))) (c507 z))))
lemma c510 : Ban A (18014398509481984,3377699720658944) := (r 16 (r 49 (c128 z) (c143 z)) (c133 z))
lemma c511 : Ban A (4456448,3518437208922112) := (r 46 (r 19 (c146 z) (r 53 (r 21 (c170 z) (r 54 (r 17 (r 45 (r 16 (c130 z) (r 49 (c138 z) (c123 z))) (c94 z)) (c510 z)) (c169 z))) (c159 z))) (c103 z))
lemma c512 : Ban A (70368744443904,140737488355328) := (r 13 (c98 z) (r 52 (c150 z) (c111 z)))
lemma c513 : Ban A (4472832,2392537302075392) := (r 50 (c509 z) (r 12 (r 46 (c512 z) (r 13 (r 52 (c108 z) (r 19 (r 56 (c0 z) (r 45 (c97 z) (r 17 (r 49 (c138 z) (r 54 (r 21 (c508 z) (r 20 (r 53 (c156 z) (c342 z)) (c163 z))) (c127 z))) (c137 z)))) (c153 z))) (c105 z))) (c511 z)))
lemma c514 : Ban A (278528,53036781750357854208) := (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 15 (r 36 (c114 z) (r 48 (c116 z) (r 32 (r 55 (r 53 (c176 z) (r 19 (r 46 (c146 z) (r 21 (c172 z) (r 54 (r 49 (c126 z) (r 17 (r 52 (c148 z) (r 13 (r 50 (c502 z) (r 12 (r 16 (c124 z) (r 45 (c97 z) (c135 z))) (c103 z))) (c111 z))) (c143 z))) (c169 z)))) (c159 z))) (c396 z)) (c253 z)))) (c513 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))
lemma c515 : Ban A (274877907968,53036641030049366017) := (r 18 (r 47 (c504 z) (r 44 (r 11 (c86 z) (r 14 (c514 z) (r 52 (r 46 (c150 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 19 (c148 z) (r 53 (r 55 (c176 z) (r 7 (c472 z) (r 15 (r 21 (c170 z) (r 54 (r 49 (c126 z) (r 17 (r 13 (r 50 (c502 z) (r 12 (r 16 (c124 z) (r 45 (c97 z) (c135 z))) (c103 z))) (c107 z)) (c143 z))) (c169 z))) (c491 z)))) (c159 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c113 z)))) (c237 z))) (c486 z))
lemma c516 : Ban A (2251799813718016,1196268651020288) := (r 12 (r 56 (c0 z) (r 45 (c97 z) (r 17 (r 18 (c140 z) (r 19 (r 20 (c154 z) (r 13 (r 52 (r 47 (c110 z) (r 16 (r 54 (c124 z) (c167 z)) (c135 z))) (c151 z)) (c105 z))) (c147 z))) (c137 z)))) (c103 z))
lemma c517 : Ban A (32768,53052544349053659136) := (r 25 (r 21 (r 14 (r 55 (r 22 (c172 z) (r 56 (c0 z) (r 58 (r 24 (c190 z) (r 28 (r 29 (r 57 (c222 z) (c189 z)) (c233 z)) (c221 z))) (c180 z)))) (c501 z)) (c107 z)) (c169 z)) (c201 z))
lemma c518 : Ban A (211106234662912,53034389213055821824) := (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 55 (c172 z) (r 14 (c501 z) (r 52 (r 19 (c152 z) (r 20 (c162 z) (r 53 (c170 z) (c157 z)))) (c109 z)))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))
lemma c519 : Ban A (2251799813853184,53035515112962656256) := (r 18 (c140 z) (r 46 (r 13 (c98 z) (r 56 (c0 z) (r 45 (c97 z) (r 16 (r 54 (c124 z) (r 47 (r 21 (c518 z) (r 20 (r 19 (c154 z) (r 53 (c160 z) (r 22 (r 55 (r 52 (c349 z) (c149 z)) (c175 z)) (c171 z)))) (c165 z))) (c517 z))) (c135 z))))) (c516 z)))
lemma c520 : Ban A (20406935815725056,262144) := (r 52 (c110 z) (r 19 (r 21 (c168 z) (r 53 (c158 z) (r 55 (c270 z) (c175 z)))) (c149 z)))
lemma c521 : Ban A (0,1266637395988480) := (r 13 (r 14 (r 52 (c108 z) (c149 z)) (c267 z)) (c101 z))
lemma c522 : Ban A (2251799813849088,53035515112962656256) := (r 18 (c140 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 12 (c519 z) (r 45 (r 16 (c130 z) (r 49 (c142 z) (r 54 (r 13 (r 47 (c520 z) (r 19 (r 20 (c154 z) (r 21 (r 55 (c172 z) (r 14 (c501 z) (r 46 (r 52 (c152 z) (c113 z)) (c516 z)))) (c163 z))) (c521 z))) (c101 z)) (c129 z)))) (c94 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))))
lemma c523 : Ban A (32768,53057047948681021440) := (r 25 (r 21 (r 14 (r 55 (r 22 (c172 z) (r 56 (c0 z) (r 58 (r 24 (c190 z) (r 28 (r 29 (r 57 (c222 z) (c189 z)) (c233 z)) (c221 z))) (c180 z)))) (c501 z)) (c113 z)) (c169 z)) (c201 z))
lemma c524 : Ban A (140737494646784,524288) := (r 20 (c162 z) (r 53 (c170 z) (c157 z)))
lemma c525 : Ban A (2251799813718016,53035515112962656256) := (r 17 (c522 z) (r 16 (r 49 (c122 z) (r 18 (r 46 (r 19 (c146 z) (r 52 (c150 z) (r 54 (c124 z) (r 47 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 21 (c524 z) (r 20 (r 45 (r 12 (c97 z) (r 13 (r 14 (c106 z) (r 53 (c160 z) (c340 z))) (c101 z))) (c137 z)) (c165 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c523 z))))) (c516 z)) (c139 z))) (c133 z)))
lemma c526 : Ban A (274877907968,17179918465) := (r 1 (r 36 (r 55 (r 3 (c29 z) (r 48 (r 9 (c81 z) (r 42 (r 4 (c43 z) (r 39 (r 43 (c84 z) (r 41 (r 6 (c53 z) (r 35 (r 37 (c19 z) (c32 z)) (c56 z))) (c68 z))) (c34 z))) (c78 z))) (c117 z))) (c491 z)) (c115 z)) (c8 z))
lemma c527 : Ban A (2392537306251264,1125899906875392) := (r 13 (c106 z) (r 12 (r 56 (c0 z) (r 45 (c97 z) (r 17 (r 49 (c142 z) (r 54 (r 21 (c168 z) (r 18 (c140 z) (r 52 (c112 z) (r 19 (r 53 (c158 z) (r 55 (c468 z) (c175 z))) (c149 z))))) (c127 z))) (c137 z)))) (c101 z)))
lemma c528 : Ban A (2251799813685248,36169534509416448) := (r 20 (r 53 (c160 z) (c175 z)) (c163 z))
lemma c529 : Ban A (2251799815782400,10273836650496000) := (r 20 (r 54 (c164 z) (r 49 (r 17 (c142 z) (r 18 (c144 z) (r 12 (r 56 (c0 z) (r 45 (c97 z) (c137 z))) (c521 z)))) (c127 z))) (c157 z))
lemma c530 : Ban A (4503599627911168,1125899906842624) := (r 13 (c108 z) (r 46 (c152 z) (c105 z)))
lemma c531 : Ban A (2251799813697536,5629499534213120) := (r 56 (c0 z) (r 45 (c97 z) (r 17 (r 18 (c140 z) (r 46 (c98 z) (c151 z))) (c137 z))))
lemma c532 : Ban A (2286984185905152,32768) := (r 16 (c130 z) (r 49 (c142 z) (c123 z)))
lemma c533 : Ban A (2251799814225920,1266637395232768) := (r 52 (c530 z) (r 13 (r 12 (c531 z) (r 45 (r 17 (c532 z) (r 16 (r 46 (r 18 (c146 z) (r 49 (r 20 (c154 z) (r 54 (c128 z) (c167 z))) (c139 z))) (c103 z)) (c133 z))) (c94 z))) (c111 z)))
lemma c534 : Ban A (2251799819976704,1266637395755008) := (r 53 (c170 z) (c529 z))
lemma c535 : Ban A (274877907968,53035515130142523393) := (r 51 (r 44 (r 11 (c86 z) (r 15 (c525 z) (r 7 (c472 z) (r 14 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 47 (c527 z) (r 19 (c533 z) (r 21 (c534 z) (r 55 (r 13 (c449 z) (r 12 (r 46 (r 52 (r 18 (c150 z) (r 20 (r 53 (c160 z) (r 45 (c97 z) (c306 z))) (c163 z))) (c111 z)) (c105 z)) (c101 z))) (c528 z))))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c526 z))))) (c237 z)) (c515 z))
lemma c536 : Ban A (57420895253430272,140737488363520) := (r 14 (r 12 (c345 z) (c507 z)) (c107 z))
lemma c537 : Ban A (3377699724722176,140737490987008) := (r 54 (r 55 (r 18 (c536 z) (r 20 (r 53 (c160 z) (r 14 (r 15 (r 49 (c126 z) (r 17 (r 46 (r 12 (c102 z) (r 36 (c114 z) (r 48 (c116 z) (r 45 (c136 z) (c371 z))))) (c147 z)) (c139 z))) (c456 z)) (c107 z))) (c163 z))) (c528 z)) (c169 z))
lemma c538 : Ban A (3377974602630144,140754670848129) := (r 13 (r 55 (r 14 (c449 z) (r 46 (c104 z) (r 18 (r 20 (r 53 (c160 z) (r 15 (c454 z) (c526 z))) (c163 z)) (c147 z)))) (c528 z)) (c537 z))
lemma c539 : Ban A (3377699720790016,53052544349053650944) := (r 49 (c144 z) (r 16 (r 45 (c134 z) (r 12 (r 15 (r 13 (c100 z) (c517 z)) (c127 z)) (c94 z))) (c129 z)))
lemma c540 : Ban A (274877907968,53034529967724560385) := (r 50 (r 44 (r 11 (c86 z) (r 51 (r 7 (c472 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 21 (r 53 (c170 z) (r 20 (r 54 (c164 z) (r 18 (c539 z) (r 46 (r 13 (c104 z) (r 14 (r 55 (c172 z) (r 15 (c501 z) (r 16 (r 12 (c102 z) (r 45 (c134 z) (c94 z))) (c125 z)))) (c107 z))) (c147 z)))) (c157 z))) (c538 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c515 z))) (c237 z)) (c535 z))
lemma c541 : Ban A (20829148276588544,35184372088832) := (r 16 (c128 z) (r 17 (c142 z) (c131 z)))
lemma c542 : Ban A (3377699721052160,53034529950544439296) := (r 14 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 55 (c468 z) (r 15 (c501 z) (r 52 (r 46 (c152 z) (r 12 (r 45 (c97 z) (r 20 (c154 z) (r 54 (r 49 (c541 z) (r 16 (r 17 (c132 z) (c139 z)) (c123 z))) (c167 z)))) (c99 z))) (c111 z)))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c107 z))
lemma c543 : Ban A (274877907968,53034529967724298241) := (r 51 (r 19 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 55 (c468 z) (r 7 (c472 z) (r 50 (r 44 (r 11 (c86 z) (r 13 (r 46 (c104 z) (r 52 (r 14 (c108 z) (r 15 (r 17 (c502 z) (r 49 (r 20 (c154 z) (r 54 (c126 z) (c167 z))) (c139 z))) (c491 z))) (c151 z))) (c542 z))) (c237 z)) (c535 z)))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c540 z)) (c486 z))
lemma c544 : Ban A (274877907968,53034529967724036097) := (r 18 (r 51 (r 17 (c140 z) (r 19 (r 20 (c154 z) (r 46 (c146 z) (r 49 (c144 z) (r 52 (c148 z) (r 53 (c158 z) (c269 z)))))) (c540 z))) (c515 z)) (c543 z))
lemma c545 : Ban A (1266912273368064,562967133325441) := (r 16 (r 14 (c498 z) (c526 z)) (c123 z))
lemma c546 : Ban A (3518712091247616,17179871361) := (r 49 (c144 z) (r 15 (r 45 (c453 z) (r 12 (r 19 (c458 z) (r 21 (c524 z) (r 17 (c140 z) (r 16 (r 54 (c124 z) (r 20 (r 13 (c100 z) (r 14 (c498 z) (r 46 (c102 z) (r 53 (c160 z) (c310 z))))) (c165 z))) (c131 z))))) (c94 z))) (c545 z)))
lemma c547 : Ban A (3518437213077504,562949953685504) := (r 17 (r 45 (c136 z) (r 12 (r 46 (c102 z) (r 19 (r 16 (c132 z) (r 54 (r 21 (c168 z) (r 53 (c158 z) (r 55 (c270 z) (c175 z)))) (c129 z))) (c147 z))) (c94 z))) (c139 z))
lemma c548 : Ban A (1829862226527232,35201552353409) := (r 12 (r 46 (c102 z) (r 52 (r 14 (c112 z) (r 16 (r 15 (c122 z) (c526 z)) (c131 z))) (c151 z))) (c94 z))
lemma c549 : Ban A (2392812184142848,17180229761) := (r 14 (r 52 (c112 z) (r 19 (r 54 (r 21 (c168 z) (r 53 (c158 z) (r 55 (c270 z) (c175 z)))) (c125 z)) (c149 z))) (c526 z))
lemma c550 : Ban A (1125899906842624,4503599627649024) := (r 13 (r 46 (c104 z) (c151 z)) (c109 z))
lemma c551 : Ban A (3518437208915968,53070418010075043840) := (r 14 (c501 z) (r 52 (r 13 (c110 z) (r 46 (r 21 (c518 z) (r 45 (r 17 (c136 z) (r 49 (r 54 (c126 z) (r 20 (r 53 (c160 z) (c175 z)) (c165 z))) (c139 z))) (c94 z))) (c99 z))) (c550 z)))
lemma c552 : Ban A (274877907968,53034389230235680769) := (r 51 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 50 (r 44 (r 11 (c86 z) (r 47 (r 7 (c472 z) (r 18 (c546 z) (r 49 (r 17 (c142 z) (r 45 (r 16 (c134 z) (r 15 (r 12 (c97 z) (r 55 (r 19 (c468 z) (r 46 (r 52 (c364 z) (c149 z)) (c147 z))) (c551 z))) (c549 z))) (c548 z))) (c547 z)))) (c544 z))) (c237 z)) (c535 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c515 z))
lemma c553 : Ban A (5840605766778880,53034389213056075776) := (r 13 (c104 z) (r 21 (c518 z) (r 12 (c102 z) (r 45 (r 17 (c136 z) (r 51 (r 55 (r 22 (c364 z) (r 49 (r 54 (c126 z) (r 20 (r 53 (c160 z) (c171 z)) (c165 z))) (c139 z))) (c551 z)) (c141 z))) (c94 z)))))
lemma c554 : Ban A (3518437213110272,35184372353024) := (r 49 (r 16 (c122 z) (r 17 (c142 z) (c131 z))) (c547 z))
lemma c555 : Ban A (5770237022601216,53034389213056075776) := (r 46 (c553 z) (r 19 (r 13 (c110 z) (r 12 (r 56 (c0 z) (r 45 (c97 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 51 (c554 z) (r 21 (c477 z) (r 49 (r 54 (c126 z) (r 20 (r 14 (c112 z) (r 55 (c466 z) (r 53 (c156 z) (c175 z)))) (c165 z))) (c145 z)))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c99 z))) (c147 z)))
lemma c556 : Ban A (4644337115758592,53034389213056075776) := (r 13 (c110 z) (r 50 (c555 z) (r 12 (r 56 (c0 z) (r 45 (c97 z) (r 17 (r 46 (r 19 (c152 z) (r 51 (c525 z) (r 20 (r 49 (r 53 (c268 z) (c159 z)) (c145 z)) (c155 z)))) (c105 z)) (c137 z)))) (c101 z))))
lemma c557 : Ban A (32768,53036781750358116352) := (r 49 (r 50 (r 17 (r 13 (c502 z) (r 54 (c126 z) (c517 z))) (c141 z)) (c476 z)) (c145 z))
lemma c558 : Ban A (32768,53052544349053913088) := (r 20 (r 51 (r 19 (c154 z) (r 13 (r 50 (r 46 (c104 z) (c147 z)) (c525 z)) (c517 z))) (c557 z)) (c167 z))
lemma c559 : Ban A (32768,53034529950544431104) := (r 54 (r 49 (c126 z) (r 17 (r 51 (r 50 (r 13 (c502 z) (r 19 (c542 z) (r 45 (c136 z) (r 12 (r 46 (c102 z) (c147 z)) (c94 z))))) (c522 z)) (c557 z)) (c139 z))) (c558 z))
lemma c560 : Ban A (1196268651151360,2048) := (r 12 (c102 z) (r 45 (c136 z) (c94 z)))
lemma c561 : Ban A (32768,53034389213056083968) := (r 47 (r 52 (c556 z) (r 19 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 14 (r 36 (c114 z) (r 48 (c116 z) (r 32 (r 55 (r 51 (c468 z) (r 17 (r 46 (r 50 (c560 z) (r 12 (r 49 (r 16 (c122 z) (r 45 (c97 z) (c135 z))) (c145 z)) (c101 z))) (c151 z)) (c141 z))) (c396 z)) (c253 z)))) (c109 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c149 z))) (c559 z))
lemma c562 : Ban A (32768,53034389213056075776) := (r 13 (r 47 (r 52 (c110 z) (r 14 (c106 z) (r 50 (c550 z) (r 51 (c525 z) (r 49 (r 19 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 21 (c477 z) (r 46 (r 12 (c98 z) (r 54 (c126 z) (c478 z))) (c151 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c149 z)) (c145 z)))))) (c559 z)) (c561 z))
lemma c563 : Ban A (281904473441280,36028797018964160) := (r 35 (r 2 (c21 z) (r 40 (r 3 (c360 z) (c26 z)) (c58 z))) (c56 z))
lemma c564 : Ban A (281904473441280,36028797018964097) := (r 6 (r 43 (c84 z) (r 41 (r 5 (c49 z) (r 8 (r 42 (c75 z) (r 4 (r 3 (c31 z) (r 2 (r 1 (c17 z) (r 9 (c81 z) (r 35 (c21 z) (r 39 (c53 z) (c298 z))))) (c26 z))) (c42 z))) (c66 z))) (c68 z))) (c563 z))
lemma c565 : Ban A (2267742732352,13331578487297) := (r 5 (c49 z) (r 39 (c53 z) (r 2 (r 3 (c23 z) (c36 z)) (c328 z))))
lemma c566 : Ban A (281835753964544,36028797018964097) := (r 37 (c564 z) (r 9 (c81 z) (r 43 (c84 z) (r 8 (r 42 (c75 z) (r 41 (r 6 (c565 z) (r 40 (r 1 (c13 z) (r 2 (r 3 (c23 z) (r 4 (r 35 (r 39 (c337 z) (c36 z)) (c56 z)) (c32 z))) (c18 z))) (c58 z))) (c68 z))) (c66 z)))))
lemma c567 : Ban A (128,13331578487365) := (r 8 (r 41 (c63 z) (c296 z)) (c74 z))
lemma c568 : Ban A (281767034487936,137438953537) := (r 40 (c423 z) (r 1 (r 35 (r 2 (c15 z) (r 9 (c81 z) (r 43 (c84 z) (r 42 (r 5 (c45 z) (r 41 (c261 z) (c50 z))) (c567 z))))) (c60 z)) (c10 z)))
lemma c569 : Ban A (281835753964672,137438953473) := (r 6 (r 35 (c55 z) (r 2 (r 3 (c23 z) (r 4 (r 39 (c301 z) (c36 z)) (c32 z))) (c22 z))) (c568 z))
lemma c570 : Ban A (281904473441472,36028797018963969) := (r 40 (c57 z) (r 1 (r 2 (c17 z) (r 3 (c331 z) (c26 z))) (c10 z)))
lemma c571 : Ban A (286165080999040,64) := (r 5 (c45 z) (r 41 (c261 z) (c50 z)))
lemma c572 : Ban A (141029550334976,3377699720822785) := (r 14 (c106 z) (r 48 (r 36 (r 52 (c110 z) (r 19 (r 21 (c477 z) (r 46 (r 12 (c98 z) (r 54 (r 20 (c166 z) (r 53 (r 55 (c176 z) (r 7 (r 37 (r 6 (c570 z) (r 9 (c81 z) (r 42 (c571 z) (r 8 (r 41 (c63 z) (r 39 (r 3 (c35 z) (r 2 (r 1 (c17 z) (r 35 (c21 z) (r 43 (c84 z) (c284 z)))) (c26 z))) (c54 z))) (c74 z))))) (c569 z)) (c566 z))) (c161 z))) (c478 z))) (c151 z))) (c149 z))) (c115 z)) (c117 z)))
lemma c573 : Ban A (274877907968,53037766912776601601) := (r 44 (r 11 (c86 z) (r 47 (r 34 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 15 (c562 z) (r 13 (c572 z) (r 12 (r 45 (c97 z) (r 16 (r 49 (r 54 (c128 z) (c265 z)) (c145 z)) (c135 z))) (c101 z)))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c481 z)) (c476 z))) (c237 z))
lemma c574 : Ban A (137438953476,15393162789441) := (r 1 (c17 z) (r 35 (c21 z) (c284 z)))
lemma c575 : Ban A (1407512327230592,4398046773313) := (r 9 (c81 z) (r 43 (c84 z) (r 8 (r 41 (c63 z) (r 2 (c574 z) (r 39 (r 3 (c35 z) (r 36 (r 14 (c118 z) (r 55 (c466 z) (c26 z))) (c24 z))) (c54 z)))) (c74 z))))
lemma c576 : Ban A (24206848001986560,2097152) := (r 55 (c362 z) (r 47 (c112 z) (c483 z)))
lemma c577 : Ban A (274877907968,53036641012869758977) := (r 50 (r 17 (r 44 (r 11 (c86 z) (r 46 (c560 z) (r 19 (r 13 (c502 z) (r 15 (c561 z) (r 16 (c132 z) (r 54 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 21 (c508 z) (r 45 (c136 z) (r 12 (r 49 (r 52 (r 14 (c576 z) (r 48 (r 34 (r 36 (r 55 (c466 z) (r 7 (r 37 (r 6 (c570 z) (r 42 (c571 z) (c575 z))) (c569 z)) (c566 z))) (c115 z)) (c486 z)) (c117 z))) (c151 z)) (c145 z)) (c94 z)))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c125 z))))) (c147 z)))) (c237 z)) (c141 z)) (c573 z))
lemma c578 : Ban A (281612415665280,36033195065475137) := (r 9 (c81 z) (r 43 (c84 z) (r 8 (r 41 (c63 z) (r 2 (c574 z) (r 3 (r 39 (c35 z) (c54 z)) (c26 z)))) (c74 z))))
lemma c579 : Ban A (1125899906867200,262144) := (r 46 (c104 z) (r 52 (c108 z) (c151 z)))
lemma c580 : Ban A (3377699720544256,53034459581800253440) := (r 13 (c579 z) (r 19 (r 52 (r 47 (c112 z) (c542 z)) (c151 z)) (c147 z)))
lemma c581 : Ban A (20406935811538944,36028797019226112) := (r 21 (c168 z) (r 52 (c112 z) (r 19 (r 53 (c158 z) (c175 z)) (c149 z))))
lemma c582 : Ban A (3377699720544256,53070418010075039744) := (r 46 (r 13 (c579 z) (r 15 (c501 z) (r 12 (c102 z) (r 45 (r 16 (c134 z) (r 54 (r 47 (c581 z) (r 52 (r 19 (c152 z) (r 21 (r 20 (c164 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 53 (c170 z) (c157 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c528 z))) (c111 z))) (c125 z))) (c94 z))))) (c580 z))
lemma c583 : Ban A (0,10273836652855296) := (r 12 (r 45 (r 56 (c0 z) (c97 z)) (c306 z)) (c521 z))
lemma c584 : Ban A (0,9147936746014720) := (r 50 (r 46 (r 13 (c104 z) (r 14 (c456 z) (c107 z))) (c147 z)) (c583 z))
lemma c585 : Ban A (1196268651085824,2048) := (r 12 (c102 z) (r 45 (c134 z) (c94 z)))
lemma c586 : Ban A (38280596836843520,296960) := (r 21 (c172 z) (r 19 (c468 z) (r 53 (c176 z) (r 47 (r 52 (r 13 (c110 z) (r 20 (r 54 (c166 z) (r 16 (r 46 (r 50 (c585 z) (r 12 (r 14 (c112 z) (r 36 (r 49 (r 17 (c142 z) (r 45 (r 48 (c377 z) (c117 z)) (c137 z))) (c127 z)) (c115 z))) (c101 z))) (c147 z)) (c125 z))) (c157 z))) (c149 z)) (c584 z)))))
lemma c587 : Ban A (292057777152,36028797019013121) := (r 48 (r 36 (r 7 (r 37 (r 6 (c570 z) (r 42 (c571 z) (c578 z))) (c569 z)) (c566 z)) (c115 z)) (c117 z))
lemma c588 : Ban A (274877907968,53034389213056073729) := (r 51 (r 44 (r 11 (c86 z) (r 15 (c562 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 55 (c586 z) (r 34 (r 14 (r 50 (c582 z) (r 47 (c527 z) (r 21 (r 19 (c533 z) (c534 z)) (c528 z)))) (c587 z)) (c552 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))))) (c237 z)) (c577 z))
lemma c589 : Ban A (2097152,53035655850451535872) := (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 53 (c170 z) (r 51 (r 15 (c525 z) (c529 z)) (c159 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))
lemma c590 : Ban A (292062233600,36169534509451265) := (r 14 (r 51 (c528 z) (c513 z)) (c587 z))
lemma c591 : Ban A (36028797023420416,1266637397819392) := (r 53 (c176 z) (r 51 (r 17 (c140 z) (r 45 (r 56 (c0 z) (r 12 (c97 z) (r 46 (r 52 (c150 z) (r 13 (r 54 (r 14 (c315 z) (c450 z)) (c169 z)) (c101 z))) (c103 z)))) (c137 z))) (c159 z)))
lemma c592 : Ban A (274877907968,53035655850451533825) := (r 18 (r 44 (r 11 (c86 z) (r 21 (c589 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 55 (c591 z) (r 34 (r 15 (r 54 (r 16 (c124 z) (r 45 (r 12 (c97 z) (r 46 (r 14 (c501 z) (r 52 (c150 z) (c113 z))) (c103 z))) (c135 z))) (c169 z)) (c590 z)) (c535 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))))) (c237 z)) (c588 z))
lemma c593 : Ban A (141029546394624,39406496740034561) := (r 15 (r 17 (r 13 (r 12 (c490 z) (r 45 (r 16 (c130 z) (r 49 (c138 z) (r 20 (r 54 (c166 z) (c129 z)) (c155 z)))) (c94 z))) (c489 z)) (c493 z)) (c587 z))
lemma c594 : Ban A (274877907968,53073795709795827713) := (r 18 (r 47 (r 44 (r 11 (c86 z) (r 34 (r 14 (r 20 (r 54 (c166 z) (r 15 (c501 z) (c499 z))) (c155 z)) (c593 z)) (c515 z))) (c237 z)) (c592 z)) (c573 z))
lemma c595 : Ban A (274877907968,53071543909982142465) := (r 47 (r 51 (r 44 (r 11 (c86 z) (r 15 (c525 z) (r 18 (r 49 (c144 z) (r 54 (r 21 (c168 z) (r 22 (r 34 (r 14 (c527 z) (c587 z)) (c535 z)) (c173 z))) (c127 z))) (c588 z)))) (c237 z)) (c594 z)) (c592 z))
lemma c596 : Ban A (274877907968,53035515112963178497) := (r 18 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 55 (r 53 (c176 z) (r 51 (r 44 (r 11 (c86 z) (r 15 (c525 z) (r 20 (r 47 (r 54 (c166 z) (r 49 (c144 z) (c127 z))) (c592 z)) (c157 z)))) (c237 z)) (c159 z))) (c595 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c588 z))
lemma c597 : Ban A (37154696930263040,559104) := (r 53 (c176 z) (r 51 (r 49 (c144 z) (r 16 (r 45 (c134 z) (r 12 (r 20 (r 54 (r 47 (c166 z) (r 13 (c100 z) (c536 z))) (c127 z)) (c157 z)) (c94 z))) (c123 z))) (c159 z)))
lemma c598 : Ban A (3377699725000704,559104) := (r 55 (c597 z) (r 49 (c144 z) (r 16 (r 47 (c498 z) (r 21 (r 54 (r 20 (c164 z) (r 53 (c170 z) (c157 z))) (c127 z)) (c528 z))) (c123 z))))
lemma c599 : Ban A (1126191969076224,559105) := (r 55 (c597 z) (r 14 (r 51 (c598 z) (r 47 (r 20 (r 54 (c166 z) (c499 z)) (c155 z)) (c509 z))) (c587 z)))
lemma c600 : Ban A (1266637395206144,524288) := (r 46 (c104 z) (r 52 (c110 z) (c153 z)))
lemma c601 : Ban A (140737488650240,2251799814234112) := (r 20 (r 54 (c166 z) (c492 z)) (c155 z))
lemma c602 : Ban A (1266637399687168,36028797019504640) := (r 13 (c600 z) (r 51 (r 17 (c140 z) (r 45 (c453 z) (r 16 (r 21 (c524 z) (r 53 (r 20 (c160 z) (r 54 (c124 z) (c165 z))) (c175 z))) (c131 z)))) (c601 z)))
lemma c603 : Ban A (1125899907137536,53070418010075301888) := (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 14 (c501 z) (r 47 (c602 z) (r 13 (r 12 (c100 z) (r 45 (r 51 (c453 z) (r 53 (r 21 (c170 z) (r 17 (c502 z) (r 49 (r 54 (c126 z) (c169 z)) (c143 z)))) (c159 z))) (c94 z))) (c107 z)))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))
lemma c604 : Ban A (274877907968,53034389213056335873) := (r 18 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 50 (r 44 (r 11 (c86 z) (r 34 (r 15 (r 55 (r 21 (c172 z) (r 53 (c176 z) (r 51 (r 14 (r 45 (c453 z) (r 12 (r 13 (c100 z) (r 54 (c345 z) (r 47 (r 46 (c102 z) (r 52 (c112 z) (c153 z))) (c517 z)))) (c94 z))) (c454 z)) (c159 z)))) (c603 z)) (c599 z)) (c552 z))) (c237 z)) (c596 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c588 z))
lemma c605 : Ban A (786432,8192) := (r 46 (c146 z) (r 12 (r 52 (c148 z) (r 14 (r 47 (r 50 (c266 z) (c105 z)) (c111 z)) (c109 z))) (c99 z)))
lemma c606 : Ban A (1266637396017152,48422703194628425728) := (r 12 (c458 z) (r 45 (r 51 (c453 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 21 (c477 z) (r 17 (c136 z) (r 49 (r 54 (c126 z) (r 20 (r 55 (c343 z) (r 53 (c156 z) (c175 z))) (c165 z))) (c143 z)))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c94 z)))
lemma c607 : Ban A (140737489174528,48422703194628425728) := (r 46 (c146 z) (r 50 (c606 z) (r 51 (c516 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 21 (c477 z) (r 12 (r 45 (c97 z) (r 16 (r 54 (c124 z) (r 20 (r 17 (r 55 (c313 z) (r 53 (c156 z) (c175 z))) (c137 z)) (c165 z))) (c135 z))) (c103 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))))))
lemma c608 : Ban A (0,1196268651151360) := (r 12 (r 45 (r 56 (c0 z) (c97 z)) (c137 z)) (c103 z))
lemma c609 : Ban A (141012366263296,53034389213055811585) := (r 18 (r 19 (r 13 (r 44 (r 11 (c86 z) (r 15 (c607 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 14 (c106 z) (r 34 (r 55 (r 51 (c468 z) (r 53 (c176 z) (r 20 (r 54 (c166 z) (r 49 (r 17 (c138 z) (r 46 (c146 z) (r 50 (r 12 (c100 z) (r 21 (c477 z) (r 16 (r 45 (c134 z) (c368 z)) (c125 z)))) (c608 z)))) (c127 z))) (c161 z)))) (c587 z)) (c552 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))))) (c237 z)) (c605 z)) (c604 z)) (c588 z))
lemma c610 : Ban A (274877906944,54187310717662658560) := (r 33 (r 0 (c4 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 44 (r 11 (c443 z) (r 10 (r 18 (r 47 (c609 z) (r 19 (r 52 (c148 z) (r 14 (r 51 (r 17 (c140 z) (r 20 (c154 z) (r 46 (c146 z) (r 49 (c144 z) (r 53 (c158 z) (c269 z)))))) (c514 z)) (c113 z))) (c604 z))) (c588 z)) (c89 z))) (c237 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c211 z))
lemma c611 : Ban A (2251799814471680,131072) := (r 20 (c154 z) (r 46 (c146 z) (r 49 (c144 z) (r 52 (c148 z) (r 53 (c158 z) (c269 z))))))
lemma c612 : Ban A (281663955272832,36029071896870976) := (r 2 (c21 z) (r 3 (r 39 (c35 z) (r 41 (r 4 (c31 z) (r 42 (c261 z) (c44 z))) (c54 z))) (c26 z)))
lemma c613 : Ban A (285890203092096,0) := (r 8 (c75 z) (r 41 (c261 z) (r 43 (c84 z) (c70 z))))
lemma c614 : Ban A (281560876057600,36030171408498754) := (r 7 (r 35 (r 37 (c612 z) (r 2 (r 3 (c23 z) (r 42 (c613 z) (r 5 (r 39 (r 41 (c51 z) (c256 z)) (c36 z)) (c46 z)))) (c18 z))) (c60 z)) (c58 z))
lemma c615 : Ban A (17179869377,0) := (r 1 (c7 z) (r 35 (c55 z) (r 2 (r 37 (c257 z) (c20 z)) (c16 z))))
lemma c616 : Ban A (281560876057601,36029071896870912) := (r 1 (c7 z) (r 40 (c11 z) (r 6 (r 7 (c615 z) (r 43 (c84 z) (r 8 (r 42 (c75 z) (r 5 (r 41 (c49 z) (c68 z)) (c46 z))) (c66 z)))) (c614 z))))
lemma c617 : Ban A (283673999967297,17179869186) := (r 40 (r 35 (c59 z) (r 2 (r 37 (r 9 (c81 z) (r 42 (c333 z) (c78 z))) (c20 z)) (c16 z))) (c14 z))
lemma c618 : Ban A (281474976711745,17179869312) := (r 43 (c84 z) (r 41 (r 1 (r 40 (c9 z) (r 35 (r 9 (c81 z) (r 42 (c303 z) (c78 z))) (c62 z))) (c617 z)) (c68 z)))
lemma c619 : Ban A (137438953472,36037885169763008) := (r 35 (r 2 (c21 z) (r 3 (r 4 (c31 z) (r 39 (c35 z) (c282 z))) (c26 z))) (c56 z))
lemma c620 : Ban A (281543696188417,36029071896871040) := (r 34 (c616 z) (r 6 (c618 z) (r 40 (r 1 (c9 z) (r 9 (c81 z) (r 43 (c84 z) (r 37 (c619 z) (r 2 (r 3 (c23 z) (c294 z)) (c18 z)))))) (c58 z))))
lemma c621 : Ban A (282024732525729,17179869186) := (r 40 (r 35 (c61 z) (r 2 (r 37 (r 9 (c81 z) (r 42 (c358 z) (c78 z))) (c20 z)) (c16 z))) (c14 z))
lemma c622 : Ban A (281474976711809,17179869248) := (r 9 (c81 z) (r 8 (r 41 (c63 z) (r 5 (r 39 (r 1 (r 40 (c9 z) (r 35 (r 42 (c335 z) (c78 z)) (c60 z))) (c621 z)) (c54 z)) (c50 z))) (c72 z)))
lemma c623 : Ban A (137438953472,36039019041128960) := (r 1 (r 2 (c17 z) (r 3 (r 4 (c31 z) (r 39 (c35 z) (c300 z))) (c26 z))) (c14 z))
lemma c624 : Ban A (3377699721053184,53034389487933851648) := (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 55 (c468 z) (r 18 (c611 z) (r 14 (c582 z) (r 15 (c562 z) (r 48 (r 32 (r 0 (r 36 (r 7 (r 34 (c616 z) (r 6 (r 35 (c55 z) (r 9 (c81 z) (r 40 (c57 z) (r 43 (c84 z) (r 37 (c623 z) (r 2 (r 3 (c23 z) (c330 z)) (c22 z))))))) (c622 z))) (c620 z)) (c115 z)) (c3 z)) (c253 z)) (c117 z)))))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))
lemma c625 : Ban A (2251799813685248,53052544349053716480) := (r 15 (r 49 (r 18 (c144 z) (c558 z)) (c129 z)) (c125 z))
lemma c626 : Ban A (3377699720527872,53034529950544955392) := (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 46 (r 13 (c104 z) (r 14 (r 55 (r 15 (c559 z) (r 22 (c586 z) (r 56 (c0 z) (r 58 (c190 z) (c180 z))))) (c582 z)) (c107 z))) (c147 z)) (c201 z)) (c189 z))) (c233 z)) (c221 z))
lemma c627 : Ban A (3412884092617728,53034530225422075904) := (r 17 (c136 z) (r 19 (c624 z) (r 18 (r 16 (c134 z) (r 54 (r 15 (c264 z) (r 49 (c144 z) (c123 z))) (c625 z))) (c626 z))))
lemma c628 : Ban A (3377699720528896,53034530225422075904) := (r 45 (c627 z) (r 12 (r 13 (c100 z) (r 14 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 46 (c102 z) (r 18 (r 19 (c605 z) (r 54 (r 55 (c345 z) (r 15 (c501 z) (c598 z))) (c539 z))) (c580 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c107 z))) (c94 z)))
lemma c629 : Ban A (3518437208915968,53034389213055813632) := (r 18 (r 19 (c606 z) (r 13 (c600 z) (r 17 (c140 z) (r 45 (c453 z) (r 16 (r 14 (c498 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 21 (c524 z) (r 12 (r 46 (c102 z) (r 49 (c144 z) (r 55 (r 53 (c176 z) (r 54 (c124 z) (c310 z))) (c603 z)))) (c94 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c131 z)))))) (c562 z))
lemma c630 : Ban A (3377699724985345,274877941760) := (r 17 (c140 z) (r 19 (c611 z) (r 14 (c598 z) (r 48 (r 36 (r 55 (c597 z) (r 7 (r 34 (c616 z) (r 6 (r 35 (c55 z) (r 9 (c81 z) (r 40 (c57 z) (r 43 (c84 z) (r 37 (c623 z) (r 2 (r 3 (c23 z) (c330 z)) (c22 z))))))) (c622 z))) (c620 z))) (c115 z)) (c117 z)))))
lemma c631 : Ban A (3377699720527872,54187310717662660608) := (r 10 (r 38 (c610 z) (r 47 (r 15 (c629 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 32 (r 0 (r 18 (c630 z) (r 55 (c586 z) (r 14 (c582 z) (r 48 (r 36 (r 7 (r 34 (c616 z) (r 6 (r 35 (c55 z) (r 9 (c81 z) (r 40 (c57 z) (r 43 (c84 z) (r 37 (c623 z) (r 2 (r 3 (c23 z) (c330 z)) (c22 z))))))) (c622 z))) (c620 z)) (c115 z)) (c117 z))))) (c3 z)) (c253 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c628 z))) (c89 z))
lemma c632 : Ban A (1125899906842624,562949953716224) := (r 16 (r 17 (c132 z) (c139 z)) (c123 z))
lemma c633 : Ban A (2251799813685248,54043195530543104) := (r 20 (r 53 (c160 z) (c175 z)) (c165 z))
lemma c634 : Ban A (1125899913134080,802816) := (r 46 (r 13 (c104 z) (r 47 (c524 z) (c107 z))) (c147 z))
lemma c635 : Ban A (3377699724724224,311296) := (r 56 (c0 z) (r 12 (c95 z) (r 49 (r 45 (c96 z) (r 54 (c541 z) (r 36 (r 48 (r 55 (c383 z) (r 21 (r 19 (r 52 (r 46 (c152 z) (r 13 (r 20 (c154 z) (r 47 (c110 z) (c167 z))) (c99 z))) (c550 z)) (c634 z)) (c633 z))) (c117 z)) (c115 z)))) (c632 z))))
lemma c636 : Ban A (281474980939776,36028797018963968) := (r 36 (c120 z) (r 2 (r 3 (r 56 (c0 z) (c388 z)) (c30 z)) (c28 z)))
lemma c637 : Ban A (128,281904473441288) := (r 4 (r 43 (r 8 (c65 z) (r 42 (r 5 (c41 z) (r 41 (c67 z) (r 6 (r 35 (c55 z) (r 40 (c57 z) (c361 z))) (c50 z)))) (c76 z))) (c85 z)) (c32 z))
lemma c638 : Ban A (133,281767034487816) := (r 37 (r 1 (c17 z) (r 40 (r 6 (c57 z) (r 43 (r 41 (c67 z) (r 5 (r 9 (r 39 (r 8 (c65 z) (r 42 (c327 z) (c76 z))) (c54 z)) (c82 z)) (c50 z))) (c85 z))) (c14 z))) (c637 z))
lemma c639 : Ban A (13331578487301,128) := (r 8 (c73 z) (r 35 (c21 z) (r 6 (r 41 (c295 z) (c64 z)) (c56 z))))
lemma c640 : Ban A (137438953477,281767034487936) := (r 9 (r 43 (r 42 (c639 z) (r 5 (r 35 (c21 z) (r 6 (r 41 (c49 z) (c262 z)) (c56 z))) (c46 z))) (c85 z)) (c82 z))
lemma c641 : Ban A (5,281767034487816) := (r 7 (c638 z) (r 37 (c640 z) (r 6 (r 39 (r 41 (c53 z) (r 8 (r 9 (r 42 (c73 z) (c262 z)) (c82 z)) (c64 z))) (c36 z)) (c332 z))))
lemma c642 : Ban A (32,1099511628160) := (r 6 (r 41 (c49 z) (c64 z)) (c58 z))
lemma c643 : Ban A (68719476741,281749854618624) := (r 9 (r 3 (c23 z) (r 34 (r 42 (c77 z) (r 5 (r 8 (c71 z) (r 40 (c11 z) (r 7 (r 6 (c615 z) (r 35 (r 43 (r 41 (c67 z) (r 37 (c21 z) (c256 z))) (c85 z)) (c60 z))) (c642 z)))) (c46 z))) (c641 z))) (c82 z))
lemma c644 : Ban A (8796093022729,2473901162564) := (r 39 (r 37 (c35 z) (r 1 (r 5 (r 35 (r 4 (c33 z) (r 42 (c297 z) (c44 z))) (c22 z)) (c50 z)) (c18 z))) (c54 z))
lemma c645 : Ban A (137,281749854618628) := (r 43 (r 41 (c67 z) (r 9 (r 6 (r 35 (c55 z) (r 37 (r 4 (c31 z) (r 34 (c615 z) (r 39 (c35 z) (r 40 (c57 z) (c338 z))))) (c22 z))) (c644 z)) (c82 z))) (c85 z))
lemma c646 : Ban A (0,283673999967360) := (r 8 (r 9 (r 34 (c71 z) (r 42 (c73 z) (c262 z))) (c82 z)) (c64 z))
lemma c647 : Ban A (15393162789449,274877906948) := (r 5 (c49 z) (r 4 (r 37 (c31 z) (r 1 (r 35 (c283 z) (c22 z)) (c18 z))) (c40 z)))
lemma c648 : Ban A (9,281767034487812) := (r 7 (c645 z) (r 41 (r 43 (r 8 (c69 z) (r 42 (r 9 (r 6 (c647 z) (r 40 (r 1 (c9 z) (r 37 (r 4 (c31 z) (r 39 (c35 z) (c302 z))) (c18 z))) (c58 z))) (c82 z)) (c76 z))) (c85 z)) (c646 z)))
lemma c649 : Ban A (4229121,36029071896888320) := (r 48 (c636 z) (r 36 (r 2 (c643 z) (r 3 (r 34 (r 1 (c7 z) (r 37 (r 4 (c31 z) (r 5 (r 7 (c645 z) (r 41 (r 6 (c49 z) (r 40 (c11 z) (c58 z))) (c646 z))) (c40 z))) (c18 z))) (c648 z)) (c26 z))) (c119 z)))
lemma c650 : Ban A (16,68719476742) := (r 3 (r 37 (c31 z) (c18 z)) (c24 z))
lemma c651 : Ban A (36030996042252305,4947802326208) := (r 40 (r 1 (c9 z) (r 34 (c11 z) (r 8 (r 43 (c69 z) (r 48 (r 36 (c120 z) (r 2 (r 3 (c25 z) (r 35 (r 37 (c21 z) (c36 z)) (c56 z))) (c650 z))) (c85 z))) (c76 z)))) (c58 z))
lemma c652 : Ban A (36030996042252289,4672924419072) := (r 5 (r 39 (c51 z) (r 4 (r 6 (c49 z) (r 7 (r 8 (c63 z) (r 34 (r 1 (c7 z) (r 43 (c67 z) (r 48 (r 36 (c120 z) (r 2 (r 3 (c25 z) (r 40 (c11 z) (r 35 (r 37 (c21 z) (c36 z)) (c60 z)))) (c650 z))) (c85 z)))) (c76 z))) (c651 z))) (c44 z))) (c46 z))
lemma c653 : Ban A (7,64) := (r 35 (c15 z) (r 40 (c9 z) (c60 z)))
lemma c654 : Ban A (6597069766656,1099511628866) := (r 34 (r 9 (c77 z) (r 7 (r 43 (c67 z) (c80 z)) (c58 z))) (c14 z))
lemma c655 : Ban A (4398046511104,8796093023360) := (r 8 (r 9 (c73 z) (c80 z)) (c66 z))
lemma c656 : Ban A (288072046477317,137438954504) := (r 39 (r 6 (c53 z) (r 1 (c653 z) (r 35 (r 40 (r 7 (c61 z) (r 43 (r 8 (c69 z) (r 34 (c11 z) (r 9 (c83 z) (c72 z)))) (c655 z))) (c654 z)) (c20 z)))) (c36 z))
lemma c657 : Ban A (292470092988417,34359738368) := (r 8 (c69 z) (r 9 (c83 z) (r 34 (r 7 (c67 z) (r 40 (c11 z) (c62 z))) (c72 z))))
lemma c658 : Ban A (4398046511104,549755813960) := (r 4 (r 5 (c41 z) (c48 z)) (c34 z))
lemma c659 : Ban A (36035394088730629,274877924352) := (r 36 (c27 z) (r 48 (r 3 (c25 z) (r 37 (r 35 (c21 z) (r 43 (c657 z) (r 7 (r 1 (c17 z) (r 9 (r 34 (c77 z) (r 40 (r 6 (c57 z) (r 39 (r 4 (c37 z) (r 5 (c51 z) (c40 z))) (c658 z))) (c14 z))) (c80 z))) (c655 z)))) (c656 z))) (c119 z)))
lemma c660 : Ban A (1099511627905,4) := (r 1 (c9 z) (r 35 (c61 z) (c16 z)))
lemma c661 : Ban A (2199023255560,1408749273092) := (r 37 (r 4 (c31 z) (r 5 (r 6 (c49 z) (c60 z)) (c40 z))) (c22 z))
lemma c662 : Ban A (2199023255552,412316860432) := (r 5 (r 39 (c51 z) (c38 z)) (c40 z))
lemma c663 : Ban A (6597069799425,9070970930180) := (r 9 (r 34 (c77 z) (r 7 (r 40 (c660 z) (r 1 (r 48 (r 36 (c120 z) (r 3 (r 35 (r 37 (c19 z) (r 4 (r 5 (c41 z) (r 6 (c55 z) (r 39 (c33 z) (c48 z)))) (c662 z))) (c661 z)) (c24 z))) (c85 z)) (c14 z))) (c655 z))) (c80 z))
lemma c664 : Ban A (15427522527299,0) := (r 8 (c69 z) (r 34 (c7 z) (r 9 (c283 z) (c72 z))))
lemma c665 : Ban A (36044190185949185,1374389535748) := (r 7 (c67 z) (r 6 (r 35 (r 1 (c664 z) (r 8 (c69 z) (r 5 (c642 z) (r 4 (r 34 (r 9 (c77 z) (r 48 (r 56 (c0 z) (r 36 (c383 z) (c650 z))) (c82 z))) (c14 z)) (c40 z))))) (c62 z)) (c58 z)))
lemma c666 : Ban A (2199027484673,274877924352) := (r 55 (r 42 (r 2 (c659 z) (r 43 (r 40 (r 1 (c9 z) (r 37 (r 35 (r 6 (c59 z) (r 34 (c11 z) (r 8 (c69 z) (r 9 (r 48 (c83 z) (r 3 (c648 z) (r 39 (r 4 (c37 z) (r 5 (c51 z) (c40 z))) (c658 z)))) (c72 z))))) (c16 z)) (c18 z))) (c665 z)) (c663 z))) (c652 z)) (c649 z))
lemma c667 : Ban A (34359738368,2473901162530) := (r 6 (r 7 (c55 z) (r 8 (r 42 (r 34 (c75 z) (r 40 (c59 z) (c14 z))) (c46 z)) (c64 z))) (c50 z))
lemma c668 : Ban A (51539640385,2473901163522) := (r 7 (c55 z) (r 8 (r 42 (c75 z) (r 4 (r 9 (c71 z) (r 48 (r 36 (c120 z) (r 2 (r 40 (c11 z) (r 55 (r 3 (c25 z) (r 37 (c21 z) (r 5 (r 39 (c47 z) (c36 z)) (c667 z)))) (c325 z))) (c650 z))) (c82 z))) (c44 z))) (c64 z)))
lemma c669 : Ban A (36028831378702340,2473901162560) := (r 3 (c25 z) (r 37 (c21 z) (r 4 (r 5 (r 42 (c41 z) (c256 z)) (c50 z)) (c32 z))))
lemma c670 : Ban A (51543836673,274877924354) := (r 41 (c666 z) (r 6 (c668 z) (r 55 (r 2 (c669 z) (r 37 (r 39 (r 3 (c35 z) (r 4 (c37 z) (r 42 (r 9 (c77 z) (r 48 (r 36 (c120 z) (c24 z)) (c82 z))) (c44 z)))) (c54 z)) (c18 z))) (c649 z))))
lemma c671 : Ban A (34363967489,274877924354) := (r 34 (c670 z) (r 40 (r 6 (c59 z) (r 41 (c666 z) (r 5 (r 7 (c61 z) (r 8 (r 43 (r 39 (c259 z) (c54 z)) (c68 z)) (c64 z))) (c667 z)))) (c14 z)))
lemma c672 : Ban A (4398046511488,1024) := (r 9 (c73 z) (r 43 (c65 z) (c80 z)))
lemma c673 : Ban A (281612415664129,2508260901952) := (r 39 (r 4 (c37 z) (r 42 (r 7 (r 8 (c672 z) (r 40 (r 34 (c11 z) (r 9 (r 43 (c83 z) (c70 z)) (c72 z))) (c60 z))) (c56 z)) (c44 z))) (c54 z))
lemma c674 : Ban A (281474976710721,2199023255808) := (r 43 (r 9 (c83 z) (r 7 (r 34 (c615 z) (c72 z)) (c64 z))) (c70 z))
lemma c675 : Ban A (64,274877906968) := (r 5 (r 39 (c47 z) (c34 z)) (c40 z))
lemma c676 : Ban A (281474976710656,7164005449730) := (r 9 (r 6 (r 40 (r 7 (c57 z) (r 43 (c83 z) (c68 z))) (c14 z)) (c54 z)) (c78 z))
lemma c677 : Ban A (4229121,274877924354) := (r 35 (c671 z) (r 2 (r 55 (r 36 (c27 z) (r 48 (r 41 (c666 z) (r 37 (r 6 (r 8 (r 3 (c25 z) (r 4 (r 39 (c37 z) (r 5 (r 42 (c41 z) (r 34 (r 9 (c71 z) (r 40 (c11 z) (r 7 (r 43 (c65 z) (c80 z)) (c62 z)))) (c676 z))) (c52 z))) (c675 z))) (c674 z)) (c673 z)) (c20 z))) (c119 z))) (c649 z)) (c16 z)))
lemma c678 : Ban A (2,618475290632) := (r 2 (r 37 (c17 z) (c36 z)) (c24 z))
lemma c679 : Ban A (281474980940370,2748779069440) := (r 43 (c83 z) (r 7 (r 36 (c120 z) (r 3 (r 55 (r 2 (c25 z) (r 37 (c31 z) (r 35 (c55 z) (c22 z)))) (c636 z)) (c678 z))) (c68 z)))
lemma c680 : Ban A (4229202,2765958939648) := (r 5 (r 42 (c41 z) (r 9 (r 48 (c679 z) (r 7 (r 8 (r 43 (c65 z) (c85 z)) (c76 z)) (c262 z))) (c78 z))) (c52 z))
lemma c681 : Ban A (4398046511297,2628519986184) := (r 8 (c672 z) (r 35 (c55 z) (r 40 (c57 z) (r 48 (c674 z) (c361 z)))))
lemma c682 : Ban A (4229203,2473901163520) := (r 34 (c7 z) (r 39 (r 37 (c37 z) (r 3 (c33 z) (r 5 (c47 z) (r 42 (r 7 (c681 z) (r 40 (c9 z) (r 35 (r 2 (c15 z) (r 8 (r 9 (c73 z) (r 48 (r 36 (c120 z) (c24 z)) (c82 z))) (c64 z))) (c62 z)))) (c46 z))))) (c680 z)))
lemma c683 : Ban A (36028797023193107,2473901163520) := (r 6 (c682 z) (r 2 (c653 z) (r 40 (c9 z) (r 35 (r 39 (r 36 (c254 z) (r 3 (c33 z) (c24 z))) (c54 z)) (c60 z)))))
lemma c684 : Ban A (3,2473901163600) := (r 5 (r 42 (r 40 (c9 z) (r 7 (r 8 (c672 z) (r 34 (c7 z) (r 9 (r 35 (r 39 (r 43 (c297 z) (c70 z)) (c54 z)) (c60 z)) (c72 z)))) (c58 z))) (c44 z)) (c40 z))
lemma c685 : Ban A (3377699724724225,274878186496) := (r 15 (r 41 (c666 z) (r 55 (r 1 (r 4 (c683 z) (r 6 (r 3 (r 36 (c29 z) (r 48 (r 8 (r 42 (r 9 (c73 z) (r 5 (r 39 (c47 z) (r 37 (r 35 (c19 z) (r 40 (c9 z) (r 7 (r 43 (c65 z) (c80 z)) (c62 z)))) (c38 z))) (c40 z))) (c44 z)) (c674 z)) (c119 z))) (c675 z)) (c684 z))) (c677 z)) (c649 z))) (c635 z))
lemma c686 : Ban A (3659174701451272,262144) := (r 56 (c0 z) (r 2 (c388 z) (r 36 (c118 z) (r 55 (r 21 (c172 z) (r 15 (c116 z) (r 49 (r 45 (c96 z) (r 54 (c541 z) (r 47 (r 19 (c468 z) (r 52 (c112 z) (c149 z))) (c169 z)))) (c632 z)))) (c28 z)))))
lemma c687 : Ban A (3659174701451264,262144) := (r 3 (c686 z) (r 36 (c118 z) (r 55 (r 21 (c172 z) (r 15 (c116 z) (r 49 (r 56 (c0 z) (r 45 (c96 z) (r 54 (c541 z) (r 47 (r 19 (c468 z) (r 52 (c112 z) (c149 z))) (c169 z))))) (c632 z)))) (c30 z))))
lemma c688 : Ban A (1,36310546873582600) := (r 2 (r 36 (c643 z) (c30 z)) (c26 z))
lemma c689 : Ban A (39406496743704576,262144) := (r 21 (c172 z) (r 19 (c468 z) (r 52 (r 47 (c112 z) (r 56 (c0 z) (r 15 (c376 z) (r 49 (r 45 (c96 z) (r 54 (c541 z) (c169 z))) (c632 z))))) (c149 z))))
lemma c690 : Ban A (9,281749854618628) := (r 34 (r 1 (c7 z) (r 37 (r 4 (c31 z) (r 5 (r 7 (c645 z) (r 41 (r 6 (c49 z) (r 40 (c11 z) (c58 z))) (c646 z))) (c40 z))) (c18 z))) (c648 z))
lemma c691 : Ban A (2814749767139328,35184372088832) := (r 16 (c122 z) (r 17 (c142 z) (c131 z)))
lemma c692 : Ban A (3377699724724225,274878170112) := (r 56 (c0 z) (r 12 (c95 z) (r 14 (r 13 (c579 z) (r 46 (r 55 (c689 z) (r 48 (c687 z) (r 3 (r 2 (r 36 (c23 z) (r 15 (r 45 (c96 z) (r 49 (c691 z) (r 17 (r 16 (c132 z) (r 54 (r 47 (c581 z) (r 52 (r 19 (c152 z) (r 21 (r 20 (c164 z) (r 53 (c170 z) (c157 z))) (c528 z))) (c111 z))) (c129 z))) (c139 z)))) (c121 z))) (c690 z)) (c688 z)))) (c99 z))) (c685 z))))
lemma c693 : Ban A (3377699725049865,281749854622720) := (r 17 (c132 z) (r 19 (c611 z) (r 2 (r 36 (c23 z) (r 15 (r 54 (c124 z) (r 55 (c25 z) (r 21 (r 47 (c524 z) (r 13 (r 46 (c104 z) (r 14 (r 52 (c108 z) (c153 z)) (c119 z))) (c507 z))) (c633 z)))) (c121 z))) (c690 z))))
lemma c694 : Ban A (281474983004160,562949953945600) := (r 53 (c170 z) (r 20 (r 55 (c172 z) (r 15 (c636 z) (r 54 (c164 z) (c127 z)))) (c157 z)))
lemma c695 : Ban A (3659174697500672,36028797021065220) := (r 47 (r 17 (c140 z) (r 19 (c611 z) (r 13 (c600 z) (r 46 (r 36 (r 14 (c118 z) (r 52 (c150 z) (c109 z))) (c28 z)) (c99 z))))) (c528 z))
lemma c696 : Ban A (37295434418620416,562949953945600) := (r 13 (c600 z) (r 56 (c0 z) (r 12 (c95 z) (r 46 (r 52 (c150 z) (r 14 (r 53 (c176 z) (r 20 (r 54 (c166 z) (r 15 (c376 z) (c127 z))) (c157 z))) (c109 z))) (c99 z)))))
lemma c697 : Ban A (3377699724724233,274877907968) := (r 56 (c0 z) (r 12 (c95 z) (r 18 (r 17 (c140 z) (r 45 (c96 z) (r 16 (r 48 (r 49 (c144 z) (r 19 (c611 z) (r 21 (c694 z) (r 2 (c388 z) (r 55 (r 47 (c696 z) (r 54 (r 15 (c124 z) (r 53 (c176 z) (r 14 (r 13 (c449 z) (c507 z)) (c368 z)))) (c169 z))) (c695 z)))))) (c693 z)) (c131 z)))) (c692 z))))
lemma c698 : Ban A (36028797023223808,175921860464640) := (r 21 (c172 z) (r 53 (c176 z) (r 15 (r 54 (c124 z) (c169 z)) (c368 z))))
lemma c699 : Ban A (3377699724732417,274877907968) := (r 18 (r 17 (c140 z) (r 19 (c611 z) (r 46 (c104 z) (r 52 (r 14 (c108 z) (r 56 (c0 z) (r 12 (c95 z) (r 45 (c96 z) (r 16 (r 47 (c600 z) (r 55 (c698 z) (r 21 (r 3 (c697 z) (r 2 (r 36 (r 48 (r 49 (c144 z) (c694 z)) (c643 z)) (c30 z)) (c26 z))) (c528 z)))) (c131 z)))))) (c153 z))))) (c692 z))
lemma c700 : Ban A (3377699720527872,54187310717662658560) := (r 11 (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 32 (r 38 (c610 z) (r 0 (r 44 (r 10 (c86 z) (r 3 (c697 z) (r 13 (c699 z) (r 12 (c95 z) (r 18 (r 47 (r 49 (c144 z) (r 46 (r 19 (c146 z) (r 55 (c696 z) (r 2 (r 52 (c150 z) (r 14 (r 36 (r 48 (c118 z) (c643 z)) (c30 z)) (c109 z))) (c26 z)))) (c99 z))) (c507 z)) (c692 z)))))) (c237 z)) (c3 z))) (c253 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c631 z))
lemma c701 : Ban A (2392537302044672,54187310717662658560) := (r 56 (c0 z) (r 45 (c97 z) (r 11 (c95 z) (r 50 (c631 z) (r 17 (r 15 (c519 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 14 (c527 z) (r 48 (r 10 (r 32 (r 38 (c610 z) (r 0 (r 36 (r 18 (c140 z) (r 55 (c586 z) (r 7 (r 34 (c616 z) (r 6 (r 35 (c55 z) (r 9 (c81 z) (r 40 (c57 z) (r 43 (c84 z) (r 37 (c623 z) (r 2 (r 3 (c23 z) (c330 z)) (c22 z))))))) (c622 z))) (c620 z)))) (c115 z)) (c3 z))) (c253 z)) (c89 z)) (c117 z))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z))) (c137 z))))))
lemma c702 : Ban A (2533274790395913,1208090874920091648) := (r 36 (r 2 (c23 z) (r 49 (r 17 (c142 z) (r 45 (r 56 (c0 z) (r 11 (c96 z) (r 10 (r 7 (r 34 (c616 z) (r 6 (r 35 (c55 z) (r 9 (c81 z) (r 40 (c660 z) (r 43 (c84 z) (r 37 (c623 z) (c22 z)))))) (c622 z))) (c620 z)) (c89 z)))) (c137 z))) (c127 z))) (c115 z))
lemma c703 : Ban A (2674012278751240,54223339514681884672) := (r 12 (c701 z) (r 50 (c700 z) (r 13 (r 52 (c110 z) (r 19 (r 53 (c158 z) (r 22 (r 54 (c520 z) (r 32 (r 38 (c610 z) (r 0 (r 14 (c106 z) (r 15 (r 11 (c636 z) (c525 z)) (c702 z))) (c3 z))) (c253 z))) (c177 z))) (c149 z))) (c101 z))))
lemma c704 : Ban A (2674012278751240,54223339514681622528) := (r 12 (c701 z) (r 50 (c700 z) (r 13 (r 14 (c106 z) (r 18 (r 17 (c140 z) (r 45 (r 56 (c0 z) (r 11 (c96 z) (r 15 (c525 z) (r 36 (r 2 (c23 z) (r 10 (r 32 (r 38 (c610 z) (r 0 (r 7 (r 34 (c616 z) (r 6 (r 35 (c55 z) (r 9 (c81 z) (r 40 (c57 z) (r 43 (c84 z) (r 37 (c623 z) (c22 z)))))) (c622 z))) (c620 z)) (c3 z))) (c253 z)) (c89 z))) (c115 z))))) (c137 z))) (c703 z))) (c101 z))))
lemma c705 : Ban A (281474976711681,36029071896870920) := (r 9 (c81 z) (r 36 (r 34 (c616 z) (r 7 (r 6 (r 35 (c55 z) (r 40 (c57 z) (r 43 (c84 z) (r 37 (c623 z) (c330 z))))) (c622 z)) (c620 z))) (c30 z)))
lemma c706 : Ban A (70368744187904,1125899906842624) := (r 56 (c0 z) (r 45 (c96 z) (r 16 (r 17 (c263 z) (c137 z)) (c135 z))))
lemma c707 : Ban A (2392537302040576,54223339514681622528) := (r 12 (c701 z) (r 50 (c700 z) (r 13 (r 46 (r 11 (c706 z) (r 10 (r 14 (c106 z) (r 15 (c525 z) (r 48 (r 3 (c704 z) (r 38 (c610 z) (r 32 (r 0 (c705 z) (c3 z)) (c253 z)))) (c117 z)))) (c89 z))) (c103 z)) (c101 z))))
lemma c708 : Ban A (2392537302040576,54187310717662658560) := (r 12 (c701 z) (r 50 (c700 z) (r 13 (r 52 (c110 z) (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 55 (r 19 (c468 z) (r 21 (c524 z) (r 14 (c106 z) (r 53 (c176 z) (c450 z))))) (c707 z)) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))) (c101 z))))
lemma c709 : Ban A (38280596832649216,48423969832023621632) := (r 56 (c0 z) (r 28 (r 29 (r 57 (c222 z) (r 24 (r 25 (r 58 (c190 z) (r 22 (r 19 (c468 z) (r 21 (c172 z) (r 18 (c591 z) (r 53 (c176 z) (r 15 (r 54 (r 16 (c124 z) (r 12 (r 45 (c97 z) (c135 z)) (c521 z))) (c169 z)) (c583 z)))))) (c180 z))) (c201 z)) (c189 z))) (c233 z)) (c221 z)))
lemma c710 : Ban A (2251799813685248,53035655850451533824) := (r 55 (c709 z) (r 21 (r 11 (r 56 (c0 z) (r 12 (c95 z) (r 13 (r 45 (c96 z) (r 16 (r 17 (r 46 (c263 z) (c103 z)) (c137 z)) (c135 z))) (c101 z)))) (c589 z)) (c528 z)))
lemma c711 : Ban A (2048,1125899906842624) := (r 56 (c0 z) (r 12 (c95 z) (r 13 (r 45 (c96 z) (r 16 (r 17 (r 46 (c263 z) (c103 z)) (c137 z)) (c135 z))) (c101 z))))
end Switched
end OP3440.Check33

open Finset OP3440 OP3440.Check33 OP3440.Shade OP3440.Trace OP3440.Cord in
theorem op3440_cover33_turn_implication {A : Col} (z : Switched A) : Ban A (2048,1125899906842624) := by
  exact Switched.c711 z
