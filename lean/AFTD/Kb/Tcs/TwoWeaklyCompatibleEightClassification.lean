import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleEightSeed
import AFTD.Kb.Tcs.TwoWeaklyCompatibleEightExactMaximum
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleLiftTreeSound

/-!
# two_weakly_compatible_eight_classification

Topic: combinatorics   Node: a10781eb1187

Provenance: original. Related work: OP-3554. Uses the six-label exclusion of arXiv:2612.01710 §2, the projection method in Appendix A, and the AFTD technique note 2026-12-13-op-2807-3. Experiments 92317, 92324, 92337, 92357, 92378. The certificate checker is proved sound by induction. Every permutation and every prune is checked by the kernel. The classification supplies the projection used in the nine-label upper bound.

Let T be a complement-closed 2-weakly compatible family of subsets of eight labels containing every set of size at most two, with at least 120 members counting both sides. There is an injective relabeling e of the eight labels such that a set is in Lift8.full exactly when its image under e is in T. Lift8.full consists of all sets of size at most two, the 23 sets of Lift8.canonical and all their complements. Here Lift8.full denotes precisely that fixed family defined in the helpers, and the equivalence is required for every subset A of Fin 8 using Finset.image e A.
-/

namespace Lift8
open Finset SplitLiftTest
def rows : List (SideSet 8) :=
  [{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3},{0,1,4},{0,2,4},{1,2,4},{0,1,2,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{0,1,5},{0,2,5},{1,2,5},{0,1,2,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{2,3,4,5},{0,2,3,4,5},{1,2,3,4,5},{0,1,6},{0,2,6},{1,2,6},{0,1,2,6},{0,3,6},{1,3,6},{0,1,3,6},{2,3,6},{0,2,3,6},{1,2,3,6},{0,1,2,3,6},{0,4,6},{1,4,6},{0,1,4,6},{2,4,6},{0,2,4,6},{1,2,4,6},{0,1,2,4,6},{3,4,6},{0,3,4,6},{1,3,4,6},{0,1,3,4,6},{2,3,4,6},{0,2,3,4,6},{1,2,3,4,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{2,3,5,6},{0,2,3,5,6},{1,2,3,5,6},{4,5,6},{0,4,5,6},{1,4,5,6},{0,1,4,5,6},{2,4,5,6},{0,2,4,5,6},{1,2,4,5,6},{3,4,5,6},{0,3,4,5,6},{1,3,4,5,6},{2,3,4,5,6}]
def tab (i : ℕ) := rows[i]?.getD ∅
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

def wins : List ℕ := [14507262309455790639983463,14516706754191566095559527,73745083847133341440584311,73744641127527372157921911,15716040662993111747693431,15716626347117443503131511,14630038940346215745758071,15829538473738629583774583]
def t0 : Tree 8 :=
  (.fork 4 (.fork 8 (.fork 11 (.prune 5 6 2 3 4 1 11 8 4 147573952589676421120 [13,67] (.prune 6 7 2 3 4 1 11 8 4 549755813888 [39] .leaf)) (.fork 13 (.prune 5 6 1 3 4 2 13 8 4 590295810358705651712 [69] (.prune 6 7 1 3 4 2 13 8 4 137438953472 [37] .leaf)) (.fork 15 (.fork 33 (.fork 37 (.prune 6 7 2 3 4 1 37 33 4 549755813888 [39] .leaf) .leaf) .leaf) .leaf))) (.fork 11 (.fork 13 (.prune 6 7 1 2 4 3 13 11 4 8589934592 [33] (.fork 15 (.fork 37 (.fork 39 (.fork 67 (.fork 69 (.prune 5 6 1 2 7 4 67 69 15 1208925819614629174706176 [80] .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.fork 39 (.prune 6 7 1 2 4 3 39 11 4 8589934592 [33] .leaf) .leaf)) (.fork 13 (.fork 33 (.prune 6 7 1 3 4 2 13 33 4 137438953472 [37] .leaf) .leaf) .leaf))) (.fork 8 (.fork 11 (.fork 13 (.prune 5 6 1 2 3 4 13 11 8 1208925819614629174706176 [80] (.fork 15 (.fork 33 (.fork 37 (.prune 6 7 2 3 5 1 37 33 15 549755813888 [39] .leaf) .leaf) .leaf) .leaf)) (.fork 67 (.prune 5 6 1 2 3 4 67 11 8 1208925819614629174706176 [80] .leaf) .leaf)) (.fork 13 (.fork 69 (.prune 5 6 1 2 3 4 13 69 8 1208925819614629174706176 [80] .leaf) .leaf) .leaf)) (.fork 11 (.fork 13 (.fork 15 (.fork 33 (.fork 37 (.prune 6 7 2 3 5 1 37 33 15 549755813888 [39] .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))

def t1 : Tree 8 :=
  (.prune 0 2 1 3 6 7 0 2 85 619007798574623463355449344 [46,75,89] (.prune 3 7 1 2 6 0 85 83 0 77373613638586498096824320 [43,71,86] (.prune 6 7 1 2 3 0 2 1 0 1099545198592 [14,25,40] (.prune 4 5 0 1 6 7 31 28 84 2410129488084992 [44,47,51] (.prune 6 7 0 1 5 4 28 31 5 71827456 [19,22,26] (.prune 0 2 1 4 6 5 0 6 28 9007199271518208 [24,53] (.prune 4 5 1 2 7 0 82 84 0 309485009821345103084519424 [35,88] (.prune 0 2 1 4 7 6 0 31 82 302231455466607247097856 [49,78] (.prune 0 4 2 3 6 7 31 9 83 604462910088789564063744 [48,79] (.prune 0 4 1 2 3 6 29 31 9 4503599627370496 [52] (.prune 5 6 1 2 3 0 82 84 0 73786976294838206464 [66] (.prune 5 7 1 2 3 0 2 1 0 36893488147419103232 [65] (.prune 0 1 2 4 6 5 0 5 30 36028797018963968 [55] (.prune 0 1 2 4 7 5 0 5 84 75557863725914323419136 [76] (.prune 0 1 2 5 7 6 0 29 84 4611686018427387904 [62] (.prune 0 2 1 5 7 6 0 31 82 18446744073709551616 [64] (.prune 3 6 0 1 5 4 28 31 5 576460752303423488 [59] (.prune 4 5 0 1 6 3 31 28 84 17179869184 [34] (.prune 3 7 0 1 5 4 82 85 5 4722366482869645213696 [72] (.prune 3 7 0 1 6 5 82 85 29 288230376151711744 [58] t0))))))))))))))))))))

def search0 : Tree 8 :=
  (.prune 0 1 2 3 4 5 0 84 5 304371277216207671296 [12,16,63,68] (.prune 0 2 1 3 4 5 0 82 6 1182897463726625129472 [10,17,61,70] (.prune 0 3 1 2 4 5 84 82 9 18889610046666657759360 [7,20,57,74] (.prune 0 4 1 2 3 5 5 6 9 2417851640355158390472712 [3,27,50,81] (.prune 0 1 2 3 5 6 0 84 29 18016872419033088 [23,38,41,54] (.prune 0 2 1 3 5 6 0 82 31 72062060806012928 [21,36,42,56] (.prune 3 6 1 2 5 0 31 29 0 1152956693274165248 [18,32,45,60] (.prune 5 6 0 1 7 3 85 82 1 1392843104656470377198780416 [73,77,87,90] t1))))))))

def start0 : ℕ := 72535549176877754508903015
set_option maxHeartbeats 5000000 in
theorem pass0 : check tab 91 0 23 wins search0 start0 (2^91-1) = true := by
  decide +kernel

def t2 : Tree 8 :=
  (.prune 4 5 0 1 7 6 31 28 47 1208925819614629174706176 [80] (.fork 58 (.prune 0 1 3 5 6 7 1 29 58 9444732965739290427392 [73] (.prune 1 6 0 3 5 7 58 46 82 549755813888 [39] (.fork 4 (.fork 8 (.fork 11 (.prune 5 6 2 3 4 1 11 8 4 147573952589676421120 [13,67] .leaf) (.fork 13 (.prune 5 7 1 3 4 2 13 58 4 4611686018427387904 [62] .leaf) .leaf)) (.fork 11 (.prune 5 7 2 3 4 1 11 58 4 8192 [13] .leaf) .leaf)) .win))) (.fork 73 (.prune 2 7 0 3 5 6 73 83 47 137438953472 [37] (.fork 4 (.fork 8 (.fork 11 (.prune 5 6 2 3 4 1 11 73 4 147573952589676421120 [13,67] .leaf) (.fork 13 (.prune 5 7 1 3 4 2 13 8 4 4611686018427387904 [62] .leaf) .leaf)) (.fork 11 (.prune 5 6 2 3 4 1 11 73 4 147573952589676421120 [13,67] .leaf) .leaf)) .win)) (.fork 4 (.fork 8 (.fork 11 (.prune 5 6 2 3 4 1 11 8 4 147573952589676421120 [13,67] .leaf) (.fork 13 (.prune 5 7 1 3 4 2 13 8 4 4611686018427387904 [62] .leaf) .leaf)) (.fork 11 (.fork 13 (.prune 6 7 1 2 4 3 13 11 4 8589934592 [33] .leaf) .leaf) .leaf)) (.fork 8 (.fork 11 (.fork 13 (.fork 15 (.fork 33 (.fork 37 (.prune 6 7 2 3 5 1 37 33 15 549755813888 [39] .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))))

def t3 : Tree 8 :=
  (.prune 3 6 1 2 5 0 46 29 0 1152956693274165248 [18,32,45,60] (.prune 0 1 2 5 6 7 0 29 47 1257434558422476529046913024 [69,77,84,90] (.prune 1 6 0 3 7 2 83 46 2 77373613638586498096824320 [43,71,86] (.prune 6 7 1 2 3 0 2 1 0 1099545198592 [14,25,40] (.prune 6 7 0 1 5 4 28 31 5 71827456 [19,22,26] (.prune 4 5 0 2 7 3 83 30 2 773712524553362688991821824 [34,87,89] (.prune 4 5 0 2 6 7 29 30 82 2832341953150976 [44,49,51] (.prune 0 2 1 4 6 5 0 6 28 9007199271518208 [24,53] (.prune 4 5 1 2 7 0 82 30 0 309485009821345103084519424 [35,88] (.prune 0 4 1 3 5 7 5 9 31 642241841670271749062656 [75,79] (.prune 0 4 1 3 7 6 29 9 46 38685626232171733217968128 [52,85] (.prune 5 6 1 2 3 0 82 1 0 73786976294838206464 [66] (.prune 5 7 1 2 3 0 2 47 0 36893488147419103232 [65] (.prune 0 1 2 3 6 7 0 1 83 281474976710656 [48] (.prune 0 1 2 4 6 5 0 5 47 36028797018963968 [55] (.prune 0 1 2 4 7 5 0 5 30 75557863725914323419136 [76] (.prune 0 2 1 4 7 5 0 6 82 302231454903657293676544 [78] (.prune 0 2 1 5 7 6 0 31 82 18446744073709551616 [64] (.prune 3 6 0 1 5 4 28 46 5 576460752303423488 [59] (.prune 3 7 0 1 5 4 82 31 5 4722366482869645213696 [72] t2))))))))))))))))))))

def search1 : Tree 8 :=
  (.prune 0 1 2 3 4 5 0 47 5 304371277216207671296 [12,16,63,68] (.prune 0 2 1 3 4 5 0 82 6 1182897463726625129472 [10,17,61,70] (.prune 0 3 1 2 4 5 47 82 9 18889610046666657759360 [7,20,57,74] (.prune 0 4 1 2 3 5 5 6 9 2417851640355158390472712 [3,27,50,81] (.prune 0 1 2 3 5 6 0 1 29 18016872419033088 [23,38,41,54] (.prune 0 2 1 3 5 6 0 82 46 72062060806012928 [21,36,42,56] t3))))))

def start1 : ℕ := 14507109835586660355539559
set_option maxHeartbeats 5000000 in
theorem pass1 : check tab 91 0 23 wins search1 start1 (2^91-1) = true := by
  decide +kernel

def t4 : Tree 8 :=
  (.fork 26 (.prune 0 1 4 5 7 6 5 26 84 2251799813685248 [51] (.prune 1 5 0 4 7 6 26 28 56 147573952589676412928 [67] (.fork 4 (.fork 8 (.fork 11 (.prune 5 7 2 3 4 1 11 8 4 18446744073709559808 [13,64] .leaf) (.fork 13 (.prune 5 6 1 3 4 2 13 8 4 590295810358705651712 [69] .leaf) .leaf)) .win) (.fork 8 (.fork 11 (.prune 6 7 2 3 4 1 11 8 26 8192 [13] .leaf) .leaf) .leaf)))) (.fork 51 (.prune 2 6 0 4 7 5 51 55 29 590295810358705651712 [69] (.fork 4 (.fork 8 (.fork 11 (.prune 5 6 2 3 4 1 11 8 4 147573952589676421120 [13,67] .leaf) (.fork 13 (.prune 6 7 1 3 4 2 13 8 4 137438953472 [37] .leaf) .leaf)) .win) (.fork 8 (.fork 11 (.prune 5 7 2 3 4 1 11 8 51 18446744073709559808 [13,64] .leaf) .leaf) .leaf))) (.fork 4 (.fork 8 (.fork 11 (.prune 5 6 2 3 4 1 11 8 4 147573952589676421120 [13,67] .leaf) (.fork 13 (.prune 5 6 1 3 4 2 13 8 4 590295810358705651712 [69] .leaf) .leaf)) (.fork 11 (.fork 13 (.fork 15 (.fork 37 (.fork 64 (.fork 67 (.fork 69 (.prune 5 6 1 2 7 4 67 69 15 1208925819614629174706176 [80] .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.fork 8 (.fork 11 (.fork 13 (.prune 5 6 1 2 3 4 13 11 8 1208925819614629174706176 [80] .leaf) .leaf) .leaf) .leaf))))

def t5 : Tree 8 :=
  (.prune 5 6 0 1 7 3 85 82 1 1392843104656470377198780416 [73,77,87,90] (.prune 3 7 1 2 6 0 85 83 0 77373613638586498096824320 [43,71,86] (.prune 6 7 1 2 3 0 2 1 0 1099545198592 [14,25,40] (.prune 0 2 1 4 7 6 0 6 82 302231455471005293608960 [42,49,78] (.prune 0 2 1 6 7 5 0 56 82 551920074752 [24,31,39] (.prune 0 1 2 4 5 6 0 5 55 140738562097152 [30,47] (.prune 0 1 2 4 7 5 0 5 84 75557863725914327613440 [22,76] (.prune 4 5 1 2 7 0 82 84 0 309485009821345103084519424 [35,88] (.prune 1 5 3 4 6 0 56 28 9 576460752303947776 [19,59] (.prune 0 4 1 3 6 7 29 9 85 604462909877683331530752 [46,79] (.prune 3 7 0 1 6 4 82 85 29 4722366500461831258112 [44,72] (.prune 0 4 1 2 3 6 29 6 9 4503599627370496 [52] (.prune 5 6 1 2 3 0 82 84 0 73786976294838206464 [66] (.prune 5 7 1 2 3 0 2 1 0 36893488147419103232 [65] (.prune 0 1 2 3 6 7 0 1 83 281474976710656 [48] (.prune 0 2 1 4 6 5 0 6 28 9007199254740992 [53] (.prune 0 1 2 5 7 6 0 29 84 4611686018427387904 [62] (.prune 4 5 0 1 7 3 85 82 1 17179869184 [34] (.prune 3 7 0 1 6 5 82 85 29 288230376151711744 [58] (.prune 3 7 0 2 5 6 84 83 56 8589934592 [33] t4))))))))))))))))))))

def search2 : Tree 8 :=
  (.prune 0 1 2 3 4 5 0 84 5 304371277216207671296 [12,16,63,68] (.prune 0 2 1 3 4 5 0 82 56 1182897463726625129472 [10,17,61,70] (.prune 0 3 1 2 4 5 84 82 9 18889610046666657759360 [7,20,57,74] (.prune 0 4 1 2 3 5 5 56 9 2417851640355158390472712 [3,27,50,81] (.prune 0 1 2 3 5 6 0 84 29 18016872419033088 [23,38,41,54] (.prune 1 5 0 3 6 2 29 56 82 1152956693274165248 [18,32,45,60] (.prune 0 2 1 3 5 7 0 2 85 619007798574553163332845568 [21,36,75,89] t5)))))))

def start2 : ℕ := 72535549284964142344569447
set_option maxHeartbeats 5000000 in
theorem pass2 : check tab 91 0 23 wins search2 start2 (2^91-1) = true := by
  decide +kernel

def t6 : Tree 8 :=
  (.prune 1 5 0 3 6 7 29 21 82 18446744073709551616 [64] (.prune 0 4 3 5 6 7 9 29 56 9444732965739290427392 [73] (.fork 62 (.prune 0 1 2 5 6 7 0 29 62 590295810358705651712 [69] (.prune 4 6 0 2 5 7 62 55 82 67108864 [26] (.fork 13 (.fork 4 (.prune 5 7 1 2 4 3 13 62 4 288230376151712000 [8,58] .leaf) (.fork 8 (.fork 11 (.prune 5 6 1 2 3 4 13 11 8 1208925819614629174706176 [80] .leaf) .leaf) .leaf)) .win))) (.fork 69 (.prune 3 7 0 2 5 6 69 83 56 8589934592 [33] (.fork 13 (.fork 4 (.prune 5 6 1 2 4 3 13 69 4 256 [8] (.fork 11 (.prune 5 7 1 2 4 3 13 11 4 288230376151711744 [58] .leaf) .leaf)) (.fork 8 (.prune 5 6 1 2 3 4 13 69 8 1208925819614629174706176 [80] .leaf) .leaf)) .win)) (.fork 4 (.fork 8 (.fork 11 (.prune 5 6 2 3 4 1 11 8 4 8192 [13] (.fork 15 (.fork 26 (.fork 33 (.prune 6 7 3 4 5 2 33 26 15 137438953472 [37] .leaf) .leaf) .leaf) .leaf)) (.fork 13 (.prune 6 7 1 3 4 2 13 8 4 137438953472 [37] .leaf) .leaf)) (.fork 11 (.fork 13 (.prune 5 7 1 2 4 3 13 11 4 288230376151711744 [58] .leaf) .leaf) .leaf)) (.fork 8 (.fork 11 (.fork 13 (.prune 5 6 1 2 3 4 13 11 8 1208925819614629174706176 [80] .leaf) .leaf) .leaf) .leaf))))))

def t7 : Tree 8 :=
  (.prune 1 5 0 3 6 2 29 56 82 1152956693274165248 [18,32,45,60] (.prune 1 5 0 4 7 6 22 28 56 644750598864296248082432 [67,71,75,79] (.prune 2 6 3 4 5 0 29 55 9 22076131901440 [34,36,42,44] (.prune 0 1 2 3 6 7 0 22 83 1238091155013113578522673152 [48,77,90] (.prune 6 7 1 2 3 0 2 22 0 1099545198592 [14,25,40] (.prune 0 2 1 6 7 5 0 56 82 551920074752 [24,31,39] (.prune 0 3 2 4 5 7 2 9 22 96714065569170335050235904 [30,84,86] (.prune 4 6 0 2 7 3 83 55 2 773712525129823424115376128 [59,87,89] (.prune 0 3 4 5 7 6 9 22 82 2955487255461888 [47,49,51] (.prune 2 6 0 3 5 1 56 29 1 8830452760576 [35,43] (.prune 4 6 1 2 7 0 82 55 0 309485009825848668352151552 [52,88] (.prune 1 5 3 4 7 0 21 82 9 4722366482869645737984 [19,72] (.prune 0 2 1 3 6 5 0 82 56 70368744177664 [46] (.prune 5 6 1 2 3 0 82 1 0 73786976294838206464 [66] (.prune 0 2 1 3 7 5 0 2 21 38685626227668133590597632 [85] (.prune 5 7 1 2 3 0 2 1 0 36893488147419103232 [65] (.prune 0 2 1 4 6 5 0 6 28 9007199254740992 [53] (.prune 0 2 1 4 7 5 0 56 82 302231454903657293676544 [78] (.prune 0 1 2 4 7 6 0 29 55 75557863725914323419136 [76] t6)))))))))))))))))))

def search3 : Tree 8 :=
  (.prune 0 1 2 3 4 5 0 1 5 304371277216207671296 [12,16,63,68] (.prune 0 2 1 3 4 5 0 82 56 1182897463726625129472 [10,17,61,70] (.prune 0 3 1 2 4 5 1 82 9 18889610046666657759360 [7,20,57,74] (.prune 0 4 1 2 3 5 5 56 9 2417851640355158390472712 [3,27,50,81] (.prune 0 1 2 3 5 6 0 1 29 18016872419033088 [23,38,41,54] t7)))))

def start3 : ℕ := 14507109943461941964964455
set_option maxHeartbeats 5000000 in
theorem pass3 : check tab 91 0 23 wins search3 start3 (2^91-1) = true := by
  decide +kernel

def t8 : Tree 8 :=
  (.fork 39 (.prune 0 2 1 5 7 6 0 39 82 18446744073709551616 [64] (.prune 4 5 0 1 7 6 39 28 47 1208925819614629174706176 [80] (.fork 4 (.fork 8 (.prune 6 7 1 3 4 2 39 8 4 2048 [11] .win) (.fork 11 (.prune 6 7 1 2 4 3 39 11 4 8589934592 [33] .leaf) .leaf)) (.fork 8 (.fork 11 (.fork 13 (.prune 5 7 1 2 3 4 13 11 8 2251799813685248 [51] .leaf) .leaf) .leaf) .leaf)))) (.fork 64 (.prune 3 6 0 1 7 5 64 46 29 9444732965739290427392 [73] (.fork 4 (.fork 8 (.prune 5 7 1 3 4 2 64 8 4 2048 [11] .win) (.fork 11 (.fork 13 (.prune 6 7 1 2 4 3 13 11 4 8589934592 [33] .leaf) .leaf) .leaf)) (.fork 8 (.fork 11 (.prune 5 7 1 2 3 4 64 11 8 2251799813685248 [51] .leaf) .leaf) .leaf))) (.fork 4 (.fork 8 (.fork 11 (.prune 5 6 2 3 4 1 11 8 4 147573952589676421120 [13,67] .leaf) (.fork 13 (.fork 15 (.fork 33 (.fork 51 (.fork 67 (.fork 73 (.prune 5 6 1 3 7 4 67 73 15 1208925819614629174706176 [80] .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.fork 11 (.fork 13 (.prune 5 6 1 2 4 3 13 11 4 9444732965739290427392 [73] .leaf) .leaf) .leaf)) (.fork 8 (.fork 11 (.fork 13 (.prune 5 6 1 2 3 4 13 11 8 1208925819614629174706176 [80] .leaf) .leaf) .leaf) .leaf))))

def t9 : Tree 8 :=
  (.prune 3 6 1 2 5 0 46 29 0 1152956693274165248 [18,32,45,60] (.prune 0 1 2 5 6 7 0 29 47 1257434558422476529046913024 [69,77,84,90] (.prune 1 6 0 3 7 2 83 75 2 77373613638586498096824320 [43,71,86] (.prune 6 7 1 2 3 0 2 1 0 1099545198592 [14,25,40] (.prune 2 7 3 4 5 0 83 76 9 773712524553362688991821824 [34,87,89] (.prune 2 7 0 3 5 6 75 83 47 171802886144 [22,35,37] (.prune 0 2 1 3 7 5 0 2 75 38685626227668135738081280 [31,85] (.prune 0 2 1 4 6 5 0 75 28 9007199271518208 [24,53] (.prune 0 2 1 4 7 6 0 6 82 302231455466607247097856 [49,78] (.prune 2 7 0 4 6 1 82 76 29 309485009825848668352151552 [52,88] (.prune 3 6 0 1 5 4 28 46 5 576460752303947776 [19,59] (.prune 1 6 3 4 7 0 75 82 9 4722366500461831258112 [44,72] (.prune 0 4 2 3 6 7 6 9 83 604462910088789564063744 [48,79] (.prune 5 6 1 2 3 0 82 1 0 73786976294838206464 [66] (.prune 5 7 1 2 3 0 2 47 0 36893488147419103232 [65] (.prune 0 1 2 4 6 5 0 5 47 36028797018963968 [55] (.prune 0 1 2 4 5 7 0 5 76 1073741824 [30] (.prune 2 7 0 4 6 5 82 76 29 4611686018427387904 [62] (.prune 0 3 4 6 7 5 9 47 82 67108864 [26] (.prune 0 4 3 5 7 6 9 29 75 288230376151711744 [58] t8))))))))))))))))))))

def search4 : Tree 8 :=
  (.prune 0 1 2 3 4 5 0 47 5 304371277216207671296 [12,16,63,68] (.prune 0 2 1 3 4 5 0 82 75 1182897463726625129472 [10,17,61,70] (.prune 0 3 1 2 4 5 47 82 9 18889610046666657759360 [7,20,57,74] (.prune 0 4 1 2 3 5 5 75 9 2417851640355158390472712 [3,27,50,81] (.prune 0 1 2 3 5 6 0 1 29 18016872419033088 [23,38,41,54] (.prune 0 2 1 3 5 6 0 82 46 72062060806012928 [21,36,42,56] t9))))))

def start4 : ℕ := 14620446631175528619442791
set_option maxHeartbeats 5000000 in
theorem pass4 : check tab 91 0 23 wins search4 start4 (2^91-1) = true := by
  decide +kernel

def t10 : Tree 8 :=
  (.fork 4 (.fork 8 (.fork 11 (.prune 5 6 2 3 4 1 11 8 4 147573952589676421120 [13,67] (.fork 15 (.fork 26 (.fork 33 (.prune 6 7 3 4 5 2 33 26 15 137438953472 [37] .leaf) .leaf) .leaf) .leaf)) (.fork 13 (.prune 6 7 1 3 4 2 13 8 4 137438953472 [37] (.fork 15 (.fork 26 (.fork 33 (.fork 67 (.fork 73 (.prune 5 6 1 3 7 4 67 73 15 1208925819614629174706176 [80] .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.fork 15 (.fork 26 (.fork 33 (.prune 6 7 3 4 5 2 33 26 15 137438953472 [37] .leaf) .leaf) .leaf) .leaf))) (.fork 11 (.fork 13 (.prune 5 6 1 2 4 3 13 11 4 9444732965739290427392 [73] (.prune 6 7 1 2 4 3 13 11 4 8589934592 [33] .leaf)) (.fork 67 (.prune 5 6 1 2 4 3 67 11 4 9444732965739290427392 [73] .leaf) .leaf)) (.fork 13 (.fork 33 (.prune 6 7 1 3 4 2 13 33 4 137438953472 [37] .leaf) .leaf) .leaf))) (.fork 8 (.fork 11 (.fork 13 (.prune 5 6 1 2 3 4 13 11 8 1208925819614629174706176 [80] (.prune 6 7 1 2 3 4 13 11 8 67108864 [26] .leaf)) (.fork 67 (.prune 5 6 1 2 3 4 67 11 8 1208925819614629174706176 [80] .leaf) .leaf)) (.fork 13 (.fork 37 (.prune 6 7 1 2 3 4 13 37 8 67108864 [26] .leaf) .leaf) .leaf)) (.fork 11 (.fork 13 (.fork 26 (.prune 6 7 1 2 4 3 13 11 26 8589934592 [33] .leaf) .leaf) .leaf) .leaf)))

def t11 : Tree 8 :=
  (.prune 5 6 0 3 7 2 83 75 2 96717017048222127504752640 [69,71,84,86] (.prune 0 1 2 3 6 7 0 22 83 1238091155013113578522673152 [48,77,90] (.prune 6 7 1 2 3 0 2 22 0 1099545198592 [14,25,40] (.prune 0 4 1 3 7 6 29 9 75 38685626304229327255896064 [52,56,85] (.prune 6 7 0 3 5 1 21 29 1 584132329472 [24,35,39] (.prune 2 7 3 4 6 0 83 76 9 773712525129823424115376128 [59,87,89] (.prune 0 3 4 5 7 6 9 22 82 2955487255461888 [47,49,51] (.prune 0 2 1 3 6 5 0 82 21 70370891661312 [31,46] (.prune 1 6 0 4 7 2 76 82 6 604462909816110680375296 [43,79] (.prune 1 5 3 4 7 0 75 82 9 4722366482869645737984 [19,72] (.prune 5 6 1 2 3 0 82 1 0 73786976294838206464 [66] (.prune 2 7 0 3 5 1 75 83 1 309485009821345068724781056 [88] (.prune 5 7 1 2 3 0 2 1 0 36893488147419103232 [65] (.prune 0 1 2 4 5 6 0 5 22 1073741824 [30] (.prune 0 2 1 4 6 5 0 75 28 9007199254740992 [53] (.prune 0 2 1 4 7 5 0 6 82 302231454903657293676544 [78] (.prune 0 1 2 4 6 7 0 29 76 36028797018963968 [55] (.prune 1 5 0 3 6 7 29 21 82 18446744073709551616 [64] (.prune 2 7 0 3 6 5 75 83 22 4611686018427387904 [62] (.prune 0 4 3 5 7 6 9 29 75 288230376151711744 [58] t10))))))))))))))))))))

def search5 : Tree 8 :=
  (.prune 0 1 2 3 4 5 0 1 5 304371277216207671296 [12,16,63,68] (.prune 0 2 1 3 4 5 0 82 75 1182897463726625129472 [10,17,61,70] (.prune 0 3 1 2 4 5 1 82 9 18889610046666657759360 [7,20,57,74] (.prune 0 4 1 2 3 5 5 75 9 2417851640355158390472712 [3,27,50,81] (.prune 0 1 2 3 5 6 0 1 29 18016872419033088 [23,38,41,54] (.prune 1 5 0 3 6 2 29 21 82 1152956693274165248 [18,32,45,60] (.prune 2 6 3 4 5 0 29 22 9 22076131901440 [34,36,42,44] t11)))))))

def start5 : ℕ := 14620446630964422393201255
set_option maxHeartbeats 5000000 in
theorem pass5 : check tab 91 0 23 wins search5 start5 (2^91-1) = true := by
  decide +kernel

end Lift8

namespace Lift8
open Finset SplitLiftTest SplitTransport

def canonical : Family 8 := ([{0,1,2},{0,1,3},{0,2,3},{0,1,4},{0,2,4},{0,1,2,4},{0,3,4},{0,1,3,4},{0,2,3,4},{0,1,2,3,4},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{0,1,2,4,5},{0,2,3,4,5},{1,3,6},{0,1,3,6},{0,1,3,4,6},{1,5,6},{3,5,6},{1,4,5,6},{0,1,4,5,6}] : List (SideSet 8)).toFinset
def full := sides (small 8 ∪ canonical)

def bases (i j : Fin 8) : Family 8 :=
  {{0,1,2},{0,1,3},{0,2,3},{0,1,4},{0,2,4},{0,3,4},
   {1,4,5},{0,1,4,5},{1,4,5,6},{0,1,4,5,6},
   {2,4,i},{0,2,4,i},{2,4,i,j},{0,2,4,i,j}}
def starts : List ℕ := [start0,start1,start2,start3,start4,start5]
def orders : List (Fin 8 → Fin 8) := [![0,2,1,3,4,5,7,6],
  ![0,1,2,3,4,5,6,7],
  ![0,2,1,4,3,7,6,5],
  ![0,1,2,4,3,7,5,6],
  ![0,3,4,2,1,5,7,6],
  ![0,4,3,2,1,5,6,7],
  ![0,3,4,1,2,7,6,5],
  ![0,4,3,1,2,7,5,6]]
set_option maxRecDepth 6500
set_option maxHeartbeats 5000000

lemma coverage : ∀ A ∈ ((univ : SideSet 8).erase 7).powerset,
    3 ≤ A.card → A.card + 3 ≤ 8 → A ∈ (range 91).image tab := by decide +kernel

lemma small_eq : (small 8).card = 37 := by decide +kernel
lemma full_count : full.card = 120 := by decide +kernel
lemma starting : ∀ i ∈ ({5,6,7} : SideSet 8), ∀ j ∈ ({5,6,7} : SideSet 8), i ≠ j →
    ∃ lo ∈ starts, ∀ k ∈ slots 91 lo, tab k ∈ sides (bases i j) := by decide +kernel

lemma cert {lo : ℕ} (h : lo ∈ starts) :
    ∃ t, check tab 91 0 23 wins t lo (2^91 - 1) = true := by
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,pass0⟩
  · exact ⟨_,pass1⟩
  · exact ⟨_,pass2⟩
  · exact ⟨_,pass3⟩
  · exact ⟨_,pass4⟩
  · exact ⟨_,pass5⟩


lemma winners : ∀ w ∈ wins, ∃ k ∈ range 8,
    (∀ i j : Fin 8, orders[k]?.getD id i = orders[k]?.getD id j → i = j) ∧
    ∀ A ∈ canonical, A.image (orders[k]?.getD id) ∈ sides ((slots 91 w).image tab) := by
  decide +kernel
end Lift8

namespace Lift8
open Finset SplitLiftTest SplitTransport

variable {F : Family 8}

lemma large (sym : ∀ A, A ∈ F ↔ Aᶜ ∈ F) (sz : 120 ≤ F.card) :
    23 ≤ (live tab 91 F).card := by
  have l := lower (width := 91) sym 7 tab (fun A _ r =>
    coverage A (mem_powerset.mpr (fun i hi => mem_erase.mpr ⟨fun e => r (e ▸ hi),mem_univ _⟩)))
  rw [small_eq] at l
  omega

lemma cap (sym : ∀ A, A ∈ F ↔ Aᶜ ∈ F) (ok : split_sides_two_weakly_compatible F) :
    F.card ≤ 120 := by
  let G := F.filter (fun A => 0 ∉ A)
  have t : split_sides_two_weakly_compatible G := SplitEight.inherit_ok (filter_subset _ _) ok
  have u := two_weakly_compatible_eight_exact_maximum.1 G (fun A a => (mem_filter.mp a).2) t
  have s : F ⊆ sides G := by
    intro A a
    rw [mem_sides]
    by_cases h : 0 ∈ A
    · exact Or.inr (mem_filter.mpr ⟨(sym _).mp a, by simp [h]⟩)
    exact Or.inl (mem_filter.mpr ⟨a,h⟩)
  exact (card_le_card s).trans ((sides_count G).trans (by omega))

lemma finish (sym : ∀ A, A ∈ F ↔ Aᶜ ∈ F) (ok : split_sides_two_weakly_compatible F)
    (sm : ∀ A : SideSet 8, A.card ≤ 2 → A ∈ F)
    (e : Fin 8 → Fin 8) (inj : Function.Injective e)
    (mid : ∀ A ∈ canonical, A.image e ∈ F) :
    ∀ A : SideSet 8, A ∈ full ↔ A.image e ∈ F := by
  have core (A : SideSet 8) (a : A ∈ small 8 ∪ canonical) : A ∈ pull F e := by
    apply (mem_pull inj _).mpr
    rcases mem_union.mp a with h|h
    · exact sm _ (card_image_le.trans (mem_filter.mp h).2)
    exact mid A h
  have sub : full ⊆ pull F e := by
    intro A a
    rcases mem_sides.mp a with b|b
    · exact core A b
    exact (SplitTransport.symm sym e _).mpr (core Aᶜ b)
  have eq : full = pull F e := eq_of_subset_of_card_le sub
    (by rw [size F inj, full_count]; exact cap sym ok)
  intro A
  rw [eq,mem_pull inj]

lemma extend (sym : ∀ A, A ∈ F ↔ Aᶜ ∈ F) (ok : split_sides_two_weakly_compatible F)
    (sz : 120 ≤ F.card) {i j : Fin 8}
    (hi : i ∈ ({5,6,7} : SideSet 8)) (hj : j ∈ ({5,6,7} : SideSet 8))
    (ne : i ≠ j) (h : bases i j ⊆ F) :
    ∃ f : Fin 8 → Fin 8, Function.Injective f ∧ ∀ A ∈ canonical, A.image f ∈ F := by
  obtain ⟨lo,a,b⟩ := starting i hi j hj ne
  obtain ⟨t,c⟩ := cert a
  have need : Need tab 91 0 F := fun _ h0 => by omega
  have l : Lower tab 91 F lo := by
    intro u s p
    rcases mem_sides.mp (b u (mem_filter.mpr ⟨mem_range.mpr s,p⟩)) with m|m
    · exact h m
    exact (sym _).mpr (h m)
  have u : Upper tab 91 F (2^91-1) := by
    have all : ∀ i ∈ range 91, (2^91-1 : ℕ).testBit i = true := by decide +kernel
    exact fun k m _ => all k (mem_range.mpr m)
  obtain ⟨w,hw,eq⟩ := sound ok need (large sym sz) t c l u
  obtain ⟨k,_,inj,covers⟩ := winners w hw
  refine ⟨orders[k]?.getD id,fun _ _ e => inj _ _ e,?_⟩
  have sub : (slots 91 w).image tab ⊆ F := by
    rw [← eq]
    intro A m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp hy).2
  intro A m
  rcases mem_sides.mp (covers A m) with a|a
  · exact sub a
  exact (sym _).mpr (sub a)

set_option maxHeartbeats 1500000 in
theorem classify (T : Family 8) (sym : ∀ A, A ∈ T ↔ Aᶜ ∈ T)
    (ok : split_sides_two_weakly_compatible T)
    (hp : ∀ A : SideSet 8, A.card ≤ 2 → A ∈ T)
    (sz : 120 ≤ T.card) :
    ∃ e : Fin 8 → Fin 8, Function.Injective e ∧
      ∀ A : SideSet 8, A ∈ full ↔ A.image e ∈ T := by
  obtain ⟨p,a,b,c,d,u,v,w,nd,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,
      i,j,hi,hj,ij,h11,h12,h13,h14⟩ := SplitEightSeed.seed T sym ok hp sz
  let g : Fin 8 → Fin 8 := [p,a,b,c,d,u,v,w].get
  have ig : Function.Injective g := List.nodup_iff_injective_get.mp nd
  have pre (k : Fin 8) (m : k ∈ ({u,v,w} : SideSet 8)) :
      ∃ r ∈ ({5,6,7} : SideSet 8), g r = k := by
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨5,by decide,rfl⟩
    · exact ⟨6,by decide,rfl⟩
    · exact ⟨7,by decide,rfl⟩
  obtain ⟨s,hs,es⟩ := pre i hi
  obtain ⟨r,hr,er⟩ := pre j hj
  have sr : s ≠ r := fun q => ij (es.symm.trans ((congrArg g q).trans er))
  have base : bases s r ⊆ pull T g := by
    simp only [bases,insert_subset_iff,singleton_subset_iff,mem_pull ig,
      image_insert,image_singleton,es,er]
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
  obtain ⟨f,hf,h⟩ := extend (SplitTransport.symm sym g) (compat ok ig)
    (by rwa [size T ig]) hs hr sr base
  refine ⟨g ∘ f,ig.comp hf,finish sym ok hp _ (ig.comp hf) ?_⟩
  intro A m
  rw [image_comp]
  exact (mem_pull ig _).mp (h A m)
end Lift8

theorem two_weakly_compatible_eight_classification
    (T : Finset (Finset (Fin 8))) (sym : ∀ A, A ∈ T ↔ Aᶜ ∈ T)
    (ok : split_sides_two_weakly_compatible T)
    (hp : ∀ A : Finset (Fin 8), A.card ≤ 2 → A ∈ T)
    (sz : 120 ≤ T.card) :
    ∃ e : Fin 8 → Fin 8, Function.Injective e ∧
      ∀ A : Finset (Fin 8), A ∈ Lift8.full ↔ A.image e ∈ T := by
  exact Lift8.classify T sym ok hp sz
