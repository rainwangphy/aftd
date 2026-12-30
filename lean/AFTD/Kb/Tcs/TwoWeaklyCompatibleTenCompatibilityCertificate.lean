import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenDoubleDeletionObstruction
import AFTD.Kb.Tcs.SplitSidesRunCompatibility

/-!
# two_weakly_compatible_ten_compatibility_certificate

Topic: combinatorics   Node: cc491f03e5f3

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Experiments 79689, 79825 and 79828. Reuses SplitTen from the previous two-deletion obstruction, which had one deletion leaving 80 members. This family loses exactly 24 everywhere, ruling out even the one-step induction starting at ten labels. The counting convention includes the empty split.

Every six-label restriction of the explicit regular family passes the missing-trace test.
-/

namespace SplitRegularTen
open SplitRun
def raw : List ℕ :=
  [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 24, 32, 34, 36, 40, 48, 50, 52, 64, 66, 68, 72, 80, 96, 98, 114, 128, 130, 132, 136, 144, 160, 192, 224, 226, 242, 256, 258, 260, 264, 272, 288, 292, 308, 320, 384, 416, 420, 436, 448, 480, 482, 484, 498, 500, 510, 512, 514, 516, 520, 522, 524, 528, 544, 576, 578, 586, 640, 672, 704, 706, 714, 736, 766, 768, 772, 780, 894, 896, 900, 908, 958, 960, 962, 964, 970, 972, 990, 992, 994, 996, 998, 1000, 1002, 1004, 1006, 1010, 1012, 1014, 1016, 1018, 1020, 1022]
def fam := raw.toFinset.image SplitTen.side
def traces (L : List ℕ) := raw.map (fun t => L.map t.testBit)

def ok (L : List ℕ) := check (bits (traces L))

set_option maxHeartbeats 3000000 in
lemma cert : ((List.range 10).sublistsLen 6).all ok = true := by decide +kernel

end SplitRegularTen

theorem two_weakly_compatible_ten_compatibility_certificate : ((List.range 10).sublistsLen 6).all SplitRegularTen.ok = true := by
  exact SplitRegularTen.cert
