import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourDirectEdgesCycle
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotStarObstruction

/-!
# ef1_four_cut_bounds_gap

Topic: fair_division   Node: c60d921ebde8

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Step toward ef1_four_two_covered_seats and ef1_four_vacancy_second_round, with three independent observers on four slots. Finite replay of the failed rank-four and rank-five restrictions in the shared cut calculation.

Three finite failures of bounds on shared cut tests with four fixed bases and strict orders. Every spare and its one-marker deletions must be low. With four pending markers and at most two covered slots including the spare, an odd demand on labels 0 and 3 can include high label 3. It can also occur when every untouched base counts as covered. Use minimum arrivals on the spare and then the smaller current first-observer value. With five markers and at most three covered slots, all four bare bases can be intrinsically low while the product with star leaves 12323 has exactly two nonzero demands 01. On the first contributing four-hole board another product demands 02, with label 2 cheaper than 0 and 1. This allows a detour through 2 on that board even though the two direct edges cancel. The private bases are fixed and this does not settle the freely movable problem.
-/

namespace EfCutReplay
open EfCycleGap EfStarEx
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

/-- The four bare bases have codes 0, 32, 64 and 96. -/
def axes (j : ℕ) : List Axis := [(1,3),(2,1),(4,1),(8,j)]

/-- The first boolean records whether every bare bundle has a low private shortening.
Those shortenings are supplied as extra witnesses, and are unavailable to the voters. -/
def cap (extra : Bool) (k u v w s : ℕ) (es : List Axis) : Bool :=
  (complete start es).all fun p =>
    let js := offers u v w p
    js.isEmpty ||
    (js.all (fun j => (maskOf (atSlot p j) &&& s) == maskOf (atSlot p j)) &&
     decide (((entries p).filter fun x => (extra && x%32 == 0) || (maskOf x &&& s) != 0).length ≤ k))

def atMostOne (u v w : ℕ) (r : Board) (xs : List Axis) : ℕ :=
  let can (i : ℕ) := (complete r xs).any fun p =>
    decide ((shortList (atSlot r i) (atSlot p i)).length ≤ 2) && canSpare u v w r p i
  slots.foldl (fun i j =>
    if i == 4 || decide (rank u (atSlot r j) < rank u (atSlot r i)) then
      if can j then j else i
    else i) 4

def tag (u v w : ℕ) (r : Board) (xs : List Axis) : ℕ :=
  let z := upper u v w r xs
  if z < 4 then z else atMostOne u v w r xs

def activeTags (u v w : ℕ) (es : List Axis) : List ℕ :=
  ((facets start es).filter (fun a => active u v w a.1 a.2)).map (fun a => tag u v w a.1 a.2)

def threeAxes : List Axis := [(1,1),(2,2),(4,3),(8,2),(16,3)]
def data (u v w : ℕ) :=
  (facets start threeAxes).map fun (r,l) => demand u v w r l

def highU : ℕ := 0x7ef9ebc76e9cb86ed9ab466c98b0c362fc59bea549b30a0f4c1bef655eb96ac56a94a84e992a446890a0d7bb9f1f3d7bf0d5a797bf1b7b523e78e9c3668c982e58a94264889081a2466fff3eccc99f1c7fd4365a1e3868c16284880e182840608080b74e8d7b95aec3a95674b9f1a262
def highV : ℕ := 0x7ef9ebc76e9cb86ed9ab466c98b0996eaeead2ea57f16b7e995966d95eb96ac56a94a84e992a446890a0a7fa4e6a3230f1a51ffe88d8bd733e78e9c3668c982e58a942648890a11727d89d787c9f0fb63efabcfb1e3868c16284880e182840608080b9d35de8576fe083cb66d819ec4e
def highW : ℕ := 0x7ef9ebc76e9cb86ed9ab466c98b0bfb2549ad92d4b915edcccd1ef4f5eb96ac56a94a84e992a446890a0bbafa68cbdf9f6fbefe67fd87aed3e78e9c3668c982e58a9426488908dc39798bbfff8890f8e2f5bb4d81e3868c16284880e18284060808085aa6e0838ecd581428d4a54e75c
def highS : ℕ := 0xfffe00000000000000000000ffff
def coveredU : ℕ := 0x7ef9ebc76e9cb86ed9ab466c98b0eb6724883ee2cff5e77dad1cf5e15eb96ac56a94a84e992a446890a0851ead2fba6bdef93637689ff3743e78e9c3668c982e58a942648890a32fbe7c1b72d3dd7275db1b3c7e1e3868c16284880e182840608080bf02df0a9ab8ccc526b50e58e1ca
def coveredV : ℕ := 0x7ef9ebc76e9cb86ed9ab466c98b0d5cf5c8936adc6bd9a7508f366545eb96ac56a94a84e992a446890a0dd0f961efd3d7bfb9ff71dbbece43e78e9c3668c982e58a942648890cbf3069ff2fc75bf73b4fe18a5791e3868c16284880e182840608080b1a2063a55a9c4d956ec5a35e0c2
def coveredW : ℕ := 0x7ef9ebc76e9cb86ed9ab466c98b0e5de57ff7e6759cdb21c5c7567c05eb96ac56a94a84e992a446890a0fb7b0c6e1778e5cfdbaeddfd34733e78e9c3668c982e58a942648890d747d60f14ebc7dd4317eb95be6a1e3868c16284880e182840608080b712d5485934d2bf2ec4c83266c8
def coveredS : ℕ := 0x300000000000000000000011f
def threeU : ℕ := 0xf9e3be5ed931c51464c6e2fb762f1258aeb29ab4ae6670de23587011934e94fa33a6cc80ad52552911cb7ea13a24c8504affd7a68e79f372a0080c8011e36fe2203df0d7aeade01425c076ed2c275aafba9ebcfe24f1db274c581d3e407b91ce1bbe3c3463616d5a3d8966c43af0a0fd
def threeV : ℕ := 0xb7bb6d2d94684ba9a33dacd66c02a797257c75aa8106fdf277a992b60fcf97ee3f7e62e187079bfe3bfbdf7aef6b9d7a7affaf54fd33a6c9003c7351ad19c164b5624568d10962a94a15080f883668cb030bd74a9878e92384484219223bc8cedd17171623986e1b96141829508509c0
def threeW : ℕ := 0xc96ed7fb3fbec0f9af577d3dbaaef7a33f4cdcf92dcbebc82f004019df1e36e8bb7652bb8f151c3427f1b982fcebd366708962bd5ad529cb30203ca0d2641648f9e94784c92c46edd1172407ab2f0e13182c17bf2a2c522128503670a949f5078eb56e9d31c4a6cd34643868518101b3
def threeS : ℕ := 0x100000001177f7fff017f7fff

end EfCutReplay
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

open EfCycleGap EfCutReplay in
theorem ef1_four_cut_bounds_gap :
    (∃ u v w s : ℕ, strictRank u ∧ strictRank v ∧ strictRank w ∧
      cap false 2 u v w s (axes 1) = true ∧
      (s &&& (1 <<< 96)) = 0 ∧ activeTags u v w (axes 1) = [3,0]) ∧
    (∃ u v w s : ℕ, strictRank u ∧ strictRank v ∧ strictRank w ∧
      cap true 2 u v w s (axes 2) = true ∧ activeTags u v w (axes 2) = [0,3]) ∧
    (∃ u v w s : ℕ, strictRank u ∧ strictRank v ∧ strictRank w ∧
      cap true 3 u v w s threeAxes = true ∧ lows u v w = s ∧
      (s &&& 0x1000000010000000100000001) = 0x1000000010000000100000001 ∧
      data u v w = [0,0,0,0,0,3,0,0,0,3].map (fun m => (m,true)) ∧
      demand u v w (EfStarEx.put start (4,3)) [(1,2),(2,3),(8,2),(16,3)] = (5,true) ∧
      (rank u 64 < rank u 0 ∧ rank u 64 < rank u 32)) := by
  refine ⟨⟨highU,highV,highW,highS,⟨0x568d4aa89aa5c393065649b16648c53a1219f1e32e4cb30274a037e3db8448b1e833ee18283071d006a206175a809a742d480b601119b2affffbefcf7ebcf8efdbaf4e7cb8f0bf7aedcb76acd8af5aad4a74a8d07ef9ebc76e9cb86ed9ab466c98b03e78e9c3668c982e58a942648890,?_⟩,⟨0x8b3962841050e7469550e801a429cbb02051a8b244053312d490a488123050fdd9b001d1af6e99f1e5af4e030efd58e6ca8d0d72b4c2c383fffbefcf7ebcf8efdbaf4e7cb8f0bf7aedcb76acd8af5aad4a74a8d07ef9ebc76e9cb86ed9ab466c98b03e78e9c3668c982e58a942648890,?_⟩,⟨0x530e3c58c8d62895220cd92b52ae548a06e9c390cc898e5ea149210cdf86780cba44a0cdac404040c286c0046e4d1b7667c4bd5a74c3c587fffbefcf7ebcf8efdbaf4e7cb8f0bf7aedcb76acd8af5aad4a74a8d07ef9ebc76e9cb86ed9ab466c98b03e78e9c3668c982e58a942648890,?_⟩,?_,?_,?_⟩,⟨coveredU,coveredV,coveredW,coveredS,⟨0x84825c7d59f3215b137c0c40c48cca9d522c22a56359054ed041f02b1f212261b93723921668b5131784d0963085c0036c9d174c3033f58efffbefcf7ebcf8efdbaf4e7cb8f0bf7aedcb76acd8af5aad4a74a8d07ef9ebc76e9cb86ed9ab466c98b03e78e9c3668c982e58a942648890,?_⟩,⟨0x57163ae9125029969544add36223853e187dbbd60e8d997c0188a62d4f9c2a6d3aa08f0428360122c1e4499716154875ecc7a02089c0008dfffbefcf7ebcf8efdbaf4e7cb8f0bf7aedcb76acd8af5aad4a74a8d07ef9ebc76e9cb86ed9ab466c98b03e78e9c3668c982e58a942648890,?_⟩,⟨0xd8927a1d6b752bdd1a2c281be4cb869e2665e804c18f9e40ac6966ac0f3a5231e37405528b10c5421726c3a40840db4100513320eca2c1e0fffbefcf7ebcf8efdbaf4e7cb8f0bf7aedcb76acd8af5aad4a74a8d07ef9ebc76e9cb86ed9ab466c98b03e78e9c3668c982e58a942648890,?_⟩,?_,?_⟩,⟨threeU,threeV,threeW,threeS,⟨0x8e8007f48890fefbee3458701baf71d3971d9ab4c48507e7af39316168c98ac54a430506992a3bd76dbfb96acd8a122fbc74e7c0708080d79e4041e3a6ca122230509ce70d19e1a1828ad569ce9b2ea52a3325492e3cc66cb8fb75e7bb6eb4e7f0162a4c70d17df7b66acd72d56f9ebb,?_⟩,⟨0x8f72d59a122a52a332549bd76dd79ffbefb8d161f6ebcf76dd762b55a73a6cbffd3971d9ab4f7dff3d79890a09ff0820162a4c70d1661c00cd97194244460a1381e3a72dd7a44485b3566b96abc98b0b464c562a5278e9b4e992a320202020270d197cf5d971e1d828be18283cfc343f,?_⟩,⟨0xf9ebcf7df9b2e3e9cb8ecd5a6848bf72d59edd79eedbaf3ffad569ce9b2ebcffdf7dc68b0e2428362a52a33254980f1d39bd76dc74c951f840d9ab35cb55971e60808001d22243c34305058a931c345b75e70d19284888c142703f4ee0fb464c562a52182833c74dbe7aec2020393161,?_⟩,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals decide +kernel
