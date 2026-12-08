import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.RecamanShallowSourceDeadAtCut
import AFTD.Kb.Tcs.RecamanPendingShallowSourcesSeparated
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanShallowChargeIsLatestWitness
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.NatSegment

/-!
# recaman_shallow_tagged_factor_exclusions

Topic: combinatorics   Node: 13b60b5c320b

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§3, 5, 7 and 9.

In every interval tagged with paid and unreserved descents, a finite list of shallow-source obstruction patterns is absent.
-/

namespace ShallowTag
structure Rule where
  word : String
  peak : ℕ
  deriving Inhabited

structure Row where
  word : String
  value : ℤ
  paid : ℕ
  up : ℕ
  unpaid : ℕ
  deriving Inhabited
def rules : Array Rule := #[
  ⟨"P+P",0⟩,
  ⟨"P--",0⟩,
  ⟨"P++-",3⟩,
  ⟨"P+-+P",0⟩,
  ⟨"P+---",0⟩,
  ⟨"P-+--",0⟩,
  ⟨"P+-+++-",6⟩,
  ⟨"P+-++-P",5⟩,
  ⟨"P+-+---",0⟩,
  ⟨"P+--+--",0⟩,
  ⟨"P-++---",0⟩,
  ⟨"P-+-+--",0⟩,
  ⟨"P+-++-+-",5⟩,
  ⟨"P+-++---",5⟩,
  ⟨"P-+++++-",7⟩,
  ⟨"P-++++--",6⟩,
  ⟨"P-+++---",5⟩,
  ⟨"P+-++--+P",5⟩,
  ⟨"P+-+-+++-",8⟩,
  ⟨"P+-+-++-P",7⟩,
  ⟨"P+-+--+--",0⟩,
  ⟨"P+--+-+--",0⟩,
  ⟨"P-+++-+++",9⟩,
  ⟨"P-+++-++-",8⟩,
  ⟨"P-+++-+-P",5⟩,
  ⟨"P-+-+-+--",0⟩,
  ⟨"P-+++--+--",5⟩,
  ⟨"P-++-++++-",9⟩,
  ⟨"P-+-+++---",7⟩,
  ⟨"P+-++--++-P",5⟩,
  ⟨"P+-+-++-+-P",7⟩,
  ⟨"P-+++-+-+++",11⟩,
  ⟨"P-+++-+-++-",10⟩,
  ⟨"P-+++-+-+-P",5⟩,
  ⟨"P-+-+-+-+--",0⟩,
  ⟨"P+-++--++-+-",5⟩,
  ⟨"P+-+-+-++++-",11⟩,
  ⟨"P+-+-+-+++--",10⟩,
  ⟨"P+--+++-+++-",11⟩,
  ⟨"P-+++-+-+-+-",5⟩,
  ⟨"P-+++--+++++",12⟩,
  ⟨"P-+++--++++-",11⟩,
  ⟨"P-+++--+++--",10⟩,
  ⟨"P-+-+++-+++-",11⟩,
  ⟨"P+-++--++--+P",5⟩,
  ⟨"P+-+-++--++-P",7⟩,
  ⟨"P-+++-+--++-P",5⟩,
  ⟨"P-+++--++-+++",13⟩,
  ⟨"P-+++--++-+-P",5⟩,
  ⟨"P-+-++++--+++",13⟩,
  ⟨"P-+-++-++++-+",11⟩,
  ⟨"P-+-++-++++--",11⟩,
  ⟨"P-+-++-+++---",10⟩,
  ⟨"P-+-+-+-+-+--",0⟩,
  ⟨"P+--+++--++++-",13⟩,
  ⟨"P+-++--++--++-P",5⟩,
  ⟨"P+-+-++--++-+-P",7⟩,
  ⟨"P+--+-+++-+++--",13⟩,
  ⟨"P-+++-+--++-+++",15⟩,
  ⟨"P-+++-+--++-+-P",5⟩,
  ⟨"P-+-+++--++++-+",13⟩,
  ⟨"P+-++--++--++-+-",5⟩,
  ⟨"P+-++--+-+-+++--",14⟩,
  ⟨"P+-+-+-+-++-+++-",15⟩,
  ⟨"P+--+++-+--+++--",14⟩,
  ⟨"P+--+++--+++--+-",12⟩,
  ⟨"P+--+-++++--++++",16⟩,
  ⟨"P+--+-++++--+++-",15⟩,
  ⟨"P-+++-+--+-+++--",14⟩,
  ⟨"P-+++--++--++++-",15⟩,
  ⟨"P-+++--++--+++--",14⟩,
  ⟨"P-+++--+-++-+++-",15⟩,
  ⟨"P-+-++-+++--++++",16⟩,
  ⟨"P-+-++-+++--+++-",15⟩,
  ⟨"P-+-++-+++--++--",10⟩,
  ⟨"P+-++--++--++--+P",5⟩,
  ⟨"P+-+-++--++--++-P",7⟩,
  ⟨"P-+++-+--++--++-P",5⟩,
  ⟨"P-+-+++--+++--+++",17⟩,
  ⟨"P-+-+++--+++--++-",12⟩,
  ⟨"P-+-++-+++--+-++-",10⟩,
  ⟨"P+--+++--++--++++-",17⟩,
  ⟨"P+--+++--+-++-+++-",17⟩,
  ⟨"P-+++--+-+-++-+++-",17⟩,
  ⟨"P-++--++-+++--++++",18⟩,
  ⟨"P-++--++-+++--+++-",17⟩,
  ⟨"P+-++--++--++--++-P",5⟩,
  ⟨"P-+++--+-+-+++--+++",19⟩,
  ⟨"P-+-+++-+--+++--+++",19⟩,
  ⟨"P-+-+++--+++--+-+++",19⟩,
  ⟨"P-+-+++--+++--+-++-",12⟩,
  ⟨"P-+-+++--++--++++-+",17⟩,
  ⟨"P-+-+++--+-++-+++-+",17⟩,
  ⟨"P+--+++--++--+++--+-",16⟩,
  ⟨"P-+++--++--++--++++-",19⟩,
  ⟨"P-+++--++--++--+++--",18⟩,
  ⟨"P-+++--++--+-++-+++-",19⟩,
  ⟨"P-+++--+-++--++-+++-",19⟩,
  ⟨"P-+++--+-+-+-+++-+++",20⟩,
  ⟨"P-+++--+-+-+-+++-+--",16⟩,
  ⟨"P-++--+++--+++-+--+-",14⟩,
  ⟨"P-+-++--++-+++--++++",20⟩,
  ⟨"P+--+-+++-+--+++--+++",21⟩,
  ⟨"P-+-+++--++--+++--++-",16⟩,
  ⟨"P-+-++--++-+++--+++--",19⟩,
  ⟨"P-+++--+-+-++--++-+++-",21⟩,
  ⟨"P-+-+++--++--+++--+-+++",23⟩,
  ⟨"P-+-+++--++--+++--+-++-",16⟩,
  ⟨"P-++++++",8⟩,
  ⟨"P-++--++++-+++",14⟩,
  ⟨"P-+++--+-+++-+-",12⟩,
  ⟨"P-+++--+-+++--+-",12⟩,
  ⟨"P+-+-++--+-+++--",14⟩,
  ⟨"P-+-++-+++++",12⟩,
  ⟨"P-+-+++-+--+++--++-",14⟩,
  ⟨"P+-++--++--++--++-+-",5⟩,
  ⟨"P+-++--+-++-P",5⟩,
  ⟨"P-++-+++-+-",8⟩,
  ⟨"P+-++--++--++--++--++-P",5⟩,
  ⟨"P+-+-++++",9⟩,
  ⟨"P-++-+++-++",11⟩,
  ⟨"P-+-++++---",8⟩,
  ⟨"P-+++--+-+++-++",15⟩
]

def rows : Array Row := #[
  ⟨"",0,1,0,0⟩,
  ⟨"P",7,2,3,4⟩,
  ⟨"PP",14,485,5,485⟩,
  ⟨"P+",6,484,6,7⟩,
  ⟨"PU",6,485,8,485⟩,
  ⟨"PP+",11,484,9,10⟩,
  ⟨"P++",3,486,0,0⟩,
  ⟨"P+U",3,11,0,0⟩,
  ⟨"PU+",3,12,0,0⟩,
  ⟨"PP++",8,486,13,486⟩,
  ⟨"PP+U",10,489,170,489⟩,
  ⟨"P+UP",10,488,50,488⟩,
  ⟨"PU+P",13,489,38,489⟩,
  ⟨"PP+++",5,15,16,17⟩,
  ⟨"P+U+",5,487,18,19⟩,
  ⟨"PP+++P",12,20,21,22⟩,
  ⟨"PP++++",2,23,0,0⟩,
  ⟨"PP+++U",4,24,51,191⟩,
  ⟨"P+U++",2,25,0,0⟩,
  ⟨"P+U+U",2,26,0,0⟩,
  ⟨"PP+++PP",20,485,27,485⟩,
  ⟨"PP+++P+",15,484,28,29⟩,
  ⟨"PP+++PU",9,485,30,485⟩,
  ⟨"PP++++P",9,499,3,499⟩,
  ⟨"PP+++UP",11,500,232,500⟩,
  ⟨"P+U++P",9,491,3,4⟩,
  ⟨"P+U+UP",9,492,3,492⟩,
  ⟨"PP+++PP+",17,484,31,32⟩,
  ⟨"PP+++P++",13,486,506,486⟩,
  ⟨"PP+++P+U",12,508,81,82⟩,
  ⟨"PP+++PU+",6,12,34,35⟩,
  ⟨"PP+++PP++",14,486,36,486⟩,
  ⟨"PP+++PP+U",14,489,37,489⟩,
  ⟨"P+UU",4,488,441,488⟩,
  ⟨"PP+++PU++",4,39,129,130⟩,
  ⟨"PU+U",5,489,131,489⟩,
  ⟨"PP+++PP+++",11,40,41,42⟩,
  ⟨"PP+++PP+U+",11,487,43,261⟩,
  ⟨"PU+P+",10,484,45,46⟩,
  ⟨"PP+++PU++P",11,47,48,49⟩,
  ⟨"PP+++PP+++P",18,526,21,526⟩,
  ⟨"PP+++PP++++",9,525,524,525⟩,
  ⟨"PP+++PP+++U",8,526,51,526⟩,
  ⟨"PP+++PP+U++",8,52,53,54⟩,
  ⟨"PP+U+U",7,495,55,495⟩,
  ⟨"PU+P++",7,486,56,486⟩,
  ⟨"PU+P+U",7,495,14,495⟩,
  ⟨"PP+++PU++PP",18,485,57,485⟩,
  ⟨"PP+++PU++P+",8,484,58,59⟩,
  ⟨"PP+++PU++PU",8,485,60,485⟩,
  ⟨"P+UP+",7,484,61,62⟩,
  ⟨"PP+++U+",5,63,64,65⟩,
  ⟨"PP+++PP+U++P",15,491,66,67⟩,
  ⟨"PP+U+++",5,490,68,490⟩,
  ⟨"P+U++U",5,491,69,70⟩,
  ⟨"PP+U+U+",4,71,72,73⟩,
  ⟨"PU+P+++",4,74,75,76⟩,
  ⟨"PP+++PU++PP+",15,484,77,78⟩,
  ⟨"PP+++PU++P++",5,486,531,486⟩,
  ⟨"PP+++PU++P+U",5,532,14,33⟩,
  ⟨"PP+++PU++PU+",5,12,79,35⟩,
  ⟨"P+UP++",4,486,80,486⟩,
  ⟨"P+UP+U",6,493,14,493⟩,
  ⟨"PP+++U+P",12,508,83,84⟩,
  ⟨"PP+++U++",3,507,0,0⟩,
  ⟨"PP+++U+U",3,508,0,0⟩,
  ⟨"PP+++PP+U++P+",12,484,85,496⟩,
  ⟨"PP+++PP+U++PU",12,485,86,485⟩,
  ⟨"PP+U++++",2,87,0,0⟩,
  ⟨"P+U++U+",2,496,0,0⟩,
  ⟨"P+U++UU",2,497,0,0⟩,
  ⟨"PP+U+U+P",11,509,88,509⟩,
  ⟨"P+U+U++",1,89,0,0⟩,
  ⟨"PP+U+U+U",5,509,322,509⟩,
  ⟨"PU+P+++P",11,90,91,92⟩,
  ⟨"PU+P++++",1,93,0,0⟩,
  ⟨"PU+P+++U",1,94,0,0⟩,
  ⟨"PP+++PU++PP++",12,486,95,486⟩,
  ⟨"PP+++PU++PP+U",12,489,96,489⟩,
  ⟨"PP+++PU++PU++",2,97,0,0⟩,
  ⟨"P+UP+++",1,98,0,0⟩,
  ⟨"PP+++P+U+",10,487,99,100⟩,
  ⟨"PP+++P+UU",9,488,101,488⟩,
  ⟨"PP+++U+P+",10,484,102,103⟩,
  ⟨"PP+++U+PU",9,485,104,485⟩,
  ⟨"PP+++PP+U++P++",9,486,105,486⟩,
  ⟨"PP+++PP+U++PU+",9,501,106,373⟩,
  ⟨"PP+U++++P",9,107,3,4⟩,
  ⟨"PP+U+U+P+",8,484,108,109⟩,
  ⟨"P+U+U++P",8,503,3,4⟩,
  ⟨"PU+P+++PP",18,485,110,485⟩,
  ⟨"PU+P+++P+",8,484,111,112⟩,
  ⟨"PU+P+++PU",8,485,113,485⟩,
  ⟨"PU+P++++P",8,114,3,4⟩,
  ⟨"PU+P+++UP",8,512,3,512⟩,
  ⟨"PP+++PU++PP+++",9,115,116,117⟩,
  ⟨"PP+++PU++PP+U+",9,487,118,44⟩,
  ⟨"PP+++PU++PU++P",9,119,3,4⟩,
  ⟨"P+UP+++P",8,120,3,4⟩,
  ⟨"PP+++P+U++",7,516,515,516⟩,
  ⟨"PP+++P+U+U",7,517,121,122⟩,
  ⟨"PP+++P+UU+",6,123,124,125⟩,
  ⟨"PP+++U+P++",7,486,515,486⟩,
  ⟨"PP+++U+P+U",7,517,14,33⟩,
  ⟨"PP+++U+PU+",6,12,126,35⟩,
  ⟨"PP+++PP+U++P+++",6,555,127,555⟩,
  ⟨"PP+++PP+U++PU++",6,128,129,391⟩,
  ⟨"PP+U++++PP",16,485,132,485⟩,
  ⟨"P+U+U+P++",5,486,133,486⟩,
  ⟨"PP+U+U+P+U",9,518,360,518⟩,
  ⟨"PU+P+++PP+",15,484,134,135⟩,
  ⟨"PU+P+++P++",5,486,136,486⟩,
  ⟨"PU+P+++P+U",5,137,14,33⟩,
  ⟨"PU+P+++PU+",5,12,138,35⟩,
  ⟨"PU+P++++PP",15,485,139,485⟩,
  ⟨"PP+++PU++PP+++P",16,554,21,554⟩,
  ⟨"PP+++PU++PP++++",6,553,140,553⟩,
  ⟨"PP+++PU++PP+++U",6,554,51,554⟩,
  ⟨"PP+++PU++PP+U++",6,141,142,54⟩,
  ⟨"PP+++PU++PU++PP",16,485,143,485⟩,
  ⟨"P+UP+++PP",15,485,144,485⟩,
  ⟨"PP+++P+U+U+",4,523,72,523⟩,
  ⟨"P+U+UU",4,492,438,492⟩,
  ⟨"PP+++P+UU+P",13,493,145,493⟩,
  ⟨"PP+++P+UU++",4,146,439,440⟩,
  ⟨"P+UU+U",3,493,0,0⟩,
  ⟨"PP+++U+PU++",4,147,129,130⟩,
  ⟨"PP+U++P++++",3,148,0,0⟩,
  ⟨"PP+++PP+U++PU++P",13,513,149,150⟩,
  ⟨"PU+++",3,151,0,0⟩,
  ⟨"PU++U",2,152,0,0⟩,
  ⟨"PU+U+",2,153,0,0⟩,
  ⟨"PP+U++++PP+",13,484,154,10⟩,
  ⟨"P+U+U+P+++",2,155,0,0⟩,
  ⟨"PU+P+++PP++",12,486,156,486⟩,
  ⟨"PU+P+++PP+U",12,489,157,489⟩,
  ⟨"PU+P+++P+++",2,527,0,0⟩,
  ⟨"PU+P+++P+UP",12,488,158,488⟩,
  ⟨"PU+P+++PU++",2,159,0,0⟩,
  ⟨"PU+P++++PP+",12,484,160,10⟩,
  ⟨"PP+++++",3,498,0,0⟩,
  ⟨"PP+++PU++PP+U++P",13,491,161,162⟩,
  ⟨"P+U+++",3,490,0,0⟩,
  ⟨"PP+++PU++PU++PP+",13,484,163,10⟩,
  ⟨"P+UP+++PP+",12,484,164,10⟩,
  ⟨"PP+++P+UU+P+",10,484,165,166⟩,
  ⟨"PP+++P+UU++P",11,530,412,413⟩,
  ⟨"PP+++U+PU++P",11,530,414,415⟩,
  ⟨"PP+U++P++++P",10,535,534,535⟩,
  ⟨"PP+++PP+U++PU++P+",10,484,167,519⟩,
  ⟨"P+U++PU++PU",10,485,168,485⟩,
  ⟨"PU+++P",10,169,416,417⟩,
  ⟨"PU++UP",9,494,3,494⟩,
  ⟨"PU+U+P",9,495,3,495⟩,
  ⟨"PP+U++++PP++",10,486,533,486⟩,
  ⟨"P+U+U+P+++P",9,521,3,521⟩,
  ⟨"PU+P+++PP+++",9,171,172,173⟩,
  ⟨"PU+P+++PP+U+",9,487,174,44⟩,
  ⟨"PU+P+++P+UP+",9,484,175,62⟩,
  ⟨"PU+P+++PU++P",9,176,3,4⟩,
  ⟨"PU+P++++PP++",9,486,533,486⟩,
  ⟨"PP+++PU++PP+U++P+",10,484,177,496⟩,
  ⟨"PP+U++PU",10,485,178,485⟩,
  ⟨"PP+++PU++PU++PP++",10,486,179,486⟩,
  ⟨"P+UP+++PP++",9,486,180,486⟩,
  ⟨"PP+++P+UU+P++",7,486,181,486⟩,
  ⟨"P+UU+P+U",7,505,14,505⟩,
  ⟨"PP+++PP+U++PU++P++",7,486,182,486⟩,
  ⟨"P+U++PU++PU+",7,528,183,35⟩,
  ⟨"PU+++PP",17,485,184,485⟩,
  ⟨"PP+U+",7,487,185,44⟩,
  ⟨"PU+P+++PP+++P",16,186,21,187⟩,
  ⟨"PU+P+++PP++++",6,188,140,189⟩,
  ⟨"PU+P+++PP+++U",6,190,51,191⟩,
  ⟨"PU+P+++PP+U++",6,192,142,54⟩,
  ⟨"PU+P+++P+UP++",6,486,193,486⟩,
  ⟨"PU+P+++PU++PP",16,485,194,485⟩,
  ⟨"PP+++PU++PP+U++P++",7,486,195,486⟩,
  ⟨"PP+U++PU+",7,501,196,35⟩,
  ⟨"PP+++PU++PU++PP+++",7,197,198,17⟩,
  ⟨"P+UP+++PP+++",6,199,200,17⟩,
  ⟨"PP+++P+UU+P+++",4,201,442,443⟩,
  ⟨"PP+++PP+U++PU++P+++",4,581,446,581⟩,
  ⟨"P+U++PU++PU++",4,202,129,130⟩,
  ⟨"PU+++PP+",14,484,203,447⟩,
  ⟨"PP+U++",4,204,142,54⟩,
  ⟨"PU+P+++PP+++PP",23,485,205,485⟩,
  ⟨"PU+P+++PP+++PU",13,485,206,485⟩,
  ⟨"PU+P+++PP++++P",13,499,544,499⟩,
  ⟨"PP++++U",3,499,0,0⟩,
  ⟨"PU+P+++PP+++UP",13,500,207,500⟩,
  ⟨"PP+++UU",3,500,0,0⟩,
  ⟨"PU+P+++PP+U++P",13,491,208,162⟩,
  ⟨"PU+P+++P+UP+++",3,209,0,0⟩,
  ⟨"PU+P+++PU++PP+",13,484,210,10⟩,
  ⟨"PP+++PU++PP+U++P+++",4,580,127,580⟩,
  ⟨"PP+U++PU++",4,211,129,130⟩,
  ⟨"PP+++PU++PU++PP+++P",14,579,21,579⟩,
  ⟨"PP+++PU++PU++PP++++",4,578,140,578⟩,
  ⟨"P+UP+++PP+++P",13,20,21,212⟩,
  ⟨"P+UP+++PP++++",3,538,0,0⟩,
  ⟨"PP+++P+UU+P+++P",11,552,213,552⟩,
  ⟨"P+U++PU++PU++P",11,539,214,215⟩,
  ⟨"PU+++PP++",11,486,216,486⟩,
  ⟨"PP+U++P",11,491,217,218⟩,
  ⟨"PU+P+++PP+++PP+",20,484,219,220⟩,
  ⟨"PU+P+++PP+++PU+",10,221,222,223⟩,
  ⟨"PU+P+++PP+++UP+",10,484,224,225⟩,
  ⟨"PU+P+++PP+U++P+",10,484,226,496⟩,
  ⟨"PU+P+++P+UP+++P",10,227,228,229⟩,
  ⟨"PU+P+++PU++PP++",10,486,230,486⟩,
  ⟨"PP+U++PU++P",11,513,231,150⟩,
  ⟨"P+UP+++PP+++PU",10,485,233,485⟩,
  ⟨"P+UU+P+++P+",8,484,234,235⟩,
  ⟨"P+U++PU++PU++P+",8,484,236,545⟩,
  ⟨"P+U++PU++PU++PU",8,485,237,485⟩,
  ⟨"PU+++PP+++",8,238,239,462⟩,
  ⟨"PP+U++P+",8,484,240,496⟩,
  ⟨"P+U++PU",8,485,241,485⟩,
  ⟨"PU+P+++PP+++PP++",17,486,562,486⟩,
  ⟨"PU+P+++PP+++PP+U",17,489,242,489⟩,
  ⟨"PU+P+++PP+++PU+P",17,489,243,489⟩,
  ⟨"PU+P+++PP+++PU++",7,563,562,563⟩,
  ⟨"PU+P+++PP+++PU+U",7,489,244,489⟩,
  ⟨"PU+P+++PP+++UP++",7,486,562,486⟩,
  ⟨"PP+++UP+U",7,510,14,510⟩,
  ⟨"PU+P+++PP+U++P++",7,486,245,486⟩,
  ⟨"PU+P+++P+UP+++PP",17,485,246,485⟩,
  ⟨"P+UP+++P+",7,484,247,248⟩,
  ⟨"P+UP+++PU",7,485,249,485⟩,
  ⟨"PU+P+++PU++PP+++",7,250,251,17⟩,
  ⟨"PP+U++PU++P+",8,484,252,519⟩,
  ⟨"PP+++UP+",8,484,253,225⟩,
  ⟨"P+UP+++PP+++PU+",7,549,34,549⟩,
  ⟨"P+UU+P+++P++",5,486,254,486⟩,
  ⟨"P+UU+P+++P+U",5,255,14,33⟩,
  ⟨"PU++PU++P++",5,486,256,486⟩,
  ⟨"P+U++PU++PU++PU+",5,559,257,35⟩,
  ⟨"PU+++PP+++P",15,526,21,526⟩,
  ⟨"PU+++PP++++",5,525,524,525⟩,
  ⟨"PP+U++P++",5,486,258,486⟩,
  ⟨"P+U++PU+",5,501,259,35⟩,
  ⟨"PU+P+++PP+++PP+U+",14,487,260,261⟩,
  ⟨"PU+P+++PP+++PU+P+",14,484,262,263⟩,
  ⟨"PU+P+++PP+++PU+U+",4,264,265,266⟩,
  ⟨"PU+P+++PP+U++P+++",4,267,127,268⟩,
  ⟨"PU+P+++P+UP+++PP+",14,484,269,270⟩,
  ⟨"P+UP+++P++",4,486,271,486⟩,
  ⟨"P+UP+++P+U",4,272,14,33⟩,
  ⟨"P+UP+++PU+",4,12,273,35⟩,
  ⟨"PU+P+++PU++PP+++P",14,274,21,275⟩,
  ⟨"PU+P+++PU++PP++++",4,276,140,189⟩,
  ⟨"PP+U++PU++P++",5,486,277,486⟩,
  ⟨"PP+++UP++",5,486,278,486⟩,
  ⟨"P+UU+P+++P+++",2,279,0,0⟩,
  ⟨"P+UU+P+++P+UP",12,488,280,488⟩,
  ⟨"PU++PU++P+++",2,281,0,0⟩,
  ⟨"P+U++PU++PU++PU++",2,282,0,0⟩,
  ⟨"PP+U++P+++",2,283,0,0⟩,
  ⟨"P+U++PU++",2,284,0,0⟩,
  ⟨"PU+P+++PP+++PP+U++",11,574,573,574⟩,
  ⟨"PP+++PP+U+U",11,495,285,495⟩,
  ⟨"PU+P+++PP+++PU+P++",11,486,573,486⟩,
  ⟨"PP+++PU+P+U",11,495,286,495⟩,
  ⟨"PP+++PU+U+P",11,495,287,495⟩,
  ⟨"PU+P+++PP+++PU+U++",1,574,0,0⟩,
  ⟨"PU+U+U",1,495,0,0⟩,
  ⟨"PU+P+++PP+U++P+++P",11,288,576,289⟩,
  ⟨"PP+U++P+++U",1,290,0,0⟩,
  ⟨"PU+P+++P+UP+++PP++",11,486,572,486⟩,
  ⟨"P+UP+++PP+U",11,489,291,489⟩,
  ⟨"P+UP+++P+++",1,522,0,0⟩,
  ⟨"P+UP+++P+UP",11,488,292,488⟩,
  ⟨"P+UP+++PU++",1,293,0,0⟩,
  ⟨"PU+P+++PU++PP+++PP",21,485,294,485⟩,
  ⟨"PU+P+++PU++PP+++PU",11,485,295,485⟩,
  ⟨"PU+P+++PU++PP++++P",11,499,575,499⟩,
  ⟨"PP+U++PU++P+++",2,296,0,0⟩,
  ⟨"PP+++UP+++",2,297,0,0⟩,
  ⟨"P+UU+P+++P+++P",9,541,3,541⟩,
  ⟨"P+UU+P+++P+UP+",9,484,298,62⟩,
  ⟨"PU++PU++P+++P",9,299,3,4⟩,
  ⟨"P+U++PU++PU++PU++P",9,570,3,4⟩,
  ⟨"PP+U++P+++P",9,288,3,4⟩,
  ⟨"P+U++PU++P",9,513,3,4⟩,
  ⟨"PP+++PP+U+U+",8,300,301,73⟩,
  ⟨"PP+++PU+P+U+",8,487,302,303⟩,
  ⟨"PP+++PU+U+P+",8,484,304,305⟩,
  ⟨"PP+U++P+++PP",18,485,306,485⟩,
  ⟨"PP+U++P+++PU",8,485,307,485⟩,
  ⟨"PP+U++P+++UP",8,536,3,536⟩,
  ⟨"P+UP+++PP+U+",8,487,308,44⟩,
  ⟨"P+UP+++P+UP+",8,484,309,62⟩,
  ⟨"P+UP+++PU++P",8,310,3,4⟩,
  ⟨"PU+P+++PU++PP+++PP+",18,484,311,312⟩,
  ⟨"PU+P+++PU++PP+++PU+",8,313,314,35⟩,
  ⟨"PP+U++PU++P+++P",9,315,3,4⟩,
  ⟨"PP+++UP+++P",9,526,3,526⟩,
  ⟨"P+UU+P+++P+UP++",6,486,316,486⟩,
  ⟨"PU++PU++P+++PP",16,485,317,485⟩,
  ⟨"PP+++PP+U+U+P",15,509,318,509⟩,
  ⟨"PP+++PP+U+U++",5,319,320,321⟩,
  ⟨"PP+++PU+P+U++",5,323,142,54⟩,
  ⟨"PU+P+U+U",5,509,324,509⟩,
  ⟨"PP+++PU+U+P++",5,486,325,486⟩,
  ⟨"PU+U+P+U",5,509,14,509⟩,
  ⟨"PP+U++P+++PP+",15,484,326,327⟩,
  ⟨"PP+U++P+++PU+",5,12,328,35⟩,
  ⟨"P+UP+++PP+U++",5,329,142,54⟩,
  ⟨"P+UP+++P+UP++",5,486,330,486⟩,
  ⟨"P+UP+++PU++PP",15,485,331,485⟩,
  ⟨"PU++PP+++PP++",15,486,332,486⟩,
  ⟨"PU+P+++PU++PP+++PP+U",15,489,333,489⟩,
  ⟨"PU+P+++PU++PP+++PU+P",15,489,334,489⟩,
  ⟨"PU+P+++PU++PP+++PU++",5,587,129,587⟩,
  ⟨"PP+U++PU++P+++PP",16,485,335,485⟩,
  ⟨"P+UU+P+++P+UP+++",3,336,0,0⟩,
  ⟨"PU++PU++P+++PP+",13,484,337,10⟩,
  ⟨"PP+++PP+U+U+P+",12,484,338,109⟩,
  ⟨"PP+++PP+U+U++P",12,503,339,340⟩,
  ⟨"P+U+U+++",2,502,0,0⟩,
  ⟨"P+U+U++U",2,503,0,0⟩,
  ⟨"PP+U+U+U+",2,341,0,0⟩,
  ⟨"PP+++PU+P+U++P",12,491,342,343⟩,
  ⟨"PU+P+U+U+",2,344,0,0⟩,
  ⟨"PP+++PU+U+P+++",2,345,0,0⟩,
  ⟨"PP+U++P+++PP++",12,486,346,486⟩,
  ⟨"PP+U++P+++PP+U",12,489,347,489⟩,
  ⟨"PP+U++P+++PU++",2,348,0,0⟩,
  ⟨"P+UP+++PP+U++P",12,491,349,162⟩,
  ⟨"P+UP+++P+UP+++",2,350,0,0⟩,
  ⟨"P+UP+++PU++PP+",12,484,351,10⟩,
  ⟨"PU++PP+++PP+++",12,352,41,353⟩,
  ⟨"PU+P+++PU++PP+++PP+U+",12,487,354,261⟩,
  ⟨"PU+P+++PU++PP+++PU+P+",12,484,355,263⟩,
  ⟨"PP+U++PU++P+++PP+",13,484,356,10⟩,
  ⟨"P+UU+P+++P+UP+++P",10,357,228,229⟩,
  ⟨"PU++PU++P+++PP++",10,486,358,486⟩,
  ⟨"PP+++PP+U+U+P++",9,486,359,486⟩,
  ⟨"PP+++PP+U+U++P+",9,484,361,362⟩,
  ⟨"PP+++PP+U+U++PU",9,485,363,485⟩,
  ⟨"PP+U+U+U+P",9,518,3,518⟩,
  ⟨"PP+++PU+P+U++P+",9,484,364,496⟩,
  ⟨"PP+++PU+P+U++PU",9,485,365,485⟩,
  ⟨"PU+P+U+U+P",9,518,3,518⟩,
  ⟨"PP+++PU+U+P+++P",9,366,3,4⟩,
  ⟨"PP+U++P+++PP+++",9,557,556,557⟩,
  ⟨"PP+U++P+++PP+U+",9,487,367,44⟩,
  ⟨"PP+U++P+++PU++P",9,558,3,558⟩,
  ⟨"P+UP+++PP+U++P+",9,484,368,496⟩,
  ⟨"P+UP+++P+UP+++P",9,548,3,548⟩,
  ⟨"P+UP+++PU++PP++",9,486,369,486⟩,
  ⟨"PU++PP+++PP+++P",19,526,370,526⟩,
  ⟨"PU++PP+++PP+++U",9,526,371,526⟩,
  ⟨"PU+P+++PU++PP+++PP+U++",9,591,590,591⟩,
  ⟨"PU+P+++PU++PP+++PU+P++",9,486,590,486⟩,
  ⟨"PP+U++PU++P+++PP++",10,486,372,486⟩,
  ⟨"P+UU+P+++P+UP+++PP",17,485,374,485⟩,
  ⟨"PU++PU++P+++PP+++",7,569,568,569⟩,
  ⟨"PP+++PP+U+U+P+++",6,375,376,377⟩,
  ⟨"PP+U+U+P+U+",6,487,378,379⟩,
  ⟨"PP+++PP+U+U++P++",6,486,380,486⟩,
  ⟨"P+U+U++P+U",6,514,14,33⟩,
  ⟨"PP+++PP+U+U++PU+",6,12,381,35⟩,
  ⟨"PP+++PU+P+U++P++",6,486,382,486⟩,
  ⟨"PP+++PU+P+U++PU+",6,501,383,35⟩,
  ⟨"PP+++PU+U+P+++PP",16,485,384,485⟩,
  ⟨"PP+U++P+++PP+U++",6,564,142,564⟩,
  ⟨"P+UP+++PP+U++P++",6,486,385,486⟩,
  ⟨"P+UP+++PU++PP+++",6,386,387,17⟩,
  ⟨"PU++PP+++PP+++P+",16,484,28,388⟩,
  ⟨"PU++PP+++PP+++U+",6,389,64,65⟩,
  ⟨"PP+U++PU++P+++PP+++",7,390,585,17⟩,
  ⟨"P+U++PU+U",6,489,392,489⟩,
  ⟨"P+UU+P+++P+UP+++PP+",14,484,393,270⟩,
  ⟨"PP+++PP+U+U+P+++P",13,521,394,521⟩,
  ⟨"P+U+U+P++++",3,520,0,0⟩,
  ⟨"P+U+U+P+++U",3,521,0,0⟩,
  ⟨"P+U+U+P+U++",3,395,0,0⟩,
  ⟨"PP+U+U+P+U+U",3,537,0,0⟩,
  ⟨"PP+++PP+U+U++P+++",3,567,0,0⟩,
  ⟨"PP+++PP+U+U++PU++",3,396,0,0⟩,
  ⟨"PP+++PU+P+U++P+++",3,567,0,0⟩,
  ⟨"PP+++PU+P+U++PU++",3,397,0,0⟩,
  ⟨"PP+++PU+U+P+++PP+",13,484,398,10⟩,
  ⟨"P+UP+++PP+U++P+++",3,566,0,0⟩,
  ⟨"P+UP+++PU++PP+++P",13,20,21,399⟩,
  ⟨"P+UP+++PU++PP++++",3,565,0,0⟩,
  ⟨"PU++PP+++PP+++P+U",13,508,81,400⟩,
  ⟨"PU++PP+++PP+++U+P",13,508,83,401⟩,
  ⟨"PP+U++PU++P+++PP+++P",14,588,21,588⟩,
  ⟨"P+U++PU++U",3,513,0,0⟩,
  ⟨"P+U++PU+U+",3,402,0,0⟩,
  ⟨"P+UU+P+++P+UP+++PP++",11,486,586,486⟩,
  ⟨"PP+++PP+U+U+P+++P+",10,484,403,404⟩,
  ⟨"P+U+U+P+U++P",10,491,405,218⟩,
  ⟨"PP+++PP+U+U++PU++P",10,529,406,407⟩,
  ⟨"PP+++PU+P+U++PU++P",10,513,408,150⟩,
  ⟨"PP+++PU+U+P+++PP++",10,486,571,486⟩,
  ⟨"P+UP+++PU++PP+++PU",10,485,409,485⟩,
  ⟨"PU++PP+++PP+++P+UU",10,488,410,488⟩,
  ⟨"PU++PP+++PP+++U+PU",10,485,411,485⟩,
  ⟨"P+U++PU+U+P",10,495,418,495⟩,
  ⟨"PP+++PP+U+U+P+++P++",7,486,582,486⟩,
  ⟨"PP+++PP+U+U+P+++P+U",7,583,14,583⟩,
  ⟨"P+U+U+P+U++P+",7,484,419,496⟩,
  ⟨"PP+++PP+U+U++PU++P+",7,484,420,421⟩,
  ⟨"P+U+U++PU++PU",7,485,422,485⟩,
  ⟨"PP+++PU+P+U++PU++P+",7,484,423,519⟩,
  ⟨"P+UP+++PU++PP+++PU+",7,577,34,577⟩,
  ⟨"PU++PP+++PP+++P+UU+",7,584,124,584⟩,
  ⟨"PU++PP+++PP+++U+PU+",7,584,126,584⟩,
  ⟨"PP+++P+UU++P+",8,484,424,425⟩,
  ⟨"PP+++P+UU++PU",8,485,426,485⟩,
  ⟨"PP+++U+PU++P+",8,484,427,428⟩,
  ⟨"PP+++U+PU++PU",8,485,429,485⟩,
  ⟨"PU+++P+",7,484,430,431⟩,
  ⟨"PU+++PU",7,485,432,485⟩,
  ⟨"P+U++PU+U+P+",7,484,433,305⟩,
  ⟨"P+U+U+P+U++P++",4,486,434,486⟩,
  ⟨"PP+++PP+U+U++PU++P++",4,486,435,486⟩,
  ⟨"P+U+U++PU++P+U",4,540,14,33⟩,
  ⟨"P+U+U++PU++PU+",4,12,436,35⟩,
  ⟨"PP+++PU+P+U++PU++P++",4,486,437,486⟩,
  ⟨"PP+++P+UU++P++",5,486,542,486⟩,
  ⟨"PP+++P+UU++P+U",5,543,14,33⟩,
  ⟨"PP+++P+UU++PU+",5,12,444,35⟩,
  ⟨"PP+++U+PU++P++",5,486,542,486⟩,
  ⟨"PP+++U+PU++P+U",5,543,14,33⟩,
  ⟨"PP+++U+PU++PU+",5,12,445,35⟩,
  ⟨"PU+++P++",4,486,506,486⟩,
  ⟨"PU+++P+U",4,508,14,33⟩,
  ⟨"PU+++PU+",4,12,448,35⟩,
  ⟨"P+U++PU+U+P++",4,486,449,486⟩,
  ⟨"P+U+U+P+U++P+++",1,547,0,0⟩,
  ⟨"PP+++PP+U+U++PU++P+++",1,589,0,0⟩,
  ⟨"P+U+U++PU++PU++",1,450,0,0⟩,
  ⟨"PP+++PU+P+U++PU++P+++",1,589,0,0⟩,
  ⟨"P+U+UU+",1,451,0,0⟩,
  ⟨"P+UU+++",1,452,0,0⟩,
  ⟨"PP+++P+UU++U",1,530,0,0⟩,
  ⟨"P+UU+",1,453,0,0⟩,
  ⟨"P+UU+P++++",1,454,0,0⟩,
  ⟨"PP+++P+UU+P+++U",1,552,0,0⟩,
  ⟨"PP+++P+UU++PU++",2,455,0,0⟩,
  ⟨"PP+++U+PU++PU++",2,456,0,0⟩,
  ⟨"PU++P++++",1,511,0,0⟩,
  ⟨"PU+++PP+U",11,489,457,489⟩,
  ⟨"PU+++PU++",1,458,0,0⟩,
  ⟨"P+U++PU+U+P+++",1,459,0,0⟩,
  ⟨"P+U+U++PU++PU++P",8,560,3,4⟩,
  ⟨"P+U+UU+P",8,504,3,504⟩,
  ⟨"P+UU+++P",8,460,3,4⟩,
  ⟨"P+UU+P",8,493,3,493⟩,
  ⟨"P+UU+P++++P",8,461,3,4⟩,
  ⟨"PP+++P+UU++PU++P",9,561,3,4⟩,
  ⟨"PP+++U+PU++PU++P",9,561,3,4⟩,
  ⟨"PU+++PP+U+",8,487,463,44⟩,
  ⟨"PU+++PU++P",8,464,3,4⟩,
  ⟨"P+U++PU+U+P+++P",8,546,3,546⟩,
  ⟨"P+UU+++PP",15,485,465,485⟩,
  ⟨"P+UU+P++++PP",15,485,466,485⟩,
  ⟨"PU+++PP+++U",5,526,51,526⟩,
  ⟨"PU+++PP+U++",5,467,142,54⟩,
  ⟨"PU+++PU++PP",15,485,468,485⟩,
  ⟨"P+UU+++PP+",12,484,469,10⟩,
  ⟨"P+UU+P++++PP+",12,484,470,10⟩,
  ⟨"PU+++PP+U++P",12,491,471,162⟩,
  ⟨"PU+++PU++PP+",12,484,472,10⟩,
  ⟨"P+UU+++PP++",9,486,473,486⟩,
  ⟨"P+UU+P++++PP++",9,486,474,486⟩,
  ⟨"PU+++PP+U++P+",9,484,475,496⟩,
  ⟨"PU+++PU++PP++",9,486,476,486⟩,
  ⟨"P+UU+++PP+++",6,477,478,17⟩,
  ⟨"P+UU+P++++PP+++",6,551,550,551⟩,
  ⟨"PU+++PP+U++P++",6,486,479,486⟩,
  ⟨"PU+++PU++PP+++",6,480,481,17⟩,
  ⟨"P+UU+++PP+++P",13,20,21,482⟩,
  ⟨"P+UU+++PP++++",3,538,0,0⟩,
  ⟨"PU+++PP+U++P+++",3,555,0,0⟩,
  ⟨"PU+++PU++PP+++P",13,554,21,554⟩,
  ⟨"PU+++PU++PP++++",3,553,0,0⟩,
  ⟨"P+UU+++PP+++PU",10,485,483,485⟩,
  ⟨"P+UU+++PP+++PU+",7,549,34,549⟩
]

end ShallowTag

namespace ShallowTag

def alphabet : List Char := ['P','+','U']
def gain (c : Char) : ℤ := if c='P' then 7 else -3
def weight (w : List Char) : ℤ := (w.map gain).sum
@[simp] theorem weight_append (p q : List Char) : weight (p++q)=weight p+weight q := by simp [weight]
def letterMatches (r c : Char) : Bool := if r='-' then c=='P' || c=='U' else r==c

def matchesPattern : List Char → List Char → Bool
  | [],[] => true
  | r::p,c::w => letterMatches r c && matchesPattern p w
  | _,_ => false

def ending (x w : List Char) := w.tails.any (fun tail => matchesPattern x tail)
def lookup (i : ℕ) : Row := rows[i]?.getD default
def atRule (i : ℕ) : Rule := rules[i]?.getD default
def transition (a : Row) (c : Char) := if c='P' then a.paid else if c='+' then a.up else a.unpaid

def checkEdge (a : Row) (c : Char) : Bool :=
  let j := transition a c
  let v := a.word.toList++[c]
  if j< rows.size then
    decide ((lookup j).word.toList <:+ v) && decide (a.value+gain c ≤ (lookup j).value)
  else decide (j-rows.size < rules.size) && ending (atRule (j-rows.size)).word.toList v

def checkRow (a : Row) : Bool := decide (a.value≤ 23) && alphabet.all (checkEdge a)

def bits (w : List Char) : List Bool := w.map (fun c => c=='+')

def schema (r : Rule) : Bool :=
  let b := bits r.word.toList
  let z := ShallowFrontier.sigRev b.reverse
  let p := ShallowFrontier.sigRev (b.take r.peak).reverse
  let y := ShallowFrontier.sigRev (b.take (b.length-1)).reverse
  r.word.toList[0]? == some 'P' && ShallowFrontier.noFirstHit b &&
  (if r.word.toList[b.length-1]? == some 'P' then
    decide (1< b.length ∧ y.1=0 ∧ -2≤ y.2 ∧ y.2≤ 2)
   else decide (r.peak≤ b.length ∧
    ((z.1=0 ∧ z.2=0) ∨ z.1+3≤ p.1 ∨ 4≤ p.1 ∨ (2≤ p.1 ∧ 0≤ z.2))))

theorem verified_schema : (List.range rules.size).all (fun i => schema (atRule i))=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 65536 in decide +kernel

def terminalCheck (a : Row) : Bool :=
  decide (a.value≤ 0) || a.word.toList.tails.any (fun x =>
    x[0]? == some 'P' && ShallowFrontier.noFirstHit (bits x))

end ShallowTag

namespace ShallowTag
set_option maxRecDepth 8192

def safe (w : List Char) : Prop := ∀ i : Fin rules.size, ∀ z, z <:+: w → matchesPattern (atRule i.val).word.toList z = false

theorem safe_infix {w x : List Char} (h : safe w) (sub : x <:+: w) : safe x :=
  fun i y e => h i y (e.trans sub)

theorem matches_len {p x : List Char} (h : matchesPattern p x=true) : p.length=x.length := by
  induction p generalizing x with
  | nil => cases x <;> simp_all [matchesPattern]
  | cons c p ih =>
    cases x with
    | nil => simp [matchesPattern] at h
    | cons d x =>
      have h' := (Bool.and_eq_true_iff.mp h).2
      simp [ih h']

theorem matches_bits {p x : List Char} (h : matchesPattern p x=true) : bits p=bits x := by
  induction p generalizing x with
  | nil => cases x <;> simp_all [matchesPattern,bits]
  | cons c p ih =>
    cases x with
    | nil => simp [matchesPattern] at h
    | cons d x =>
      have ⟨ch,rest⟩ := Bool.and_eq_true_iff.mp h
      have same : (c=='+')=(d=='+') := by
        by_cases neg : c='-'
        · simp only [letterMatches,if_pos neg,Bool.or_eq_true,beq_iff_eq] at ch
          rcases ch with rfl|rfl <;> simp [neg]
        · have eq : c=d := by simpa [letterMatches,neg] using ch
          rw [eq]
      change ((c=='+')::bits p)=((d=='+')::bits x)
      rw [same,ih rest]

theorem matches_paid {p x : List Char} (h : matchesPattern p x=true) (i : ℕ) (marked : p[i]?=some 'P') :
    x[i]?=some 'P' := by
  induction p generalizing x i with
  | nil => simp at marked
  | cons b p ih =>
    cases x with
    | nil => simp [matchesPattern] at h
    | cons c x =>
      have ⟨ch,rest⟩ := Bool.and_eq_true_iff.mp h
      cases i with
      | zero =>
        have bp : b='P' := by simpa using marked
        subst b
        have ne : ('P':Char) ≠ '-' := by decide
        have cp : c='P' := (beq_iff_eq.mp (show ('P'==c)=true by
          simpa only [letterMatches,if_neg ne] using ch)).symm
        simp [cp]
      | succ i =>
        apply ih rest i
        simpa using marked

end ShallowTag

namespace ShallowTag
open ShallowFrontier

def paid {N : ℕ} (u : Fin (N+1) → ℤ) (d : Fin N) : Prop :=
  d ∈ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)

noncomputable def tag {N : ℕ} (u : Fin (N+1) → ℤ) (k : ℕ) : Char := by
  classical
  exact if signAt u k then '+' else if ∃ d : Fin N, d.val=k ∧ paid u d then 'P' else 'U'

noncomputable def tags {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) : List Char :=
  (List.range n).map (fun i => tag u (a+i))

@[simp] theorem tags_len {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) : (tags u a n).length=n := by simp [tags]

theorem tag_bits {N : ℕ} (u : Fin (N+1) → ℤ) (k : ℕ) : (tag u k=='+')=signAt u k := by
  classical
  unfold tag
  split <;> simp_all <;> split <;> decide

theorem tags_bits {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) : bits (tags u a n)=segment u a n := by
  simp [bits,tags,ShallowFrontier.segment,List.map_map,Function.comp_def,tag_bits]

theorem tags_add {N : ℕ} (u : Fin (N+1) → ℤ) (a n m : ℕ) :
    tags u a (n+m)=tags u a n ++ tags u (a+n) m := by
  simp [tags,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem tags_alpha {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) (c : Char) (hc : c∈tags u a n) :
    c ∈ alphabet := by
  classical
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  unfold tag
  split <;> first | decide | split <;> decide

theorem tagged_paid {N : ℕ} (u : Fin (N+1) → ℤ) (a n i : ℕ) (e : (tags u a n)[i]?=some 'P') :
    ∃ d : Fin N, d.val=a+i ∧ paid u d := by
  classical
  have lt : i< n := by
    by_contra! le
    rw [List.getElem?_eq_none (by simpa using le)] at e
    contradiction
  have v : tag u (a+i)='P' := by
    simpa [tags,List.getElem?_eq_getElem (by simpa using lt : i< (tags u a n).length),lt] using e
  unfold tag at v
  split at v
  · contradiction
  · split at v <;> simp_all

theorem tag_infix {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) (x : List Char) (h : x <:+: tags u a n) :
    ∃ k, k+x.length≤ n ∧ tags u (a+k) x.length=x := by
  obtain ⟨l,r,e⟩ := h
  have len := congrArg List.length e
  simp only [List.length_append,tags_len] at len
  have nn : l.length+(x.length+r.length)=n := by omega
  have eq := tags_add u a l.length (x.length+r.length)
  rw [nn,←e,tags_add u (a+l.length) x.length r.length] at eq
  simp only [List.append_assoc] at eq
  have rest := congrArg (List.drop l.length) eq
  simp only [List.drop_left,List.drop_left' (tags_len u a l.length)] at rest
  have cut := congrArg (List.take x.length) rest
  simp only [List.take_left,List.take_left' (tags_len u (a+l.length) x.length)] at cut
  exact ⟨l.length,by omega,cut.symm⟩

theorem single_peak_loss {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d : Fin N) (c z : Fin (N+1)) (dc : d.castSucc< c) (dz : d.castSucc≤ z) (zc : z≤ c)
    (nh : ∀ t : Fin N, t.castSucc< c → t∈finite_walk_witnessed_up_steps u → ¬finite_walk_witness u d.castSucc t)
    (bar : (u c=u d.castSucc ∧ recaman_level_area u (u d.castSucc) c=recaman_level_area u (u d.castSucc) d.castSucc) ∨
      u c+3≤ u z ∨ u d.castSucc+4≤ u z ∨
      (u d.castSucc+2≤ u z ∧ recaman_level_area u (u d.castSucc) d.castSucc≤ recaman_level_area u (u d.castSucc) c)) :
    ¬paid u d := by
  classical
  rcases bar with dup|drop|far|⟨peak,area⟩
  · exact recaman_shallow_source_dead_at_cut u hu d c dc nh (Or.inr (Or.inl dup))
  all_goals
    intro bad
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp bad
    have g := recaman_shallow_charge_is_latest_witness u hu t ht
    dsimp only at g
    rw [e] at g
    have ct : c≤ t.castSucc := le_of_not_gt (fun lt => nh t lt (Finset.mem_filter.mp ht).1 g.1)
  · have := g.2.2 z c dz zc ct
    omega
  · have := g.2.2 z t.castSucc dz (zc.trans ct) le_rfl
    have := g.1.2.1
    omega
  · let r := u d.castSucc
    have nn : 0≤∑ j ∈ Finset.Ico c t.castSucc, (u j-r) := by
      apply Finset.sum_nonneg
      intro j hj
      have := g.2.2 z j dz (zc.trans (Finset.mem_Ico.mp hj).1) (Finset.mem_Ico.mp hj).2.le
      dsimp [r]; omega
    have a := recaman_level_area_difference u r ct
    have b := recaman_level_area_difference u r g.1.1.le
    rw [g.1.2.2] at b
    change recaman_level_area u r d.castSucc≤ recaman_level_area u r c at area
    omega

theorem pair_peak_loss {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d e : Fin N) (de : d< e) (same : u e.castSucc=u d.castSucc)
    (small : -2≤recaman_level_area u (u d.castSucc) e.castSucc-recaman_level_area u (u d.castSucc) d.castSucc ∧
             recaman_level_area u (u d.castSucc) e.castSucc-recaman_level_area u (u d.castSucc) d.castSucc≤2)
    (nh : ∀ a : Fin N, a.castSucc< e.castSucc → a∈finite_walk_witnessed_up_steps u → ¬finite_walk_witness u d.castSucc a) :
    ¬ (paid u d ∧ paid u e) := by
  classical
  rintro ⟨hd,he⟩
  obtain ⟨a,ha,ad⟩ := Finset.mem_image.mp hd
  obtain ⟨b,hb,be⟩ := Finset.mem_image.mp he
  have ga := recaman_shallow_charge_is_latest_witness u hu a ha
  have gb := recaman_shallow_charge_is_latest_witness u hu b hb
  dsimp only at ga gb small
  rw [ad] at ga
  rw [be] at gb
  have ep : e.castSucc≤ a.castSucc := le_of_not_gt (fun lt => nh a lt (Finset.mem_filter.mp ha).1 ga.1)
  rcases lt_trichotomy a b with ab|eq|ba
  · have h := recaman_pending_shallow_sources_separated u hu a b ha hb ab
      (by rw [ad,be,same]) (by simpa only [be] using ep)
    dsimp only at h
    rw [ad,be] at h
    omega
  · exact de.ne (ad.symm.trans ((congrArg (recaman_shallow_area_assignment u) eq).trans be))
  · have h := recaman_pending_shallow_sources_separated u hu b a hb ha ba
      (by rw [ad,be,same]) (by rw [ad]; exact (Fin.castSucc_lt_castSucc_iff.mpr de).le.trans gb.1.1.le)
    dsimp only at h
    rw [ad,be,same] at h
    omega

theorem exclude_rule {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bd : a+n≤ N) (r : Rule) (sch : schema r=true) :
    matchesPattern r.word.toList (tags u a n)=false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro yes
  let w := r.word.toList
  have len : w.length=n := (matches_len yes).trans (tags_len u a n)
  have samebits : bits w=segment u a n := (matches_bits yes).trans (tags_bits u a n)
  change (w[0]? == some 'P' && noFirstHit (bits w) && _) = true at sch
  obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp sch
  obtain ⟨first,nh⟩ := Bool.and_eq_true_iff.mp both
  have first' : w[0]?=some 'P' := beq_iff_eq.mp first
  obtain ⟨d,da,pd⟩ := tagged_paid u a n 0 (matches_paid yes 0 first')
  rw [Nat.add_zero] at da
  subst a
  have pos : 0< n := by
    by_contra! hz
    have := List.getElem?_eq_none (l := w) (i := 0) (by omega)
    simp_all
  have noHit : noFirstHit (segment u d.val n)=true := samebits ▸ nh
  let c := point N (d.val+n)
  have cv : c.val=d.val+n := point_val bd
  have dc : d.castSucc< c := by change d.val< c.val; omega
  have cannot (t : Fin N) (before : t.castSucc< c) (ht : t∈finite_walk_witnessed_up_steps u) :
      ¬finite_walk_witness u d.castSucc t := by
    have lt : t.val< d.val+n := by change t.val< c.val at before; omega
    simpa only [point_cast] using no_first_hit u hu d.val n bd d.isLt noHit t lt ht
  have bl : (bits w).length=n := by simpa [bits] using len
  change (if w[(bits w).length-1]? == some 'P' then
    decide (1 < (bits w).length ∧ (sigRev ((bits w).take ((bits w).length-1)).reverse).1=0 ∧
      -2≤(sigRev ((bits w).take ((bits w).length-1)).reverse).2 ∧
      (sigRev ((bits w).take ((bits w).length-1)).reverse).2≤2)
    else decide (r.peak≤(bits w).length ∧
      (((sigRev (bits w).reverse).1=0 ∧ (sigRev (bits w).reverse).2=0) ∨
       (sigRev (bits w).reverse).1+3≤(sigRev ((bits w).take r.peak).reverse).1 ∨
       4≤(sigRev ((bits w).take r.peak).reverse).1 ∨
       (2≤(sigRev ((bits w).take r.peak).reverse).1 ∧ 0≤(sigRev (bits w).reverse).2)))) = true at rest
  rw [bl] at rest
  by_cases last : w[n-1]?=some 'P'
  · obtain ⟨e,ev,pe⟩ := tagged_paid u d.val n (n-1) (matches_paid yes _ last)
    have facts : 1< n ∧ (sigRev ((bits w).take (n-1)).reverse).1=0 ∧
        -2≤ (sigRev ((bits w).take (n-1)).reverse).2 ∧ (sigRev ((bits w).take (n-1)).reverse).2≤ 2 := by
      simpa only [bl,last,BEq.rfl,if_true,decide_eq_true_eq] using rest
    have obs := observe u hu d.val (n-1) (by omega)
    rw [←take_seg u d.val n (n-1) (by omega),←samebits] at obs
    change _ = (u (point N (d.val+(n-1)))-u (point N d.val), recaman_level_area u (u (point N d.val)) (point N (d.val+(n-1)))-recaman_level_area u (u (point N d.val)) (point N d.val)) at obs
    simp only [←ev,point_cast] at obs
    rw [obs] at facts
    dsimp only at facts
    apply pair_peak_loss u hu d e (by change d.val< e.val; omega) (sub_eq_zero.mp facts.2.1) facts.2.2 _ ⟨pd,pe⟩
    intro t ht
    exact cannot t (ht.trans (by change e.val< c.val; omega))
  · have rest' : r.peak≤ n ∧
        (((sigRev (bits w).reverse).1=0 ∧ (sigRev (bits w).reverse).2=0) ∨
        (sigRev (bits w).reverse).1+3≤ (sigRev ((bits w).take r.peak).reverse).1 ∨
        4≤ (sigRev ((bits w).take r.peak).reverse).1 ∨
        (2≤ (sigRev ((bits w).take r.peak).reverse).1 ∧ 0≤ (sigRev (bits w).reverse).2)) := by
      simpa [bl,last] using rest
    rw [samebits,take_seg _ _ _ _ rest'.1,observe u hu d.val n bd,observe u hu d.val r.peak (by omega)] at rest'
    let z := point N (d.val+r.peak)
    have zv : z.val=d.val+r.peak := point_val (by omega)
    have dz : d.castSucc≤ z := by change d.val≤ z.val; omega
    have zc : z≤ c := by change z.val≤ c.val; omega
    dsimp only [ShallowFrontier.H,ShallowFrontier.F] at rest'
    rw [point_cast] at rest'
    apply single_peak_loss u hu d c z dc dz zc cannot _ pd
    change _ ∨ _ ∨ _ ∨ _
    rcases rest'.2 with dup|fall|high|high
    · left; dsimp [c]; constructor <;> omega
    · right; left; dsimp [c,z]; omega
    · right; right; left; dsimp [z]; omega
    · right; right; right; dsimp [z,c]; constructor <;> omega

theorem safe_tags {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a n : ℕ) (bd : a+n≤ N) :
    safe (tags u a n) := by
  intro i x inf
  obtain ⟨k,kn,eq⟩ := tag_infix u a n x inf
  rw [←eq]
  exact exclude_rule u hu _ _ (by omega) _ (List.all_eq_true.mp verified_schema i.val (List.mem_range.mpr i.isLt))

theorem tags_suffix {N : ℕ} (u : Fin (N+1) → ℤ) (x : List Char) (xs : x <:+ tags u 0 N) :
    x.length≤ N ∧ tags u (N-x.length) x.length=x := by
  obtain ⟨y,e⟩ := xs
  have len := congrArg List.length e
  simp only [List.length_append,tags_len] at len
  have full := tags_add u 0 y.length x.length
  rw [Nat.zero_add,len,←e] at full
  have cut := congrArg (List.drop y.length) full
  have delta : N-x.length=y.length := by omega
  refine ⟨by omega,?_⟩
  rw [delta]
  simpa only [List.drop_left,List.drop_left' (tags_len u 0 y.length)] using cut.symm

end ShallowTag

theorem recaman_shallow_tagged_factor_exclusions {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a n : ℕ) (bd : a+n≤N) : ShallowTag.safe (ShallowTag.tags u a n) := ShallowTag.safe_tags u hu a n bd
