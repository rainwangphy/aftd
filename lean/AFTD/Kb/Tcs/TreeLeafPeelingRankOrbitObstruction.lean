import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.Weight

/-!
# tree_leaf_peeling_rank_orbit_obstruction

Topic: graphs   Node: ee9e76d47b15

Provenance: helper lemma. Auxiliary reconstruction argument for the fixed-core conjecture in arXiv:2612.02091v1, Section 4.

On the explicit rooted tree with parent list [0,1,2,1,1,1,1,0,8,0,10,0,0], the two marked sets {4,5,8,9} and {2,3,12,13} have identical single-time marked rank histograms in leaf removals. The parent list is valid and gives 14 vertices. Only the first marking has a marked degree-two vertex adjacent to a degree-five hub. If one plus the binary mark is the number of leaves placed at each core vertex, the two-step core-distance ordered-pair counts are 88 and 86.
-/

namespace MarkedTreePeeling
structure Profile where
  ways : ℕ
  ranks : List ℕ
deriving Inhabited,DecidableEq

def term (ranks : List ℕ) (n t : ℕ) : ℕ :=
  ((List.range ranks.length).map fun i =>
    ranks[i]! * Nat.choose t i * Nat.choose (n-1-t) (ranks.length-1-i)).sum

def interleave (a b : Profile) : Profile :=
  let n := a.ranks.length+b.ranks.length
  ⟨a.ways*b.ways*Nat.choose n a.ranks.length,(List.range n).map fun t =>
    b.ways * term a.ranks n t + a.ways * term b.ranks n t⟩

def neighbors (par : List ℕ) (i : ℕ) : List ℕ :=
  (List.range (par.length+1)).filter fun j =>
    (decide (0 < j) && par[j-1]! == i) || (decide (0 < i) && par[i-1]! == j)

def rooted (par marked : List ℕ) : ℕ → ℕ → ℕ → Profile
  | 0,_,_ => ⟨1,[]⟩
  | fuel+1,i,p =>
    let children := (neighbors par i).filter (· != p)
    let branches := children.foldl (fun acc j => interleave acc (rooted par marked fuel j i)) ⟨1,[]⟩
    ⟨branches.ways,branches.ranks ++ [if i ∈ marked then branches.ways else 0]⟩

def rankHistogram (par marked : List ℕ) : List ℕ :=
  let n := par.length+1
  let roots := (List.range n).map fun i => rooted par marked n i n
  (List.range n).map fun t => (roots.map (fun r => r.ranks[t]!)).sum

def markedTwoByFive (par marked : List ℕ) : Bool :=
  marked.any fun i => (neighbors par i).length == 2 &&
    (neighbors par i).any (fun j => (neighbors par j).length == 5)

def validParents (par : List ℕ) : Bool :=
  (List.range par.length).all fun i => par[i]! ≤ i

def parents : List ℕ := [0,1,2,1,1,1,1,0,8,0,10,0,0]
def marksA : List ℕ := [4,5,8,9]
def marksB : List ℕ := [2,3,12,13]
def leafPairDistanceTwo (par mark : List ℕ) : ℕ :=
  let weight := fun (i : ℕ) => if i ∈ mark then 2 else 1
  ((List.range (par.length+1)).map fun z =>
    let nb := neighbors par z
    (nb.map fun i => (nb.map fun j => if i=j then 0 else weight i * weight j).sum).sum).sum

end MarkedTreePeeling

open MarkedTreePeeling in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 12000 in
theorem tree_leaf_peeling_rank_orbit_obstruction :
    validParents parents = true ∧ parents.length+1=14 ∧
    rankHistogram parents marksA = rankHistogram parents marksB ∧
    markedTwoByFive parents marksA = true ∧ markedTwoByFive parents marksB = false ∧
    leafPairDistanceTwo parents marksA = 88 ∧ leafPairDistanceTwo parents marksB = 86 := by
  decide
