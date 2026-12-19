import AFTD.Prelude
import AFTD.Kb.Tcs.Bit

/-!
# quartic_binary_odd_radical_example

Topic: graphs   Node: 738e9477c63d

Provenance: original. Related work: OP-3798. Internal tests of the two proposed additive code extensions in lean/AFTD/Scratch/CC2298Notes.md and lean/AFTD/Scratch/In2146/Plan.md. Computations with the AFTD tool binary_graph_code_moments. The graphical question remains separate. Compare https://arxiv.org/pdf/2304.05299 Theorem 5.17 for the original tree invariant.

Use little-endian natural bit masks to present a simple graph on n vertices by a symmetric list A of n adjacency rows with zero diagonal. The binary graph code consists of pairs (x,Ax). Call x good if each coordinate pair is nonzero and the only y with x_i (Ay)_i = y_i (Ax)_i at every site are zero and x. Write H for the good words and H(l) for those with binary dot product l·x equal to one. The moment rows on a list Y encode the matrix of sums of x_i x_j over Y modulo two, with the diagonal included. Count directed Hamilton cycles starting at vertex zero, so each undirected cycle occurs twice. There is a simple graph on eleven vertices with fifteen undirected Hamilton cycles and a nonzero eleven-bit l such that H(l) has eight elements and every moment row on H(l) is zero. Thus odd order and odd cycle parity do not imply injective third-moment contraction for general binary graph codes.
-/

set_option maxHeartbeats 4500000
set_option maxRecDepth 3900
namespace Q3798Mask

def bit (x i : Nat) := (x >>> i) &&& 1

def simple (A : List Nat) : Bool :=
  (List.range A.length).all fun i =>
    A[i]! < 2^A.length && bit A[i]! i == 0 &&
      (List.range A.length).all fun j => bit A[i]! j == bit A[j]! i

def tours (A : List Nat) : Nat → Nat → Nat → Nat
  | 0, _, v => bit A[v]! 0
  | k+1, seen, v =>
    ((List.range A.length).map fun j =>
      if bit A[v]! j == 1 && bit seen j == 0
      then tours A k (seen ||| (1 <<< j)) j else 0).sum

def other (x ax : Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], _, y, ay => y != 0 && y != x && (x &&& ay) == (y &&& ax)
  | a::t, b, y, ay =>
      other x ax t (b+b) y ay ||
        ((x &&& b) != 0 && other x ax t (b+b) (y ||| b) (ay ^^^ a))

def sliceAux (A : List Nat) : List Nat → Nat → Nat → Nat → Nat → Nat → List Nat
  | [], b, x, ax, _, s =>
      if s == 1 && (x ||| ax) + 1 == b && !other x ax A 1 0 0
      then [x] else []
  | a::t, b, x, ax, l, s =>
      sliceAux A t (b+b) x ax (l >>> 1) s ++
      sliceAux A t (b+b) (x ||| b) (ax ^^^ a) (l >>> 1) (s ^^^ (l &&& 1))

def slice (A : List Nat) (l : Nat) := sliceAux A A 1 0 0 l 0

def moment (X : List Nat) (i : Nat) :=
  X.foldl (fun u x => u ^^^ (bit x i * x)) 0

def whole (A : List Nat) := sliceAux A A 1 0 0 0 1

def quad (n : Nat) (X : List Nat) (l : Nat) : Nat :=
  (((List.range n).map fun i =>
    bit l i * (((List.range i).map fun j =>
      bit l j * bit (moment X i) j).sum)).sum) % 2


def vanishes (n : Nat) (Y : List Nat) : Bool :=
  (List.range n).all fun i => moment Y i == 0

def sample : List Nat := [28,316,1267,147,303,1046,260,780,210,1152,548]

end Q3798Mask

open Q3798Mask in
theorem quartic_binary_odd_radical_example :
    ∃ (A : List Nat) (l : Nat), A.length = 11 ∧ simple A = true ∧
      tours A 10 1 0 = 30 ∧ 0 < l ∧ l < 2^11 ∧
      (slice A l).length = 8 ∧ vanishes 11 (slice A l) = true := by
  refine ⟨sample, 560, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide
  · decide
  have h : slice sample 560 = [1020, 2044, 702, 1726, 1021, 2045, 703, 1727] := by decide +kernel
  rw [h]
  decide +kernel
