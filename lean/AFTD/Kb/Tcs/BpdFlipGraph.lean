import AFTD.Prelude

/-!
# bpdFlipGraph

Topic: combinatorics   Node: d160aac099e4

Provenance: formalization of a published result. Source: arXiv:2611.40589 Sec. 1

The flip graph of order n whose vertex set is ReducedBumplessPipeDream n, the reduced bumpless pipe dreams of size n (tilings of an n by n grid by the six tiles where pipes travel south-to-east and no two pipes cross more than once), with an undirected edge between two pipe dreams whenever their grids differ only on some 2 by 2 window and are not equal.
-/

/-- The flip graph whose vertices are the reduced bumpless pipe dreams of size n, with edges between pipe dreams differing by a local 2x2 flip. -/
inductive BPDTile : Type where
  | empty : BPDTile
  | vert  : BPDTile
  | horiz : BPDTile
  | elbowSE : BPDTile
  | elbowWN : BPDTile
  | cross : BPDTile
deriving DecidableEq, Repr

def BPDTile.hasNorth : BPDTile → Bool
  | .vert | .elbowWN | .cross => true
  | _ => false

def BPDTile.hasSouth : BPDTile → Bool
  | .vert | .elbowSE | .cross => true
  | _ => false

def BPDTile.hasWest : BPDTile → Bool
  | .horiz | .elbowWN | .cross => true
  | _ => false

def BPDTile.hasEast : BPDTile → Bool
  | .horiz | .elbowSE | .cross => true
  | _ => false

def IsBumplessPipeDream (n : ℕ) (grid : Fin n → Fin n → BPDTile) : Prop :=
  match n with
  | 0 => True
  | m + 1 =>
    (∀ (i : Fin m) (j : Fin (m + 1)),
      (grid (Fin.castSucc i) j).hasSouth = (grid (Fin.succ i) j).hasNorth) ∧
    (∀ (i : Fin (m + 1)) (j : Fin m),
      (grid i (Fin.castSucc j)).hasEast = (grid i (Fin.succ j)).hasWest) ∧
    (∀ (j : Fin (m + 1)), (grid 0 j).hasNorth = false) ∧
    (∀ (i : Fin (m + 1)), (grid i 0).hasWest = false) ∧
    (∀ (j : Fin (m + 1)), (grid (Fin.last m) j).hasSouth = true) ∧
    (∀ (i : Fin (m + 1)), (grid i (Fin.last m)).hasEast = true)

structure BumplessPipeDream (n : ℕ) where
  grid : Fin n → Fin n → BPDTile
  valid : IsBumplessPipeDream n grid

inductive PipeDir : Type where
  | north : PipeDir
  | east  : PipeDir
deriving DecidableEq

def stepPipeCell (n : ℕ) (grid : Fin n → Fin n → BPDTile) :
    (Fin n × Fin n × PipeDir) → Option (Fin n × Fin n × PipeDir)
  | ⟨i, j, .north⟩ =>
    match grid i j with
    | .vert | .cross =>
      if _h : i.val > 0 then
        some (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, j, .north)
      else none
    | .elbowSE =>
      if h : j.val + 1 < n then
        some (i, ⟨j.val + 1, h⟩, .east)
      else none
    | _ => none
  | ⟨i, j, .east⟩ =>
    match grid i j with
    | .horiz | .cross =>
      if h : j.val + 1 < n then
        some (i, ⟨j.val + 1, h⟩, .east)
      else none
    | .elbowWN =>
      if _h : i.val > 0 then
        some (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, j, .north)
      else none
    | _ => none

def tracePipeFrom (n : ℕ) (grid : Fin n → Fin n → BPDTile) (fuel : ℕ)
    (state : Fin n × Fin n × PipeDir) : List (Fin n × Fin n × PipeDir) :=
  match fuel with
  | 0 => [state]
  | fuel' + 1 =>
    state ::
      match stepPipeCell n grid state with
      | none => []
      | some nextState => tracePipeFrom n grid fuel' nextState

def pipePath (n : ℕ) (grid : Fin n → Fin n → BPDTile) (hn : 0 < n) (k : Fin n) :
    List (Fin n × Fin n × PipeDir) :=
  tracePipeFrom n grid (2 * n) (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, k, .north)

def pipeVisits (n : ℕ) (grid : Fin n → Fin n → BPDTile) (hn : 0 < n) (k : Fin n)
    (i j : Fin n) (dir : PipeDir) : Prop :=
  (i, j, dir) ∈ pipePath n grid hn k

def CellCrossing (n : ℕ) (grid : Fin n → Fin n → BPDTile) (hn : 0 < n)
    (i j : Fin n) (kv kh : Fin n) : Prop :=
  grid i j = .cross ∧
  pipeVisits n grid hn kv i j .north ∧
  pipeVisits n grid hn kh i j .east

def IsReducedBPD (n : ℕ) (grid : Fin n → Fin n → BPDTile) : Prop :=
  if hn : 0 < n then
    ∀ (i₁ j₁ i₂ j₂ : Fin n) (kv₁ kh₁ kv₂ kh₂ : Fin n),
      CellCrossing n grid hn i₁ j₁ kv₁ kh₁ →
      CellCrossing n grid hn i₂ j₂ kv₂ kh₂ →
      ({kv₁, kh₁} : Set (Fin n)) = {kv₂, kh₂} →
      i₁ = i₂ ∧ j₁ = j₂
  else True

structure ReducedBumplessPipeDream (n : ℕ) extends BumplessPipeDream n where
  reduced : IsReducedBPD n grid

def BPDFlipAdjacent (n : ℕ) (D₁ D₂ : ReducedBumplessPipeDream n) : Prop :=
  ∃ (r : ℕ) (c : ℕ) (_hr : r + 1 < n) (_hc : c + 1 < n),
    (∀ (i j : Fin n),
      (i.val ≠ r ∧ i.val ≠ r + 1 ∨ j.val ≠ c ∧ j.val ≠ c + 1) →
      D₁.grid i j = D₂.grid i j) ∧
    D₁.grid ≠ D₂.grid

def bpdFlipGraph (n : ℕ) : SimpleGraph (ReducedBumplessPipeDream n) := SimpleGraph.fromRel (BPDFlipAdjacent n)
