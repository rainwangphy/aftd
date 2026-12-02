import AFTD.Prelude

/-!
# supertoken_cycle_adjacent_labels_meeting_obstruction

Topic: graphs   Node: 60c7cfa492d8

Provenance: helper lemma. Structural steps for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

In the displayed finite directed-move model on the five-cycle, nine labels start at 0,4,2,3,0,1,2,3,4; the first four move clockwise, the other five counterclockwise, and each has two prescribed steps. With capacity two, no schedule can finish all prescribed steps after the first two labels meet. Illegal attempts leave the state unchanged.
-/

open Finset
namespace In1404Meeting
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def origin : Fin 9 → ℕ := ![0,4,2,3,0,1,2,3,4]
def pos (st : ℕ) (i : Fin 9) : ℕ :=
  (origin i + (if i.val < 4 then (st / 3^i.val) % 3 else 5 - (st / 3^i.val) % 3)) % 5

def next (z : ℕ) (i : Fin 9) : ℕ :=
  let st := z / 2
  let digit := (st / 3^i.val) % 3
  let dest := (pos st i + (if i.val < 4 then 1 else 4)) % 5
  let occupied := ∑ j : Fin 9, if pos st j = dest then 1 else 0
  if digit = 2 ∨ 2 ≤ occupied then z else
    let st' := st + 3^i.val
    2*st' + (if z % 2 = 1 ∨ pos st' 0 = pos st' 1 then 1 else 0)
def c0 : Finset ℕ := ([0, 2, 8, 62, 80, 82, 88, 142, 160, 170, 304, 488, 574, 656, 663, 790, 1458, 1540, 1946, 1948, 2032, 2114, 2116, 2122, 2248, 3580, 4454, 5832, 5850, 5914, 6320, 6338, 6340, 6406, 6488, 6506] : List ℕ).toFinset
def c1 : Finset ℕ := ([6508, 6514, 6622, 6650, 6704, 6722, 6724, 6730, 6784, 6802, 7136, 7270, 7972, 8188, 8594, 8601, 8728, 10714, 10882, 11098, 12346, 12562, 12968, 12970, 12976, 13102, 13184, 13282, 13346, 13400, 13444, 13832, 13839, 13893, 13930, 14379] : List ℕ).toFinset
def c2 : Finset ℕ := ([15290, 15292, 15298, 15352, 15388, 15838, 16756, 17296, 17576, 17594, 17738, 17792, 17810, 17972, 18224, 18231, 18285, 18303, 18465, 18771, 18951, 18954, 19008, 19026, 19036, 19054, 19116, 19123, 19177, 19195, 19198, 19252, 19270, 19339, 19432, 19442] : List ℕ).toFinset
def c3 : Finset ℕ := ([19496, 19514, 19516, 19528, 19546, 19602, 19604, 19610, 19664, 19682, 19684, 19690, 19744, 19762, 19826, 19924, 19928, 19934, 19988, 20006, 20008, 20014, 20068, 20086, 20096, 20230, 20312, 20366, 20410, 20574, 20576, 20582, 20636, 20654, 20656, 20662] : List ℕ).toFinset
def c4 : Finset ℕ := ([20716, 20734, 20798, 20896, 21062, 21148, 21386, 21472, 21554, 21561, 21688, 21770, 21777, 21831, 21868, 22598, 22600, 22606, 22660, 22678, 22840, 23146, 23326, 23890, 23976, 24058, 24382, 24948, 25030, 25436, 25438, 25522, 25760, 25762, 25846, 25928] : List ℕ).toFinset
def c5 : Finset ℕ := ([25930, 25936, 26062, 26144, 26146, 26152, 26206, 26242, 28412, 28430, 28432, 28438, 28492, 28510, 28574, 28672, 28978, 29060, 29114, 29158, 29896, 30436, 30518, 30525, 30579, 30616, 32148, 32317, 32479, 32497, 32636, 32804, 32966, 32984, 33128, 33452] : List ℕ).toFinset
def c6 : Finset ℕ := ([33506, 33524, 33776, 33938, 33956, 34910, 34917, 34971, 34989, 35720, 35882, 35900, 36368, 36422, 36440, 37012, 37098, 37116, 37180, 37260, 37314, 37332, 37342, 37360, 37504, 37746, 37753, 37807, 37825, 37828, 37882, 37900, 38070, 38088, 38152, 38232] : List ℕ).toFinset
def c7 : Finset ℕ := ([38286, 38304, 38314, 38332, 38558, 38576, 38578, 38644, 38720, 38774, 38792, 38794, 38806, 38824, 38882, 38900, 38902, 38968, 39050, 39068, 39070, 39076, 39184, 39204, 39206, 39212, 39266, 39284, 39286, 39292, 39346, 39364] : List ℕ).toFinset
def cert : Finset ℕ := c0 ∪ (c1 ∪ (c2 ∪ (c3 ∪ (c4 ∪ (c5 ∪ (c6 ∪ c7))))))
theorem close0 : ∀ z ∈ c0, ∀ i : Fin 9, next z i ∈ cert := by decide +kernel
theorem close1 : ∀ z ∈ c1, ∀ i : Fin 9, next z i ∈ cert := by decide +kernel
theorem close2 : ∀ z ∈ c2, ∀ i : Fin 9, next z i ∈ cert := by decide +kernel
theorem close3 : ∀ z ∈ c3, ∀ i : Fin 9, next z i ∈ cert := by decide +kernel
theorem close4 : ∀ z ∈ c4, ∀ i : Fin 9, next z i ∈ cert := by decide +kernel
theorem close5 : ∀ z ∈ c5, ∀ i : Fin 9, next z i ∈ cert := by decide +kernel
theorem close6 : ∀ z ∈ c6, ∀ i : Fin 9, next z i ∈ cert := by decide +kernel
theorem close7 : ∀ z ∈ c7, ∀ i : Fin 9, next z i ∈ cert := by decide +kernel
theorem closed (z : ℕ) (hz : z ∈ cert) (i : Fin 9) : next z i ∈ cert := by
  simp only [cert, Finset.mem_union] at hz
  rcases hz with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact close0 z h0 i
  · exact close1 z h1 i
  · exact close2 z h2 i
  · exact close3 z h3 i
  · exact close4 z h4 i
  · exact close5 z h5 i
  · exact close6 z h6 i
  · exact close7 z h7 i

def run : List (Fin 9) → ℕ → ℕ
  | [], z => z
  | i :: xs, z => run xs (next z i)

theorem invariant (moves : List (Fin 9)) (z : ℕ) (hz : z ∈ cert) : run moves z ∈ cert := by
  induction moves generalizing z with
  | nil => exact hz
  | cons i xs ih => exact ih _ (closed z hz i)

end In1404Meeting
open In1404Meeting

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem supertoken_cycle_adjacent_labels_meeting_obstruction
    (moves : List (Fin 9)) : run moves 0 ≠ 39365 := by
  have start : 0 ∈ cert := by decide
  have notend : 39365 ∉ cert := by decide
  intro final
  apply notend
  simpa [final] using invariant moves 0 start
