import AFTD.Prelude

/-!
# ef1_four_odd_vote_obstruction

Topic: fair_division   Node: 5ab4bb67cbab

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . Local obstruction to extending the two erasure tests to three independent rankings by using four vote counts. Fixed private pairs. AFTD experiments 84279, 84306, 84397.

In a four-slot neighborhood whose fixed private pairs identify the slots, assign the four extra markers and the three movable items to slots in any way. The explicitly given tables are strict on the 64 states for the first three observers and binary for the fourth. Exactly one of the 24 upper erasure flags and exactly one of the 48 lower flags in the specified box pass the same displaced vote-count determinant test. Yet no placement of the seven items and no permutation of the observers give EF1 with a single deletion total per comparison.
-/

/-!
A local obstruction to the two balanced-vote tests. Data from experiment 84306.

Each slot has a fixed private pair, which identifies it even after a single
deletion. Of the other seven items, three are distinguished movers and four
are markers. In each slot the scores see the subset of movers and whether
there is at least one marker. Erasing a marker changes that bit exactly when
the slot has one marker. The marker count therefore suffices for all erasures.

The two links use one shared board with one marker per slot and no movers.
They also use one shared target displacement in coordinates fixed by the
private pairs. This certificate concerns fixed cores only.
-/

namespace EfVoteCounter

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Triple := ℕ × ℕ × ℕ
abbrev Quad := ℕ × ℕ × ℕ × ℕ
abbrev Slot := Fin 4

def entry (q : Quad) (s : ℕ) : ℕ :=
  cond (Nat.beq s 0) q.1 (cond (Nat.beq s 1) q.2.1
    (cond (Nat.beq s 2) q.2.2.1 q.2.2.2))

/-- Each byte is one score. The least significant byte is state zero.
The index is 16 times the slot plus 8 for marker presence plus the
three-bit mover subset. Larger values are preferred. -/
def tables : Quad :=
  (0x030b191511071b16021a180f0a1014082d2e3a38333237282f3e3d3c353b3f2330363431391c1d252c2b00271e26222a210104050e13092920121f060c0d1724,
   0x1d030b0619170a1f1c020e0f1b0415013637342435333d163b25383e393a322f2e2b2830261823312a3f2d2c273c291a130d08210005201e120c091007111422,
   0x190007050f04081c180e1502140b03222a1d3a3c2f383b3530123e2e293d3f1a332b34282d36370632312c26272339200a0917241621011e1b131125100d1f0c,
   0x00000000000000000000000000000000010100010101010101010101010101010000000000000000000000000000000000000000000000000000000000000000)

def score (row code : ℕ) : ℕ := Nat.land 255 (Nat.shiftRight row (Nat.mul 8 code))

structure Bundle where
  code : ℕ
  deletable : ℕ

abbrev Board := ℕ → Bundle

def contributes (s t b : ℕ) : ℕ := cond (Nat.beq s t) b 0

def tally (a b c d s : ℕ) : ℕ :=
  contributes s a 1 + contributes s b 1 + contributes s c 1 + contributes s d 1

def signature (a b c d : Slot) : Quad :=
  let f := tally a.val b.val c.val d.val
  (f 0, f 1, f 2, f 3)

/-- The movers have destinations p. The mask active records those
already inserted. The four entries of u are marker counts. -/
def board (u : Quad) (p : Triple) (active : ℕ) : Board := fun s =>
  let m := Nat.land active (contributes s p.1 1 + contributes s p.2.1 2 +
    contributes s p.2.2 4)
  let n := entry u s
  ⟨16*s + m + cond (Nat.beq n 0) 0 8, m + cond (Nat.beq n 1) 8 0⟩

def full (a b c d x y z : Slot) : Board :=
  board (signature a b c d) (x.val, y.val, z.val) 7

/-- Erase one item corresponding to bit t from either the source
or the rival. A private deletion has the same effect as no deletion. -/
def repair (row : ℕ) (a b : Bundle) (t : ℕ) : Bool :=
  (Nat.beq (Nat.land a.deletable t) t &&
    Nat.ble (score row b.code) (score row (a.code - t))) ||
  (Nat.beq (Nat.land b.deletable t) t &&
    Nat.ble (score row (b.code - t)) (score row a.code))

def compares (row : ℕ) (a b : Bundle) : Bool :=
  Nat.ble (score row b.code) (score row a.code) ||
  repair row a b 1 || repair row a b 2 || repair row a b 4 || repair row a b 8

def accepts (F : Board) (i s : ℕ) : Bool :=
  let f := compares (entry tables i) (F s)
  f (F 0) && f (F 1) && f (F 2) && f (F 3)

/-- Any bijection of the four observers to the four private pairs is allowed. -/
def hasEF1 (F : Board) : Prop :=
  ∃ e : Equiv.Perm Slot, ∀ i : Slot, accepts F i.val (e i).val = true

def orders : List Quad := [
    (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1),
    (0,3,1,2), (0,3,2,1), (1,0,2,3), (1,0,3,2),
    (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0),
    (2,3,0,1), (2,3,1,0), (3,0,1,2), (3,0,2,1),
    (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]

def slots : List ℕ := [0,1,2,3]

def signatures : List Quad := [
    (0,0,0,4), (0,0,1,3), (0,0,2,2), (0,0,3,1), (0,0,4,0),
    (0,1,0,3), (0,1,1,2), (0,1,2,1), (0,1,3,0), (0,2,0,2),
    (0,2,1,1), (0,2,2,0), (0,3,0,1), (0,3,1,0), (0,4,0,0),
    (1,0,0,3), (1,0,1,2), (1,0,2,1), (1,0,3,0), (1,1,0,2),
    (1,1,1,1), (1,1,2,0), (1,2,0,1), (1,2,1,0), (1,3,0,0),
    (2,0,0,2), (2,0,1,1), (2,0,2,0), (2,1,0,1), (2,1,1,0),
    (2,2,0,0), (3,0,0,1), (3,0,1,0), (3,1,0,0), (4,0,0,0)]

def fits (F : Board) (o : Quad) : Bool :=
  accepts F 0 o.1 && accepts F 1 o.2.1 && accepts F 2 o.2.2.1 && accepts F 3 o.2.2.2

def blocked (u : Quad) : Bool :=
  slots.all fun x => slots.all fun y => slots.all fun z =>
    orders.all fun o => !(fits (board u (x,y,z) 7) o)

private theorem slot_mem : ∀ a : Slot, a.val ∈ slots := by decide +kernel

private theorem sig_mem :
    ∀ a b c d : Slot, signature a b c d ∈ signatures := by decide +kernel

private theorem order_mem :
    ∀ a b c d : Slot, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (a.val,b.val,c.val,d.val) ∈ orders := by decide +kernel

-- Independent kernel checks, one per marker signature.
private theorem b0 : blocked (0,0,0,4) = true := by decide +kernel
private theorem b1 : blocked (0,0,1,3) = true := by decide +kernel
private theorem b2 : blocked (0,0,2,2) = true := by decide +kernel
private theorem b3 : blocked (0,0,3,1) = true := by decide +kernel
private theorem b4 : blocked (0,0,4,0) = true := by decide +kernel
private theorem b5 : blocked (0,1,0,3) = true := by decide +kernel
private theorem b6 : blocked (0,1,1,2) = true := by decide +kernel
private theorem b7 : blocked (0,1,2,1) = true := by decide +kernel
private theorem b8 : blocked (0,1,3,0) = true := by decide +kernel
private theorem b9 : blocked (0,2,0,2) = true := by decide +kernel
private theorem b10 : blocked (0,2,1,1) = true := by decide +kernel
private theorem b11 : blocked (0,2,2,0) = true := by decide +kernel
private theorem b12 : blocked (0,3,0,1) = true := by decide +kernel
private theorem b13 : blocked (0,3,1,0) = true := by decide +kernel
private theorem b14 : blocked (0,4,0,0) = true := by decide +kernel
private theorem b15 : blocked (1,0,0,3) = true := by decide +kernel
private theorem b16 : blocked (1,0,1,2) = true := by decide +kernel
private theorem b17 : blocked (1,0,2,1) = true := by decide +kernel
private theorem b18 : blocked (1,0,3,0) = true := by decide +kernel
private theorem b19 : blocked (1,1,0,2) = true := by decide +kernel
private theorem b20 : blocked (1,1,1,1) = true := by decide +kernel
private theorem b21 : blocked (1,1,2,0) = true := by decide +kernel
private theorem b22 : blocked (1,2,0,1) = true := by decide +kernel
private theorem b23 : blocked (1,2,1,0) = true := by decide +kernel
private theorem b24 : blocked (1,3,0,0) = true := by decide +kernel
private theorem b25 : blocked (2,0,0,2) = true := by decide +kernel
private theorem b26 : blocked (2,0,1,1) = true := by decide +kernel
private theorem b27 : blocked (2,0,2,0) = true := by decide +kernel
private theorem b28 : blocked (2,1,0,1) = true := by decide +kernel
private theorem b29 : blocked (2,1,1,0) = true := by decide +kernel
private theorem b30 : blocked (2,2,0,0) = true := by decide +kernel
private theorem b31 : blocked (3,0,0,1) = true := by decide +kernel
private theorem b32 : blocked (3,0,1,0) = true := by decide +kernel
private theorem b33 : blocked (3,1,0,0) = true := by decide +kernel
private theorem b34 : blocked (4,0,0,0) = true := by decide +kernel

private theorem all_blocked : signatures.all blocked = true := by
  simp only [signatures, List.all_cons, List.all_nil, Bool.true_and,
    b0, b1, b2, b3, b4, b5, b6,
    b7, b8, b9, b10, b11, b12, b13,
    b14, b15, b16, b17, b18, b19, b20,
    b21, b22, b23, b24, b25, b26, b27,
    b28, b29, b30, b31, b32, b33, b34]

theorem no_assignment (a b c d x y z : Slot) : ¬hasEF1 (full a b c d x y z) := by
  rintro ⟨e, h⟩
  have he := order_mem (e 0) (e 1) (e 2) (e 3)
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have s := List.all_eq_true.mp all_blocked _ (sig_mem a b c d)
  unfold blocked at s
  have sx := List.all_eq_true.mp s _ (slot_mem x)
  have sy := List.all_eq_true.mp sx _ (slot_mem y)
  have sz := List.all_eq_true.mp sy _ (slot_mem z)
  have no := List.all_eq_true.mp sz _ he
  let F := full a b c d x y z
  have h0 : accepts F 0 (e 0).val = true := h 0
  have h1 : accepts F 1 (e 1).val = true := h 1
  have h2 : accepts F 2 (e 2).val = true := h 2
  have h3 : accepts F 3 (e 3).val = true := h 3
  change (!(accepts F 0 (e 0).val && accepts F 1 (e 1).val &&
    accepts F 2 (e 2).val && accepts F 3 (e 3).val)) = true at no
  rw [h0,h1,h2,h3] at no
  exact Bool.false_ne_true no

/-! The flag tests use only the unshortened states. -/

/-- The binary fourth breaks ties by the first score when voting.
These tie breaks have no role in the EF1 comparisons. -/
def voteScore (F : Board) (i s : ℕ) : ℕ :=
  let c := (F s).code
  let v := score (entry tables i) c
  cond (Nat.beq i 3) (64*v + score tables.1 c) v

def favorite (F : Board) (i : ℕ) : ℕ :=
  let key := voteScore F i
  let best := fun a b => cond (Nat.ble (key b) (key a)) a b
  best (best 0 1) (best 2 3)

abbrev Point := ℤ × ℤ × ℤ

/-- Drop the redundant last coordinate. Multiply the counts minus the
target by 10^7. In four coordinates the target is the all-ones vector
plus (1,128,16384,-16513)/10^7, fixed for every vertex in both tests. -/
def point (F : Board) : Point :=
  let v := favorite F
  let f := tally (v 0) (v 1) (v 2) (v 3)
  let g := fun s => (10000000 : ℤ) * ((f s : ℤ) - 1)
  (g 0 - 1, g 1 - 128, g 2 - 16384)

def det (a b c : Point) : ℤ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) +
  a.2.1 * (b.2.2 * c.1 - b.1 * c.2.2) +
  a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- The alternating minors must be nonzero with a common sign.
They give the four unnormalized barycentric coordinates. -/
def passes (a b c d : Point) : Bool :=
  let w := det b c d
  let x := -(det a c d)
  let y := det a b d
  let z := -(det a b c)
  decide ((0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z) ∨ (w < 0 ∧ x < 0 ∧ y < 0 ∧ z < 0))

def root := point (board (1,1,1,1) (0,0,0) 0)

def bit (i : ℕ) : ℕ := Nat.shiftLeft 1 i

def unmarked (m s : ℕ) : ℕ := cond (Nat.beq (Nat.land m (bit s)) 0) 1 0

def erasePoint (m : ℕ) : Point :=
  let f := unmarked m
  point (board (f 0, f 1, f 2, f 3) (0,0,0) 0)

def upperPass (o : Triple) : Bool :=
  let t := bit o.1
  let u := t + bit o.2.1
  passes root (erasePoint t) (erasePoint u) (erasePoint (u + bit o.2.2))

/-- All four choices of omitted marker, with all six orders for each. -/
def upperWins : List Triple :=
  (orders.map (fun o => (o.1,o.2.1,o.2.2.1))).filter upperPass

def directions : List Triple := [
    (0,1,2), (0,2,1), (1,0,2),
    (1,2,0), (2,0,1), (2,1,0)]

/-- Both x and y range over slots 0 and 1, and z over slots 2 and 3. -/
def corners : List Triple := [
    (0,0,2), (0,0,3), (0,1,2), (0,1,3),
    (1,0,2), (1,0,3), (1,1,2), (1,1,3)]

def lowerPass (p o : Triple) : Bool :=
  let f := fun m => point (board (1,1,1,1) p m)
  let t := bit o.1
  let u := t + bit o.2.1
  passes root (f t) (f u) (f (u + bit o.2.2))

def lowerWins : List (Triple × Triple) :=
  (corners.flatMap fun p => directions.map (fun o => (p,o))).filter
    (fun q => lowerPass q.1 q.2)

private theorem one_upper : upperWins = [(2,3,0)] := by decide +kernel
private theorem one_lower : lowerWins = [((1,1,3),(1,2,0))] := by decide +kernel

end EfVoteCounter

open EfVoteCounter

theorem ef1_four_odd_vote_obstruction :
    upperWins = [(2,3,0)] ∧ lowerWins = [((1,1,3),(1,2,0))] ∧
    (∀ c : Fin 64, score tables.2.2.2 c.val ≤ 1) ∧
    (∀ i : Fin 3, ((List.range 64).map (score (entry tables i.val))).Nodup) ∧
    ∀ a b c d x y z : Slot, ¬hasEF1 (full a b c d x y z) := by
  exact ⟨one_upper, one_lower, by decide +kernel, by decide +kernel, no_assignment⟩
