import AFTD.Prelude

/-!
# ef1_four_forced_face

Topic: fair_division   Node: f1c1e336e8da

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . Local obstruction to a single placement test based on supported labels for four observers. AFTD 84458, 84475 and 84476.

On four fixed private pairs with three mobile items, the explicit first three score tables have distinct entries on the 32 states and the last one is binary. No placement admits an EF1 seating by a permutation. For each fixed known voter used to break binary voting ties, exactly one of the 48 triangles of the specified box uses all three slot labels 1,2,3 collectively. Its three profiles are unanimous for 1, then 2, then 3.
-/

/-!
A lower link with a forced face. Experiments 84458, 84475 and 84476.
Each of four private pairs identifies its own slot, even if one item
is erased. The remaining three items can go anywhere. The last observer
has value one precisely on slot 0 with the first movable item absent.
-/
namespace EfFace
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Triple := ℕ × ℕ × ℕ
abbrev Quad := ℕ × ℕ × ℕ × ℕ
abbrev Slot := Fin 4

def entry (q : Quad) (s : ℕ) : ℕ :=
  cond (Nat.beq s 0) q.1 (cond (Nat.beq s 1) q.2.1
    (cond (Nat.beq s 2) q.2.2.1 q.2.2.2))


/-- Each row lists the scores in reverse byte order. The state number
is eight times the slot plus the mask of items present there. -/
def tables : Quad :=
  (0x1a131d18140b04071c10080f1500120a031f1b0e19020c16111e05090617010d,
   0x19181e1c150908071710040f120b110a1a131b161d030d141f060100050c020e,
   0x1b1d18160a0c050819120610090e130b1a1102171c010d141f1e03070415000f,
   0x0000000000000000000000000000000000000000000000000001000100010001)

def score (row code : ℕ) : ℕ := Nat.land 255 (Nat.shiftRight row (Nat.mul 8 code))

structure Bundle where
  code : ℕ
  deletable : ℕ

abbrev Board := ℕ → Bundle

def contributes (s t b : ℕ) : ℕ := cond (Nat.beq s t) b 0

/-- The movers have destinations p. The mask active records those
already inserted.  -/
def board (p : Triple) (active : ℕ) : Board := fun s =>
  let m := Nat.land active (contributes s p.1 1 + contributes s p.2.1 2 +
    contributes s p.2.2 4)
  ⟨8*s+m, m⟩

def full (x y z : Slot) : Board :=
  board (x.val, y.val, z.val) 7

/-- Erase one item corresponding to bit t from either the source
or the rival. A private deletion has the same effect as no deletion. -/
def repair (row : ℕ) (a b : Bundle) (t : ℕ) : Bool :=
  (Nat.beq (Nat.land a.deletable t) t &&
    Nat.ble (score row b.code) (score row (a.code - t))) ||
  (Nat.beq (Nat.land b.deletable t) t &&
    Nat.ble (score row (b.code - t)) (score row a.code))

def compares (row : ℕ) (a b : Bundle) : Bool :=
  Nat.ble (score row b.code) (score row a.code) ||
  repair row a b 1 || repair row a b 2 || repair row a b 4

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

def fits (F : Board) (o : Quad) : Bool :=
  accepts F 0 o.1 && accepts F 1 o.2.1 && accepts F 2 o.2.2.1 && accepts F 3 o.2.2.2


def blocked : Bool :=
  slots.all fun x => slots.all fun y => slots.all fun z =>
    orders.all fun o => !(fits (board (x,y,z) 7) o)

/-- Break ties for the fourth vote by any known row.
The EF1 test uses the original binary score. -/
def favorite (j : ℕ) (F : Board) (i : ℕ) : ℕ :=
  let key := fun s =>
    let c := (F s).code
    let v := score (entry tables i) c
    cond (Nat.beq i 3) (32*v + score (entry tables j) c) v
  let best := fun a b => cond (Nat.ble (key b) (key a)) a b
  best (best 0 1) (best 2 3)

def profile (j : ℕ) (p : Triple) (m : ℕ) : Quad :=
  let f := favorite j (board p m)
  (f 0, f 1, f 2, f 3)

def directions : List Triple := [
    (0,1,2), (0,2,1), (1,0,2),
    (1,2,0), (2,0,1), (2,1,0)]

/-- Both x and y range over slots 0 and 1, and z over slots 2 and 3. -/
def corners : List Triple := [
    (0,0,2), (0,0,3), (0,1,2), (0,1,3),
    (1,0,2), (1,0,3), (1,1,2), (1,1,3)]


def votes (j : ℕ) (p o : Triple) : List Quad :=
  let t := Nat.shiftLeft 1 o.1
  let u := t + Nat.shiftLeft 1 o.2.1
  [profile j p t, profile j p u, profile j p 7]

def covers (qs : List Quad) : Bool :=
  [1,2,3].all fun s => qs.any fun q => slots.any fun i => Nat.beq (entry q i) s

/-- For each triangle keep its placement and insertion order if
the three profiles together use every label 1, 2 and 3. -/
def faces (j : ℕ) : List (Triple × Triple) :=
  (corners.flatMap fun p => directions.map (fun o => (p,o))).filter
    (fun q => covers (votes j q.1 q.2))

private theorem slot_mem : ∀ a : Slot, a.val ∈ slots := by decide +kernel

private theorem order_mem :
    ∀ a b c d : Slot, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (a.val,b.val,c.val,d.val) ∈ orders := by decide +kernel


private theorem all_blocked : blocked = true := by decide +kernel

theorem no_assignment (x y z : Slot) : ¬hasEF1 (full x y z) := by
  rintro ⟨e, h⟩
  have he := order_mem (e 0) (e 1) (e 2) (e 3)
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have s := all_blocked
  unfold blocked at s
  have sx := List.all_eq_true.mp s _ (slot_mem x)
  have sy := List.all_eq_true.mp sx _ (slot_mem y)
  have sz := List.all_eq_true.mp sy _ (slot_mem z)
  have no := List.all_eq_true.mp sz _ he
  let F := full x y z
  have h0 : accepts F 0 (e 0).val = true := h 0
  have h1 : accepts F 1 (e 1).val = true := h 1
  have h2 : accepts F 2 (e 2).val = true := h 2
  have h3 : accepts F 3 (e 3).val = true := h 3
  change (!(accepts F 0 (e 0).val && accepts F 1 (e 1).val &&
    accepts F 2 (e 2).val && accepts F 3 (e 3).val)) = true at no
  rw [h0,h1,h2,h3] at no
  exact Bool.false_ne_true no


end EfFace
open EfFace

theorem ef1_four_forced_face :
    (∀ j : Fin 3, faces j.val = [((0,1,3),(0,1,2))] ∧
      votes j.val (0,1,3) (0,1,2) = [(1,1,1,1),(2,2,2,2),(3,3,3,3)]) ∧
    (∀ c : Fin 32, score tables.2.2.2 c.val ≤ 1) ∧
    (∀ i : Fin 3, ((List.range 32).map (score (entry tables i.val))).Nodup) ∧
    ∀ x y z : Slot, ¬hasEF1 (full x y z) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, no_assignment⟩
  intro j
  fin_cases j <;> constructor <;> decide +kernel
