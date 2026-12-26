import AFTD.Prelude

/-!
# cake_four_boundary_grid_obstruction

Topic: fair_division   Node: 402de1657d35

Provenance: original. Related work: OP-4191, IN-2741, campaign session 10. A limitation of extending cake_four_adjacent_runner_field via integral-width transfers around the original boundaries. Experiments 78010, 78015 and 78019. See state/campaigns/bounded_envy_free_two_intervals/session10.md. This concerns a finite menu only.

For the eighteen positive integer prices in CakeEdges.weights, the following more permissive version of a local four-agent repair fails. Number cells from zero. Keep cores 4,10,13,16 with owners 0,1,2,3 respectively. To the first core add five non-core cells and to each other core add three, covering the grid without overlaps in at most two runs per owner. Pick any other owner as donor to owner zero. If the first award has two runs, require the donor to touch it for a positive transfer. Even allowing any nonnegative real price transfer subject to this contact condition, the donor and owner zero cannot tie weakly above both remaining owners. The three possible donors are tested in cyclic order with the next ordinary award enumerated and the final one determined by complement.
-/

namespace CakeEdges
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

def weights : List ℕ :=
  [1000288000001, 999665000002, 1000265000004,
   999781999993, 16000000000000, 999677000008,
   1000276000016, 999759000032, 1000287999944,
   999748000064, 17999820000128, 1000288000256,
   999759000512, 17999830001024, 1000291002048,
   999879004096, 17999830008192, 1000290987712]

def cost : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, m => w * (m % 2) + cost ws (m / 2)

def value (m : ℕ) := cost weights m

def span (s n : ℕ) : ℕ := ((1 <<< n) - 1) <<< s

def core : ℕ := (1 <<< 4) + (1 <<< 10) + (1 <<< 13) + (1 <<< 16)
def full : ℕ := (1 <<< 18) - 1

def borders (m : ℕ) := (m <<< 1) ||| (m >>> 1)
def starts (m : ℕ) := m &&& (m ^^^ (m <<< 1))
def clear (m : ℕ) := m &&& (m - 1)
def single (m : ℕ) : Bool := clear (starts m) == 0
def two (m : ℕ) : Bool := clear (clear (starts m)) == 0

def menu (k n : ℕ) : List ℕ :=
  (List.range (n+1)).flatMap fun i =>
    (List.range (n+1-i)).flatMap fun j =>
      let p := span (k-i) (1+i+j)
      let t := n-i-j
      if k < i || 17 < k+j || (p &&& core) != (1 <<< k) then []
      else if t = 0 then [p]
      else ((List.range (19-t)).filterMap fun s =>
        let q := span s t
        if (q &&& (p ||| borders p ||| core)) == 0 then some (p ||| q) else none)

def first := menu 4 5
def second := menu 10 3
def third := menu 13 3
def fourth := menu 16 3

def permits (a b : ℕ) : Bool :=
  single a || (borders a &&& b) != 0

def rest (a b c : ℕ) := full ^^^ (a ||| b ||| c)

def test (x y : List ℕ) : Bool :=
  first.all fun a => x.all fun b =>
    if (a &&& b) != 0 || value b < value a || (value b != value a && !permits a b) then true
    else y.all fun c =>
      let d := rest a b c
      ((a ||| b) &&& c) != 0 || !two d ||
        value a + value b < 2 * value c || value a + value b < 2 * value d

lemma sizes : (first.length,second.length,third.length,fourth.length) = (68,51,53,44) := by
  decide +kernel

lemma test₁ : test second third = true := by decide +kernel
lemma test₂ : test third fourth = true := by decide +kernel
lemma test₃ : test fourth second = true := by decide +kernel

def Move (x y : List ℕ) :=
  ∃ a ∈ first, ∃ b ∈ x, ∃ c ∈ y,
    (a &&& b) = 0 ∧ ((a ||| b) &&& c) = 0 ∧ two (rest a b c) = true ∧
      ∃ t : ℝ, 0 ≤ t ∧ (t = 0 ∨ permits a b = true) ∧
        (value a : ℝ) + t = (value b : ℝ) - t ∧
        (value c : ℝ) ≤ (value a : ℝ) + t ∧
        (value (rest a b c) : ℝ) ≤ (value a : ℝ) + t

lemma blocked {x y : List ℕ} (ok : test x y = true) : ¬ Move x y := by
  rintro ⟨a,ha,b,hb,c,hc,ab,ac,md,t,ht,room,tie,le₁,le₂⟩
  have p := List.all_eq_true.mp (List.all_eq_true.mp ok a ha) b hb
  have ba : ¬ value b < value a := by
    have q : (value a : ℝ) ≤ (value b : ℝ) := by linarith
    exact not_lt.mpr (by exact_mod_cast q)
  have edge : (value b != value a && !permits a b) = false := by
    rcases room with rfl|q
    · have e : value b = value a := by
        have z : (value b : ℝ) = (value a : ℝ) := by linarith
        exact_mod_cast z
      simp [e]
    simp [q]
  have no : ((a &&& b) != 0 || value b < value a || (value b != value a && !permits a b)) = false := by
    rw [edge]
    simp [ab,ba]
  rw [no, if_neg (by decide)] at p
  have r := List.all_eq_true.mp p c hc
  have l₁ : ¬ value a + value b < 2 * value c := by
    have g : 2 * (value c : ℝ) ≤ (value a : ℝ) + (value b : ℝ) := by linarith
    exact not_lt.mpr (by exact_mod_cast g)
  have l₂ : ¬ value a + value b < 2 * value (rest a b c) := by
    have g : 2 * (value (rest a b c) : ℝ) ≤ (value a : ℝ) + (value b : ℝ) := by linarith
    exact not_lt.mpr (by exact_mod_cast g)
  simp [ac,md,l₁,l₂] at r
end CakeEdges

theorem cake_four_boundary_grid_obstruction :
    ¬ (CakeEdges.Move CakeEdges.second CakeEdges.third ∨
       CakeEdges.Move CakeEdges.third CakeEdges.fourth ∨
       CakeEdges.Move CakeEdges.fourth CakeEdges.second) := by
  rintro (h|h|h)
  · exact CakeEdges.blocked CakeEdges.test₁ h
  · exact CakeEdges.blocked CakeEdges.test₂ h
  exact CakeEdges.blocked CakeEdges.test₃ h
