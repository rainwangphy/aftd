import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverIntegerFoldingPotential
import AFTD.Kb.Tcs.PinwheelScaleNineCalendarCapacities
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Weight

/-!
# pinwheel_scale_nine_cover_box_check

Topic: algorithms   Node: 3d044a50b4a8

Provenance: helper lemma. Scale-nine covering certificate for OP-2742, arXiv:2612.00099, Conjecture 8.1. Independently checked in AFTD experiment 49258.

Check a binary partition certificate for all sorted n-agent instances with periods between three and eighteen. A valid leaf either has insufficient scale-nine weight and maximum-period potential, or has a recorded calendar for its hardest corner.
-/

section
set_option autoImplicit false
namespace PinwheelBoxes2742
open PinwheelIntegerFold

def unit : ℕ := 232792560
def bill (d : ℕ) := (unit+d-1)/d
def den (a : ℕ) := if 9 < a then a-1 else a
def highest {n : ℕ} (a : Fin n→ℕ) := Finset.univ.sup a
def budget {n : ℕ} (a : Fin n→ℕ) := (∑i,bill (den (a i)))+bill (max 9 (highest a-1))
def small {n : ℕ} (a : Fin n→ℕ) : Bool := budget a * 24480 < 30221 * unit
def threshold : ℚ := 30221/24480

theorem billed (d : ℕ) (hd : 0 < d) : (1:ℚ)/d ≤ (bill d:ℚ)/unit := by
  let n:=unit+d-1
  have h:=Nat.mod_add_div n d
  have m:=Nat.mod_lt n hd
  have t : unit ≤ bill d*d := by dsimp [bill,n] at *; rw [Nat.mul_comm] at h; omega
  apply (div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num [unit] : (0:ℚ) < unit)).mpr
  rw [one_mul];exact_mod_cast t

theorem budget_upper {n : ℕ} (a lo : Fin n→ℕ) (pos : ∀i,3 ≤ lo i) (le : ∀i,lo i ≤ a i) :
    score 9 (bagOf a) ≤ (budget lo:ℚ)/unit := by
  have totalEq : total 9 (bagOf a) = ∑i,weight 9 (a i) := by
    simp only [total,bagOf,Multiset.map_map,Finset.sum]
    rfl
  have each (i) : weight 9 (a i) ≤ (bill (den (lo i)):ℚ)/unit := by
    have dl : 0 < den (lo i) := by have h:=pos i; unfold den; split <;> omega
    have cmp : den (lo i) ≤ den (a i) := by have h:=le i; unfold den; split <;> split <;> omega
    apply le_trans _ (billed _ dl)
    change (1:ℚ)/((den (a i)):ℚ) ≤ 1/((den (lo i)):ℚ)
    exact one_div_le_one_div_of_le (by exact_mod_cast dl) (by exact_mod_cast cmp)
  have high : highest lo ≤ peak (bagOf a) := by
    apply Finset.sup_le
    intro i _
    have mem : a i∈bagOf a := Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩
    exact (le i).trans (Finset.le_sup (f:=id) (Multiset.mem_toFinset.mpr mem))
  have last : pot 9 (peak (bagOf a)) ≤ (bill (max 9 (highest lo-1)):ℚ)/unit :=
    (pot_le (by decide) high).trans (billed _ (by omega))
  unfold score
  rw [totalEq]
  calc
    _ ≤ (∑i, (bill (den (lo i)):ℚ)/unit) + (bill (max 9 (highest lo-1)):ℚ)/unit :=
      add_le_add (Finset.sum_le_sum (fun i _=>each i)) last
    _ = _ := by simp [budget,Finset.sum_div,add_div]

theorem below {n : ℕ} (lo : Fin n→ℕ) (h : small lo=true) : (budget lo:ℚ)/unit < threshold := by
  have t : budget lo*24480 < 30221*unit := of_decide_eq_true h
  unfold threshold
  apply (div_lt_div_iff₀ (by norm_num [unit] : (0:ℚ) < unit) (by norm_num)).mpr
  exact_mod_cast t

inductive Cert where
  | small
  | word (id : ℕ)
  | cut (idx mid : ℕ) (left right : Cert)

def fits {n : ℕ} (hi : Fin n→ℕ) (cap : List ℕ) : Bool :=
  if h : cap.length ≤ n then decide (∀j : Fin cap.length, hi (Fin.castLE h j) ≤ cap.get j) else false

def upper {n : ℕ} (hi : Fin n→ℕ) (idx m : ℕ) (j : Fin n) := if j.val ≤ idx then min (hi j) m else hi j
def lower {n : ℕ} (lo : Fin n→ℕ) (idx m : ℕ) (j : Fin n) := if idx ≤ j.val then max (lo j) (m+1) else lo j

def verify {n : ℕ} (lookup : ℕ→Option (List ℕ)) (lo hi : Fin n→ℕ) : Cert→Bool
  | .small => small lo
  | .word id => match lookup id with | none => false | some cap => fits hi cap
  | .cut idx m left right =>
      decide (idx < n) && verify lookup lo (upper hi idx m) left && verify lookup (lower lo idx m) hi right

theorem sound {n : ℕ} (lookup : ℕ→Option (List ℕ))
    (words : ∀id cap,lookup id=some cap → pinwheel_cover_schedulable cap.get)
    (a : Fin n→ℕ) (mono : Monotone a) (target : threshold ≤ score 9 (bagOf a))
    (tree : Cert) (lo hi : Fin n→ℕ) (pos : ∀i,3 ≤ lo i) (bot : ∀i,lo i ≤ a i) (top : ∀i,a i ≤ hi i)
    (cert : verify lookup lo hi tree=true) : pinwheel_cover_schedulable a := by
  induction tree generalizing lo hi with
  | small => exact (not_lt_of_ge target ((budget_upper a lo pos bot).trans_lt (below lo cert))).elim
  | word id =>
    cases h : lookup id with
    | none => simp [verify,h] at cert
    | some cap =>
      have fit : fits hi cap=true := by simpa [verify,h] using cert
      unfold fits at fit
      split at fit
      next size =>
        have comp:=of_decide_eq_true fit
        refine PinwheelAlternate.transport (a:=cap.get) (b:=a) (Fin.castLE size) ?_ ?_ (words id cap h)
        · intro i j e; exact Fin.ext (congrArg (fun k : Fin n=>k.val) e)
        · intro j; exact (top _).trans (comp j)
      next => contradiction
  | cut idx mid left right il ir =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at cert
    let i : Fin n := ⟨idx,cert.1.1⟩
    by_cases h : a i ≤ mid
    · apply il lo (upper hi idx mid) pos bot _ cert.1.2
      intro j; unfold upper; split
      next le => exact le_min (top j) ((mono (show j ≤ i from le)).trans h)
      next => exact top j
    · apply ir (lower lo idx mid) hi _ _ top cert.2
      · intro j; unfold lower; split <;> have z:=pos j <;> omega
      · intro j; unfold lower; split
        next le => exact max_le (bot j) ((Nat.lt_of_not_ge h).trans_le (mono (show i ≤ j from le)))
        next => exact bot j

end PinwheelBoxes2742
end

def pinwheel_scale_nine_cover_box_check (n : ℕ) (tree : PinwheelBoxes2742.Cert) : Bool := PinwheelBoxes2742.verify (n:=n) pinwheel_scale_nine_calendar_capacities (fun _=>3) (fun _=>18) tree
