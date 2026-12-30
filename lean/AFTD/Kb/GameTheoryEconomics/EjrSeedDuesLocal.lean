import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_dues_local

Topic: social_choice   Node: dcf13eb747fe

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. An approach to ejr_prepaid_schemes_exist that prices unsupported demands before making repairs. Uses the disjoint mark method and a separate reserve for remaining seed hits.

For the threshold repair policy, a voter with room indicators d and u satisfying the seed and eligibility conditions has a price and a balance satisfying both local bounds. Here d is the seed indicator, u the indicator of eligibility for ordinary JR.
-/

set_option maxHeartbeats 1200000
namespace EJRDues
open EJRThree EJRPrepaid Finset
def fee (t d u h : ℕ) := if d=1 ∨ (u=1 ∧ h=t) then t else t-1
def value (t d u h : ℕ) :=
  if d=1 then t*h else t+(1-u)+(t-1)*min h (t+1-u)
def cash (t d u h : ℕ) := (t-1)*value t d u h + t*d*h
def full (t d m : ℕ) := if m=1 then t+1 else 1+2*d
end EJRDues
open EJRDues EJRThree EJRPrepaid Finset

theorem ejr_seed_dues_local {t d u h : ℕ}
    (ht : 4 ≤ t) (cap : h ≤ t+1) (mix : d+u ≤ 1) (lower : 1 ≤ h+u) :
    fee t d u h ≤ t ∧ value t d u h ≤ t*(1+h) ∧
    value t d u h + fee t d u h*(t+1-h-u) + t*u ≤ t*(1+t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  have eq : 4+k-1=3+k := by omega
  rcases (show d=1 ∧ u=0 ∨ d=0 ∧ u=0 ∨ d=0 ∧ u=1 by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [value,fee]
    nlinarith only [congrArg (fun j => (4+k)*j) (Nat.sub_add_cancel cap)]
  · simp [value,fee,eq,min_eq_left cap]
    have h1 : 1 ≤ h := by omega
    constructor <;> nlinarith only [h1,congrArg (fun j => (3+k)*j) (Nat.sub_add_cancel cap)]
  rcases lt_trichotomy h (4+k) with l|rfl|l
  · have e : 4+k+1-h-1+h=4+k := by omega
    simp [value,fee,l.ne,eq,min_eq_left l.le]
    constructor <;> nlinarith only [Nat.zero_le h,congrArg (fun j => (3+k)*j) e]
  · simp [value,fee,eq]
    constructor <;> nlinarith
  have hh : h=4+k+1 := by omega
  subst h
  simp [value,fee,eq]
  constructor <;> nlinarith
