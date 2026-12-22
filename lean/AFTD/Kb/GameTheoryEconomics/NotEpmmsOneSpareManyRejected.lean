import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight

/-!
# not_epmms_one_spare_many_rejected

Topic: fair_division   Node: 0eaa0cabf7c9

Provenance: original. Related work: OP-3130, experiment 72305, testing the extension of epmms_empty_slot_restores to many rejected bundles in the four-type count formulation of epmms_failure_iff_double_split. Compare arXiv:2612.06515 Appendix A.

In the count model with item values 10, 9, 6 and 3, the following universal implication is false. For every batch a and every two lists of batches R and P, let y be add a (total (R ++ P)) and let k be R.length + P.length + 1 (one spare slot). Suppose that for every b in R, admits b y k is false, meaning b itself cannot be accepted in pool y with k other slots. Suppose also that for every b in P, safe a b holds, meaning the pairwise comparison for a toward b passes. The implication would conclude that admits a y k holds. The theorem negates that universal statement. The predicate safe uses the additive double-split test. The predicate admits requires the pool left after taking the indicated batch to be partitioned into exactly k slots each passing that test for the indicated batch.
-/

set_option maxHeartbeats 2500000
namespace E3130.CountSpare

structure Batch where
  t : ℕ
  n : ℕ
  s : ℕ
  r : ℕ
deriving DecidableEq

def val (a : Batch) := 10*a.t + 9*a.n + 6*a.s + 3*a.r
def wt (a : Batch) := 2*a.t + 2*a.n + 2*a.s + a.r
def fits (a b : Batch) := a.t ≤ b.t ∧ a.n ≤ b.n ∧ a.s ≤ b.s ∧ a.r ≤ b.r
def add (a b : Batch) : Batch := ⟨a.t+b.t,a.n+b.n,a.s+b.s,a.r+b.r⟩
def total : List Batch → Batch
  | [] => ⟨0,0,0,0⟩
  | a :: l => add a (total l)

def safe (a b : Batch) :=
  ∀ v w, fits v a → fits w b → val v < val w → val b - val w ≤ val a - val v

def admits (a y : Batch) (k : ℕ) :=
  ∃ l : List Batch, l.length = k ∧ add a (total l) = y ∧ ∀ b ∈ l, safe a b

def one : Batch := ⟨1,0,0,0⟩
def two : Batch := ⟨2,0,0,0⟩
def mid : Batch := ⟨0,1,1,1⟩

lemma one_safe : safe one two := by
  rintro ⟨t,n,s,r⟩ ⟨i,j,k,l⟩ h g lt
  simp only [one,two,fits,val] at *
  omega

lemma cost (b : Batch) (h : safe one b) : wt b ≤ 4 := by
  have aux (w : Batch) (f : fits w b) (p : 0 < val w) : val b ≤ 10 + val w := by
    have q := h ⟨0,0,0,0⟩ w (by simp [fits,one]) f p
    change val b - val w ≤ 10 at q
    omega
  by_cases r : 0 < b.r
  · have q := aux ⟨0,0,0,1⟩ (by simp only [fits]; omega) (by decide)
    simp only [val,wt] at q ⊢
    omega
  by_cases s : 0 < b.s
  · have q := aux ⟨0,0,1,0⟩ (by simp only [fits]; omega) (by decide)
    simp only [val,wt] at q ⊢
    omega
  by_cases n : 0 < b.n
  · have q := aux ⟨0,1,0,0⟩ (by simp only [fits]; omega) (by decide)
    simp only [val,wt] at q ⊢
    omega
  by_cases t : 0 < b.t
  · have q := aux ⟨1,0,0,0⟩ (by simp only [fits]; omega) (by decide)
    simp only [val,wt] at q ⊢
    omega
  unfold wt
  omega

lemma weight (l : List Batch) (h : ∀ b ∈ l, safe one b) : wt (total l) ≤ 4*l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    have q := cost b (h _ (by simp))
    have p := ih (fun z hz => h z (by simp [hz]))
    simp only [total,add,wt,List.length_cons] at q p ⊢
    omega

lemma count (l : List Batch) (h : ∀ b ∈ l, safe mid b) : (total l).t ≤ l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    have q : b.t ≤ 1 := by
      by_contra! z
      have u := h b (by simp) ⟨0,1,0,0⟩ one (by simp [fits,mid])
        (by simp only [fits,one]; omega) (by decide)
      simp only [val,mid,one] at u
      omega
    have p := ih (fun z hz => h z (by simp [hz]))
    simp only [total,add,List.length_cons]
    omega
end E3130.CountSpare
open E3130.CountSpare

theorem not_epmms_one_spare_many_rejected :
    ¬ (∀ (a : Batch) (R P : List Batch),
      let y := add a (total (R ++ P))
      let k := R.length + P.length + 1
      (∀ b ∈ R, ¬ admits b y k) → (∀ b ∈ P, safe a b) → admits a y k) := by
  intro all
  let T : Batch := ⟨13,5,5,5⟩
  have bad : ¬ E3130.CountSpare.admits E3130.CountSpare.mid T 12 := by
    rintro ⟨l,hl,eq,h⟩
    have q := E3130.CountSpare.count l h
    have p := congrArg Batch.t eq
    change 0 + (E3130.CountSpare.total l).t = 13 at p
    omega
  have good : E3130.CountSpare.admits E3130.CountSpare.one T 12 := by
    apply all E3130.CountSpare.one (List.replicate 5 E3130.CountSpare.mid) (List.replicate 6 E3130.CountSpare.two)
    · intro b hb
      have e : b = E3130.CountSpare.mid := (List.mem_replicate.mp hb).2
      subst b
      exact bad
    intro b hb
    have e : b = E3130.CountSpare.two := (List.mem_replicate.mp hb).2
    subst b
    exact E3130.CountSpare.one_safe
  obtain ⟨l,hl,eq,h⟩ := good
  have q := E3130.CountSpare.weight l h
  have p := congrArg E3130.CountSpare.wt eq
  change E3130.CountSpare.wt (E3130.CountSpare.add E3130.CountSpare.one (E3130.CountSpare.total l)) = 51 at p
  change 2*(1 + (total l).t) + 2*(0 + (total l).n) + 2*(0 + (total l).s) + (0 + (total l).r) = 51 at p
  unfold E3130.CountSpare.wt at q
  omega
