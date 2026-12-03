import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSevenCalendarsForSixPeriodReduction
import AFTD.Kb.Tcs.PinwheelCoverSchedulable

/-!
# pinwheel_labelled_calendar_local_gap_check

Topic: algorithms   Node: 06d033fbef1a

Provenance: helper lemma. Certificate verifier for OP-2742 and the 38 independently checked calendars in experiment 49205.

A finite labelled calendar defines an infinite covering schedule when its doubled word has no recurrence of a label inside the next p−1 positions and every requested period is at most the word length.
-/

section
set_option Elab.async false
set_option autoImplicit false
namespace PinwheelWord2742
/-- The next p(a)-1 letters must avoid a. -/
def clear {α : Type} [BEq α] (p : α→ℕ) : List α→Bool
  | [] => true
  | a::as => !(as.take (p a-1)).contains a && clear p as

theorem linear {α : Type} [DecidableEq α] (p : α→ℕ) (w : List α) (cert : clear p w=true)
    (i j : ℕ) (ij : i<j) (jl : j<w.length) (eq : w[i]=w[j]) : p w[i] ≤ j-i := by
  induction w generalizing i j with
  | nil => simp at jl
  | cons a as ih =>
    have hc : (!(as.take (p a-1)).contains a)=true ∧ clear p as=true := by
      simpa only [clear,Bool.and_eq_true] using cert
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero,List.getElem_cons_succ] at eq ⊢
        have ja : j<as.length := by simpa using jl
        by_contra! bad
        have jt : j<(as.take (p a-1)).length := by simp [List.length_take]; omega
        have mem := List.getElem_mem (l:=as.take (p a-1)) jt
        rw [List.getElem_take] at mem
        rw [←eq] at mem
        have no : a ∉ as.take (p a-1) := by simpa using hc.1
        exact no mem
      | succ i =>
        have jl' : j<as.length := by simpa using jl
        have hit := ih hc.2 i j (by omega) jl' (by simpa using eq)
        simpa using hit

theorem periodic {n : ℕ} (p : Fin n→ℕ) (w : List (Fin n)) (nonempty : 0<w.length)
    (bound : ∀i,p i≤w.length) (cert : clear p (w++w)=true) : pinwheel_cover_schedulable p := by
  let L:=w.length
  let word (i : Fin L) := w[i.val]
  apply SevenTemplates2742.periodic nonempty p word bound
  intro r d dp h
  let t:=r.val+d.val
  have high : t<(w++w).length := by simp [t,L] at *; omega
  have same : (w++w)[r.val] = (w++w)[t] := by
    rw [List.getElem_append_left (by exact r.isLt)]
    by_cases low : t<w.length
    · rw [List.getElem_append_left low]
      have e : (r+d).val=t := Nat.mod_eq_of_lt low
      simpa only [word,e] using h
    · rw [List.getElem_append_right (by omega)]
      have e : (r+d).val=t-w.length := by
        change t%w.length=t-w.length
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by simp at high;omega)]
      simpa only [word,e] using h
  have S:=linear p (w++w) cert r.val t (by dsimp [t];omega) high same
  rw [List.getElem_append_left (by exact r.isLt)] at S
  simpa [word,t] using S
end PinwheelWord2742
end

theorem pinwheel_labelled_calendar_local_gap_check {n : ℕ} (p : Fin n → ℕ) (w : List (Fin n)) (hw : 0 < w.length)
    (bound : ∀ i, p i ≤ w.length) (cert : PinwheelWord2742.clear p (w++w) = true) :
    pinwheel_cover_schedulable p := by
  exact PinwheelWord2742.periodic p w hw bound cert
