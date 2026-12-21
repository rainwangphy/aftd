import AFTD.Prelude
import AFTD.Kb.Tcs.LuRatioSubstitution
import AFTD.Kb.Tcs.LuPeriodicRatio
import AFTD.Kb.Tcs.C

/-!
# lu_five_double_ratio_obstruction

Topic: graphs   Node: 4f1bd4db3632

Provenance: helper lemma. Obstruction to repeated use of the length-three palindrome in lu_ratio_substitution for lu_five_ternary_runs, OP-3475, arXiv:2612.15984, Conjecture 1. Experiments #72208, #72210 and #72214.

Over the field of order five, expand each letter a to the triple k(1−a), ka, −k. Suppose the input has length at least two and the expanded word has nonzero weights and periodic ratios at one starting at x. Take the successive ratios from that recursion, expand them by the same rule with any second scale l, and suppose all resulting weights are nonzero. This second expansion has no periodic ratios at one for any starting value y.
-/

local instance luFiveRatioFact : Fact (Nat.Prime 5) := ⟨by decide⟩
namespace LUFiveRatio
abbrev K := ZMod 5

def triple (k a : K) := [k*(1-a), k*a, -k]
def stretch (k : K) (w : List K) := w.flatMap (triple k)

def read (x : K) : List K → List K
  | [] => []
  | c::l => let y := 1-c*x^3; y :: read y l

def ok (x : K) : List K → Bool
  | [] => true
  | c::l => x != 0 && c != 0 && ok (1-c*x^3) l

set_option maxHeartbeats 6000000 in
lemma pair : ∀ k l x y a b : K,
    let p := triple k a ++ triple k b
    (ok x p && ok y (stretch l (read x p))) = false := by
  decide +kernel

lemma ok_prefix (x : K) (u v : List K) (h : ok x (u++v)=true) : ok x u = true := by
  induction u generalizing x with
  | nil => rfl
  | cons c u ih =>
    simp only [List.cons_append,ok,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,ih _ h.2⟩

lemma read_prefix (x : K) (u v : List K) : ∃ r, read x (u++v) = read x u ++ r := by
  induction u generalizing x with
  | nil => exact ⟨read x v,rfl⟩
  | cons c u ih =>
    obtain ⟨r,e⟩ := ih (1-c*x^3)
    exact ⟨r, by simp only [List.cons_append,read,e]⟩

lemma ok_of_ratio {w : List K} {x z : K} (nz : ∀ a ∈ w, a≠0)
    (h : LUThick.Ratio 1 x w z) : ok x w = true := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨y,hy,hh⟩ := h
    have hc := nz c (by simp)
    have hx : x≠0 := left_ne_zero_of_mul (hy.symm ▸ hc : x*(1-y)≠0)
    have eq : 1-c*x^3 = y := by
      rw [←hy]
      exact (show ∀ s t : K, s ≠ 0 → 1-s*(1-t)*s^3=t by decide) x y hx
    simp only [ok,Bool.and_eq_true,bne_iff_ne,eq]
    exact ⟨⟨hx,hc⟩,ih (fun a ha => nz a (List.mem_cons_of_mem _ ha)) hh⟩

end LUFiveRatio

open LUFiveRatio

theorem lu_five_double_ratio_obstruction (k l x y : ZMod 5) (w : List (ZMod 5))
    (hw : 2 ≤ w.length)
    (nz : ∀ c ∈ LUFiveRatio.stretch k w, c≠0)
    (h : LUThick.Ratio 1 x (LUFiveRatio.stretch k w) x)
    (nz' : ∀ c ∈ LUFiveRatio.stretch l (LUFiveRatio.read x (LUFiveRatio.stretch k w)), c≠0) :
    ¬ LUThick.Ratio 1 y (LUFiveRatio.stretch l (LUFiveRatio.read x (LUFiveRatio.stretch k w))) y := by
  intro h'
  obtain ⟨a,b,r,rfl⟩ : ∃ a b r, w=a::b::r := by
    match w with
    | [] => simp at hw
    | [_] => simp at hw
    | a::b::r => exact ⟨_,_,_,rfl⟩
  have h₁ := ok_of_ratio nz h
  have h₂ := ok_of_ratio nz' h'
  have e : stretch k (a::b::r) = (triple k a ++ triple k b) ++ stretch k r := by
    simp [stretch]
  rw [e] at h₁ h₂
  obtain ⟨s,hs⟩ := read_prefix x (triple k a ++ triple k b) (stretch k r)
  rw [hs,stretch,List.flatMap_append] at h₂
  have hh := pair k l x y a b
  dsimp only at hh
  have hp : ok y (stretch l (LUFiveRatio.read x (triple k a ++ triple k b))) = true :=
    ok_prefix _ _ _ h₂
  rw [ok_prefix _ _ _ h₁,hp] at hh
  contradiction
