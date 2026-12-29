import AFTD.Prelude

/-!
# flat_observable_walk_two_obstruction

Topic: quantum   Node: 606353d8fbd9

Provenance: original. Related work: Original counterexample to iterating the induced signal construction on four-qubit Pauli supports for OP-4066. Found by two modulated coset switches in experiment 89796. The partial Fourier skew condition on the adjusted indicator corresponds to the Pauli test of https://arxiv.org/abs/2610.36076 .

There exists a function s from natural numbers to natural numbers taking only values 0 and 1, with s(0)=0 and sum 119 on 0 through 255, such that skew(s,7) holds and for no integer t does skew(walks(s),t) hold. For any function f on natural numbers set folded(f,a,b) equal to the sum over x from 0 through 15 of f(16a+x) times (−1) to the parity of the bitwise intersection of b and x. Here skew(f,t) means that for all natural numbers a,b less than 16, folded(f,a,b)+folded(f,b,a) equals t times the number of zeros in the pair (a,b). For a natural number d put V_d={0≤x<256 : s(x)=s(x XOR d)=1}. Then walks(s,d) is the sum over x in V_d of the square of the sum over y in V_d of s(x XOR y).
-/

namespace FlatFold

def overlap (s : Nat → Nat) (d : Nat) : List Nat :=
  (List.range 256).filter fun x => s x == 1 && s (x ^^^ d) == 1

def walks (s : Nat → Nat) (d : Nat) : Nat :=
  let v := overlap s d
  (v.map fun x => ((v.map fun y => s (x ^^^ y)).sum)^2).sum

def sign (b x : Nat) : Int :=
  let t := b &&& x
  if (t ^^^ (t >>> 1) ^^^ (t >>> 2) ^^^ (t >>> 3)) % 2 = 0 then 1 else -1

def folded (s : Nat → Nat) (a b : Nat) : Int :=
  ((List.range 16).map fun x => sign b x * (s (16*a+x) : Int)).sum

def skew (s : Nat → Nat) (t : Int) : Prop :=
  ∀ a b : Nat, a < 16 → b < 16 →
    folded s a b + folded s b a =
      (if a = 0 then t else 0) + (if b = 0 then t else 0)

def support (x : Nat) : Nat :=
  (0xc33c96690afafaf533cc6699afa0a0503c3c696950a0a0af333366660a0505f4 >>> x) % 2

set_option maxHeartbeats 2500000
set_option maxRecDepth 10240

theorem balanced : skew support 7 := by
  have h : ((List.range 16).all fun a =>
      (List.range 16).all fun b =>
        (folded support a b + folded support b a ==
          (if a = 0 then 7 else 0) + (if b = 0 then 7 else 0))) = true := by decide +kernel
  intro a b ha hb
  simpa using List.all_eq_true.mp
    (List.all_eq_true.mp h a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)

theorem imbalance : folded (walks support) 4 4 = -2048 := by
  decide +kernel

end FlatFold

theorem flat_observable_walk_two_obstruction :
    ∃ s : Nat → Nat, s 0 = 0 ∧ (∀ i : Nat, s i ≤ 1) ∧
      ((List.range 256).map s).sum = 119 ∧ FlatFold.skew s 7 ∧ ¬ ∃ t : Int, FlatFold.skew (FlatFold.walks s) t := by
  refine ⟨FlatFold.support, by decide +kernel, fun i => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)),
    by decide +kernel, FlatFold.balanced, ?_⟩
  rintro ⟨t,h⟩
  have g := h 4 4 (by decide) (by decide)
  rw [FlatFold.imbalance] at g
  simp at g
