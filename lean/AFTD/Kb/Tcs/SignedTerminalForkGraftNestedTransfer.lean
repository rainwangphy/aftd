import AFTD.Prelude

/-!
# signed_terminal_fork_graft_nested_transfer

Topic: graphs   Node: 30053cff3333

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4. Auxiliary statement for the nearest-layer rank approach.

Replacing every terminal of a core by the same two-arm fork and giving the two new terminals opposite signs multiplies the old two-time response by an explicit factor when the ordinary late response and total mass vanish. The identity is for the three classified exterior responses.
-/

open Finset Polynomial
namespace TerminalFork
variable {R : Type*} [CommRing R]

def anchor (s l : ℕ) (a b g d P L : R) : R :=
  (1+b*d^(s+l)+a*g^(s+l)) +
  (L-1)*(d^s+b*d^(s+l)+a*g^(s+l)) +
  (P-L)*g^s*(1+b*d^l+a*g^l)

def multiplier (s l : ℕ) (b g d : R) : R :=
  g^s-g^l+b*(g^s*d^l-g^l*d^s)

theorem change_tip (s l : ℕ) (a b g d P L : R) :
    anchor s l a b g d P L-anchor l s a b g d P L =
      multiplier s l b g d*(P-L)+(d^s-d^l)*(L-1) := by
  simp only [anchor,multiplier,Nat.add_comm l s,pow_add]; ring

def laterActivity (s l : ℕ) (b d : R) : R := (1+b*d^s)*(1+b*d^l)-1

def earlyActivity (s l : ℕ) (a b g d : R) : R :=
  (1+b*d^s+a*g^s)*(1+b*d^l+a*g^l)-(1+b*d^s)*(1+b*d^l)

def iterate (s l : ℕ) (F : R → R → R) (g d : R) : ℕ → R → R → R
  | 0,a,b => F a b
  | k+1,a,b => multiplier s l b g d *
      iterate s l F g d k (earlyActivity s l a b g d) (laterActivity s l b d)

end TerminalFork

open Finset TerminalFork in
theorem signed_terminal_fork_graft_nested_transfer {I R : Type*} [CommRing R]
    (T : Finset I) (w P L : I → R) (a b g d : R) (s l : ℕ)
    (zeroTotal : ∑ i∈T,w i=0) (zeroLate : ∑ i∈T,w i*L i=0) :
    (∑ i∈T,w i*(anchor s l a b g d (P i) (L i)-anchor l s a b g d (P i) (L i))) =
      multiplier s l b g d*(∑ i∈T,w i*P i) := by
  simp only [change_tip]
  calc
    _ = (multiplier s l b g d)*(∑ i∈T,w i*P i) +
        ((d^s-d^l)-multiplier s l b g d)*(∑ i∈T,w i*L i) -
        (d^s-d^l)*(∑ i∈T,w i) := by
      simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intro i _; ring
    _ = _ := by rw [zeroTotal,zeroLate]; ring
