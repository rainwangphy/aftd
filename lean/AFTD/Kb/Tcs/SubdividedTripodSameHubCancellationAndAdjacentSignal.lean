import AFTD.Prelude

/-!
# subdivided_tripod_same_hub_cancellation_and_adjacent_signal

Topic: graphs   Node: 3b28a476e8d9

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

For the three arms of lengths 1, 2 and 4, replace every edge by the same positive number of edges. Four original degree-two sites give a nonzero signed relation among their single-hub rooted branch products over every commutative coefficient ring. The corresponding scaled sum of adjacent-hub products has an explicit factorization, nonzero at the integer activities in the computation. The theorem gives the transfer algebra at the actual branch ports.
-/

namespace RootedSubdivisionWitness
inductive Branch where
  | tip
  | one (x : Branch)
  | two (x y : Branch)
open Branch
def response {R : Type*} [CommRing R] (c t : R) : Branch → R
  | tip => c+t
  | one x => c+t*response c t x
  | two x y => c+t*response c t x*response c t y

def stem : ℕ → Branch → Branch
  | 0,x => x
  | k+1,x => one (stem k x)
def stretch (k : ℕ) : Branch → Branch
  | tip => stem k tip
  | one x => stem k (one (stretch k x))
  | two x y => stem k (two (stretch k x) (stretch k y))
def geom {R : Type*} [CommRing R] (t : R) : ℕ → R
  | 0 => 0
  | k+1 => 1+t*geom t k

private theorem transfer {R : Type*} [CommRing R] (c t : R) (k : ℕ) (b : Branch) :
    response c t (stem k b)=c*geom t k+t^k*response c t b := by
  induction k with
  | zero => simp [geom,stem]
  | succ k ih => simp only [geom,stem,response,ih,pow_succ]; ring

private theorem geom_step {R : Type*} [CommRing R] (t : R) (k : ℕ) : geom t (k+1)=geom t k+t^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    change 1+t*geom t (k+1)=(1+t*geom t k)+t^(k+1)
    rw [ih,pow_succ]; ring

theorem message {R : Type*} [CommRing R] (c t : R) (k : ℕ) (b : Branch) :
    response c t (stretch k b)=response (c*geom t (k+1)) (t^(k+1)) b := by
  induction b with
  | tip => simp only [stretch,transfer,response,geom_step,pow_succ]; ring
  | one x ih => simp only [stretch,transfer,response,ih,geom_step,pow_succ]; ring
  | two x y ih jh => simp only [stretch,transfer,response,ih,jh,geom_step,pow_succ]; ring

def arm2 := one tip
def arm3 := one arm2
def arm4 := one arm3
def hub12 := two tip arm2
def hub14 := two tip arm4
def ports : Fin 4 → Branch × Branch := ![(hub12,arm3),(hub14,tip),(one hub12,arm2),(one (one hub12),tip)]
def signSum {R : Type*} [CommRing R] (f : Fin 4 → R) := f 0-f 1-f 2+f 3

theorem root_and_ports {R : Type*} [CommRing R] (c t : R) :
    signSum (fun i => response c t (ports i).1*response c t (ports i).2)=0 ∧
    signSum (fun i => response c t (ports i).1+response c t (ports i).2)=
      -(t^2*(t+1)*(c+t-1)^2) := by
  constructor <;> simp [signSum,ports,hub12,hub14,arm2,arm3,arm4,response] <;> ring
end RootedSubdivisionWitness

open RootedSubdivisionWitness in
theorem subdivided_tripod_same_hub_cancellation_and_adjacent_signal {R : Type*} [CommRing R]
    (c t : R) (k : ℕ) :
    let P := fun b => response c t (stretch k b)
    let side := fun i : Fin 4 => P (ports i).1+P (ports i).2
    let root := fun i : Fin 4 => P (ports i).1*P (ports i).2
    signSum root=0 ∧
    signSum (fun i => 2*root i-c*side i)=
      c*(t^(k+1))^2*(t^(k+1)+1)*(c*geom t (k+1)+t^(k+1)-1)^2 := by
  dsimp only
  simp_rw [message]
  obtain ⟨eq,inc⟩:=root_and_ports (c*geom t (k+1)) (t^(k+1))
  refine ⟨eq,?_⟩
  simp only [signSum] at eq inc ⊢
  linear_combination 2*eq-c*inc
