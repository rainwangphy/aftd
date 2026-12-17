import AFTD.Prelude
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuCyclicPhaseRows
import AFTD.Kb.Tcs.LuOrthogonalAlphabetBound
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# lu_permutation_phase_bound

Topic: graphs   Node: 33c5116cf90d

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Matching coefficients and weighted Jacobi transfers. Experiments 65011, 65028, 65033, 65052.

Given a finite nonempty label space acted on by permutations indexed by nonzero field elements, the phase estimate for conductor d≥2 holds on any single label fiber, with the very same bound. Use the phase of the trace of the edge product modulo X^(d+1) and a fixed suffix of length ≥d−1.
-/

set_option maxHeartbeats 3200000
namespace LUPhase
open Finset Polynomial
variable {F : Type} [Field F] [Fintype F] {d : ℕ} {χ : F[X] → ℂ}

lemma showPrefix (hd : 2 ≤ d) {w : List F} {i : ℕ} (hw : w ∈ words F (d-1+i)) :
    ∃ (m : List F) (b : F) (u : List F), m ∈ words F (d-2) ∧ w=m++b::u := by
  obtain ⟨len,valid⟩ := mem.mp hw
  have h : d-2 < w.length := by omega
  have eq := List.take_append_drop (d-2) w
  cases e : w.drop (d-2) with
  | nil =>
    have l := congrArg List.length e
    rw [List.length_drop,List.length_nil] at l;omega
  | cons b u =>
    rw [e] at eq
    exact ⟨_,b,u,mem.mpr ⟨by rw [List.length_take,min_eq_left h.le],
      fun a ha => valid _ (List.mem_of_mem_take ha)⟩,eq.symm⟩

variable {Y : Type} [Fintype Y]
lemma roll (label : List F → Y) (act : F → Y → Y)
    (inj : ∀ a, a ≠ 0 → Function.Injective (act a))
    (cons : ∀ a w, label (a::w)=act a (label w))
    (hd : 2 ≤ d) (hc : primitive d χ) (n : ℕ) (fixed : List F)
    (hf : d-1 ≤ fixed.length) (f : List F → Y → ℂ) :
    ‖∑ w ∈ words F (d-1+n), f (w.take (d-1)) (label w)*χ (cycle (w++fixed))‖ ^ 2 ≤
      (↑(Nat.card F-1):ℝ)^(d-1)*(Nat.card F:ℝ)^n *
        ∑ v ∈ words F (d-1), ∑ y : Y, ‖f v y‖^2 := by
  classical
  induction n generalizing fixed f with
  | zero =>
    simp only [Nat.add_zero,pow_zero,mul_one]
    have v (w : List F) (hw : w ∈ words F (d-1)) :
        ‖f (w.take (d-1)) (label w)*χ (cycle (w++fixed))‖=‖f w (label w)‖ := by
      have l := (mem.mp hw).1
      have nz : w++fixed≠[] := by
        intro e;have h := congrArg List.length e;rw [List.length_append,List.length_nil] at h;omega
      rw [norm_mul,hc.1 _ (LUPhase.const _ nz),mul_one, List.take_of_length_le l.le]
    have z := norm_sum_le (words F (d-1)) (fun w => f (w.take (d-1)) (label w)*χ (cycle (w++fixed)))
    rw [sum_congr rfl v] at z
    refine (pow_le_pow_left₀ (norm_nonneg _) z 2).trans ?_
    have q := sq_sum_le_card_mul_sum_sq (s:=words F (d-1)) (f:=fun v => ‖f v (label v)‖)
    rw [size,Nat.cast_pow] at q
    refine q.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
    intro w _
    exact single_le_sum (f:=fun y => ‖f w y‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  | succ n ih =>
    have haveH (m : List F) (hm : m ∈ words F (d-2)) :=
      lu_cyclic_phase_rows hd hc fixed hf m (mem.mp hm).1 (mem.mp hm).2
    choose! H row orthogonal move using haveH
    let next := fun (m : List F) b (y : Y) => ∑ a ∈ alphabet F, f (a::m) (act a y)*H m a b
    let g := fun v : List F => next (v.take (d-2)) (v[d-2]?.getD 0)
    have read (m : List F) (hm : m ∈ words F (d-2)) (b : F) : g (m++[b])=next m b := by
      have l := (mem.mp hm).1
      dsimp only [g]
      rw [←l,List.take_left,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    have shift :
        (∑ w ∈ words F (d-1+n.succ), f (w.take (d-1)) (label w)*χ (cycle (w++fixed))) =
        ∑ w ∈ words F (d-1+n), g (w.take (d-1)) (label w)*χ (cycle (w++(fixed++[0]))) := by
      rw [show d-1+n.succ=d-1+n+1 by omega,sum_first,sum_comm]
      apply sum_congr rfl
      intro w hw
      obtain ⟨m,b,u,hm,rfl⟩ := showPrefix hd hw
      have ml := (mem.mp hm).1
      have take : (m++b::u).take (d-1)=m++[b] := by
        rw [show d-1=m.length+1 by omega,List.take_append]
        simp
      have take' (a : F) : (a::(m++b::u)).take (d-1)=a::m := by
        rw [show d-1=m.length+1 by omega,List.take_succ_cons,List.take_left]
      rw [take,read _ hm]
      unfold next
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro a _
      rw [take',cons,move m hm a b u,mul_assoc]
    have cost : (∑ v ∈ words F (d-1), ∑ y : Y, ‖g v y‖^2) ≤
        (Nat.card F:ℝ)*∑ v ∈ words F (d-1), ∑ y : Y, ‖f v y‖^2 := by
      rw [show d-1=d-2+1 by omega,sum_last,sum_first,sum_comm (s:=alphabet F),Finset.mul_sum]
      apply sum_le_sum
      intro m hm
      have ha (a : F) (ma : a ∈ alphabet F) : Function.Bijective (act a) :=
        Finite.injective_iff_bijective.mp (inj a (mem_erase.mp ma).1)
      have eq (a : F) (ma : a ∈ alphabet F) :
          (∑ y, ‖f (a::m) y‖^2) = ∑ y, ‖f (a::m) (act a y)‖^2 :=
        (Equiv.sum_comp (Equiv.ofBijective (act a) (ha a ma)) (fun y => ‖f (a::m) y‖^2)).symm
      rw [sum_congr rfl eq, sum_comm, sum_comm (s:=alphabet F),Finset.mul_sum]
      apply sum_le_sum
      intro y _
      have b := lu_orthogonal_alphabet_bound (alphabet F) (H m) (fun a => f (a::m) (act a y))
        (fun a _ => row m hm a) (fun a _ c _ => orthogonal m hm a c)
      rw [sum_congr rfl (fun z _ => congrArg (fun w : Y → ℂ => ‖w y‖^2) (read m hm z))]
      exact b
    rw [shift]
    refine (ih (fixed++[0]) (by simp;omega) g).trans ?_
    rw [pow_succ,←mul_assoc,mul_assoc _ (Nat.card F:ℝ)]
    exact mul_le_mul_of_nonneg_left cost (by positivity)
end LUPhase

open LUPhase Finset Polynomial Classical in
theorem lu_permutation_phase_bound {F Y : Type} [Field F] [Fintype F] [Fintype Y]
    {d L : ℕ} {χ : F[X] → ℂ} (hd : 2 ≤ d) (hl : d-1 ≤ L) (hc : primitive d χ)
    (fixed : List F) (hf : d-1 ≤ fixed.length)
    (label : List F → Y) (act : F → Y → Y)
    (inj : ∀ a, a ≠ 0 → Function.Injective (act a))
    (cons : ∀ a w, label (a::w)=act a (label w)) (y : Y) :
    ‖∑ w ∈ (words F L).filter (fun w => label w=y), χ (cycle (w++fixed))‖ ^ 2 ≤
      (↑(Nat.card F-1):ℝ)^(2*(d-1)) * (Nat.card F:ℝ)^(L-(d-1)) := by
  classical
  have t := roll label act inj cons hd hc (L-(d-1)) fixed hf
    (fun _ u => if u=y then 1 else 0)
  rw [Nat.add_sub_of_le hl] at t
  simp only [ite_mul,one_mul,zero_mul,←Finset.sum_filter] at t
  have e : (∑ u : Y, ‖(if u=y then (1:ℂ) else 0)‖^2)=1 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro u _ ne; simp [ne]
    simp
  rw [e,Finset.sum_const,nsmul_eq_mul,mul_one,size,Nat.cast_pow] at t
  rw [two_mul,pow_add]
  exact t.trans_eq (by ring)
