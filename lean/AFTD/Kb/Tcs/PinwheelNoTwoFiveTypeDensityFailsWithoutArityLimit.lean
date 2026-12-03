import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pinwheel_no_two_five_type_density_fails_without_arity_limit

Topic: algorithms   Node: 959d02a90426

Provenance: helper lemma. Direct application of the window-doubling obstruction in arXiv:2612.00099, Section 4. AFTD experiment 49211.

Eight agents with periods 3,3,4,7,13,25,49,97 exceed 869/720 and cannot cover 192 consecutive slots. Thus a uniform five-type density guarantee for minimum period three must retain some restriction on the number of distinct periods.
-/

section
set_option Elab.async false
set_option autoImplicit false
namespace PinwheelBlock2742

def front {n : ℕ} (a : ℕ) (p : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.cons (α:=fun _ => ℕ) a p

def Block {n : ℕ} (p : Fin n → ℕ) (L : ℕ) : Prop :=
  ∀f : ℕ → Fin n, ¬ (∀t u : ℕ,t<u → u<L → f t=f u → p (f t)≤u-t)

theorem hit {n L a : ℕ} (hn : 0<n) (p : Fin n → ℕ) (b : Block p L)
    (f : ℕ → Fin (n+1)) (s : ℕ)
    (valid : ∀t u : ℕ,t<u → u<L → f (s+t)=f (s+u) → front a p (f (s+t)) ≤ u-t) :
    ∃j,j<L ∧ f (s+j)=0 := by
  by_contra! miss
  let g (t : ℕ) : Fin n := if h : f (s+t)=0 then ⟨0,hn⟩ else (f (s+t)).pred h
  have sg (t : ℕ) (h : t<L) : (g t).succ=f (s+t) := by simp [g,miss t h]
  apply b g
  intro t u tu ul eq
  have e := congrArg Fin.succ eq
  rw [sg t (by omega),sg u ul] at e
  have h:=valid t u tu ul e
  rwa [←sg t (by omega),front,Fin.cons_succ] at h

theorem grow {n L : ℕ} (hn : 0<n) (p : Fin n → ℕ) (b : Block p L) :
    Block (front (L+1) p) (2*L) := by
  intro f ok
  have win (s : ℕ) (endOK : s+L≤2*L) : ∃j,j<L ∧ f (s+j)=0 := by
    apply hit (a:=L+1) hn p b f s
    intro t u lt ul same
    have h:=ok (s+t) (s+u) (by omega) (by omega) same
    rwa [show s+u-(s+t)=u-t by omega] at h
  obtain ⟨i,il,eq⟩:=win 0 (by omega)
  rw [zero_add] at eq
  obtain ⟨j,jl,eq'⟩:=win (i+1) (by omega)
  have h:=ok i (i+1+j) (by omega) (by omega) (eq.trans eq'.symm)
  rw [eq,front,Fin.cons_zero] at h
  omega

theorem two_threes : Block (fun _ : Fin 2 => 3) 3 := by
  intro f ok
  have pair {i j : ℕ} (h : i<j) (k : j<3) : f i≠f j := by
    intro eq; have ne := ok i j h k eq; change 3 ≤ j-i at ne; omega
  have a:=pair (i:=0) (j:=1) (by decide) (by decide)
  have b:=pair (i:=0) (j:=2) (by decide) (by decide)
  have c:=pair (i:=1) (j:=2) (by decide) (by decide)
  have aa:=(f 0).isLt
  have bb:=(f 1).isLt
  have cc:=(f 2).isLt
  have conv {x y : Fin 2} (h : x≠y) : x.val≠y.val := fun e=>h (Fin.ext e)
  have e1:=conv a;have e2:=conv b;have e3:=conv c
  omega

def base : Fin 2 → ℕ := fun _ => 3
def p3 := front 4 base
def p4 := front 7 p3
def p5 := front 13 p4
def p6 := front 25 p5
def p7 := front 49 p6
def p8 := front 97 p7

theorem bad : ¬ pinwheel_cover_schedulable p8 := by
  have h3 : Block p3 6 := grow (by decide) base two_threes
  have h4 : Block p4 12 := grow (by decide) p3 h3
  have h5 : Block p5 24 := grow (by decide) p4 h4
  have h6 : Block p6 48 := grow (by decide) p5 h5
  have h7 : Block p7 96 := grow (by decide) p6 h6
  have h8 : Block p8 192 := grow (by decide) p7 h7
  rintro ⟨f,h⟩
  exact h8 f (fun t u tu _ eq=>h t u tu eq)

theorem example_bound : ∃(a : Fin 8 → ℕ), (∀i,3≤a i) ∧
    (Finset.univ.image a).card=7 ∧ (869:ℝ)/720 < ∑i,(1:ℝ)/a i ∧ ¬pinwheel_cover_schedulable a := by
  refine ⟨p8,by decide +kernel,by decide +kernel,?_,bad⟩
  norm_num [Fin.sum_univ_succ,p8,p7,p6,p5,p4,p3,base,front]

end PinwheelBlock2742
end

theorem pinwheel_no_two_five_type_density_fails_without_arity_limit  : ∃ a : Fin 8 → ℕ, (∀ i, 3 ≤ a i) ∧ (Finset.univ.image a).card = 7 ∧
    (869 : ℝ)/720 < ∑ i, (1 : ℝ)/a i ∧ ¬ pinwheel_cover_schedulable a := by
  exact PinwheelBlock2742.example_bound
