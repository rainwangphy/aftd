import AFTD.Prelude
import AFTD.Kb.Physics.CradleResonantPhaseTrichotomy

/-!
# cradle_carrier_branch

Topic: classical_mechanics   Node: ebda14166131

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Compare the displacement from the negative boundary with the signed initial mismatch and the change in the total slope. Use the separation of d from both ends of the period for the other boundary. Make the side choice before quantifying over the slopes.

For τ in [0,1], H≥1, Q≥100H², J>0, d in [1/H,2−1/H], |K|≥4 and 0≤C≤1/Q, impose the trichotomy on |2τ−d|J and CJ. Put μ=(|2τ−d|+C)/(64H). Either QJ|2(τ+p)−d−Kt|≤1+2H whenever 0≤p≤t and |K|t≤HC, or 64HJμ≥Q and one common side works whenever 0≤p≤t and C/H≤|K|t≤HC. On the direct side |τ+p−d−Kt|+μ≤τ+p. On the reflected side |τ+p−d−Kt+1+t|+μ≤1+t−τ−p.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleBranch

lemma margin {r c H Q : ℝ} (pr : 0 ≤ r) (pc : 0 ≤ c)
    (ph : 1 ≤ H) (q : 100*H^2 ≤ Q) (h : Q*c ≤ r) :
    (r+c)/(64*H) + 2*(H*c) ≤ r := by
  have hq : 100*H ≤ Q := by nlinarith
  have hh : 100*(H*c) ≤ r := by linarith only [h,mul_le_mul_of_nonneg_right hq pc]
  have he : c ≤ H*c := le_mul_of_one_le_left pc ph
  have e : (r+c)/(64*H) ≤ (r+c)/64 := by
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  linarith

lemma reverse_margin {r c H Q : ℝ} (pr : 0 ≤ r) (pc : 0 ≤ c)
    (ph : 1 ≤ H) (q : 100*H^2 ≤ Q) (h : Q*r ≤ c) :
    (r+c)/(64*H) + r ≤ c/(2*H) := by
  have hq : 100*H ≤ Q := by nlinarith
  have hh : 100*(H*r) ≤ c := by linarith only [h,mul_le_mul_of_nonneg_right hq pr]
  have he : r ≤ H*r := le_mul_of_one_le_left pr ph
  have hp : 0 < H := by linarith
  field_simp
  linarith

end CradleBranch

theorem cradle_carrier_branch {τ d K C H Q J : ℝ} (pt : 0 ≤ τ) (st : τ ≤ 1)
    (ph : 1 ≤ H) (q : 100*H^2 ≤ Q) (pj : 0 < J)
    (pd : 1/H ≤ d) (sd : d ≤ 2-1/H) (pk : 4 ≤ |K|)
    (pc : 0 ≤ C) (sc : Q*C ≤ 1)
    (tri : (Q*(|2*τ-d| *J) ≤ 1 ∧ Q*(C*J) ≤ 1) ∨
      (Q ≤ |2*τ-d| *J ∧ Q*(C*J) ≤ |2*τ-d| *J) ∨
      (Q ≤ C*J ∧ Q*(|2*τ-d| *J) ≤ C*J)) :
    let μ := (|2*τ-d|+C)/(64*H)
    (∀ p t : ℝ, 0 ≤ p → p ≤ t → |K| *t ≤ H*C →
      Q*J*|2*(τ+p)-d-K*t| ≤ 1+2*H) ∨
    (Q ≤ 64*H*J*μ ∧
      ((∀ p t : ℝ, 0 ≤ p → p ≤ t → C/H ≤ |K| *t → |K| *t ≤ H*C →
        |τ+p-d-K*t|+μ ≤ τ+p) ∨
       (∀ p t : ℝ, 0 ≤ p → p ≤ t → C/H ≤ |K| *t → |K| *t ≤ H*C →
        |τ+p-d-K*t+(1+t)|+μ ≤ 1+t-(τ+p)))) := by
  intro μ
  let ρ := 2*τ-d
  have hp : 0 < H := by linarith
  have pq : 0 < Q := by nlinarith
  have aux (p t : ℝ) (a : 0 ≤ p) (b : p ≤ t) (up : |K| *t ≤ H*C) :
      |2*p-K*t| ≤ 2*(H*C) ∧ |K*t| ≤ H*C ∧ 4*t ≤ |K| *t := by
    have t0 : 0 ≤ t := a.trans b
    have hkt : |K*t| ≤ H*C := by rwa [abs_mul,abs_of_nonneg t0]
    have ht := mul_le_mul_of_nonneg_right pk t0
    refine ⟨?_,hkt,ht⟩
    rw [abs_le] at hkt ⊢
    constructor <;> linarith
  rcases tri with tiny|sep
  · left
    intro p t a b up
    have err := (aux p t a b up).1
    have e : |2*(τ+p)-d-K*t| ≤ |2*τ-d|+2*(H*C) := by
      rw [show 2*(τ+p)-d-K*t = (2*τ-d)+(2*p-K*t) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    linarith only [mul_le_mul_of_nonneg_left e (mul_pos pq pj).le,tiny.1,
      mul_le_mul_of_nonneg_left tiny.2 hp.le]
  right
  have pos : 0 ≤ |ρ| := abs_nonneg _
  have hρ : |ρ| ≤ 2 := by
    have : 0 < 1/H := by positivity
    unfold ρ; rw [abs_le]; constructor <;> linarith
  have cq : C ≤ 1 := by nlinarith [show 1 ≤ Q by nlinarith]
  have mc : μ + 2*(H*C) ≤ 1/H := by
    have hc : 100*H^2*C ≤ 1 := (mul_le_mul_of_nonneg_right q pc).trans sc
    change (|ρ|+C)/(64*H) + _ ≤ _
    field_simp
    linarith
  constructor
  · change Q ≤ 64*H*J*((|ρ|+C)/(64*H))
    rw [show 64*H*J*((|ρ|+C)/(64*H)) = |ρ| *J+C*J by field_simp]
    change (Q ≤ |ρ| *J ∧ _) ∨ _ at sep
    rcases sep with h|h <;> linarith only [h.1,mul_nonneg pos pj.le,mul_nonneg pc pj.le]
  have dir : (∀ p t : ℝ, 0 ≤ p → p ≤ t → C/H ≤ |K| *t → |K| *t ≤ H*C →
        μ ≤ ρ+(2*p-K*t)) ∨
      (∀ p t : ℝ, 0 ≤ p → p ≤ t → C/H ≤ |K| *t → |K| *t ≤ H*C →
        ρ+(2*p-K*t) ≤ -μ) := by
    rcases sep with h|h
    · have h' : Q*C ≤ |ρ| := le_of_mul_le_mul_right (by rw [mul_assoc]; exact h.2) pj
      have hh : μ + 2*(H*C) ≤ |ρ| := CradleBranch.margin pos pc ph q h'
      rcases le_total 0 ρ with e|e
      · rw [abs_of_nonneg e] at hh
        left; intro p t a b _ up
        linarith only [hh,(abs_le.mp (aux p t a b up).1).1]
      · rw [abs_of_nonpos e] at hh
        right; intro p t a b _ up
        linarith only [hh,(abs_le.mp (aux p t a b up).1).2]
    · have h' : Q*|ρ| ≤ C := le_of_mul_le_mul_right (by rw [mul_assoc]; exact h.2) pj
      have hh : μ + |ρ| ≤ C/(2*H) := CradleBranch.reverse_margin pos pc ph q h'
      rw [show C/(2*H)=C/H/2 by ring] at hh
      rcases le_total K 0 with e|e
      · left; intro p t a b lo _
        rw [abs_of_nonpos e] at lo
        linarith only [lo,hh,neg_le_abs ρ,a,div_nonneg pc hp.le]
      · right; intro p t a b lo up
        have ht := (aux p t a b up).2.2
        rw [abs_of_nonneg e] at ht lo
        linarith only [lo,hh,le_abs_self ρ,ht,b]
  unfold ρ at dir
  rcases dir with h|h
  · left; intro p t a b lo up
    obtain ⟨_,ht,_⟩ := aux p t a b up
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith only [h p t a b lo up,pd,mc,abs_le.mp ht,
      mul_nonneg hp.le pc]
  · right; intro p t a b lo up
    obtain ⟨_,ht,he⟩ := aux p t a b up
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith only [h p t a b lo up,sd,mc,abs_le.mp ht,he,up,a,b,mul_nonneg hp.le pc]
