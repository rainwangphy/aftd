import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFoldClockClosure

/-!
# condorcet_clock_convex_extension

Topic: social_choice   Node: cadada0f8d50

Provenance: helper lemma. OP-4157, IN-2587. Obstruction to the particular fold certificate for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The mixture in 74479 and the cumulative arithmetic in 74506 are described in state/campaigns/condorcet_four_tools/floor_laws.md.

If a family of finite clock distributions obeys the unary and independent four-branch approximation inequalities for every unit Lipschitz test, and the stated lower bound on the expected minimum, then its real convex hull obeys the same inequalities.
-/

open FoldLaw Finset
set_option maxHeartbeats 3400000
set_option maxRecDepth 2300
noncomputable section
namespace ClockConvex
variable {N : ℕ}
abbrev V (N : ℕ) := C N → ℝ
abbrev Exp (N : ℕ) := V N → ℝ

lemma lin (u v : V N) (a b : ℝ) (g : V N) :
    E (a • u + b • v) g = a * E u g + b * E v g := by
  simp only [E,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i hi => by ring

lemma funlin (μ : V N) (a b : ℝ) (f g : V N) :
    E μ (fun i => a*f i+b*g i) = a*E μ f+b*E μ g := by
  simp only [E,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i hi => by ring

def prob (μ : V N) := (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1
lemma probConvex : Convex ℝ {μ : V N | prob μ} := by
  intro u hu v hv a b ha hb s
  change prob u at hu
  change prob v at hv
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,hu.2,hv.2,mul_one,s]

def ok (A : Set (V N)) (L : Exp N) :=
  ∃ v ∈ A, ∀ g, Lip g → |E v g-L (G g)| ≤ 2/(N:ℝ)
def good (A : Set (V N)) (L : Exp N) :=
  5002/10000 - 1/(N:ℝ) ≤ L x ∧ ok A L

lemma okConvex (A : Set (V N)) (cv : Convex ℝ A) : Convex ℝ {L | ok A L} := by
  intro L hL K hK a b ha hb s
  obtain ⟨u,hu,gu⟩ := hL
  obtain ⟨v,hv,gv⟩ := hK
  refine ⟨_,cv hu hv ha hb s,?_⟩
  intro g hg
  obtain ⟨p,q⟩ := abs_le.mp (gu g hg)
  obtain ⟨r,t⟩ := abs_le.mp (gv g hg)
  rw [lin,abs_le]
  change -(2/(N:ℝ)) ≤ a*E u g + b*E v g - (a*L (G g)+b*K (G g)) ∧
    a*E u g + b*E v g - (a*L (G g)+b*K (G g)) ≤ 2/(N:ℝ)
  have eq := congrArg (fun d => d*(2/(N:ℝ))) s
  constructor
  · linarith only [eq,mul_le_mul_of_nonneg_left p ha,mul_le_mul_of_nonneg_left r hb]
  · linarith only [eq,mul_le_mul_of_nonneg_left q ha,mul_le_mul_of_nonneg_left t hb]

lemma goodConvex (A : Set (V N)) (cv : Convex ℝ A) : Convex ℝ {L | good A L} := by
  intro L hL K hK a b ha hb s
  change good A L at hL
  change good A K at hK
  refine ⟨?_,okConvex A cv hL.2 hK.2 ha hb s⟩
  change 5002/10000-1/(N:ℝ) ≤ a*L x+b*K x
  have eq := congrArg (fun d => d*(5002/10000-1/(N:ℝ))) s
  linarith only [eq,mul_le_mul_of_nonneg_left hL.1 ha,mul_le_mul_of_nonneg_left hK.1 hb]

def at4 (p q r s : V N) : Exp N := fun g =>
  E p fun i => E q fun j => E r fun k => E s fun l => g (min (min i j) (min k l))

lemma lift (A : Set (V N)) (P : Exp N → Prop) (hp : Convex ℝ {L | P L})
    (f : V N → Exp N)
    (l : ∀ u v a b g, f (a • u + b • v) g = a*f u g+b*f v g)
    (h : ∀ u ∈ A, P (f u)) : ∀ u ∈ convexHull ℝ A, P (f u) := by
  have cv : Convex ℝ {u | P (f u)} := by
    intro u hu v hv a b ha hb s
    change P (f _)
    have e : f (a • u+b • v) = a • f u+b • f v := funext (l u v a b)
    rw [e]
    exact hp (show f u ∈ {L | P L} from hu) (show f v ∈ {L | P L} from hv) ha hb s
  exact fun u hu => convexHull_min (fun x hx => h x hx) cv hu

lemma lift4 {A : Set (V N)} (P : Exp N → Prop) (cv : Convex ℝ {L | P L})
    (h : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, P (at4 p q r s)) :
    ∀ p ∈ convexHull ℝ A, ∀ q ∈ convexHull ℝ A, ∀ r ∈ convexHull ℝ A,
      ∀ s ∈ convexHull ℝ A, P (at4 p q r s) := by
  intro p hp q hq r hr s hs
  refine lift A P cv (fun p' => at4 p' q r s) ?_ ?_ p hp
  · intro u v a b g
    unfold at4
    rw [lin]
  intro p hp
  refine lift A P cv (fun q' => at4 p q' r s) ?_ ?_ q hq
  · intro u v a b g
    unfold at4
    simp only [lin,funlin]
  intro q hq
  refine lift A P cv (fun r' => at4 p q r' s) ?_ ?_ r hr
  · intro u v a b g
    unfold at4
    simp only [lin,funlin]
  intro r hr
  exact lift A P cv (fun s' => at4 p q r s') (by
    intro u v a b g
    unfold at4
    simp only [lin,funlin]) (h p hp q hq r hr) s hs

end ClockConvex
end
open ClockConvex

theorem condorcet_clock_convex_extension (N : ℕ) (A : Set (Fin (N+1) → ℝ)) :
    let C := Fin (N+1)
    let x := fun i : C => (i.val : ℝ) / N
    let E := fun μ g : C → ℝ => ∑ i, μ i * g i
    let G := fun g : C → ℝ => fun i : C => x i * g i + (1-x i)*g (Fin.last N)
    let Lip := fun g : C → ℝ => ∀ i j, |g i - g j| ≤ |x i - x j|
    let four := fun (μ : Fin 4 → C → ℝ) (g : C → ℝ) =>
      E (μ 0) fun i => E (μ 1) fun j => E (μ 2) fun k => E (μ 3) fun l =>
        g (min (min i j) (min k l))
    let closed := fun B : Set (C → ℝ) =>
      (∀ μ ∈ B, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1) ∧
      (∀ μ ∈ B, ∃ ν ∈ B, ∀ g, Lip g → |E ν g - E μ (G g)| ≤ 2/(N:ℝ)) ∧
      (∀ μ : Fin 4 → C → ℝ, (∀ i, μ i ∈ B) →
        5002/10000 - 1/(N:ℝ) ≤ four μ x ∧
        ∃ ν ∈ B, ∀ g, Lip g → |E ν g - four μ (G g)| ≤ 2/(N:ℝ))
    closed A → closed (convexHull ℝ A) := by
  intro C' x' E' G' Lip' four' closed' h
  obtain ⟨pr,un,quad⟩ := h
  let B := convexHull ℝ A
  have sub : A ⊆ B := subset_convexHull ℝ A
  have cv : Convex ℝ B := convex_convexHull _ _
  have weak {L : Exp N} (h : ok A L) : ok B L := by
    obtain ⟨v,hv,prop⟩ := h
    exact ⟨v,sub hv,prop⟩
  refine ⟨fun μ hμ => convexHull_min (show A ⊆ {μ | prob μ} from fun x hx => pr x hx)
    probConvex hμ,?_,?_⟩
  · exact ClockConvex.lift A (ok B) (okConvex B cv) E lin (fun μ hμ => weak (un μ hμ))
  intro μ hμ
  have h (p) (hp : p ∈ A) (q) (hq : q ∈ A) (r) (hr : r ∈ A) (s) (hs : s ∈ A) :
      good B (at4 p q r s) := by
    have a := quad ![p,q,r,s] (by intro i; fin_cases i <;> assumption)
    exact ⟨a.1,weak a.2⟩
  exact lift4 (good B) (goodConvex B cv) h _ (hμ 0) _ (hμ 1) _ (hμ 2) _ (hμ 3)
