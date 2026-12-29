import AFTD.Prelude

/-!
# ef1_minimum_spread

Topic: fair_division   Node: 326f41b72111

Provenance: helper lemma. For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

For any nonempty set of rows on a finite set of bundles, prescribe strict comparisons within rows. Suppose natural number scores respect them, with all scores at x in a common interval [l(x),h(x)]. The sum of interval widths is minimum among all such scores and intervals if and only if there is a permutation p of the bundles such that for every x a single row has a path of prescribed comparisons from x at l(x) to p(x) at h(p(x)), each step increasing its score by exactly one. A path of length zero is allowed.
-/

namespace EfSpread
open Finset Relation
variable {X I : Type} [Fintype X] [Nonempty I]

/-- Common lower and upper bounds at each bundle. -/
def Bounds (v : I → X → ℕ) (l h : X → ℕ) :=
  ∀ i x, l x ≤ v i x ∧ v i x ≤ h x

def cost (l h : X → ℕ) := (∑ x, h x) - ∑ x, l x

def Respects (v : I → X → ℕ) (R : I → X → X → Prop) :=
  ∀ i x y, R i x y → v i x < v i y

def Tight (v : I → X → ℕ) (R : I → X → X → Prop) (i : I) (x y : X) :=
  R i x y ∧ v i y = v i x + 1

/-- Each path uses a single row. Endpoints form a permutation. -/
def Packing (v : I → X → ℕ) (l h : X → ℕ) (R : I → X → X → Prop) :=
  ∃ p : Equiv.Perm X, ∀ x, ∃ i, v i x = l x ∧ v i (p x) = h (p x) ∧
    ReflTransGen (Tight v R i) x (p x)

variable {v u : I → X → ℕ} {l h a b : X → ℕ} {R : I → X → X → Prop}

lemma sums (fit : Bounds v l h) : ∑ x, l x ≤ ∑ x, h x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact sum_le_sum fun x _ => (fit i x).1.trans (fit i x).2

lemma pack (fit : Bounds v l h) (ok : Respects v R)
    (opt : ∀ u a b, Bounds u a b → Respects u R → cost l h ≤ cost a b) :
    Packing v l h R := by
  classical
  let D (x : X) := univ.filter fun y => ∃ i, v i x = l x ∧ v i y = h y ∧
    ReflTransGen (Tight v R i) x y
  suffices hall : ∀ S : Finset X, S.card ≤ (S.biUnion D).card by
    obtain ⟨p,inj,path⟩ := (all_card_le_biUnion_card_iff_exists_injective D).mp hall
    exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),
      fun x => (mem_filter.mp (path x)).2⟩
  intro S
  let T := S.biUnion D
  let U (i : I) (y : X) := ∃ x ∈ S, v i x = l x ∧ ReflTransGen (Tight v R i) x y
  let w (i : I) (y : X) := v i y + if U i y then 1 else 0
  let bot (y : X) := l y + if y ∈ S then 1 else 0
  let top (y : X) := h y + if y ∈ T then 1 else 0
  have fits : Bounds w bot top := by
    intro i y
    have low : y ∈ S → v i y = l y → U i y := fun hy e => ⟨y,hy,e,.refl⟩
    have high : U i y → v i y = h y → y ∈ T := by
      rintro ⟨x,hx,e,r⟩ eq
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,i,e,eq,r⟩⟩
    have := fit i y
    constructor
    · by_cases a : y ∈ S
      · by_cases b : U i y
        · simp only [bot,w,if_pos a,if_pos b]; omega
        · have ne : v i y ≠ l y := fun e => b (low a e)
          simp only [bot,w,if_pos a,if_neg b]; omega
      · simp only [bot,w,if_neg a]; split <;> omega
    · by_cases a : y ∈ T
      · simp only [top,w,if_pos a]; split <;> omega
      · by_cases b : U i y
        · have ne : v i y ≠ h y := fun e => a (high b e)
          simp only [top,w,if_neg a,if_pos b]; omega
        · simp only [top,w,if_neg a,if_neg b]; omega
  have valid : Respects w R := by
    intro i x y e
    have nextU : U i x → v i y = v i x + 1 → U i y := by
      rintro ⟨z,hz,hv,r⟩ step
      exact ⟨z,hz,hv,r.tail ⟨e,step⟩⟩
    have := ok i x y e
    by_cases a : U i x
    · by_cases b : U i y
      · simp only [w,if_pos a,if_pos b]; omega
      · have ne : v i y ≠ v i x + 1 := fun e => b (nextU a e)
        simp only [w,if_pos a,if_neg b]; omega
    · simp only [w,if_neg a]; split <;> omega
  have c := opt w bot top fits valid
  have st : ∑ x, top x = (∑ x, h x) + T.card := by
    simp [top,sum_add_distrib, sum_ite_mem]
  have sb : ∑ x, bot x = (∑ x, l x) + S.card := by
    simp [bot,sum_add_distrib, sum_ite_mem]
  have s := sums fits
  have s' := sums fit
  unfold cost at c
  rw [st,sb] at c
  rw [st,sb] at s
  change S.card ≤ T.card
  omega

omit [Nonempty I] in
lemma lower (cert : Packing v l h R) (fit : Bounds u a b) (good : Respects u R) :
    cost l h ≤ cost a b := by
  obtain ⟨p,paths⟩ := cert
  have part (x : X) : h (p x) + a x ≤ b (p x) + l x := by
    obtain ⟨i,start,stop,r⟩ := paths x
    have inc {y : X} (path : ReflTransGen (Tight v R i) x y) :
        v i y + u i x ≤ u i y + v i x := by
      induction path with
      | refl => omega
      | @tail y z _ step ih =>
        have hyz := good i y z step.1
        have := step.2
        omega
    have gain := inc r
    have aa := fit i x
    have bb := fit i (p x)
    omega
  have t := sum_le_sum (s := univ) fun x _ => part x
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp p h,Equiv.sum_comp p b] at t
  unfold cost
  omega

end EfSpread

open EfSpread in
theorem ef1_minimum_spread {X I : Type} [Fintype X] [Nonempty I]
    (v : I → X → ℕ) (l h : X → ℕ) (R : I → X → X → Prop)
    (fit : Bounds v l h) (ok : Respects v R) :
    (∀ u a b, Bounds u a b → Respects u R → cost l h ≤ cost a b) ↔
      Packing v l h R := by
  exact ⟨pack fit ok,fun cert _ _ _ => lower cert⟩
