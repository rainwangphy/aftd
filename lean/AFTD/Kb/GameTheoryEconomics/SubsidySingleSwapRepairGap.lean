import AFTD.Prelude

/-!
# subsidy_single_swap_repair_gap

Topic: fair_division   Node: 3d525676c8f6

Provenance: original. Related work: OP-4525, IN-3336, arXiv:2612.40813 §6. A boundary of assignment comparisons on eight goods. Search and integral certificate in experiments 90789, 90792, 90794, 90797, 90799. See state/campaigns/subsidy3336/SWAPS.md.

There exist functions X(i,k) and P(i,j,k) with values in the natural numbers, for goods i,j in Fin 8 and rows k in Fin 4. For all i,j the column P(i,j) equals P(j,i) and for all k, P(i,j,k) ≤ X(i,k). These same functions satisfy the following property for all x,y,a,b,c,d,e,f in Fin 8 with the eight entries distinct and x<y, a<b, a<c, c<d, c<e, e<f. Put A=P(a,b), B=P(c,d), C=P(e,f), u=X(x), v=X(y), all viewed as columns.
At least one of the ordered lists (A,B,C,u,v), (B,A,C,u,v), (C,A,B,u,v), (A,B,C,v,u), (B,A,C,v,u), (C,A,B,v,u) satisfies the following condition. For a list denoted by (D,p,q,s,t) there exists an order (i,j,k,l) in the list of all 24 permutations of rows 0,1,2,3, uniquely maximizing the sum D(i)+p(j)+q(k)+s(l) (strictly larger than for every different order in the list). For that same order all four strict inequalities hold, t(i)<D(i), p(i)+t(j)<D(i)+p(j), q(i)+t(k)<D(i)+q(k), and s(i)+t(l)<D(i)+s(l). Thus replacing D by t lowers the score even if we may also exchange that owner's new column with any one of the other three.
-/

set_option maxHeartbeats 9500000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16000
namespace SubsidySingleSwap
def X : Fin 8 → Fin 4 → ℕ := ![![0,7,14,12],![18,5,10,6],![5,7,14,12],![12,3,0,19],![19,4,9,0],![19,4,12,0],![8,5,0,16],![0,7,16,14]]
def P : Fin 8 → Fin 8 → Fin 4 → ℕ := ![
  ![![0,0,0,0],![0,2,0,1],![0,7,13,12],![0,3,0,12],![0,4,9,0],![0,4,12,0],![0,5,0,12],![0,0,14,0]],
  ![![0,2,0,1],![0,0,0,0],![5,5,3,6],![12,1,0,0],![18,0,0,0],![17,3,10,0],![8,5,0,0],![0,0,3,5]],
  ![![0,7,13,12],![5,5,3,6],![0,0,0,0],![0,3,0,12],![0,4,9,0],![0,4,12,0],![0,5,0,12],![0,7,13,12]],
  ![![0,3,0,12],![12,1,0,0],![0,3,0,12],![0,0,0,0],![12,3,0,0],![12,3,0,0],![0,0,0,16],![0,3,0,13]],
  ![![0,4,9,0],![18,0,0,0],![0,4,9,0],![12,3,0,0],![0,0,0,0],![19,0,0,0],![8,4,0,0],![0,3,8,0]],
  ![![0,4,12,0],![17,3,10,0],![0,4,12,0],![12,3,0,0],![19,0,0,0],![0,0,0,0],![8,4,0,0],![0,0,12,0]],
  ![![0,5,0,12],![8,5,0,0],![0,5,0,12],![0,0,0,16],![8,4,0,0],![8,4,0,0],![0,0,0,0],![0,4,0,14]],
  ![![0,0,14,0],![0,0,3,5],![0,7,13,12],![0,3,0,13],![0,3,8,0],![0,0,12,0],![0,4,0,14],![0,0,0,0]]]
def orders : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
      [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),(1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),(2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),(3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]
def sValue := fun (d p q x : Fin 4 → ℕ) (r : Fin 4 × Fin 4 × Fin 4 × Fin 4) =>
      d r.1 + p r.2.1 + q r.2.2.1 + x r.2.2.2
abbrev stuck := fun (d p q x y : Fin 4 → ℕ) (r : Fin 4 × Fin 4 × Fin 4 × Fin 4) =>
      let i := r.1
      let j := r.2.1
      let k := r.2.2.1
      let l := r.2.2.2
      y i < d i ∧ p i + y j < d i + p j ∧ q i + y k < d i + q k ∧
      x i + y l < d i + x l ∧
      ∀ t ∈ orders, t ≠ r → sValue d p q x t < sValue d p q x r
abbrev loses := fun (d p q x y : Fin 4 → ℕ) => ∃ r ∈ orders, stuck d p q x y r
abbrev someFail := fun (a b c x y : Fin 4 → ℕ) =>
      loses a b c x y ∨ loses b a c x y ∨ loses c a b x y ∨
      loses a b c y x ∨ loses b a c y x ∨ loses c a b y x

abbrev trial (x : Fin 8) :=
    ∀ y : Fin 8, x < y →
    ∀ a : Fin 8, a ∉ [x,y] → ∀ b : Fin 8, a < b → b ∉ [x,y] →
    ∀ c : Fin 8, a < c → c ∉ [x,y,b] → ∀ d : Fin 8, c < d → d ∉ [x,y,b] →
    ∀ e : Fin 8, c < e → e ∉ [x,y,b,d] → ∀ f : Fin 8, e < f → f ∉ [x,y,b,d] →
      someFail (P a b) (P c d) (P e f) (X x) (X y)

lemma q0 : trial 0 := by decide +kernel
lemma q1 : trial 1 := by decide +kernel
lemma q2 : trial 2 := by decide +kernel
lemma q3 : trial 3 := by decide +kernel
lemma q4 : trial 4 := by decide +kernel
lemma q5 : trial 5 := by decide +kernel
lemma q6 : trial 6 := by decide +kernel
lemma q7 : trial 7 := by decide +kernel

lemma check (x : Fin 8) : trial x := by
  fin_cases x
  · exact q0
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7

end SubsidySingleSwap

theorem subsidy_single_swap_repair_gap :
    let orders : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
      [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),(1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),(2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),(3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]
    let sValue := fun (d p q x : Fin 4 → ℕ) (r : Fin 4 × Fin 4 × Fin 4 × Fin 4) =>
      d r.1 + p r.2.1 + q r.2.2.1 + x r.2.2.2
    let stuck := fun (d p q x y : Fin 4 → ℕ) (r : Fin 4 × Fin 4 × Fin 4 × Fin 4) =>
      let i := r.1
      let j := r.2.1
      let k := r.2.2.1
      let l := r.2.2.2
      y i < d i ∧ p i + y j < d i + p j ∧ q i + y k < d i + q k ∧
      x i + y l < d i + x l ∧
      ∀ t ∈ orders, t ≠ r → sValue d p q x t < sValue d p q x r
    let loses := fun (d p q x y : Fin 4 → ℕ) => ∃ r ∈ orders, stuck d p q x y r
    let someFail := fun (a b c x y : Fin 4 → ℕ) =>
      loses a b c x y ∨ loses b a c x y ∨ loses c a b x y ∨
      loses a b c y x ∨ loses b a c y x ∨ loses c a b y x
    ∃ (X : Fin 8 → Fin 4 → ℕ) (P : Fin 8 → Fin 8 → Fin 4 → ℕ),
      (∀ i j, P i j = P j i ∧ ∀ k, P i j k ≤ X i k) ∧
      ∀ x y a b c d e f : Fin 8, [x,y,a,b,c,d,e,f].Nodup →
        x < y → a < b → a < c → c < d → c < e → e < f →
        someFail (P a b) (P c d) (P e f) (X x) (X y) := by
  refine ⟨SubsidySingleSwap.X, SubsidySingleSwap.P, by decide +kernel, ?_⟩
  intro x y a b c d e f h xy ab ac cd ce ef
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidySingleSwap.check x y xy a (by simp; grind) b ab (by simp; grind)
    c ac (by simp; grind) d cd (by simp; grind) e ce (by simp; grind) f ef (by simp; grind)
