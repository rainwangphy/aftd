import AFTD.Prelude

/-!
# subsidy_fixed_reply_row_gap

Topic: fair_division   Node: fc899d2f4f61

Provenance: original. Related work: OP-4525, IN-3421. Test proposed in state/campaigns/subsidy3336/CHAINS.md on the route toward arXiv:2612.40813 §6. Experiments 92316, 92318 and 92322.

There exist columns X(i) and P(i,j) with three natural scores each on six goods numbered from zero. P is symmetric and bounded coordinatewise by X(i). Let W be maximum assignment welfare on three columns with distinct rows. For pairs 24 and 35 and singletons 0 and 1, both singleton-deletion scores are at most both pair-deletion scores, where deleting a column means taking W on the remaining three. Nevertheless every partition into two pairs ab and cd (ordered a<b, c<d and a<c) and two singletons x<y fails the following fixed row test for each row i. Write F_z for the deletion score of label z among the four columns of this partition. Put pi equal to the maximum of F_z plus row i's value at z. There exist one of the two pairs and one of the singletons such that both ways of replacing that pair by a new pair consisting of the chosen singleton and one endpoint give Q plus pi strictly less than F_x plus F_y. Here Q is the maximum assignment welfare of the two resulting pairs on the other two rows.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 16000
namespace SubsidyRowGap

def X : Fin 6 → ℕ × ℕ × ℕ := ![(5, 5, 4),(5, 6, 6),(5, 6, 6),(7, 7, 7),(7, 7, 6),(7, 7, 7)]
def P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ := ![
  ![(0, 0, 0),(2, 0, 4),(4, 0, 0),(5, 4, 4),(1, 3, 0),(2, 0, 2)],
  ![(2, 0, 4),(0, 0, 0),(5, 0, 0),(0, 0, 4),(0, 0, 5),(3, 0, 3)],
  ![(4, 0, 0),(5, 0, 0),(0, 0, 0),(4, 0, 0),(0, 4, 0),(4, 4, 2)],
  ![(5, 4, 4),(0, 0, 4),(4, 0, 0),(0, 0, 0),(0, 7, 0),(2, 0, 2)],
  ![(1, 3, 0),(0, 0, 5),(0, 4, 0),(0, 7, 0),(0, 0, 0),(0, 7, 0)],
  ![(2, 0, 2),(3, 0, 3),(4, 4, 2),(2, 0, 2),(0, 7, 0),(0, 0, 0)]]
def W := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
def val := fun (i : Fin 3) (x : ℕ × ℕ × ℕ) =>
      if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2
def Q := fun (i : Fin 3) (x y : ℕ × ℕ × ℕ) =>
      max (val (i+1) x + val (i+2) y) (val (i+2) x + val (i+1) y)
abbrev loses := fun (X : Fin 6 → ℕ × ℕ × ℕ) (P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ)
        (a b c d x y : Fin 6) (i : Fin 3) =>
      let s := P a b
      let t := P c d
      let u := X x
      let v := X y
      let r := W s t u
      let l := W s t v
      let pi := max (max (r + val i v) (l + val i u))
                    (max (W t u v + val i s) (W s u v + val i t))
      let gap := fun (p q : Fin 6) (B : ℕ × ℕ × ℕ) (z : Fin 6) =>
        max (Q i B (P p z)) (Q i B (P q z)) + pi < r + l
      gap a b t x ∨ gap a b t y ∨ gap c d s x ∨ gap c d s y

abbrev trial (a : Fin 6) :=
  ∀ b : Fin 6, a < b →
  ∀ c : Fin 6, a < c → c ≠ b →
  ∀ d : Fin 6, c < d → d ≠ b →
  ∀ x : Fin 6, x ∉ [a,b,c,d] →
  ∀ y : Fin 6, x < y → y ∉ [a,b,c,d] →
  ∀ i : Fin 3, loses X P a b c d x y i

lemma check (a : Fin 6) : trial a := by
  fin_cases a <;> decide +kernel

end SubsidyRowGap

theorem subsidy_fixed_reply_row_gap :
    let W := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    let val := fun (i : Fin 3) (x : ℕ × ℕ × ℕ) =>
      if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2
    let Q := fun (i : Fin 3) (x y : ℕ × ℕ × ℕ) =>
      max (val (i+1) x + val (i+2) y) (val (i+2) x + val (i+1) y)
    let loses := fun (X : Fin 6 → ℕ × ℕ × ℕ) (P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ)
        (a b c d x y : Fin 6) (i : Fin 3) =>
      let s := P a b
      let t := P c d
      let u := X x
      let v := X y
      let r := W s t u
      let l := W s t v
      let pi := max (max (r + val i v) (l + val i u))
                    (max (W t u v + val i s) (W s u v + val i t))
      let gap := fun (p q : Fin 6) (B : ℕ × ℕ × ℕ) (z : Fin 6) =>
        max (Q i B (P p z)) (Q i B (P q z)) + pi < r + l
      gap a b t x ∨ gap a b t y ∨ gap c d s x ∨ gap c d s y
    ∃ (X : Fin 6 → ℕ × ℕ × ℕ) (P : Fin 6 → Fin 6 → ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      max (W (P 2 4) (P 3 5) (X 0)) (W (P 2 4) (P 3 5) (X 1)) ≤
        min (W (P 2 4) (X 0) (X 1)) (W (P 3 5) (X 0) (X 1)) ∧
      ∀ a b c d x y : Fin 6, [a,b,c,d,x,y].Nodup →
        a < b → c < d → a < c → x < y → ∀ i : Fin 3, loses X P a b c d x y i := by
  refine ⟨SubsidyRowGap.X, SubsidyRowGap.P, by decide +kernel, by decide +kernel, ?_⟩
  intro a b c d x y h ab cd ac xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyRowGap.check a b ab c ac (by grind) d cd (by grind)
    x (by simp; grind) y xy (by simp; grind)
