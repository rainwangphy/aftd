import AFTD.Prelude

/-!
# subsidy_three_menu_cover_sharp

Topic: fair_division   Node: bd460df01951

Provenance: original. Related work: OP-4525, IN-3421, arXiv:2612.40813 §6. Seven possible partners of a prescribed matched good in the two-short assignment problem. J-3303 and experiments 93153, 93157, 93165, 93166, 93169, 93170.

There exist seven singleton columns X, symmetric pair columns P indexed by all ordered pairs of the seven labels, including equal labels, and nine test columns Z(c,t) for each label c. Columns have four natural entries. In every row r, for all i,j,c,t the score P(i,j)[r] is at most X(i)[r] and at most X(j)[r], and Z(c,t)[r] is at most X(c)[r]. A menu with partner c uses P(i,j),P(k,l) and singleton columns X(x),X(y) on the six remaining labels. It also has a fifth column p. The welfare after deleting one column is the maximum sum of scores matching the other four columns bijectively to the four rows. The menu passes if the larger of the two welfares deleting a singleton does not exceed any of the three welfares deleting a pair column or p. For every c and every such menu, at least five indices t among the nine give a strict failure with p=Z(c,t). Indices are counted with multiplicity even if two columns coincide. Labels are numbered from zero and ordinary pairs are written with i<j, k<l, i<k and x<y. For c=1 and any real p bounded above by X(1) in all four entries at least one of three menus passes. Each has ordinary pair 56 and singleton 0. The remaining ordinary pair and singleton are respectively 34 and 2, 24 and 3, or 23 and 4. In the assignment formulas F is the vector of three-row optima obtained by dropping each row in turn, and the retained vector is the coordinatewise maximum over the two possible singletons.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 32768
namespace SubsidyNine

def X : Fin 7 → ℕ × ℕ × ℕ × ℕ := ![(132, 171, 178, 157),(139, 178, 108, 142),(0, 166, 173, 152),(137, 165, 105, 164),(178, 158, 142, 120),(139, 177, 44, 120),(138, 165, 118, 163)]
def P : Fin 7 → Fin 7 → ℕ × ℕ × ℕ × ℕ := ![
  ![(0, 0, 0, 0),(132, 171, 108, 0),(0, 0, 173, 0),(0, 0, 103, 157),(0, 158, 142, 0),(130, 171, 0, 0),(0, 0, 118, 143)],
  ![(132, 171, 108, 0),(0, 0, 0, 0),(0, 166, 106, 0),(135, 165, 0, 0),(139, 0, 0, 0),(139, 177, 0, 0),(135, 165, 0, 0)],
  ![(0, 0, 173, 0),(0, 166, 106, 0),(0, 0, 0, 0),(0, 93, 0, 152),(0, 153, 142, 0),(0, 166, 0, 0),(0, 0, 118, 143)],
  ![(0, 0, 103, 157),(135, 165, 0, 0),(0, 93, 0, 152),(0, 0, 0, 0),(137, 0, 0, 0),(133, 165, 0, 0),(0, 165, 0, 158)],
  ![(0, 158, 142, 0),(139, 0, 0, 0),(0, 153, 142, 0),(137, 0, 0, 0),(0, 0, 0, 0),(139, 8, 0, 0),(138, 158, 0, 0)],
  ![(130, 171, 0, 0),(139, 177, 0, 0),(0, 166, 0, 0),(133, 165, 0, 0),(139, 8, 0, 0),(0, 0, 0, 0),(133, 165, 0, 0)],
  ![(0, 0, 118, 143),(135, 165, 0, 0),(0, 0, 118, 143),(0, 165, 0, 158),(138, 158, 0, 0),(133, 165, 0, 0),(0, 0, 0, 0)]]
def Z : Fin 7 → Fin 9 → ℕ × ℕ × ℕ × ℕ := ![
  ![(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 174, 0),(0, 0, 174, 0),(0, 0, 174, 0),(0, 0, 178, 0),(0, 0, 174, 0)],
  ![(0, 93, 42, 0),(0, 160, 108, 0),(107, 166, 0, 0),(0, 0, 46, 0),(0, 0, 46, 0),(36, 47, 0, 0),(36, 0, 0, 54),(0, 0, 0, 119),(0, 148, 0, 142)],
  ![(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 163, 152),(0, 0, 163, 152),(0, 0, 163, 152),(0, 0, 163, 152),(0, 0, 163, 152)],
  ![(0, 0, 0, 164),(0, 0, 0, 164),(0, 0, 0, 164),(0, 0, 0, 164),(137, 0, 0, 164),(0, 0, 40, 0),(137, 0, 0, 0),(137, 0, 0, 0),(137, 0, 0, 0)],
  ![(0, 0, 140, 0),(0, 0, 140, 0),(0, 0, 140, 0),(147, 0, 0, 0),(147, 0, 0, 0),(0, 93, 46, 0),(0, 106, 46, 0),(0, 0, 0, 120),(22, 0, 0, 48)],
  ![(0, 89, 42, 0),(0, 94, 42, 0),(0, 94, 42, 0),(109, 166, 0, 0),(0, 0, 44, 0),(37, 0, 0, 55),(0, 0, 0, 95),(0, 0, 0, 120),(0, 61, 0, 54)],
  ![(116, 0, 118, 153),(0, 0, 106, 163),(0, 0, 109, 163),(0, 42, 0, 59),(0, 165, 0, 147),(0, 165, 0, 147),(0, 122, 0, 57),(0, 0, 40, 0),(0, 0, 118, 0)]]
def H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
def F := fun (v s t : ℕ × ℕ × ℕ × ℕ) =>
      (H v.2 s.2 t.2, H (v.1,v.2.2) (s.1,s.2.2) (t.1,t.2.2),
       H (v.1,v.2.1,v.2.2.2) (s.1,s.2.1,s.2.2.2) (t.1,t.2.1,t.2.2.2),
       H (v.1,v.2.1,v.2.2.1) (s.1,s.2.1,s.2.2.1) (t.1,t.2.1,t.2.2.1))
def V := fun (p w : ℕ × ℕ × ℕ × ℕ) =>
      max (max (p.1 + w.1) (p.2.1 + w.2.1))
        (max (p.2.2.1 + w.2.2.1) (p.2.2.2 + w.2.2.2))
def hit := fun (a b x y p : ℕ × ℕ × ℕ × ℕ) =>
      if min (V a (F b x y)) (min (V p (F a x y)) (V p (F b x y))) <
        V p (F a b x ⊔ F a b y) then (1:ℕ) else 0
abbrev majority := fun (w : Fin 9 → ℕ × ℕ × ℕ × ℕ) (a b x y : ℕ × ℕ × ℕ × ℕ) =>
      5 ≤ hit a b x y (w 0) +
        hit a b x y (w 1) +
        hit a b x y (w 2) +
        hit a b x y (w 3) +
        hit a b x y (w 4) +
        hit a b x y (w 5) +
        hit a b x y (w 6) +
        hit a b x y (w 7) +
        hit a b x y (w 8)
abbrev trial (c : Fin 7) :=
  ∀ i : Fin 7, i ≠ c → ∀ j : Fin 7, i < j → j ≠ c →
  ∀ k : Fin 7, i < k → k ∉ [c,j] → ∀ l : Fin 7, k < l → l ∉ [c,j] →
  ∀ x : Fin 7, x ∉ [c,i,j,k,l] →
  ∀ y : Fin 7, x < y → y ∉ [c,i,j,k,l] →
    majority (Z c) (P i j) (P k l) (X x) (X y)

lemma q0 : trial 0 := by decide +kernel
lemma q1 : trial 1 := by decide +kernel
lemma q2 : trial 2 := by decide +kernel
lemma q3 : trial 3 := by decide +kernel
lemma q4 : trial 4 := by decide +kernel
lemma q5 : trial 5 := by decide +kernel
lemma q6 : trial 6 := by decide +kernel
lemma check (c : Fin 7) : trial c := by
  fin_cases c
  · exact q0
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6

noncomputable def L := fun (p : ℝ × ℝ × ℝ × ℝ) (w : ℕ × ℕ × ℕ × ℕ) =>
      max (max (p.1 + w.1) (p.2.1 + w.2.1))
        (max (p.2.2.1 + w.2.2.1) (p.2.2.2 + w.2.2.2))

lemma cover (p : ℝ × ℝ × ℝ × ℝ)
    (u0 : p.1 ≤ ↑(139:ℕ)) (u1 : p.2.1 ≤ ↑(178:ℕ))
    (u2 : p.2.2.1 ≤ ↑(108:ℕ)) (u3 : p.2.2.2 ≤ ↑(142:ℕ)) :
    (L p (343, 315, 459, 480) ≤ (↑(632:ℕ) : ℝ) ∧
      L p (343, 315, 459, 480) ≤ L p (344, 467, 460, 481) ∧
      L p (343, 315, 459, 480) ≤ L p (495, 463, 456, 477)) ∨
    (L p (471, 439, 450, 464) ≤ (↑(628:ℕ) : ℝ) ∧
      L p (471, 439, 450, 464) ≤ L p (495, 438, 449, 468) ∧
      L p (471, 439, 450, 464) ≤ L p (507, 475, 468, 480)) ∨
    (L p (495, 463, 495, 404) ≤ (↑(673:ℕ) : ℝ) ∧
      L p (495, 463, 495, 404) ≤ L p (488, 508, 501, 449) ∧
      L p (495, 463, 495, 404) ≤ L p (464, 432, 500, 521)) := by
  by_contra bad
  simp only [not_or, not_and_or, not_le] at bad
  obtain ⟨h0,h1,h2⟩ := bad
  simp only [L, lt_max_iff] at h0 h1 h2
  simp only [max_lt_iff, Nat.cast_ofNat] at h0 h1 h2 u0 u1 u2 u3
  have b0 : ((p.1 + 495 < p.2.2.1 + 459 ∧ p.2.1 + 463 < p.2.2.1 + 459) ∧ (p.2.2.1 + 456 < p.2.2.1 + 459 ∧ p.2.2.2 + 477 < p.2.2.1 + 459)) ∨
      ((p.1 + 495 < p.2.2.2 + 480 ∧ p.2.1 + 463 < p.2.2.2 + 480) ∧ (p.2.2.1 + 456 < p.2.2.2 + 480 ∧ p.2.2.2 + 477 < p.2.2.2 + 480)) := by
    rcases h0 with ((t|t)|(t|t)) | ((t|t)|(t|t)) | ((t|t)|(t|t))
    · linarith only [t, u0]
    · linarith only [t, u1]
    · linarith only [t, u2]
    · linarith only [t, u3]
    · linarith only [t]
    · linarith only [t]
    · linarith only [t]
    · linarith only [t]
    · linarith only [t]
    · linarith only [t]
    · exact (Or.inl t)
    · exact (Or.inr t)
  have b1 : ((p.1 + 495 < p.2.1 + 439 ∧ p.2.1 + 438 < p.2.1 + 439) ∧ (p.2.2.1 + 449 < p.2.1 + 439 ∧ p.2.2.2 + 468 < p.2.1 + 439)) ∨
      ((p.1 + 495 < p.2.2.1 + 450 ∧ p.2.1 + 438 < p.2.2.1 + 450) ∧ (p.2.2.1 + 449 < p.2.2.1 + 450 ∧ p.2.2.2 + 468 < p.2.2.1 + 450)) := by
    rcases h1 with ((t|t)|(t|t)) | ((t|t)|(t|t)) | ((t|t)|(t|t))
    · linarith only [t, u0]
    · linarith only [t, u1]
    · linarith only [t, u2]
    · linarith only [t, u3]
    · linarith only [t]
    · exact (Or.inl t)
    · exact (Or.inr t)
    · linarith only [t]
    · linarith only [t]
    · linarith only [t]
    · linarith only [t]
    · linarith only [t]
  have b2 : ((p.1 + 488 < p.1 + 495 ∧ p.2.1 + 508 < p.1 + 495) ∧ (p.2.2.1 + 501 < p.1 + 495 ∧ p.2.2.2 + 449 < p.1 + 495)) ∨
      ((p.1 + 464 < p.1 + 495 ∧ p.2.1 + 432 < p.1 + 495) ∧ (p.2.2.1 + 500 < p.1 + 495 ∧ p.2.2.2 + 521 < p.1 + 495)) ∨
      ((p.1 + 464 < p.2.1 + 463 ∧ p.2.1 + 432 < p.2.1 + 463) ∧ (p.2.2.1 + 500 < p.2.1 + 463 ∧ p.2.2.2 + 521 < p.2.1 + 463)) := by
    rcases h2 with ((t|t)|(t|t)) | ((t|t)|(t|t)) | ((t|t)|(t|t))
    · linarith only [t, u0]
    · linarith only [t, u1]
    · linarith only [t, u2]
    · linarith only [t, u3]
    · exact (Or.inl t)
    · linarith only [t]
    · linarith only [t]
    · linarith only [t]
    · exact (Or.inr (Or.inl t))
    · exact (Or.inr (Or.inr t))
    · linarith only [t]
    · linarith only [t]
  rcases b0 with a | a <;> rcases b1 with b | b <;> rcases b2 with c | c | c <;>
    linarith only [a,b,c]
end SubsidyNine

theorem subsidy_three_menu_cover_sharp :
    let H := fun (x y z : ℕ × ℕ × ℕ) =>
      max (x.1 + max (y.2.1 + z.2.2) (z.2.1 + y.2.2))
        (max (y.1 + max (x.2.1 + z.2.2) (z.2.1 + x.2.2))
             (z.1 + max (x.2.1 + y.2.2) (y.2.1 + x.2.2)))
    let F := fun (v s t : ℕ × ℕ × ℕ × ℕ) =>
      (H v.2 s.2 t.2, H (v.1,v.2.2) (s.1,s.2.2) (t.1,t.2.2),
       H (v.1,v.2.1,v.2.2.2) (s.1,s.2.1,s.2.2.2) (t.1,t.2.1,t.2.2.2),
       H (v.1,v.2.1,v.2.2.1) (s.1,s.2.1,s.2.2.1) (t.1,t.2.1,t.2.2.1))
    let V := fun (p w : ℕ × ℕ × ℕ × ℕ) =>
      max (max (p.1 + w.1) (p.2.1 + w.2.1))
        (max (p.2.2.1 + w.2.2.1) (p.2.2.2 + w.2.2.2))
    let hit := fun (a b x y p : ℕ × ℕ × ℕ × ℕ) =>
      if min (V a (F b x y)) (min (V p (F a x y)) (V p (F b x y))) <
        V p (F a b x ⊔ F a b y) then (1:ℕ) else 0
    let majority := fun (w : Fin 9 → ℕ × ℕ × ℕ × ℕ) (a b x y : ℕ × ℕ × ℕ × ℕ) =>
      5 ≤ hit a b x y (w 0) +
        hit a b x y (w 1) +
        hit a b x y (w 2) +
        hit a b x y (w 3) +
        hit a b x y (w 4) +
        hit a b x y (w 5) +
        hit a b x y (w 6) +
        hit a b x y (w 7) +
        hit a b x y (w 8)
    let L := fun (p : ℝ × ℝ × ℝ × ℝ) (w : ℕ × ℕ × ℕ × ℕ) =>
      max (max (p.1 + w.1) (p.2.1 + w.2.1))
        (max (p.2.2.1 + w.2.2.1) (p.2.2.2 + w.2.2.2))
    let ok := fun (p : ℝ × ℝ × ℝ × ℝ) (a b x y : ℕ × ℕ × ℕ × ℕ) =>
      let r := L p (F a b x ⊔ F a b y)
      r ≤ V a (F b x y) ∧ r ≤ L p (F a x y) ∧ r ≤ L p (F b x y)
    ∃ (X : Fin 7 → ℕ × ℕ × ℕ × ℕ) (P : Fin 7 → Fin 7 → ℕ × ℕ × ℕ × ℕ)
      (Z : Fin 7 → Fin 9 → ℕ × ℕ × ℕ × ℕ),
      (∀ i j, P i j = P j i ∧ P i j ≤ X i) ∧
      (∀ c t, Z c t ≤ X c) ∧
      (∀ c i j k l x y : Fin 7, [c,i,j,k,l,x,y].Nodup →
        i < j → k < l → i < k → x < y → majority (Z c) (P i j) (P k l) (X x) (X y)) ∧
      ∀ p : ℝ × ℝ × ℝ × ℝ,
        p.1 ≤ (X 1).1 → p.2.1 ≤ (X 1).2.1 → p.2.2.1 ≤ (X 1).2.2.1 → p.2.2.2 ≤ (X 1).2.2.2 →
        ok p (P 3 4) (P 5 6) (X 0) (X 2) ∨
        ok p (P 2 4) (P 5 6) (X 0) (X 3) ∨
        ok p (P 2 3) (P 5 6) (X 0) (X 4) := by
  refine ⟨SubsidyNine.X, SubsidyNine.P, SubsidyNine.Z, by decide +kernel, by decide +kernel,
    ?_,SubsidyNine.cover⟩
  intro c i j k l x y h ij kl ik xy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact SubsidyNine.check c i (by grind) j ij (by grind)
    k ik (by simp; grind) l kl (by simp; grind)
    x (by simp; grind) y xy (by simp; grind)
