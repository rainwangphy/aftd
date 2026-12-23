import AFTD.Prelude

/-!
# cake_four_two_prefix_trims_force_mixing

Topic: fair_division   Node: 9ec38b9949de

Provenance: original. Related work: OP-4191. A restriction of the suffix-trimming strategy of arXiv:2611.30002 to a fixed cutter and one primary interval per slot. Experiments 74060, 74061, 74064 and 74076.

Let V have rows (2000,1999,2000,1999), (1999,2000,2000,1999), (1999,1999,2000,1999), (1406,1000,2000,2000), and let X=(206,194,202,198). For real s,t in [0,1], u in [0,3], v in [0,5], with s=1 or u=0 and t=1 or v=0, form a matrix M by replacing column 0 of V with s times that column plus uX, and column 1 with t times that column plus 200v in every row. If a permutation e of Fin 4 gives each row i a maximizing column e(i) of M, then s=t=1, e(3)=3 and e(2)=2. Moreover for every pair of nonnegative real vectors x,y indexed by Fin 4 with respective sums 3 and 5, if for all i the quantity V(i,e(j))+X(i)x(j)+200y(j) is maximal at j=i, then x(2) and y(2) are both positive.
-/

namespace CakeSeparated
abbrev I := Fin 4
noncomputable def V : I → I → ℝ :=
  ![![2000,1999,2000,1999],![1999,2000,2000,1999],
    ![1999,1999,2000,1999],![1406,1000,2000,2000]]
noncomputable def X : I → ℝ := ![206,194,202,198]

noncomputable def main (s t u v : ℝ) (i j : I) : ℝ :=
  if j=0 then s * V i j + u * X i else
  if j=1 then t * V i j + v * 200 else V i j

lemma lock (s t u v : ℝ) (e : Equiv.Perm I)
    (hs : s ≤ 1) (ht : t ≤ 1)
    (su : s=1 ∨ u=0) (tv : t=1 ∨ v=0)
    (ef : ∀ i j, main s t u v i j ≤ main s t u v i (e i)) :
    s=1 ∧ t=1 ∧ e 3=3 ∧ e 2=2 := by
  have win (j : I) (i : I) (a : e i=j) : 2000 ≤ main s t u v i j := by
    have h := ef i 2
    rw [a] at h
    have h2 : main s t u v i 2 = 2000 := by fin_cases i <;> rfl
    rw [h2] at h
    exact h
  obtain ⟨i,ei⟩ := e.surjective 3
  have eq3 : e 3=3 := by
    have w := win 3 i ei
    have : i=3 := by
      fin_cases i <;> first | rfl | (change (2000:ℝ) ≤ 1999 at w; norm_num at w)
    rwa [this] at ei
  obtain ⟨j,ej⟩ := e.surjective 0
  obtain ⟨k,ek⟩ := e.surjective 1
  have wj := win 0 j ej
  have wk := win 1 k ek
  have es : s=1 := by
    rcases su with h|h
    · exact h
    rw [h] at wj
    fin_cases j <;> norm_num [main,I,V] at wj <;> linarith
  have et : t=1 := by
    rcases tv with h|h
    · exact h
    rw [h] at wk
    fin_cases k <;> norm_num [main,I,V] at wk <;> linarith
  refine ⟨es,et,eq3,?_⟩
  subst s t
  have f : e 0 ≠ 2 := by
    intro h
    have a := ef 0 0
    rw [h] at a
    change (1:ℝ)*2000+u*206 ≤ 2000 at a
    have ne : j ≠ 0 := by intro hj; rw [hj,h] at ej; contradiction
    fin_cases j <;> norm_num [main,I,V,X] at wj ne <;> linarith
  have g : e 1 ≠ 2 := by
    intro h
    have a := ef 1 1
    rw [h] at a
    change (1:ℝ)*2000+v*200 ≤ 2000 at a
    have ne : k ≠ 1 := by intro hk; rw [hk,h] at ek; contradiction
    fin_cases k <;> norm_num [main,I,V,X] at wk ne <;> linarith
  obtain ⟨l,el⟩ := e.surjective 2
  have : l=2 := by
    have a : l≠0 := fun v => f (v ▸ el)
    have b : l≠1 := fun v => g (v ▸ el)
    have c : l≠3 := by intro h; rw [h,eq3] at el; contradiction
    fin_cases l <;> simp (config := {decide := true}) at a b c ⊢
  rwa [this] at el

lemma must_mix (e : Equiv.Perm I) (x y : I → ℝ) (e3 : e 3=3) (e2 : e 2=2)
    (xn : ∀ i, 0 ≤ x i) (yn : ∀ i, 0 ≤ y i)
    (hx : ∑ i, x i = 3) (hy : ∑ i, y i = 5)
    (ef : ∀ i j, V i (e j) + X i * x j + 200*y j ≤ V i (e i) + X i*x i + 200*y i) :
    0 < x 2 ∧ 0 < y 2 := by
  have gap (i j : I) (hi : i ≠ 3) : V i (e i) ≤ V i (e j) + 1 := by
    generalize e i = k
    generalize e j = l
    have low : 1999 ≤ V i l := by
      fin_cases i <;> fin_cases l <;> norm_num [V] at hi ⊢ <;> exact hi rfl
    have high : V i k ≤ 2000 := by fin_cases i <;> fin_cases k <;> norm_num [V]
    linarith
  have row (i j : I) (hi : i ≠ 3) :
      X i*x j + 200*y j ≤ X i*x i + 200*y i + 1 := by linarith only [ef i j,gap i j hi]
  have d (j : I) : 202*x j + 200*y j ≤ 202*x 2+200*y 2+1 := by
    simpa [X] using row 2 j (by decide)
  have a := row 0 2 (by decide)
  have b := row 1 2 (by decide)
  have c := ef 3 2
  rw [e3,e2] at c
  norm_num [V,X] at a b
  change 2000 + 198*x 2 + 200*y 2 ≤ 2000 + 198*x 3 + 200*y 3 at c
  simp [I,Fin.sum_univ_succ] at hx hy
  have h : 1603 ≤ 4*(202*x 2+200*y 2) := by
    linarith only [hx,hy,d 0,d 1,d 3]
  constructor
  · by_contra! bad
    have l : x 1 ≤ 1/4 := by linarith only [bad,b,d 1]
    have r : x 3 ≤ 1/4 := by linarith only [bad,c,d 3]
    linarith only [l,r,b,c,yn 0,hy,h,bad]
  by_contra! bad
  have s : x 2 ≤ x 0+1/2 := by linarith only [a,d 0]
  linarith only [s,h,bad,hx,xn 1,xn 3]
end CakeSeparated

theorem cake_four_two_prefix_trims_force_mixing :
    let V : Fin 4 → Fin 4 → ℝ :=
      ![![2000,1999,2000,1999],![1999,2000,2000,1999],
        ![1999,1999,2000,1999],![1406,1000,2000,2000]]
    let X : Fin 4 → ℝ := ![206,194,202,198]
    ∀ (s t u v : ℝ) (e : Equiv.Perm (Fin 4)),
    let M := fun i j => if j=0 then s * V i j + u * X i else
      if j=1 then t * V i j + v * 200 else V i j
    0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 3 → 0 ≤ v → v ≤ 5 →
    (s=1 ∨ u=0) → (t=1 ∨ v=0) →
    (∀ i j, M i j ≤ M i (e i)) →
    s=1 ∧ t=1 ∧ e 3=3 ∧ e 2=2 ∧
    ∀ x y : Fin 4 → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∑ i, x i) = 3 → (∑ i, y i) = 5 →
      (∀ i j, V i (e j) + X i*x j + 200*y j ≤ V i (e i) + X i*x i + 200*y i) →
      0 < x 2 ∧ 0 < y 2 := by
  intro V X s t u v e M _ hs _ ht _ _ _ _ su tv ef
  obtain ⟨p,q,r,w⟩ := CakeSeparated.lock s t u v e hs ht su tv ef
  exact ⟨p,q,r,w,fun x y => CakeSeparated.must_mix e x y r w⟩
