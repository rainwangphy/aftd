import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_oblivious_words

Topic: social_choice   Node: e583bf9dcdc4

Provenance: original. Related work: IN-2930, OP-4157. Auxiliary obstruction to a path argument for the one-order sampling question motivated by https://arxiv.org/pdf/2506.22133. See state/campaigns/condorcet_oblivious_sampling_ceiling/words.md and experiments 83903, 83904, 83910, 83913, 83924. Background on the correspondence between run probabilities and stationary one-dependent processes in Section 4 of https://dornsife.usc.edu/jason-fulman/wp-content/uploads/sites/224/2023/06/addingalistfinal.pdf#page=8. Only the integer word identities are asserted, without realization as an outsider rule.

Use ordered five-tuples of integers, in the right-nested product, with coordinates indexed from 0 to 4. Take E=(1,1,1,1,1). Define H(x)=(2x₀+x₁,2x₁+x₂,2x₂+x₃,2x₃+x₄,2x₄) and L(x)=(6x₀−x₁,8x₀−2x₁−x₂,8x₀−2x₂−x₃,8x₀−2x₃−x₄,8x₀−2x₄). For a list w of Booleans let p(w) be coordinate zero of the result starting at E and processing w from right to left, applying H on true and L on false. Write R(n) for p of the list of n copies of true. Then p of the empty list is 1, p(w)≥0 for every w, and for any lists u,v the sum of p(u ++ true :: v) and p(u ++ false :: v) is 8p(u)p(v). For natural n≤4 we have R(n)=3^n. For every natural n, R(n+5)−10R(n+4)+40R(n+3)−80R(n+2)+80R(n+1)−32R(n)=0.
-/

open Function
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

theorem condorcet_oblivious_words :
    let V := ℤ × ℤ × ℤ × ℤ × ℤ
    let H := fun x : V =>
      (2*x.1+x.2.1, 2*x.2.1+x.2.2.1, 2*x.2.2.1+x.2.2.2.1,
        2*x.2.2.2.1+x.2.2.2.2, 2*x.2.2.2.2)
    let L := fun x : V =>
      (6*x.1-x.2.1, 8*x.1-2*x.2.1-x.2.2.1, 8*x.1-2*x.2.2.1-x.2.2.2.1,
        8*x.1-2*x.2.2.2.1-x.2.2.2.2, 8*x.1-2*x.2.2.2.2)
    let M := fun b : Bool => if b then H else L
    let p := fun w : List Bool => (w.foldr M (1,1,1,1,1)).1
    let R := fun n : ℕ => p (List.replicate n true)
    p [] = 1 ∧ (∀ w, 0 ≤ p w) ∧
      (∀ u v, p (u ++ true :: v) + p (u ++ false :: v) = 8*p u*p v) ∧
      (∀ n ≤ 4, R n = 3^n) ∧
      (∀ n, R (n+5) - 10*R (n+4) + 40*R (n+3) - 80*R (n+2) +
        80*R (n+1) - 32*R n = 0) := by
  intro V H L M p R
  let E : V := (1,1,1,1,1)
  let dot (r x : V) := r.1*x.1+r.2.1*x.2.1+r.2.2.1*x.2.2.1+
    r.2.2.2.1*x.2.2.2.1+r.2.2.2.2*x.2.2.2.2
  let ht (r : V) : V := (2*r.1, r.1+2*r.2.1, r.2.1+2*r.2.2.1,
    r.2.2.1+2*r.2.2.2.1,r.2.2.2.1+2*r.2.2.2.2)
  let lt (r : V) : V := (6*r.1+8*(r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2),
    -r.1-2*r.2.1,-r.2.1-2*r.2.2.1,-r.2.2.1-2*r.2.2.2.1,-r.2.2.2.1-2*r.2.2.2.2)
  have transposeH (r x : V) : dot r (H x) = dot (ht r) x := by
    dsimp only [dot,H,ht]; ring
  have transposeL (r x : V) : dot r (L x) = dot (lt r) x := by
    dsimp only [dot,L,lt]; ring
  let rows : List V := [(1,0,0,0,0),(-16,20,0,0,0),(-13,0,20,0,0),
    (-12,0,0,20,0),(-17,0,0,0,20),(28,-20,0,0,0),(29,0,-20,0,0),
    (30,0,0,-20,0),(32,0,0,0,-20)]
  let box (x : V) := ∀ r ∈ rows, 0 ≤ dot r x
  let nn (x : V) := 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧
    0 ≤ x.2.2.2.1 ∧ 0 ≤ x.2.2.2.2
  have positive (x : V) (b : box x) : nn x := by
    simp [box,rows,dot] at b
    unfold nn
    omega
  have advance (x : V) (b : nn x) : nn (H x) := by
    dsimp only [nn,H] at *
    omega
  have pospow (n : ℕ) (x : V) (b : box x) : nn (H^[n] x) := by
    induction n with
    | zero => exact positive x b
    | succ n ih => rw [Function.iterate_succ_apply']; exact advance _ ih
  let cost (r : V) := 20*r.1+min (16*r.2.1) (28*r.2.1)+
    min (13*r.2.2.1) (29*r.2.2.1)+min (12*r.2.2.2.1) (30*r.2.2.2.1)+
    min (17*r.2.2.2.2) (32*r.2.2.2.2)
  have lower (a b r x y : ℤ) (u : a*x ≤ 20*y) (v : 20*y ≤ b*x) (z : 0 ≤ x) :
      min (a*r) (b*r)*x ≤ 20*(r*y) := by
    rcases le_total 0 r with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) z).trans (by
        linarith only [mul_le_mul_of_nonneg_left u h])
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) z).trans (by
        linarith only [mul_le_mul_of_nonpos_left v h])
  have cert (r x : V) (b : box x) (c : 0 ≤ cost r) : 0 ≤ dot r x := by
    simp [box,rows,dot] at b
    obtain ⟨z,l1,l2,l3,l4,h1,h2,h3,h4⟩ := b
    have g := mul_nonneg c z
    unfold cost at g
    unfold dot
    linarith only [g,
      lower 16 28 r.2.1 x.1 x.2.1 (by omega) (by omega) z,
      lower 13 29 r.2.2.1 x.1 x.2.2.1 (by omega) (by omega) z,
      lower 12 30 r.2.2.2.1 x.1 x.2.2.2.1 (by omega) (by omega) z,
      lower 17 32 r.2.2.2.2 x.1 x.2.2.2.2 (by omega) (by omega) z]
  let test := Nat.rec (motive:=fun _ => V → Bool)
    (fun r => decide (0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2.1 ∧
      0 ≤ r.2.2.2.1 ∧ 0 ≤ r.2.2.2.2))
    (fun _ prev r => decide (0 ≤ cost r) && prev (ht r))
  have verify : rows.all (fun r => test 11 (lt r)) = true := by
    unfold rows test lt ht cost V
    decide
  have safe (k : ℕ) (r : V) (c : test k r = true) (n : ℕ) (x : V) (b : box x) :
      0 ≤ dot r (H^[n] x) := by
    induction k generalizing r n with
    | zero =>
      simp [test] at c
      have g := pospow n x b
      unfold nn at g
      obtain ⟨g1,g2,g3,g4,g5⟩ := g
      obtain ⟨c1,c2,c3,c4,c5⟩ := c
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg c1 g1) (mul_nonneg c2 g2)) (mul_nonneg c3 g3))
          (mul_nonneg c4 g4)) (mul_nonneg c5 g5)
    | succ k ih =>
      change (decide (0 ≤ cost r) && test k (ht r)) = true at c
      rw [Bool.and_eq_true,decide_eq_true_eq] at c
      cases n with
      | zero => exact cert r x b c.1
      | succ n => rw [Function.iterate_succ_apply',transposeH]; exact ih _ c.2 _
  have after (x : V) (b : box x) (n : ℕ) : box (L (H^[n] x)) := by
    intro r hr
    rw [transposeL]
    exact safe 11 _ (List.all_eq_true.mp verify r hr) n x b
  have reach (w : List Bool) : ∃ (x : V) (n : ℕ), box x ∧ w.foldr M E = H^[n] x := by
    induction w with
    | nil => exact ⟨E,0,by simp [box,rows,dot,E],rfl⟩
    | cons a w ih =>
      obtain ⟨x,n,b,eq⟩ := ih
      rw [List.foldr_cons,eq]
      cases a with
      | false => exact ⟨_,0,after x b n,rfl⟩
      | true => exact ⟨x,n+1,b,(Function.iterate_succ_apply' _ _ _).symm⟩
  have dual (w : List Bool) (r : V) : ∃ s : V, ∀ x, dot r (w.foldr M x) = dot s x := by
    induction w generalizing r with
    | nil => exact ⟨r,fun _ => rfl⟩
    | cons a w ih =>
      cases a
      · obtain ⟨s,g⟩ := ih (lt r)
        exact ⟨s,fun x => (transposeL r _).trans (g x)⟩
      · obtain ⟨s,g⟩ := ih (ht r)
        exact ⟨s,fun x => (transposeH r _).trans (g x)⟩
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨x,n,b,eq⟩ := reach w
    change 0 ≤ (w.foldr M E).1
    rw [eq]
    exact (pospow n x b).1
  · intro u v
    obtain ⟨s,g⟩ := dual u (1,0,0,0,0)
    have f (x : V) : (u.foldr M x).1 = dot s x := by simpa [dot] using g x
    let x := v.foldr M E
    have eq : dot s (H x) + dot s (L x) = 8*dot s E*x.1 := by
      dsimp only [dot,H,L,E]
      ring
    simp only [p,List.foldr_append,List.foldr_cons,f]
    exact eq
  · intro n hn
    interval_cases n <;> unfold R p M H L V <;> decide
  · intro n
    simp only [R,p,List.replicate_succ,List.foldr_cons,M,if_true,H]
    ring
