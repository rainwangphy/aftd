import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_lifted_layout_loss

Topic: combinatorics   Node: 42d08ac0f959

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/layout-3959.md

Let n=d+t with t≥3. If G inside F lies in the lifted radius-one ball with free set R of size d−2 and (t+1)|F minus G|≤n descending |R|, then some choice of t marks distinguishes a subfamily H of F by the positions of the unmarked labels and (t+1)|F|≤t n!/t!+|H|.
-/

set_option maxHeartbeats 800000
open Finset UBound

-- Two nonconsecutive visible labels cannot be exchanged while preserving
-- both orders obtained by suppressing just one of them.
private lemma lifted_layout_meet {n : ℕ} (R : Pool n) (b : Word n) {x y z : Fin n}
    (hx : x ∈ univ \ R) (hy : y ∈ univ \ R) (hz : z ∈ univ \ R)
    (xz : pos b x < pos b z) (zy : pos b z < pos b y) :
    cylinder b (insert x R) ∩ cylinder b (insert y R) ⊆ cylinder b R := by
  classical
  intro a ha
  obtain ⟨cx,cy⟩ := mem_inter.mp ha
  have sx := mem_cylinder.mp cx
  have sy := mem_cylinder.mp cy
  have off {i j : Fin n} (hi : i ∈ univ \ R) (ne : i ≠ j) : i ∈ univ \ insert j R :=
    mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_insert.mp h).elim ne (mem_sdiff.mp hi).2⟩
  have xy : x ≠ y := fun h => (xz.trans zy).ne (congrArg (pos b) h)
  have axz : pos a x < pos a z :=
    (sy x (off hx xy) z (off hz (fun h => zy.ne (congrArg (pos b) h)))).mpr xz
  have azy : pos a z < pos a y :=
    (sx z (off hz (fun h => xz.ne (congrArg (pos b) h.symm))) y (off hy xy.symm)).mpr zy
  refine mem_cylinder.mpr ?_
  intro i hi j hj
  by_cases ix : i = x
  · subst i
    by_cases jy : j = y
    · subst j
      exact iff_of_true (axz.trans azy) (xz.trans zy)
    exact sy x (off hx xy) j (off hj jy)
  by_cases jx : j = x
  · subst j
    by_cases iy : i = y
    · subst i
      exact iff_of_false (axz.trans azy).asymm (xz.trans zy).asymm
    exact sy i (off hi iy) x (off hx xy)
  exact sx i (off hi ix) j (off hj jx)

-- Keep the whole of both one-label cylinders as a source of distinct layouts.
-- Intersecting with G loses at most the number missing from the lifted ball.

theorem ulam_lifted_layout_loss {n t d : ℕ} (dn : n = d+t) (ht : 3 ≤ t)
    (F G : UBound.Fam n) (R : UBound.Pool n) (b : UBound.Word n) (rd : R.card + 2 = d)
    (gf : G ⊆ F) (inside : ∀ a ∈ G, UBound.dist a b (Finset.univ \ R) ≤ 1)
    (tiny : (t+1)*(F.card-G.card) ≤ n.descFactorial R.card) :
    ∃ (S : UBound.Pool n) (H : UBound.Fam n), S.card = t ∧ H ⊆ F ∧
      (∀ a ∈ H, ∀ c ∈ H, (∀ i ∉ S, UBound.pos a i = UBound.pos c i) → a = c) ∧
      (t+1)*F.card ≤ t*n.descFactorial d + H.card := by
  classical
  let V := (univ : Pool n) \ R
  have vsize : V.card = t+2 := by
    unfold V
    rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
    omega
  have vp : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,first⟩ := V.exists_min_image (pos b) vp
  obtain ⟨y,hy,last⟩ := V.exists_max_image (pos b) vp
  have two : ({x,y} : Pool n).card < V.card := by
    have le := card_insert_le x ({y} : Pool n)
    rw [card_singleton] at le
    omega
  obtain ⟨z,hz,other⟩ := exists_mem_notMem_of_card_lt_card two
  have xz : pos b x < pos b z :=
    lt_of_le_of_ne (first z hz) (fun eq => other (mem_insert.mpr (Or.inl (pos_inj b eq.symm))))
  have zy : pos b z < pos b y :=
    lt_of_le_of_ne (last z hz) (fun eq => other (mem_insert.mpr (Or.inr (mem_singleton.mpr (pos_inj b eq)))))
  have xn : x ∉ R := (mem_sdiff.mp hx).2
  have yn : y ∉ R := (mem_sdiff.mp hy).2
  have xy : x ≠ y := fun h => (xz.trans zy).ne (congrArg (pos b) h)
  let D := insert x (insert y R)
  let S := (univ : Pool n) \ D
  have sc : S.card = t := by
    have out : x ∉ insert y R := fun h => (mem_insert.mp h).elim xy xn
    unfold S D
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem out, card_insert_of_notMem yn]
    omega
  let X := cylinder b (insert x R)
  let Y := cylinder b (insert y R)
  let K := X ∪ Y
  have order (a : Word n) (ha : a ∈ K) : Same a b S := by
    rcases mem_union.mp ha with h | h
    · apply (mem_cylinder.mp h).mono
      intro i hi
      have hD := (mem_sdiff.mp hi).2
      exact mem_sdiff.mpr ⟨mem_univ _, fun gi => hD <| (mem_insert.mp gi).elim
        (fun e => mem_insert.mpr (Or.inl e)) (fun r => mem_insert_of_mem (mem_insert_of_mem r))⟩
    apply (mem_cylinder.mp h).mono
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _, fun gi => (mem_sdiff.mp hi).2 (mem_insert_of_mem gi)⟩
  refine ⟨S,G ∩ K,sc,inter_subset_left.trans gf,?_,?_⟩
  · intro a ha c hc same
    apply fill a c D ((order a (mem_inter.mp ha).2).trans (order c (mem_inter.mp hc).2).symm)
    exact fun i hi => same i (fun hu => (mem_sdiff.mp hu).2 hi)
  have near {i : Fin n} {a : Word n} (ha : a ∈ cylinder b (insert i R)) :
      UBound.dist a b V ≤ 1 := by
    have eq : V \ {i} = univ \ insert i R := by
      ext j
      simp [V, and_comm]
    have good : Same a b (V \ {i}) := by rw [eq]; exact mem_cylinder.mp ha
    exact (UBound.dist_le good).trans (by rw [card_singleton])
  have upper := UBound.one_bound (G ∪ K) b R (by
    intro a ha
    rcases mem_union.mp ha with g | k
    · exact inside a g
    rcases mem_union.mp k with h | h
    · exact near h
    exact near h)
  rw [show n-R.card-1=t+1 by omega] at upper
  have gupper := (card_le_card (show G ⊆ G ∪ K from subset_union_left)).trans upper
  have ksize : (2*t+3)*n.descFactorial R.card ≤ K.card := by
    have overlap : (X ∩ Y).card ≤ n.descFactorial R.card :=
      (card_le_card (lifted_layout_meet R b hx hy hz xz zy)).trans_eq (card_cylinder b R)
    have size : X.card = (t+2)*n.descFactorial R.card := by
      unfold X
      rw [card_cylinder, card_insert_of_notMem xn, Nat.descFactorial_succ,
        show n - R.card = t+2 by omega]
    have size' : Y.card = (t+2)*n.descFactorial R.card := by
      unfold Y
      rw [card_cylinder, card_insert_of_notMem yn, Nat.descFactorial_succ,
        show n - R.card = t+2 by omega]
    have total : K.card + (X ∩ Y).card = X.card + Y.card := card_union_add_card_inter X Y
    linarith only [size,size',total,overlap]
  have msize : n.descFactorial d = (t+1)*(t+2)*n.descFactorial R.card := by
    rw [← rd, Nat.descFactorial_succ, Nat.descFactorial_succ,
      show n - (R.card+1) = t+1 by omega, show n - R.card = t+2 by omega, mul_assoc]
  have add : (t+1)*F.card ≤ (t+1)*G.card + n.descFactorial R.card := by
    rw [← Nat.sub_add_cancel (card_le_card gf), mul_add]
    omega
  rw [msize]
  linarith only [add,ksize,upper,Nat.mul_le_mul_left t gupper,card_union_add_card_inter G K]
