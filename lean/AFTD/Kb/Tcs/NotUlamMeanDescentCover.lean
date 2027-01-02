import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# not_ulam_mean_descent_cover

Topic: combinatorics   Node: b1f982bea10e

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/descents-4048.md

The following assertion is false. For every n=m+1 and 5≤t≤n, let G be any nonempty family of permutations on n labels of cardinality at least n! / t!. For a reference order a, count the adjacent descents of a word w in the labeling given by positions in a, and take the minimum over G. Twice the sum of these minima over all reference orders, written 2*UDescCover.score m G hG for the nonemptiness proof hG, is at most (t-1)n!. No pairwise common subsequence assumption is imposed on G.
-/

set_option maxHeartbeats 1300000
namespace UDescCover
open UBound Finset
abbrev X := Fin 7
abbrev Idx := Fin 43
abbrev Raw := X → X

-- Experiment 103201, with the labels listed in order of occurrence.
private def words : List Raw :=
  [![0,1,2,3,4,5,6],
    ![0,1,2,3,4,6,5],
    ![0,1,2,3,5,4,6],
    ![0,1,2,3,5,6,4],
    ![0,1,2,3,6,4,5],
    ![0,1,2,4,3,5,6],
    ![0,1,2,4,5,3,6],
    ![0,1,2,4,5,6,3],
    ![0,1,2,5,3,4,6],
    ![0,1,2,6,3,4,5],
    ![0,1,3,2,4,5,6],
    ![0,1,3,4,2,5,6],
    ![0,1,3,4,5,2,6],
    ![0,1,3,4,5,6,2],
    ![0,1,4,2,3,5,6],
    ![0,1,5,2,3,4,6],
    ![0,1,6,2,3,4,5],
    ![0,2,1,3,4,5,6],
    ![0,2,3,1,4,5,6],
    ![0,2,3,4,1,5,6],
    ![0,2,3,4,5,1,6],
    ![0,2,3,4,5,6,1],
    ![0,3,1,2,4,5,6],
    ![0,4,1,2,3,5,6],
    ![0,5,1,2,3,4,6],
    ![0,6,1,2,3,4,5],
    ![1,0,2,3,4,5,6],
    ![1,2,0,3,4,5,6],
    ![1,2,3,0,4,5,6],
    ![1,2,3,4,0,5,6],
    ![1,2,3,4,5,0,6],
    ![1,2,3,4,5,6,0],
    ![2,0,1,3,4,5,6],
    ![3,0,1,2,4,5,6],
    ![4,0,1,2,3,5,6],
    ![5,0,1,2,3,4,6],
    ![6,0,1,2,3,4,5],
    ![2,3,4,5,0,1,6],
    ![2,3,4,5,6,0,1],
    ![3,4,5,0,1,2,6],
    ![3,4,5,6,0,1,2],
    ![4,5,6,0,1,2,3],
    ![5,6,0,1,2,3,4]]

private def code (i : Idx) : Raw := words.get i

private lemma bij (i : Idx) : Function.Bijective (code i) := by
  have test : ∀ j : Idx, ∀ x y : X, code j x = code j y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun _ _ => test i _ _

private noncomputable def row (i : Idx) : Word 7 := Equiv.ofBijective (code i) (bij i)

private lemma inj : Function.Injective row := by
  have test : ∀ i j : Idx, (∀ x, code i x = code j x) → i = j := by decide +kernel
  intro i j e
  exact test i j fun x => congrArg (fun w : Word 7 => w x) e

private noncomputable def family : Fam 7 := univ.image row

private lemma size : family.card = 43 := by
  rw [family, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private lemma nonempty : family.Nonempty := ⟨row 0, mem_image_of_mem row (mem_univ _)⟩

private def cost (a b c d e f g : ℕ) : ℕ :=
  (if b < a then 1 else 0) + ((if c < b then 1 else 0) +
  ((if d < c then 1 else 0) + ((if e < d then 1 else 0) +
  ((if f < e then 1 else 0) + (if g < f then 1 else 0)))))

private def costOf (p : X → ℕ) (w : Raw) : ℕ :=
  cost (p (w 0)) (p (w 1)) (p (w 2)) (p (w 3)) (p (w 4)) (p (w 5)) (p (w 6))

private lemma count (a w : Word 7) :
    ((univ : Finset (Fin 6)).filter fun i => a.symm (w i.succ) < a.symm (w i.castSucc)).card =
      costOf (pos a) w := by
  simp only [card_filter, Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero, Fin.lt_def]
  rfl

-- Unroll the list once so that the seven ranks are shared in the kernel computation.
private def values (p0 p1 p2 p3 p4 p5 p6 : ℕ) : List ℕ :=
  [cost p0 p1 p2 p3 p4 p5 p6,
    cost p0 p1 p2 p3 p4 p6 p5,
    cost p0 p1 p2 p3 p5 p4 p6,
    cost p0 p1 p2 p3 p5 p6 p4,
    cost p0 p1 p2 p3 p6 p4 p5,
    cost p0 p1 p2 p4 p3 p5 p6,
    cost p0 p1 p2 p4 p5 p3 p6,
    cost p0 p1 p2 p4 p5 p6 p3,
    cost p0 p1 p2 p5 p3 p4 p6,
    cost p0 p1 p2 p6 p3 p4 p5,
    cost p0 p1 p3 p2 p4 p5 p6,
    cost p0 p1 p3 p4 p2 p5 p6,
    cost p0 p1 p3 p4 p5 p2 p6,
    cost p0 p1 p3 p4 p5 p6 p2,
    cost p0 p1 p4 p2 p3 p5 p6,
    cost p0 p1 p5 p2 p3 p4 p6,
    cost p0 p1 p6 p2 p3 p4 p5,
    cost p0 p2 p1 p3 p4 p5 p6,
    cost p0 p2 p3 p1 p4 p5 p6,
    cost p0 p2 p3 p4 p1 p5 p6,
    cost p0 p2 p3 p4 p5 p1 p6,
    cost p0 p2 p3 p4 p5 p6 p1,
    cost p0 p3 p1 p2 p4 p5 p6,
    cost p0 p4 p1 p2 p3 p5 p6,
    cost p0 p5 p1 p2 p3 p4 p6,
    cost p0 p6 p1 p2 p3 p4 p5,
    cost p1 p0 p2 p3 p4 p5 p6,
    cost p1 p2 p0 p3 p4 p5 p6,
    cost p1 p2 p3 p0 p4 p5 p6,
    cost p1 p2 p3 p4 p0 p5 p6,
    cost p1 p2 p3 p4 p5 p0 p6,
    cost p1 p2 p3 p4 p5 p6 p0,
    cost p2 p0 p1 p3 p4 p5 p6,
    cost p3 p0 p1 p2 p4 p5 p6,
    cost p4 p0 p1 p2 p3 p5 p6,
    cost p5 p0 p1 p2 p3 p4 p6,
    cost p6 p0 p1 p2 p3 p4 p5,
    cost p2 p3 p4 p5 p0 p1 p6,
    cost p2 p3 p4 p5 p6 p0 p1,
    cost p3 p4 p5 p0 p1 p2 p6,
    cost p3 p4 p5 p6 p0 p1 p2,
    cost p4 p5 p6 p0 p1 p2 p3,
    cost p5 p6 p0 p1 p2 p3 p4]

private lemma values_eq (p : X → ℕ) :
    values (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) = words.map (costOf p) := by
  rfl

private lemma fold_le (k : ℕ) (L : List ℕ) (h : k ∈ L) : L.foldr min 7 ≤ k := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ht)

private def ranks (l : List X) : Raw := fun x => l[x.val]?.getD 0
private def asList (a : Word 7) : List X := List.ofFn a.symm

private lemma recover (a : Word 7) : ranks (asList a) = a.symm.toFun := by
  funext i
  fin_cases i <;> rfl

private def best (l : List X) : ℕ :=
  let p := ranks l
  (values (p 0).val (p 1).val (p 2).val (p 3).val (p 4).val (p 5).val (p 6).val).foldr min 7

private lemma bound (a : Word 7) : best (asList a) ≤
    family.inf' nonempty (fun w =>
      ((univ : Finset (Fin 6)).filter fun i => a.symm (w i.succ) < a.symm (w i.castSucc)).card) := by
  apply Finset.le_inf'
  intro w hw
  obtain ⟨i, _, rfl⟩ := mem_image.mp hw
  rw [count]
  unfold best
  rw [recover]
  change (values (pos a 0) (pos a 1) (pos a 2) (pos a 3) (pos a 4) (pos a 5)
    (pos a 6)).foldr min 7 ≤ costOf (pos a) (code i)
  rw [values_eq (pos a)]
  exact fold_le _ _ (List.mem_map_of_mem (List.get_mem words i))

-- Keep the additions grouped by insertion, to avoid a depth of 5040.
private def total : List X → (List X → ℕ) → ℕ
  | [], g => g []
  | x :: xs, g => total xs fun l => ((List.permutations'Aux x l).map g).sum

private lemma group_sum (L : List (List X)) (x : X) (g : List X → ℕ) :
    (L.map (fun l => ((List.permutations'Aux x l).map g).sum)).sum =
      ((L.flatMap (List.permutations'Aux x)).map g).sum := by
  induction L with
  | nil => rfl
  | cons l ls ih => rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons,
      List.map_append, List.sum_append]

private lemma total_eq (s : List X) (g : List X → ℕ) :
    total s g = (s.permutations'.map g).sum := by
  induction s generalizing g with
  | nil => simp [total, List.permutations']
  | cons x xs ih => rw [total, ih, group_sum, List.permutations']

set_option maxHeartbeats 3000000 in
private lemma table : total (List.finRange 7) best = 10121 := by decide +kernel

private lemma listInj : Function.Injective asList := by
  intro a b e
  have g := congrArg ranks e
  rw [recover, recover] at g
  exact Equiv.symm_bijective.injective (Equiv.ext (congrFun g))

private lemma enumeration :
    (univ.image asList) = (List.finRange 7).permutations'.toFinset := by
  have sub : univ.image asList ⊆ (List.finRange 7).permutations'.toFinset := by
    apply image_subset_iff.mpr
    intro a _
    rw [List.mem_toFinset, List.mem_permutations', asList, List.ofFn_eq_map]
    exact Equiv.Perm.map_finRange_perm a.symm
  apply eq_of_subset_of_card_le sub
  rw [card_image_of_injective _ listInj, card_univ, Fintype.card_perm, Fintype.card_fin]
  apply (List.toFinset_card_le _).trans
  rw [← (List.permutations_perm_permutations' (List.finRange 7)).length_eq,
    List.length_permutations, List.length_finRange]

noncomputable def score (m : ℕ) (G : Fam (m+1)) (hG : G.Nonempty) : ℕ :=
  ∑ a : Word (m+1), G.inf' hG (fun w =>
    ((univ : Finset (Fin m)).filter fun i => a.symm (w i.succ) < a.symm (w i.castSucc)).card)

private lemma lower : 10121 ≤ score 6 family nonempty := by
  unfold score
  have nd : (List.finRange 7).permutations'.Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ (List.nodup_finRange 7))
  have z : (∑ a : Word (6+1), best (asList a)) = 10121 := by
    rw [← sum_image (f := best) listInj.injOn, enumeration, List.sum_toFinset best nd,
      ← total_eq, table]
  exact z.ge.trans (sum_le_sum fun a _ => bound a)

private lemma explicit_size :
    (6+1 : ℕ).descFactorial (6+1-5) ≤ family.card := by
  rw [size]
  decide

private lemma violation {m : ℕ} (G : Fam (m+1)) (hG : G.Nonempty)
    (size : (m+1).descFactorial (m+1-5) ≤ G.card)
    (low : 10121 ≤ score m G hG)
    (big : 5 ≤ m+1) (bad : ¬ 10121 * 2 ≤ (5-1) * (m+1).factorial) :
    ¬ ∀ (t : ℕ), 5 ≤ t → t ≤ m+1 → ∀ (Y : Fam (m+1)) (x : Y.Nonempty),
      (m+1).descFactorial (m+1-t) ≤ Y.card →
      score m Y x * 2 ≤ (t-1) * (m+1).factorial := by
  intro hh
  exact bad ((Nat.mul_le_mul_right 2 low).trans (hh 5 le_rfl big G hG size))

end UDescCover
open UBound UDescCover Finset

theorem not_ulam_mean_descent_cover :
    ¬ ∀ (m t : ℕ), 5 ≤ t → t ≤ m+1 → ∀ (G : Fam (m+1)) (hG : G.Nonempty),
      (m+1).descFactorial (m+1-t) ≤ G.card →
      score m G hG * 2 ≤ (t-1) * (m+1).factorial := by
  intro h
  exact violation (m:=6) family nonempty explicit_size UDescCover.lower (by decide) (by decide) (h 6)
