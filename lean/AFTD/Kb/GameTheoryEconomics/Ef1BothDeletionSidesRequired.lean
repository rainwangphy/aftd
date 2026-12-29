import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1OneItemTwoLayers
import AFTD.Kb.GameTheoryEconomics.Ef1ItemExtensionCriterion
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_both_deletion_sides_required

Topic: fair_division   Node: 72f5ee9d3753

Provenance: original. Related work: Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf (three arbitrary valuations). Related result ef1_four_common_three_binary gives ordinary EF1 for three identical valuations and one binary valuation. This tests whether each observer could choose a deletion side independently of the rival. The family grew out of experiments 89835, 89840 and 89846.

For every natural number n, there exists a function v from all bundles (EfVacant.Bag (3*n+7)) to the real numbers. This is an existential quantifier over all real set functions with no restriction on the form of v. Define the profile u of n+4 agents (EfRestore.Values) by u i X = 1 if i is zero and X has at least two items, 0 if i is zero and X has fewer than two items, and v X if i is not zero. Then EfRestore.Fair u holds, meaning a complete EF1 allocation exists. Moreover, for every allocation A (EfRestore.Parts) satisfying EfRestore.Full A and EfVacant.Test (u i) (A i) (A j) for all agents i and j, there exists an agent i distinct from zero with both of the following properties. Some agent j has v Z < v (A j) for every shortening Z of A i. Some agent k has v (A i) < v Z for every shortening Z of A k. Here EfVacant.Short Z X means that Z is X itself or X with one item removed. Full means each item is assigned to exactly one agent, allowing empty bundles. Test is the EF1 comparison, where the observer weakly prefers their own bundle directly or after removing one item from the union from whichever bundle contains it.
-/

namespace EfSides
open Finset EfVacant EfRestore
variable {n m : ℕ}

noncomputable def rank (X : Bag m) : ℕ := (Fintype.equivFin (Bag m) X).val
abbrev M (m : ℕ) := Fintype.card (Bag m)
lemma bound (X : Bag m) : rank X < M m := (Fintype.equivFin (Bag m) X).isLt

noncomputable def score (q : Fin m) (X : Bag m) : ℕ :=
  if 3 ≤ X.card then 4*M m
  else if X.card = 0 then 3*M m
  else if q ∈ X then 2*M m
  else if X.card = 1 then M m + rank X else rank X

variable {q : Fin m} {X Y : Bag m} {A : Parts n m} {b : Fin n}

lemma sizes (s : Short Y X) : Y.card ≤ X.card ∧ X.card ≤ Y.card + 1 := by
  rcases s with rfl|⟨x,h,rfl⟩
  · omega
  rw [card_erase_of_mem h]
  omega

lemma upper (q : Fin m) (X : Bag m) :
    score q X ≤ 4*M m ∧ (X.card ≤ 2 → score q X ≤ 3*M m) ∧
    (1 ≤ X.card → X.card ≤ 2 → score q X < 3*M m) := by
  have := bound X
  unfold score
  split_ifs <;> omega

lemma after (q : Fin m) (a : q ∉ X ∨ X.card = 1) (h : 1 ≤ X.card) (t : X.card ≤ 2) (s : Short Y X) :
    score q X ≤ score q Y := by
  rcases s with rfl|⟨x,hx,rfl⟩
  · exact le_rfl
  have b := bound X
  have c := bound (X.erase x)
  have e := card_erase_of_mem hx
  rcases a with a|a
  · simp only [score, a,if_false]
    split_ifs <;> omega
  unfold score
  split_ifs <;> omega

lemma distinct (x : q ∉ X) (y : q ∉ Y) (hx : 1 ≤ X.card) (tx : X.card ≤ 2)
    (hy : 1 ≤ Y.card) (ty : Y.card ≤ 2) (e : score q X = score q Y) : X = Y := by
  apply (Fintype.equivFin (Bag m)).injective
  apply Fin.ext
  change rank X = rank Y
  have b := bound X
  have c := bound Y
  unfold score at e
  split_ifs at e <;> omega

lemma total (f : Full A) : (∑ i, (A i).card) = m := by
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact EfRestore.apart f ne
  have hu : univ.biUnion A = univ := by
    ext x
    obtain ⟨i, hi, _⟩ := f x
    exact iff_of_true (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩) (mem_univ _)
  have h := card_biUnion hd
  rw [hu, card_univ, Fintype.card_fin] at h
  exact h.symm

def rigid (q : Fin m) (A : Parts n m) (i : Fin n) :=
    (∀ j, ∃ Z, Short Z (A i) ∧ score q (A j) ≤ score q Z) ∨
    (∀ j, ∃ Z, Short Z (A j) ∧ score q Z ≤ score q (A i))

lemma noLarge (f : Full A) (h : m+5 = 3*n) (r : ∀ i, i ≠ b → rigid q A i) :
    ∀ j, (A j).card ≤ 3 := by
  intro j
  by_contra! hj
  have d (i : Fin n) : 3 ≤ (A i).card + if i = b then 3 else 0 := by
    by_cases e : i = b
    · simp [e]
    rw [if_neg e,add_zero]
    by_contra! s
    have := bound (A i)
    rcases r i e with w|w
    · obtain ⟨Z,u,z⟩ := w j
      have := (upper q Z).2.1 (by have := sizes u; omega)
      rw [score,if_pos hj.le] at z
      omega
    · obtain ⟨Z,u,z⟩ := w j
      have := (upper q (A i)).2.1 (by omega)
      rw [score,if_pos (by have := sizes u; omega)] at z
      omega
  have t := sum_le_sum (s := univ) fun i _ => d i
  simp [sum_add_distrib,total f] at t
  omega

lemma hasThree (f : Full A) (hn : 4 ≤ n) (h : m+5 = 3*n)
    (r : ∀ i, i ≠ b → rigid q A i) : ∃ j, (A j).card = 3 := by
  obtain ⟨p,hp,_⟩ := f q
  by_contra! no
  have size (i) : (A i).card ≤ 2 := by have := noLarge f h r i; specialize no i; omega
  have d (i : Fin n) : (A i).card ≤ 1 + (if i = b then 1 else 0) +
        (if i = p then 1 else 0) := by
    have ti := size i
    by_cases e : i = b
    · rw [if_pos e]; omega
    by_cases a : i = p
    · rw [if_pos a]; omega
    by_contra! l
    have xi : q ∉ A i := fun u => a ((f q).unique u hp)
    have xp := card_pos.mpr (show (A p).Nonempty from ⟨q,hp⟩)
    have xv : score q (A p) = 2*M m := by
      simp [score,hp,show ¬3 ≤ (A p).card by have := size p; omega, Nat.ne_of_gt xp]
    have vi : score q (A i) < M m := by
      simpa [score,xi,show (A i).card = 2 by omega] using bound (A i)
    rcases r i e with w|w
    · obtain ⟨Z,u,z⟩ := w p
      have t := sizes u
      have bz := bound Z
      have nz : q ∉ Z := fun hz => xi (EfRestore.subset u hz)
      rw [xv] at z
      unfold score at z
      split_ifs at z <;> omega
    · obtain ⟨Z,u,z⟩ := w p
      rcases u with rfl|⟨g,hg,rfl⟩
      · omega
      have t := card_erase_of_mem hg
      have := size p
      have low : M m ≤ score q ((A p).erase g) := by
        unfold score
        split_ifs <;> omega
      omega
  have t := sum_le_sum (s := univ) fun i _ => d i
  simp [sum_add_distrib,total f] at t
  omega

lemma raw {i j : Fin n} (q : Fin m) (r : rigid q A i) (three : (A j).card = 3)
    (small : (A i).card ≤ 2) : ∀ k, ∃ Z, Short Z (A k) ∧ score q Z ≤ score q (A i) := by
  rcases r with w|w
  · obtain ⟨Z,u,z⟩ := w j
    have := (upper q Z).2.1 (by have := sizes u; omega)
    have b := bound Z
    rw [score, if_pos three.ge] at z
    omega
  exact w

lemma nonempty (f : Full A) (h : m+5 = 3*n) (r : ∀ i, i ≠ b → rigid q A i)
    {j : Fin n} (three : (A j).card = 3) (bb : 2 ≤ (A b).card) :
    ∀ i, 1 ≤ (A i).card := by
  intro k
  by_contra! e
  have d (i : Fin n) : (A i).card = (if (A i).card = 3 then 3 else 0) +
      if i = b ∧ (A b).card = 2 then 2 else 0 := by
    have u := noLarge f h r i
    by_cases eq : i = b
    · subst i; split_ifs <;> omega
    have : (A i).card = 0 ∨ (A i).card = 3 := by
      by_contra! t
      obtain ⟨Z,s,z⟩ := raw q (r i eq) three (by omega) k
      have vk := (upper q (A i)).2.2 (by omega) (by omega)
      have : Z.card = 0 := by have := sizes s; omega
      rw [score,if_neg (by omega),if_pos this] at z
      omega
    simp only [eq,false_and, if_false,add_zero]
    split_ifs <;> omega
  have w : (∑ i, (A i).card) = ∑ i, ((if (A i).card = 3 then 3 else 0) +
      if i = b ∧ (A b).card = 2 then 2 else 0) := sum_congr rfl (fun i _ => d i)
  rw [total f,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at w
  by_cases hb : (A b).card = 2
  · simp only [hb, and_true, sum_ite_eq',mem_univ,if_true] at w
    omega
  · simp only [hb,and_false,if_false,sum_const_zero] at w
    omega

lemma impossible (f : Full A) (h : m+5 = 3*n) (r : ∀ i, i ≠ b → rigid q A i)
    {j : Fin n} (three : (A j).card = 3) (bb : 2 ≤ (A b).card) : False := by
  have nz := nonempty f h r three bb
  obtain ⟨p,hp,_⟩ := f q
  have le (i k : Fin n) (a : i ≠ b) (s : (A i).card ≤ 2) (t : (A k).card ≤ 2)
      (z : q ∉ A k ∨ (A k).card = 1) : score q (A k) ≤ score q (A i) := by
    obtain ⟨Y,w,l⟩ := raw q (r i a) three s k
    exact (after q z (nz k) t w).trans l
  have extra : ∃ u, u ≠ p ∧ u ≠ b ∧ (A u).card ≤ 2 := by
    by_contra no
    have d (i : Fin n) : 3 ≤ (A i).card + (if i = p then 2 else 0) +
          (if i = b then 1 else 0) := by
      have := nz i
      by_cases e : i = p
      · rw [if_pos e]; omega
      by_cases a : i = b
      · subst i; rw [if_pos rfl]; omega
      have : ¬ (A i).card ≤ 2 := fun s => no ⟨i,e,a,s⟩
      omega
    have w := sum_le_sum (s := univ) fun i _ => d i
    simp [sum_add_distrib,total f] at w
    omega
  obtain ⟨u,up,ub,su⟩ := extra
  have qu : q ∉ A u := fun a => up ((f q).unique a hp)
  have sp : 2 ≤ (A p).card := by
    by_contra! t
    have one : (A p).card = 1 := by have := nz p; omega
    have w := le u p ub su (by omega) (.inr one)
    have t := bound (A u)
    have u1 := nz u
    rw [score,if_neg (by omega),if_neg (by omega),if_pos hp] at w
    unfold score at w
    split_ifs at w <;> omega
  have d (i : Fin n) : 3 ≤ (A i).card + (if i = p then 1 else 0) +
        (if i = b then 1 else 0) + (if i = u then 2 else 0) := by
    have ni := nz i
    by_cases e : i = p
    · subst i; rw [if_pos rfl]; omega
    by_cases a : i = b
    · subst i; rw [if_pos rfl]; omega
    by_cases l : i = u
    · rw [if_pos l]; omega
    by_contra! t
    have si : (A i).card ≤ 2 := by omega
    have qi : q ∉ A i := fun z => e ((f q).unique z hp)
    have eq := distinct qi qu ni si (nz u) su
      (le_antisymm (le u i ub su si (.inl qi)) (le i u a si su (.inl qu)))
    obtain ⟨x,hx⟩ := card_pos.mp ni
    exact l ((f x).unique hx (eq ▸ hx))
  have w := sum_le_sum (s := univ) fun i _ => d i
  simp [sum_add_distrib,total f] at w
  omega

noncomputable def utility (b : Fin n) (q : Fin m) (i : Fin n) (X : Bag m) : ℝ :=
  if i = b then (if 2 ≤ X.card then 1 else 0) else score q X

lemma good {p : Fin n} (f : Full A) (hp : q ∈ A p) (sp : (A p).card = 2)
    (sb : (A b).card = 3) (ds : ∀ i, i ≠ p → (A i).card = 1 ∨ (A i).card = 3) :
    ∀ i j, Test (utility b q i) (A i) (A j) := by
  intro i j
  by_cases eq : i = j
  · subst i; exact .inl le_rfl
  by_cases ib : i = b
  · subst i
    left
    simp only [utility,sb,show 2 ≤ 3 by decide,if_true]
    split <;> norm_num
  rw [test_iff (EfRestore.apart f eq)]
  simp only [utility,ib,if_false,Nat.cast_le]
  have small (k : Fin n) (h : (A k).card ≠ 3) :
      (A k).card ≤ 2 ∧ M m ≤ score q (A k) := by
    by_cases e : k = p
    · subst k; unfold score; split_ifs <;> omega
    have u := (ds k e).resolve_right h
    unfold score
    split_ifs <;> omega
  by_cases ti : (A i).card = 3
  · left
    refine ⟨_,.inl rfl,?_⟩
    rw [show score q (A i) = 4*M m by simp [score,ti]]
    exact (upper q _).1
  have val : M m ≤ score q (A i) := (small i ti).2
  by_cases tj : (A j).card = 3
  · left
    have nj : q ∉ A j := fun hj => by
      have := (f q).unique hp hj
      subst j
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A j).card by omega)
    have nk : q ∉ (A j).erase x := fun hy => nj (mem_of_mem_erase hy)
    have tk : ((A j).erase x).card = 2 := by rw [card_erase_of_mem hx,tj]
    refine ⟨_,.inr ⟨x,hx,rfl⟩,?_⟩
    simpa [score,tk,nk] using (bound ((A j).erase x)).le.trans val
  have jt : (A j).card ≤ 2 := (small j tj).1
  by_cases ip : i = p
  · subst i
    left
    have jj := (ds j (Ne.symm eq)).resolve_right tj
    refine ⟨_,.inl rfl,?_⟩
    have := bound (A j)
    unfold score
    split_ifs <;> omega
  right
  have si := (ds i ip).resolve_right ti
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A i).card by omega)
  have tk : ((A i).erase x).card = 0 := by rw [card_erase_of_mem hx,si]
  refine ⟨_,.inr ⟨x,hx,rfl⟩,?_⟩
  rw [show score q ((A i).erase x) = 3*M m by simp [score,tk]]
  exact (upper q _).2.1 jt

lemma build {n : ℕ} :
    ∃ q : Fin (3*n+7), Fair (utility (0 : Fin (n+4)) q) := by
  let p : Fin (n+4) := ⟨1,by omega⟩
  let a : Fin (n+4) := ⟨2,by omega⟩
  let c : Fin (n+4) := ⟨3,by omega⟩
  let d (i : Fin (n+4)) := if i = p then 2 else if i = a ∨ i = c then 1 else 3
  have pa : p ≠ a := by simp [p,a,Fin.ext_iff]
  have pc : p ≠ c := by simp [p,c,Fin.ext_iff]
  have ac : a ≠ c := by simp [a,c,Fin.ext_iff]
  have hd : (∑ i, d i) = (univ : Bag (3*n+7)).card := by
    have ht (i : Fin (n+4)) : d i + (if i = p then 1 else 0) +
        (if i = a then 2 else 0) + (if i = c then 2 else 0) = 3 := by
      unfold d
      split_ifs <;> grind
    have h := sum_congr (show (univ : Finset (Fin (n+4))) = univ from rfl) (fun i _ => ht i)
    simp [sum_add_distrib] at h
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨B,_,ff,sz⟩ := EfPivot.splitBy _ d hd
  have sp : (B p).card = 2 := by simp [sz,d]
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (B p).card by omega)
  have sb : (B 0).card = 3 := by simp [sz,d,a,p,c,Fin.ext_iff]
  have full : Full B := fun x => ff x (mem_univ x)
  refine ⟨q,B,full,good full hq sp sb ?_⟩
  intro i e
  simp only [sz,d,if_neg e]
  split <;> simp

lemma obstruction (f : Full A) (hn : 4 ≤ n) (h : m+5 = 3*n)
    (pass : ∀ i j, Test (utility b q i) (A i) (A j)) :
    ∃ i, i ≠ b ∧ (∃ j, ∀ Z, Short Z (A i) → score q Z < score q (A j)) ∧
      (∃ k, ∀ Z, Short Z (A k) → score q (A i) < score q Z) := by
  by_contra no
  have r (i) (ib : i ≠ b) : rigid q A i := by
    unfold rigid
    by_contra! ne
    exact no ⟨i,ib,ne⟩
  obtain ⟨j,three⟩ := hasThree f hn h r
  apply impossible f h r three
  by_contra! s
  have ne : b ≠ j := fun e => by subst j; omega
  rcases (test_iff (EfRestore.apart f ne)).mp (pass b j) with ⟨Z,u,w⟩|⟨Z,u,w⟩
  · have hs := sizes u
    norm_num [utility,show 2 ≤ Z.card by omega,show ¬2 ≤ (A b).card by omega] at w
  · have hs := sizes u
    norm_num [utility,show ¬2 ≤ Z.card by omega,three] at w
end EfSides

open EfVacant EfRestore in
theorem ef1_both_deletion_sides_required (n : ℕ) :
    ∃ v : Bag (3*n+7) → ℝ,
      let u : Values (n+4) (3*n+7) := fun i X =>
        if i = 0 then (if 2 ≤ X.card then 1 else 0) else v X
      Fair u ∧ ∀ A : Parts (n+4) (3*n+7), Full A →
        (∀ i j, Test (u i) (A i) (A j)) →
        ∃ i, i ≠ 0 ∧ (∃ j, ∀ Z, Short Z (A i) → v Z < v (A j)) ∧
          (∃ k, ∀ Z, Short Z (A k) → v (A i) < v Z) := by
  obtain ⟨q,w⟩ := EfSides.build (n := n)
  refine ⟨fun X => (EfSides.score q X : ℝ),w,?_⟩
  intro A f pass
  obtain ⟨i,ib,⟨j,t⟩,⟨k,s⟩⟩ :=
    EfSides.obstruction (b := 0) (q := q) f (by omega) (by omega) pass
  exact ⟨i,ib,⟨j,fun Z d => Nat.cast_lt.mpr (t Z d)⟩,
    ⟨k,fun Z d => Nat.cast_lt.mpr (s Z d)⟩⟩
