import AFTD.Prelude

/-!
# ef1_two_types_arbitrary_values

Topic: fair_division   Node: 640348f5d923

Provenance: original. Related work: OP-4560. Unbounded item and agent counts with two interchangeable classes. This removes additivity and sign constraints in this setting. Inspired by reduction modulo the agent count, experiment 79558.

For every positive number n of agents and natural counts M,N of two types of items, let each agent i value a bundle by an arbitrary real function v_i of the two natural counts. There is a pair of nonnegative integer counts for each agent, with totals M and N respectively, so that for every i,j the value to i of i’s pair is at least the value to i of j’s pair, either immediately or after decreasing one positive coordinate of either pair by one.
-/

namespace Ef1Corners
open Finset
abbrev Point := ℕ × ℕ
def Accept (v : ℕ → ℕ → ℝ) (p q : Point) : Prop :=
  v q.1 q.2 ≤ v p.1 p.2 ∨
  (0 < p.1 ∧ v q.1 q.2 ≤ v (p.1-1) p.2) ∨
  (0 < p.2 ∧ v q.1 q.2 ≤ v p.1 (p.2-1)) ∨
  (0 < q.1 ∧ v (q.1-1) q.2 ≤ v p.1 p.2) ∨
  (0 < q.2 ∧ v q.1 (q.2-1) ≤ v p.1 p.2)
def Near (p q : Point) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ q.2+1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ q.1+1 = p.1))
theorem near (v : ℕ → ℕ → ℝ) {p q : Point} (h : Near p q) : Accept v p q ∧ Accept v q p := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [Near] at h
  rcases h with ⟨rfl,h|h⟩|⟨rfl,h|h⟩
  · subst d; simp [Accept]
  · subst b; simp [Accept]
  · subst c; simp [Accept]
  · subst a; simp [Accept]

variable {n : ℕ}
theorem pick (P Q : Finset (Fin n)) (h : ∀ i, i ∈ P ∨ i ∈ Q) (a b : ℕ)
    (hab : a+b ≤ n) (ha : a ≤ P.card) (hb : b ≤ Q.card) :
    ∃ A B : Finset (Fin n), A ⊆ P ∧ B ⊆ Q ∧ A.card = a ∧ B.card = b ∧ Disjoint A B := by
  have hsub : univ \ Q ⊆ P := fun i hi => (h i).resolve_right (mem_sdiff.mp hi).2
  by_cases hs : a ≤ (univ \ Q).card
  · obtain ⟨A,ha',hA⟩ := exists_subset_card_eq hs
    obtain ⟨B,hb',hB⟩ := exists_subset_card_eq hb
    exact ⟨A,B,ha'.trans hsub,hb',hA,hB,disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp (ha' hx)).2 (hb' hy)⟩
  obtain ⟨A,hu,ha',hA⟩ := exists_subsuperset_card_eq hsub (le_of_not_ge hs) ha
  have hB : b ≤ (univ \ A).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hA]
    omega
  obtain ⟨B,hb',hB⟩ := exists_subset_card_eq hB
  refine ⟨A,B,ha',?_,hA,hB,disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hb' hy)).2 hx⟩
  intro i hi
  by_contra h'
  exact (mem_sdiff.mp (hb' hi)).2 (hu (mem_sdiff.mpr ⟨mem_univ _,h'⟩))

theorem totals (A B : Finset (Fin n)) (hd : Disjoint A B) (p q r : ℕ) :
    (∑ i : Fin n, if i ∈ A then p else if i ∈ B then q else r) =
      A.card*p+B.card*q+(n-A.card-B.card)*r := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ A)]
  simp only [filter_mem_eq_inter,univ_inter,filter_not]
  have hp : (∑ i ∈ A, if i ∈ A then p else if i ∈ B then q else r) = ∑ _i ∈ A, p := by
    exact sum_congr rfl (fun i hi => if_pos hi)
  rw [hp]
  rw [← sum_filter_add_sum_filter_not (univ \ A) (fun i => i ∈ B)]
  have hB : B ⊆ univ \ A := fun _ h => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp hd h⟩
  have he : (univ \ A).filter (fun i => i ∈ B) = B := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hB]
  rw [filter_not,he]
  have hs : (∑ i ∈ B, if i ∈ A then p else if i ∈ B then q else r) = ∑ _i ∈ B, q := by
    apply sum_congr rfl
    intro i hi
    rw [if_neg (disjoint_right.mp hd hi),if_pos hi]
  have ht : (∑ i ∈ (univ \ A) \ B, if i ∈ A then p else if i ∈ B then q else r) =
      ∑ _i ∈ (univ \ A) \ B, r := by
    apply sum_congr rfl
    intro i hi
    rw [if_neg (mem_sdiff.mp (mem_sdiff.mp hi).1).2,if_neg (mem_sdiff.mp hi).2]
  rw [hs,ht,add_assoc]
  simp [card_sdiff_of_subset hB,card_sdiff_of_subset (subset_univ A)]

def Goal (v : Fin n → ℕ → ℕ → ℝ) (M N : ℕ) : Prop :=
  ∃ f : Fin n → Point, (∑ i, (f i).1) = M ∧ (∑ i, (f i).2) = N ∧
    ∀ i j, Accept (v i) (f i) (f j)

theorem three (v : Fin n → ℕ → ℕ → ℝ) (M N : ℕ)
    (A B : Finset (Fin n)) (hd : Disjoint A B) (p q r : Point)
    (rp : Near r p) (rq : Near r q)
    (ap : ∀ i ∈ A, Accept (v i) p q) (bq : ∀ i ∈ B, Accept (v i) q p)
    (eM : A.card*p.1 + B.card*q.1 + (n-A.card-B.card)*r.1 = M)
    (eN : A.card*p.2 + B.card*q.2 + (n-A.card-B.card)*r.2 = N) : Goal v M N := by
  let f (i : Fin n) := if i ∈ A then p else if i ∈ B then q else r
  refine ⟨f,?_,?_,?_⟩
  · simp only [f,apply_ite Prod.fst,totals A B hd,eM]
  · simp only [f,apply_ite Prod.snd,totals A B hd,eN]
  intro i j
  have e (t : Point) : Accept (v i) t t := Or.inl le_rfl
  have fp := near (v i) rp
  have fq := near (v i) rq
  unfold f
  split_ifs with ha hb hc he <;> first
    | exact e _
    | exact fp.1
    | exact fp.2
    | exact fq.1
    | exact fq.2
    | apply ap; assumption
    | apply bq; assumption

theorem totalEq (a b c x e f g k : ℕ) (h : c+a+b = n) (h' : a*e+b*f+c*g = k) :
    a*(x+e)+b*(x+f)+c*(x+g) = n*x+k := by
  rw [← h,← h']
  ring

theorem corners (v : Fin n → ℕ → ℕ → ℝ) (x y a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    Goal v (n*x+a) (n*y+b) := by
  classical
  let P := univ.filter (fun i => v i x y ≤ v i (x+1) y ∨ v i x (y+1) ≤ v i x y)
  let Q := univ.filter (fun i => v i x y ≤ v i x (y+1) ∨ v i (x+1) y ≤ v i x y)
  let O := univ.filter (fun i => v i (x+1) y ≤ v i x y ∨ v i x (y+1) ≤ v i x y)
  let D := univ.filter (fun i => v i x y ≤ v i (x+1) y ∨ v i x y ≤ v i x (y+1))
  have hpq (i : Fin n) : i ∈ P ∨ i ∈ Q := by
    rcases le_total (v i x y) (v i (x+1) y) with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,Or.inr h⟩)
  have hod (i : Fin n) : i ∈ O ∨ i ∈ D := by
    rcases le_total (v i x y) (v i (x+1) y) with h|h
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
  have small (i : Fin n) (hi : i ∉ P ∨ i ∉ Q) : i ∈ O ∩ D := by
    simp only [P,Q,mem_filter,mem_univ,true_and,not_or,not_le] at hi
    simp only [O,D,mem_inter,mem_filter,mem_univ,true_and]
    rcases hi with h|h
    · exact ⟨Or.inl h.1.le,Or.inr h.2.le⟩
    exact ⟨Or.inr h.1.le,Or.inl h.2.le⟩
  by_cases enough : min a (n-b) ≤ P.card ∧ min b (n-a) ≤ Q.card
  · obtain ⟨A,B,hA,hB,hc,hd,hab⟩ := pick P Q hpq _ _ (by omega) enough.1 enough.2
    have ap (i : Fin n) (hi : i ∈ A) : Accept (v i) (x+1,y) (x,y+1) := by
      rcases (mem_filter.mp (hA hi)).2 with h|h <;> simp [Accept,h]
    have bq (i : Fin n) (hi : i ∈ B) : Accept (v i) (x,y+1) (x+1,y) := by
      rcases (mem_filter.mp (hB hi)).2 with h|h <;> simp [Accept,h]
    have h1 : n-A.card-B.card+A.card+B.card=n := by omega
    by_cases h : a+b ≤ n
    · apply three v _ _ A B hab _ _ (x,y) (by simp [Near]) (by simp [Near]) ap bq
      · exact totalEq A.card B.card (n-A.card-B.card) x 1 0 0 a h1 (by simp; omega)
      · exact totalEq A.card B.card (n-A.card-B.card) y 0 1 0 b h1 (by simp; omega)
    apply three v _ _ A B hab _ _ (x+1,y+1) (by simp [Near]) (by simp [Near]) ap bq
    · exact totalEq A.card B.card (n-A.card-B.card) x 1 0 1 a h1 (by simp; omega)
    · exact totalEq A.card B.card (n-A.card-B.card) y 0 1 1 b h1 (by simp; omega)
  have cap : n - max a b ≤ (O ∩ D).card ∧ min a b ≤ (O ∩ D).card := by
    by_cases hp : min a (n-b) ≤ P.card
    · have hs : univ \ Q ⊆ O ∩ D := fun i hi => small i (Or.inr (mem_sdiff.mp hi).2)
      have hw := card_le_card hs
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hw
      omega
    have hs : univ \ P ⊆ O ∩ D := fun i hi => small i (Or.inl (mem_sdiff.mp hi).2)
    have hw := card_le_card hs
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hw
    omega
  obtain ⟨A,B,hA,hB,hc,hd,hab⟩ := pick O D hod (n - max a b) (min a b) (by omega)
    (cap.1.trans (card_le_card inter_subset_left)) (cap.2.trans (card_le_card inter_subset_right))
  have ap (i : Fin n) (hi : i ∈ A) : Accept (v i) (x,y) (x+1,y+1) := by
    rcases (mem_filter.mp (hA hi)).2 with h|h <;> simp [Accept,h]
  have bq (i : Fin n) (hi : i ∈ B) : Accept (v i) (x+1,y+1) (x,y) := by
    rcases (mem_filter.mp (hB hi)).2 with h|h <;> simp [Accept,h]
  have h1 : n-A.card-B.card+A.card+B.card=n := by omega
  by_cases h : a ≤ b
  · apply three v _ _ A B hab _ _ (x,y+1) (by simp [Near]) (by simp [Near]) ap bq
    · exact totalEq A.card B.card (n-A.card-B.card) x 0 1 0 a h1 (by simp; omega)
    · exact totalEq A.card B.card (n-A.card-B.card) y 0 1 1 b h1 (by simp; omega)
  apply three v _ _ A B hab _ _ (x+1,y) (by simp [Near]) (by simp [Near]) ap bq
  · exact totalEq A.card B.card (n-A.card-B.card) x 0 1 1 a h1 (by simp; omega)
  · exact totalEq A.card B.card (n-A.card-B.card) y 0 1 0 b h1 (by simp; omega)

end Ef1Corners

theorem ef1_two_types_arbitrary_values {n : ℕ} (hn : 0 < n) (M N : ℕ)
    (v : Fin n → ℕ → ℕ → ℝ) :
    ∃ f : Fin n → ℕ × ℕ, (∑ i, (f i).1) = M ∧ (∑ i, (f i).2) = N ∧
      ∀ i j,
        let p := f i
        let q := f j
        v i q.1 q.2 ≤ v i p.1 p.2 ∨
        (0 < p.1 ∧ v i q.1 q.2 ≤ v i (p.1-1) p.2) ∨
        (0 < p.2 ∧ v i q.1 q.2 ≤ v i p.1 (p.2-1)) ∨
        (0 < q.1 ∧ v i (q.1-1) q.2 ≤ v i p.1 p.2) ∨
        (0 < q.2 ∧ v i q.1 (q.2-1) ≤ v i p.1 p.2) := by
  have h := Ef1Corners.corners v (M/n) (N/n) (M%n) (N%n)
    (Nat.mod_lt M hn).le (Nat.mod_lt N hn).le
  rw [Nat.div_add_mod,Nat.div_add_mod] at h
  exact h
