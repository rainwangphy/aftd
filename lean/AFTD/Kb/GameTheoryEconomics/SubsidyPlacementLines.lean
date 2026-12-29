import AFTD.Prelude

/-!
# subsidy_placement_lines

Topic: fair_division   Node: 10cf94effedc

Provenance: helper lemma. OP-4525, IN-3117. Counting placements with common increments for the one-dollar question of arXiv:2612.40813, Section 6. Motivated by the five-partner median bound and experiments 89323 and 89325.

Take a subset D of the n positions, a natural number s at most the size r of its complement, and suppose |D| times (r minus s) is at most r plus one. At each permutation p of the n positions, mark a position f(p) in D and give a real score M(p,j) at each position j. Scores at positions of D depend only on the restriction of p to D. There is a permutation p and a position i in D such that for at most s positions k outside D, the score at i after interchanging p(i) with p(k) is strictly larger than the original marked score.
-/

set_option maxHeartbeats 1400000
open Finset

namespace SubsidyPlacement
variable {n : ℕ}
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
def turn (p : P n) (i j : Fin n) : P n :=
  (Equiv.swap i j).trans p

def turnEquiv (i j : Fin n) : P n ≃ P n where
  toFun p := turn p i j
  invFun p := turn p i j
  left_inv p := by ext a; simp [turn]
  right_inv p := by ext a; simp [turn]

lemma samePlaying (D : Finset (Fin n)) (p : P n) (i t k : Fin n)
    (ht : t ∈ insert i Dᶜ) (hk : k ∈ Dᶜ) :
    ∀ j ∈ D, turn (turn p i t) i k j = turn p i (Equiv.swap i t k) j := by
  intro j hj
  by_cases ji : j = i
  · subst j; simp [turn]
  have jt : j ≠ t := by
    rintro rfl
    rcases mem_insert.mp ht with h|h
    · exact ji h
    · exact (mem_compl.mp h) hj
  have jk : j ≠ k := by rintro rfl; exact (mem_compl.mp hk) hj
  have jz : j ≠ Equiv.swap i t k := by
    intro h
    have e := congrArg (Equiv.swap i t) h
    rw [Equiv.swap_apply_of_ne_of_ne ji jt, Equiv.swap_apply_self] at e
    exact jk e
  simp only [turn,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ji jk,
    Equiv.swap_apply_of_ne_of_ne ji jt,Equiv.swap_apply_of_ne_of_ne ji jz]

lemma stepBound (D : Finset (Fin n)) (M : P n → Fin n → ℝ) (p : P n) (i t : Fin n)
    (ht : t ∈ insert i Dᶜ) (s : ℕ)
    (hi : i ∈ D) (u₀ : P n → Fin n)
    (hc : ∀ u v : P n, (∀ j ∈ D, u j = v j) → ∀ j ∈ D, M u j = M v j)
    (ha : ∀ u : P n, s < (Dᶜ.filter fun k => M u (u₀ u) < M (turn u i k) i).card) :
    s < ((insert i Dᶜ).filter fun k =>
      M (turn p i t) (u₀ (turn p i t)) < M (turn p i k) i).card := by
  classical
  let L := Dᶜ.filter fun k => M (turn p i t) (u₀ (turn p i t)) < M (turn (turn p i t) i k) i
  have sub : L.image (Equiv.swap i t) ⊆ ((insert i Dᶜ).filter fun k =>
      M (turn p i t) (u₀ (turn p i t)) < M (turn p i k) i) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hg⟩ := mem_filter.mp hk
    rw [hc _ _ (samePlaying D p i t k ht hd) i hi] at hg
    refine mem_filter.mpr ⟨?_,hg⟩
    by_cases ki : k = i
    · exact ((mem_compl.mp hd) (ki.symm ▸ hi)).elim
    by_cases kt : k = t
    · simp [kt]
    rw [Equiv.swap_apply_of_ne_of_ne ki kt]
    exact mem_insert_of_mem hd
  have le := card_le_card sub
  rw [card_image_of_injective _ (Equiv.swap i t).injective] at le
  exact lt_of_lt_of_le (ha _) le

lemma lineBounds (D : Finset (Fin n)) (M : P n → Fin n → ℝ)
    (f : P n → Fin n) (s : ℕ) (hs : s ≤ Dᶜ.card)
    (hc : ∀ u v : P n, (∀ j ∈ D, u j = v j) → ∀ j ∈ D, M u j = M v j)
    (ha : ∀ u : P n, ∀ i ∈ D, s < (Dᶜ.filter fun k => M u (f u) < M (turn u i k) i).card)
    (p : P n) (i : Fin n) (hi : i ∈ D) :
    let L := (insert i Dᶜ).filter fun k => f (turn p i k) = i
    L.card ≤ Dᶜ.card - s ∧
      ((∀ q, M q (f q) ≤ M p (f p)) → f p ≠ i → L.card < Dᶜ.card - s) := by
  classical
  let V := insert i Dᶜ
  let L := V.filter fun k => f (turn p i k) = i
  have sz : V.card = Dᶜ.card + 1 := card_insert_of_notMem (by simp [hi])
  have aux (t : Fin n) (ht : t ∈ V)
      (mx : ∀ k ∈ L, M (turn p i k) i ≤ M (turn p i t) (f (turn p i t))) :
      L.card + (V.filter fun k => M (turn p i t) (f (turn p i t)) < M (turn p i k) i).card
        ≤ V.card := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · refine disjoint_left.mpr fun k h hk => ?_
      exact (not_lt.mpr (mx k h)) (mem_filter.mp hk).2
  have big := fun t ht => stepBound D M p i t ht s hi f hc (fun u => ha u i hi)
  change L.card ≤ Dᶜ.card - s ∧ _
  constructor
  · by_cases ne : L.Nonempty
    · obtain ⟨t,ht,ho⟩ := exists_max_image L (fun k => M (turn p i k) i) ne
      obtain ⟨h1,h2⟩ := mem_filter.mp ht
      have le := aux t h1 (by rw [h2]; exact ho)
      have lt := big t h1
      change s < (V.filter fun k => M (turn p i t) (f (turn p i t)) < M (turn p i k) i).card at lt
      omega
    · simp [not_nonempty_iff_eq_empty.mp ne]
  · intro mx ne
    have h0 : i ∈ V := mem_insert_self _ _
    have id : turn p i i = p := by ext k; simp [turn]
    let A := Dᶜ.filter fun k => M p (f p) < M (turn p i k) i
    have hh : s < A.card := ha p i hi
    have dis : Disjoint L A := by
      refine disjoint_left.mpr fun k h hk => ?_
      have he := (mem_filter.mp h).2
      have hb := mx (turn p i k)
      rw [he] at hb
      exact (not_lt.mpr hb) (mem_filter.mp hk).2
    have no : i ∉ L ∪ A := by
      intro h
      rcases mem_union.mp h with a|a
      · exact ne (by simpa only [id] using (mem_filter.mp a).2)
      · exact (mem_compl.mp (mem_filter.mp a).1) hi
    have lt : (L ∪ A).card < V.card := by
      exact card_lt_card ⟨union_subset (filter_subset _ _) ((filter_subset _ _).trans (subset_insert _ _)),fun sub => no (sub h0)⟩
    rw [card_union_of_disjoint dis] at lt
    change L.card < Dᶜ.card - s
    omega

end SubsidyPlacement
open SubsidyPlacement

theorem subsidy_placement_lines {n : ℕ} (D : Finset (Fin n)) (s : ℕ)
    (M : Equiv.Perm (Fin n) → Fin n → ℝ)
    (f : Equiv.Perm (Fin n) → Fin n)
    (hf : ∀ p, f p ∈ D)
    (hs : s ≤ Dᶜ.card) (hd : D.card * (Dᶜ.card - s) ≤ Dᶜ.card + 1)
    (hc : ∀ u v : Equiv.Perm (Fin n), (∀ j ∈ D, u j = v j) → ∀ j ∈ D, M u j = M v j) :
    ∃ p : Equiv.Perm (Fin n), ∃ i ∈ D,
      (Dᶜ.filter fun k => M p (f p) < M ((Equiv.swap i k).trans p) i).card ≤ s := by
  classical
  by_contra! ha
  let N := fun (p : P n) (i : Fin n) => ((insert i Dᶜ).filter fun k => f (turn p i k) = i).card
  have ub (p : P n) (i : Fin n) (hi : i ∈ D) : N p i ≤ Dᶜ.card - s :=
    (lineBounds D M f s hs hc ha p i hi).1
  have id (i : Fin n) (hi : i ∈ D) :
      ∑ p, N p i = ∑ p : P n, if f p = i then Dᶜ.card + 1 else 0 := by
    simp only [N,card_filter]
    rw [sum_comm]
    have rot (k : Fin n) : (∑ p : P n, if f (turn p i k) = i then 1 else 0 : ℕ) =
        ∑ p : P n, if f p = i then 1 else 0 :=
      Equiv.sum_comp (turnEquiv i k) (fun p => if f p = i then 1 else 0)
    rw [sum_congr rfl (fun k _ => rot k), sum_const, smul_eq_mul,
      card_insert_of_notMem (show i ∉ Dᶜ by simp [hi]), mul_sum]
    exact sum_congr rfl fun p _ => by by_cases h : f p = i <;> simp [h]
  have total : (∑ p : P n, ∑ i ∈ D, N p i) = ∑ _ : P n, (Dᶜ.card + 1) := by
    rw [sum_comm,sum_congr rfl id,sum_comm]
    exact sum_congr rfl fun p _ => by simp [hf p]
  have weak (p : P n) : (∑ i ∈ D, N p i) ≤ Dᶜ.card + 1 := by
    calc
      _ ≤ ∑ _i ∈ D, (Dᶜ.card - s) := sum_le_sum (ub p)
      _ ≤ _ := by simpa only [sum_const,smul_eq_mul] using hd
  obtain ⟨p,_,hmax⟩ := exists_max_image (univ : Finset (P n)) (fun p => M p (f p)) univ_nonempty
  have strict : (∑ i ∈ D, N p i) < Dᶜ.card + 1 := by
    by_cases h : 1 < D.card
    · obtain ⟨i,hi,ne⟩ := exists_mem_ne h (f p)
      have lt : N p i < Dᶜ.card - s :=
        (lineBounds D M f s hs hc ha p i hi).2 (fun q => hmax q (mem_univ _)) ne.symm
      calc
        _ < ∑ _i ∈ D, (Dᶜ.card - s) := sum_lt_sum (ub p) ⟨i,hi,lt⟩
        _ ≤ _ := by simpa only [sum_const,smul_eq_mul] using hd
    · calc
        _ ≤ ∑ _i ∈ D, (Dᶜ.card - s) := sum_le_sum (ub p)
        _ < _ := by
          rw [sum_const,smul_eq_mul,show D.card = 1 from le_antisymm (le_of_not_gt h)
            (card_pos.mpr ⟨_,hf p⟩), one_mul]
          omega
  exact (not_lt.mpr total.ge) (sum_lt_sum (fun p _ => weak p) ⟨p,mem_univ _,strict⟩)
