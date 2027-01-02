import AFTD.Prelude

/-!
# not_st_always_centers

Topic: graphs   Node: 9421aa930052

Provenance: original. Related work: IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md.

It is false that for every R from Fin 10 to finite sets of natural numbers, if each R(t) has cardinality at least three and is contained in {0,...,15}, and for each i in {0,...,15} there is t with i in R(t), then there exist a finite set A of naturals and naturals l and r with the following properties. A is contained in {0,...,15}, l and r belong to A, l < r, every a in A satisfies l ≤ a ≤ r, and for every a in A, a+1 is outside A. For every natural i with l < i < r, if some a in A satisfies a+1=i or i+1=a, then some t satisfies i in R(t) and there exists b in A with b in R(t).
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace STCenters

def rows : Fin 10 → Finset ℕ :=
  ![{0,2,15}, {0,3,15}, {0,12,15}, {0,13,15}, {1,6,11},
    {1,7,11}, {1,10,12}, {3,5,14}, {4,8,14}, {4,9,14}]

-- The union of the rows containing a given position.
def contacts : ℕ → List ℕ
  | 0 => [0,2,3,12,13,15]
  | 1 => [1,6,7,10,11,12]
  | 2 => [0,2,15]
  | 3 => [0,3,5,14,15]
  | 4 => [4,8,9,14]
  | 5 => [3,5,14]
  | 6 => [1,6,11]
  | 7 => [1,7,11]
  | 8 => [4,8,14]
  | 9 => [4,9,14]
  | 10 => [1,10,12]
  | 11 => [1,6,7,11]
  | 12 => [0,1,10,12,15]
  | 13 => [0,13,15]
  | 14 => [3,4,5,8,9,14]
  | 15 => [0,2,3,12,13,15]
  | _ => []

lemma includes : ∀ t : Fin 10, ∀ i ∈ rows t, ∀ b ∈ rows t, b ∈ contacts i := by
  decide +kernel

-- A position inside the span, next to a center, with no row to a center.
def blocked (L : List ℕ) (i : ℕ) : Bool :=
  (L.any fun a => decide (a+1 = i ∨ i+1 = a)) &&
    ((L.any fun u => decide (u < i)) &&
      ((L.any fun v => decide (i < v)) &&
        decide (∀ b ∈ L, b ∉ contacts i)))

def reject (L : List ℕ) : Bool :=
  decide (∀ a ∈ L, ∀ b ∈ L, a = b) || (List.range 16).any (blocked L)

-- Enumerate from right to left, skipping the inclusion branch when
-- it would put consecutive positions into the list.
def check : ℕ → List ℕ → Bool
  | 0, L => reject L
  | n+1, L => check n L && (L.contains (n+1) || check n (n :: L))

lemma checked : check 16 [] = true := by
  decide +kernel

lemma extract (A : Finset ℕ) (apart : ∀ a ∈ A, a+1 ∉ A)
    (n : ℕ) (L : List ℕ) (ok : check n L = true)
    (suffix : ∀ a : ℕ, a ∈ L ↔ a ∈ A ∧ n ≤ a) :
    ∃ K : List ℕ, (∀ a, a ∈ K ↔ a ∈ A) ∧ reject K = true := by
  induction n generalizing L with
  | zero =>
    exact ⟨L, fun a => by simpa using suffix a, ok⟩
  | succ n ih =>
    rw [check, Bool.and_eq_true] at ok
    by_cases h : n ∈ A
    · have take : check n (n :: L) = true := by
        have either := ok.2
        rw [Bool.or_eq_true] at either
        rcases either with bad | good
        · have mem : n+1 ∈ L := by simpa using bad
          exact (apart n h ((suffix _).mp mem).1).elim
        exact good
      refine ih (n :: L) take ?_
      intro a
      rw [List.mem_cons, suffix]
      by_cases e : a = n
      · subst a
        simp [h]
      constructor
      · rintro (eq | ⟨ha,lb⟩)
        · exact (e eq).elim
        exact ⟨ha, by omega⟩
      exact fun ⟨ha,lb⟩ => Or.inr ⟨ha, by omega⟩
    refine ih L ok.1 ?_
    intro a
    rw [suffix]
    refine ⟨fun ha => ⟨ha.1, by omega⟩, fun ha => ⟨ha.1, ?_⟩⟩
    have ne : a ≠ n := fun e => h (e ▸ ha.1)
    omega

end STCenters

open STCenters

theorem not_st_always_centers :
    ¬ ∀ R : Fin 10 → Finset ℕ,
      (∀ t, 3 ≤ (R t).card ∧ R t ⊆ Finset.range 16) →
      (∀ i ∈ Finset.range 16, ∃ t, i ∈ R t) →
      ∃ (A : Finset ℕ) (l r : ℕ),
        A ⊆ Finset.range 16 ∧ l ∈ A ∧ r ∈ A ∧ l < r ∧
        (∀ a ∈ A, l ≤ a ∧ a ≤ r) ∧ (∀ a ∈ A, a+1 ∉ A) ∧
        ∀ i : ℕ, l < i → i < r → (∃ a ∈ A, a+1 = i ∨ i+1 = a) →
          ∃ t, i ∈ R t ∧ ∃ b ∈ A, b ∈ R t := by
  intro all
  obtain ⟨A,l,r,sub,hl,hr,lt,bounds,apart,join⟩ :=
    all rows (by decide +kernel) (by decide +kernel)
  have init : ∀ a : ℕ, a ∈ ([] : List ℕ) ↔ a ∈ A ∧ 16 ≤ a := by
    intro a
    exact iff_of_false (by simp) (fun h => (Finset.mem_range.mp (sub h.1)).not_ge h.2)
  obtain ⟨K,mem,bad⟩ := STCenters.extract A apart 16 [] checked init
  simp only [reject, blocked, Bool.or_eq_true, Bool.and_eq_true,
    List.any_eq_true, decide_eq_true_eq] at bad
  rcases bad with single | ⟨i,_,⟨a,ha,edge⟩,⟨u,hu,before⟩,⟨v,hv,after⟩,miss⟩
  · exact lt.ne (single l ((mem l).mpr hl) r ((mem r).mpr hr))
  have left := (bounds u ((mem u).mp hu)).1.trans_lt before
  have right := after.trans_le (bounds v ((mem v).mp hv)).2
  obtain ⟨t,hi,b,hb,bt⟩ := join i left right ⟨a,(mem a).mp ha,edge⟩
  exact miss b ((mem b).mpr hb) (includes t i hi b bt)
