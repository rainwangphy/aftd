import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourNestedReservations
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_nested_deletion_budgets

Topic: fair_division   Node: b69aa5e6ea78

Provenance: original. Related work: Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Sharp budgets for observer-dependent deletions that are fixed over all rivals and apply also to the own bundle. Compare the different public hiding model in https://arxiv.org/abs/1907.02583.

Fix m items and four nonnegative integer deletion budgets b. The following are equivalent. For every four arbitrary real valuations there is a complete allocation and each observer i can delete one fixed subset of at most b i items from the whole allocation, after which its own bundle is at least as valuable to it as each bundle. For every natural j at most m, at most j observers have budget strictly below j. Moreover, when the numerical condition holds, every profile admits such an allocation with deletion sets pairwise comparable by inclusion.
-/

namespace EfQuota
open Finset

def Feasible {n : ℕ} (m : ℕ) (b : Fin n → ℕ) :=
  ∀ j : ℕ, j ≤ m → (univ.filter (fun i => b i < j)).card ≤ j

def Valid {n m : ℕ} (b : Fin n → ℕ) (v : Fin n → Finset (Fin m) → ℝ)
    (a : Fin m → Fin n) (D : Fin n → Finset (Fin m)) : Prop :=
  (∀ i, (D i).card ≤ b i) ∧ ∀ i j,
    v i ((univ.filter (fun g => a g = j)) \ D i) ≤
      v i ((univ.filter (fun g => a g = i)) \ D i)

lemma necessary {n m : ℕ} {b : Fin n → ℕ}
    (h : ∀ v : Fin n → Finset (Fin m) → ℝ, ∃ a D, Valid b v a D) :
    Feasible m b := by
  classical
  intro j hj
  let T := univ.filter (fun g : Fin m => g.val < j)
  have ht : T.card = j := Fin.card_filter_val_lt.trans (min_eq_right hj)
  let v (_ : Fin n) (S : Finset (Fin m)) : ℝ := if (S ∩ T).Nonempty then 1 else 0
  obtain ⟨a,D,hsize,hpass⟩ := h v
  have sub : univ.filter (fun i => b i < j) ⊆ T.image a := by
    intro i hi
    have lt : (D i).card < T.card := by
      rw [ht]
      exact lt_of_le_of_lt (hsize i) (mem_filter.mp hi).2
    obtain ⟨g,hg,ng⟩ := exists_mem_notMem_of_card_lt_card lt
    have hit : (((univ.filter (fun x => a x = a g)) \ D i) ∩ T).Nonempty :=
      ⟨g,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,ng⟩,hg⟩⟩
    have good : (((univ.filter (fun x => a x = i)) \ D i) ∩ T).Nonempty := by
      by_contra miss
      have cmp := hpass i (a g)
      unfold v at cmp
      rw [if_pos hit, if_neg miss] at cmp
      exact (not_lt_of_ge cmp) zero_lt_one
    obtain ⟨x,hx⟩ := good
    obtain ⟨hm,hxt⟩ := mem_inter.mp hx
    exact mem_image.mpr ⟨x,hxt,(mem_filter.mp (mem_sdiff.mp hm).1).2⟩
  exact ((card_le_card sub).trans card_image_le).trans_eq ht

lemma order {n m : ℕ} {b : Fin n → ℕ} (h : Feasible m b) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, min (e i).val m ≤ b i := by
  let F (i : Fin n) := univ.filter (fun p : Fin n => min p.val m ≤ b i)
  have hall (s : Finset (Fin n)) : s.card ≤ (s.biUnion F).card := by
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,top⟩ := s.exists_max_image b hs
      by_cases big : m ≤ b i
      · apply card_le_card
        intro p _
        exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,(min_le_right _ _).trans big⟩⟩
      have below : s ⊆ univ.filter (fun a => b a < b i + 1) := by
        intro a ha
        exact mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_le (top a ha)⟩
      have small : s.card ≤ b i + 1 :=
        (card_le_card below).trans (h _ (Nat.succ_le_of_lt (lt_of_not_ge big)))
      have bound : s.card ≤ n := by simpa using card_le_univ s
      have pre : univ.filter (fun p : Fin n => p.val < b i + 1) ⊆ s.biUnion F := by
        intro p hp
        exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,
          (min_le_left _ _).trans (Nat.le_of_lt_succ (mem_filter.mp hp).2)⟩⟩
      apply le_trans _ (card_le_card pre)
      rw [Fin.card_filter_val_lt]
      exact le_min bound small
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (mem_filter.mp (hmem i)).2⟩

end EfQuota

namespace EfQuota
open EfBox EfWalk Finset

variable {m : ℕ}

/-- Erasing the pending items of a subassignment recovers all its bags
at once. -/
lemma recover {F p : Board m} (e : Extends F p) (s : Col) :
    bag F s \ pending p = bag p s := by
  ext g
  simp only [mem_sdiff,mem_bag,mem_pending]
  cases h : p g with
  | none => simp
  | some a => simp [e g _ h]

lemma distinct {a b c r : Col} (h : full a b c r ≠ 0) :
    Function.Injective (![a,b,c,r] : Fin 4 → Col) := by
  have hs : a ≠ b ∧ a ≠ c ∧ a ≠ r ∧ b ≠ c ∧ b ≠ r ∧ c ≠ r := by
    by_contra no
    exact h (if_neg no)
  obtain ⟨ab,ac,ar,bc,br,cr⟩ := hs
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [ab,ac,ar,bc,br,cr,Ne.symm ab,Ne.symm ac,Ne.symm ar,Ne.symm bc,Ne.symm br,Ne.symm cr]

lemma nested {F P Q R : Board m} (fp : Extends F P) (pq : Extends P Q) (qr : Extends Q R) :
    Monotone (fun i : Fin 4 => pending (![F,P,Q,R] i)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro h <;>
    first | exact le_rfl | exact fp.subset | exact pq.subset | exact qr.subset
          | exact (fp.trans pq).subset | exact (pq.trans qr).subset
          | exact (fp.trans (pq.trans qr)).subset | (simp at h)

lemma ordered (v : Fin 4 → Finset (Fin m) → ℝ) :
    ∃ a D, Valid (fun i : Fin 4 => i.val) v a D ∧ Monotone D := by
  obtain ⟨R,hr,allR⟩ := ef1_four_nested_reservations (fun i => v i.castSucc)
  obtain ⟨r,_,best⟩ := exists_max_image univ (fun s => v 3 (bag R s)) univ_nonempty
  obtain ⟨F,P,Q,a,b,c,cf,fp,pq,qr,hp,hq,hfull,ha,hb,hc⟩ := allR r
  let S : Fin 4 → Col := ![a,b,c,r]
  let T : Fin 4 → Board m := ![F,P,Q,R]
  have si : Function.Injective S := distinct hfull
  have ss : Function.Surjective S := Finite.surjective_of_injective si
  have fill (g : Fin m) : ∃ i, F g = some (S i) := by
    obtain ⟨x,hx⟩ := cf g
    obtain ⟨i,hi⟩ := ss x
    exact ⟨i,hx.trans (congrArg some hi.symm)⟩
  choose A hA using fill
  have sub (i : Fin 4) : Extends F (T i) := by
    fin_cases i
    · exact fun _ _ e => e
    · exact fp
    · exact fp.trans pq
    exact fp.trans (pq.trans qr)
  have eq (j i : Fin 4) :
      (univ.filter fun g => A g = j) \ pending (T i) = bag (T i) (S j) := by
    rw [← recover (sub i)]
    congr 1
    ext g
    simp [mem_bag,hA,si.eq_iff]
  refine ⟨A,fun i => pending (T i),⟨?_,?_⟩,nested fp pq qr⟩
  · intro i
    fin_cases i
    · exact (no_pending cf).le
    · exact hp
    · exact hq
    exact hr
  intro i j
  rw [eq,eq]
  fin_cases i
  · exact ha (S j)
  · exact hb (S j)
  · exact hc (S j)
  exact best (S j) (mem_univ _)

def Comparable {n m : ℕ} (D : Fin n → Finset (Fin m)) : Prop :=
  ∀ i j, D i ⊆ D j ∨ D j ⊆ D i

lemma suffice {b : Fin 4 → ℕ} (h : Feasible m b) (v : Fin 4 → Finset (Fin m) → ℝ) :
    ∃ a D, Valid b v a D ∧ Comparable D := by
  obtain ⟨e,he⟩ := order h
  obtain ⟨a,D,⟨small,good⟩,mon⟩ := ordered (fun i => v (e.symm i))
  refine ⟨fun g => e.symm (a g),fun i => D (e i),⟨?_,?_⟩,?_⟩
  · intro i
    have cap : (D (e i)).card ≤ m := by simpa using card_le_univ (D (e i))
    exact (le_min (small (e i)) cap).trans (he i)
  · intro i j
    simpa only [e.symm_apply_apply,e.symm_apply_eq] using good (e i) (e j)
  intro i j
  exact (le_total (e i) (e j)).imp (fun w => mon w) (fun w => mon w)

end EfQuota

open EfQuota in
theorem ef1_four_nested_deletion_budgets {m : ℕ} (b : Fin 4 → ℕ) :
    ((∀ v : Fin 4 → Finset (Fin m) → ℝ, ∃ a D, Valid b v a D) ↔ Feasible m b) ∧
    (Feasible m b → ∀ v : Fin 4 → Finset (Fin m) → ℝ, ∃ a D, Valid b v a D ∧ Comparable D) := by
  refine ⟨⟨necessary,fun h v => ?_⟩,suffice⟩
  obtain ⟨a,D,c,_⟩ := suffice h v
  exact ⟨a,D,c⟩
