import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_common_cut_secretive

Topic: fair_division   Node: 2148e95f6c8b

Provenance: original. Related work: For OP-4560, https://hexagonmath.org/2612.03439v2. Related guarantees for monotone goods appear in https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf on secretive allocation and Theorem 2 of https://paulgoelz.de/papers/variable.pdf on variable groups with connected bundles.

There are k rows of m items each and n known observers, where n+1 = 2k. Each known observer has an arbitrary real set function. For each cut position from 0 through m, all prefixes at that position have equal value to the observer across rows, and all suffixes have equal value across rows. The prefix and suffix values can differ. There are no other assumptions. Some single cut position partitions all rows into the resulting 2k indexed prefixes and suffixes so that after reserving any one of these slots, the n observers can be assigned distinct unreserved slots. Against every slot, an observer weakly prefers the assigned slot, either directly or after removing a single item of the union wherever present.
-/

namespace EfCopies
open Finset

lemma chain {m n k : ℕ} (hn : n+1 = 2*k)
    (P : ℕ → Fin n → Bool → Prop) [∀ t i b, Decidable (P t i b)]
    (hend : ∀ i b, P 0 i b ↔ P m i (!b))
    (move : ∀ t, t < m → ∀ i, ∃ b, P t i b ∧ P (t+1) i b)
    (hall : ∀ t, t ≤ m → ∀ i, P t i true ∨ P t i false) :
    ∃ t, t ≤ m ∧ ∀ b, k ≤ (univ.filter fun i => P t i b).card := by
  let V (t : ℕ) (b : Bool) := univ.filter fun i => P t i b
  have cover (t s : ℕ) (b d : Bool) (h : ∀ i, P t i b ∨ P s i d) :
      k ≤ (V t b).card ∨ k ≤ (V s d).card := by
    have hu : (univ : Finset (Fin n)) ⊆ V t b ∪ V s d := by
      intro i _
      rcases h i with hi|hi
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have hc := (card_le_card hu).trans (card_union_le _ _)
    rw [card_univ,Fintype.card_fin] at hc
    omega
  by_contra! h
  obtain ⟨b,hb⟩ := h 0 (Nat.zero_le m)
  have small (t : ℕ) (ht : t ≤ m) : (V t b).card < k := by
    induction t with
    | zero => exact hb
    | succ t ih =>
      have hprev := ih (by omega)
      obtain ⟨d,hd⟩ := h (t+1) ht
      by_cases he : d = b
      · subst d
        exact hd
      exfalso
      have hu (i : Fin n) : P t i b ∨ P (t+1) i d := by
        obtain ⟨e,he₀,he₁⟩ := move t ht i
        have both : ∀ a b c : Bool, b ≠ a → c = a ∨ c = b := by decide
        rcases both b d e he with heq|heq
        · exact Or.inl (heq ▸ he₀)
        · exact Or.inr (heq ▸ he₁)
      exact (cover t (t+1) b d hu).elim (not_le.mpr hprev) (not_le.mpr hd)
  have hu (i : Fin n) : P 0 i b ∨ P m i b := by
    have h0 := hall 0 (Nat.zero_le m) i
    cases b
    · exact h0.symm.imp id (hend i true).mp
    · exact h0.imp id (hend i false).mp
  exact (cover 0 m b b hu).elim (not_le.mpr hb) (not_le.mpr (small m le_rfl))

end EfCopies

namespace EfCopies
open Finset

lemma sides {n k : ℕ} (hn : n+1 = 2*k) (P : Fin n → Bool → Prop)
    [∀ i b, Decidable (P i b)] (hall : ∀ i, P i true ∨ P i false)
    (hc : ∀ b, k ≤ (univ.filter fun i => P i b).card) (s : Bool × Fin k) :
    ∃ a : Fin n → Bool × Fin k, Function.Injective a ∧ (∀ i, a i ≠ s) ∧
      ∀ i, P i (a i).1 := by
  let N (i : Fin n) := (univ.erase s).filter fun p => P i p.1
  have hh (A : Finset (Fin n)) : A.card ≤ (A.biUnion N).card := by
    by_contra! hsmall
    let U := insert s (A.biUnion N)
    have hu : U.card ≤ A.card := (card_insert_le s (A.biUnion N)).trans hsmall
    have mem (i) (hi : i ∈ A) (p : Bool × Fin k) (hp : P i p.1) : p ∈ U := by
      by_cases he : p = s
      · exact mem_insert.mpr (Or.inl he)
      exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨i,hi,
        mem_filter.mpr ⟨mem_erase.mpr ⟨he,mem_univ _⟩,hp⟩⟩))
    -- A nonempty set of voters covers all copies of at least one side.
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b,hb⟩ : ∃ b, P i b := (hall i).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    have sub : (univ : Finset (Fin k)).image (Prod.mk b) ⊆ U := by
      intro p hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact mem i hi (b,j) hb
    have hlo := card_le_card sub
    rw [card_image_of_injective _ (Prod.mk_right_injective b),card_univ,Fintype.card_fin] at hlo
    -- A missing slot has at least k supporters outside A.
    have ha : A.card ≤ n := by simpa using card_le_univ A
    have hlt : U.card < (univ : Finset (Bool × Fin k)).card := by
      simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      omega
    obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hd : Disjoint A (univ.filter fun j => P j p.1) :=
      disjoint_left.mpr fun j hj h => hp (mem j hj p (mem_filter.mp h).2)
    have hbound : A.card + (univ.filter fun j => P j p.1).card ≤ n := by
      rw [← card_union_of_disjoint hd]
      simpa using card_le_univ (A ∪ (univ.filter fun j => P j p.1))
    have := hc p.1
    omega
  obtain ⟨a,ha,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hh
  exact ⟨a,ha,fun i => (mem_erase.mp (mem_filter.mp (hm i)).1).1,
    fun i => (mem_filter.mp (hm i)).2⟩

end EfCopies

namespace EfCopies
open Finset
variable {k m : ℕ}

abbrev Piece (k m : ℕ) := Finset (Fin k × Fin m)

def strip (m : ℕ) (t : ℕ) (p : Bool × Fin k) : Piece k m :=
  univ.filter fun g => g.1 = p.2 ∧ (if p.1 then g.2.val < t else t ≤ g.2.val)

def Good (v : Piece k m → ℝ) (A D : Piece k m) :=
  v D ≤ v A ∨ ∃ g ∈ A ∪ D, v (D.erase g) ≤ v (A.erase g)

def Choice (v : Piece k m → ℝ) (t : ℕ) (b : Bool) :=
  ∀ j l : Fin k, Good v (strip m t (b,j)) (strip m t (!b,l))

def Uniform (v : Piece k m → ℝ) :=
  ∀ t, t ≤ m → ∀ (b : Bool) (j l : Fin k), v (strip m t (b,j)) = v (strip m t (b,l))

lemma sides_cover (t : ℕ) (g : Fin k × Fin m) : ∃! p, g ∈ strip m t p := by
  by_cases h : g.2.val < t
  · refine ⟨(true,g.1),by simp [strip,h],?_⟩
    rintro ⟨b,j⟩ hj
    cases b <;> simp [strip,h,not_le.mpr h,eq_comm] at hj ⊢
    exact hj
  refine ⟨(false,g.1),by simp [strip,not_lt.mp h],?_⟩
  rintro ⟨b,j⟩ hj
  cases b <;> simp [strip,h,not_lt.mp h,eq_comm] at hj ⊢
  exact hj

lemma strip_end (b : Bool) (j : Fin k) : strip m 0 (b,j) = strip m m (!b,j) := by
  ext g
  cases b <;> simp [strip,g.2.isLt,not_le.mpr g.2.isLt]

lemma choice_end (v : Piece k m → ℝ) (b : Bool) : Choice v 0 b ↔ Choice v m (!b) := by
  unfold Choice
  simp only [strip_end]

lemma any_side {v : Piece k m → ℝ} (hv : Uniform v) (j : Fin k) (t : ℕ) (ht : t ≤ m) :
    Choice v t true ∨ Choice v t false := by
  rcases le_total (v (strip m t (false,j))) (v (strip m t (true,j))) with h|h
  · left
    intro p q
    exact Or.inl (by rw [hv t ht _ q j,hv t ht _ p j]; exact h)
  right
  intro p q
  exact Or.inl (by rw [hv t ht _ q j,hv t ht _ p j]; exact h)

lemma drop {v : Piece k m → ℝ} {A D : Piece k m} (g : Fin k × Fin m)
    (h : v (D.erase g) ≤ v (A.erase g)) : Good v A D := by
  by_cases e : g ∈ A ∪ D
  · exact Or.inr ⟨g,e,h⟩
  rw [mem_union,not_or] at e
  rw [erase_eq_of_notMem e.1,erase_eq_of_notMem e.2] at h
  exact Or.inl h

lemma erase_left (x : Fin m) (p q : Fin k) :
    (strip m x.val (true,p)).erase (q,x) = strip m x.val (true,p) := by
  exact erase_eq_of_notMem (by simp [strip])

lemma erase_right (x : Fin m) (p q : Fin k) :
    (strip m (x.val+1) (false,p)).erase (q,x) = strip m (x.val+1) (false,p) := by
  exact erase_eq_of_notMem (by simp [strip])

lemma grow (x : Fin m) (p : Fin k) :
    (strip m (x.val+1) (true,p)).erase (p,x) = strip m x.val (true,p) := by
  ext ⟨j,y⟩
  simp only [mem_erase,ne_eq,strip,mem_filter,mem_univ,true_and,Prod.mk.injEq,ite_true]
  by_cases e : j = p
  · simp only [e,true_and,ne_eq]
    omega
  simp [e]

lemma shrink (x : Fin m) (p : Fin k) :
    (strip m x.val (false,p)).erase (p,x) = strip m (x.val+1) (false,p) := by
  ext ⟨j,y⟩
  simp only [mem_erase,ne_eq,strip,mem_filter,mem_univ,true_and,Prod.mk.injEq,Bool.false_eq_true,ite_false]
  by_cases e : j = p
  · simp only [e,true_and,ne_eq]
    omega
  simp [e]

lemma step {v : Piece k m → ℝ} (hv : Uniform v) (j : Fin k) (x : Fin m) :
    ∃ b, Choice v x.val b ∧ Choice v (x.val+1) b := by
  rcases le_total (v (strip m (x.val+1) (false,j))) (v (strip m x.val (true,j))) with h|h
  · have ht (p q) : v (strip m (x.val+1) (false,q)) ≤ v (strip m x.val (true,p)) := by
      rw [hv (x.val+1) x.isLt _ q j,hv x.val x.isLt.le _ p j]; exact h
    refine ⟨true,fun p q => drop (q,x) ?_,fun p q => drop (p,x) ?_⟩
    · simp only [Bool.not_true,shrink,erase_left]
      exact ht p q
    simp only [Bool.not_true,erase_right,grow]
    exact ht p q
  have ht (p q) : v (strip m x.val (true,q)) ≤ v (strip m (x.val+1) (false,p)) := by
    rw [hv x.val x.isLt.le _ q j,hv (x.val+1) x.isLt _ p j]; exact h
  refine ⟨false,fun p q => drop (p,x) ?_,fun p q => drop (q,x) ?_⟩
  · simp only [Bool.not_false,erase_left,shrink]
    exact ht p q
  simp only [Bool.not_false,grow,erase_right]
  exact ht p q

end EfCopies

open EfCopies in
theorem ef1_common_cut_secretive {n k m : ℕ} (hn : n+1 = 2*k)
    (v : Fin n → Finset (Fin k × Fin m) → ℝ)
    (hv : ∀ i t, t ≤ m → ∀ (b : Bool) (j l : Fin k),
      v i (strip m t (b,j)) = v i (strip m t (b,l))) :
    ∃ t : ℕ, t ≤ m ∧ (∀ g : Fin k × Fin m, ∃! p, g ∈ strip m t p) ∧
      ∀ s : Bool × Fin k, ∃ a : Fin n → Bool × Fin k, Function.Injective a ∧
        (∀ i, a i ≠ s) ∧ ∀ i p,
          let B := @strip k m t
          v i (B p) ≤ v i (B (a i)) ∨
            ∃ g ∈ B (a i) ∪ B p, v i ((B p).erase g) ≤ v i ((B (a i)).erase g) := by
  classical
  let j : Fin k := ⟨0,by omega⟩
  let P (t : ℕ) (i : Fin n) := Choice (v i) t
  have hall (t) (ht : t ≤ m) (i) : P t i true ∨ P t i false := any_side (hv i) j t ht
  obtain ⟨t,ht,hc⟩ := chain (m := m) hn P (fun i => choice_end (v i))
    (fun x hx i => step (hv i) j ⟨x,hx⟩) hall
  refine ⟨t,ht,sides_cover t,fun s => ?_⟩
  obtain ⟨a,ha,hne,hp⟩ := sides hn (P t) (hall t ht) hc s
  refine ⟨a,ha,hne,fun i p => ?_⟩
  change Good (v i) (strip m t (a i)) (strip m t p)
  rcases p with ⟨b,l⟩
  have h : Choice (v i) t (a i).1 := hp i
  by_cases hb : b = (a i).1
  · subst b
    exact Or.inl (hv i t ht _ l (a i).2).le
  have he : b = !(a i).1 :=
    (show ∀ b c : Bool, b ≠ c → b = !c from by decide) b _ hb
  rw [he]
  exact h _ _
