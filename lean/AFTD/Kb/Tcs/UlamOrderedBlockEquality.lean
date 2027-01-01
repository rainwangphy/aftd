import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOrderedBlocks
import AFTD.Kb.Tcs.UlamThreePivots
import AFTD.Kb.Tcs.UlamBlockOrderCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_ordered_block_equality

Topic: combinatorics   Node: 0e33a325bb17

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Equality for the all-parameter conditional size bound for ordered blocks with at least three roles.

Suppose a family attains n falling d with n−d at least three and admits n−d successive blocks of symbols per row with pairwise intersection in every corresponding block. Then it consists of all permutations prescribing the same relative order on some n−d symbols.
-/

namespace USeg
open UBound Finset

variable {n t : ℕ} {U : Rules n t} {a : Word n} {p : List (Fin t)} {l r : ℕ}

def Before (a : Word n) (S T : Pool n) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, pos a x < pos a y

lemma intervals (h : Fits U a p l r) :
    ∃ B : Fin t → Pool n, (∀ i ∈ p, U i (B i) ∧ ∀ x ∈ B i, l ≤ pos a x ∧ pos a x < r) ∧
      ∀ i ∈ p, ∀ j ∈ p, i ≠ j → Before a (B i) (B j) ∨ Before a (B j) (B i) := by
  induction p generalizing l with
  | nil => exact ⟨fun _ => ∅, by simp⟩
  | cons i p ih =>
    obtain ⟨k,hk,⟨S,hs,f⟩,hh⟩ := h
    obtain ⟨B,ok,sep⟩ := ih hh
    let B' (j : Fin t) := if j = i then S else B j
    have lt (j : Fin t) (hj : j ∈ p) (ne : j ≠ i) : Before a (B' i) (B' j) := by
      simp only [B',if_pos rfl,if_neg ne]
      exact fun x hx y hy => (f x hx).2.trans_le ((ok j hj).2 y hy).1
    refine ⟨B',?_,?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j
        simp only [B',if_pos rfl]
        exact ⟨hs,fun x hx => ⟨(f x hx).1,(f x hx).2.trans_le (ends hh)⟩⟩
      simp only [B',if_neg e]
      obtain ⟨u,v⟩ := ok j ((List.mem_cons.mp hj).resolve_left e)
      exact ⟨u,fun x hx => ⟨hk.trans (v x hx).1,(v x hx).2⟩⟩
    intro j hj z hz ne
    by_cases e : j = i
    · subst j
      exact Or.inl (lt z ((List.mem_cons.mp hz).resolve_left ne.symm) ne.symm)
    by_cases d : z = i
    · subst z
      exact Or.inr (lt j ((List.mem_cons.mp hj).resolve_left ne) ne)
    simp only [B',if_neg e,if_neg d]
    exact sep _ ((List.mem_cons.mp hj).resolve_left e) _ ((List.mem_cons.mp hz).resolve_left d) ne

def Full (U : Rules n t) : Prop :=
  ∀ a : Word n, ∃ B : Fin t → Pool n, (∀ i, U i (B i)) ∧
    ∀ i j, i ≠ j → Before a (B i) (B j) ∨ Before a (B j) (B i)

lemma full_of_size {F : Fam n} {B : Word n → Fin t → Pool n}
    (ok : Ordered F B) (inter : Overlap F B) (size : n.factorial ≤ t.factorial * F.card) :
    Full (RulesOf F B) := by
  obtain ⟨meet,sub⟩ := from_blocks ok inter
  intro a
  obtain ⟨p,hp,h⟩ := (USeg.count _ meet).2
    (size.trans (Nat.mul_le_mul_left _ (card_le_card sub))) a
  have mem (i : Fin t) := hp.mem_iff.mpr (List.mem_finRange i)
  obtain ⟨V,f,g⟩ := intervals h
  exact ⟨V,fun i => (f _ (mem i)).1,fun i j => g i (mem i) j (mem j)⟩

def passed (U : Rules n t) (i : Fin t) (a : Word n) (k : ℕ) : Prop :=
  ∃ S, U i S ∧ ∀ x ∈ S, pos a x ≤ k

lemma passes (full : Full U) (i : Fin t) (a : Word n) : ∃ k, passed U i a k := by
  obtain ⟨B,h,_⟩ := full a
  exact ⟨n,B i,h i,fun x _ => (a.symm x).isLt.le⟩

open scoped Classical in
noncomputable def rank (full : Full U) (i : Fin t) (a : Word n) := Nat.find (passes full i a)

lemma crossed (full : Full U) (i : Fin t) (a : Word n) (k : ℕ) :
    rank full i a ≤ k ↔ passed U i a k := by
  classical
  unfold rank
  constructor
  · intro h
    obtain ⟨S,w,u⟩ := Nat.find_spec (passes full i a)
    exact ⟨S,w,fun x hx => (u x hx).trans h⟩
  exact Nat.find_min' (passes full i a)

lemma moves (full : Full U) (i : Fin t) : UWinding.Mobile (rank full i) := by
  intro a j k e m ne
  rw [crossed,crossed]
  have h (x : Fin n) : pos a x ≤ m ↔ pos (UWinding.flip a j k) x ≤ m := by
    change (a.symm x).val ≤ m ↔ ((Equiv.swap j k) (a.symm x)).val ≤ m
    by_cases l : a.symm x = j
    · rw [l,Equiv.swap_apply_left]; omega
    by_cases r : a.symm x = k
    · rw [r,Equiv.swap_apply_right]; omega
    rw [Equiv.swap_apply_of_ne_of_ne l r]
  simp only [passed,← h]

variable {i j k : Fin t} {S T : Pool n}

lemma low (meet : Meet U) (full : Full U) (a : Word n) (h : U i S) :
    ∃ x ∈ S, pos a x ≤ rank full i a := by
  obtain ⟨V,hv,e⟩ := (crossed full i a _).mp (le_refl _)
  obtain ⟨x,hx,g⟩ := meet i S V h hv
  exact ⟨x,hx,e x g⟩

lemma high (meet : Meet U) (full : Full U) (a : Word n) (h : U i S) :
    ∃ x ∈ S, rank full i a ≤ pos a x := by
  obtain ⟨x,hx,_⟩ := meet i S S h h
  obtain ⟨y,hy,e⟩ := S.exists_max_image (pos a) ⟨x,hx⟩
  exact ⟨y,hy,(crossed full i a _).mpr ⟨S,h,e⟩⟩

lemma earlier (meet : Meet U) (full : Full U) (ha : U i S) (hb : U j T) (e : Before a S T) :
    rank full i a < rank full j a := by
  obtain ⟨x,hx,f⟩ := high meet full a ha
  obtain ⟨y,hy,g⟩ := low meet full a hb
  exact f.trans_lt ((e x hx y hy).trans_le g)

lemma distinct (meet : Meet U) (full : Full U) (ne : i ≠ j) (a : Word n) :
    rank full i a ≠ rank full j a := by
  obtain ⟨B,h,f⟩ := full a
  rcases f i j ne with e|e
  · exact (earlier meet full (h _) (h _) e).ne
  · exact (earlier meet full (h _) (h _) e).ne'

lemma backward (e : Before a S T) : Before (UWinding.reverse a) T S := by
  intro y hy x hx
  change (a.symm y).rev < (a.symm x).rev
  exact Fin.rev_lt_rev.mpr (e x hx y hy)

lemma opposite (meet : Meet U) (full : Full U) (ne : i ≠ j) (a : Word n) :
    rank full i (UWinding.reverse a) < rank full j (UWinding.reverse a) ↔
      rank full j a < rank full i a := by
  obtain ⟨B,h,f⟩ := full a
  rcases f i j ne with e|e
  · exact iff_of_false (earlier meet full (h j) (h i) (backward e)).not_gt
      (earlier meet full (h i) (h j) e).not_gt
  · exact iff_of_true (earlier meet full (h i) (h j) (backward e))
      (earlier meet full (h j) (h i) e)

lemma tight (meet : Meet U) (full : Full U) (ij : i ≠ j) (ik : i ≠ k)
    (l : rank full j a + 1 = rank full i a) (r : rank full i a + 1 = rank full k a) :
    ∃ x, U i {x} := by
  obtain ⟨B,h,f⟩ := full a
  have bl := (f j i ij.symm).resolve_right fun e =>
    (earlier meet full (h i) (h j) e).not_ge (by omega)
  have br := (f i k ik).resolve_right fun e =>
    (earlier meet full (h k) (h i) e).not_ge (by omega)
  obtain ⟨y,hy,u⟩ := high meet full a (h j)
  obtain ⟨z,hz,v⟩ := low meet full a (h k)
  have eq (x : Fin n) (hx : x ∈ B i) : pos a x = rank full i a := by
    have := bl y hy x hx
    have := br x hx z hz
    omega
  obtain ⟨x,hx,_⟩ := meet i _ _ (h i) (h i)
  have one : B i = {x} := by
    ext w
    rw [mem_singleton]
    exact ⟨fun hw => a.symm.injective (Fin.ext ((eq w hw).trans (eq x hx).symm)),
      fun he => he.symm ▸ hx⟩
  exact ⟨x,one ▸ h i⟩

lemma singleton_winner (meet : Meet U) (full : Full U) (ht : 3 ≤ t) (i : Fin t) :
    ∃ x, U i {x} := by
  have sz : 1 < (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp sz
  have ij := (mem_erase.mp hj).1.symm
  have ik := (mem_erase.mp hk).1.symm
  obtain ⟨a,eq⟩ := ulam_three_pivots _ _ _ (moves full i) (moves full j) (moves full k)
    (distinct meet full ij) (distinct meet full ik) (distinct meet full jk)
    (opposite meet full ij) (opposite meet full ik)
  rcases eq with ⟨l,r⟩|⟨l,r⟩
  · exact tight meet full ij ik l r
  · exact tight meet full ik ij l r

end USeg

open UBound Finset USeg

theorem ulam_ordered_block_equality {n d : ℕ} (hd : d+2 < n) (F : Fam n)
    (B : Word n → Fin (n-d) → Pool n)
    (ok : ∀ a ∈ F, ∀ i j, i < j → ∀ x ∈ B a i, ∀ y ∈ B a j, pos a x < pos a y)
    (inter : ∀ a ∈ F, ∀ b ∈ F, ∀ i, ∃ x ∈ B a i, x ∈ B b i)
    (size : F.card = n.descFactorial d) :
    ∃ (A : Pool n) (τ : Word n), A.card = n-d ∧
      ∀ a : Word n, a ∈ F ↔ ∀ x ∈ A, ∀ y ∈ A, (a.symm x < a.symm y ↔ τ.symm x < τ.symm y) := by
  classical
  have dn : d ≤ n := by omega
  have meet := (from_blocks (B:=B) ok inter).1
  have all := full_of_size (B:=B) ok inter (by rw [size,Nat.factorial_mul_descFactorial dn])
  choose x hx using singleton_winner meet all (by omega)
  have inside (a : Word n) (ha : a ∈ F) (i : Fin (n-d)) : x i ∈ B a i := by
    obtain ⟨y,hy,h⟩ := meet i _ _ (hx i) ⟨a,ha,rfl⟩
    exact mem_singleton.mp hy ▸ h
  let C : Fam n := univ.filter fun a => StrictMono (fun i => pos a (x i))
  have mem (a) : a ∈ C ↔ StrictMono (fun i => pos a (x i)) := by simp [C]
  have sub : F ⊆ C := by
    intro a ha
    exact (mem a).mpr fun i j lt => ok a ha i j lt _ (inside a ha i) _ (inside a ha j)
  have eq : F = C := by
    apply eq_of_subset_of_card_le sub
    rw [size]
    apply ulam_ordered_blocks dn C (fun _ i => {x i})
    · intro a ha i j lt u hu v hv
      rw [mem_singleton.mp hu,mem_singleton.mp hv]
      exact (mem a).mp ha lt
    · exact fun _ _ _ _ i => ⟨_,mem_singleton_self _,mem_singleton_self _⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < F.card by
    rw [size]
    exact Nat.descFactorial_pos.mpr dn)
  have tau := (mem w).mp (sub hw)
  have xi : Function.Injective x := fun i j e => tau.injective (congrArg (pos w) e)
  refine ⟨univ.image x,w,by rw [card_image_of_injective _ xi,card_univ,Fintype.card_fin],?_⟩
  intro a
  rw [eq,mem]
  constructor
  · intro ma u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact ma.lt_iff_lt.trans tau.lt_iff_lt.symm
  · intro h i j lt
    exact (h _ (mem_image_of_mem x (mem_univ i)) _ (mem_image_of_mem x (mem_univ j))).mpr (tau lt)
