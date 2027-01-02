import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairCenteredCompletion
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfTransferKeys
import AFTD.Kb.GameTheoryEconomics.UnitBallotPrefixSlack
import AFTD.Kb.GameTheoryEconomics.PermCardValLt
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# tournament_scores_unit_ballots_centered

Topic: social_choice   Node: 66c313e8306e

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. A case of Conjecture 1 with no gaps and symmetric extremes, https://arxiv.org/pdf/2612.15764#page=17. The multiplicities of opposite deviations can differ. Uses the full-interval displacement result of this session.

For n≥2 take a nondecreasing length-n list d of outdegrees realized by a tournament, with each next score at most one more than its predecessor and with the first and last scores summing to n−1. Then there are three permutation ballots with every comparison split and Borda total n−1+d(i) at each candidate i.
-/

open Finset
open scoped Classical

namespace UnitCentered

def Completion : Prop :=
  ∀ (b m : ℕ) (h : Fin m → ℕ), (∀ i, h i ≤ 2*b) → (∑ i, h i = m*b) →
    ∃ A B : Fin (2*b+1) ⊕ Fin m ≃ Fin (2*b+1+m),
      (∀ i, (A (.inl i)).val + b = (B (.inl i)).val + i.val) ∧
      ∀ j, (A (.inr j)).val + b = (B (.inr j)).val + h j

/-- Choose one representative of each displacement, then enumerate the
    remaining rows without making any assumption on their order. -/
lemma enumerate {n b : ℕ} {D : Fin n → ℤ}
    (hit : ∀ k : Fin (2*b+1), ∃ i, D i + b = k.val) :
    ∃ (m : ℕ) (E : Fin (2*b+1) ⊕ Fin m ≃ Fin n),
      ∀ k, D (E (.inl k)) + b = k.val := by
  choose r hr using hit
  have inj : Function.Injective r := by
    intro i j eq
    have a := hr i
    rw [eq,hr] at a
    omega
  let S := univ.image r
  let m := Sᶜ.card
  let s : Fin m ↪o Fin n := Sᶜ.orderEmbOfFin rfl
  have dis (i j) : r i ≠ s j := by
    intro eq
    have mem : s j ∈ Sᶜ := Sᶜ.orderEmbOfFin_mem rfl j
    exact (mem_compl.mp mem) (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  let f : Fin (2*b+1) ⊕ Fin m → Fin n := Sum.elim r s
  have fi : Function.Injective f := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (inj (show r i = r j from e))
    · exact False.elim (dis i j e)
    · exact False.elim (dis j i e.symm)
    · exact congrArg Sum.inr (s.injective (show s i = s j from e))
  have size : Fintype.card (Fin (2*b+1) ⊕ Fin m) = Fintype.card (Fin n) := by
    have a : S.card = 2*b+1 := by
      unfold S
      rw [card_image_of_injective _ inj,
        card_univ,Fintype.card_fin]
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,← a]
    exact card_add_card_compl S
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,size⟩)
  exact ⟨m,E,hr⟩

lemma block_sum {b : ℕ} (f : Fin (2*b+1) → ℤ)
    (hf : ∀ i, f i + b = i.val) : ∑ i, f i = 0 := by
  have neg (i) : f (Fin.revPerm i) = -f i := by
    have := hf i
    have h := hf (Fin.revPerm i)
    rw [Fin.revPerm_apply,Fin.val_rev] at h
    rw [Fin.revPerm_apply]
    omega
  have eq := Equiv.sum_comp Fin.revPerm f
  simp only [neg,sum_neg_distrib] at eq
  omega

lemma differences (complete : Completion) {n b : ℕ} (D : Fin n → ℤ)
    (zero : ∑ i, D i = 0) (bound : ∀ i, -(b:ℤ) ≤ D i ∧ D i ≤ b)
    (hit : ∀ k : Fin (2*b+1), ∃ i, D i + b = k.val) :
    ∃ A B : Equiv.Perm (Fin n), ∀ i, D i = (A i).val - ((B i).val : ℤ) := by
  obtain ⟨m,E,first⟩ := enumerate hit
  have size : 2*b+1+m = n := by simpa using Fintype.card_congr E
  let h (j : Fin m) := (D (E (.inr j)) + b).toNat
  have hval (j) : (h j : ℤ) = D (E (.inr j)) + b :=
    Int.toNat_of_nonneg (by have := bound (E (.inr j)); omega)
  have hb (j) : h j ≤ 2*b := by
    have := bound (E (.inr j))
    have := hval j
    omega
  have sumh : ∑ j, h j = m*b := by
    have eq : (∑ i, D (E i)) = 0 := (Equiv.sum_comp E D).trans zero
    rw [Fintype.sum_sum_type,block_sum _ first,zero_add] at eq
    have z : ∑ j, (h j : ℤ) = (m:ℤ)*b := by
      simp only [hval,sum_add_distrib,eq,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,zero_add]
    exact_mod_cast z
  obtain ⟨A,B,ab,cd⟩ := complete b m h hb sumh
  let X := E.symm.trans (A.trans (finCongr size))
  let Y := E.symm.trans (B.trans (finCongr size))
  refine ⟨X,Y,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := E.surjective i
  simp only [X,Y,Equiv.trans_apply,Equiv.symm_apply_apply,finCongr_apply,Fin.val_cast]
  rcases j with k|k
  · have := first k
    have := ab k
    omega
  · have := hval k
    have := cd k
    omega

lemma antitone {n : ℕ} {d : Fin n → ℕ}
    (step : ∀ i j : Fin n, i.val+1 = j.val → d j ≤ d i + 1) :
    Antitone (fun i => (d i : ℤ) - i.val) := by
  intro i j ij
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases e : i = j
    · subst j
      exact le_rfl
    let k : Fin n := ⟨j.val-1,by omega⟩
    have kv : k.val = j.val - 1 := rfl
    have h := step k j (by omega)
    have prev := ih k (by omega) (by omega)
    dsimp only at prev ⊢
    omega

lemma below {n : ℕ} (P : Equiv.Perm (Fin n)) (x : Fin n) :
    (∑ y : Fin n, if ((P y).val:ℤ) < (P x).val then (1:ℤ) else 0) = (P x).val := by
  rw [← sum_filter]
  simp only [Nat.cast_lt, sum_const,nsmul_eq_mul,mul_one,perm_card_val_lt]

lemma transfer {n : ℕ} (d : Fin n → ℕ)
    (anti : Antitone (fun i => (d i : ℤ) - i.val))
    (A B : Equiv.Perm (Fin n))
    (ab : ∀ i, (d i : ℤ) - i.val = (A i).val - ((B i).val : ℤ)) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  let lo (x) := ((A x).val:ℤ)
  let hi (x) := ((B x).val:ℤ)
  have li : Function.Injective lo := fun _ _ h =>
    A.injective (Fin.ext (Int.ofNat_injective h))
  have ui : Function.Injective hi := fun _ _ h =>
    B.injective (Fin.ext (Int.ofNat_injective h))
  refine unit_ballots_of_transfer_keys n d lo hi li ui ?_ ?_
  · intro x y a b
    by_contra! le
    have h := anti le
    dsimp only at h
    have := ab x
    have := ab y
    unfold lo at a
    unfold hi at b
    omega
  intro x
  have point (y : Fin n) :
      ((if lo y < lo x ∧ hi x < hi y then (1:ℤ) else 0) -
        (if lo x < lo y ∧ hi y < hi x then (1:ℤ) else 0)) =
      (if lo y < lo x then (1:ℤ) else 0) - (if hi y < hi x then (1:ℤ) else 0) := by
    by_cases same : x = y
    · simp [same]
    have := li.ne same
    have := ui.ne same
    split_ifs <;> omega
  rw [ab]
  simp only [point,sum_sub_distrib,lo,hi,below]

/-- Realize a zero-sum list of deviations with full centered support. -/
lemma support (complete : Completion) {n b : ℕ} (d : Fin n → ℕ)
    (step : ∀ i j : Fin n, i.val+1 = j.val → d j ≤ d i + 1)
    (zero : (∑ i, ((d i:ℤ) - i.val)) = 0)
    (bound : ∀ i, -(b:ℤ) ≤ (d i:ℤ) - i.val ∧ (d i:ℤ) - i.val ≤ b)
    (hit : ∀ k : Fin (2*b+1), ∃ i, (d i:ℤ) - i.val + b = k.val) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  obtain ⟨A,B,ab⟩ := differences complete (fun i => (d i:ℤ) - i.val) zero bound hit
  exact transfer d (antitone step) A B ab

lemma fills {n b : ℕ} (d : Fin n → ℕ) (ord : Monotone d)
    (first last : Fin n) (start : first.val = 0)
    (top : d first = b) (bot : d last + b = last.val)
    (k : Fin (2*b+1)) : ∃ i, (d i:ℤ) - i.val + b = k.val := by
  let S := univ.filter (fun i => (d i:ℤ) - i.val + b ≤ k.val)
  have ne : S.Nonempty := ⟨last,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  let i := S.min' ne
  have low : (d i:ℤ) - i.val + b ≤ k.val := (mem_filter.mp (S.min'_mem ne)).2
  refine ⟨i,?_⟩
  by_contra bad
  have diff : i ≠ first := by intro e; rw [e] at bad low; have := k.isLt; omega
  let j : Fin n := ⟨i.val-1,by omega⟩
  have jv : j.val = i.val-1 := rfl
  have := ord (show j ≤ i by omega)
  have mem : j ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have ji : i ≤ j := S.min'_le _ mem
  omega

end UnitCentered

/-- A sorted tournament score sequence with increments at most one and
    symmetric extreme scores admits three split ballots. -/

theorem tournament_scores_unit_ballots_centered (n : ℕ) (hn : 2 ≤ n)
    (d : Fin n → ℕ) (hs : Monotone d) (h : tournament_degree_vector_realizable n d)
    (step : ∀ i j : Fin n, i.val+1 = j.val → d j ≤ d i + 1)
    (center : d ⟨0,by omega⟩ + d ⟨n-1,by omega⟩ = n-1) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  let first : Fin n := ⟨0,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  let b := d first
  have left : first.val = 0 := rfl
  have right : last.val = n-1 := rfl
  have endval : d last + b = last.val := (Nat.add_comm _ _).trans center
  have anti := UnitCentered.antitone step
  have bounds (i : Fin n) : -(b:ℤ) ≤ (d i:ℤ)-i.val ∧ (d i:ℤ)-i.val ≤ b := by
    have l0 := anti (show first ≤ i by omega)
    have r0 := anti (show i ≤ last by omega)
    dsimp only at l0 r0
    have eq : b = d first := rfl
    omega
  exact UnitCentered.support rank_pair_centered_completion d step (unit_ballot_prefix_slack n d h).2
    bounds (UnitCentered.fills d hs first last left rfl endval)
