import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrClaimsCompletion
import AFTD.Kb.GameTheoryEconomics.EjrCampSlots
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative

/-!
# ejr_claims_seed

Topic: social_choice   Node: ae4efc92703c

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

In the finite claim system of ejr_claims_completion, suppose no allowed test family has two distinct indices in A. Each claim outside L shares a test family with an anchor from A of at least its label size and at most its unit charge. Every anchor sharing a test family with a member of L has unit charge no greater than that member. If on L each allowed family has nondecreasing unit charges over strictly increasing deadlines, all claims can be realized.
-/

namespace EJRSchedule
open Finset EJRBarrier
variable {J : Type} [Fintype J] {m : ℕ}

lemma quotaMatch (P : Claims J m) {i j : J} (order : P.rate i ≤ P.rate j) :
    (P.T j).card ≤ ⌊P.limit (P.due j) / P.rate i⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ (P.pos _)]
  exact (mul_le_mul_of_nonneg_left order (by positivity)).trans (P.fits j)

lemma portions (P : Claims J m) (i : J) :
    ∃ D : ℕ → Ballot m, Monotone D ∧ ∀ k, D k ⊆ P.T i ∧
      (D k).card = min ⌊P.limit k / P.rate i⌋₊ (P.T i).card := by
  classical
  let q k := ⌊P.limit k / P.rate i⌋₊
  have mq : Monotone q := fun _ _ le =>
    Nat.floor_mono (div_le_div_of_nonneg_right (P.mono le) (P.pos i).le)
  obtain ⟨D,md,d⟩ := ejr_camp_slots q mq (fun _ => ∅) (P.T i) (fun _ _ _ => Subset.rfl)
  let V k := if k ≤ m then D k else P.T i
  refine ⟨V,?_,?_⟩
  · intro k h le
    unfold V
    split_ifs with a b b
    · exact md le
    · exact (d k a).1
    · exact (a (le.trans b)).elim
    exact Subset.rfl
  intro k
  by_cases a : k ≤ m
  · obtain ⟨s,p,c⟩ := d k a
    simp only [V,if_pos a]
    simp only [sdiff_empty,inter_empty,card_empty,Nat.sub_zero] at c
    exact ⟨s,le_antisymm (le_min c (card_le_card s)) p⟩
  have h : (P.T i).card ≤ q k := (quotaMatch P (le_refl (P.rate i))).trans
    (mq ((P.time i).trans (le_of_not_ge a)))
  simp [V,a,min_eq_right (show (P.T i).card ≤ ⌊P.limit k / P.rate i⌋₊ from h)]

def seed [DecidableEq J] (P : Claims J m) (A L : Finset J) : Prop :=
  (∀ F, P.test F → ∀ i ∈ A, i ∈ F → ∀ j ∈ A, j ∈ F → i = j) ∧
  (∀ j, j ∉ L → ∃ i ∈ A, near P i j ∧
      P.rate i ≤ P.rate j ∧ (P.T j).card ≤ (P.T i).card) ∧
  (∀ F, P.test F → ∀ i ∈ A, i ∈ F → ∀ j ∈ L, j ∈ F → P.rate i ≤ P.rate j)

lemma start [DecidableEq J] (P : Claims J m)
    (A L : Finset J) (p : seed P A L) : ∃ U x B, possible P L U x B := by
  classical
  choose D md d using portions P
  let U k := A.biUnion (fun i => D i k)
  let x (k : ℕ) (i : J) := if i ∈ A then (D i k).card else 0
  let B (F : Finset J) := (A ∩ F).biUnion P.T
  have uniq (F) (hf : P.test F) {i} (ia : i ∈ A) (fi : i ∈ F) :
      A ∩ F = {i} := by
    ext j
    constructor
    · intro h
      exact mem_singleton.mpr (p.1 F hf _ (mem_inter.mp h).1 (mem_inter.mp h).2 i ia fi)
    intro h
    rw [mem_singleton.mp h]
    exact mem_inter.mpr ⟨ia,fi⟩
  have price (F) (hf : P.test F) {i} (ia : i ∈ A) (fi : i ∈ F) (k) :
      load (P.rate) F (x k) = (D i k).card * P.rate i := by
    unfold load
    rw [sum_eq_single_of_mem i fi]
    · simp [x,ia]
    intro j hj ne
    have na : j ∉ A := fun h => ne (p.1 F hf _ h hj i ia fi)
    simp [x,na]
  have none (F : Finset J) (ne : ¬(A ∩ F).Nonempty) (k) :
      load (P.rate) F (x k) = 0 := by
    apply sum_eq_zero
    intro i fi
    have na : i ∉ A := fun a => ne ⟨_,mem_inter.mpr ⟨a,fi⟩⟩
    simp [x,na]
  have full {F} (hf : P.test F) {i} (ia : i ∈ A) (fi : i ∈ F)
      {j} (fj : j ∈ F) (le : P.rate i ≤ P.rate j) (s : U (P.due j) ⊆ P.W j) :
      P.T i ⊆ U (P.due j) ∧ (P.T i).card < (P.T j).card := by
    have sub : D i (P.due j) ⊆ U (P.due j) := fun _ h => mem_biUnion.mpr ⟨_,ia,h⟩
    have all : D i (P.due j) ⊆ F.biUnion P.T ∩ P.W j :=
      subset_inter (fun _ h => mem_biUnion.mpr ⟨_,fi,(d i _).1 h⟩) (sub.trans s)
    have lt := (card_le_card all).trans_lt (P.allowed F hf j fj)
    rw [(d i _).2] at lt
    have l := quotaMatch P le
    have z : (P.T i).card < (P.T j).card := by omega
    have eq := eq_of_subset_of_card_le (d i (P.due j)).1
      (by rw [(d i _).2]; exact le_min (z.le.trans l) le_rfl)
    rw [eq] at sub
    exact ⟨sub,z⟩
  refine ⟨U,x,B,?_,?_,?_,?_,?_⟩
  · intro a b le c h
    obtain ⟨i,ia,ci⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨_,ia,md i le ci⟩
  · intro j jl s
    obtain ⟨i,ia,c,le,t⟩ := p.2.1 j jl
    obtain ⟨F,hf,fi,fj⟩ := c
    exact t.not_gt (full hf ia fi fj le s).2
  · intro k V
    let M := A.filter fun i => ¬P.T i ⊆ V
    have sub : U k \ V ⊆ M.biUnion fun i => D i k := by
      intro c h
      obtain ⟨a,v⟩ := mem_sdiff.mp h
      obtain ⟨i,ia,ci⟩ := mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨ia,fun tv => v (tv ((d i k).1 ci))⟩,ci⟩
    apply ((card_le_card sub).trans card_biUnion_le).trans
    have eq : (∑ i ∈ M, (D i k).card) = ∑ i ∈ M, if P.T i ⊆ V then 0 else x k i := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨ia,no⟩ := mem_filter.mp hi
      simp [x,ia,no]
    rw [eq]
    exact sum_le_sum_of_subset (subset_univ _)
  · intro F hf k
    by_cases ne : (A ∩ F).Nonempty
    case neg => rw [none F ne]; exact P.nonneg k
    obtain ⟨i,hi⟩ := ne
    obtain ⟨ia,fi⟩ := mem_inter.mp hi
    rw [price F hf ia fi,← le_div_iff₀ (P.pos i)]
    have a : (D i k).card ≤ ⌊P.limit k / P.rate i⌋₊ := by rw [(d i k).2]; exact min_le_left _ _
    exact (Nat.cast_le.mpr a).trans (Nat.floor_le (div_nonneg (P.nonneg k) (P.pos i).le))
  intro j jl s F hf fj
  by_cases ne : (A ∩ F).Nonempty
  case neg =>
    have emp := not_nonempty_iff_eq_empty.mp ne
    simp [B,emp,none F ne]
  obtain ⟨i,hi⟩ := ne
  obtain ⟨ia,fi⟩ := mem_inter.mp hi
  have le := p.2.2 F hf i ia fi j jl fj
  have sub := (full hf ia fi fj le s).1
  simp only [B,uniq F hf ia fi,singleton_biUnion]
  refine ⟨subset_inter (fun _ h => mem_biUnion.mpr ⟨_,fi,h⟩) sub,fun k => ?_⟩
  rw [price F hf ia fi]
  exact mul_le_mul (by exact_mod_cast card_le_card (d i k).1) le
    ((P.pos _).le) (by positivity)
end EJRSchedule

open Finset EJRBarrier EJRSchedule

theorem ejr_claims_seed {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (P : Claims J m) (A L : Finset J) (p : seed P A L) (ord : aligned P L) :
    realizes P := by
  exact ejr_claims_completion P L ord (start P A L p)
