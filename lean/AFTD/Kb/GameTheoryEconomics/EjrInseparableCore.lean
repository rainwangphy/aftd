import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSplitCandidates
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_inseparable_core

Topic: social_choice   Node: 4ae6ddb89239

Provenance: original. Related work: IN-3681, OP-22. Compare arXiv:2007.01795 §7.1 Q2 and arXiv:2612.35194 pp. 2 and 19. The decomposition concerns ordinary claims at all sizes, and follows the failure of simultaneous subset budgets in not_ejr_camp_pair_funding.

Suppose there is no EJR ranking at all sizes for profile A with n positive voters and m candidates. Then there exist a nonempty set S of voters and a candidate set C of size at least three such that feasible A S C fails and the following holds for every nonempty proper subset D of C. Some candidate c in C outside D has more supporters in S times the size of D than the number of voters in S who approve nothing in C outside D plus the size of S times the number of candidates in D approved by every supporter of c in S. Feasibility on S and C means the existence of nested sets from C of size at most k representing all cohesive groups of the restricted electorate at each k up to the size of C.
-/

namespace EJRSplit
open Finset
variable {n m : ℕ}

lemma emptyS {A : Fin n → Pool m} {S : Pool n} {C : Pool m}
    (zero : S.card = 0) : feasible A S C := by
  refine ⟨fun _ => ∅,monotone_const,fun k _ => ⟨empty_subset _,by simp,?_⟩⟩
  intro l _ G g pg
  have := card_le_card g
  omega

lemma small {A : Fin n → Pool m} {S : Pool n} {C : Pool m} (ps : 0 < S.card)
    (little : C.card ≤ 2) : feasible A S C := by
  classical
  let F := joint A S C
  obtain ⟨B,bc,sub,w⟩ : ∃ B : Pool m, B.card ≤ 1 ∧ B ⊆ C ∧
      (1 ≤ F.card → ∃ c ∈ B, c ∈ F) := by
    by_cases ex : 1 ≤ F.card
    · obtain ⟨c,hc⟩ := card_pos.mp ex
      exact ⟨{c},by simp,singleton_subset_iff.mpr (mem_filter.mp hc).1,
        fun _ => ⟨c,mem_singleton_self _,hc⟩⟩
    exact ⟨∅,by simp,empty_subset _,fun h => (ex h).elim⟩
  let U (k : ℕ) : Pool m := if k = 0 then ∅ else if k = 1 then B else C
  refine ⟨U,?_,?_⟩
  · intro j k h
    dsimp [U]
    split_ifs <;> first | exact empty_subset _ | exact Subset.rfl | exact sub | omega
  intro k km
  refine ⟨?_,?_,?_⟩
  · dsimp [U]
    split_ifs <;> first | exact empty_subset _ | exact Subset.rfl | exact sub
  · dsimp [U]
    split_ifs <;> try simp only [card_empty]
    all_goals omega
  intro l pl G g pg cl common
  obtain ⟨i,gi⟩ := card_pos.mp pg
  refine ⟨i,gi,?_⟩
  dsimp [U]
  split_ifs with h z
  · rw [h,mul_zero] at cl
    exact False.elim ((Nat.mul_pos pl ps).not_ge cl)
  · rw [z,mul_one] at cl
    have gn := card_le_card g
    have one : l ≤ 1 := le_of_mul_le_mul_right (cl.trans (by simpa using gn)) ps
    have eq := eq_of_subset_of_card_le g ((by simpa using Nat.mul_le_mul_right S.card pl :
      S.card ≤ l*S.card).trans cl)
    subst G
    obtain ⟨c,cb,cf⟩ := w (pl.trans common)
    exact one.trans (card_pos.mpr ⟨c,mem_inter.mpr ⟨(mem_filter.mp cf).2 i gi,cb⟩⟩)
  apply common.trans
  apply card_le_card
  intro c hc
  exact mem_inter.mpr ⟨(mem_filter.mp hc).2 i gi,(mem_filter.mp hc).1⟩

lemma full {A : Fin n → Pool m} (hn : 0 < n)
    (ok : feasible A univ univ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  obtain ⟨U,mu,u⟩ := ok
  simp only [card_univ,Fintype.card_fin] at u
  obtain ⟨σ,p⟩ := ejr_ranking_from_cores A (fun _ => True) U mu
    (fun k km => (u k km).2.1) (by
      intro k km _ l pl G cl
      apply (u k km).2.2 l pl G (subset_univ _)
      · exact Nat.pos_of_mul_pos_right ((Nat.mul_pos pl hn).trans_le cl.1)
      · simpa using cl.1
      · exact cl.2)
  exact ⟨σ,fun k km => p k km trivial⟩

end EJRSplit

open EJRSplit Finset

theorem ejr_inseparable_core {n m : ℕ} (A : Fin n → Pool m) (hn : 0 < n)
    (bad : ¬ ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k)) :
    ∃ (S : Pool n) (C : Pool m), 0 < S.card ∧ 3 ≤ C.card ∧ ¬ feasible A S C ∧
    ∀ D ⊆ C, 0 < D.card → D.card < C.card →
      ∃ c ∈ C \ D, S.card - (residual A S (C \ D)).card +
        (earlier A S D c).card * S.card < (support A S c).card * D.card := by
  classical
  let F := (univ : Finset (Pool n × Pool m)).filter fun p => ¬ feasible A p.1 p.2
  have ex : (univ,univ) ∈ F := mem_filter.mpr ⟨mem_univ _,fun h => bad (full hn h)⟩
  obtain ⟨⟨S,C⟩,sc,minim⟩ := F.exists_min_image (fun p => p.2.card) ⟨_,ex⟩
  have no : ¬ feasible A S C := (mem_filter.mp sc).2
  have ps : 0 < S.card := Nat.pos_of_ne_zero fun h => no (emptyS h)
  have easy (B : Pool n) (D : Pool m) (lt : D.card < C.card) : feasible A B D := by
    by_contra h
    exact lt.not_ge (minim (B,D) (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨S,C,ps,by by_contra! h; exact no (small ps (by omega)),no,?_⟩
  intro D dc pd lt
  by_contra! sep
  have rem : (C \ D).card < C.card := by rw [card_sdiff_of_subset dc]; omega
  have both := ejr_split_candidates ps disjoint_sdiff sep
    (easy S D lt) (easy _ _ rem)
  rw [union_comm,sdiff_union_of_subset dc] at both
  exact no both
