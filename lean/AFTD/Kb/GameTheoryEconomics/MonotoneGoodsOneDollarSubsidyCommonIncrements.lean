import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyReserveMatrix
import AFTD.Kb.GameTheoryEconomics.SubsidyOfFixedRowDeletions
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# monotone_goods_one_dollar_subsidy_common_increments

Topic: fair_division   Node: f233642a310f

Provenance: original. Related work: OP-4525, IN-3117. Counting placements with common increments for the one-dollar question of arXiv:2612.40813, Section 6. Motivated by the five-partner median bound and experiments 89323 and 89325.

For implicit natural numbers m and n, take arbitrary real valuations v on sets of m goods for n agents. Designate one agent z. Let D and S be disjoint finite subsets of the n indices, with D nonempty and |D| times (|D complement| minus |S|) at most |D complement| plus one. Let B and E each be a family of sets of goods indexed by all n labels. Assume any two bases B(a) and B(b) at distinct indices are disjoint, any two E(j), E(k) at distinct indices in D union S are disjoint, and any B(a) is disjoint from every E(j) with j in D union S. Each good belongs to some base or to some E(j) with j in D union S. Fixing any agent i other than z, assume for all a,b that v_i(B(a)) is at most v_i(B(b)) plus one. For any j,k in D union S and any a,b assume v_i(B(a) union E(j)) is at most v_i(B(b) union E(k)) plus one. For every j in D union S and every a, assume v_i(B(a)) ≤ v_i(B(a) union E(j)) ≤ v_i(B(a))+1. Given a real table δ on all pairs of indices, assume for each j in S and every a that δ(j,a) ≤ 1 and for every i other than z, v_i(B(a) union E(j)) = v_i(B(a)) + δ(j,a). Then there exist a complete allocation τ of the m goods to the n agents and real payments p on the agents satisfying is_envy_free_with_subsidy v τ p and, for all i, p(i) ≤ 1. The named envy-freeness predicate includes nonnegativity of payments in its definition.
-/

set_option maxHeartbeats 1600000
open Finset

namespace SubsidyPack
variable {n m : ℕ}

def bundle (T : Finset (Fin n)) (B E : Fin n → Finset (Fin m))
    (p : Equiv.Perm (Fin n)) (j : Fin n) :=
  if p.symm j ∈ T then B j ∪ E (p.symm j) else B j

lemma arrangement (T : Finset (Fin n)) (B E : Fin n → Finset (Fin m))
    (hb : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (he : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Disjoint (E j) (E k))
    (hbe : ∀ a, ∀ j ∈ T, Disjoint (B a) (E j))
    (hall : ∀ g, (∃ a, g ∈ B a) ∨ (∃ j ∈ T, g ∈ E j))
    (p : Equiv.Perm (Fin n)) :
    ∃ σ : Fin m → Fin n, ∀ j, bundle_of σ j = bundle T B E p j := by
  classical
  let U := bundle T B E p
  have mem (g : Fin m) (j : Fin n) :
      g ∈ U j ↔ g ∈ B j ∨ (p.symm j ∈ T ∧ g ∈ E (p.symm j)) := by
    by_cases h : p.symm j ∈ T <;> simp [U,bundle,h]
  have covers (g : Fin m) : ∃ j, g ∈ U j := by
    rcases hall g with ⟨a,h⟩|⟨j,hj,h⟩
    · exact ⟨a,(mem g a).mpr (Or.inl h)⟩
    · exact ⟨p j,(mem g _).mpr (Or.inr (by simpa using And.intro hj h))⟩
  choose σ hσ using covers
  refine ⟨σ,?_⟩
  intro j
  ext g
  simp only [bundle_of,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    rw [← h]
    exact hσ g
  · intro hg
    by_contra ne
    rcases (mem g _).mp (hσ g) with a|⟨ha,a⟩ <;> rcases (mem g _).mp hg with b|⟨hb',b⟩
    · exact disjoint_left.mp (hb _ _ ne) a b
    · exact disjoint_left.mp (hbe _ _ hb') a b
    · exact disjoint_left.mp (hbe _ _ ha) b a
    · exact disjoint_left.mp (he _ ha _ hb' (fun h => ne (p.symm.injective h))) a b

end SubsidyPack

theorem monotone_goods_one_dollar_subsidy_common_increments {m n : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (D S : Finset (Fin n)) (hD : D.Nonempty) (hDS : Disjoint D S)
    (hd : D.card * (Dᶜ.card - S.card) ≤ Dᶜ.card + 1)
    (B E : Fin n → Finset (Fin m))
    (hb : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (he : ∀ j ∈ D ∪ S, ∀ k ∈ D ∪ S, j ≠ k → Disjoint (E j) (E k))
    (hbe : ∀ a, ∀ j ∈ D ∪ S, Disjoint (B a) (E j))
    (hall : ∀ g, (∃ a, g ∈ B a) ∨ (∃ j ∈ D ∪ S, g ∈ E j))
    (hx : ∀ i, i ≠ z → ∀ a b, v i (B a) ≤ v i (B b) + 1)
    (hy : ∀ i, i ≠ z → ∀ j ∈ D ∪ S, ∀ k ∈ D ∪ S, ∀ a b,
      v i (B a ∪ E j) ≤ v i (B b ∪ E k) + 1)
    (hg : ∀ i, i ≠ z → ∀ j ∈ D ∪ S, ∀ a,
      v i (B a) ≤ v i (B a ∪ E j) ∧ v i (B a ∪ E j) ≤ v i (B a) + 1)
    (δ : Fin n → Fin n → ℝ)
    (hs : ∀ j ∈ S, ∀ a, δ j a ≤ 1 ∧
      ∀ i, i ≠ z → v i (B a ∪ E j) = v i (B a) + δ j a) :
    ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ),
      is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ 1 := by
  classical
  obtain ⟨p,hp⟩ := subsidy_reserve_matrix z D S hD hDS hd
    (fun i a => v i (B a)) (fun i j a => v i (B a ∪ E j)) δ hx hy hg hs
  obtain ⟨σ,hσ⟩ := SubsidyPack.arrangement (D ∪ S) B E hb he hbe hall p
  apply subsidy_of_fixed_row_deletions v σ z 1
  intro a b π hπ
  obtain ⟨ρ,hρ,hle⟩ := hp a b π hπ
  refine ⟨ρ,hρ,?_⟩
  simpa only [hσ,SubsidyPack.bundle,apply_ite (v _)] using hle
