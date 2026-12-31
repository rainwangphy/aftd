import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCampThree
import AFTD.Kb.GameTheoryEconomics.EjrCampRank
import AFTD.Kb.GameTheoryEconomics.EjrCampClock
import AFTD.Kb.GameTheoryEconomics.EjrCampMixed
import AFTD.Kb.GameTheoryEconomics.EjrThreeCampPublic

/-!
# ejr_ranking_ternary

Topic: social_choice   Node: f076d8a143c1

Provenance: original. Related work: IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

Let n and m be natural numbers with n positive and let each of the n voters have a set of approved candidates among m candidates. Suppose every voter subset S of size at least two admits a partition into three parts X,Y,Z with |X| ≥ |Y| ≥ |Z| and |Y| positive, allowing Z to be empty. For each pair of different parts, any candidate approved by a voter from each of the two parts must be approved by every voter in their union. Then there is a permutation assigning ranks to the candidates such that for every natural k ≤ m, every positive natural l and every voter subset G with l n < (k+1)|G| and at least l candidates approved by all of G, some voter in G approves at least l candidates having rank strictly below k.
-/

open Finset EJRCamp

set_option maxHeartbeats 800000

theorem ejr_ranking_ternary {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (divide : ∀ S : Finset (Fin n), 2 ≤ S.card → ∃ X Y Z : Finset (Fin n),
      S = X ∪ Y ∪ Z ∧ S.card = X.card + Y.card + Z.card ∧
      0 < Y.card ∧ Z.card ≤ Y.card ∧ Y.card ≤ X.card ∧
      (∀ i ∈ X, ∀ j ∈ Y, ∀ c ∈ A i ∩ A j, ∀ v ∈ X ∪ Y, c ∈ A v) ∧
      (∀ i ∈ X, ∀ j ∈ Z, ∀ c ∈ A i ∩ A j, ∀ v ∈ X ∪ Z, c ∈ A v) ∧
      (∀ i ∈ Y, ∀ j ∈ Z, ∀ c ∈ A i ∩ A j, ∀ v ∈ Y ∪ Z, c ∈ A v)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      ∀ l : ℕ, 1 ≤ l → ∀ G : Finset (Fin n), l*n < (k+1)*G.card →
        l ≤ (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card →
        ∃ i ∈ G, l ≤ (A i ∩ (univ.filter fun c => (σ c).val < k)).card := by
  classical
  apply ejr_camp_rank
  suffices h : ∀ S : Finset (Fin n), 0 < S.card → ∀ T : Finset (Fin m),
      ready (fun i => A i \ T) S by
    simpa using h univ (by simpa using hn) ∅
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro pos T
    let B := fun i => A i \ T
    by_cases small : S.card < 2
    · obtain ⟨U,mu,ok⟩ := pick (common B S) (fun k => min k (common B S).card)
        (fun _ _ h => min_le_min h le_rfl) (fun k => min_le_right _ _)
      refine ⟨U,mu,fun k km => ?_⟩
      obtain ⟨u,e⟩ := ok k km
      refine ⟨e.le.trans (min_le_left _ _),?_⟩
      intro l hl G gs due many
      have pg : 0 < G.card := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) due)
      have eq := eq_of_subset_of_card_le gs (by omega)
      subst G
      have lk := (below pos due).trans (room pos le_rfl)
      obtain ⟨i,si⟩ := card_pos.mp pos
      refine ⟨i,si,((le_min lk many).trans e.ge).trans (card_le_card ?_)⟩
      exact fun c cu => mem_inter.mpr ⟨(mem_filter.mp (u cu)).2 i si,cu⟩
    obtain ⟨X,Y,Z,part,size,py,bc,ab,xy,xz,yz⟩ := divide S (by omega)
    have clean (L R : Finset (Fin n))
        (h : ∀ i ∈ L, ∀ j ∈ R, ∀ c ∈ A i ∩ A j, ∀ v ∈ L ∪ R, c ∈ A v) : cross B L R := by
      intro i il j jr c cc
      obtain ⟨p,q⟩ := mem_inter.mp cc
      have rep := h i il j jr c (mem_inter.mpr ⟨(mem_sdiff.mp p).1,(mem_sdiff.mp q).1⟩)
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v vl =>
        mem_sdiff.mpr ⟨rep v (mem_union_left _ vl),(mem_sdiff.mp p).2⟩⟩,
        mem_filter.mpr ⟨mem_univ _,fun v vr =>
        mem_sdiff.mpr ⟨rep v (mem_union_right _ vr),(mem_sdiff.mp p).2⟩⟩⟩
    have step (L : Finset (Fin n)) (sub : L ⊆ S) (lt : L.card < S.card) :
        ready (fun i => B i \ common B L) L := by
      by_cases lp : 0 < L.card
      · have id : (fun i => B i \ common B L) = (fun i => A i \ (T ∪ common B L)) := by
          funext i
          ext c
          simp only [B,mem_sdiff,mem_union]
          tauto
        rw [id]
        exact ih L ⟨sub,fun h => lt.not_ge (card_le_card h)⟩ lp _
      refine ⟨fun _ => ∅,fun _ _ _ => le_rfl,fun k hk => ⟨by simp,?_⟩⟩
      intro l hl G gs due many
      have pg : 0 < G.card := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) due)
      exact (lp (pg.trans_le (card_le_card gs))).elim
    exact ejr_camp_three pos part size ab bc (clean X Y xy) (clean X Z xz) (clean Y Z yz)
      (step X (by rw [part]; grind) (by omega))
      (step Y (by rw [part]; grind) (by omega))
      (step Z (by rw [part]; grind) (by omega))
