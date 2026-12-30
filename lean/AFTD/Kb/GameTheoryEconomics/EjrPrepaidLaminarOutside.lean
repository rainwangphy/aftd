import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareStep
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareThreshold
import AFTD.Kb.GameTheoryEconomics.EjrSeedFilling
import AFTD.Kb.GameTheoryEconomics.EjrSeedLaminarList
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareGlue

/-!
# ejr_prepaid_laminar_outside

Topic: social_choice   Node: 45cfc8d3853c

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

The unrestricted price test holds if the claims with more than a quota of fresh voters are pairwise intersecting and, for each such H, the demands disjoint from H have pairwise disjoint or nested fresh traces. Seed overlap is unrestricted.
-/

open EJRStrip EJRPrepaid EJRThree Finset

theorem ejr_prepaid_laminar_outside {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (pair : ∀ H ∈ F, n < (H \ D).card*a → ∀ G ∈ F, Disjoint G H → (G \ D).card*a ≤ n)
    (lam : ∀ H ∈ F, n < (H \ D).card*a → ∀ G ∈ F, Disjoint G H →
      ∀ B ∈ F, Disjoint B H → ¬Disjoint (G \ D) (B \ D) →
        (G \ D) ⊆ (B \ D) ∨ (B \ D) ⊆ (G \ D)) :
    ∃ (P : Finset (Finset (Fin n))) (K : ℕ) (M : Blocks n) (c r : Fin n → ℕ),
      scheme S D F P a t K M c r := by
  change possible S D F a t
  by_contra bad
  obtain ⟨V,E,R,_,eq,rf,ev,ok,hard,no⟩ := EJRStrip.minimum hn ht ds h bad
  obtain ⟨H,b,w,pos,le,big,cap,gap⟩ := ejr_prepaid_spare_threshold ht ok hard
  apply no
  apply ejr_prepaid_spare_step ht ok b big.le pos cap gap
  have main : H \ E = H \ D := by
    rw [eq]
    ext i
    simp only [mem_sdiff,mem_inter]
    have inc : i ∈ H → i ∈ V := fun u => (ok H b).1 u
    tauto
  rw [main] at big
  let A := avoid R H
  have sub (G) (g : G ∈ A) : G ∈ F ∧ Disjoint G H := by
    obtain ⟨f,d⟩ := mem_filter.mp g
    exact ⟨rf f,d⟩
  have res : ∀ G ∈ A, G ⊆ V \ H ∧ (t+1)*n ≤ G.card*(t*a) := by
    intro G g
    obtain ⟨f,d⟩ := mem_filter.mp g
    exact ⟨fun i u => mem_sdiff.mpr ⟨(ok G f).1 u,disjoint_left.mp d u⟩,(ok G f).2⟩
  have fresh G (g : G ∈ A) : G \ (E \ H) = G \ D := by
    rw [eq]
    ext i
    have e : i ∈ G → i ∈ V ∧ i ∉ H := fun v => mem_sdiff.mp ((res G g).1 v)
    simp only [mem_inter,mem_sdiff]
    tauto
  have ne G (g : G ∈ A) : G ⊆ V \ H ∧ G.Nonempty :=
    ⟨(res G g).1,card_pos.mp (Nat.pos_of_mul_pos_right
      ((Nat.mul_pos (Nat.succ_pos _) hn).trans_le (res G g).2))⟩
  obtain ⟨L,inL,lim,fill⟩ := ejr_seed_laminar_list (D:=E \ H) ht ne (by
    intro G g B c
    rw [fresh G g,fresh B c]
    exact lam H (rf b) big G (sub G g).1 (sub G g).2 B (sub B c).1 (sub B c).2)
  apply ejr_seed_filling ht pos le (sdiff_subset_sdiff ev Subset.rfl) res _ inL lim fill
  intro G g
  rw [fresh G g]
  exact pair H (rf b) big G (sub G g).1 (sub G g).2
