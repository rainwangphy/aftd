import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainProfileAverage
import AFTD.Kb.Tcs.BalancedChainProfileRare

/-!
# balanced_chain_profile_pins

Topic: combinatorics   Node: 5497868262be

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For fixed D and positive L,H some number M of three-rank blocks admits the following pinning on any ground set with at most 8t sites and t positive. Given trials with lists of available sets at half-ranks starting at k and spaced by L, some at most t/8 positive pins and one of any half of the blocks leave at most a fraction 8/H of trials both narrow at some rank of that block and admitting an increasing sequence balanced by an extension of the pins. Narrow means list size at most D.
-/

open Finset in
set_option maxHeartbeats 2000000 in
theorem balanced_chain_profile_pins (D L H : ℕ) (lp : 0 < L) (hp : 0 < H) :
    ∃ M : ℕ, 0 < M ∧ ∀ {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
      {t : ℕ}, 0 < t → Fintype.card α ≤ 8*t →
      ∀ (I : Finset ι) (k : ℕ) (V : ι → ℕ → Finset (Finset α)) (G : Finset ℕ),
      G ⊆ range M → M ≤ 2*G.card →
      ∃ P : Finset α, ∃ j ∈ G, ∃ U ⊆ I, 8*P.card ≤ t ∧ H*U.card ≤ 8*I.card ∧
        ∀ r ∈ I, ∀ (Y : Finset α) (X : ℕ → Finset α), Monotone X → P ⊆ Y →
          (∀ c < 3*M, X c ∈ V r c ∧ (X c).card = 2*(k+c*L) ∧ (Y ∩ X c).card = k+c*L) →
          ∀ i ≤ 2, (V r (3*j+i)).card ≤ D → r ∈ U := by
  classical
  obtain ⟨N,np,rare⟩ := balanced_chain_profile_rare D L H lp hp
  let M := 2*H*N
  refine ⟨M,by unfold M; positivity,?_⟩
  intro α ι _ _ _ t tp sz I k V G gs many
  let J := fun r => (range M).filter (fun j => ∃ i : ℕ, (V r (3*j+i)).card ≤ D ∧ i ≤ 2)
  let S := fun r => univ.filter (fun f : α × Fin 3 → Fin 8 =>
    ∃ (Y : Finset α) (X : ℕ → Finset α), Monotone X ∧
      (∀ x : α, (∀ i, f (x,i) = 0) → x ∈ Y) ∧
      ∀ c < 3*M, X c ∈ V r c ∧ (X c).card = 2*(k+c*L) ∧ (Y ∩ X c).card = k+c*L)
  have bound (r) (_ : r ∈ I) (big : 2*N ≤ (J r).card) :
      H * (S r).card ≤ Fintype.card (α × Fin 3 → Fin 8) :=
    rare k (V r) (J r) (filter_subset _ _) big (fun _ h => by
      obtain ⟨i,a,b⟩ := (mem_filter.mp h).2
      exact ⟨i,b,a⟩)
      (S r) (fun _ h => (mem_filter.mp h).2)
  obtain ⟨f,j,hj,cf,cj⟩ := balanced_chain_profile_average tp sz np hp I J S bound G gs
    (by unfold M at many; rw [Nat.mul_assoc] at many; omega)
  let P := univ.filter (fun x : α => ∀ i, f (x,i) = 0)
  refine ⟨P,j,hj,I.filter (fun r => j ∈ J r ∧ f ∈ S r),filter_subset _ _,cf,cj,?_⟩
  intro r hr Y X mo sub ok i hi small
  refine mem_filter.mpr ⟨hr,mem_filter.mpr ⟨gs hj,i,small,hi⟩,mem_filter.mpr
    ⟨mem_univ _,Y,X,mo,?_,ok⟩⟩
  exact fun x hx => sub (mem_filter.mpr ⟨mem_univ _,hx⟩)
