import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeArbitraryCutoffGroups
import AFTD.Kb.Tcs.OddPrimePowerDiscountCount
import AFTD.Kb.Tcs.OddPrimeDisjointTail
import AFTD.Kb.Tcs.OddPrimeBoundedUnionGap
import AFTD.Kb.Tcs.OddPrimeFarUnion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# odd_prime_disjoint_family_eventually

Topic: graphs   Node: 1be43a6bc7c2

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. Theorem 26 verifies finite orders. The small-prime step here treats unbounded families of disjoint demands, each requiring at least two targets.

For all sufficiently large n, the odd primes r with r² < 2n admit an assignment to primes p with 2p² ≤ n satisfying the following for every finite family of pairwise disjoint sets of at least two targets each. The number of positive odd labels below 2n having a source divisor in each group of some set is at most the number of inputs in [1,n] divisible by the product of some set in the family.
-/

theorem odd_prime_disjoint_family_eventually :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      ∃ a : ℕ → ℕ, (∀ r ∈ S, (a r).Prime ∧ 2*(a r)*(a r) ≤ n) ∧
        ∀ Γ : Finset (Finset ℕ), (∀ P ∈ Γ, 2 ≤ P.card ∧ P ⊆ S.image a) →
          (∀ P ∈ Γ, ∀ Q ∈ Γ, P ≠ Q → Disjoint P Q) →
          ((Finset.range n).filter fun i => ∃ P ∈ Γ, ∀ p ∈ P,
            ∃ r ∈ S, a r = p ∧ r ∣ 2*i+1).card ≤
          ((Finset.range n).filter fun i => ∃ P ∈ Γ, (∏ p ∈ P,p) ∣ i+1).card := by
  classical
  obtain ⟨H,hH,pack⟩ := odd_prime_arbitrary_cutoff_groups
  let T := 8*H*H
  let M := 4*T*T
  let B := 8*M*M
  have ht : H ≤ T := by unfold T; nlinarith
  have tm : T ≤ M := by unfold M; nlinarith
  have mb : M ≤ B := by unfold B; nlinarith
  have hm : 2 ≤ M := by omega
  obtain ⟨K,N,hN⟩ := pack B (ht.trans (tm.trans mb))
  let I := Finset.Icc 1 (max B K)
  let D := ∏ i ∈ I,i
  have hd : 0 < D := Finset.prod_pos fun i h => (Finset.mem_Icc.mp h).1
  refine ⟨max N (max 32 (2*D*M)),?_⟩
  intro n hn S
  obtain ⟨a,ha,cap,rcap,short⟩ := hN n (by omega)
  refine ⟨a,fun r hr => ⟨(ha _ hr).1,(ha _ hr).2.1⟩,?_⟩
  intro Γ valid dis
  let U := fun P : Finset ℕ => ∏ p ∈ P,p
  let F := fun (P : Finset ℕ) (i : ℕ) => ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i+1
  let A := fun P => (Finset.range n).filter (F P)
  let E := fun (L : Finset (Finset ℕ)) => (Finset.range n).filter fun i => ∃ P ∈ L,F P i
  let W := fun (L : Finset (Finset ℕ)) => (Finset.range n).filter fun i => ∃ P ∈ L,U P ∣ i+1
  have pr (r : ℕ) (hr : r ∈ S) : r.Prime ∧ 2 < r ∧ (a r).Prime :=
    ⟨(Finset.mem_filter.mp hr).2.1,(Finset.mem_filter.mp hr).2.2.1,(ha _ hr).1⟩
  have pp (P : Finset ℕ) (h : P ∈ Γ) : 2 ≤ P.card ∧ ∀ p ∈ P,p.Prime := by
    refine ⟨(valid _ h).1,?_⟩
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ((valid _ h).2 hp)
    exact (ha _ hr).1
  have cost (P : Finset ℕ) (h : P ∈ Γ) (p : ℕ) (hp : p ∈ P) :=
    odd_prime_power_discount_count (show 32 ≤ n by omega) hH S a
      (fun r h => (pr _ h).1) cap P (valid _ h).2 p hp
  by_cases far : ∀ P ∈ Γ, T ≤ U P
  · exact odd_prime_far_union hH F Γ pp dis far cost
  push Not at far
  obtain ⟨P,hp,pl⟩ := far
  let L := Γ.filter (fun Q => U Q < B)
  let R := Γ.filter (fun Q => B ≤ U Q)
  have ls : L ⊆ Γ := Finset.filter_subset _ _
  have rs : R ⊆ Γ := Finset.filter_subset _ _
  have sm (Q : Finset ℕ) (hq : Q ∈ L) (q : ℕ) (h : q ∈ Q) : q < B := by
    have pos : 0 < U Q := Finset.prod_pos fun r hr => ((pp _ (ls hq)).2 r hr).pos
    exact (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem (fun r => r) h)).trans_lt
      (Finset.mem_filter.mp hq).2
  have vd (Q : Finset ℕ) (hq : Q ∈ L) : U Q ∣ D :=
    Finset.prod_dvd_prod_of_subset Q I (fun q => q) (fun q h => Finset.mem_Icc.mpr
      ⟨((pp _ (ls hq)).2 q h).pos,(sm Q hq q h).le.trans (le_max_left _ _)⟩)
  have sd (Q : Finset ℕ) (hq : Q ∈ L) :
      (∏ r ∈ S.filter (fun r => a r ∈ Q),r) ∣ D := by
    apply Finset.prod_dvd_prod_of_subset
    intro r hr
    obtain ⟨hr,ar⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_Icc.mpr ⟨(pr r hr).1.pos,
      (short _ hr (sm _ hq _ ar)).trans (le_max_right _ _)⟩
  have small : ((E L).card:ℝ) + (n:ℝ)/(2*T*T) ≤ ((W L).card:ℝ)+2*D :=
    odd_prime_bounded_union_gap H T D n hH ht hd S a pr rcap L (fun _ h => valid _ (ls h))
      (fun X h Y k => dis _ (ls h) _ (ls k)) vd sd
      ⟨P,Finset.mem_filter.mpr ⟨hp,pl.trans_le (tm.trans mb)⟩,pl.le⟩
  have tail := odd_prime_disjoint_tail R (fun _ h => pp _ (rs h))
    (fun X h Y k => dis _ (rs h) _ (rs k)) M 0 hm
    (fun _ h => (Finset.mem_filter.mp h).2) (fun Q h q hq => ((pp _ (rs h)).2 _ hq).pos)
  rw [Nat.cast_zero,max_eq_left (Nat.cast_nonneg _)] at tail
  have extra : ((R.biUnion A).card:ℝ) ≤ n*(1/(M:ℝ)) := by
    calc
      _ ≤ ∑ Q ∈ R, ((A Q).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ Q ∈ R, (n:ℝ)*(1/(U Q:ℝ)) := by
        apply Finset.sum_le_sum
        intro Q hq
        obtain ⟨q,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (pp _ (rs hq)).1)
        exact (cost _ (rs hq) q h).trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _)
  have src : E Γ ⊆ E L ∪ R.biUnion A := by
    intro i hi
    obtain ⟨hr,Q,hq,x⟩ := Finset.mem_filter.mp hi
    rcases lt_or_ge (U Q) B with low|high
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hr,Q,Finset.mem_filter.mpr ⟨hq,low⟩,x⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨Q,Finset.mem_filter.mpr ⟨hq,high⟩,Finset.mem_filter.mpr ⟨hr,x⟩⟩)
  have tgt : W L ⊆ W Γ := by
    intro i hi
    obtain ⟨hr,Q,hq,x⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hr,Q,ls hq,x⟩
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have cover : 2*(D:ℝ) ≤ n*(1/(M:ℝ)) := by
    rw [mul_one_div,le_div_iff₀ mp]
    exact_mod_cast (show 2*D*M ≤ n by omega)
  have eq : (n:ℝ)/(2*T*T) = 2*(n*(1/(M:ℝ))) := by
    unfold M
    push_cast
    ring
  refine le_trans ((Finset.card_le_card src).trans (Finset.card_union_le _ _))
    (le_trans ?_ (Finset.card_le_card tgt))
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_add]
  linarith only [small,extra,cover,eq]
