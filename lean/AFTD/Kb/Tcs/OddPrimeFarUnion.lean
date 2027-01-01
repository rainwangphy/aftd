import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeDisjointTail

/-!
# odd_prime_far_union

Topic: graphs   Node: f018db19865a

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

Let Γ be a finite family of pairwise disjoint sets P with at least two primes each and products u(P) ≥ 8H² for some integer H ≥ 2. For each P take a predicate F(P,i) true for at most n(1−1/max(H,p))/u(P) indices in [0,n), for every p in P. The union count is at most the number of inputs in [1,n] divisible by at least one u(P).
-/

theorem odd_prime_far_union {n H : ℕ} (hH : 2 ≤ H) (F : Finset ℕ → ℕ → Prop)
    [∀ P, DecidablePred (F P)] (Γ : Finset (Finset ℕ))
    (valid : ∀ P ∈ Γ, 2 ≤ P.card ∧ ∀ p ∈ P, p.Prime)
    (dis : ∀ P ∈ Γ, ∀ Q ∈ Γ, P ≠ Q → Disjoint P Q)
    (large : ∀ P ∈ Γ, 8*H*H ≤ ∏ p ∈ P,p)
    (cap : ∀ P ∈ Γ, ∀ p ∈ P, (((Finset.range n).filter (F P)).card:ℝ) ≤
      n*((1 - 1/max (H:ℝ) (p:ℝ))/↑(∏ q ∈ P,q : ℕ))) :
    ((Finset.range n).filter (fun i => ∃ P ∈ Γ, F P i)).card ≤
      ((Finset.range n).filter (fun i => ∃ P ∈ Γ, (∏ p ∈ P,p) ∣ i+1)).card := by
  classical
  let U := fun P : Finset ℕ => ∏ p ∈ P,p
  let M := fun k : ℕ => (Finset.range n).filter fun i => k ∣ i+1
  let A := fun P : Finset ℕ => (Finset.range n).filter (F P)
  let B := fun P : Finset ℕ => M (U P)
  have goal (T : Finset (Finset ℕ)) (sub : T ⊆ Γ) :
      (T.biUnion A).card ≤ (T.biUnion B).card := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with rfl|ne
      · simp
      have all : (T.biUnion id).Nonempty := by
        obtain ⟨P,hP⟩ := ne
        obtain ⟨p,hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (valid P (sub hP)).1)
        exact ⟨p,Finset.mem_biUnion.mpr ⟨P,hP,hp⟩⟩
      let p := (T.biUnion id).min' all
      obtain ⟨P,hP,hp⟩ := Finset.mem_biUnion.mp (show p ∈ T.biUnion id from Finset.min'_mem _ all)
      change p ∈ P at hp
      let W := T.erase P
      have ws : W ⊆ Γ := (Finset.erase_subset _ _).trans sub
      have ds (Q : Finset ℕ) (hQ : Q ∈ W) : Disjoint P Q :=
        dis _ (sub hP) _ (ws hQ) (Finset.mem_erase.mp hQ).1.symm
      have low (Q : Finset ℕ) (hQ : Q ∈ W) (q : ℕ) (hq : q ∈ Q) : p < q := by
        have hle : p ≤ q := Finset.min'_le _ q
          (Finset.mem_biUnion.mpr ⟨Q,(Finset.mem_erase.mp hQ).2,hq⟩)
        exact lt_of_le_of_ne hle (by rintro rfl; exact Finset.disjoint_left.mp (ds _ hQ) hp hq)
      have tail := odd_prime_disjoint_tail W (fun Q h => valid _ (ws h))
        (fun X h Y k => dis _ (ws h) _ (ws k)) H p hH (fun Q h => large _ (ws h)) low
      have up : 0 < U P := Finset.prod_pos fun q h => ((valid P (sub hP)).2 _ h).pos
      have ov : B P ∩ W.biUnion B ⊆ W.biUnion (fun Q => M (U P*U Q)) := by
        intro i hi
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
        obtain ⟨Q,hQ,hb⟩ := Finset.mem_biUnion.mp b
        have cop : (U P).Coprime (U Q) := by
          apply Nat.coprime_prod_left_iff.mpr
          intro q hq
          apply Nat.coprime_prod_right_iff.mpr
          intro r hr
          exact (Nat.coprime_primes ((valid _ (sub hP)).2 q hq)
            ((valid _ (ws hQ)).2 r hr)).mpr (by rintro rfl; exact Finset.disjoint_left.mp (ds _ hQ) hq hr)
        obtain ⟨hr,dv⟩ := Finset.mem_filter.mp a
        exact Finset.mem_biUnion.mpr ⟨Q,hQ,Finset.mem_filter.mpr
          ⟨hr,cop.mul_dvd_of_dvd_of_dvd dv (Finset.mem_filter.mp hb).2⟩⟩
      have ovb : ((B P ∩ W.biUnion B).card:ℝ) ≤ n/(U P:ℝ)*(1/max (H:ℝ) (p:ℝ)) := by
        calc
          _ ≤ ∑ Q ∈ W, ((M (U P*U Q)).card:ℝ) := by
            exact_mod_cast (Finset.card_le_card ov).trans Finset.card_biUnion_le
          _ ≤ ∑ Q ∈ W, n/(U P:ℝ)*(1/(U Q:ℝ)) := by
            apply Finset.sum_le_sum
            intro Q hQ
            dsimp only [M]
            rw [Nat.card_multiples,div_mul_div_comm,mul_one,← Nat.cast_mul]
            exact Nat.cast_div_le
          _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left tail (by positivity)
      have paid : (A P).card + (B P ∩ W.biUnion B).card ≤ (B P).card := by
        have h : ((A P).card:ℝ) + ↑(B P ∩ W.biUnion B).card ≤ (n:ℝ)/U P := by
          refine le_trans (add_le_add (cap P (sub hP) p hp) ovb) ?_
          dsimp only [U]
          apply le_of_eq
          ring
        rw [show (B P).card = n/U P from Nat.card_multiples _ _]
        apply (Nat.le_div_iff_mul_le up).mpr
        exact_mod_cast (le_div_iff₀ (by exact_mod_cast up : (0:ℝ) < U P)).mp h
      have ind := ih W (Finset.erase_ssubset hP) ws
      have decomp : T = insert P W := (Finset.insert_erase hP).symm
      rw [decomp,Finset.biUnion_insert,Finset.biUnion_insert]
      have u := Finset.card_union_le (A P) (W.biUnion A)
      have v := Finset.card_union_add_card_inter (B P) (W.biUnion B)
      omega
  have conv (g : Finset ℕ → ℕ → Prop) [∀ P, DecidablePred (g P)] :
      ((Finset.range n).filter fun i => ∃ P ∈ Γ, g P i) =
        Γ.biUnion fun P => (Finset.range n).filter (g P) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_biUnion]
    grind
  rw [conv F,conv (fun P i => (∏ p ∈ P,p) ∣ i+1)]
  exact goal Γ (Finset.Subset.refl Γ)
