import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteUpsetCountsMatch
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# odd_prime_residue_switch

Topic: graphs   Node: 96fc39bb941b

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Switching one group of divisibility predicates without disturbing earlier groups.

Let n be natural, P and p be coprime positive integers and G a finite set of positive integers each coprime to both two and P. Assume the sum over r in G of floor(n/(Pr))+1 is at most floor(n/(Pp)). There is a permutation e of Fin n preserving residues modulo P that sends each i for which some r in G divides 2i+1 to an index with p dividing e(i)+1.
-/

theorem odd_prime_residue_switch {n P p : ℕ} (G : Finset ℕ)
    (hP : 0 < P) (hp : 0 < p) (hcp : P.Coprime p)
    (hG : ∀ r ∈ G, 0 < r ∧ r.Coprime 2 ∧ P.Coprime r)
    (budget : ∑ r ∈ G, (n/(P*r)+1) ≤ n/(P*p)) :
    ∃ e : Equiv.Perm (Fin n), (∀ i, (e i).val ≡ i.val [MOD P]) ∧
      ∀ i, (∃ r ∈ G, r ∣ 2*i.val+1) → p ∣ (e i).val+1 := by
  classical
  let f (i : Fin n) : ℕ := i.val % P
  let F (u : ℕ) := {i : Fin n // f i = u}
  let D (u : ℕ) (i : F u) : Prop := ∃ r ∈ G, r ∣ 2*i.val.val+1
  let C (u : ℕ) (i : F u) : Prop := p ∣ i.val.val+1
  have step (u : ℕ) : ∃ e : Equiv.Perm (F u), ∀ i, D u i → C u (e i) := by
    by_cases hu : u < P
    swap
    · refine ⟨Equiv.refl _,fun i _ => ?_⟩
      exact (hu (by rw [← i.property]; exact Nat.mod_lt _ hP)).elim
    let T (r : ℕ) := Finset.univ.filter fun i : F u => r ∣ 2*i.val.val+1
    have bound (r : ℕ) (hr : r ∈ G) : (T r).card ≤ n/(P*r)+1 := by
      obtain ⟨hr0,hr2,hrP⟩ := hG _ hr
      rw [← Finset.card_range (n/(P*r)+1)]
      apply Finset.card_le_card_of_injOn (fun i : F u => i.val.val / (P*r))
      · intro i _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.val.isLt.le))
      intro i hi j hj he
      have hmod : i.val.val ≡ j.val.val [MOD P] := i.property.trans j.property.symm
      have hc : 2*i.val.val+1 ≡ 2*j.val.val+1 [MOD r] :=
        (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hi).2).trans
          (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hj).2).symm
      have hmod' := Nat.ModEq.cancel_left_of_coprime hr2
        (Nat.ModEq.add_right_cancel' 1 hc)
      have hrm := (Nat.modEq_and_modEq_iff_modEq_mul hrP).mp ⟨hmod,hmod'⟩
      apply Subtype.ext
      apply Fin.ext
      rw [← Nat.mod_add_div i.val.val (P*r),← Nat.mod_add_div j.val.val (P*r)]
      exact congrArg₂ (· + ·) (show _ = _ from hrm) (congrArg ((P*r) * ·) he)
    have cost : (Finset.univ.filter (D u)).card ≤ n/(P*p) := by
      refine le_trans (b := (G.biUnion T).card) (Finset.card_le_card ?_)
        (Finset.card_biUnion_le.trans ((Finset.sum_le_sum bound).trans budget))
      intro i hi
      obtain ⟨r,hr,hd⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
    let z := Nat.chineseRemainder hcp u (p-1)
    have hz : z.val < P*p := Nat.chineseRemainder_lt_mul hcp _ _ hP.ne' hp.ne'
    let j (a : Fin (n/(P*p))) := P*p*a.val+z.val
    have jb (a : Fin (n/(P*p))) : j a < n := by
      have hb : P*p*(a.val+1) ≤ n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hP hp)).mp a.isLt
      unfold j
      rw [mul_add,mul_one] at hb
      omega
    have both (a : Fin (n/(P*p))) : j a ≡ u [MOD P] ∧ j a ≡ p-1 [MOD p] := by
      have h : j a ≡ z.val [MOD P*p] := Nat.ModEq.modulus_mul_add
      exact ⟨(h.of_dvd (dvd_mul_right _ _)).trans z.property.1,
        (h.of_dvd (dvd_mul_left _ _)).trans z.property.2⟩
    let b (a : Fin (n/(P*p))) : F u := ⟨⟨j a,jb a⟩,(show j a % P = u % P from (both a).1).trans
      (Nat.mod_eq_of_lt hu)⟩
    have supply : n/(P*p) ≤ (Finset.univ.filter (C u)).card := by
      suffices h : (Finset.univ : Finset (Fin (n/(P*p)))).card ≤
          (Finset.univ.filter (C u)).card by simpa using h
      apply Finset.card_le_card_of_injOn b
      · intro a _
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,Nat.modEq_zero_iff_dvd.mp ?_⟩
        have ha := (both a).2.add_right 1
        rw [Nat.sub_add_cancel hp] at ha
        exact ha.trans Nat.modulus_modEq_zero
      intro a _ a' _ he
      have hj : P*p*a.val+z.val = P*p*a'.val+z.val :=
        congrArg (fun i : F u => i.val.val) he
      exact Fin.ext (Nat.mul_left_cancel (Nat.mul_pos hP hp) (Nat.add_right_cancel hj))
    apply finite_upset_counts_match (D u) (C u)
    intro U hU
    by_cases h : U False
    · exact Finset.card_le_card fun i _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hU (show False → C u i from False.elim) h⟩
    by_cases ht : U True
    · refine le_trans (Finset.card_le_card ?_) ((cost.trans supply).trans (Finset.card_le_card ?_))
      · intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        by_contra hn
        exact h (hU hn (Finset.mem_filter.mp hi).2)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU (fun _ => (Finset.mem_filter.mp hi).2) ht⟩
    apply Finset.card_le_card
    intro i hi
    exact (ht (hU (fun _ => True.intro) (Finset.mem_filter.mp hi).2)).elim
  choose e he using step
  refine ⟨Equiv.ofFiberEquiv (f:=f) (g:=f) e,fun i => Equiv.ofFiberEquiv_map e i,?_⟩
  intro i h
  exact he (f i) ⟨i,rfl⟩ h
