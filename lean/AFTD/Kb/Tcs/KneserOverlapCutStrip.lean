import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCutThreshold
import AFTD.Kb.Tcs.KneserOverlapCutDelete
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_overlap_cut_strip

Topic: combinatorics   Node: 1905df4c8b0e

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Let q be the cut tail size and s positive. For q+1≤2s, or for odd q+1 with either s even or q+1≤3s, or for even q+1 at s=1, a strictly shifted last red bit can be removed and absorbed into the cut tail. This holds for arbitrary tail rejection families obeying the indicated shift and order conditions, and counts both direct and dual misses. It preserves prescribed equalities of the cut sections and applies in particular at q=s+1.
-/

open Finset in
theorem kneser_overlap_cut_strip {ι : Type*} [Fintype ι] [PartialOrder ι]
    {k s : ℕ} (hs : 0 < s) (U : Finset ℕ)
    (span : ((U.card+1)%2 = 1 ∨ s=1 ∨ U.card+1 ≤ 2*s) ∧
      ((U.card+1)%2 ≠ s%2 ∨ U.card+1 ≤ 3*s))
    (c : ι ≃ ι) (cc : ∀ z, c (c z) = z) (fix : ∀ z, c z ≠ z)
    (r : ι → ℕ) (balance : ∀ z, r z + r (c z) + (U.card+1) = 2*k+s)
    (F G : ι → Prop) [DecidablePred F] [DecidablePred G]
    (nest : ∀ z, F z → G z) (dual : ∀ z, F (c z) ↔ ¬ G z)
    (shift : ∀ x y, x < y → G x → F y)
    (R : ι × Bool → ι × Bool → ℕ)
    (order : ∀ z w, z ≤ w → ∀ i, R (z,i) (w,i) = 0)
    (bit : ∀ z, R (z,false) (z,true) = 0 ∧ R (z,true) (z,false) ≤ 1)
    (rev : ∀ z w : ι × Bool, R (c w.1,!w.2) (c z.1,!z.2) = R z w)
    (D : ι × Bool → Finset (Finset ℕ))
    (down : ∀ z w, ∀ Y ∈ D w, Y ⊆ U → ∀ X ⊆ Y, X.card + R z w ≤ Y.card → X ∈ D z) :
    let q := U.card
    let J (z : ι × Bool) := k-r z.1-z.2.toNat
    let W (z : ι × Bool) := if z.2 then
      (if r z.1 < k ∧ ¬ G z.1 then 1 else 0)
      else (if r z.1 ≤ k ∧ ¬ F z.1 then 1 else 0)
    let d (z : ι × Bool) j := (U.powersetCard j ∩ D z).card
    let old := ∑ z, W z * (d z (J z) + (q.choose (J z) - d (c z.1,!z.2) (q-J z)))
    ∃ T : ι → ℕ, Antitone T ∧ (∀ z, T z ≤ q+2) ∧
      (∀ z w, (∀ i, R (z,i) (w,i) = 0 ∧ R (w,i) (z,i) = 0) → T z = T w) ∧
      ∃ V : ι → Prop, ∃ dec : DecidablePred V,
        Monotone V ∧ (∀ z, F z → V z) ∧ (∀ z, V z → G z) ∧ (∀ z, V (c z) ↔ ¬ V z) ∧
        (∑ z, @ite ℕ (V z) (dec z) 0 (if k < r z then 0 else
         (q+1).choose (k-r z)*((if k-r z < T z then 1 else 0) +
            (if k-r z+T (c z) < q+2 then 1 else 0)))) ≤ old := by
  classical
  intro q J W d old
  let C (z : ι × Bool) := (c z.1,!z.2)
  have inv : ∀ z, C (C z) = z := by rintro ⟨z,b⟩; simp [C,cc]
  have diag : ∀ z, R z z = 0 := fun z => order _ _ le_rfl _
  obtain ⟨t,cap,safe,lip,cost⟩ := kneser_overlap_cut_threshold U C inv R diag rev D down J W
  let A z := t (z,false)
  let B z := t (z,true)
  have anti (z w : ι) (l : z ≤ w) (i) : t (w,i) ≤ t (z,i) := by
    simpa only [order z w l i,add_zero] using lip (z,i) (w,i)
  have s1 (z) : B z ≤ A z := by
    simpa only [(bit z).1,add_zero] using lip (z,false) (z,true)
  have s2 (z) : A z ≤ B z+1 := (lip (z,true) (z,false)).trans (Nat.add_le_add_left (bit z).2 _)
  have pair (z) : q+1 ≤ A z + B (c z) := safe (z,false)
  obtain ⟨T,mon,limits,same,V,dec,vf,lo,hi,du,final⟩ :=
    kneser_overlap_cut_delete (N := q+1) (k := k) (by omega) hs c cc fix r balance F G nest
      dual shift A B (fun z => cap (z,false)) (fun {_ _} h => anti _ _ h false)
      (fun {_ _} h => anti _ _ h true) s1 s2 pair (by
        intro z _ _ _ _ _ _ _ _
        have := balance z
        dsimp only [q]
        constructor <;> omega)
  refine ⟨T,mon,fun z => (limits z).2.2,?_,V,dec,vf,lo,hi,du,final.trans ?_⟩
  · intro z w e
    have v (i) : t (z,i) = t (w,i) := by
      have u := lip (z,i) (w,i)
      have v := lip (w,i) (z,i)
      rw [(e i).1] at u
      rw [(e i).2] at v
      omega
    exact same _ _ (v false) (v true)
  · apply le_trans _ cost
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro z _
    rw [Fintype.sum_bool]
    simp only [J,W,C,Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,Nat.sub_zero, Nat.add_sub_cancel,q,A,B]
    by_cases e : k < r z
    · simp [e,show ¬ r z ≤ k by omega,show ¬ r z < k by omega]
    rw [if_neg e]
    have e₁ : r z ≤ k := by omega
    have e₂ : 0 < k-r z ↔ r z < k := by omega
    simp only [e₁,e₂,true_and]
    split_ifs <;> simp <;> omega
