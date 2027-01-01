import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_two_track_matching

Topic: combinatorics   Node: cccabef3c106

Provenance: helper lemma. IN-3898, OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. Toward the uniform case at common length three in ulam_anticode_conjecture. See state/campaigns/ulam_anticode_conjecture/matching.md.

For a matching of position pairs with increasing left and increasing corresponding right endpoints, one fixed permutation of positions takes each input word to a word sharing at most two symbols in a common subsequence with every result of swapping any subset of these pairs in the input.
-/

set_option maxHeartbeats 1800000
namespace UWeak
open UBound Finset

-- Place larger keys earlier in the word.
private lemma descending_keys {n : ℕ} (key : Fin n → ℕ) (inj : Function.Injective key) :
    ∃ σ : Word n, ∀ i j, key i < key j → σ.symm j < σ.symm i := by
  classical
  let P (i : Fin n) := univ.filter fun j => key i < key j
  have absent (i : Fin n) : i ∉ P i := fun h => lt_irrefl _ (mem_filter.mp h).2
  have bound (i : Fin n) : (P i).card < n := by
    have proper : P i ⊂ univ :=
      ⟨subset_univ _, fun h => absent i (h (mem_univ i))⟩
    simpa using card_lt_card proper
  have dec (i j : Fin n) (ij : key i < key j) : (P j).card < (P i).card := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ k,ij.trans (mem_filter.mp hk).2⟩
    · exact fun h => absent j (h (mem_filter.mpr ⟨mem_univ j,ij⟩))
  let r (i : Fin n) : Fin n := ⟨(P i).card,bound i⟩
  have ri : Function.Injective r := by
    intro i j h
    have eq : (P i).card = (P j).card := congrArg Fin.val h
    by_contra ne
    rcases lt_or_gt_of_ne (inj.ne ne) with hi | hj
    · exact (dec i j hi).ne eq.symm
    · exact (dec j i hj).ne eq
  refine ⟨(Equiv.ofBijective r (Finite.injective_iff_bijective.mp ri)).symm,?_⟩
  exact fun i j h => dec i j h

private lemma two_tracks {n : ℕ} (a b : Word n) (T : Pool n)
    (rev : ∀ i j : Fin n, i < j → (i ∈ T ↔ j ∈ T) → a.symm (b j) < a.symm (b i)) :
    ulam_lcs n a b ≤ 2 := by
  classical
  unfold ulam_lcs
  apply Finset.sup_le
  intro S hs
  have same : Same a b S := (mem_filter.mp hs).2
  let P (x : Fin n) := b.symm x ∈ T
  have clash (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S)
      (xy : b.symm x < b.symm y) (side : P x ↔ P y) : False := by
    have e := rev _ _ xy side
    rw [b.apply_symm_apply,b.apply_symm_apply] at e
    exact lt_asymm ((same x hx y hy).mpr xy) e
  have uniq (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S)
      (side : P x ↔ P y) : x = y := by
    rcases lt_trichotomy (b.symm x) (b.symm y) with h | h | h
    · exact (clash x hx y hy h side).elim
    · exact b.symm.injective h
    · exact (clash y hy x hx h side.symm).elim
  have lo : (S.filter P).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨si,pi⟩ := mem_filter.mp hi
    obtain ⟨sj,pj⟩ := mem_filter.mp hj
    exact uniq i si j sj (iff_of_true pi pj)
  have hi : (S.filter fun x => ¬ P x).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨si,pi⟩ := mem_filter.mp hi
    obtain ⟨sj,pj⟩ := mem_filter.mp hj
    exact uniq i si j sj (iff_of_false pi pj)
  rw [← card_filter_add_card_filter_not (s := S) P]
  exact Nat.add_le_add lo hi

end UWeak
open UWeak UBound Finset
open scoped BigOperators

theorem ulam_two_track_matching {n : ℕ} (M : Finset (Fin n × Fin n))
    (lt : ∀ e ∈ M, e.1 < e.2)
    (mono : ∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 < f.2)
    (sep : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) :
    ∃ σ : Word n, ∀ (H : Finset (Fin n × Fin n)), H ⊆ M → ∀ p q : Word n,
      (∀ e ∈ H, q e.1 = p e.2 ∧ q e.2 = p e.1) →
      (∀ i, (∀ e ∈ H, i ≠ e.1 ∧ i ≠ e.2) → q i = p i) →
      ulam_lcs n (σ.trans p) q ≤ 2 := by
  classical
  let T : Pool n := M.image Prod.snd
  have right (e : Fin n × Fin n) (he : e ∈ M) : e.2 ∈ T :=
    mem_image_of_mem Prod.snd he
  have left (e : Fin n × Fin n) (he : e ∈ M) : e.1 ∉ T := by
    intro ht
    obtain ⟨f,hf,eq⟩ := mem_image.mp ht
    by_cases h : e = f
    · subst f
      exact (lt e he).ne eq.symm
    exact (sep e he f hf h).2.1 eq.symm
  let root (i : Fin n) : Fin n :=
    if h : i ∈ T then (mem_image.mp h).choose.1 else i
  have base (i : Fin n) (hi : i ∉ T) : root i = i := by
    unfold root
    rw [dif_neg hi]
  have endpt (e : Fin n × Fin n) (he : e ∈ M) : root e.2 = e.1 := by
    have ht := right e he
    have eq : (mem_image.mp ht).choose = e := by
      by_contra ne
      have h := (mem_image.mp ht).choose_spec
      exact (sep _ h.1 e he ne).2.2.2 h.2
    unfold root
    rw [dif_pos ht,eq]
  have strict (i j : Fin n) (ij : i < j) (side : i ∈ T ↔ j ∈ T) : root i < root j := by
    by_cases hi : i ∈ T
    · have hj := side.mp hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
      rw [endpt e he,endpt f hf]
      rcases lt_trichotomy e.1 f.1 with h | h | h
      · exact h
      · have ne : e ≠ f := fun eq => ij.ne (congrArg Prod.snd eq)
        exact ((sep e he f hf ne).1 h).elim
      · exact (lt_asymm ij (mono f hf e he h)).elim
    rw [base i hi,base j (mt side.mpr hi)]
    exact ij
  let key (i : Fin n) := 2*(root i).val + if i ∈ T then 1 else 0
  have interval (i : Fin n) :
      2*(root i).val ≤ key i ∧ key i ≤ 2*(root i).val+1 := by
    unfold key
    split <;> omega
  have inj : Function.Injective key := by
    intro i j eq
    have side : i ∈ T ↔ j ∈ T := by
      unfold key at eq
      by_cases hi : i ∈ T
      · by_cases hj : j ∈ T
        · exact iff_of_true hi hj
        rw [if_pos hi,if_neg hj] at eq
        omega
      by_cases hj : j ∈ T
      · rw [if_neg hi,if_pos hj] at eq
        omega
      exact iff_of_false hi hj
    have ei := interval i
    have ej := interval j
    rcases lt_trichotomy i j with h | h | h
    · have := strict i j h side
      omega
    · exact h
    · have := strict j i h side.symm
      omega
  obtain ⟨σ,ord⟩ := descending_keys key inj
  refine ⟨σ,?_⟩
  intro H sub p q swap fixed
  have sameRoot (i : Fin n) : root (p.symm (q i)) = root i := by
    by_cases away : ∀ e ∈ H, i ≠ e.1 ∧ i ≠ e.2
    · rw [fixed i away,p.symm_apply_apply]
    push Not at away
    obtain ⟨e,he,hit⟩ := away
    have hm := sub he
    have eq : i = e.1 ∨ i = e.2 := by tauto
    rcases eq with hi | hi
    · rw [hi,(swap e he).1,p.symm_apply_apply,endpt e hm,base e.1 (left e hm)]
    · rw [hi,(swap e he).2,p.symm_apply_apply,endpt e hm,base e.1 (left e hm)]
  apply two_tracks (σ.trans p) q T
  intro i j ij side
  change σ.symm (p.symm (q j)) < σ.symm (p.symm (q i))
  apply ord
  have step := strict i j ij side
  have a := (interval (p.symm (q i))).2
  have b := (interval (p.symm (q j))).1
  rw [sameRoot] at a b
  omega
