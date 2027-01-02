import AFTD.Prelude
import AFTD.Kb.Tcs.UlamIndexSunflower
import AFTD.Kb.Tcs.UlamCriticalSupport
import AFTD.Kb.Tcs.UlamCriticalTriangle
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_order_kernel

Topic: combinatorics   Node: 4bf65efd57a1

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/kernel-4048.md

For every natural k there is a natural B such that for all natural n and t the following holds. Let F be a finite family of permutations of n labels, and H a function assigning a subset of the labels to each permutation. Suppose H(a) has at most t+k elements for each a in F. For every a,b in F suppose some subset of H(a) intersect H(b) with at least t elements has the same relative order in a and b. Then there exists one set W of at most t+B labels such that for every a,b in F such an agreement of size at least t exists inside H(a) intersect H(b) intersect W.
-/

set_option maxHeartbeats 1150000
open UBound Finset

theorem ulam_order_kernel (k : ℕ) :
    ∃ B : ℕ, ∀ {n t : ℕ} (F : Fam n) (H : Word n → Pool n),
      (∀ a ∈ F, (H a).card ≤ t+k) →
      (∀ a ∈ F, ∀ b ∈ F, ∃ U ⊆ H a ∩ H b, t ≤ U.card ∧ Same a b U) →
      ∃ W : Pool n, W.card ≤ t+B ∧ ∀ a ∈ F, ∀ b ∈ F,
        ∃ U ⊆ (H a ∩ H b) ∩ W, t ≤ U.card ∧ Same a b U := by
  classical
  let m := 2^(6*k)*(6*k+1)
  let d := (m+1)^(m*(7*k+1)+1)
  obtain ⟨N,flower⟩ := ulam_index_sunflower (6*k) (d+2) (by omega)
  refine ⟨k+N,?_⟩
  intro n t F H size both
  rcases F.eq_empty_or_nonempty with h | ⟨a,af⟩
  · subst F
    exact ⟨∅,by simp,by simp⟩
  let A := H a
  have ac : A.card ≤ t+k := size a af
  let ok (W : Pool n) := ∀ p ∈ F, ∀ q ∈ F,
    ∃ U ⊆ (H p ∩ H q) ∩ W, t ≤ U.card ∧ Same p q U
  let K := univ.filter fun W => A ⊆ W ∧ ok W
  have good (W : Pool n) : W ∈ K ↔ A ⊆ W ∧ ok W := by simp [K]
  have ne : K.Nonempty := by
    refine ⟨univ,(good _).mpr ⟨subset_univ _,?_⟩⟩
    intro p pf q qf
    rw [inter_univ]
    exact both _ pf _ qf
  obtain ⟨W,wk,minW⟩ := exists_min_image K Finset.card ne
  obtain ⟨aw,works⟩ := (good W).mp wk
  refine ⟨W,?_,works⟩
  by_contra! large
  let I := W \ A
  have big : N ≤ I.card := by
    rw [show I = W \ A from rfl,card_sdiff_of_subset aw]
    omega
  have findPair (i) (hi : i ∈ I) : ∃ p ∈ F, ∃ q ∈ F,
      ¬ ∃ U ⊆ (H p ∩ H q) ∩ (W.erase i), t ≤ U.card ∧ Same p q U := by
    obtain ⟨iw,ia⟩ := mem_sdiff.mp hi
    by_contra h
    have keep : A ⊆ W.erase i := fun _ hx => mem_erase.mpr
      ⟨ne_of_mem_of_not_mem hx ia,aw hx⟩
    have sub : ok (W.erase i) := by
      intro p pf q qf
      by_contra fail
      exact h ⟨p,pf,q,qf,fail⟩
    exact (card_erase_lt_of_mem iw).not_ge (minW _ ((good _).mpr ⟨keep,sub⟩))
  choose! p pf q qf clash using findPair
  have hit (b) (bf : b ∈ F) : t ≤ (A ∩ H b).card := by
    obtain ⟨U,us,tu,_⟩ := both _ af _ bf
    exact tu.trans (card_le_card us)
  have findZ (i) (hi : i ∈ I) : ∃ Z : Pool n, i ∈ Z ∧ Z.card ≤ 6*k ∧
      ((H (p i) ∪ H (q i)) ∩ W) \ A ⊆ Z ∧
      ∀ L ⊆ A ∪ Z, L ⊆ W.erase i → L ∩ Z ⊆ H (p i) ∩ H (q i) →
        Same (p i) (q i) (L ∩ Z) → L.card < t :=
    ulam_critical_support A W _ _ _ _ i (mem_sdiff.mp hi).2 aw (size _ (pf i hi))
      (size _ (qf i hi)) ac (hit _ (pf i hi)) (hit _ (qf i hi))
      (works _ (pf i hi) _ (qf i hi)) (clash i hi)
  choose! Z memZ cap extZ localZ using findZ
  obtain ⟨J,js,jc,C,cc,goodC,twin⟩ := flower I Z big fun i hi => ⟨memZ _ hi,cap _ hi⟩
  have larg : d < J.card := by omega
  obtain ⟨i,ij,L,ls,li,lpq,agr,tl⟩ :=
    ulam_critical_triangle A W C J Z ac cc larg (fun i hi =>
      ⟨memZ i (js hi),(mem_sdiff.mp (js hi)).2,(goodC i hi).1,(goodC i hi).2,cap i (js hi)⟩)
      twin aw p q (fun i => H (p i)) (fun i => H (q i))
      (fun i hi => extZ i (js hi))
      (fun i hi j hj _ => works _ (pf i (js hi)) _ (qf j (js hj)))
  exact (localZ i (js ij) L ls li lpq agr).not_ge tl
