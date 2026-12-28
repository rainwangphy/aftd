import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.Tcs.AntiRamseyPartitionCyclicBound
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber

/-!
# anti_ramsey_partition_low_palette

Topic: combinatorics   Node: 5048cd66c6c8

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates.

With the minimum representatives and cut error ε of the layer-mode lemma, the number of colours of rank at most r/3 is bounded by the cyclic palette size at r−k plus 14rε times the one-third binomial coefficient.
-/

namespace ARMix
open Finset
open scoped Classical
noncomputable section
variable {r c k : ℕ} {d : Data r c k}

lemma exists_good {U : SetR r} (F : PermR r → ℚ) (hF : avg U F < 1) :
    ∃ σ ∈ group U, F σ < 1 := by
  by_contra! h
  exact hF.not_ge ((avg_const U 1).symm.trans_le (avg_le h))

lemma take3 (U : SetR r) (a b t : ℕ) (h : a+b+t ≤ U.card) :
    ∃ A B C : SetR r, (A ∪ B ∪ C) ⊆ U ∧ A.card = a ∧ B.card = b ∧ C.card = t ∧
      Disjoint A B ∧ Disjoint (A ∪ B) C := by
  obtain ⟨A,ha,ea⟩ := exists_subset_card_eq (show a ≤ U.card by omega)
  obtain ⟨B,hb,eb⟩ := exists_subset_card_eq (show b ≤ (U \ A).card by
    rw [card_sdiff_of_subset ha];omega)
  obtain ⟨hb,dis⟩ := subset_sdiff.mp hb
  have ab := union_subset ha hb
  obtain ⟨C,hc,ec⟩ := exists_subset_card_eq (show t ≤ (U \ (A ∪ B)).card by
    rw [card_sdiff_of_subset ab,card_union_of_disjoint dis.symm];omega)
  exact ⟨A,B,C,union_subset ab (subset_sdiff.mp hc).1,ea,eb,ec,dis.symm,
    (subset_sdiff.mp hc).2.symm⟩

lemma realize (s : Setup d) (q : 7*s.ε < 1)
    (p : ℕ → Fin c) (hp : ∀ a : ℕ, 0 < a → a < k →
      layer s.U a (fun X => ind (d.f X ≠ p a)) ≤ 2*s.ε)
    (a b t : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : a < k) (hy : b < k) (hz : t < k)
    (e : a+b+t = r-k) :
    if t = 0 then p a = p b else p a = p b ∨ p a = p t ∨ p b = p t := by
  have hi := d.size
  have hs := s.size
  have lo := d.lower
  have ep := s.rate
  obtain ⟨A,B,C,sub,ea,eb,ec,ab,bc⟩ := take3 s.U a b t (by omega)
  have tsub := union_subset_iff.mp sub
  have xsub := union_subset_iff.mp tsub.1
  have all : (A ∪ B ∪ C).card = r-k := by
    rw [card_union_of_disjoint bc,card_union_of_disjoint ab,ea,eb,ec,e]
  let g := fun (n : ℕ) (X : SetR r) => if n = 0 then (0:ℚ) else ind (d.f X ≠ p n)
  have bd {X : SetR r} {n : ℕ} (hX : X ⊆ s.U) (en : X.card = n) (hn : n < k) :
      avg s.U (fun σ => g n (X.image σ)) ≤ 2*s.ε := by
    rcases Nat.eq_zero_or_pos n with he|he
    · simp only [g,he,if_true,avg_const]
      linarith
    rw [uniform hX,en]
    simpa only [g,if_neg he.ne'] using hp n he hn
  let F := fun σ : PermR r => g a (A.image σ) + g b (B.image σ) +
    g t (C.image σ) + ind (d.low ((A ∪ B ∪ C).image σ))
  have bm := uniform sub (fun X => ind (d.low X))
  rw [all] at bm
  have bdF : avg s.U F < 1 := by
    unfold F
    rw [avg_add,avg_add,avg_add]
    linarith only [q,bd xsub.1 ea hx,bd xsub.2 eb hy,bd tsub.2 ec hz,bm,s.right]
  obtain ⟨σ,_,hσ⟩ := exists_good F bdF
  have goals : d.f (A.image σ) = p a ∧ d.f (B.image σ) = p b ∧
      (t ≠ 0 → d.f (C.image σ) = p t) ∧ ¬ d.low (A.image σ ∪ B.image σ ∪ C.image σ) := by
    unfold F g ind at hσ
    rw [image_union,image_union] at hσ
    simp only [if_neg ha.ne',if_neg hb.ne'] at hσ
    split_ifs at hσ <;> norm_num at hσ
    all_goals tauto
  obtain ⟨pA,pB,pC,good⟩ := goals
  rw [← pA,← pB]
  have sa := (card_image_of_injective A σ.injective).trans ea
  have sb := (card_image_of_injective B σ.injective).trans eb
  have sc := (card_image_of_injective C σ.injective).trans ec
  have dis := (disjoint_image σ.injective).mpr ab
  have dis' := (disjoint_image σ.injective).mpr bc
  rw [image_union] at dis'
  split
  next he =>
    rw [card_eq_zero.mp (sc.trans he),union_empty] at good
    exact d.same (by omega) (by omega) (by omega) (by omega) dis good
  next he =>
    rw [← pC he]
    exact d.triple (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      dis dis' (by omega) good

lemma modal_palette (s : Setup d) (q : 7*s.ε < 1) :
    ∃ P : Finset (Fin c), P.card ≤ rainbow_zero_sum_free_number (r-k) ∧
      ∀ a : ℕ, 0 < a → a < k →
        ∃ p ∈ P, layer s.U a (fun X => ind (d.f X ≠ p)) ≤ 2*s.ε := by
  have hk := d.lower
  have hr := d.size
  have ne : Nonempty (Fin c) := ⟨d.f ∅⟩
  choose! w hw using anti_ramsey_partition_layer_mode s
  let p := fun a => if a = k then w 1 else w a
  have hp (a : ℕ) (ha : 0 < a) (hb : a < k) :
      layer s.U a (fun X => ind (d.f X ≠ p a)) ≤ 2*s.ε := by
    simpa only [p,if_neg hb.ne] using hw a ha hb
  refine ⟨(Ico 1 (r-k)).image p,anti_ramsey_partition_cyclic_bound (by omega) p ?_ ?_,
    fun a ha hb => ⟨p a,mem_image.mpr ⟨a,mem_Ico.mpr ⟨ha,by omega⟩,rfl⟩,hp _ ha hb⟩⟩
  · intro a b ha hb e
    by_cases h : a = k
    · have e' : b = 1 := by omega
      simp [p,h,e']
    by_cases g : b = k
    · have e' : a = 1 := by omega
      simp [p,g,e']
    simpa using realize s q p hp a b 0 ha hb (by omega) (by omega) (by omega) (by omega)
  intro a b t ha hb ht e
  simpa only [if_neg ht.ne'] using realize s q p hp a b t ha hb (by omega) (by omega) (by omega) e

end
end ARMix

namespace ARMix
open Finset
open scoped Classical
noncomputable section
variable {r c k : ℕ} {d : Data r c k}
lemma modal_loss (s : Setup d) (P : Finset (Fin c))
    (hp : ∀ a : ℕ, 0 < a → a < k →
      ∃ p ∈ P, layer s.U a (fun X => ind (d.f X ≠ p)) ≤ 2*s.ε)
    (a : ℕ) (ha : a < k) (hb : 0 < a+(s.Uᶜ).card) (hc : a+(s.Uᶜ).card < k) :
    layer s.U a (fun X => ind (d.f (X ∪ s.Uᶜ) ∉ P)) ≤ 3*s.ε := by
  have hi := d.size
  have hs := s.size
  have lo := d.lower
  rw [vcard] at hb hc
  let b := k-(a+(r-2*k))
  have leb : 0 < b := by unfold b;omega
  have ltb : b < k := by unfold b;omega
  have sum : b+a = s.U.card-(r-k) := by unfold b; omega
  obtain ⟨p,mem,ph⟩ := hp b leb ltb
  obtain ⟨B,bs,bc⟩ := exists_subset_card_eq (show b ≤ s.U.card by omega)
  obtain ⟨A,az,ac⟩ := exists_subset_card_eq (show a ≤ (s.U \ B).card by
    rw [card_sdiff_of_subset bs];omega)
  obtain ⟨as,ad⟩ := subset_sdiff.mp az
  let f := fun X : SetR r => ind (d.f (X ∪ s.Uᶜ) ∉ P)
  have ee : (B ∪ A).card = s.U.card-(r-k) := by rw [card_union_of_disjoint ad.symm,ac,bc,sum]
  have e := uniform as f
  rw [ac] at e
  change layer s.U a f ≤ _
  rw [← e]
  let t := fun T : SetR r => ind (d.low (T ∪ s.Uᶜ))
  let u := fun T : SetR r => ind (d.f T ≠ p)
  calc
    _ ≤ avg s.U (fun σ => t ((B ∪ A).image σ) + u (B.image σ)) := by
      refine avg_le fun σ h => ?_
      rw [image_union]
      have he := cut s (stable h bs) (stable h as) ((disjoint_image σ.injective).mpr ad.symm)
        (by rw [card_image_of_injective _ σ.injective,card_image_of_injective _ σ.injective,bc,ac,sum])
        (by rw [card_image_of_injective _ σ.injective,bc];omega)
        (by rw [card_image_of_injective _ σ.injective,bc];omega)
      unfold f t u ind
      split_ifs <;> norm_num
      all_goals grind
    _ ≤ _ := by
      rw [avg_add, uniform (union_subset bs as), uniform bs,ee,bc]
      unfold t u
      linarith only [s.left,ph]

lemma number_on_layer (U : SetR r) (a : ℕ) (P : SetR r → Prop) [DecidablePred P]
    (ha : a ≤ U.card) (q : ℚ) (h : layer U a (fun X => ind (P X)) ≤ q) :
    (((powersetCard a U).filter P).card : ℚ) ≤ q*U.card.choose a := by
  have e : (∑ X ∈ powersetCard a U, ind (P X)) =
      ∑ X ∈ powersetCard a U, (if P X then (1:ℚ) else 0) := by
    refine sum_congr rfl (fun X _ => ?_)
    by_cases hx : P X <;> simp [ind,hx]
  rw [sum_boole] at e
  rw [← e]
  exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos ha : (0:ℚ) < U.card.choose a)).mp h

lemma small_count (s : Setup d) (P : Finset (Fin c))
    (hp : ∀ a : ℕ, 0 < a → a < k →
      ∃ p ∈ P, layer s.U a (fun X => ind (d.f X ≠ p)) ≤ 2*s.ε)
    (a : ℕ) (ha : a ≤ r/3) (hv : a+(s.Uᶜ).card < k)
    (V : SetR r) (hv' : V = ∅ ∨ V = s.Uᶜ) :
    (((powersetCard a s.U).filter (fun X => (X ∪ V).Nonempty ∧ d.f (X ∪ V) ∉ P)).card : ℚ) ≤
      3*s.ε*(r.choose (r/3) : ℚ) := by
  have hh := d.size
  have hs := s.size
  have lo := d.lower
  have ep := s.rate
  have hc : a < k := by omega
  let F := fun X : SetR r => (X ∪ V).Nonempty ∧ d.f (X ∪ V) ∉ P
  have pos : (0:ℚ) < s.U.card.choose a := by exact_mod_cast Nat.choose_pos (by omega : a ≤ s.U.card)
  have aux : layer s.U a (fun X => ind (F X)) ≤ 3*s.ε := by
    by_cases he : a+V.card = 0
    · have j : a = 0 := by omega
      have v : V = ∅ := card_eq_zero.mp (by omega)
      simp only [layer,j,powersetCard_zero,sum_singleton,F,v,union_empty,ind,Finset.not_nonempty_empty,false_and,if_false,zero_div]
      linarith
    have bound : layer s.U a (fun X => ind (d.f (X ∪ V) ∉ P)) ≤ 3*s.ε := by
      rcases hv' with e|e
      · subst V
        simp only [card_empty,add_zero] at he
        obtain ⟨p,pm,pb⟩ := hp a (by omega) hc
        apply le_trans _ (show 2*s.ε ≤ 3*s.ε by linarith)
        refine le_trans ?_ pb
        refine div_le_div_of_nonneg_right (sum_le_sum fun X _ => ?_) pos.le
        rw [union_empty]
        unfold ind
        split_ifs <;> norm_num
        all_goals grind
      subst V
      exact modal_loss s P hp a hc (by omega) hv
    refine le_trans ?_ bound
    refine div_le_div_of_nonneg_right (sum_le_sum fun X _ => ?_) pos.le
    unfold ind F
    split_ifs <;> norm_num
    all_goals tauto
  refine le_trans (number_on_layer s.U a (fun X => (X ∪ V).Nonempty ∧ d.f (X ∪ V) ∉ P)
    (by omega) _ aux) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have mono : ∀ i ≤ r/3, r.choose i ≤ r.choose (r/3) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      exact (Nat.choose_le_succ_of_lt_half_left (show i < r/2 by omega)).trans ih
  exact_mod_cast (Nat.choose_le_choose a (by omega : s.U.card ≤ r)).trans (mono _ ha)
end
end ARMix

namespace ARMix
open Finset
open scoped Classical
noncomputable section
variable {r c k : ℕ} {d : Data r c k}

lemma decomp (s : Setup d) (S : SetR r) :
    S = (S ∩ s.U) ∪ ∅ ∨ S = (S ∩ s.U) ∪ s.Uᶜ := by
  have l : (s.Uᶜ).card ≤ 1 := by rw [vcard]; have := d.size;omega
  by_cases h : S ⊆ s.U
  · left; rw [union_empty,inter_eq_left.mpr h]
  obtain ⟨x,hx,hn⟩ := not_subset.mp h
  right
  refine Subset.antisymm (fun a ha => mem_union.mpr ?_) (union_subset inter_subset_left ?_)
  · by_cases e : a ∈ s.U
    · exact Or.inl (mem_inter.mpr ⟨ha,e⟩)
    exact Or.inr (mem_compl.mpr e)
  intro a ha
  exact (card_le_one_iff.mp l ha (mem_compl.mpr hn) : a = x).symm ▸ hx
end
end ARMix

open ARMix Finset in
open scoped Classical in
theorem anti_ramsey_partition_low_palette {r c k : ℕ} {d : ARMix.Data r c k} (s : Setup d) :
    (((univ : Finset (Fin c)).filter (fun i => (d.R i).card ≤ r/3)).card : ℚ) ≤
      (rainbow_zero_sum_free_number (r-k) : ℚ) + 14*r*s.ε*r.choose (r/3) := by
  have hi := d.size
  have hs := s.size
  have lo := d.lower
  have ep := s.rate
  let N := (r.choose (r/3) : ℚ)
  let L := range (r/3+1)
  let E := (univ : Finset (Fin c)).filter (fun i => (d.R i).card ≤ r/3)
  have ex : ∃ P : Finset (Fin c), P.card ≤ rainbow_zero_sum_free_number (r-k) ∧
      (1 ≤ 7*s.ε ∨ ∀ a : ℕ, 0 < a → a < k →
        ∃ p ∈ P, layer s.U a (fun X => ind (d.f X ≠ p)) ≤ 2*s.ε) := by
    rcases lt_or_ge (7*s.ε) 1 with h|h
    · obtain ⟨P,le,prop⟩ := modal_palette s h
      exact ⟨P,le,Or.inr prop⟩
    exact ⟨∅,Nat.zero_le _,Or.inl h⟩
  obtain ⟨P,pc,hp⟩ := ex
  let G (V : SetR r) (a : ℕ) := (powersetCard a s.U).filter
    (fun X => (X ∪ V).Nonempty ∧ d.f (X ∪ V) ∉ P)
  let W (V : SetR r) := L.biUnion fun a => (G V a).image fun X => d.f (X ∪ V)
  have one (V : SetR r) (hv : V = ∅ ∨ V = s.Uᶜ) (a : ℕ) (ha : a ∈ L) :
      ((G V a).card : ℚ) ≤ 7*s.ε*N := by
    have a3 : a ≤ r/3 := by have := mem_range.mp ha;omega
    rcases hp with q|q
    · have mono : ∀ i ≤ r/3, r.choose i ≤ r.choose (r/3) := by
        intro i hx
        induction hx using Nat.decreasingInduction with
        | self => exact le_rfl
        | of_succ i hx ih =>
          exact (Nat.choose_le_succ_of_lt_half_left (show i < r/2 by omega)).trans ih
      have t : (G V a).card ≤ r.choose (r/3) :=
        (card_filter_le _ _).trans (by rw [card_powersetCard]; exact
          (Nat.choose_le_choose a (by omega : s.U.card ≤ r)).trans (mono _ a3))
      exact le_trans (by unfold N; exact_mod_cast t : ((G V a).card : ℚ) ≤ N)
        (le_mul_of_one_le_left (by unfold N;positivity) q)
    exact (small_count s P q a a3 (by rw [vcard];omega) V hv).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have bound (V : SetR r) (hv : V = ∅ ∨ V = s.Uᶜ) :
      ((W V).card : ℚ) ≤ 7*r*s.ε*N := by
    have j : (W V).card ≤ ∑ a ∈ L, (G V a).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    calc
      _ ≤ ∑ a ∈ L, ((G V a).card : ℚ) := by exact_mod_cast j
      _ ≤ ∑ _a ∈ L, 7*s.ε*N := sum_le_sum (one V hv)
      _ = (L.card : ℚ) * (7*s.ε*N) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (r:ℚ) * (7*s.ε*N) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show L.card ≤ r by unfold L;rw [card_range];omega)) (by unfold N;positivity)
      _ = _ := by ring
  have sub : E ⊆ P ∪ (W ∅ ∪ W s.Uᶜ) := by
    intro i he
    by_cases h : i ∈ P
    · exact mem_union_left _ h
    have hx := (mem_filter.mp he).2
    have hX : (d.R i ∩ s.U).card ∈ L :=
      mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans hx))
    have get (V : SetR r) (e : d.R i = d.R i ∩ s.U ∪ V) : i ∈ W V := by
      refine mem_biUnion.mpr ⟨_,hX,mem_image.mpr ⟨d.R i ∩ s.U,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩,?_⟩,?_⟩⟩
      · rw [← e,(d.rank i).2.2]
        exact ⟨(d.rank i).1,h⟩
      rw [← e,(d.rank i).2.2]
    exact mem_union_right _ (mem_union.mpr ((decomp s _).imp (get _) (get _)))
  have b : E.card ≤ rainbow_zero_sum_free_number (r-k) + ((W ∅).card+(W s.Uᶜ).card) :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add pc (card_union_le _ _)))
  have b' := (Nat.cast_le (α := ℚ)).mpr b
  push_cast at b'
  change (E.card : ℚ) ≤ _ + 14*r*s.ε*N
  linarith only [b',bound ∅ (Or.inl rfl), bound s.Uᶜ (Or.inr rfl)]
