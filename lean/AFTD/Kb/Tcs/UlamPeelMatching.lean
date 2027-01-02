import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDecreasingChoice
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamBloomPlace
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamInsertionCardBound

/-!
# ulam_peel_matching

Topic: combinatorics   Node: 87a4163703ae

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

Let C have opposite orders a,w within each of d≥2 colors. Take at most |C| distinct gap indices in a, represented by twice their indices, and add the next integer as a second slot at a designated index u if present. Assign all slots to distinct gaps of w. Each slot has a color such that the two prefix counts in its source and target gaps sum to that color’s size, and targets decrease strictly with slot number within each color.
-/

set_option maxHeartbeats 1400000
open UBound Finset
namespace UPeel
variable {n d : ℕ}

private lemma match_pre_mono (a : Word n) (C : Pool n) {i j : ℕ} (h : i ≤ j) :
    pre a C i ⊆ pre a C j := by
  intro x hx
  obtain ⟨xc,lt⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xc,lt.trans_le h⟩

private lemma match_chain (a : Word n) (C : Pool n) (r : Fin n → ℕ) (I : Finset ℕ)
    (hi : I.Nonempty) (li : ∀ i ∈ I, i ≤ C.card)
    (val : ∀ x ∈ C, r x ∈ range d) :
    I.card + d ≤ 1 + ∑ h ∈ range d,
      ((I.image (pre a C)).image (fun A => (A ∩ cls C r h).card)).card := by
  have inj : Set.InjOn (pre a C) ↑I := by
    intro i hi' j hj e
    have ci : (pre a C i).card = i := UBloom.initial_count a C i (li i hi')
    have cj : (pre a C j).card = j := UBloom.initial_count a C j (li j hj)
    exact ci.symm.trans ((congrArg Finset.card e).trans cj)
  have sub : ∀ A ∈ I.image (pre a C), A ⊆ C := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact filter_subset _ _
  have ch : ∀ A ∈ I.image (pre a C), ∀ B ∈ I.image (pre a C), A ⊆ B ∨ B ⊆ A := by
    intro A hA B hB
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact (le_total i j).imp (match_pre_mono a C) (match_pre_mono a C)
  have h := UBound.chain_image r (range d) (I.image (pre a C)) C (hi.image _) val sub ch
  rw [card_image_of_injOn inj,card_range] at h
  exact h

lemma match_pack (a w : Word n) (C : Pool n) (r : Fin n → ℕ)
    (hr : ranked a w C d r) (I J : Finset ℕ) (hi : I.Nonempty) (hj : J.Nonempty)
    (li : ∀ i ∈ I, i ≤ C.card) (lj : ∀ j ∈ J, j ≤ C.card)
    (miss : ∀ i ∈ I, ∀ j ∈ J, ∀ h < d, ¬ edge a w C r i j h) :
    I.card + J.card + d ≤ C.card + 2 := by
  have val (x : Fin n) (hx : x ∈ C) : r x ∈ range d := mem_range.mpr (hr.1 x hx)
  have left := match_chain a C r I hi li val
  have right := match_chain w C r J hj lj val
  have bound (h : ℕ) (hh : h ∈ range d) :
      ((I.image (pre a C)).image (fun A => (A ∩ cls C r h).card)).card +
      ((J.image (pre w C)).image (fun A => (A ∩ cls C r h).card)).card ≤
      (cls C r h).card + 1 := by
    apply UBound.cut_packing
    intro A hA B hB
    obtain ⟨i,ii,rfl⟩ := mem_image.mp hA
    obtain ⟨j,jj,rfl⟩ := mem_image.mp hB
    exact miss i ii j jj h (mem_range.mp hh)
  have total : ∑ h ∈ range d, (cls C r h).card = C.card :=
    (sum_card_fiberwise_eq_card_filter C (range d) r).trans
      (congrArg Finset.card (filter_true_of_mem val))
  have h := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,total,sum_const,Nat.nsmul_eq_mul,mul_one,card_range] at h
  omega

private lemma match_slot {R : Finset ℕ} {u i : ℕ} (hi : i ∈ slots R u) :
    i / 2 ∈ R ∧ (i = 2 * (i / 2) ∨ i = 2*u+1) := by
  rcases mem_union.mp hi with h|h
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [show 2*j / 2 = j by omega]
    exact ⟨hj,Or.inl rfl⟩
  by_cases hu : u ∈ R
  · rw [if_pos hu,mem_singleton] at h
    subst i
    rw [show (2*u+1) / 2 = u by omega]
    exact ⟨hu,Or.inr rfl⟩
  simp [hu] at h

private lemma match_hall (hd : 2 ≤ d) (a w : Word n) (C : Pool n) (r : Fin n → ℕ)
    (hr : ranked a w C d r)  (R : Finset ℕ)
    (valid : ∀ i ∈ R, i ≤ C.card) (rc : R.card ≤ C.card) (u : ℕ)
    (N : ℕ → Finset ℕ)
    (nbr : ∀ i j, j ∈ N i ↔ j ≤ C.card ∧ ∃ h < d, edge a w C r (i/2) j h)
    (K : Finset ℕ) (ks : K ⊆ slots R u) : K.card ≤ (K.biUnion N).card := by
  rcases K.eq_empty_or_nonempty with rfl | hk
  · simp
  let I := K.image (fun i => i / 2)
  let J := range (C.card + 1) \ K.biUnion N
  have ir : I ⊆ R := by
    intro i hi
    obtain ⟨k,hk',rfl⟩ := mem_image.mp hi
    exact (match_slot (ks hk')).1
  have lim : K.card ≤ I.card + 1 := by
    have sub : K ⊆ insert (2*u+1) (I.image (fun i => 2*i)) := by
      intro k h
      rcases (match_slot (ks h)).2 with e|e
      · exact mem_insert_of_mem (mem_image.mpr ⟨k/2,mem_image_of_mem _ h,e.symm⟩)
      · exact mem_insert.mpr (Or.inl e)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
  by_cases hj : J.Nonempty
  swap
  · have sub : range (C.card+1) ⊆ K.biUnion N := by
      intro x hx
      by_contra he
      exact hj ⟨x,mem_sdiff.mpr ⟨hx,he⟩⟩
    have le := card_le_card sub
    rw [card_range] at le
    have ri := (card_le_card ir).trans rc
    omega
  have lj (j : ℕ) (jj : j ∈ J) : j ≤ C.card :=
    Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp jj).1)
  have miss : ∀ i ∈ I, ∀ j ∈ J, ∀ c < d, ¬ edge a w C r i j c := by
    intro i ii j jj c hc e
    obtain ⟨k,hk',rfl⟩ := mem_image.mp ii
    exact (mem_sdiff.mp jj).2 (mem_biUnion.mpr
      ⟨k,hk',(nbr k j).mpr ⟨lj j jj,c,hc,e⟩⟩)
  have pack := match_pack a w C r hr I J (hk.image _) hj
    (fun i ii => valid i (ir ii)) lj miss
  have rem : C.card + 1 - (K.biUnion N).card ≤ J.card := by
    simpa only [J,card_range] using le_card_sdiff (K.biUnion N) (range (C.card+1))
  omega

private lemma match_choose (K : Finset ℕ) (N : ℕ → Finset ℕ)
    (hall : ∀ I ⊆ K, I.card ≤ (I.biUnion N).card) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑K ∧ ∀ i ∈ K, f i ∈ N i := by
  have h (I : Finset ↥K) : I.card ≤ (I.biUnion fun i => N i.val).card := by
    have sub : I.image Subtype.val ⊆ K := image_subset_iff.mpr fun i _ => i.property
    have le := hall _ sub
    rw [card_image_of_injective _ Subtype.val_injective,image_biUnion] at le
    exact le
  obtain ⟨p,inj,sel⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥K => N i.val)).mp h
  let f (i : ℕ) := if hi : i ∈ K then p ⟨i,hi⟩ else 0
  have fp (i : ℕ) (hi : i ∈ K) : f i = p ⟨i,hi⟩ := dif_pos hi
  refine ⟨f,?_,fun i hi => by rw [fp i hi]; exact sel ⟨i,hi⟩⟩
  intro i hi j hj eq
  rw [fp i hi,fp j hj] at eq
  exact congrArg Subtype.val (inj eq)

end UPeel
open UPeel

theorem ulam_peel_matching {n d : ℕ} (hd : 2 ≤ d) (a w : Word n) (C : Pool n)
    (r : Fin n → ℕ) (hr : UPeel.ranked a w C d r)
    (R : Finset ℕ) (valid : ∀ i ∈ R, i ≤ C.card) (rc : R.card ≤ C.card)
    (u : ℕ) : ∃ f c : ℕ → ℕ, Set.InjOn f ↑(UPeel.slots R u) ∧
      (∀ i ∈ UPeel.slots R u, f i ≤ C.card ∧ c i < d ∧ UPeel.edge a w C r (i/2) (f i) (c i)) ∧
      ∀ i ∈ UPeel.slots R u, ∀ j ∈ UPeel.slots R u, i < j → c i = c j → f j < f i := by
  classical
  let N (i : ℕ) := (range (C.card + 1)).filter fun j => ∃ h < d, edge a w C r (i/2) j h
  have nbr (i j : ℕ) : j ∈ N i ↔ j ≤ C.card ∧ ∃ h < d, edge a w C r (i/2) j h := by
    simp only [N,mem_filter,mem_range,Nat.lt_succ_iff]
  obtain ⟨f,inj,sel⟩ := match_choose (slots R u) N (match_hall hd a w C r hr R valid rc u N nbr)
  let P (i j h : ℕ) := j ≤ C.card ∧ h < d ∧ edge a w C r (i/2) j h
  have col (i : ℕ) : ∃ h, i ∈ slots R u → P i (f i) h := by
    by_cases hi : i ∈ slots R u
    · obtain ⟨le,h,lt,e⟩ := (nbr i (f i)).mp (sel i hi)
      exact ⟨h,fun _ => ⟨le,lt,e⟩⟩
    exact ⟨0,fun hh => (hi hh).elim⟩
  choose c hc using col
  have swap : ∀ i ∈ slots R u, ∀ j ∈ slots R u, i < j →
      ∀ x y h : ℕ, x < y → P i x h → P j y h → P i y h ∧ P j x h := by
    intro i _ j _ ij x y h xy ix jy
    have src : (pre a C (i/2) ∩ cls C r h).card ≤ (pre a C (j/2) ∩ cls C r h).card :=
      card_le_card (inter_subset_inter_right (match_pre_mono a C (show i/2 ≤ j/2 by omega)))
    have tgt : (pre w C x ∩ cls C r h).card ≤ (pre w C y ∩ cls C r h).card :=
      card_le_card (inter_subset_inter_right (match_pre_mono w C xy.le))
    obtain ⟨xc,hd',e⟩ := ix
    obtain ⟨yc,_,e'⟩ := jy
    refine ⟨⟨yc,hd',?_⟩,⟨xc,hd',?_⟩⟩ <;> unfold edge at e e' ⊢ <;> omega
  obtain ⟨p,pi,pok,dec⟩ := ulam_decreasing_choice (slots R u) P f c inj hc swap
  exact ⟨p,c,pi,pok,dec⟩
