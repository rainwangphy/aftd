import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionLowPalette
import AFTD.Kb.Tcs.AntiRamseyPartitionIntersectingGap
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionBinomialGap
import AFTD.Kb.Tcs.AntiRamseyPartitionStarStability
import AFTD.Kb.Tcs.IsRainbowPartitionFree
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# anti_ramsey_partition_large_stability

Topic: combinatorics   Node: f5faa6989dd8

Provenance: original. Related work: AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates. Theorem 1 of the December preprint gives a deficit coefficient 1/(16k). Here the coefficient is (m−k+2)/(m+2) for r ≥ 840.

Let r ≥ 840, k = floor(r/2), m = r−k and B = binom(r−1,m). In a surjective rainbow-partition-free colouring with Q colours of which T first occur at size k, Q ≤ B+c(m)−(m−k+2)(B−T)/(m+2), with c the cyclic zero-sum parameter.
-/

namespace ARMix
open Finset
open scoped FinsetFamily
open scoped Classical
noncomputable section
variable {r c k : ℕ}

lemma choose_center (hr : 2*k ≤ r ∧ r ≤ 2*k+1) (hk : 5 ≤ k) :
    (2*k).choose (r-k) = (if r = 2*k then 2 else 1) * (r-1).choose (r-k) := by
  split
  next e =>
    rw [e,show 2*k-k=k by omega]
    have h := Nat.choose_mul_succ_eq (2*k-1) k
    rw [Nat.sub_add_cancel (show 1 ≤ 2*k by omega),show 2*k-k=k by omega] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by nlinarith only [h])
  next e => rw [show r-1=2*k by omega,one_mul]

lemma mk_setup (d : Data r c k) (U : SetR r) (hu : U.card = 2*k) (D : ℕ)
    (hm : ((powersetCard (r-k) U).filter (fun X => d.low X)).card ≤ 2*r^2*D) :
    ∃ s : Setup d, s.ε*((r-1).choose (r-k) : ℚ) ≤ 2*(r:ℚ)^2*D := by
  have h := d.size
  have hk := d.lower
  let m := r-k
  let B := (r-1).choose m
  let M := powersetCard m U
  let G := M.filter (fun X => d.low X)
  let L := powersetCard (U.card-m) U
  let F := L.filter (fun X => d.low (X ∪ Uᶜ))
  have col (X : SetR r) : d.low (U \ X) ↔ d.low (X ∪ Uᶜ) := by
    have e : U \ X = (X ∪ Uᶜ)ᶜ := by ext; simp [and_comm]
    unfold Data.low
    rw [e,d.flip]
  have fg : F.card ≤ G.card := by
    apply card_le_card_of_injOn (fun X => U \ X)
    · intro X hx
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      obtain ⟨xs,xc⟩ := mem_powersetCard.mp hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,
        by rw [card_sdiff_of_subset xs,xc];unfold m;omega⟩,(col _).mpr e⟩
    intro X hx Y hy e
    have xs := (mem_powersetCard.mp (mem_filter.mp hx).1).1
    have ys := (mem_powersetCard.mp (mem_filter.mp hy).1).1
    change U \ X = U \ Y at e
    have eq := congrArg (fun Z : SetR r => U \ Z) e
    simpa only [Finset.sdiff_sdiff_eq_self xs,Finset.sdiff_sdiff_eq_self ys] using eq
  have one : B ≤ U.card.choose m := by
    rw [hu]; exact Nat.choose_le_choose _ (by omega)
  have two : U.card.choose (U.card-m) = U.card.choose m :=
    Nat.choose_symm_of_eq_add (by unfold m; omega)
  have pos : 0 < B := Nat.choose_pos (by unfold m;omega)
  let ε := (2*(r:ℚ)^2*D)/B
  have eb : 0 ≤ ε := by unfold ε;positivity
  have eq : ε * (B:ℚ) = 2*(r:ℚ)^2*D := div_mul_cancel₀ _ (by positivity)
  have aux (j n : ℕ) (le : j ≤ G.card) (den : B ≤ n) : (j:ℚ)/n ≤ ε := by
    have pn : 0 < n := pos.trans_le den
    rw [div_le_iff₀ (by positivity : (0:ℚ)<n)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (show (B:ℚ) ≤ n by exact_mod_cast den) eb)
    rw [eq]
    exact_mod_cast le.trans hm
  refine ⟨⟨U,hu,ε,eb,?_,?_⟩,eq.le⟩
  · unfold layer ind
    rw [sum_boole]
    exact aux _ _ fg (two.symm ▸ one)
  unfold layer ind
  rw [sum_boole]
  exact aux _ _ le_rfl one

lemma setup_exists (d : Data r c k) (H : Finset (SetR r))
    (hint : (H : Set (SetR r)).Intersecting)
    (hs : (H : Set (SetR r)).Sized k) (rank : ∀ X ∈ H, ¬d.low X)
    (hb : H.card ≤ (r-1).choose (r-k)) :
    ∃ s : Setup d, s.ε*((r-1).choose (r-k) : ℚ) ≤
      2*(r:ℚ)^2*((r-1).choose (r-k) - H.card : ℕ) := by
  have hi := d.size
  have hk := d.lower
  let B := (r-1).choose (r-k)
  let D := B-H.card
  have sum : H.card + D = B := Nat.add_sub_of_le hb
  have cent := choose_center hi hk
  by_cases ev : r = 2*k
  · let U := (univ : SetR r)
    have hu : U.card = 2*k := by simp [U,ev]
    refine mk_setup d U hu D ?_
    let M := powersetCard (r-k) U
    have sub : H ∪ Hᶜˢ ⊆ M.filter (fun S => ¬ d.low S) := by
      intro X hx
      refine mem_filter.mpr ?_
      rcases mem_union.mp hx with a|a
      · exact ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [hs a];omega⟩,rank _ a⟩
      have mem := mem_compls.mp a
      have h := hs mem
      rw [card_compl,Fintype.card_fin] at h
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,?_⟩
      simpa only [Data.low,d.flip] using rank _ mem
    have low := card_le_card sub
    have hh : Disjoint H Hᶜˢ := disjoint_left.mpr fun X a b =>
      hint a (mem_compls.mp b) disjoint_compl_right
    rw [card_union_of_disjoint hh,card_compls] at low
    have tot : (M.filter d.low).card + (M.filter (fun S => ¬ d.low S)).card = M.card := card_filter_add_card_filter_not d.low
    have cm : M.card = 2*B := by
      rw [show M = powersetCard _ U from rfl,card_powersetCard,hu,cent,if_pos ev]
    have big : 2*D ≤ 2*r^2*D := Nat.mul_le_mul_right _ (by nlinarith)
    change (M.filter d.low).card ≤ _
    omega
  have odd : r = 2*k+1 := by omega
  obtain ⟨v,hv⟩ := anti_ramsey_partition_star_stability odd (by omega) H hint hs
  have eq : (2*k).choose (k-1) = B := by
    unfold B
    rw [show r-1=2*k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [eq] at hv
  let U := (univ : SetR r).erase v
  have hu : U.card = 2*k := by simp [U,odd]
  refine mk_setup d U hu D ?_
  let M := powersetCard (r-k) U
  have le : (H.filter (fun S => v ∈ S)).card ≤ (M.filter (fun S => ¬d.low S)).card := by
    refine card_le_card_of_injOn (fun X => Xᶜ) ?_ (fun _ _ _ _ h => compl_injective h)
    intro X e
    obtain ⟨he,vm⟩ := mem_filter.mp e
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by rw [card_compl,Fintype.card_fin,hs he]⟩,?_⟩
    · intro a ha
      exact mem_erase.mpr ⟨fun i => mem_compl.mp ha (i.symm ▸ vm),mem_univ _⟩
    simpa only [Data.low,d.flip] using rank _ he
  have split := card_filter_add_card_filter_not (s := H) (fun S => v ∈ S)
  have tot : (M.filter d.low).card + (M.filter (fun S => ¬ d.low S)).card = M.card := card_filter_add_card_filter_not d.low
  have cm : M.card = B := by unfold M;rw [card_powersetCard,hu,cent,if_neg ev,one_mul]
  have big : (r*k+1)*D ≤ 2*r^2*D := Nat.mul_le_mul_right _ (by nlinarith)
  rw [Nat.add_mul,one_mul] at big
  change (H.filter (fun S => v ∉ S)).card ≤ r*k*D at hv
  change (M.filter d.low).card ≤ _
  omega
end
end ARMix

namespace ARMix
open Finset
open scoped Classical
noncomputable section
variable {r c k : ℕ}

/-- The average error in small ranks is charged only once. -/
lemma pay {E B Z N D : ℕ} (_hr : 0 < r) (pos : 0 < B) (hu : 100*r^5*N ≤ B)
    (ε : ℚ) (_ep : 0 ≤ ε) (h : ε * B ≤ 2*(r:ℚ)^2*D)
    (le : (E:ℚ) ≤ Z + 14*r*ε*N) :
    r^2*E ≤ r^2*Z + D := by
  have u : 28*(r:ℚ)^5*N ≤ B := by
    exact_mod_cast (Nat.mul_le_mul_right N (Nat.mul_le_mul_right (r^5)
      (show 28 ≤ 100 by decide))).trans hu
  have pp : (0:ℚ) < B := by exact_mod_cast pos
  have l : (r:ℚ)^2*E ≤ (r:ℚ)^2*Z+D := by
    apply le_of_mul_le_mul_right _ pp
    calc
      _ ≤ ((r:ℚ)^2 * (Z + 14*r*ε*N))*B := by gcongr
      _ = (r:ℚ)^2 * Z * B + (14*(r:ℚ)^3*N) * (ε*B) := by ring
      _ ≤ (r:ℚ)^2 * Z * B + (14*(r:ℚ)^3*N) * (2*(r:ℚ)^2*D) := by gcongr
      _ = (r:ℚ)^2 * Z * B + D * (28*(r:ℚ)^5*N) := by ring
      _ ≤ (r:ℚ)^2 * Z * B + D * B := by gcongr
      _ = _ := by ring
  exact_mod_cast l

lemma combine {E H B Z D m u : ℕ} (hr : 2 ≤ r) (hm : m+2 ≤ r) (h : 1 ≤ u)
    (hi : (m+1)*H + u*D ≤ (m+1)*B)
    (lo : r^2*E ≤ r^2*Z + D) :
    (m+2)*(E+H) + u*D ≤ (m+2)*(B+Z) := by
  have p : 0 < r^2*(m+1) := by positivity
  apply Nat.le_of_mul_le_mul_left _ p
  have z := Nat.mul_le_mul_left (r^2*(m+2)) hi
  have a := Nat.mul_le_mul_left ((m+1)*(m+2)) lo
  have co : (m+1)*(m+2) ≤ r^2*u :=
    (Nat.mul_le_mul (by omega : m+1 ≤ r) hm).trans
      (by rw [← sq]; exact Nat.le_mul_of_pos_right _ h)
  have b := Nat.mul_le_mul_right D co
  linarith only [z,a,b]

lemma Data.result (d : Data r c k) (hu : 100*r^5*r.choose (r/3) ≤ (r-1).choose (r-k)) :
    (r-k+2)*c + (r-2*k+2)*((r-1).choose (r-k) -
      ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card) ≤
      (r-k+2)*((r-1).choose (r-k)+rainbow_zero_sum_free_number (r-k)) := by
  have sp := d.size
  have hk := d.lower
  let L := (univ : Finset (Fin c)).filter (fun i => (d.R i).card ≤ r/3)
  let J := (univ : Finset (Fin c)).filter (fun i => ¬ (d.R i).card ≤ r/3)
  let H := J.image d.R
  let T := H.filter (fun S => S.card = k)
  let B := (r-1).choose (r-k)
  let D := B - T.card
  have hc : L.card + H.card = c := by
    have e : L.card + J.card = c := by
      unfold L J
      rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    unfold H
    rw [card_image_of_injective _ d.injective,e]
  have uniform : (T : Set (SetR r)).Sized k := fun _ a => (mem_filter.mp a).2
  have hint : (H : Set (SetR r)).Intersecting := by
    intro S hS X hX dis
    obtain ⟨i,a,rfl⟩ := mem_image.mp hS
    obtain ⟨j,b,rfl⟩ := mem_image.mp hX
    by_cases e : i = j
    · subst j
      obtain ⟨x,hx⟩ := (d.rank i).1
      exact disjoint_left.mp dis hx hx
    exact (d.big i j e (lt_of_not_ge (mem_filter.mp a).2)
      (lt_of_not_ge (mem_filter.mp b).2)).2 dis
  have anti : IsAntichain (· ⊆ ·) (H : Set (SetR r)) := by
    intro S hS X hX ne
    obtain ⟨i,a,rfl⟩ := mem_image.mp hS
    obtain ⟨j,b,rfl⟩ := mem_image.mp hX
    exact (d.big i j (fun e => ne (congrArg d.R e)) (lt_of_not_ge (mem_filter.mp a).2)
      (lt_of_not_ge (mem_filter.mp b).2)).1
  have top : ∀ S ∈ H, S.card ≤ k := by
    intro S h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    exact (d.rank i).2.1
  have si : (T : Set (SetR r)).Intersecting :=
    fun _ h _ a => hint (mem_filter.mp h).1 (mem_filter.mp a).1
  have tr : ∀ S ∈ T, ¬d.low S := by
    intro S h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    unfold Data.low
    rw [(d.rank i).2.2,b];exact lt_irrefl _
  have tb : T.card ≤ B := by
    unfold B
    rw [Nat.choose_symm_of_eq_add (show r-1 = r-k+(k-1) by omega)]
    exact erdos_ko_rado si uniform (by omega)
  have sc : ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card = T.card := by
    let K := (univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)
    have e : T = K.image d.R := by
      ext X
      constructor
      · intro h
        obtain ⟨a,b⟩ := mem_filter.mp h
        obtain ⟨i,_,rfl⟩ := mem_image.mp a
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
      intro h
      obtain ⟨i,a,rfl⟩ := mem_image.mp h
      have b := (mem_filter.mp a).2
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩,b⟩
    rw [e,card_image_of_injective _ d.injective]
  obtain ⟨s,se⟩ := setup_exists d T si uniform tr tb
  have cost := pay (r := r) (by omega) (Nat.choose_pos (show r-k ≤ r-1 by omega))
    hu _ s.rate se (anti_ramsey_partition_low_palette s)
  have big := anti_ramsey_partition_intersecting_gap (by omega : 2 ≤ k) (by omega) H hint anti top
  rw [sc]
  have res := combine (r := r) (by omega) (by omega) (by omega) big cost
  change (r-k+2)*(L.card+H.card) + (r-2*k+2)*D ≤ _ at res
  rw [hc] at res
  exact res
end
end ARMix

theorem anti_ramsey_partition_large_stability {r c : ℕ} (hr : 840 ≤ r)
    (f : {S : Finset (Fin r) // S.Nonempty ∧ S ≠ Finset.univ} → Fin c)
    (sur : Function.Surjective f) (hf : is_rainbow_partition_free (α := Fin r) f) :
    let k := r/2
    let m := (r+1)/2
    let B := (r-1).choose m
    let T := (Finset.univ : Finset (Fin c)).filter fun i =>
      ∀ S, f S = i → k ≤ S.val.card
    (m+2)*c + (r-2*k+2)*(B-T.card) ≤ (m+2)*(B+rainbow_zero_sum_free_number m) := by
  classical
  obtain ⟨g, extending, flip⟩ := ARRep.total (by omega) f hf
  choose R hR using ARRep.least_rep f sur g extending
  have aux :
      (∀ i, (R i).Nonempty ∧ (R i).card ≤ r / 2 ∧ g (R i) = i) ∧
      (∀ S : Finset (Fin r), S.Nonempty → S ≠ Finset.univ → (R (g S)).card ≤ S.card) ∧
      (∀ S, g Sᶜ = g S) ∧
      (∀ A B : Finset (Fin r), A.Nonempty → B.Nonempty → Disjoint A B →
        A ∪ B ≠ Finset.univ → g A = g B ∨ g (A ∪ B) = g A ∨ g (A ∪ B) = g B) := by
    refine ⟨?_, ?_, flip, ARRep.triple f hf g extending flip⟩
    · intro i
      obtain ⟨hv, hi, hm⟩ := hR i
      refine ⟨hv.1, ?_, hi⟩
      have bound := hm (R i)ᶜ (ARRep.good_compl _ hv) ((flip _).trans hi)
      have total := Finset.card_add_card_compl (R i)
      rw [Fintype.card_fin] at total
      omega
    · intro S hs hn
      exact (hR (g S)).2.2 S ⟨hs, hn⟩ rfl
  obtain ⟨hs,hmin,_,tri⟩ := aux
  let d : ARMix.Data r c (r/2) := ⟨g,R,hs,hmin,flip,tri,by omega,by omega⟩
  have ar := anti_ramsey_partition_binomial_gap r hr
  rw [show (r+1)/2 = r-r/2 by omega] at ar
  have ans := d.result ar
  dsimp only
  rw [show (r+1)/2 = r-r/2 by omega]
  have sub : ((Finset.univ : Finset (Fin c)).filter fun i => (d.R i).card = r/2) ⊆
      Finset.univ.filter (fun i => ∀ S, f S = i → r/2 ≤ S.val.card) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro S eq
    have low := d.lo S.val S.property.1 S.property.2
    have same : d.f S.val = i := (extending S.val S.property).trans eq
    rw [same,(Finset.mem_filter.mp hi).2] at low
    exact low
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.sub_le_sub_left (Finset.card_le_card sub) _)) _) ans
