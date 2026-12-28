import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionLargeStability
import AFTD.Kb.Tcs.AntiRamseyPartitionLowPalette
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.AntiRamseyPartitionStarStability

/-!
# anti_ramsey_partition_residual_layers

Topic: combinatorics   Node: ae9484267672

Provenance: helper lemma. For OP-4114, arXiv:2612.30376, Question 6.1. Uses the representative and collision ideas of Sections 2 and 4.1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Replace the two end segments by a matching on a cycle and use one balanced factorial inequality.

Suppose the ordinary layer and cut errors are at most ε, including the proportion of complementary pairs on the distinguished layer with neither side chosen. Some palette of size at most c(r−k) covers all but a 7ε fraction of the unchosen pairs in each rank, measured against the whole rank.
-/

namespace ARMix
open Finset
open scoped FinsetFamily
open scoped Classical
noncomputable section
variable {r c k : ℕ}

def miss (d : Data r c k) (S : SetR r) : Prop :=
  d.R (d.f S) ≠ S ∧ d.R (d.f S) ≠ Sᶜ

def exsets (d : Data r c k) (P : Finset (Fin c)) (j : ℕ) :=
  (powersetCard j (univ : SetR r)).filter (fun X => d.f X ∉ P ∧ miss d X)

lemma miss_flip (d : Data r c k) (X : SetR r) : miss d Xᶜ ↔ miss d X := by
  unfold miss
  rw [d.flip,compl_compl,and_comm]

lemma miss_of_low (d : Data r c k) (X : SetR r) (hX : X.card = r-k) (lo : d.low X) :
    miss d X := by
  have hi := d.size
  unfold Data.low at lo
  constructor
  · intro e
    rw [e,hX] at lo
    omega
  intro e
  rw [e,card_compl,Fintype.card_fin,hX] at lo
  omega

lemma mk_miss_setup (d : Data r c k) (U : SetR r) (hu : U.card = 2*k) (D : ℕ)
    (hm : ((powersetCard (r-k) U).filter (fun X => miss d X)).card ≤ 2*r^2*D) :
    ∃ s : Setup d, s.ε*((r-1).choose (r-k) : ℚ) ≤ 2*(r:ℚ)^2*D ∧
      layer s.U (r-k) (fun X => ind (miss d X)) ≤ s.ε := by
  have h := d.size
  have hk := d.lower
  let m := r-k
  let B := (r-1).choose m
  let M := powersetCard m U
  let G := M.filter (fun X => d.low X)
  let W := M.filter (miss d)
  have gw : G.card ≤ W.card := by
    apply card_le_card
    intro X hX
    obtain ⟨mem,lo⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem,miss_of_low d X (mem_powersetCard.mp mem).2 lo⟩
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
  have aux (j n : ℕ) (le : j ≤ W.card) (den : B ≤ n) : (j:ℚ)/n ≤ ε := by
    have pn : 0 < n := pos.trans_le den
    rw [div_le_iff₀ (by positivity : (0:ℚ)<n)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (show (B:ℚ) ≤ n by exact_mod_cast den) eb)
    rw [eq]
    exact_mod_cast le.trans hm
  have left : layer U (U.card-m) (fun T => ind (d.low (T ∪ Uᶜ))) ≤ ε := by
    unfold layer ind
    rw [sum_boole]
    exact aux _ _ (fg.trans gw) (one.trans two.ge)
  have right : layer U m (fun T => ind (d.low T)) ≤ ε := by
    unfold layer ind
    rw [sum_boole]
    exact aux _ _ gw one
  have extra : layer U m (fun X => ind (miss d X)) ≤ ε := by
    unfold layer ind
    rw [sum_boole]
    exact aux _ _ le_rfl one
  exact ⟨⟨U,hu,ε,eb,left,right⟩,eq.le,extra⟩

lemma miss_setup_exists (d : Data r c k) (H : Finset (SetR r))
    (hint : (H : Set (SetR r)).Intersecting)
    (hs : (H : Set (SetR r)).Sized k) (rank : ∀ X ∈ H, ¬miss d X)
    (hb : H.card ≤ (r-1).choose (r-k)) :
    ∃ s : Setup d, s.ε*((r-1).choose (r-k) : ℚ) ≤
      2*(r:ℚ)^2*((r-1).choose (r-k) - H.card : ℕ) ∧
      layer s.U (r-k) (fun X => ind (miss d X)) ≤ s.ε := by
  have hi := d.size
  have hk := d.lower
  let B := (r-1).choose (r-k)
  let D := B-H.card
  have sum : H.card + D = B := Nat.add_sub_of_le hb
  have cent := choose_center hi hk
  by_cases ev : r = 2*k
  · let U := (univ : SetR r)
    have hu : U.card = 2*k := by simp [U,ev]
    refine mk_miss_setup d U hu D ?_
    let M := powersetCard (r-k) U
    have sub : H ∪ Hᶜˢ ⊆ M.filter (fun S => ¬ miss d S) := by
      intro X hx
      refine mem_filter.mpr ?_
      rcases mem_union.mp hx with a|a
      · exact ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [hs a];omega⟩,rank _ a⟩
      have mem := mem_compls.mp a
      have h := hs mem
      rw [card_compl,Fintype.card_fin] at h
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,?_⟩
      simpa only [miss_flip] using rank _ mem
    have low := card_le_card sub
    have hh : Disjoint H Hᶜˢ := disjoint_left.mpr fun X a b =>
      hint a (mem_compls.mp b) disjoint_compl_right
    rw [card_union_of_disjoint hh,card_compls] at low
    have tot : (M.filter (miss d)).card + (M.filter (fun S => ¬ miss d S)).card = M.card := card_filter_add_card_filter_not (miss d)
    have cm : M.card = 2*B := by
      rw [show M = powersetCard _ U from rfl,card_powersetCard,hu,cent,if_pos ev]
    have big : 2*D ≤ 2*r^2*D := Nat.mul_le_mul_right _ (by nlinarith)
    change (M.filter (miss d)).card ≤ _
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
  refine mk_miss_setup d U hu D ?_
  let M := powersetCard (r-k) U
  have le : (H.filter (fun S => v ∈ S)).card ≤ (M.filter (fun S => ¬miss d S)).card := by
    refine card_le_card_of_injOn (fun X => Xᶜ) ?_ (fun _ _ _ _ h => compl_injective h)
    intro X e
    obtain ⟨he,vm⟩ := mem_filter.mp e
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by rw [card_compl,Fintype.card_fin,hs he]⟩,?_⟩
    · intro a ha
      exact mem_erase.mpr ⟨fun i => mem_compl.mp ha (i.symm ▸ vm),mem_univ _⟩
    simpa only [miss_flip] using rank _ he
  have split := card_filter_add_card_filter_not (s := H) (fun S => v ∈ S)
  have tot : (M.filter (miss d)).card + (M.filter (fun S => ¬ miss d S)).card = M.card := card_filter_add_card_filter_not (miss d)
  have cm : M.card = B := by unfold M;rw [card_powersetCard,hu,cent,if_neg ev,one_mul]
  have big : (r*k+1)*D ≤ 2*r^2*D := Nat.mul_le_mul_right _ (by nlinarith)
  rw [Nat.add_mul,one_mul] at big
  change (H.filter (fun S => v ∉ S)).card ≤ r*k*D at hv
  change (M.filter (miss d)).card ≤ _
  omega
end
end ARMix

open Finset ARMix in
theorem anti_ramsey_partition_missing {r c k : ℕ} (d : ARMix.Data r c k) :
    let B := (r-1).choose (r-k)
    let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
    T ≤ B ∧ ∃ s : Setup d, s.ε*(B:ℚ) ≤ 2*(r:ℚ)^2*((B-T : ℕ) : ℚ) ∧
      layer s.U (r-k) (fun X => ind (miss d X)) ≤ s.ε := by
  classical
  have sp := d.size
  have hk := d.lower
  let J := (univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)
  let H := J.image d.R
  have uniform : (H : Set (SetR r)).Sized k := by
    intro X hX
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    exact (mem_filter.mp hi).2
  have hint : (H : Set (SetR r)).Intersecting := by
    intro S hS X hX dis
    obtain ⟨i,a,rfl⟩ := mem_image.mp hS
    obtain ⟨j,b,rfl⟩ := mem_image.mp hX
    by_cases e : i = j
    · subst j
      obtain ⟨x,hx⟩ := (d.rank i).1
      exact disjoint_left.mp dis hx hx
    have hi := (mem_filter.mp a).2
    have hj := (mem_filter.mp b).2
    exact (d.big i j e (by omega) (by omega)).2 dis
  have kept : ∀ X ∈ H, ¬ miss d X := by
    intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    exact fun h => h.1 (congrArg d.R (d.rank i).2.2)
  have bound : H.card ≤ (r-1).choose (r-k) := by
    rw [Nat.choose_symm_of_eq_add (show r-1 = r-k+(k-1) by omega)]
    exact erdos_ko_rado hint uniform (by omega)
  have sol := miss_setup_exists d H hint uniform kept bound
  have hj : H.card = J.card := card_image_of_injective _ d.injective
  rw [hj] at bound sol
  exact ⟨bound,sol⟩

namespace ARExc
open Finset ARMix

variable {r c k : ℕ} {d : Data r c k} {P : Finset (Fin c)}

lemma force {K X : SetR r} (hr : r = 2*k+1) (hk : K.card = k) (hx : X.card = 1)
    (dj : Disjoint K X) (bad : d.f K ∉ P) (good : d.f X ∈ P)
    (rep : d.R (d.f (K ∪ X)) = (K ∪ X)ᶜ) :
    d.R (d.f K) = (K ∪ X)ᶜ := by
  have lo := d.lower
  have sz := card_union_of_disjoint dj
  have pos : X.Nonempty := card_pos.mp (by omega)
  have tri := d.tri K X (card_pos.mp (by omega)) pos dj (ARMix.ne_top (by omega))
  rcases tri with e|e|e
  · exact (bad (e.symm ▸ good)).elim
  · rw [← e]
    exact rep
  have h := d.lo X pos (ARMix.ne_top (by omega))
  rw [← e,rep,card_compl,Fintype.card_fin] at h
  omega

lemma four {p a b u v : Prop} (h : ¬a → ¬b → ¬u → ¬v → ¬p) :
    ind p ≤ ind a + ind b + ind u + ind v := by
  unfold ind
  split_ifs <;> norm_num
  all_goals tauto

lemma pointwise (d : Data r c k) (P : Finset (Fin c)) {K X Y : SetR r}
    (hr : r = 2*k+1) (hk : K.card = k) (hx : X.card = 1) (hy : Y.card = 1)
    (dx : Disjoint K X) (dy : Disjoint (K ∪ X) Y) :
    ind (d.f K ∉ P) ≤ ind (d.f X ∉ P) + ind (d.f Y ∉ P) +
      ind (d.R (d.f (K ∪ X)) ≠ (K ∪ X)ᶜ) + ind (d.R (d.f (K ∪ Y)) ≠ (K ∪ Y)ᶜ) := by
  apply four
  intro a b u v bad
  have ex := force hr hk hx dx bad (not_not.mp a) (not_not.mp u)
  have ey := force hr hk hy (disjoint_union_left.mp dy).1 bad (not_not.mp b) (not_not.mp v)
  have eq : K ∪ X = K ∪ Y := compl_injective (ex.symm.trans ey)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by omega)
  exact disjoint_left.mp dy (by rw [eq]; exact mem_union_right _ hy) hy

end ARExc

open Finset ARMix in
theorem anti_ramsey_partition_odd_exceptions {r c k : ℕ} {d : Data r c k}
    (s : Setup d) (hr : r = 2*k+1) (P : Finset (Fin c))
    (hp : layer s.U 1 (fun X => ind (d.f X ∉ P)) ≤ 2*s.ε)
    (hm : layer s.U (k+1) (fun X => ind (d.R (d.f X) ≠ Xᶜ)) ≤ s.ε) :
    layer s.U k (fun X => ind (d.f X ∉ P)) ≤ 6*s.ε

:= by
  have lo := d.lower
  have su := s.size
  obtain ⟨K,X,Y,sub,hk,hx,hy,dx,dy⟩ := take3 s.U k 1 1 (by omega)
  obtain ⟨kx,ys⟩ := union_subset_iff.mp sub
  obtain ⟨ks,xs⟩ := union_subset_iff.mp kx
  have ky := union_subset ks ys
  have cx : (K ∪ X).card = k+1 := by rw [card_union_of_disjoint dx,hk,hx]
  have cy : (K ∪ Y).card = k+1 := by
    rw [card_union_of_disjoint (disjoint_union_left.mp dy).1,hk,hy]
  let F := fun A : SetR r => ind (d.f A ∉ P)
  let G := fun A : SetR r => ind (d.R (d.f A) ≠ Aᶜ)
  have h : avg s.U (fun σ => F (K.image σ)) ≤
      avg s.U (fun σ => F (X.image σ) + F (Y.image σ) +
        G ((K ∪ X).image σ) + G ((K ∪ Y).image σ)) := by
    apply avg_le
    intro σ _
    have sep := (disjoint_image σ.injective).mpr dy
    rw [image_union] at sep
    rw [image_union,image_union]
    exact ARExc.pointwise d P hr ((card_image_of_injective _ σ.injective).trans hk)
      ((card_image_of_injective _ σ.injective).trans hx)
      ((card_image_of_injective _ σ.injective).trans hy)
      ((disjoint_image σ.injective).mpr dx) sep
  rw [avg_add,avg_add,avg_add,uniform ks F,uniform xs F,uniform ys F,uniform kx G,
    uniform ky G,hk,hx,hy,cx,cy] at h
  change layer s.U 1 F ≤ 2*s.ε at hp
  change layer s.U (k+1) G ≤ s.ε at hm
  change layer s.U k F ≤ 6*s.ε
  linarith only [h,hp,hm]

namespace ARExc

open Finset ARMix
open scoped Classical
noncomputable section

variable {r c k : ℕ} {d : Data r c k}

lemma weaker {U : SetR r} {a : ℕ} {F G : SetR r → Prop} {z : ℚ}
    (hg : layer U a (fun X => ind (G X)) ≤ z)
    (sub : ∀ X ∈ powersetCard a U, F X → G X) :
    layer U a (fun X => ind (F X)) ≤ z := by
  refine le_trans ?_ hg
  unfold layer
  refine div_le_div_of_nonneg_right (sum_le_sum fun X hx => ?_) (by positivity)
  have e := sub X hx
  unfold ind
  split_ifs <;> norm_num
  all_goals tauto

lemma scaled (U : SetR r) (a j : ℕ) (F : SetR r → Prop) [DecidablePred F]
    (ha : a ≤ U.card) (hj : U.card.choose a ≤ r.choose j) (z : ℚ) (hz : 0 ≤ z)
    (h : layer U a (fun X => ind (F X)) ≤ z) :
    (((powersetCard a U).filter F).card : ℚ) ≤ z * r.choose j :=
  (number_on_layer U a F ha z h).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hz)

lemma cover_count (E A B : Finset (SetR r)) (g : SetR r → SetR r)
    (h : E ⊆ A ∪ B.image g) : (E.card : ℚ) ≤ (A.card : ℚ) + B.card := by
  have e : E.card ≤ A.card + B.card := (card_le_card h).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  exact_mod_cast e

variable (s : Setup d) (P : Finset (Fin c))

lemma ordinary
    (hp : ∀ a : ℕ, 0 < a → a < k →
      ∃ p ∈ P, layer s.U a (fun X => ind (d.f X ≠ p)) ≤ 2*s.ε)
    (j : ℕ) (hj : 0 < j) (hj' : j < k) :
    layer s.U j (fun X => ind (d.f X ∉ P)) ≤ 2*s.ε := by
  obtain ⟨p,pm,bound⟩ := hp j hj hj'
  exact weaker bound fun X _ bad eq => bad (eq.symm ▸ pm)

lemma below_middle
    (hp : ∀ a : ℕ, 0 < a → a < k →
      ∃ p ∈ P, layer s.U a (fun X => ind (d.f X ≠ p)) ≤ 2*s.ε)
    (j : ℕ) (hj : 0 < j) (hj' : j < k) :
    ((exsets d P j).card : ℚ) ≤ 7*s.ε*r.choose j := by
  have hr := d.size
  have hu := s.size
  have hv := vcard s
  have ep := s.rate
  let a := j - (s.Uᶜ).card
  have ej : a + (s.Uᶜ).card = j := by unfold a; omega
  let A := (powersetCard j s.U).filter (fun X => d.f X ∉ P)
  let B := (powersetCard a s.U).filter (fun X => d.f (X ∪ s.Uᶜ) ∉ P)
  have hA : (A.card : ℚ) ≤ 2*s.ε*r.choose j :=
    scaled s.U j j (fun X => d.f X ∉ P) (by omega)
      (Nat.choose_le_choose j (by omega : s.U.card ≤ r)) (2*s.ε) (by positivity) (ordinary s P hp j hj hj')
  have mono : s.U.card.choose a ≤ r.choose j := by
    apply le_trans (Nat.choose_le_choose a (by omega : s.U.card ≤ r))
    by_cases e : a = j
    · rw [e]
    have t := Nat.choose_le_succ_of_lt_half_left (show a < r/2 by omega)
    rwa [show a+1 = j by omega] at t
  have hB : (B.card : ℚ) ≤ 3*s.ε*r.choose j :=
    scaled s.U a j (fun X => d.f (X ∪ s.Uᶜ) ∉ P) (by omega) mono (3*s.ε) (by positivity)
      (modal_loss s P hp a (by omega) (by omega) (by omega))
  have sub : exsets d P j ⊆ A ∪ B.image (fun X => X ∪ s.Uᶜ) := by
    intro S hs
    obtain ⟨hs,bad,_⟩ := mem_filter.mp hs
    have sz := (mem_powersetCard.mp hs).2
    rcases decomp s S with eq|eq
    · rw [union_empty] at eq
      have su : S ⊆ s.U := by rw [eq]; exact inter_subset_right
      exact mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨su,sz⟩,bad⟩)
    have dj : Disjoint (S ∩ s.U) s.Uᶜ := disjoint_of_subset_left inter_subset_right
      disjoint_compl_right
    have t := card_union_of_disjoint dj
    rw [← eq,sz] at t
    apply mem_union_right
    refine mem_image.mpr ⟨S ∩ s.U,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩,?_⟩,eq.symm⟩
    rw [← eq]
    exact bad
  refine (cover_count _ _ _ _ sub).trans ?_
  have nn : 0 ≤ s.ε * (r.choose j : ℚ) := by positivity
  linarith only [hA,hB,nn]

lemma odd_ordinary
    (hr : r = 2*k+1)
    (hp : layer s.U 1 (fun X => ind (d.f X ∉ P)) ≤ 2*s.ε)
    (hm : layer s.U (r-k) (fun X => ind (miss d X)) ≤ s.ε) :
    layer s.U k (fun X => ind (d.f X ∉ P)) ≤ 6*s.ε := by
  rw [show r-k = k+1 by omega] at hm
  apply anti_ramsey_partition_odd_exceptions s hr P hp
  refine weaker hm ?_
  intro X hx e
  refine ⟨?_,e⟩
  intro eq
  have sz := (mem_powersetCard.mp hx).2
  have low := (d.rank (d.f X)).2.1
  rw [eq,sz] at low
  omega

lemma middle
    (hp : layer s.U 1 (fun X => ind (d.f X ∉ P)) ≤ 2*s.ε)
    (hm : layer s.U (r-k) (fun X => ind (miss d X)) ≤ s.ε) :
    ((exsets d P k).card : ℚ) ≤ 7*s.ε*r.choose k := by
  have hr := d.size
  have hk := d.lower
  have hu := s.size
  have hv := vcard s
  have ep := s.rate
  let A := (powersetCard k s.U).filter (fun X => r = 2*k+1 ∧ d.f X ∉ P)
  let B := (powersetCard (r-k) s.U).filter (miss d)
  have hA : (A.card : ℚ) ≤ 6*s.ε*r.choose k := by
    by_cases odd : r = 2*k+1
    · refine scaled s.U k k (fun X => r = 2*k+1 ∧ d.f X ∉ P) (by omega)
        (Nat.choose_le_choose k (by omega : s.U.card ≤ r)) (6*s.ε) (by positivity) ?_
      exact weaker (odd_ordinary s P odd hp hm) fun _ _ h => h.2
    have hz : A = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => odd (mem_filter.mp h).2.1
    rw [hz,card_empty,Nat.cast_zero]
    positivity
  have mono : s.U.card.choose (r-k) ≤ r.choose k :=
    (Nat.choose_le_choose (r-k) (by omega : s.U.card ≤ r)).trans
      (Nat.choose_symm (by omega : k ≤ r)).le
  have hB : (B.card : ℚ) ≤ s.ε*r.choose k :=
    scaled s.U (r-k) k (miss d) (by omega) mono s.ε ep hm
  have sub : exsets d P k ⊆ A ∪ B.image (fun X => Xᶜ) := by
    intro S hs
    obtain ⟨hs,bad,missing⟩ := mem_filter.mp hs
    have sz := (mem_powersetCard.mp hs).2
    by_cases h : r = 2*k+1 ∧ S ⊆ s.U
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨h.2,sz⟩,h.1,bad⟩)
    have su : Sᶜ ⊆ s.U := by
      intro x hx
      by_contra hn
      have x0 : x ∈ s.Uᶜ := mem_compl.mpr hn
      have vp := card_pos.mpr (show s.Uᶜ.Nonempty from ⟨x,x0⟩)
      apply h
      refine ⟨by omega,?_⟩
      intro y hy
      by_contra ha
      have xy : x = y := card_le_one_iff.mp (by omega : (s.Uᶜ).card ≤ 1)
        x0 (mem_compl.mpr ha)
      exact mem_compl.mp hx (xy.symm ▸ hy)
    apply mem_union_right
    refine mem_image.mpr ⟨Sᶜ,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨su,by rw [card_compl,Fintype.card_fin,sz]⟩,?_⟩,compl_compl S⟩
    unfold miss
    rw [d.flip,compl_compl]
    exact ⟨missing.2,missing.1⟩
  refine (cover_count _ _ _ _ sub).trans ?_
  linarith only [hA,hB]

end
end ARExc

open Finset ARMix in
theorem anti_ramsey_partition_residual_layers {r c k : ℕ} {d : Data r c k}
    (s : Setup d) (hm : layer s.U (r-k) (fun X => ind (miss d X)) ≤ s.ε) :
    ∃ P : Finset (Fin c), P.card ≤ rainbow_zero_sum_free_number (r-k) ∧
      ∀ j : ℕ, 0 < j → j ≤ k → ((exsets d P j).card : ℚ) ≤ 7*s.ε*r.choose j := by
  classical
  by_cases q : 7*s.ε < 1
  · obtain ⟨P,sz,hp⟩ := modal_palette s q
    refine ⟨P,sz,?_⟩
    intro j hj hj'
    rcases hj'.eq_or_lt with eq|lt
    · subst j
      have hk := d.lower
      exact ARExc.middle s P (ARExc.ordinary s P hp 1 (by omega) (by omega)) hm
    exact ARExc.below_middle s P hp j hj lt
  refine ⟨∅,by simp,?_⟩
  intro j _ _
  have bound : (exsets d ∅ j).card ≤ r.choose j := by
    have h : exsets d ∅ j ⊆ powersetCard j (univ : SetR r) := filter_subset _ _
    simpa only [card_powersetCard,card_univ,Fintype.card_fin] using card_le_card h
  calc
    _ ≤ (r.choose j : ℚ) := by exact_mod_cast bound
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_of_not_gt q)
