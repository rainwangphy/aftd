import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPartitionJointLayers

/-!
# anti_ramsey_partition_layer_mode

Topic: combinatorics   Node: c5b3ef9f29a8

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates.

Given minimum representatives with complementary symmetry and the three-part rule on r=2k or 2k+1 points, k at least five, take a 2k-point subset U. Suppose at most an ε fraction of its (r−k)-sets and of their complements have colours of rank below k. For each 0<a<k some colour appears on all but at most a 2ε fraction of the a-sets in U.
-/

namespace ARMix
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ}
abbrev SetR (r : ℕ) := Finset (Fin r)
abbrev PermR (r : ℕ) := Equiv.Perm (Fin r)

def group (U : SetR r) := univ.filter fun σ : PermR r => U.image σ = U

def avg (U : SetR r) (g : PermR r → ℚ) : ℚ := (∑ σ ∈ group U, g σ) / (group U).card

def ind (P : Prop) : ℚ := if P then 1 else 0

def layer (U : SetR r) (a : ℕ) (t : SetR r → ℚ) : ℚ :=
  (∑ X ∈ powersetCard a U, t X) / (U.card.choose a : ℚ)

lemma keep {U : SetR r} {σ : PermR r} (hs : σ ∈ group U) : U.image σ = U :=
  (mem_filter.mp hs).2

lemma inv {U : SetR r} {σ : PermR r} (hs : σ ∈ group U) : σ.symm ∈ group U := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  calc
    _ = (U.image σ).image σ.symm := by rw [keep hs]
    _ = U := by simp [image_image]

lemma mul {U : SetR r} {σ τ : PermR r} (hs : σ ∈ group U) (ht : τ ∈ group U) :
    σ * τ ∈ group U := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change U.image (σ ∘ τ) = U
  rw [image_comp,keep ht,keep hs]

lemma stable {U X : SetR r} {σ : PermR r} (hs : σ ∈ group U) (hX : X ⊆ U) :
    X.image σ ⊆ U := (image_mono σ hX).trans (keep hs).subset

lemma preserve {U : SetR r} {σ : PermR r} (hs : σ ∈ group U)
    {a : ℕ} (F : SetR r → ℚ) :
    (∑ X ∈ powersetCard a U, F (X.image σ)) = ∑ X ∈ powersetCard a U, F X := by
  have one {τ : PermR r} (ht : τ ∈ group U) (X) (e : X ∈ powersetCard a U) :
      X.image τ ∈ powersetCard a U :=
    mem_powersetCard.mpr ⟨stable ht (mem_powersetCard.mp e).1,
      (card_image_of_injective _ τ.injective).trans (mem_powersetCard.mp e).2⟩
  refine sum_nbij (fun X => X.image σ) (one hs) (image_injective σ.injective).injOn ?_
    (fun _ _ => rfl)
  intro X h
  exact ⟨_,one (inv hs) X h,by simp [image_image]⟩

lemma transport {U X Y : SetR r} (h : X ⊆ U) (g : Y ⊆ U) (e : X.card = Y.card)
    (F : SetR r → ℚ) :
    avg U (fun σ => F (X.image σ)) = avg U (fun σ => F (Y.image σ)) := by
  obtain ⟨τ,ht,hu⟩ := RainbowLayer.move_pair (disjoint_sdiff_self_right (x := Y) (y := U))
    (disjoint_sdiff_self_right (x := X) (y := U)) e.symm
    (by rw [card_sdiff_of_subset h,card_sdiff_of_subset g,e])
  have t : τ ∈ group U := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    calc
      _ = (Y ∪ (U \ Y)).image τ := by rw [union_sdiff_of_subset g]
      _ = U := by rw [image_union,ht,hu,union_sdiff_of_subset h]
  unfold avg
  congr 1
  refine sum_nbij (fun σ => σ * τ) (fun _ b => mul b t)
    (Equiv.mulRight τ).injective.injOn ?_ ?_
  · intro σ b
    exact ⟨σ*τ.symm,mul b (inv t),by change (σ * τ⁻¹) * τ = σ; exact inv_mul_cancel_right σ τ⟩
  intro σ _
  change F (X.image σ) = F (Y.image (σ ∘ τ))
  rw [image_comp,ht]

lemma group_ne (U : SetR r) : 0 < ((group U).card : ℚ) := by
  have a : (group U).Nonempty := ⟨Equiv.refl _,by simp [group]⟩
  exact_mod_cast card_pos.mpr a

lemma avg_const (U : SetR r) (q : ℚ) : avg U (fun _ => q) = q := by
  unfold avg
  rw [sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (group_ne U).ne']

lemma avg_add (U : SetR r) (f g : PermR r → ℚ) :
    avg U (fun σ => f σ + g σ) = avg U f + avg U g := by
  simp only [avg,sum_add_distrib,add_div]

lemma avg_sum {α : Type} (U : SetR r) (L : Finset α) (f : α → PermR r → ℚ) :
    avg U (fun σ => ∑ x ∈ L, f x σ) = ∑ x ∈ L, avg U (f x) := by
  unfold avg
  rw [sum_comm,Finset.sum_div]

lemma avg_le {U : SetR r} {f g : PermR r → ℚ} (h : ∀ σ ∈ group U, f σ ≤ g σ) :
    avg U f ≤ avg U g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (group_ne U).le

lemma uniform {U X : SetR r} (h : X ⊆ U) (F : SetR r → ℚ) :
    avg U (fun σ => F (X.image σ)) = layer U X.card F := by
  let L := powersetCard X.card U
  have pos : (0:ℚ) < U.card.choose X.card := by exact_mod_cast Nat.choose_pos (card_le_card h)
  have e : (∑ Y ∈ L, avg U (fun σ => F (Y.image σ))) = ∑ Y ∈ L, F Y := by
    rw [← avg_sum]
    have eq := sum_congr (show group U = group U from rfl)
      (fun σ hs => preserve (a := X.card) hs F)
    unfold avg
    rw [eq]
    exact avg_const _ _
  have changeSum : (∑ Y ∈ L, avg U (fun σ => F (Y.image σ))) =
      ∑ _Y ∈ L, avg U (fun σ => F (X.image σ)) :=
    sum_congr rfl fun Y hy => transport (mem_powersetCard.mp hy).1 h (mem_powersetCard.mp hy).2 F
  rw [changeSum,sum_const,nsmul_eq_mul,show L.card = _ from card_powersetCard _ _] at e
  exact (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans e)

end
end ARMix

namespace ARMix
open Finset
open scoped Classical
noncomputable section
variable {r c : ℕ}

lemma bad_pair {U : SetR r} {h : ℕ} (hu : 2*h ≤ U.card)
    (f : SetR r → Fin c) (bad : SetR r → Prop)
    (symm : ∀ X Y Z : SetR r, X ⊆ U → Y ⊆ U → Z ⊆ U →
      X.card = Y.card → Disjoint X Z → Disjoint Y Z → X.card + Z.card = h →
      ¬bad (X ∪ Z) → ¬bad (Y ∪ Z) → f X = f Y)
    {X Y : SetR r} (xs : X ⊆ U) (ys : Y ⊆ U) (e : X.card = Y.card) (hx : X.card ≤ h) :
    avg U (fun σ => ind (f (X.image σ) ≠ f (Y.image σ))) ≤
      2 * layer U h (fun T => ind (bad T)) := by
  have sub := union_subset xs ys
  have le : h-X.card ≤ (U \ (X ∪ Y)).card := by
    rw [card_sdiff_of_subset sub]
    have := card_union_le X Y
    omega
  obtain ⟨Z,hz,zc⟩ := exists_subset_card_eq le
  have cut := subset_sdiff.mp hz
  have zu := cut.1
  have dz := disjoint_union_right.mp cut.2
  have dx := dz.1.symm
  have dy := dz.2.symm
  have one : (X ∪ Z).card = h := by rw [card_union_of_disjoint dx,zc]; omega
  have two : (Y ∪ Z).card = h := by rw [card_union_of_disjoint dy,zc]; omega
  let t := fun A : SetR r => ind (bad A)
  calc
    _ ≤ avg U (fun σ => t ((X ∪ Z).image σ) + t ((Y ∪ Z).image σ)) := by
      refine avg_le fun σ hs => ?_
      rw [image_union,image_union]
      have he := symm _ _ _ (stable hs xs) (stable hs ys) (stable hs zu)
        (by simp only [card_image_of_injective _ σ.injective,e])
        ((disjoint_image σ.injective).mpr dx)
        ((disjoint_image σ.injective).mpr dy)
        (by simp only [card_image_of_injective _ σ.injective,zc];omega)
      unfold t ind
      split_ifs <;> norm_num
      all_goals tauto
    _ = _ := by
      rw [avg_add,uniform (union_subset xs zu),uniform (union_subset ys zu),one,two,two_mul]

lemma concentration {U : SetR r} {a : ℕ} (ha : a ≤ U.card) (f : SetR r → Fin c)
    (q : ℚ) (pair : ∀ X ∈ powersetCard a U, ∀ Y ∈ powersetCard a U,
      avg U (fun σ => ind (f (X.image σ) ≠ f (Y.image σ))) ≤ q) :
    ∃ p : Fin c, layer U a (fun X => ind (f X ≠ p)) ≤ q := by
  let L := powersetCard a U
  have cl : L.card = U.card.choose a := card_powersetCard _ _
  have pos : 0 < L.card := cl.symm ▸ Nat.choose_pos ha
  obtain ⟨Y,hy⟩ := card_pos.mp pos
  let F (p : Fin c) (X : SetR r) := ind (f X ≠ p)
  let err (p : Fin c) := ∑ X ∈ L, F p X
  obtain ⟨p,_,hp⟩ := exists_min_image univ err (univ_nonempty_iff.mpr ⟨f Y⟩)
  have bound : err p ≤ (L.card : ℚ)*q := by
    calc
      _ = avg U (fun _ => err p) := (avg_const U _).symm
      _ ≤ avg U (fun σ => ∑ X ∈ L, F (f (Y.image σ)) (X.image σ)) := by
        refine avg_le fun σ hs => ?_
        exact (hp _ (mem_univ _)).trans_eq (preserve (a := a) hs (F (f (Y.image σ)))).symm
      _ = ∑ X ∈ L, avg U (fun σ => F (f (Y.image σ)) (X.image σ)) := avg_sum _ _ _
      _ ≤ ∑ _X ∈ L, q := sum_le_sum fun X hx => pair X hx Y hy
      _ = _ := by simp
  rw [cl] at bound
  refine ⟨p,(div_le_iff₀ (show (0:ℚ) < U.card.choose a by exact_mod_cast Nat.choose_pos ha)).mpr ?_⟩
  exact bound.trans_eq (mul_comm _ _)

end
end ARMix

namespace ARMix
open Finset
open scoped Classical
noncomputable section
variable {r c k : ℕ}
structure Data (r c k : ℕ) where
  f : SetR r → Fin c
  R : Fin c → SetR r
  rank : ∀ i, (R i).Nonempty ∧ (R i).card ≤ k ∧ f (R i) = i
  lo : ∀ S : SetR r, S.Nonempty → S ≠ univ → (R (f S)).card ≤ S.card
  flip : ∀ S, f Sᶜ = f S
  tri : ∀ A B : SetR r, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B ≠ univ →
    f A = f B ∨ f (A ∪ B) = f A ∨ f (A ∪ B) = f B
  size : 2*k ≤ r ∧ r ≤ 2*k+1
  lower : 5 ≤ k

variable (d : Data r c k)
def Data.low (d : Data r c k) (A : SetR r) := (d.R (d.f A)).card < k

lemma ne_top {A : SetR r} (h : A.card < r) : A ≠ univ := by
  intro e
  simp [e] at h

lemma Data.small (d : Data r c k) (A : SetR r) (ha : 0 < A.card) (hb : A.card < k) :
    d.low A :=
  lt_of_le_of_lt (d.lo _ (card_pos.mp ha) (ne_top (by have := d.size; omega))) hb

lemma Data.same (d : Data r c k) {A B : SetR r} (hA : 0 < A.card) (hB : 0 < B.card)
    (uA : A.card < k) (uB : B.card < k) (dj : Disjoint A B) (good : ¬d.low (A ∪ B)) :
    d.f A = d.f B := by
  have top : A ∪ B ≠ univ := ne_top (by rw [card_union_of_disjoint dj]; have := d.size; omega)
  rcases d.tri A B (card_pos.mp hA) (card_pos.mp hB) dj top with e|e|e
  · exact e
  · exact (good (by unfold Data.low; rw [e]; exact d.small A hA uA)).elim
  · exact (good (by unfold Data.low; rw [e]; exact d.small B hB uB)).elim

lemma Data.triple (d : Data r c k) {A B C : SetR r}
    (hA : 0 < A.card) (hB : 0 < B.card) (hC : 0 < C.card)
    (uA : A.card < k) (uB : B.card < k) (uC : C.card < k)
    (dj : Disjoint A B) (dk : Disjoint (A ∪ B) C)
    (s : A.card + B.card + C.card = r-k) (good : ¬d.low (A ∪ B ∪ C)) :
    d.f A = d.f B ∨ d.f A = d.f C ∨ d.f B = d.f C := by
  have kk := d.lower
  have i := d.size
  have sz : (A ∪ B).card = A.card + B.card := card_union_of_disjoint dj
  have sz' : (A ∪ B ∪ C).card = r-k := by rw [card_union_of_disjoint dk,sz,s]
  have H := d.tri A B (card_pos.mp hA) (card_pos.mp hB) dj (ne_top (by omega))
  have G := d.tri (A ∪ B) C (card_pos.mp (by omega)) (card_pos.mp hC) dk (ne_top (by omega))
  have ex (X : SetR r) (hx : d.low X) (e : d.f (A ∪ B ∪ C) = d.f X) : False :=
    good (by unfold Data.low; rw [e]; exact hx)
  have a := ex _ (d.small A hA uA)
  have b := ex _ (d.small B hB uB)
  have e := ex _ (d.small C hC uC)
  grind

lemma Data.injective (d : Data r c k) : Function.Injective d.R :=
  Function.LeftInverse.injective (g := d.f) (fun i => (d.rank i).2.2)

lemma Data.big (d : Data r c k) (i j : Fin c) (ne : i ≠ j)
    (ha : r/3 < (d.R i).card) (hb : r/3 < (d.R j).card) :
    ¬ d.R i ⊆ d.R j ∧ ¬ Disjoint (d.R i) (d.R j) := by
  obtain ⟨hi,ia,ie⟩ := d.rank i
  obtain ⟨hj,ja,je⟩ := d.rank j
  have sp := d.size
  have ii := d.lower
  have small (S : SetR r) (hs : 0 < S.card) (h : S.card ≤ r/3) :
      d.f S ≠ i ∧ d.f S ≠ j := by
    have lo := d.lo S (card_pos.mp hs) (ne_top (by omega))
    constructor <;> intro e <;> rw [e] at lo <;> omega
  constructor
  · intro h
    have g := card_lt_card (show d.R i ⊂ d.R j from
      ⟨h,fun e => ne (d.injective (Subset.antisymm h e))⟩)
    have cs := card_sdiff_of_subset h
    have lo := small (d.R j \ d.R i) (by omega) (by omega)
    have e := union_sdiff_of_subset h
    have res := d.tri _ _ hi (card_pos.mp (show 0 < (d.R j \ d.R i).card by omega))
      disjoint_sdiff_self_right (by rw [e]; exact ne_top (by omega))
    rw [ie,e,je] at res
    grind
  · intro dj
    have t := card_union_of_disjoint dj
    have cc := card_add_card_compl (d.R i ∪ d.R j)
    rw [Fintype.card_fin] at cc
    have pos : 0 < ((d.R i ∪ d.R j)ᶜ).card := by
      by_contra! no
      have eq : d.R i ∪ d.R j = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; omega)
      have ex : d.R j = (d.R i)ᶜ := by
        ext a
        have ua : a ∈ d.R i ∪ d.R j := by rw [eq]; exact mem_univ a
        have mem := mem_union.mp ua
        have apart : a ∈ d.R i → a ∉ d.R j := fun h => disjoint_left.mp dj h
        rw [mem_compl]
        tauto
      exact ne (ie.symm.trans ((d.flip _).symm.trans ((congrArg d.f ex.symm).trans je)))
    have lo := small _ pos (by omega)
    rw [d.flip] at lo
    have res := d.tri _ _ hi hj dj (ne_top (by omega))
    rw [ie,je] at res
    grind
end
end ARMix

namespace ARMix
open Finset
open scoped Classical
noncomputable section
variable {r c k : ℕ}

structure Setup (d : Data r c k) where
  U : SetR r
  size : U.card = 2*k
  ε : ℚ
  rate : 0 ≤ ε
  left : layer U (U.card-(r-k)) (fun T => ind (d.low (T ∪ Uᶜ))) ≤ ε
  right : layer U (r-k) (fun T => ind (d.low T)) ≤ ε

variable {d : Data r c k} (s : Setup d)
lemma vcard : (s.Uᶜ).card = r-2*k := by
  rw [card_compl,Fintype.card_fin,s.size]

lemma cut {X Z : SetR r} (x : X ⊆ s.U) (z : Z ⊆ s.U) (dj : Disjoint X Z)
    (e : X.card + Z.card = s.U.card-(r-k)) (ha : 0 < X.card) (hb : X.card < k)
    (good : ¬d.low (X ∪ Z ∪ s.Uᶜ)) :
    d.f X = d.f (Z ∪ s.Uᶜ) := by
  have u : Disjoint X s.Uᶜ := disjoint_of_subset_left x disjoint_compl_right
  have v : Disjoint Z s.Uᶜ := disjoint_of_subset_left z disjoint_compl_right
  have t := card_union_of_disjoint v
  rw [vcard] at t
  rw [s.size] at e
  have := d.size
  rw [union_assoc] at good
  exact d.same ha (by omega) hb (by omega) (disjoint_union_right.mpr ⟨dj,u⟩) good
end
end ARMix

open ARMix Finset in
open scoped Classical in
theorem anti_ramsey_partition_layer_mode {r c k : ℕ} {d : ARMix.Data r c k} (s : Setup d) (a : ℕ) (ha : 0 < a) (hb : a < k) :
    ∃ p : Fin c, layer s.U a (fun X => ind (d.f X ≠ p)) ≤ 2*s.ε := by
  have rn := d.size
  have n := s.size
  refine concentration (by omega) _ _ ?_
  intro X hx Y hy
  obtain ⟨xs,xc⟩ := mem_powersetCard.mp hx
  obtain ⟨ys,yc⟩ := mem_powersetCard.mp hy
  apply le_trans _ (mul_le_mul_of_nonneg_left s.left (by norm_num : (0:ℚ) ≤ 2))
  let f : SetR r → Fin c := fun X => if X.card = a then d.f X else d.f ∅
  have bb : ∀ S ∈ powersetCard a s.U, ∀ σ : PermR r, f (S.image σ) = d.f (S.image σ) := by
    intro S hS σ
    simp [f,card_image_of_injective _ σ.injective,(mem_powersetCard.mp hS).2]
  have hp := bad_pair (h := s.U.card-(r-k)) (U := s.U) (by omega) f
    (fun T => d.low (T ∪ s.Uᶜ)) (by
      intro P Q Z xp xq z e dp dq l g i
      by_cases b : P.card = a
      · have pe := cut s xp z dp l (by omega) (by omega) g
        have qe := cut s xq z dq (by omega) (by omega) (by omega) i
        simp [f,b,← e,pe,qe]
      simp [f,b,← e]) xs ys (by omega) (by omega)
  have h₁ := bb X (mem_powersetCard.mpr ⟨xs,xc⟩)
  have h₂ := bb Y (mem_powersetCard.mpr ⟨ys,yc⟩)
  simp_rw [h₁,h₂] at hp
  exact hp
