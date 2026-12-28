import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPartitionRepresentatives

/-!
# rainbow_partition_joint_layers

Topic: combinatorics   Node: b75156707106

Provenance: helper lemma. AFTD OP-4569, rainbow_perfect_matching_partition_bound, proposed exact threshold motivated by Question 21 of https://arxiv.org/pdf/2610.06125#page=22 and the partition-free extremal problem in https://arxiv.org/pdf/1706.00215#page=2 . See state/techniques/2026-12-27-op-87.md and experiment 85383.

For any complement-closed family on 3s+1 points without the empty set or two disjoint sets and their union, let x_j be the fraction of j-sets present. There is a nonnegative p at most 1−x_{s+1} such that x_s ≤ s/(3s+1)+3p/2 and x_{s−1}+2p ≤ 2(1−x_{s+1})+2(1−x_{s+2}). The same p controls both inequalities.
-/

namespace RainbowLayer
open Finset

abbrev Patch (m : ℕ) := Finset (Fin m)

def mean {m} (g : Equiv.Perm (Fin m) → ℚ) : ℚ :=
  (∑ σ, g σ) / (Fintype.card (Equiv.Perm (Fin m)) : ℚ)

def patchBit {m} (H : Finset (Patch m)) (A : Patch m) : ℚ := if A ∈ H then 1 else 0

def density {m} (H : Finset (Patch m)) (k : ℕ) : ℚ :=
  ((H.filter (fun A => A.card = k)).card : ℚ) / (Nat.choose m k : ℚ)

variable {m : ℕ}

/-- Extend one injection on a sum of two subtypes, preserving both blocks at once. -/
lemma move_pair {A B C D : Patch m} (ab : Disjoint A B) (cd : Disjoint C D)
    (ac : A.card = C.card) (bd : B.card = D.card) :
    ∃ τ : Equiv.Perm (Fin m), A.image τ = C ∧ B.image τ = D := by
  let p : ↥A ≃ ↥C := Finset.equivOfCardEq ac
  let q : ↥B ≃ ↥D := Finset.equivOfCardEq bd
  let f : ↥A ⊕ ↥B → Fin m := Sum.elim Subtype.val Subtype.val
  let g : ↥A ⊕ ↥B → Fin m := Sum.elim (fun a => (p a).val) (fun b => (q b).val)
  have hf : Function.Injective f := by
    unfold f
    refine Sum.elim_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective,?_⟩
    intro a b e
    exact disjoint_left.mp ab a.property (e.symm ▸ b.property)
  have hg : Function.Injective g := by
    unfold g
    refine Sum.elim_injective.mpr ⟨Subtype.val_injective.comp p.injective,
      Subtype.val_injective.comp q.injective,?_⟩
    intro a b e
    exact disjoint_left.mp cd (p a).property (e.symm ▸ (q b).property)
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨τ,eq_of_subset_of_card_le ?_ ?_,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have he : τ a = (p ⟨a,ha⟩).val := hτ (.inl ⟨a,ha⟩)
    rw [he]
    exact (p ⟨a,ha⟩).property
  · rw [card_image_of_injective _ τ.injective]
    exact ac.ge
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    have he : τ b = (q ⟨b,hb⟩).val := hτ (.inr ⟨b,hb⟩)
    rw [he]
    exact (q ⟨b,hb⟩).property
  · rw [card_image_of_injective _ τ.injective]
    exact bd.ge

lemma transport_pair (F : Patch m → Patch m → ℚ) {A B C D : Patch m}
    (ab : Disjoint A B) (cd : Disjoint C D) (ac : A.card = C.card) (bd : B.card = D.card) :
    mean (fun σ => F (A.image σ) (B.image σ)) =
      mean (fun σ => F (C.image σ) (D.image σ)) := by
  obtain ⟨τ,ha,hb⟩ := move_pair cd ab ac.symm bd.symm
  unfold mean
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ ?_
  intro σ
  change F (A.image σ) (B.image σ) = F (C.image (σ ∘ τ)) (D.image (σ ∘ τ))
  rw [Finset.image_comp, Finset.image_comp, ha, hb]

lemma pair (H : Finset (Patch m)) {A B C D : Patch m}
    (ab : Disjoint A B) (cd : Disjoint C D) (ac : A.card = C.card) (bd : B.card = D.card) :
    mean (fun σ => patchBit H (A.image σ) * patchBit H (B.image σ)) =
      mean (fun σ => patchBit H (C.image σ) * patchBit H (D.image σ)) :=
  transport_pair (fun X Y => patchBit H X * patchBit H Y) ab cd ac bd

lemma single (H : Finset (Patch m)) (A : Patch m) :
    mean (fun σ => patchBit H (A.image σ)) = density H A.card := by
  let L := powersetCard A.card (univ : Patch m)
  have sz : L.card = Nat.choose m A.card := by
    simp [L]
  have pos : (L.card : ℚ) ≠ 0 := by
    have hp : 0 < L.card := card_pos.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    exact_mod_cast hp.ne'
  have same (B : Patch m) (hB : B ∈ L) :
      mean (fun σ => patchBit H (B.image σ)) = mean (fun σ => patchBit H (A.image σ)) :=
    transport_pair (fun X _ => patchBit H X) (A := B) (C := A) (B := ∅) (D := ∅)
      (by simp) (by simp) (mem_powersetCard.mp hB).2 rfl
  have fixed (σ : Equiv.Perm (Fin m)) :
      (∑ B ∈ L, patchBit H (B.image σ)) = ((H.filter (fun B => B.card = A.card)).card : ℚ) := by
    have stable (τ : Equiv.Perm (Fin m)) (B : Patch m) (hB : B ∈ L) : B.image τ ∈ L :=
      mem_powersetCard.mpr ⟨subset_univ _,(card_image_of_injective _ τ.injective).trans
        (mem_powersetCard.mp hB).2⟩
    have mask : L.filter (fun B => B ∈ H) = H.filter (fun B => B.card = A.card) := by
      ext B
      simp [L,and_comm]
    calc
      _ = ∑ B ∈ L, patchBit H B := by
        refine Finset.sum_nbij (fun B => B.image σ) (stable σ)
          (Finset.image_injective σ.injective).injOn ?_ (fun _ _ => rfl)
        intro B hB
        refine ⟨B.image σ.symm,stable σ.symm B hB,?_⟩
        change (B.image σ.symm).image σ = B
        rw [Finset.image_image, show (σ ∘ σ.symm) = id from funext σ.apply_symm_apply,
          Finset.image_id]
      _ = _ := by
        unfold patchBit
        rw [Finset.sum_boole,mask]
  have total : (∑ B ∈ L, mean (fun σ => patchBit H (B.image σ))) =
      ((H.filter (fun B => B.card = A.card)).card : ℚ) := by
    unfold mean
    rw [← Finset.sum_div,Finset.sum_comm]
    simp_rw [fixed]
    have pp : (Fintype.card (Equiv.Perm (Fin m)) : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin m))).ne'
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ pp]
  unfold density
  rw [← sz,eq_div_iff pos,mul_comm,← total]
  calc
    _ = ∑ _B ∈ L, mean (fun σ => patchBit H (A.image σ)) := by rw [sum_const,nsmul_eq_mul]
    _ = _ := sum_congr rfl fun B hB => (same B hB).symm

end RainbowLayer

namespace RainbowLayer
open Finset

/-- At a start with k present intervals the number of present pairs
is at least k − 1. After summing, integrality saves one unit whenever
the number of present intervals exceeds s. -/
lemma cycle_nat {s m : ℕ} (hm : m = 3*s+1) (a b : Equiv.Perm (Fin m))
    (y : Fin m → ℕ) (hy : ∀ i, y i = 0 ∨ y i = 1) :
    2 * (∑ i, y i) ≤ 2 * s +
      ∑ i, (y i * y (a i) + y i * y (b i) + y (a i) * y (b i)) := by
  have bound :
      (∑ i, y i) + (∑ i, y i) + (∑ i, y i) ≤ m +
        ∑ i, (y i * y (a i) + y i * y (b i) + y (a i) * y (b i)) := by
    calc
      _ = ∑ i, (y i + y (a i) + y (b i)) := by
        rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp a y, Equiv.sum_comp b y]
      _ ≤ ∑ i, (1 + (y i * y (a i) + y i * y (b i) + y (a i) * y (b i))) := by
        apply sum_le_sum
        intro i _
        rcases hy i with h|h <;> rcases hy (a i) with k|k <;>
          rcases hy (b i) with l|l <;> norm_num [h,k,l]
      _ = _ := by rw [sum_add_distrib]; simp
  omega

lemma cycle_rat {s m : ℕ} (hm : m = 3*s+1) (a b : Equiv.Perm (Fin m))
    (x : Fin m → ℚ) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    2 * (∑ i, x i) ≤ 2 * (s : ℚ) +
      ∑ i, (x i * x (a i) + x i * x (b i) + x (a i) * x (b i)) := by
  let y : Fin m → ℕ := fun i => if x i = 0 then 0 else 1
  have hy (i) : y i = 0 ∨ y i = 1 := by
    by_cases h : x i = 0 <;> simp [y,h]
  have castx : x = fun i => (y i : ℚ) := by
    funext i
    rcases hx i with h|h <;> simp [y,h]
  rw [castx]
  have z := (Nat.cast_le (α := ℚ)).mpr (cycle_nat hm a b y hy)
  push_cast at z
  exact z

/-- Three consecutive intervals of length s in a cycle of length 3s+1. -/
lemma cycle {s m : ℕ} (hs : 1 ≤ s) (hm : m = 3*s+1) :
    ∃ (U : Fin m → Finset (Fin m)) (a b : Fin m → Fin m),
      (∀ i, (U i).card = s) ∧
      (∀ i, Disjoint (U i) (U (a i)) ∧ Disjoint (U i) (U (b i)) ∧
        Disjoint (U (a i)) (U (b i))) ∧
      ∀ x : Fin m → ℚ, (∀ i, x i = 0 ∨ x i = 1) →
        2 * (∑ i, x i) ≤ 2 * (s : ℚ) +
          ∑ i, (x i * x (a i) + x i * x (b i) + x (a i) * x (b i)) := by
  have : NeZero m := ⟨by omega⟩
  let embed : Fin s → Fin m := fun j => ⟨j.val,by omega⟩
  let U : Fin m → Finset (Fin m) := fun i => univ.image (fun j => i + embed j)
  let d : Fin m := ⟨s,by omega⟩
  have hd : d.val = s := rfl
  have hdd : (d+d).val = 2*s := by
    rw [Fin.val_add_eq_of_add_lt (show d.val + d.val < m by omega)]
    omega
  have apart (i u : Fin m) (lo : s ≤ u.val) (hi : u.val ≤ 2*s) :
      Disjoint (U i) (U (i + u)) := by
    refine disjoint_left.mpr ?_
    intro z hz ez
    obtain ⟨j,_,hj⟩ := mem_image.mp hz
    obtain ⟨k,_,hk⟩ := mem_image.mp ez
    have e : i + embed j = i + u + embed k := hj.trans hk.symm
    rw [add_assoc] at e
    have eq := congrArg Fin.val (add_left_cancel e)
    have small : u.val + (embed k).val < m := by
      change u.val + k.val < m
      omega
    rw [Fin.val_add_eq_of_add_lt small] at eq
    change j.val = u.val + k.val at eq
    omega
  refine ⟨U, Equiv.addRight d, Equiv.addRight (d+d), ?_, ?_,
    cycle_rat hm (Equiv.addRight d) (Equiv.addRight (d+d))⟩
  · intro i
    have inj : Function.Injective (fun j => i + embed j) := by
      intro j k e
      change i + embed j = i + embed k at e
      have eq : embed j = embed k := add_left_cancel e
      have ex := congrArg Fin.val eq
      exact Fin.ext ex
    unfold U
    rw [card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  intro i
  change Disjoint (U i) (U (i+d)) ∧ Disjoint (U i) (U (i+(d+d))) ∧
    Disjoint (U (i+d)) (U (i+(d+d)))
  refine ⟨apart i d (by omega) (by omega), apart i (d+d) (by omega) (by omega),?_⟩
  rw [← add_assoc]
  exact apart (i+d) d (by omega) (by omega)

end RainbowLayer

namespace RainbowLayer
open Finset

lemma marked_bit_le {m : ℕ} (H : Finset (Patch m)) (A : Patch m) : patchBit H A ≤ 1 := by
  unfold patchBit
  split <;> norm_num

lemma marked_pair {m : ℕ} (H : Finset (Patch m)) (A B V : Patch m)
    (bad : A ∈ H → B ∈ H → V ∈ H → False) :
    patchBit H A * patchBit H B + patchBit H V ≤ 1 := by
  by_cases a : A ∈ H
  · by_cases b : B ∈ H
    · simp [patchBit,a,b,show V ∉ H from bad a b]
    simp only [patchBit,if_neg b,mul_zero,zero_add]
    exact marked_bit_le H V
  simp only [patchBit,if_neg a,zero_mul,zero_add]
  exact marked_bit_le H V

lemma marked_ban {m : ℕ} {H : Finset (Patch m)} (h : Closed H)
    (σ : Equiv.Perm (Fin m)) {S T : Patch m} (d : Disjoint S T)
    (a : S.image σ ∈ H) (b : T.image σ ∈ H) (c : ((S ∪ T)ᶜ).image σ ∈ H) : False := by
  have eq : ((S ∪ T)ᶜ).image σ = (S.image σ ∪ T.image σ)ᶜ := by
    rw [← Finset.image_union]
    ext z
    obtain ⟨x,rfl⟩ := σ.surjective z
    simp [Finset.mem_image,σ.injective.eq_iff]
  rw [eq] at c
  exact h.ban _ _ ((Finset.disjoint_image σ.injective).mpr d) a b ((h.flip _).mpr c)

/-- The two large parts X and Y both contribute the deficit left over
after subtracting a pair of present s-sets. If the short part U occurs,
a missing large part either contributes its deficit or forces the
corresponding enlargement to be missing. -/
lemma marked {m s : ℕ} (hs : 1 ≤ s) (hm : m = 3*s+1)
    (H : Finset (Patch m)) (h : Closed H) :
    ∃ U A B C D X Y V W : Patch m,
      U.card = s-1 ∧ A.card = s ∧ B.card = s ∧ C.card = s ∧ D.card = s ∧
      X.card = s+1 ∧ Y.card = s+1 ∧ V.card = s+2 ∧ W.card = s+2 ∧
      Disjoint A B ∧ Disjoint C D ∧ ∀ σ : Equiv.Perm (Fin m),
      patchBit H (U.image σ) + patchBit H (A.image σ)*patchBit H (B.image σ) +
        patchBit H (C.image σ)*patchBit H (D.image σ) ≤
      4 - patchBit H (X.image σ) - patchBit H (Y.image σ) - patchBit H (V.image σ) - patchBit H (W.image σ) := by
  obtain ⟨U,_,u⟩ := Finset.exists_subset_card_eq
    (show s-1 ≤ (univ : Patch m).card by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨X,xu,x⟩ := Finset.exists_subset_card_eq
    (show s+1 ≤ (Uᶜ).card by rw [card_compl,Fintype.card_fin]; omega)
  have ux : Disjoint U X := disjoint_left.mpr fun _ a b => mem_compl.mp (xu b) a
  let Y := (U ∪ X)ᶜ
  have y : Y.card = s+1 := by
    rw [show Y = (U ∪ X)ᶜ from rfl,card_compl,Fintype.card_fin,card_union_of_disjoint ux]
    omega
  obtain ⟨B,bY,b⟩ := Finset.exists_subset_card_eq (show s ≤ Y.card by omega)
  obtain ⟨D,dx,d⟩ := Finset.exists_subset_card_eq (show s ≤ X.card by omega)
  have ub : Disjoint U B := disjoint_left.mpr fun _ a g =>
    mem_compl.mp (bY g) (mem_union_left _ a)
  have bx : Disjoint B X := disjoint_left.mpr fun _ a g =>
    mem_compl.mp (bY a) (mem_union_right _ g)
  have ud : Disjoint U D := ux.mono_right dx
  have dy : Disjoint D Y := disjoint_left.mpr fun _ a g =>
    mem_compl.mp g (mem_union_right _ (dx a))
  let A := (B ∪ X)ᶜ
  let C := (D ∪ Y)ᶜ
  let V := (U ∪ B)ᶜ
  let W := (U ∪ D)ᶜ
  refine ⟨U,A,B,C,D,X,Y,V,W,u,?_,b,?_,d,x,y,?_,?_,?_,?_,?_⟩
  · unfold A
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint bx]
    omega
  · unfold C
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint dy]
    omega
  · unfold V
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint ub]
    omega
  · unfold W
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint ud]
    omega
  · exact disjoint_left.mpr fun _ a g => mem_compl.mp a (mem_union_left _ g)
  · exact disjoint_left.mpr fun _ a g => mem_compl.mp a (mem_union_left _ g)
  intro σ
  by_cases p : U.image σ ∈ H
  · have e : patchBit H (U.image σ) = 1 := by simp [patchBit,p]
    have r : patchBit H (X.image σ) + patchBit H (Y.image σ) ≤ 1 := by
      by_cases g : X.image σ ∈ H
      · have z : Y.image σ ∉ H := marked_ban h σ ux p g
        simp [patchBit,g,z]
      rw [show patchBit H (X.image σ) = 0 by simp [patchBit,g],zero_add]
      exact marked_bit_le H _
    have v := marked_pair H (A.image σ) (B.image σ) (V.image σ)
      (fun _ => marked_ban h σ ub p)
    have w := marked_pair H (C.image σ) (D.image σ) (W.image σ)
      (fun _ => marked_ban h σ ud p)
    linarith only [e,r,v,w]
  have e : patchBit H (U.image σ) = 0 := by simp [patchBit,p]
  have r := marked_pair H (A.image σ) (B.image σ) (X.image σ)
    (fun a' b' x' => marked_ban h σ bx b' x' a')
  have t := marked_pair H (C.image σ) (D.image σ) (Y.image σ)
    (fun c' d' y' => marked_ban h σ dy d' y' c')
  linarith only [e,r,t,marked_bit_le H (V.image σ),marked_bit_le H (W.image σ)]

end RainbowLayer

namespace RainbowLayer
open Finset
variable {m s : ℕ}

lemma mean_le {f g : Equiv.Perm (Fin m) → ℚ} (e : ∀ σ, f σ ≤ g σ) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun σ _ => e σ) (by positivity)
lemma mean_const (a : ℚ) : mean (m := m) (fun _ => a) = a := by
  have nz : (Fintype.card (Equiv.Perm (Fin m)) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin m))).ne'
  unfold mean
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ nz]
lemma mean_plus (f g : Equiv.Perm (Fin m) → ℚ) :
    mean (fun σ => f σ + g σ) = mean f + mean g := by
  unfold mean
  rw [sum_add_distrib,add_div]
lemma mean_minus (f g : Equiv.Perm (Fin m) → ℚ) :
    mean (fun σ => f σ - g σ) = mean f - mean g := by
  unfold mean
  rw [sum_sub_distrib,sub_div]
lemma mean_scale (a : ℚ) (f : Equiv.Perm (Fin m) → ℚ) :
    mean (fun σ => a * f σ) = a * mean f := by
  unfold mean
  rw [← mul_sum,mul_div_assoc]
lemma mean_sum {α : Type} [Fintype α] (f : α → Equiv.Perm (Fin m) → ℚ) :
    mean (fun σ => ∑ i, f i σ) = ∑ i, mean (f i) := by
  unfold mean
  rw [sum_comm,Finset.sum_div]

lemma circular (hs : 1 ≤ s) (hm : m = 3*s+1) (H : Finset (Patch m))
    {A B : Patch m} (ab : Disjoint A B) (a : A.card = s) (b : B.card = s) :
    2 * (m : ℚ) * density H s ≤ 2 * (s : ℚ) +
      3 * (m : ℚ) * mean (fun σ => patchBit H (A.image σ) * patchBit H (B.image σ)) := by
  obtain ⟨U,p,q,size,apart,each⟩ := cycle hs hm
  let f := fun (i : Fin m) (σ : Equiv.Perm (Fin m)) => patchBit H ((U i).image σ)
  let P := mean (fun σ => patchBit H (A.image σ) * patchBit H (B.image σ))
  have one (i) : mean (f i) = density H s := by
    unfold f
    rw [single,size]
  have two (i j) (d : Disjoint (U i) (U j)) : mean (fun σ => f i σ * f j σ) = P :=
    pair H d ab ((size i).trans a.symm) ((size j).trans b.symm)
  have triangle (i) : mean (fun σ => f i σ * f (p i) σ + f i σ * f (q i) σ +
      f (p i) σ * f (q i) σ) = P + P + P := by
    obtain ⟨d,e,g⟩ := apart i
    rw [mean_plus,mean_plus,two _ _ d,two _ _ e,two _ _ g]
  have av := mean_le fun σ => each (fun i => f i σ)
    (fun i => by unfold f patchBit; split <;> simp)
  rw [mean_scale,mean_sum,mean_plus,mean_const,mean_sum] at av
  simp_rw [one,triangle] at av
  rw [sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at av
  change 2 * (m : ℚ) * density H s ≤ 2 * (s : ℚ) + 3 * (m : ℚ) * P
  linarith only [av]

end RainbowLayer

open RainbowLayer in
theorem rainbow_partition_joint_layers {m s : ℕ} (hs : 1 ≤ s) (hm : m = 3*s+1)
    (H : Finset (Patch m)) (h : Closed H) :
    ∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 - density H (s+1) ∧
      2 * (m : ℚ) * density H s ≤ 2 * (s : ℚ) + 3 * (m : ℚ) * p ∧
      density H (s-1) + 2*p ≤ 2*(1-density H (s+1)) + 2*(1-density H (s+2)) := by
  obtain ⟨U,A,B,C,D,X,Y,V,W,u,a,b,c,d,x,y,t,w,ab,cd,each⟩ := marked hs hm H h
  refine ⟨_,?_,?_,circular hs hm H ab a b,?_⟩
  · apply le_trans (RainbowLayer.mean_const (m := m) 0).ge
    exact mean_le fun σ => by unfold RainbowLayer.patchBit; split <;> split <;> norm_num
  · have e := mean_le fun σ =>
      marked_pair H (A.image σ) (B.image σ) (((A ∪ B)ᶜ).image σ) (marked_ban h σ ab)
    have sz : ((A ∪ B)ᶜ).card = s+1 := by
      rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint ab]; omega
    rw [mean_plus,mean_const,RainbowLayer.single,sz] at e
    exact le_sub_iff_add_le.mpr e
  have av := mean_le each
  rw [mean_plus,mean_plus,mean_minus,mean_minus,mean_minus,mean_minus,mean_const,
    single,u,RainbowLayer.single,x,RainbowLayer.single,y,RainbowLayer.single,t,RainbowLayer.single,w,RainbowLayer.pair H cd ab (c.trans a.symm) (d.trans b.symm)] at av
  linarith only [av]
