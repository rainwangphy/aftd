import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfcOneIff
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare
import AFTD.Kb.GameTheoryEconomics.SubsidyThreeTriangleGrid

/-!
# three_good_types_ef1_envy_freeable

Topic: fair_division   Node: ebe8791f8b44

Provenance: original. Related work: OP-4563, IN-2947. Sharp type threshold in view of the four-good instance of arXiv:2610.14994 Theorem 5.1. Uses the triangle grid lemma from OP-4525. Experiments 82099, 82261, 82269, 82281, 82315, 82324 and 82325.

For every positive natural n and natural m, label each of the m goods with one of three types, allowing unused types. Suppose each of the n agents has a real valuation of bundles such that whenever the number of goods of each type in a bundle S is at most the corresponding number in a bundle R, the agent values S at most as much as R. Then there is a complete allocation that is envy-free up to one good and admits nonnegative subsidies eliminating all envy. The deleted good can depend on the ordered pair of agents.
-/

set_option maxHeartbeats 1500000
namespace ThreeTypes

lemma rainbow {k : ℕ} (_hk : 0 < k) (L : (Fin 3 → ℕ) → Fin 3)
    (face : ∀ z : Fin 3 → ℕ, (∑ i, z i) = k → 0 < z (L z)) :
    (∃ z : Fin 3 → ℕ, (∑ i, z i) + 1 = k ∧
      Function.Surjective (fun i : Fin 3 => L (fun j => z j + if j = i then 1 else 0))) ∨
    (∃ z : Fin 3 → ℕ, (∑ i, z i) + 2 = k ∧
      Function.Surjective (fun i : Fin 3 => L (fun j => z j + if j = i then 0 else 1))) := by
  let f := fun a b : ℕ => L ![a, b-a, k-b]
  have pos (a b : ℕ) (ha : a ≤ b) (hb : b ≤ k) :
      0 < (![a, b-a, k-b] : Fin 3 → ℕ) (f a b) := by
    exact face ![a, b-a, k-b] (by simp [Fin.sum_univ_three] <;> omega)
  have left (b : ℕ) (hb : b ≤ k) : f 0 b ≠ 0 := by
    intro h
    have h' := pos 0 b (Nat.zero_le b) hb
    rw [h] at h'
    simp at h'
  have diag (a : ℕ) (ha : a ≤ k) : f a a ≠ 1 := by
    intro h
    have h' := pos a a le_rfl ha
    rw [h] at h'
    simp at h'
  have right (a : ℕ) (ha : a ≤ k) : f a k ≠ 2 := by
    intro h
    have h' := pos a k ha le_rfl
    rw [h] at h'
    simp at h'
  obtain ⟨a,b,hab,hb,h|⟨hlt,h⟩⟩ := subsidy_three_triangle_grid k f left diag right
  · let z : Fin 3 → ℕ := ![a, b-a, k-(b+1)]
    refine Or.inl ⟨z, by simp [z, Fin.sum_univ_three] <;> omega, ?_⟩
    intro y
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective h y
    fin_cases i
    · refine ⟨⟨2,by decide⟩, Eq.trans ?_ hi⟩
      change L _ = L ![a,b-a,k-b]
      apply congrArg L
      funext j
      fin_cases j <;> norm_num [z] <;> omega
    · refine ⟨1, Eq.trans ?_ hi⟩
      change L _ = L ![a,b+1-a,k-(b+1)]
      apply congrArg L
      funext j
      fin_cases j <;> norm_num [z] <;> omega
    · refine ⟨0, Eq.trans ?_ hi⟩
      change L _ = L ![a+1,b+1-(a+1),k-(b+1)]
      apply congrArg L
      funext j
      fin_cases j <;> norm_num [z] <;> omega
  · let z : Fin 3 → ℕ := ![a, b-(a+1), k-(b+1)]
    refine Or.inr ⟨z, by simp [z, Fin.sum_univ_three] <;> omega, ?_⟩
    intro y
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective h y
    fin_cases i
    · refine ⟨0, Eq.trans ?_ hi⟩
      change L _ = L ![a,b-a,k-b]
      apply congrArg L
      funext j
      fin_cases j <;> norm_num [z] <;> omega
    · refine ⟨1, Eq.trans ?_ hi⟩
      change L _ = L ![a+1,b-(a+1),k-b]
      apply congrArg L
      funext j
      fin_cases j <;> norm_num [z] <;> omega
    · refine ⟨⟨2,by decide⟩, Eq.trans ?_ hi⟩
      change L _ = L ![a+1,b+1-(a+1),k-(b+1)]
      apply congrArg L
      funext j
      fin_cases j <;> norm_num [z] <;> omega

end ThreeTypes
namespace ThreeTypes

lemma realize {n m : ℕ} (d : Fin m → Fin 3) (B : Fin n → Fin 3 → ℕ)
    (tot : ∀ t, ∑ i, B i t = (Finset.univ.filter fun g => d g = t).card) :
    ∃ A : Fin m → Fin n, ∀ i t, ((allocation_bundle A i).filter fun g => d g = t).card = B i t := by
  let e (t : Fin 3) : {g : Fin m // d g = t} ≃ (Σ i : Fin n, Fin (B i t)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype, Fintype.card_sigma, Fintype.card_fin]
      exact (tot t).symm)
  let A (g : Fin m) := (e (d g) ⟨g, rfl⟩).1
  have owner (g : Fin m) (t : Fin 3) (h : d g = t) : A g = (e t ⟨g, h⟩).1 := by
    subst t
    rfl
  refine ⟨A, ?_⟩
  intro i t
  symm
  calc
    B i t = (Finset.univ : Finset (Fin (B i t))).card := by simp
    _ = ((allocation_bundle A i).filter fun g => d g = t).card := by
      refine Finset.card_bij (fun k _ => ((e t).symm ⟨i, k⟩).val) ?_ ?_ ?_
      · intro k _
        have h := ((e t).symm ⟨i, k⟩).property
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h⟩
        rw [owner _ t h]
        exact congrArg Sigma.fst ((e t).apply_symm_apply ⟨i, k⟩)
      · intro k _ l _ h
        exact eq_of_heq (Sigma.mk.inj ((e t).symm.injective (Subtype.ext h))).2
      · intro g hg
        obtain ⟨hgi, hgt⟩ := Finset.mem_filter.mp hg
        have h : (e t ⟨g, hgt⟩).1 = i :=
          (owner g t hgt).symm.trans (Finset.mem_filter.mp hgi).2
        cases hs : e t ⟨g, hgt⟩ with
        | mk j k =>
          rw [hs] at h
          change j = i at h
          subst j
          have hb : (e t).symm ⟨i, k⟩ = ⟨g, hgt⟩ := by
            rw [← hs, Equiv.symm_apply_apply]
          exact ⟨k, Finset.mem_univ _, congrArg Subtype.val hb⟩

lemma trim {m : ℕ} (d : Fin m → Fin 3) (S : Finset (Fin m)) (t : Fin 3)
    (ht : 0 < (S.filter fun g => d g = t).card) :
    ∃ g ∈ S, ∀ a, ((S.erase g).filter fun x => d x = a).card =
      (S.filter fun x => d x = a).card - if a = t then 1 else 0 := by
  obtain ⟨g, hg⟩ := Finset.card_pos.mp ht
  obtain ⟨hm, hgt⟩ := Finset.mem_filter.mp hg
  refine ⟨g, hm, ?_⟩
  intro a
  rw [Finset.filter_erase]
  by_cases ha : a = t
  · subst a
    rw [if_pos rfl, Finset.card_erase_of_mem hg]
  · have hn : g ∉ S.filter (fun x => d x = a) := by
      intro h
      exact ha ((Finset.mem_filter.mp h).2.symm.trans hgt)
    rw [if_neg ha, Finset.erase_eq_of_notMem hn, Nat.sub_zero]

end ThreeTypes
set_option maxHeartbeats 1500000
namespace ThreeTypes
open Finset
abbrev T := Fin 3
abbrev D := Option (T × Bool)
abbrev one (x : T) : D := some (x,true)
abbrev two (x : T) : D := some (x,false)
def menu (a : ℕ) (P Q : T → ℕ) : D → ℕ
  | none => a
  | some (i,true) => P i
  | some (i,false) => Q i

def freq {n : ℕ} (A : Fin n → D) (d : D) := (univ.filter fun i => A i = d).card
structure Market {n : ℕ} (w : Fin n → D → ℝ) (c : D → ℕ) where
  A : Fin n → D
  p : Fin n → ℝ
  num : ∀ d, freq A d = c d
  paid : ∀ i j, w i (A j) + p j ≤ w i (A i) + p i

variable {n : ℕ} {w u : Fin n → D → ℝ} {c e : D → ℕ}

lemma Market.mem (M : Market w c) (i) : 0 < c (M.A i) := by
  rw [← M.num]
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

lemma Market.has (M : Market w c) {d} (hd : 0 < c d) : ∃ i, M.A i = d := by
  rw [← M.num] at hd
  obtain ⟨i,hi⟩ := card_pos.mp hd
  exact ⟨i,(mem_filter.mp hi).2⟩

def Worst (w : Fin n → D → ℝ) (i : Fin n) (x : T) :=
  ∀ y : T, y ≠ x → w i (one x) < w i (one y)

lemma no_three (w : Fin n → D → ℝ) (i j : Fin n) :
    ∃ x, ¬ Worst w i x ∧ ¬ Worst w j x := by
  have pick (a : Fin n) : ∃ b : T, ∀ t, Worst w a t → t = b := by
    by_cases ex : ∃ b, Worst w a b
    · obtain ⟨b,hb⟩ := ex
      exact ⟨b,fun t ht => by by_contra h; exact (ht _ (Ne.symm h)).not_ge (hb _ h).le⟩
    exact ⟨0,fun t ht => (ex ⟨t,ht⟩).elim⟩
  obtain ⟨a,ha⟩ := pick i
  obtain ⟨b,hb⟩ := pick j
  obtain ⟨x,h,k⟩ := (show ∀ a b : Fin 3, ∃ x, x ≠ a ∧ x ≠ b by decide) a b
  exact ⟨x,fun w' => h (ha _ w'),fun w' => k (hb _ w')⟩

def Bad (M : Market w c) (x : T) :=
  0 < c (two x) ∧ ∃ i, M.A i = one x ∧ Worst w i x

noncomputable def net (M : Market w c) (b i : Fin n) :=
  w i (M.A i) + M.p i - M.p b

lemma net_ge (M : Market w c) (b i) : w i (M.A b) ≤ net M b i := by
  unfold net
  linarith only [M.paid i b]

lemma net_match (M : Market w c) (N : Market u e)
    (b d i j) (eq : M.A i = N.A j) (common : ∀ l, w l (M.A i) = u l (M.A i))
    (hi : net N d i ≤ net M b i) : net N d j ≤ net M b j := by
  unfold net at *
  have x := M.paid j i
  have y := N.paid i j
  rw [← eq, ← common] at y
  rw [← eq, ← common]
  linarith only [x,y,hi]

lemma cannot_cover (A B : Fin n → D) (H : Finset (Fin n)) (z : Fin n) (hz : z ∈ H)
    (bound : ∀ i ∈ H, (H.filter fun a => A a = A i).card ≤ freq B (A i))
    (dest : ∀ i ∈ H, ∀ j, A i = B j → j ∈ H)
    (miss : ∀ i ∈ H, A i ≠ B z) : False := by
  let R := H.image A
  have hh : H.card = ∑ d ∈ R, (H.filter fun a => A a = d).card :=
    card_eq_sum_card_fiberwise (f := A) (fun _ hi => mem_image_of_mem A hi)
  have hs : H.card ≤ (H.erase z).card := by
    rw [hh]
    calc
      _ ≤ ∑ d ∈ R, ((H.erase z).filter fun j => B j = d).card := by
        apply sum_le_sum
        intro d hd
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        apply (bound i hi).trans
        apply card_le_card
        intro j hj
        have eq := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_erase.mpr
          ⟨fun h => miss i hi (h ▸ eq.symm),dest i hi j eq.symm⟩,eq⟩
      _ ≤ ∑ d : D, ((H.erase z).filter fun j => B j = d).card :=
        sum_le_sum_of_subset (subset_univ _)
      _ = _ := (card_eq_sum_card_fiberwise (f := B) (fun _ _ => mem_univ _)).symm
  exact not_le_of_gt (card_erase_lt_of_mem hz) hs

end ThreeTypes

namespace ThreeTypes
open Finset

lemma market {n : ℕ} (w : Fin n → D → ℝ) (c : D → ℕ) (tot : ∑ d, c d = n) :
    Nonempty (Market w c) := by
  classical
  let e : Fin n ≃ (Σ d : D, Fin (c d)) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sigma]
    exact tot.symm)
  let v := fun i j : Fin n => w i (e j).1
  let W := fun d : Fin n → Fin n => ∑ i, v i (d i)
  obtain ⟨d, _, hd⟩ := exists_max_image univ W ⟨id, mem_univ _⟩
  obtain ⟨π, p, _, he⟩ := (subsidy_iff_duplicate_welfare v (W d - W id)).mpr (by
    intro _ _ g _
    refine ⟨Equiv.refl _, ?_⟩
    change W g ≤ W id + (W d - W id)
    linarith only [hd g (mem_univ _)])
  refine ⟨⟨fun i => (e (π i)).1, p, ?_, he⟩⟩
  intro t
  rw [freq, Finset.card_filter]
  calc
    _ = ∑ x : (Σ d : D, Fin (c d)), if x.1 = t then 1 else 0 :=
      (π.trans e).sum_comp (fun x => if x.1 = t then (1 : ℕ) else 0)
    _ = c t := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single t]
      · simp
      · intro b _ hb
        simp [hb]
      · simp

lemma total (a : ℕ) (P Q : T → ℕ) :
    ∑ d : D, menu a P Q d = a + (∑ i, P i) + (∑ i, Q i) := by
  simp only [D, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    menu, Finset.sum_add_distrib, add_assoc]

end ThreeTypes
namespace ThreeTypes

lemma split_counts (n : ℕ) (_hn : 0 < n) (c : T → ℕ) (hc : ∀ i, c i < n)
    (lo : n ≤ ∑ i, c i) (hi : (∑ i, c i) ≤ 2 * n) :
    ∃ (P Q : T → ℕ) (k : ℕ), (∀ i, P i = 0 ∨ Q i = 0) ∧
      (∑ i, P i) + (∑ i, Q i) + 2 * k = n ∧
      ∀ (z : T → ℕ), (∑ i, z i) = k → ∀ t,
        P t + z t + (∑ i, if t = i then 0 else Q i + z i) = c t := by
  let D := (∑ i, c i) - n
  let P (i : T) := c i - D
  let Q (i : T) := D - c i
  have hd : (∑ i, c i) = n + D := by unfold D; omega
  have cap : (∑ i, Q i) ≤ D := by
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    rw [Fin.sum_univ_three] at hd hi
    simp only [Fin.sum_univ_three, Q]
    omega
  have bal (i : T) : P i + D = Q i + c i := by
    unfold P Q
    omega
  have total : (∑ i, P i) + 3 * D = (∑ i, Q i) + (∑ i, c i) := by
    have h0 := bal 0
    have h1 := bal 1
    have h2 := bal 2
    simp only [Fin.sum_univ_three]
    omega
  refine ⟨P, Q, D - (∑ i, Q i), ?_, ?_, ?_⟩
  · intro i
    unfold P Q
    omega
  · omega
  · intro z hz t
    have h := bal t
    have rest : (∑ i, if t = i then 0 else Q i + z i) + (Q t + z t) =
        (∑ i, Q i) + (∑ i, z i) := by
      calc
        _ = (∑ i, if t = i then 0 else Q i + z i) +
            (∑ i, if t = i then Q i + z i else 0) := by simp
        _ = ∑ i, (Q i + z i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _
          by_cases he : t = i <;> simp [he]
        _ = _ := Finset.sum_add_distrib
    omega

end ThreeTypes
namespace ThreeTypes
open Finset
variable {n : ℕ} {w : Fin n → D → ℝ} {c : D → ℕ}

noncomputable def outside (w : Fin n → D → ℝ) (i : Fin n) : ℝ := by
  classical
  exact if h : ∃ x, Worst w i x then w i (one h.choose)
    else (univ.inf' univ_nonempty (fun x => w i (one x))) - 1

lemma outside_eq (w : Fin n → D → ℝ) (i : Fin n) (x) (h : Worst w i x) :
    outside w i = w i (one x) := by
  unfold outside
  rw [dif_pos (show ∃ x, Worst w i x from ⟨x,h⟩)]
  congr 2
  by_contra ne
  have a : ∃ x, Worst w i x := ⟨x,h⟩
  exact (h _ ne).not_ge (a.choose_spec x (Ne.symm ne)).le

lemma outside_lt (w : Fin n → D → ℝ) (i : Fin n) (x) (h : ¬ Worst w i x) :
    outside w i < w i (one x) := by
  unfold outside
  split
  · rename_i e
    exact e.choose_spec x (fun a => h (a.symm ▸ e.choose_spec))
  · exact lt_of_lt_of_le (sub_lt_self _ zero_lt_one)
      (inf'_le (fun t => w i (one t)) (mem_univ x))

noncomputable def aux (w : Fin n → D → ℝ) (a : Fin n → ℝ) (i : Fin n) (d : D) :=
  if d = none then a i else w i d

lemma two_slots (w : Fin n → D → ℝ) (c : D → ℕ) (h0 : c none = 2)
    (h : ∑ d, c d = n) :
    ∃ x, ∀ e : D → ℕ, (∀ d, d ≠ none → c d ≤ e d) →
      ∀ M : Market w e, ¬ Bad M x := by
  classical
  obtain ⟨N⟩ := market (aux w (outside w)) c h
  obtain ⟨b,hb⟩ := N.has (d := none) (by omega)
  have pair : (univ.filter fun i => N.A i = none).card = 2 := (N.num _).trans h0
  obtain ⟨i,j,_,ij⟩ := card_eq_two.mp pair
  obtain ⟨x,hx,hy⟩ := no_three w i j
  have protectedSlot (a) (ha : N.A a = none) : outside w a < w a (one x) := by
    have mem : a ∈ ({i,j} : Finset (Fin n)) :=
      ij ▸ (mem_filter.mpr ⟨mem_univ a,ha⟩ : a ∈ univ.filter fun t => N.A t = none)
    simp at mem
    rcases mem with rfl|rfl
    · exact outside_lt _ _ _ hx
    exact outside_lt _ _ _ hy
  refine ⟨x,?_⟩
  rintro e cnt M ⟨_,r,hr,worst⟩
  let H := univ.filter fun a => net M r a ≤ net N b a
  have mem (a) : a ∈ H ↔ net M r a ≤ net N b a := by simp [H]
  have rh : r ∈ H := by
    apply (mem r).mpr
    have u := net_ge N b r
    simpa only [hb,aux,if_true,outside_eq w r x worst,net,hr,add_sub_cancel_right] using u
  have active (a) (ha : a ∈ H) : N.A a ≠ none := by
    intro hn
    have eq := N.paid b a
    rw [hn,hb] at eq
    have u := (mem _).mp ha
    have l := net_ge M r a
    rw [hr] at l
    unfold net at u l
    simp only [hn,aux,if_true] at u
    linarith only [u,l,protectedSlot a hn,eq]
  apply cannot_cover N.A M.A H r rh
  · intro a ha
    apply le_trans _ (show c (N.A a) ≤ freq M.A (N.A a) by rw [M.num]; exact cnt _ (active a ha))
    rw [← N.num]
    exact card_le_card (filter_subset_filter _ (subset_univ H))
  · intro a ha j h
    exact (mem _).mpr (net_match N M b r a j h (fun l => by simp [aux,active a ha]) ((mem _).mp ha))
  · intro a ha eq
    rw [hr] at eq
    have u := (mem _).mp ha
    have l := net_ge M r a
    rw [hr] at l
    have pay := N.paid b a
    unfold net at u l
    simp only [eq,aux,one,reduceCtorEq,if_false] at u
    simp only [hb,eq,aux,one,reduceCtorEq,if_true,if_false] at pay
    have x0 := protectedSlot b hb
    simp only [one] at l x0
    linarith only [u,l,pay,x0]

end ThreeTypes
namespace ThreeTypes
open Finset
variable {n : ℕ} {w : Fin n → D → ℝ} {c : D → ℕ}

noncomputable def favorite (w : Fin n → D → ℝ) (i : Fin n) :=
  univ.sup' univ_nonempty (fun x => w i (one x))

lemma one_slot (w : Fin n → D → ℝ) (c : D → ℕ) (h0 : c none = 1)
    (h : ∑ d, c d = n) :
    ∃ x, ∀ e : D → ℕ, e none = 0 →
      (∀ y, e (one y) ≤ c (one y) + 1) → (∀ y, e (two y) ≤ c (two y)) →
      ∀ M : Market w e, ¬ Bad M x := by
  classical
  obtain ⟨N⟩ := market (aux w (favorite w)) c h
  obtain ⟨b,hb⟩ := N.has (d := none) (by omega)
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => w b (one x)) univ_nonempty
  have fav (a y) : w a (one y) ≤ favorite w a :=
    le_sup' (fun t => w a (one t)) (mem_univ y)
  have fx : favorite w b ≤ w b (one x) := sup'_le _ _ hx
  refine ⟨x,?_⟩
  rintro e en e1 e2 M ⟨_,r,hr,worst⟩
  let H := univ.filter fun a => net N b a ≤ net M r a
  have mem (a) : a ∈ H ↔ net N b a ≤ net M r a := by simp [H]
  have bh : b ∈ H := by
    apply (mem b).mpr
    have l := net_ge M r b
    rw [hr] at l
    simp only [net,hb,aux,if_true,add_sub_cancel_right]
    exact fx.trans l
  have rn : r ∉ H := by
    intro a
    obtain ⟨y,hy⟩ := exists_ne x
    have l := net_ge N b r
    simp only [hb,aux,if_true] at l
    have u := (mem r).mp a
    unfold net at u l
    rw [hr,add_sub_cancel_right] at u
    linarith only [u,l,fav r y,worst y hy]
  have active (a) : M.A a ≠ none := by
    intro eq
    have u := M.mem a
    rw [eq,en] at u
    exact lt_irrefl _ u
  have singled (a) (ha : a ∈ H) (y) (eq : M.A a = one y) : y = x := by
    by_contra ne
    have p := M.paid r a
    rw [eq,hr] at p
    have l := net_ge N b a
    simp only [hb,aux,if_true] at l
    have u := (mem a).mp ha
    unfold net at u l
    rw [eq] at u
    linarith only [p,l,u,worst y ne,fav a y]
  apply cannot_cover M.A N.A H b bh
  · intro i hi
    rw [N.num]
    cases eq : M.A i with
    | none => exact (active i eq).elim
    | some d =>
      rcases d with ⟨y,_|_⟩
      · apply le_trans _ (e2 y)
        rw [← M.num]
        exact card_le_card (filter_subset_filter _ (subset_univ H))
      · have yx := singled i hi y eq
        subst y
        have sub : (H.filter fun a => M.A a = one x) ⊂ (univ.filter fun a => M.A a = one x) :=
          ⟨filter_subset_filter _ (subset_univ H),
           fun hh => rn (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ _,hr⟩))).1⟩
        have lt : (H.filter fun a => M.A a = one x).card < e (one x) := by
          rw [← M.num]; exact card_lt_card sub
        exact Nat.le_of_lt_succ (lt.trans_le (e1 x))
  · intro a ha j eq
    exact (mem _).mpr (net_match M N r b a j eq (fun l => by simp [aux,active a]) ((mem _).mp ha))
  · intro a _; rw [hb]; exact active a

end ThreeTypes
namespace ThreeTypes
open Finset

lemma choose_market {n : ℕ} (w : Fin n → D → ℝ)
    (P Q : T → ℕ) (k : ℕ) (pq : ∀ t, P t = 0 ∨ Q t = 0)
    (bal : (∑ i, P i) + (∑ i, Q i) + 2*k = n) :
    ∃ z : T → ℕ, (∑ i, z i) = k ∧
      ∃ M : Market w (menu 0 (P+z) (Q+z)), ∀ x, ¬ Bad M x := by
  classical
  by_contra fail
  have bad (z : T → ℕ) (hz : (∑ i, z i) = k) :
      ∃ x, ∃ M : Market w (menu 0 (P+z) (Q+z)), Bad M x := by
    obtain ⟨M⟩ := market w (menu 0 (P+z) (Q+z)) (by
      rw [total]
      simp only [Pi.add_apply,sum_add_distrib,hz]
      omega)
    by_contra! hh
    exact fail ⟨z,hz,M,fun x => hh x M⟩
  choose! L pick using bad
  have face (z : T → ℕ) (hz : (∑ i, z i) = k) : 0 < z (L z) := by
    obtain ⟨M,u,i,hi,_⟩ := pick z hz
    have t := M.mem i
    rw [hi] at t
    change 0 < P (L z) + z (L z) at t
    change 0 < Q (L z) + z (L z) at u
    have := pq (L z)
    omega
  have hk : 0 < k := by
    by_contra! h
    have eq : k = 0 := by omega
    exact (lt_irrefl 0) (face 0 (by simp [eq]))
  rcases rainbow hk L face with ⟨z,hz,rain⟩|⟨z,hz,rain⟩
  · obtain ⟨x,hx⟩ := two_slots w (menu 2 (P+z) (Q+z)) rfl (by
      rw [total]
      simp only [Pi.add_apply,sum_add_distrib,Fin.sum_univ_three] at bal hz ⊢
      omega)
    obtain ⟨a,ha⟩ := rain x
    let b : T → ℕ := fun j => z j + if j = a then 1 else 0
    have eq : L b = x := ha
    obtain ⟨M,hm⟩ := pick b (by simp [b,sum_add_distrib,hz])
    rw [eq] at hm
    apply hx _ _ M hm
    rintro (_|⟨t,_|_⟩) hd
    · exact (hd rfl).elim
    · simp [menu,b]
    · simp [menu,b]
  · obtain ⟨x,hx⟩ := one_slot w (menu 1 (P+z) (fun t => Q t + z t + 1)) rfl (by
      rw [total]
      simp only [Pi.add_apply,sum_add_distrib,Fin.sum_univ_three] at bal hz ⊢
      omega)
    obtain ⟨a,ha⟩ := rain x
    let b : T → ℕ := fun j => z j + if j = a then 0 else 1
    have eq : L b = x := ha
    have hb : ∑ i, b i = k := by
      have two : (∑ j : Fin 3, if j = a then (0:ℕ) else 1) = 2 :=
        (by decide : ∀ x : Fin 3, (∑ j : Fin 3, if j = x then (0:ℕ) else 1) = 2) a
      unfold b
      rw [sum_add_distrib,two]
      exact hz
    obtain ⟨M,hm⟩ := pick b hb
    rw [eq] at hm
    exact hx _ rfl (by intro t; simp only [one,menu,Pi.add_apply,b]; split <;> omega)
      (by intro t; simp only [two,menu,Pi.add_apply,b]; split <;> omega) M hm
end ThreeTypes
namespace ThreeTypes
open Finset
def extras (b : Bool) : D → T → ℕ
  | none, _ => if b then 1 else 0
  | some (x,true), t => if t = x then 1 else 0
  | some (x,false), t => if t = x then 0 else 1

lemma count_extras {n : ℕ} (b : Bool) (A : Fin n → D) (t : T) :
    (∑ i, extras b (A i) t) =
      (if b then freq A none else 0) + freq A (one t) +
      ∑ x : T, if t = x then 0 else freq A (two x) := by
  have split (i : Fin n) : extras b (A i) t =
      (if b then (if A i = none then 1 else 0) else 0) + (if A i = one t then 1 else 0) +
        (∑ x : T, if t = x then 0 else if A i = two x then 1 else 0) := by
    have finite : ∀ (d : D) (b : Bool) (t : T), extras b d t =
        (if b then (if d = none then 1 else 0) else 0) + (if d = one t then 1 else 0) +
         (∑ x : T, if t = x then 0 else if d = two x then 1 else 0) := by decide
    exact finite _ _ _
  simp_rw [split]
  rw [sum_add_distrib,sum_add_distrib,sum_comm (f := fun i x => if t = x then 0 else if A i = two x then 1 else 0)]
  congr 1
  · cases b <;> simp [freq]
  · apply sum_congr rfl
    intro x _
    by_cases h : t = x <;> simp [h,freq]

lemma basis {n : ℕ} (c : T → ℕ) (hn : 0 < n) (hc : ∀ t, c t < n)
    (val : Bool → Fin n → D → ℝ) :
    ∃ b C, ∃ M : Market (val b) C,
      (∀ t, ∑ i, extras b (M.A i) t = c t) ∧
      (∀ t, ¬ Bad M t) ∧
      (C none = 0 ∨ (b = false ∧ ∀ t, C (two t) = 0) ∨ (b = true ∧ ∀ t, C (one t) = 0)) := by
  by_cases l : (∑ t, c t) ≤ n
  · obtain ⟨M⟩ := market (val false) (menu (n - ∑ t, c t) c 0) (by rw [total]; simp; omega)
    refine ⟨false,_,M,?_,fun t h => (lt_irrefl 0) h.1,Or.inr (Or.inl ⟨rfl,fun _ => rfl⟩)⟩
    intro t
    simp [count_extras,M.num,one,two,menu]
  by_cases h : 2*n ≤ ∑ t, c t
  · let q := fun t => n - c t
    have a := hc 0
    have d := hc 1
    have e := hc 2
    have hb : (∑ t, q t) + (∑ t, c t) = 3*n := by
      simp only [Fin.sum_univ_three,q]
      omega
    have h3 := hc
    have orig := h
    rw [Fin.sum_univ_three] at h
    obtain ⟨M⟩ := market (val true) (menu ((∑ t, c t) - 2*n) 0 q) (by
      rw [total]; simp only [Fin.sum_univ_three,Pi.zero_apply,q]; omega)
    refine ⟨true,_,M,?_,?_,Or.inr (Or.inr ⟨rfl,fun _ => rfl⟩)⟩
    · intro t
      rw [count_extras]
      simp only [M.num,menu,one,two,Pi.zero_apply,if_true]
      have add : (∑ i, if t = i then 0 else q i) + q t = ∑ i, q i := by
        have hq : q t = ∑ i, if t = i then q i else 0 := by simp
        conv_lhs => rhs; rw [hq]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases he : t = i <;> simp [he]
      have tq : q t + c t = n := by unfold q; have := h3 t; omega
      simp only [Fin.sum_univ_three] at hb add ⊢
      omega
    · rintro t ⟨_,i,hi,_⟩
      have eq := M.mem i
      rw [hi] at eq
      exact lt_irrefl 0 eq
  obtain ⟨P,Q,k,pq,bal,rep⟩ := split_counts n hn c hc (le_of_not_ge l) (le_of_not_ge h)
  obtain ⟨z,hz,M,ok⟩ := choose_market (val false) P Q k pq bal
  refine ⟨false,_,M,?_,ok,Or.inl rfl⟩
  intro t
  rw [count_extras]
  simp only [M.num,Bool.false_eq_true,if_false,zero_add,one,two,menu,Pi.add_apply]
  exact rep z hz t

lemma compare : ∀ (b : Bool) (d e : D),
    ((d ≠ none ∧ e ≠ none) ∨ (b = false ∧ ∀ t, e ≠ two t) ∨ (b = true ∧ ∀ t, d ≠ one t)) →
    (∀ a, extras b e a ≤ extras b d a) ∨
    (∃ t, 0 < extras b e t ∧ ∀ a, extras b e a - (if a = t then 1 else 0) ≤ extras b d a) ∨
    (∃ x, d = one x ∧ e = two x) := by
  intro b d e
  fin_cases d <;> fin_cases e <;> revert b <;> decide +kernel

lemma split_pair : ∀ (b : Bool) (x y : T), y ≠ x →
    ∃ t, 0 < extras b (two x) t ∧ ∀ a,
      extras b (two x) a - (if a = t then 1 else 0) = extras b (one y) a := by decide

end ThreeTypes

namespace ThreeTypes
open Finset
variable {n m : ℕ}
def counts (d : Fin m → T) (S : Finset (Fin m)) (t : T) :=
  (S.filter fun g => d g = t).card

noncomputable def value (d : Fin m → T) (v : Fin n → Finset (Fin m) → ℝ)
    (i : Fin n) (p : T → ℕ) : ℝ := by
  classical
  exact if h : ∃ S, counts d S = p then v i h.choose else 0

lemma read_value (d : Fin m → T) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i S R, (∀ t, counts d S t ≤ counts d R t) → v i S ≤ v i R)
    (i : Fin n) (S : Finset (Fin m)) {p : T → ℕ} (h : ∀ t, counts d S t = p t) :
    value d v i p = v i S := by
  have hh : ∃ U, counts d U = p := ⟨S,funext h⟩
  unfold value
  rw [dif_pos hh]
  exact le_antisymm (hv i _ _ (fun t => by rw [hh.choose_spec,h]))
    (hv i _ _ (fun t => by rw [hh.choose_spec,h]))

lemma finish (d : Fin m → T) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i S R, (∀ t, counts d S t ≤ counts d R t) → v i S ≤ v i R)
    (f : T → ℕ) (b : Bool) (C : D → ℕ)
    (M : Market (fun i x => value d v i (f + extras b x)) C)
    (rep : ∀ t, (∑ i, (f t + extras b (M.A i) t)) = (univ.filter fun g => d g = t).card)
    (good : ∀ t, ¬Bad M t)
    (supp : C none = 0 ∨ (b = false ∧ ∀ t, C (two t) = 0) ∨
      (b = true ∧ ∀ t, C (one t) = 0)) (hn : 0 < n) :
    ∃ A, allocation_is_efc 1 v A ∧ allocation_is_envy_freeable v A := by
  obtain ⟨A,hA⟩ := realize d (fun i => f + extras b (M.A i)) rep
  have cn (i t) : counts d (allocation_bundle A i) t = f t + extras b (M.A i) t := hA i t
  have mv (i j) : value d v i (f + extras b (M.A j)) = v i (allocation_bundle A j) :=
    read_value d v hv i _ (hA j)
  refine ⟨A,(allocation_is_efc_one_iff v A).mpr ?_,?_⟩
  · intro i j
    have allowed : (M.A i ≠ none ∧ M.A j ≠ none) ∨
        (b = false ∧ ∀ t, M.A j ≠ two t) ∨ (b = true ∧ ∀ t, M.A i ≠ one t) := by
      have pos (a) (x : D) (e : C x = 0) : M.A a ≠ x :=
        fun k => (ne_of_gt (M.mem a)) ((congrArg C k).trans e)
      rcases supp with h|⟨h,e⟩|⟨h,e⟩
      · exact Or.inl ⟨pos i _ h,pos j _ h⟩
      · exact Or.inr (Or.inl ⟨h,fun a => pos j _ (e a)⟩)
      · exact Or.inr (Or.inr ⟨h,fun a => pos i _ (e a)⟩)
    have cut (t : T) (ht : 0 < extras b (M.A j) t) :
        ∃ g ∈ allocation_bundle A j, ∀ a, counts d ((allocation_bundle A j).erase g) a =
          f a + (extras b (M.A j) a - (if a = t then 1 else 0)) := by
      have ht' : 0 < counts d (allocation_bundle A j) t := by rw [cn]; omega
      obtain ⟨g,hg,eq⟩ := trim d (allocation_bundle A j) t ht'
      refine ⟨g,hg,fun a => ?_⟩
      have z : counts d ((allocation_bundle A j).erase g) a =
          counts d (allocation_bundle A j) a - (if a = t then 1 else 0) := eq a
      rw [z,cn]
      by_cases h : a = t
      · subst a; rw [if_pos rfl]; omega
      simp [h]
    rcases compare b _ _ allowed with h|⟨t,ht,hdom⟩|⟨x,hx,hy⟩
    · left; exact hv _ _ _ (fun a => by rw [cn,cn]; exact Nat.add_le_add_left (h a) _)
    · obtain ⟨g,hg,eq⟩ := cut t ht
      exact Or.inr ⟨g,hg,hv _ _ _ (fun a => by rw [eq,cn]; exact Nat.add_le_add_left (hdom a) _)⟩
    · have no : ¬ Worst (fun i d' => value d v i (f + extras b d')) i x := by
        intro h
        exact good x ⟨by rw [← hy]; exact M.mem j,i,hx,h⟩
      unfold Worst at no
      push Not at no
      obtain ⟨y,ne,le⟩ := no
      obtain ⟨t,ht,hdom⟩ := split_pair b x y ne
      rw [← hy] at ht hdom
      obtain ⟨g,hg,eq⟩ := cut t ht
      have exactY : ∀ a, counts d ((allocation_bundle A j).erase g) a =
          (f + extras b (one y)) a := by
        intro a
        rw [eq,Pi.add_apply]
        exact congrArg (f a + ·) (hdom a)
      right
      refine ⟨g,hg,?_⟩
      rw [← mv i i,hx,← read_value d v hv i _ exactY]
      exact le
  · haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨k,_,hk⟩ := exists_min_image univ M.p univ_nonempty
    refine ⟨fun i => M.p i - M.p k, fun i => sub_nonneg.mpr (hk i (mem_univ _)),?_⟩
    intro i j
    rw [← mv i j,← mv i i]
    linarith only [M.paid i j]

end ThreeTypes

theorem three_good_types_ef1_envy_freeable {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) (d : Fin m → Fin 3)
    (hv : ∀ i S R, (∀ t, (S.filter fun g => d g = t).card ≤
      (R.filter fun g => d g = t).card) → v i S ≤ v i R) :
    ∃ A : Fin m → Fin n, allocation_is_efc 1 v A ∧ allocation_is_envy_freeable v A := by
  let size := fun t => (Finset.univ.filter fun g => d g = t).card
  let f := fun t => size t / n
  let c := fun t => size t % n
  obtain ⟨b,C,M,tot,ok,supp⟩ := ThreeTypes.basis c hn (fun t => Nat.mod_lt _ hn)
    (fun b i x => ThreeTypes.value d v i (f + ThreeTypes.extras b x))
  refine ThreeTypes.finish d v hv f b C M ?_ ok supp hn
  intro t
  rw [Finset.sum_add_distrib,tot,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,add_comm]
  exact Nat.mod_add_div (size t) n
