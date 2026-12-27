import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSparseProposals
import AFTD.Kb.GameTheoryEconomics.MmsSparseBidPacking
import AFTD.Kb.GameTheoryEconomics.MmsBudgetClassLaw
import AFTD.Kb.GameTheoryEconomics.MmsLinearBidPacking
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking

/-!
# mms_sparse_bilateral_packing

Topic: fair_division   Node: 03970937293b

Provenance: helper lemma. OP-4106, IN-2811. Helper for mms_sparse_permutation, using the plan and constants from IN-2760 in state/campaigns/subadditive_half_mms/permutation.md, experiments 78997 and 79711. Adapted from the two tiers in mms_sparse_box_escape and mms_sparse_bid_packing.

Each of n rows and n columns has its own n pairwise disjoint cells with monotone acceptance predicates. Each cut of a cell has an accepted side. Suppose each good occurs at at most 2s vertices, n ≥ 10^22 and 10^22 s ≤ n. A perfect matching admits pairwise disjoint bundles, one for each edge. Each bundle lies in the cell indexed by the opposite endpoint and is accepted by that cell at one of its two ends. The two ends may specify different cells and predicates.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 2200
namespace MmsBilateral
open Finset MmsBids
open scoped Classical
noncomputable section

lemma trial_ind_sum {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∑ i, ind (P i)) = ((univ.filter P).card : ℝ) := by
  rw [Finset.natCast_card_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i <;> simp [ind,h]

lemma law {m n : ℕ} (L b : ℕ) (hn : 0 < n) (bp : 0 < b)
    (W : Fin n → Finset (Fin m) → Prop) (C : Fin n → Finset (Fin m))
    (mono : ∀ j S T, S ⊆ T → W j S → W j T)
    (hc : Pairwise fun i j => Disjoint (C i) (C j))
    (cut : ∀ j S, W j (C j ∩ S) ∨ W j (C j \ S)) :
    ∃ (p : (Fin n × (Fin m → Fin (L+2))) → ℝ)
      (f : (Fin n × (Fin m → Fin (L+2))) → Fin m → Fin (L+2)),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ Y : Finset (Fin n), (∑ x, p x * ind (x.1 ∈ Y)) ≤ (Y.card : ℝ)/n) ∧
      (∀ x, cost (f x) ≤ ((b+m : ℕ) : ℝ)) ∧
      ∀ y : Fin m → Fin (L+1), cost y ≤ (n : ℝ)*b*(1/15 : ℝ) →
        (∑ x, p x * ind (¬ W x.1 (C x.1 ∩ (univ.filter fun e => (y e:ℕ) < f x e)))) ≤ 1/15 := by
  let W' (j : Fin n) (S : Finset (Fin m)) := W j (C j ∩ S)
  have mono' (j S T) (h : S ⊆ T) : W' j S → W' j T :=
    mono j _ _ (inter_subset_inter (Subset.refl _) h)
  have cut' (j S) : W' j (C j ∩ S) ∨ W' j (C j \ S) := by
    unfold W'
    rw [inter_eq_right.mpr (show C j ∩ S ⊆ C j from inter_subset_left),
      inter_eq_right.mpr (show C j \ S ⊆ C j from sdiff_subset)]
    exact cut j S
  choose q q0 q1 qc qm using fun j =>
    mms_budget_class_law L b (W' j) (C j) (mono' j) (cut' j)
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have bp' : (0 : ℝ) < b := by exact_mod_cast bp
  let X := Fin m → Fin (L+2)
  let p (t : Fin n × X) := q t.1 t.2 / n
  let f (t : Fin n × X) := if q t.1 t.2 = 0 then (0 : X) else t.2
  have moment (g : Fin n → X → ℝ) :
      (∑ t, p t * g t.1 (f t)) = (∑ j, ∑ x, q j x * g j x) / n := by
    rw [Fintype.sum_prod_type]
    simp only [p,div_mul_eq_mul_div,← sum_div]
    congr 1
    refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
    by_cases h : q j x = 0 <;> simp [f,h]
  refine ⟨p,f,fun t => div_nonneg (q0 _ _) np.le,?_,?_,?_,?_⟩
  · simpa [q1,np.ne'] using moment (fun _ _ => 1)
  · intro Y
    refine le_of_eq ((moment (fun j _ => ind (j ∈ Y))).trans ?_)
    simp only [← sum_mul,q1,one_mul]
    rw [trial_ind_sum (fun j => j ∈ Y),filter_mem_eq_inter,univ_inter]
  · intro t
    unfold f
    split
    · simp [cost,X]; positivity
    · rename_i h
      simpa only [Nat.cast_add,Fintype.card_fin] using qc t.1 t.2 h
  · intro y hy
    refine le_trans (moment (fun j x =>
      ind (¬ W' j (univ.filter fun e => (y e : ℕ) < x e)))).le ?_
    have hh := ((sum_le_sum fun j _ => qm j y).trans (MmsBudgetPlay.price_sum hc y)).trans hy
    rw [← mul_sum] at hh
    apply le_of_mul_le_mul_left _ (mul_pos np bp')
    refine le_trans (le_of_eq ?_) hh
    field_simp

lemma action {Y : Type} [Fintype Y] (p : Y → ℝ) (p0 : ∀ x, 0 ≤ p x)
    (pn : ∑ x, p x = 1) (D : Y → Prop) (hd : (∑ y, p y * ind (¬ D y)) ≤ 1/15) :
    (∑ x : Fin 200 → Y, (∏ t, p (x t)) *
      ind ((univ.filter fun t => D (x t)).card < 180)) ≤ 2/3 := by
  have one (t : Fin 200) :
      (∑ x : Fin 200 → Y, (∏ r, p (x r)) * ind (¬ D (x t))) ≤ 1/15 := by
    refine MmsBids.resample (fun _ : Fin 200 => p) (fun _ => p0) (fun _ => pn)
      t (fun x => ind (¬ D (x t))) _ ?_
    intro x
    simpa only [Function.update_self] using hd
  have point (x : Fin 200 → Y) :
      ind ((univ.filter fun t => D (x t)).card < 180) * 20 ≤ ∑ t, ind (¬ D (x t)) := by
    rw [trial_ind_sum (fun t => ¬ D (x t))]
    by_cases h : (univ.filter fun t => D (x t)).card < 180
    · rw [ind_true h,one_mul]
      have count := Finset.card_filter_add_card_filter_not (s:=univ) (fun t => D (x t))
      rw [card_univ,Fintype.card_fin] at count
      exact_mod_cast (show 20 ≤ (univ.filter fun t => ¬ D (x t)).card by omega)
    · simp [ind,h]
  have bound :
      (∑ x : Fin 200 → Y, (∏ r, p (x r)) *
        ind ((univ.filter fun t => D (x t)).card < 180)) * 20 ≤
      ∑ _t : Fin 200, (1/15 : ℝ) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ x : Fin 200 → Y, (∏ r, p (x r)) * ∑ t, ind (¬ D (x t)) := by
        refine sum_le_sum fun x _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (point x) (prod_nonneg fun _ _ => p0 _)
      _ = ∑ t, ∑ x : Fin 200 → Y, (∏ r, p (x r)) * ind (¬ D (x t)) := by
        simp only [mul_sum]
        rw [sum_comm]
      _ ≤ _ := sum_le_sum fun t _ => one t
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  linarith only [bound]

end
end MmsBilateral

set_option maxHeartbeats 1600000
set_option maxRecDepth 2200
namespace MmsBilateral
open Finset MmsBids
open scoped Classical
noncomputable section
variable {X : Type} {m n L K T s b : ℕ}

def budget (b : ℕ) (a : Bool) : ℕ := if a then 10000000*b else b

lemma shieldMenu {N : ℕ} (f : Fin n → X → Fin 200 → Fin m → Fin (L+2))
    (hf : ∀ j x t, cost (f j x t) ≤ (K : ℝ))
    (U : Fin n → Finset X) (hu : (∑ j, (U j).card) ≤ N) :
    ∃ z : Fin m → ℕ, (∑ e, z e) ≤ N*200*K ∧
      ∀ j, ∀ x ∈ U j, ∀ t e, (f j x t e : ℕ) ≤ z e := by
  let D (j : Fin n) := U j ×ˢ (univ : Finset (Fin 200))
  have hs : (∑ j, (D j).card) ≤ N * 200 := by
    simp only [D,card_product,card_univ,Fintype.card_fin,← sum_mul]
    exact Nat.mul_le_mul_right _ hu
  obtain ⟨z,hz,zge⟩ := MmsSparseBids.menu
    (fun j (u : X × Fin 200) => f j u.1 u.2) (fun j u => hf j u.1 u.2) D hs
  exact ⟨z,hz,fun j x hx t e => zge j (x,t) (mem_product.mpr ⟨hx,mem_univ _⟩) e⟩

lemma heavy (hn : 0 < n) (hk : 0 < K) (R : Fin (n+n) → Finset (Fin m))
    (sparse : ∀ e, (univ.filter fun i => e ∈ R i).card ≤ 2*s)
    (z : Fin m → ℕ) (hz : (∑ e, z e) ≤ 64000*n*K) :
    ∃ H : Finset (Fin (n+n)), H.card ≤ 4096000*s ∧
      ∀ i, i ∉ H → 32 * (∑ e ∈ R i, z e) ≤ n*K := by
  let t (i : Fin (n+n)) := ∑ e ∈ R i, z e
  let H := univ.filter fun i => n*K < 32 * t i
  have tsum : ∑ i, t i ≤ 2*s * (64000*n*K) := by
    have eq (i : Fin (n+n)) : t i = ∑ e, if e ∈ R i then z e else 0 := by
      rw [← sum_filter]
      simp [t]
    simp only [eq]
    rw [sum_comm]
    refine le_trans ?_ (Nat.mul_le_mul_left (2*s) hz)
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (sparse e)
  refine ⟨H,?_,fun i hi => le_of_not_gt fun a => hi (mem_filter.mpr ⟨mem_univ _,a⟩)⟩
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hn hk)
  calc
    H.card * (n*K) = ∑ _i ∈ H, n*K := by simp [smul_eq_mul]
    _ ≤ ∑ i ∈ H, 32 * t i := sum_le_sum fun i hi => ((mem_filter.mp hi).2).le
    _ ≤ ∑ i, 32 * t i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 32 * ∑ i, t i := (mul_sum _ _ _).symm
    _ ≤ 32 * (2*s * (64000*n*K)) := Nat.mul_le_mul_left _ tsum
    _ = 4096000*s * (n*K) := by ring

lemma numbers {r u v : ℕ} (lo : 1000000000000*T ≤ n) (hb : 10*m ≤ b)
    (a : Bool) (hr : r ≤ 64000*n*(b+m)) (ha : a = true ∨ 32*r ≤ n*(b+m))
    (hu : u ≤ 320*T*200*(b+m)) (hv : v ≤ 2*T*200*(10000000*(b+m))) :
    r + u + v ≤ 65000*n*(b+m) ∧ 15*(r+u+v) ≤ n*budget b a := by
  have extra : 200*(u+v) ≤ n*(b+m) := by
    calc
      _ ≤ 200*(320*T*200*(b+m) + 2*T*200*(10000000*(b+m))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hu hv)
      _ = 800012800000*(T*(b+m)) := by ring
      _ ≤ 1000000000000*(T*(b+m)) := Nat.mul_le_mul_right _ (by decide)
      _ = 1000000000000*T*(b+m) := by ring
      _ ≤ n*(b+m) := Nat.mul_le_mul_right _ lo
  have km : 10*(n*(b+m)) ≤ 11*(n*b) := by
    have h := Nat.mul_le_mul_left n hb
    rw [show n*(10*m) = 10*(n*m) by ring] at h
    rw [Nat.mul_add n b m]
    omega
  rw [Nat.mul_assoc 64000] at hr
  rw [Nat.mul_assoc 65000]
  cases a
  · have hr' := ha.resolve_left (by decide)
    change _ ∧ 15*(r+u+v) ≤ n*b
    omega
  · change _ ∧ 15*(r+u+v) ≤ n*(10000000*b)
    rw [show n*(10000000*b) = 10000000*(n*b) by ring]
    omega

lemma shield (hn : 0 < n) (lo : 1000000000000*T ≤ n) (bp : 0 < b) (hb : 10*m ≤ b)
    (hL : 65000*n*(b+m) ≤ L) (R : Fin (n+n) → Finset (Fin m))
    (sparse : ∀ e, (univ.filter fun i => e ∈ R i).card ≤ 2*s)
    (f : Fin (n+n) → Bool → X → Fin 200 → Fin m → Fin (L+2))
    (hf : ∀ j a x t, cost (f j a x t) ≤ ((budget b a + m : ℕ) : ℝ))
    (w : Fin (n+n) → Fin 160 → X) :
    ∃ H : Finset (Fin (n+n)), H.card ≤ 4096000*s ∧
      ∀ i a, (a = true ∨ i ∉ H) → ∀ U V : Fin (n+n) → Finset X,
      (∑ j, (U j).card) ≤ 320*T → (∑ j, (V j).card) ≤ 2*T →
      ∃ y : Fin m → Fin (L+1), cost y ≤ (n : ℝ)*budget b a * (1/15 : ℝ) ∧
       ∀ j (c : Bool) x, (if c then x ∈ V j else (x ∈ U j ∨ ∃ k, x = w j k)) →
         ∀ t, ∀ e ∈ R i, (f j c x t e : ℕ) ≤ y e := by
  let P (j : Fin (n+n)) := univ.image (w j)
  have size (j) : (P j).card ≤ 160 := card_image_le.trans (by simp)
  have total : (∑ j, (P j).card) ≤ 320*n := by
    refine le_trans (sum_le_sum (s:=univ) (fun j _ => size j)) ?_
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  have cheap (j x t) : cost (f j false x t) ≤ ((b+m : ℕ) : ℝ) := hf j false x t
  have dear (j x t) : cost (f j true x t) ≤ ((10000000*(b+m) : ℕ) : ℝ) := by
    refine le_trans (hf j true x t) ?_
    exact_mod_cast (show budget b true + m ≤ 10000000*(b+m) by simp [budget]; omega)
  obtain ⟨z,hz,zge⟩ := shieldMenu (fun j => f j false) cheap P total
  rw [show 320*n*200 = 64000*n by ring] at hz
  obtain ⟨H,hH,light⟩ := heavy hn (Nat.add_pos_left bp m) R sparse z hz
  refine ⟨H,hH,fun i a ha U V hU hV => ?_⟩
  obtain ⟨u,hu,uge⟩ := shieldMenu (fun j => f j false) cheap U hU
  obtain ⟨v,hv,vge⟩ := shieldMenu (fun j => f j true) dear V hV
  let r := ∑ e ∈ R i, z e
  have hr : r ≤ 64000*n*(b+m) := le_trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) hz
  have ha' : a = true ∨ 32*r ≤ n*(b+m) := ha.imp_right (light i)
  let Y (e : Fin m) := (if e ∈ R i then z e else 0) + u e + v e
  have eq : ∑ e, Y e = r + (∑ e, u e) + (∑ e, v e) := by
    simp only [Y,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,r]
  obtain ⟨h1,h2⟩ := numbers lo hb a hr ha' hu hv
  rw [← eq] at h1 h2
  have bound (e : Fin m) : Y e ≤ L :=
    (single_le_sum (f:=Y) (fun _ _ => Nat.zero_le _) (mem_univ e)).trans (h1.trans hL)
  refine ⟨fun e => ⟨Y e,Nat.lt_succ_iff.mpr (bound e)⟩,?_,fun j c x hx t e he => ?_⟩
  · change (∑ e, (Y e : ℝ)) ≤ (n : ℝ) * budget b a * (1/15:ℝ)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num),mul_comm _ (15:ℝ)]
    exact_mod_cast h2
  · change (f j c x t e : ℕ) ≤ Y e
    simp only [Y,if_pos he]
    cases c
    · change x ∈ U j ∨ ∃ k, x = w j k at hx
      rcases hx with hx|⟨k,rfl⟩
      · exact (uge j x hx t e).trans (by omega)
      · have hmem : w j k ∈ P j := mem_image.mpr ⟨k,mem_univ _,rfl⟩
        exact (zge j _ hmem t e).trans (by omega)
    · exact (vge j x hx t e).trans (by omega)

end
end MmsBilateral

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 2500 in
open Finset MmsBids MmsBilateral MmsProposals in
theorem mms_sparse_bilateral_packing {m n s : ℕ} (hn : 10000000000000000000000 ≤ n)
    (hs : 10000000000000000000000*s ≤ n)
    (C : Fin (n+n) → Fin n → Finset (Fin m))
    (W : Fin (n+n) → Fin n → Finset (Fin m) → Prop)
    (hc : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (sparse : ∀ e, (univ.filter fun i => ∃ j, e ∈ C i j).card ≤ 2*s)
    (mono : ∀ i j S T, S ⊆ T → W i j S → W i j T)
    (cut : ∀ i j S, W i j (C i j ∩ S) ∨ W i j (C i j \ S)) :
    ∃ (σ : Equiv.Perm (Fin n)) (A : Fin n → Finset (Fin m)),
      (∀ i, (A i ⊆ C (row i) (σ i) ∧ W (row i) (σ i) (A i)) ∨
        (A i ⊆ C (col (σ i)) i ∧ W (col (σ i)) i (A i))) ∧
        Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  let T := n / 1000000000000
  have ht : 100 ≤ T := by unfold T; omega
  have htn : T ≤ n := by unfold T; omega
  have hi : n+n ≤ 4000000000000*T := by unfold T; omega
  have hs' : 2621440000*s ≤ T := by unfold T; omega
  have lo : 1000000000000*T ≤ n := by unfold T; omega
  have hn' : 0 < n := by omega
  let b := 10*(m+1)
  have bp : 0 < b := by unfold b; omega
  have hb : 10*m ≤ b := by unfold b; omega
  have ba (a) : 0 < budget b a := by cases a <;> simp [budget,b]
  let L := 65000*n*(b+m)
  let R (i : Fin (n+n)) := univ.biUnion (C i)
  have inc (i k) : C i k ⊆ R i := fun e he => mem_biUnion.mpr ⟨k,mem_univ _,he⟩
  have sp (e : Fin m) : (univ.filter fun i => e ∈ R i).card ≤ 2*s := by
    simpa only [R,mem_biUnion,mem_univ,true_and] using sparse e
  choose p f p0 pn pd pc pm using fun i a =>
    MmsBilateral.law L (budget b a) hn' (ba a) (W i) (C i) (mono i) (hc i) (cut i)
  let Y := Fin n × (Fin m → Fin (L+2))
  let d (y : Y) := y.1
  let bid (z : Play n Y) (i : Fin (n+n)) (t : Fin 200) := f i (z i).1 ((z i).2 t)
  let cell (z : Play n Y) (i : Fin (n+n)) (t : Fin 200) := d ((z i).2 t)
  let A (z : Play n Y) (i : Fin (n+n)) (t : Fin 200) :=
    C i (cell z i t) ∩ (univ.filter fun e => ∀ j, j ≠ i → ∀ u, bid z j u e < bid z i t e)
  let G (i : Fin (n+n)) (z : Play n Y) (t : Fin 200) := W i (cell z i t) (A z i t)
  suffices ∃ (z : Play n Y) (σ : Equiv.Perm (Fin n)), ∀ i,
      (∃ t, G (row i) z t ∧ cell z (row i) t = σ i) ∨
      (∃ t, G (col (σ i)) z t ∧ cell z (col (σ i)) t = i) by
    obtain ⟨z,σ,hz⟩ := this
    have sel (i : Fin n) : ∃ j t, G j z t ∧
        ((j = row i ∧ cell z j t = σ i) ∨ (j = col (σ i) ∧ cell z j t = i)) := by
      rcases hz i with ⟨t,g,e⟩|⟨t,g,e⟩
      · exact ⟨_,t,g,.inl ⟨rfl,e⟩⟩
      · exact ⟨_,t,g,.inr ⟨rfl,e⟩⟩
    choose j t win index using sel
    have inj : Function.Injective j := by
      intro i k h
      rcases index i with ⟨a,_⟩|⟨a,_⟩ <;> rcases index k with ⟨c,_⟩|⟨c,_⟩ <;> rw [a,c] at h
      · exact row_inj h
      · exact (apart _ _ h).elim
      · exact (apart _ _ h.symm).elim
      · exact σ.injective (col_inj h)
    refine ⟨σ,fun i => A z (j i) (t i),fun i => ?_,fun i k ne => disjoint_left.mpr ?_⟩
    · have ok : A z (j i) (t i) ⊆ C (j i) (cell z (j i) (t i)) ∧
          W (j i) (cell z (j i) (t i)) (A z (j i) (t i)) := ⟨inter_subset_left,win i⟩
      rcases index i with ⟨a,c⟩|⟨a,c⟩
      · left; rw [c] at ok; rw [← a]; exact ok
      · right; rw [c] at ok; rw [← a]; exact ok
    · intro e u v
      have jk : j i ≠ j k := fun a => ne (inj a)
      exact absurd ((mem_filter.mp (mem_inter.mp u).2).2 _ jk.symm (t k))
        (not_lt.mpr ((mem_filter.mp (mem_inter.mp v).2).2 _ jk (t i)).le)
  apply mms_sparse_proposals (by omega) ht htn hi hs' d p p0 pn pd G
  intro w
  obtain ⟨H,hH,hY⟩ := shield hn' lo bp hb (le_refl L) R sp
    (fun i a (x : Act Y) t => f i a (x t)) (fun i a x t => pc i a _) w
  refine ⟨H,hH,fun i a ha U V hU hV => ?_⟩
  obtain ⟨y,hy,yge⟩ := hY i a ha U V hU hV
  let D (x : Y) := W i (d x) (C i (d x) ∩ (univ.filter fun e => (y e:ℕ) < f i a x e))
  refine ⟨fun x => (univ.filter fun t => D (x t)).card < 180,
    MmsBilateral.action (p i a) (p0 i a) (pn i a) D (pm i a y hy),fun z hz za hz' => ?_⟩
  refine lt_of_le_of_lt (card_le_card ?_) hz
  intro t ht'
  refine mem_filter.mpr ⟨mem_univ _, mono i _ _ _ ?_ (mem_filter.mp ht').2⟩
  intro e he
  obtain ⟨hc',hbid⟩ := mem_inter.mp he
  obtain ⟨hu,hlt⟩ := mem_filter.mp hbid
  refine mem_inter.mpr ⟨hc',mem_filter.mpr ⟨hu,fun j ne u => ?_⟩⟩
  unfold bid
  rw [za]
  exact Fin.lt_def.mpr ((yge j (z j).1 (z j).2 (hz' j ne) u e (inc i _ hc')).trans_lt hlt)
