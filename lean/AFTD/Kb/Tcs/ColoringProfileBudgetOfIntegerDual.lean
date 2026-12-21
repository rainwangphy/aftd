import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIntegerResidual
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_budget_of_integer_dual

Topic: information   Node: 02e0345c0129

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Suppose a family F consists of t distinct c-element rows in Fin q, z>0, cz<1 and the scalar dual test coloring_profile_integer_dual_test t c z holds. Assume some letter occurs in at least two but fewer than t rows. Divide z by the product of one minus z times the number of nonshared letters in each incident row to obtain p(x) on shared letters, those present in at least two rows. Let D(x) be the total price of shared letters with no row in common with x. Then Σ p(x)φ(D(x)) over shared letters is strictly below 1, where φ(d)=(1−exp(−d))/d for d≠0 and φ(0)=1.
-/

open Finset in
theorem coloring_profile_budget_of_integer_dual
    {t c q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hz : 0 < z) (hcz : c*z < 1)
    (htest : coloring_profile_integer_dual_test t c z)
    (hproper : ∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t) :
    let B (x : Fin q) := F.filter (fun I => x ∈ I)
    let L := univ.filter (fun x => 2 ≤ (B x).card)
    let S := univ \ L
    let p (x : Fin q) := z / ∏ I ∈ B x, (1 - ((S ∩ I).card : ℝ)*z)
    (∑ x ∈ L, p x * (let d := ∑ y ∈ L \ (B x).biUnion id, p y
                     if d = 0 then 1 else (1-Real.exp (-d))/d)) < 1 := by
  classical
  intro B L S p
  let K := L.filter (fun x => B x = F)
  let A := L \ K
  have hsub (x) : B x ⊆ F := filter_subset ..
  have hk (I) (hi : I ∈ F) : K ⊆ I := by
    intro x hx
    have hxB : B x = F := (mem_filter.mp hx).2
    exact (mem_filter.mp (show I ∈ B x by rw [hxB]; exact hi)).2
  have ha (x) (hx : x ∈ A) : 2 ≤ (B x).card ∧ (B x).card < t := by
    obtain ⟨hxL,hxK⟩ := mem_sdiff.mp hx
    refine ⟨(mem_filter.mp hxL).2,lt_of_not_ge fun hh => ?_⟩
    exact hxK (mem_filter.mpr ⟨hxL,eq_of_subset_of_card_le (hsub x) (hcard.le.trans hh)⟩)
  have hne : A.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := hproper
    have hh : (B x).card < t := hx'
    exact ⟨x,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,
      fun hn => hh.ne (congrArg card (mem_filter.mp hn).2 |>.trans hcard)⟩⟩
  have hiff (I) (hi : I ∈ F) (x) : I ∈ B x ↔ x ∈ I :=
    mem_filter.trans (and_iff_right hi)
  have hkL : K ⊆ L := filter_subset ..
  have hparts (I) (hi : I ∈ F) :
      (S ∩ I).card + (A.filter (fun x => I ∈ B x)).card + K.card = c := by
    have he1 : S ∩ I = I \ L := by ext x; simp [S,and_comm]
    have he2 : A.filter (fun x => I ∈ B x) = (I ∩ L) \ K := by
      ext x
      simp only [A,mem_filter,mem_sdiff,mem_inter,hiff I hi]
      tauto
    have he3 : (I ∩ L) ∩ K = K := inter_eq_right.mpr (subset_inter (hk I hi) hkL)
    rw [he1,he2]
    have hc := hsize I hi
    have hl := card_inter_add_card_sdiff I L
    have hr := card_inter_add_card_sdiff (I ∩ L) K
    rw [he3] at hr
    omega
  have hkc : K.card < c := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨I,hi⟩ := card_pos.mp (show 0 < (B x).card from lt_of_lt_of_le (by decide) (ha x hx).1)
    have h1 := hparts I (hsub x hi)
    have h2 : 0 < (A.filter (fun x => I ∈ B x)).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩
    omega
  let s := 1-((c : ℝ)-K.card)*z
  let d (I : Finset (Fin q)) := 1-((S ∩ I).card : ℝ)*z
  have hd (I) (hi : I ∈ F) :
      s + ((A.filter (fun x => I ∈ B x)).card : ℝ)*z = d I := by
    have hh : ((S ∩ I).card : ℝ)+(A.filter (fun x => I ∈ B x)).card+K.card = c := by
      exact_mod_cast hparts I hi
    unfold s d
    linarith only [congrArg (fun x : ℝ => x*z) hh]
  have hdp (I) (hi : I ∈ F) : 0 < d I := by
    have h1 : ((S ∩ I).card : ℝ) ≤ c := by
      exact_mod_cast (card_le_card inter_subset_right).trans (hsize _ hi).le
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right h1 hz.le).trans_lt hcz)
  have hp (x) : 0 < p x := div_pos hz (prod_pos fun i hi => hdp i (hsub x hi))
  have heq (x) (hx : x ∈ L) :
      L \ (B x).biUnion id = A.filter (fun y => Disjoint (B x) (B y)) := by
    have hx2 : 2 ≤ (B x).card := (mem_filter.mp hx).2
    obtain ⟨I,hi⟩ := card_pos.mp (show 0 < (B x).card by omega)
    ext y
    have hoff : y ∉ (B x).biUnion id ↔ Disjoint (B x) (B y) := by
      rw [disjoint_left]
      exact ⟨fun h J hj hyj => h (mem_biUnion.mpr ⟨J,hj,(mem_filter.mp hyj).2⟩),fun h hu => by
        obtain ⟨J,hj,hyj⟩ := mem_biUnion.mp hu
        exact h hj (mem_filter.mpr ⟨hsub x hj,hyj⟩)⟩
    simp only [A,mem_filter,mem_sdiff]
    refine ⟨fun h => ⟨⟨h.1,fun hk' => ?_⟩,hoff.mp h.2⟩,fun h => ⟨h.1.1,hoff.mpr h.2⟩⟩
    exact h.2 (mem_biUnion.mpr ⟨I,hi,hk I (hsub x hi) hk'⟩)
  let Q (x) := ∑ y ∈ L \ (B x).biUnion id, p y
  have hc (x) (hx : x ∈ L) :
      (if Q x = 0 then (1 : ℝ) else (1-Real.exp (-(Q x)))/Q x) =
        ColoringHarmonic.phi (Q x) := by
    have h0 : 0 ≤ Q x := sum_nonneg fun y _ => (hp y).le
    rw [ColoringHarmonic.phi]
    exact if_congr ⟨fun h => h.le,fun h => le_antisymm h h0⟩ rfl rfl
  change (∑ x ∈ L, p x * (if Q x = 0 then (1 : ℝ) else (1-Real.exp (-(Q x)))/Q x)) < 1
  rw [sum_congr rfl (fun x hx => congrArg (fun y : ℝ => p x * y) (hc x hx)), ← sum_sdiff hkL,add_comm]
  have hK (x) (hx : x ∈ K) :
      p x * ColoringHarmonic.phi (Q x) = z / ∏ I ∈ F, d I := by
    have hb : B x = F := (mem_filter.mp hx).2
    have ht : A.filter (fun y => Disjoint (B x) (B y)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have h2 := (ha y (mem_filter.mp hy).1).1
      obtain ⟨J,hj⟩ := card_pos.mp (show 0 < (B y).card by omega)
      exact disjoint_left.mp (mem_filter.mp hy).2 (show J ∈ B x by rw [hb]; exact hsub y hj) hj
    have hq : Q x = 0 := by unfold Q; rw [heq x (hkL hx),ht,sum_empty]
    simp [p,d,hb,hq,ColoringHarmonic.phi]
  rw [sum_congr rfl hK,sum_const,nsmul_eq_mul,← mul_div_assoc]
  have hres := coloring_profile_integer_residual A B F hcard (fun x _ => hsub x) ha hkc hne
    (fun i hi => by have := hparts i hi; omega) hz hcz htest
  dsimp only at hres
  have hdprod (T) (hT : T ⊆ F) :
      (∏ i ∈ T, (s + ((A.filter (fun x => i ∈ B x)).card : ℝ)*z)) = ∏ i ∈ T, d i :=
    prod_congr rfl fun i hi => hd i (hT hi)
  rw [← hdprod F (Subset.refl _)]
  refine lt_of_eq_of_lt ?_ hres
  refine congrArg₂ (· + ·) rfl ?_
  apply sum_congr rfl
  intro x hx
  have hxL := (mem_sdiff.mp hx).1
  unfold Q
  rw [heq x hxL]
  have hp' : p = fun y => z / ∏ i ∈ B y, (s + ((A.filter (fun x => i ∈ B x)).card : ℝ)*z) := by
    funext y
    rw [hdprod _ (hsub y)]
  rw [hp']
