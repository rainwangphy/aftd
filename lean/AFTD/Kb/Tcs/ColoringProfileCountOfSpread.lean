import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileSpreadResidual
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_count_of_spread

Topic: information   Node: f926e92722f4

Provenance: helper lemma. Scalar certificates and sparse residual rows toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

In any t rows of size c with a proper shared letter, at z>0 and cz<1, assume the spread test or the integer core inequalities, t≥4 and the light row condition. The sum of shared prices times φ of z times the number of disjoint shared letters is strictly less than one. Light means either every row has proper shared load at most 1/(2t), or t(c−k)z≤1 for k common letters.
-/

open Finset in
def coloring_profile_light (t c : ℕ) {q : ℕ} (F : Finset (Finset (Fin q))) (z : ℝ) : Prop :=
  let b (x : Fin q) := (F.filter (fun I => x ∈ I)).card
  (∀ I ∈ F, 2*(t : ℝ)*(((I.filter (fun x => 2 ≤ b x ∧ b x < t)).card : ℝ)*z) ≤ 1) ∨
    (t : ℝ)*(((c : ℝ)-(univ.filter (fun x => b x = t)).card)*z) ≤ 1

open Finset in
theorem coloring_profile_count_of_spread
    {t c q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hz : 0 < z) (hcz : c*z < 1)
    (htest : coloring_profile_spread_test t c z ∨
      (4 ≤ t ∧ (∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) ∧
        coloring_profile_light t c F z))
    (hproper : ∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t) :
    let B (x : Fin q) := F.filter (fun I => x ∈ I)
    let L := univ.filter (fun x => 2 ≤ (B x).card)
    let S := univ \ L
    let p (x : Fin q) := z / ∏ I ∈ B x, (1 - ((S ∩ I).card : ℝ)*z)
    (∑ x ∈ L, p x * ColoringHarmonic.phi (((L \ (B x).biUnion id).card : ℝ)*z)) < 1 := by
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
  let Q (x) := ((L \ (B x).biUnion id).card : ℝ)*z
  rw [← sum_sdiff hkL,add_comm]
  have hK (x) (hx : x ∈ K) :
      p x * ColoringHarmonic.phi (Q x) = z / ∏ I ∈ F, d I := by
    have hb : B x = F := (mem_filter.mp hx).2
    have ht : A.filter (fun y => Disjoint (B x) (B y)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have h2 := (ha y (mem_filter.mp hy).1).1
      obtain ⟨J,hj⟩ := card_pos.mp (show 0 < (B y).card by omega)
      exact disjoint_left.mp (mem_filter.mp hy).2 (show J ∈ B x by rw [hb]; exact hsub y hj) hj
    have hq : Q x = 0 := by unfold Q; rw [heq x (hkL hx),ht]; simp
    simp [p,d,hb,hq,ColoringHarmonic.phi]
  rw [sum_congr rfl hK,sum_const,nsmul_eq_mul,← mul_div_assoc]
  have htest' : coloring_profile_spread_test t c z ∨
      (4 ≤ t ∧ (∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) ∧
       ((∀ i ∈ F, 2*(t : ℝ)*(((A.filter (fun y => i ∈ B y)).card : ℝ)*z) ≤ 1) ∨
          (t : ℝ)*(((c : ℝ)-K.card)*z) ≤ 1)) := by
    rcases htest with h|⟨ht,hcore,hl⟩
    · exact Or.inl h
    refine Or.inr ⟨ht,hcore,?_⟩
    have hc (y) : B y = F ↔ (B y).card = t := by
      constructor
      · intro he; rw [he,hcard]
      intro he
      exact eq_of_subset_of_card_le (hsub y) (by omega)
    rcases hl with h|h
    · left
      intro I hI
      have he : A.filter (fun y => I ∈ B y) = I.filter (fun y => 2 ≤ (B y).card ∧ (B y).card < t) := by
        ext y
        have hy := card_le_card (hsub y)
        simp only [A,K,L,mem_filter,mem_sdiff,hiff _ hI,mem_univ,true_and,hc]
        have hlt : (B y).card ≤ t := hy.trans hcard.le
        rw [lt_iff_le_and_ne]
        tauto
      rw [he]
      exact h I hI
    right
    have he : K = univ.filter (fun y => (B y).card = t) := by
      ext y
      simp only [K,L,mem_filter,mem_univ,true_and,hc]
      omega
    rw [he]
    exact h
  have hres := coloring_profile_spread_residual A B F hcard (fun x _ => hsub x) ha hkc hne
    (fun i hi => by have := hparts i hi; omega) hz hcz htest'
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
  rw [heq x hxL]
  have hp' : p = fun y => z / ∏ i ∈ B y, (s + ((A.filter (fun x => i ∈ B x)).card : ℝ)*z) := by
    funext y
    rw [hdprod _ (hsub y)]
  rw [hp']
