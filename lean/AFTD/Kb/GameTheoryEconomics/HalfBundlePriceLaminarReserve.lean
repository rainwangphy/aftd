import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSplitCertificate
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceZoneBound
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundlePricePairInterpolation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_price_laminar_reserve

Topic: fair_division   Node: e446d0a15e84

Provenance: helper lemma. Helper for the two exceptional menus price estimate for OP-4146. Recovered from the earlier IN-2954 scratch proof.

Suppose W caps the sum of two disjoint allocation prices and a reserve M reduced by additive item costs and weighted excess counts above one on laminar sets of sizes two to four. Assume zero prices at the empty set and the two-set cover property. For positive item budgets b,d summing to at most a third, if X plus b+d times all item costs plus the sum of set weights times (size−1)/6 is at most 7M/6, then X plus both expected request prices is at most 7W/6.
-/

open scoped Classical
set_option maxHeartbeats 2400000
namespace HalfTrace
open Finset HalfMenus

variable {m : ℕ}

def lam (F : Finset (Bundle m)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def bal (F : Finset (Bundle m)) (S X : Bundle m) : Prop :=
  X ⊆ S ∧ ∀ A ∈ F, (X ∩ A).card ≤ ((S ∩ A).card + 1) / 2 ∧
    ((S \ X) ∩ A).card ≤ ((S ∩ A).card + 1) / 2

/-- A pair in a smallest eligible member cannot cross any other eligible member. -/
private lemma select_pair {F : Finset (Bundle m)} (hl : lam F) (S : Bundle m)
    (big : 1 < S.card) :
    ∃ P : Bundle m, P ⊆ S ∧ P.card = 2 ∧
      ∀ A ∈ F, 1 < (S ∩ A).card → P ⊆ A ∨ Disjoint P A := by
  classical
  let G := F.filter fun A => 1 < (S ∩ A).card
  by_cases hg : G.Nonempty
  · obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image G Finset.card hg
    obtain ⟨ha, bigA⟩ := mem_filter.mp hA
    obtain ⟨P, hP, pc⟩ := exists_subset_card_eq (show 2 ≤ (S ∩ A).card from bigA)
    have pa : P ⊆ A := hP.trans inter_subset_right
    refine ⟨P, hP.trans inter_subset_left, pc, ?_⟩
    intro B hB bigB
    rcases hl A ha B hB with ab | ba | dis
    · exact Or.inl (pa.trans ab)
    · have eq : B = A :=
        eq_of_subset_of_card_le ba (hmin B (mem_filter.mpr ⟨hB, bigB⟩))
      rw [eq]
      exact Or.inl pa
    · exact Or.inr (Finset.disjoint_left.mpr fun _ h h' =>
        Finset.disjoint_left.mp dis (pa h) h')
  · obtain ⟨P, hP, pc⟩ := exists_subset_card_eq (show 2 ≤ S.card from big)
    exact ⟨P, hP, pc, fun B hB bigB =>
      (hg ⟨B, mem_filter.mpr ⟨hB, bigB⟩⟩).elim⟩

/-- Choose one good per pair. The complementary choice is reached by swapping one pair at a time. -/
lemma lam_path (F : Finset (Bundle m)) (hl : lam F) (S : Bundle m) :
    ∃ C : Bundle m → Prop, (∀ X, C X → bal F S X) ∧ (∃ X, C X) ∧
      (∀ X, C X → C (S \ X)) ∧
      (∀ X, C X → Relation.ReflTransGen (step C) X (S \ X)) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : 1 < S.card
    case neg =>
      have tiny (X : Bundle m) (sub : X ⊆ S) (A : Bundle m) :
          (X ∩ A).card ≤ ((S ∩ A).card + 1) / 2 := by
        have h₁ : (X ∩ A).card ≤ (S ∩ A).card := card_le_card (inter_subset_inter_right sub)
        have h₂ : (S ∩ A).card ≤ S.card := card_le_card inter_subset_left
        omega
      refine ⟨fun X => X ⊆ S, ?_, ⟨∅, empty_subset _⟩, fun _ _ => sdiff_subset, ?_⟩
      · exact fun X hx => ⟨hx, fun A _ => ⟨tiny X hx A, tiny _ sdiff_subset A⟩⟩
      · intro X hx
        have lost : (X \ (S \ X)).card ≤ S.card := card_le_card (Finset.sdiff_subset.trans hx)
        exact Relation.ReflTransGen.single ⟨hx, sdiff_subset, lost.trans (le_of_not_gt big)⟩
    obtain ⟨P, ps, pc, hP⟩ := select_pair hl S big
    let T := S \ P
    have pn : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨D, db, dne, dc, dp⟩ := ih T (sdiff_ssubset ps pn)
    let C := fun X : Bundle m => ∃ Y, D Y ∧ ∃ e ∈ P, X = insert e Y
    have cin (Y : Bundle m) (hy : D Y) (e : Fin m) (he : e ∈ P) :
        C (insert e Y) := ⟨Y, hy, e, he, rfl⟩
    have upper (X : Bundle m) (hx : C X) :
        X ⊆ S ∧ ∀ A ∈ F, (X ∩ A).card ≤ ((S ∩ A).card + 1) / 2 := by
      obtain ⟨Y, hy, e, he, rfl⟩ := hx
      obtain ⟨ys, yb⟩ := db Y hy
      have sub : insert e Y ⊆ S := insert_subset (ps he) (ys.trans sdiff_subset)
      refine ⟨sub, ?_⟩
      intro A hA
      have old := (yb A hA).1
      by_cases hi : 1 < (S ∩ A).card
      · rcases hP A hA hi with pa | dis
        · have ca := card_sdiff_add_card_eq_card (show P ⊆ S ∩ A from subset_inter ps pa)
          have eq : (S ∩ A) \ P = T ∩ A := by
            ext z
            simp only [T, mem_sdiff, mem_inter]
            tauto
          rw [eq, pc] at ca
          rw [insert_inter_of_mem (pa he)]
          have ins := card_insert_le e (Y ∩ A)
          omega
        · rw [insert_inter_of_notMem (Finset.disjoint_left.mp dis he)]
          have dec : (T ∩ A).card ≤ (S ∩ A).card :=
            card_le_card (inter_subset_inter_right sdiff_subset)
          omega
      · have small : (insert e Y ∩ A).card ≤ (S ∩ A).card :=
          card_le_card (inter_subset_inter_right sub)
        omega
    have flip (Y : Bundle m) (hy : D Y) (e : Fin m) (he : e ∈ P) :
        ∃ f ∈ P, S \ insert e Y = insert f (T \ Y) := by
      obtain ⟨f, hf, ne⟩ := Finset.exists_mem_ne (show 1 < P.card by omega) e
      have pair : P = {e, f} := by
        symm
        apply eq_of_subset_of_card_le
        · exact insert_subset he (singleton_subset_iff.mpr hf)
        · rw [pc, card_pair ne.symm]
      have fy : f ∉ Y := fun h => (mem_sdiff.mp ((db Y hy).1 h)).2 hf
      refine ⟨f, hf, ?_⟩
      ext z
      by_cases hz : z = f
      · subst z
        simp [ps hf, ne, fy]
      · simp only [T, pair, mem_sdiff, mem_insert, mem_singleton]
        tauto
    have closed (X : Bundle m) (hx : C X) : C (S \ X) := by
      obtain ⟨Y, hy, e, he, rfl⟩ := hx
      obtain ⟨f, hf, eq⟩ := flip Y hy e he
      rw [eq]
      exact cin _ (dc Y hy) f hf
    refine ⟨C, ?_, ?_, closed, ?_⟩
    · intro X hx
      exact ⟨(upper X hx).1, fun A ha =>
        ⟨(upper X hx).2 A ha, (upper _ (closed X hx)).2 A ha⟩⟩
    · obtain ⟨Y, hy⟩ := dne
      obtain ⟨e, he⟩ := pn
      exact ⟨_, cin Y hy e he⟩
    · intro X hx
      obtain ⟨Y, hy, e, he, rfl⟩ := hx
      obtain ⟨f, hf, eq⟩ := flip Y hy e he
      rw [eq]
      have push : ∀ U V, step D U V → step C (insert e U) (insert e V) := by
        intro U V uv
        refine ⟨cin U uv.1 e he, cin V uv.2.1 e he, le_trans (card_le_card ?_) uv.2.2⟩
        intro z hz
        simp only [mem_sdiff, mem_insert] at hz ⊢
        tauto
      have reach : Relation.ReflTransGen (step C) (insert e Y) (insert e (T \ Y)) :=
        Relation.ReflTransGen.lift (r := step D) (p := step C) (fun W => insert e W)
          push Y (T \ Y) (dp Y hy)
      refine reach.tail ⟨cin _ (dc Y hy) e he, cin _ (dc Y hy) f hf, ?_⟩
      refine le_trans (card_le_card ?_) (show ({e} : Bundle m).card ≤ 1 by simp)
      intro z hz
      simp only [mem_sdiff, mem_insert, mem_singleton] at hz ⊢
      tauto

end HalfTrace



namespace HalfTrace
open Finset HalfMenus

variable {m : ℕ} {F : Finset (Bundle m)} {A B T X Y K : Bundle m}

-- Flip the color of every point sharing a cluster with a miscolored mark.
-- The equality case also takes care of points outside all clusters.
private def flipAt (F : Finset (Bundle m)) (A B X : Bundle m) (x : Fin m) : Prop :=
  ∃ a : Fin m, ((a ∈ A ∧ a ∈ X) ∨ (a ∈ B ∧ a ∉ X)) ∧
    (a = x ∨ ∃ L ∈ F, a ∈ L ∧ x ∈ L)

private lemma flip_uniform (hf : lam F) (hK : K ∈ F)
    {x y : Fin m} (hx : x ∈ K) (hy : y ∈ K)
    (h : flipAt F A B X x) : flipAt F A B X y := by
  obtain ⟨a, ha, link⟩ := h
  refine ⟨a, ha, Or.inr ?_⟩
  rcases link with eq | ⟨L, hL, haL, hxL⟩
  · exact ⟨K, hK, eq.symm ▸ hx, hy⟩
  · rcases hf L hL K hK with sub | sub | dis
    · exact ⟨K, hK, sub haL, hy⟩
    · exact ⟨L, hL, haL, sub hy⟩
    · exact (disjoint_left.mp dis hxL hx).elim

private lemma flip_marked
    (hs : ∀ L ∈ F, ((A ∪ B) ∩ L).card ≤ 1)
    {x : Fin m} (hx : x ∈ A ∪ B) :
    flipAt F A B X x ↔ (x ∈ A ∧ x ∈ X) ∨ (x ∈ B ∧ x ∉ X) := by
  constructor
  · rintro ⟨a, ha, link⟩
    have mark : a ∈ A ∪ B :=
      ha.elim (fun h => mem_union_left _ h.1) (fun h => mem_union_right _ h.1)
    have eq : a = x := by
      rcases link with eq | ⟨L, hL, haL, hxL⟩
      · exact eq
      · exact card_le_one.mp (hs L hL) a (mem_inter.mpr ⟨mark, haL⟩)
          x (mem_inter.mpr ⟨hx, hxL⟩)
    exact eq ▸ ha
  · exact fun h => ⟨x, h, Or.inl rfl⟩

private lemma same_trace (agree : ∀ x ∈ K, x ∈ Y ↔ x ∈ X) :
    Y ∩ K = X ∩ K ∧ (T \ Y) ∩ K = (T \ X) ∩ K := by
  constructor
  · ext x
    by_cases hx : x ∈ K
    · simp only [mem_inter, agree x hx]
    · simp [hx]
  · ext x
    by_cases hx : x ∈ K
    · simp only [mem_inter, mem_sdiff, agree x hx]
    · simp [hx]

/-- A balanced coloring can respect prescribed colors whenever no cluster
contains two marked points. The marked sets need not themselves lie in T. -/
lemma extend (hf : lam F) (hd : Disjoint A B)
    (hs : ∀ L ∈ F, ((A ∪ B) ∩ L).card ≤ 1) (hx : bal F T X) :
    ∃ Y, bal F T Y ∧ Disjoint A Y ∧ Disjoint B (T \ Y) := by
  classical
  let Y := T.filter fun x => if flipAt F A B X x then x ∉ X else x ∈ X
  have memY (x : Fin m) :
      x ∈ Y ↔ x ∈ T ∧ (if flipAt F A B X x then x ∉ X else x ∈ X) :=
    mem_filter
  refine ⟨Y, ⟨filter_subset _ _, ?_⟩, ?_, ?_⟩
  · intro L hL
    obtain ⟨left, right⟩ := hx.2 L hL
    by_cases h : ∃ x ∈ L, flipAt F A B X x
    · obtain ⟨x, hxL, flip⟩ := h
      have agree (y : Fin m) (hy : y ∈ L) : y ∈ Y ↔ y ∈ T \ X := by
        rw [memY, if_pos (flip_uniform hf hL hxL hy flip), mem_sdiff]
      obtain ⟨e, e'⟩ := same_trace (T:=T) agree
      have comp : T \ (T \ X) = X := by
        ext y
        have sub : y ∈ X → y ∈ T := fun hy => hx.1 hy
        simp only [mem_sdiff]
        tauto
      rw [e, e', comp]
      exact ⟨right, left⟩
    · have agree (y : Fin m) (hy : y ∈ L) : y ∈ Y ↔ y ∈ X := by
        have no : ¬ flipAt F A B X y := fun f => h ⟨y, hy, f⟩
        rw [memY, if_neg no]
        exact and_iff_right_of_imp (fun hyX => hx.1 hyX)
      obtain ⟨e, e'⟩ := same_trace (T:=T) agree
      rw [e, e']
      exact ⟨left, right⟩
  · refine disjoint_left.mpr ?_
    intro x ha hy
    have h : flipAt F A B X x ↔ x ∈ X := by
      rw [flip_marked (X:=X) hs (mem_union_left B ha)]
      simp [ha, disjoint_left.mp hd ha]
    by_cases hxX : x ∈ X <;> simp [memY, h, hxX] at hy
  · refine disjoint_left.mpr ?_
    intro x hb hy
    have h : flipAt F A B X x ↔ x ∉ X := by
      rw [flip_marked (X:=X) hs (mem_union_right A hb)]
      simp [hb, disjoint_left.mp hd.symm hb]
    obtain ⟨ht, ny⟩ := mem_sdiff.mp hy
    apply ny
    by_cases hxX : x ∈ X <;> simp [memY, ht, h, hxX]

end HalfTrace


namespace HalfTrace
noncomputable section
open HalfMenus Finset HalfZone
variable {m : ℕ} {F : Finset (Bundle m)} {S T X Y Z : Bundle m}
set_option maxHeartbeats 1400000

def small (F : Finset (Bundle m)) (S : Bundle m) :=
  F.filter fun K => hits K S ≤ 1

lemma small_lam (h : lam F) (S) : lam (small F S) :=
  fun A ha B hb => h A (mem_filter.mp ha).1 B (mem_filter.mp hb).1

lemma bound_union (hs : X ⊆ S) (ht : Y ⊆ T)
    (hx : hits Z X ≤ (hits Z S+1)/2)
    (hy : hits Z S ≤ 1 → hits Z Y ≤ (hits Z T+1)/2)
    (hz : Z.card ≤ 4) :
    hits Z (X ∪ Y) - 1 ≤ fee (hits Z S) + fee (hits Z T) + extra Z S T := by
  have h (A B : Bundle m) : (A ∪ B) ∩ Z = (A ∩ Z) ∪ (B ∩ Z) := by
    ext e
    simp only [mem_union,mem_inter]
    tauto
  have i : (S ∩ Z) ∩ (T ∩ Z) = (S ∩ Z) ∩ T := by
    ext e
    simp only [mem_inter]
    tauto
  have hc : hits Z (S ∪ T) + both Z S T = hits Z S + hits Z T := by
    unfold hits both
    rw [h,← i,card_union_add_card_inter]
  have hj : hits Z (X ∪ Y) ≤ hits Z (S ∪ T) :=
    card_le_card (inter_subset_inter (union_subset_union hs ht) (Subset.refl _))
  have hxy : hits Z (X ∪ Y) ≤ hits Z X + hits Z Y := by
    unfold hits
    rw [h]
    exact card_union_le _ _
  have hm : hits Z Y ≤ hits Z T :=
    card_le_card (inter_subset_inter ht (Subset.refl _))
  have hn : hits Z (X ∪ Y) ≤ Z.card := card_le_card inter_subset_right
  have hq : hits Z (X ∪ Y) ≤ quota Z S T := by
    unfold quota
    omega
  unfold extra
  omega

lemma cross_empty (Z S : Bundle m) : extra Z S ∅ = 0 ∧ extra Z ∅ S = 0 := by
  have h : hits Z ∅ = 0 := by simp [hits]
  unfold extra quota fee
  rw [h]
  omega

lemma cross_symm (Z S T : Bundle m) : extra Z S T = extra Z T S := by
  have hi : both Z S T = both Z T S := by
    unfold both
    congr 1
    ext e
    simp only [mem_inter]
    tauto
  unfold extra quota
  rw [hi]
  omega


def debit (F : Finset (Bundle m)) (c : Price m) (w : Fin m → ℝ) (S : Bundle m) :=
  (∑ e ∈ S, w e) + ∑ Z ∈ F, c Z * fee (hits Z S)

def contact (F : Finset (Bundle m)) (c : Price m) (S T : Bundle m) :=
  ∑ Z ∈ F, c Z * extra Z S T

def loss (F : Finset (Bundle m)) (c : Price m) (w : Fin m → ℝ) (U : Bundle m) :=
  (∑ e ∈ U, w e) + ∑ Z ∈ F, c Z * ((hits Z U - 1 : ℕ):ℝ)

variable {c g h : Price m} {w : Fin m → ℝ}

lemma compare_loss (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e)
    (hs : X ⊆ S) (ht : Y ⊆ T) (hd : Disjoint X Y)
    (hh : ∀ Z ∈ F, hits Z (X ∪ Y) - 1 ≤
      fee (hits Z S) + fee (hits Z T) + extra Z S T) :
    loss F c w (X ∪ Y) ≤ debit F c w S + debit F c w T + contact F c S T := by
  have h0 := sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => hw e)
  have h1 := sum_le_sum_of_subset_of_nonneg ht (fun e _ _ => hw e)
  have h2 := sum_le_sum (s:=F) fun Z hZ => mul_le_mul_of_nonneg_left
    (show ((hits Z (X ∪ Y) - 1 : ℕ):ℝ) ≤ ((fee (hits Z S) + fee (hits Z T) + extra Z S T : ℕ):ℝ) from Nat.cast_le.mpr (hh Z hZ)) (hc Z hZ)
  simp only [Nat.cast_add,mul_add,sum_add_distrib] at h2
  unfold loss debit contact
  rw [sum_union hd]
  linarith only [h0,h1,h2]

lemma forms (F : Finset (Bundle m)) (hl : lam F) (hu : ∀ Z ∈ F, Z.card ≤ 4)
    (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e) {E : ℝ}
    (he : ∀ X Y, Disjoint X Y → g X + h Y ≤ E + loss F c w (X ∪ Y)) :
    bound g h (debit F c w) (debit F c w) (contact F c) E := by
  intro S
  obtain ⟨C,hc',hne,hcl,hp⟩ := lam_path F hl S
  refine ⟨C,hne,hcl,hp,?_⟩
  intro T X D hs ht
  have hsm := small_lam hl S
  obtain ⟨_,hbal,⟨V,hV⟩,_,_⟩ :=
    lam_path _ hsm T
  have had : Disjoint (X ∩ T) ((S \ D) ∩ T) := by
    refine disjoint_left.mpr ?_
    intro e h1 h2
    exact disjoint_left.mp ht (mem_inter.mp h1).2
      (mem_inter.mpr ⟨(mem_inter.mp h1).1,(mem_inter.mp h2).1⟩)
  have hXs := (hc' X hs.1).1
  have hsingle (Z) (hZ : Z ∈ small F S) :
      (((X ∩ T) ∪ ((S \ D) ∩ T)) ∩ Z).card ≤ 1 := by
    apply le_trans _ (show (S ∩ Z).card ≤ 1 from (mem_filter.mp hZ).2)
    exact card_le_card (inter_subset_inter (union_subset
      (inter_subset_left.trans hXs) (inter_subset_left.trans sdiff_subset)) (Subset.refl _))
  obtain ⟨Y,hy,hY,hY'⟩ := extend hsm had hsingle (hbal V hV)


  have d1 : Disjoint X Y :=
    disjoint_left.mpr fun _ he hf => disjoint_left.mp hY (mem_inter.mpr ⟨he,hy.1 hf⟩) hf
  have d2 : Disjoint (S \ D) (T \ Y) :=
    disjoint_left.mpr fun _ he hf =>
      disjoint_left.mp hY' (mem_inter.mpr ⟨he,sdiff_subset hf⟩) hf
  have pay (A B) (ha : C A) (hb : B ⊆ T) (hd : Disjoint A B)
      (hB : ∀ Z ∈ small F S, hits Z B ≤ (hits Z T + 1)/2) :
      g A + h B ≤ E + debit F c w S + debit F c w T + contact F c S T := by
    have haa := hc' A ha
    have hi := compare_loss hc hw haa.1 hb hd fun Z hZ =>
      bound_union haa.1 hb (haa.2 Z hZ).1
        (fun h' => hB Z (mem_filter.mpr ⟨hZ,h'⟩)) (hu Z hZ)
    linarith only [he A B hd,hi]
  refine ⟨Y,T \ Y,hy.1,sdiff_subset,?_,d1,d2,
    pay X Y hs.1 hy.1 d1 (fun Z hz => (hy.2 Z hz).1),
    pay (S \ D) _ (hcl D hs.2.1) sdiff_subset d2 (fun Z hz => (hy.2 Z hz).2)⟩
  intro e h'
  by_cases he' : e ∈ Y
  · exact mem_union_left _ he'
  exact mem_union_right _ (mem_sdiff.mpr ⟨h',he'⟩)

lemma item_avg {p : Price m} {b : ℝ} (hw : ∀ e, 0 ≤ w e)
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) :
    (∑ S, (∑ e ∈ S, w e)*p S) ≤ b * ∑ e, w e := by
  have flip (S) : (∑ e ∈ S, w e)*p S = ∑ e, (if e ∈ S then p S else 0)*w e := by
    rw [mul_comm,mul_sum]
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [flip]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hp' e) (hw e)



lemma aggregate (F : Finset (Bundle m)) {b d : ℝ} {p q : Price m}
    (hz : ∀ Z ∈ F, 2 ≤ Z.card ∧ Z.card ≤ 4)
    (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e)
    (hb : 0 < b) (hd : 0 < d) (hbd : b+d ≤ 1/3)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d) :
    (∑ S, debit F c w S * p S) + (∑ T, debit F c w T * q T) +
      (∑ S, ∑ T, contact F c S T * (p S * q T)) ≤
      (b+d)*(∑ e, w e) + ∑ Z ∈ F, c Z * (((Z.card:ℝ)-1)/6) := by
  have h (Z) (hz' : Z ∈ F) := mul_le_mul_of_nonneg_left
    (half_bundle_price_zone_bound Z b d p q (hz Z hz').1 (hz Z hz').2 hb hd hbd hp hq hp' hq')
    (hc Z hz')
  have z := sum_le_sum h
  have single (p : Price m) :
      (∑ S, debit F c w S * p S) = (∑ S, (∑ e ∈ S, w e)*p S) +
        ∑ Z ∈ F, c Z * ∑ S, (fee (hits Z S):ℝ)*p S := by
    simp only [debit,add_mul,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
    congr 1
    rw [sum_comm]
  have joint : (∑ S, ∑ T, contact F c S T * (p S * q T)) =
      ∑ Z ∈ F, c Z * (∑ S, ∑ T, (extra Z S T:ℝ)*(p S * q T)) := by
    simp only [contact,sum_mul,mul_sum,mul_assoc]
    conv_lhs =>
      arg 2; ext S; rw [sum_comm]
    rw [sum_comm]
  rw [single,single,joint]
  simp only [mul_add,sum_add_distrib] at z
  linarith only [z,item_avg hw hp',item_avg hw hq']

end
end HalfTrace

open Finset HalfMenus HalfTrace HalfZone
set_option maxHeartbeats 2000000

theorem half_bundle_price_laminar_reserve
    {m : ℕ} (b d M W X : ℝ) (p q g h u v : Price m)
    (F : Finset (Bundle m)) (c : Price m) (w : Fin m → ℝ)
    (hb : 0 < b) (hd : 0 < d) (hbd : b+d ≤ 1/3)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hl : lam F) (hz : ∀ Z ∈ F, 2 ≤ Z.card ∧ Z.card ≤ 4)
    (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e)
    (hx : X + (b+d)*(∑ e, w e) + (∑ Z ∈ F, c Z * (((Z.card:ℝ)-1)/6)) ≤ 7/6 * M)
    (hprice : ∀ A B, Disjoint A B → M - loss F c w (A ∪ B) + g A + h B ≤ W) :
    6/7 * (X + (∑ S, u S * p S) + (∑ T, v T * q T)) ≤ W := by
  have hem : loss F c w ∅ = 0 := by simp [loss,hits]
  have he : 0 ≤ W - M := by
    have h := hprice ∅ ∅ (by simp)
    rw [empty_union,hem,hg0,hh0] at h
    linarith only [h]
  have hk : HalfScale.permits b d 1 := HalfScale.unit hb.le hd.le (by
    by_cases h : b ≤ 1/6
    · exact Or.inl h
    · exact Or.inr (by linarith))
  have h0 : debit F c w ∅ = 0 := by simp [debit,hits,fee]
  have hn (S T) : 0 ≤ contact F c S T :=
    sum_nonneg fun Z hZ => mul_nonneg (hc Z hZ) (Nat.cast_nonneg _)
  have h1 (S) : contact F c S ∅ = 0 := by
    exact sum_eq_zero fun Z _ => by rw [(cross_empty Z S).1, Nat.cast_zero, mul_zero]
  have h2 (T) : contact F c ∅ T = 0 := by
    exact sum_eq_zero fun Z _ => by rw [(cross_empty Z T).2, Nat.cast_zero, mul_zero]
  have uf (Z) (hs : Z ∈ F) := (hz Z hs).2
  have hf := forms F hl uf hc hw (g:=g) (h:=h) (E:=W-M)
    (fun A B h => by linarith only [hprice A B h])
  have hf' := forms F hl uf hc hw (g:=h) (h:=g) (E:=W-M) (by
    intro A B h
    rw [union_comm]
    linarith only [hprice B A h.symm])
  have hflip : (fun T S => contact F c S T) = contact F c := by
    funext T S
    exact sum_congr rfl fun Z _ => by rw [cross_symm Z S T]
  have step' := half_bundle_price_split_certificate b d (W-M) 1 p q g h u v
    (debit F c w) (debit F c w) (contact F c) hb.le hd.le he hk hp hq hp' hq'
    hg0 hh0 hs ht h0 h0 hn h1 h2 hf (by rw [hflip]; exact hf')
  have pay := aggregate F hz hc hw hb hd hbd hp hq hp' hq'
  linarith only [hx,step',pay]
