import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_price_reserve_options

Topic: fair_division   Node: 1a25fc8522c2

Provenance: helper lemma. OP-4146, simultaneous exceptional menus. A step towards half_bundle_price_two_exception_reserve, using the price reduction in universal_half_bundle_rate_iff_allocation_prices and extending the two-agent pivot from half_bundle_lottery_two_exact.

Two menus p,q have budgets b,d with nonnegative sum components and b+d ≤ 1. Their allocation prices g,h vanish at the empty set, and on every two-set cover of a request one side earns at least its request price u or v, respectively. Every disjoint pair pays at most W, and at most E ≤ W if it fails to cover the entire set T of at least two goods. The sum of expected request prices plus (W−E)R is at most 7W/6 for R ≤ 1 satisfying either R ≤ |T|(1−b−d) or R ≤ 3(1−b−d).
-/

noncomputable section
namespace HalfBarrier
open Finset HalfMenus
set_option maxHeartbeats 1500000
variable {m : ℕ} {g h : Price m} {a c : ℝ} {T S R : Bundle m}

def barrier (g h : Price m) (a c : ℝ) (T : Bundle m) :=
  ∀ A B, a ≤ g A → c ≤ h B → Disjoint A B → T ⊆ A ∪ B

lemma barrier.flip (H : barrier g h a c T) : barrier h g c a T := by
  intro A B hA hB hd
  rw [union_comm]
  exact H B A hB hA hd.symm

def block (g : Price m) (a : ℝ) (X : Bundle m) :=
  ∀ A B, a ≤ g A → a ≤ g B → Disjoint A B → Disjoint (A ∪ B) X → False

lemma block_aux (H : barrier g h a c T) (hr : under h c R) {x y : Fin m}
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ∈ R → x ≠ y) : block g a {x,y} := by
  intro A B hA hB hd hu
  have hnx : x ∉ A ∧ x ∉ B := by
    simpa using hu.mono_right (show ({x} : Bundle m) ⊆ {x,y} by simp)
  have hny : y ∉ A ∧ y ∉ B := by
    simpa using hu.mono_right (show ({y} : Bundle m) ⊆ {x,y} by simp)
  have hs : R ⊆ (univ \ insert x A) ∪ (univ \ insert y B) := by
    intro e he
    by_cases hex : e = x
    · subst e; simp [hne he,hnx]
    by_cases hey : e = y
    · subst e; simp [hex,hny]
    have hab : e ∈ A → e ∉ B := fun he => disjoint_left.mp hd he
    simp [hex,hey]; tauto
  rcases hr _ _ hs with h1|h2
  · have he := H A _ hA h1 (disjoint_left.mpr fun e he h' =>
      (mem_sdiff.mp h').2 (mem_insert_of_mem he)) hx
    simp [hnx] at he
  · have he := H B _ hB h2 (disjoint_left.mpr fun e he h' =>
      (mem_sdiff.mp h').2 (mem_insert_of_mem he)) hy
    simp [hny] at he

lemma one (H : barrier g h a c T) (hr : under h c R) {x : Fin m}
    (hx : x ∈ T) (hn : x ∉ R) : block g a {x} := by
  simpa using (block_aux H hr hx hx (fun hz => (hn hz).elim))

lemma two (H : barrier g h a c T) (hr : under h c R) {x y : Fin m}
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) : block g a {x,y} :=
  block_aux H hr hx hy fun _ => hne

lemma key (hg : g ∅ < a) (hs : under g a S) :
    ∃ (e : Fin m) (A B : Bundle m), a ≤ g A ∧ a ≤ g B ∧ A ⊆ S ∧ B ⊆ S ∧
      ∀ z ∈ A, z ∈ B → z = e := by
  let D := S.powerset.filter fun X => a ≤ g X
  obtain ⟨A,hA,hmin⟩ := exists_min_image D Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),(hs S S (by simp)).elim id id⟩⟩
  obtain ⟨hA,ha⟩ := mem_filter.mp hA
  have hsub := mem_powerset.mp hA
  obtain ⟨e,he⟩ := nonempty_of_ne_empty (s:=A) (by rintro rfl; exact hg.not_ge ha)
  have hn : ¬a ≤ g (A.erase e) := fun ht =>
    (card_erase_lt_of_mem he).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),ht⟩))
  have hb := (hs (A.erase e) (S \ A.erase e) (by intro d hd; simp only [mem_union,mem_sdiff]; tauto)).resolve_left hn
  exact ⟨e,A,_,ha,hb,hsub,sdiff_subset,fun z hz hz' =>
    by_contra (fun hne => (mem_sdiff.mp hz').2 (mem_erase.mpr ⟨hne,hz⟩))⟩

lemma transversal (hg : g ∅ < a) (hs : under g a S) {X Y : Bundle m}
    (hX : block g a X) (hY : block g a Y) (hx : Disjoint S X) (hy : Disjoint S Y) :
    ∃ e : Fin m, ∀ U, under g a U → ∃ z ∈ insert e (X ∩ Y), z ∈ U := by
  obtain ⟨e,A,B,hA,hB,ha,hb,hab⟩ := key hg hs
  refine ⟨e,fun U hu => ?_⟩
  by_contra! hn
  have hsub : U ⊆ (univ \ (A ∪ X)) ∪ (univ \ (B ∪ Y)) := by
    intro z hz
    have hne : z ≠ e := by intro he; exact hn z (by simp [he]) hz
    have hnxy : z ∈ X → z ∉ Y := fun zx zy => hn z (by simp [zx,zy]) hz
    have hna : z ∈ A → z ∉ Y := fun hh => disjoint_left.mp (hy.mono_left ha) hh
    have hnb : z ∈ B → z ∉ X := fun hh => disjoint_left.mp (hx.mono_left hb) hh
    have hne' : z ∈ A → z ∉ B := fun za zb => hne (hab z za zb)
    simp; tauto
  rcases hu _ _ hsub with h|h
  · exact hX A _ hA h (disjoint_sdiff.mono_left subset_union_left)
      (disjoint_union_left.mpr ⟨hx.mono_left ha,sdiff_disjoint.mono_right subset_union_right⟩)
  · exact hY B _ hB h (disjoint_sdiff.mono_left subset_union_left)
      (disjoint_union_left.mpr ⟨hy.mono_left hb,sdiff_disjoint.mono_right subset_union_right⟩)

end HalfBarrier
end

noncomputable section
namespace HalfBarrier
open Finset HalfMenus
set_option maxHeartbeats 1500000
variable {m : ℕ} {g h p q u v : Price m} {a c b d : ℝ} {T S R : Bundle m}

structure menu (p u g : Price m) (b : ℝ) : Prop where
  nn : 0 ≤ b
  prob : p ∈ Lottery ℝ (Bundle m)
  load : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b
  base : g ∅ = 0
  cover : ∀ S, under g (u S) S

def tail (p u : Price m) (a : ℝ) := ∑ S, if a ≤ u S then p S else 0

lemma menu.atLevel (hp : menu p u g b) {S} (hs : a ≤ u S) : under g a S :=
  fun A B ht => (hp.cover S A B ht).imp (hs.trans ·) (hs.trans ·)

lemma menu.atMost (hp : menu p u g b) (a : ℝ) : tail p u a ≤ 1 := by
  unfold tail
  calc
    _ ≤ ∑ S, p S := sum_le_sum fun S _ => by split; exact le_rfl; exact hp.prob.1 _
    _ = 1 := hp.prob.2

lemma menu.some (hp : menu p u g b) (ha : 0 < tail p u a) : ∃ S, under g a S := by
  by_contra! h
  have hx (S) : ¬ a ≤ u S := fun h' => h S (hp.atLevel h')
  simp [tail,hx] at ha

lemma menu.load_sum (hp : menu p u g b) (T : Bundle m) :
    ∑ S, (T ∩ S).card * p S ≤ T.card * b := by
  calc
    _ = ∑ S, ∑ e ∈ T, if e ∈ S then p S else 0 := by
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have he : T.filter (fun e => e ∈ S) = T ∩ S := by ext e; simp
      rw [he]
    _ ≤ ∑ _e ∈ T, b := by rw [sum_comm]; exact sum_le_sum fun e _ => hp.load e
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma pay (hp : menu p u g b) (T : Bundle m) (r : ℝ)
    (h : ∀ S, under g a S → r ≤ ((T ∩ S).card : ℝ)) : r * tail p u a ≤ T.card * b := by
  rw [tail,mul_sum]
  refine le_trans (sum_le_sum fun S _ => ?_) (hp.load_sum T)
  split
  · rename_i hs
    exact mul_le_mul_of_nonneg_right (h S (hp.atLevel hs)) (hp.prob.1 _)
  rw [mul_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (hp.prob.1 _)

lemma hit (hp : menu p u g b) {U : Bundle m} (r : ℝ) (hc : (U.card : ℝ) ≤ r)
    (ht : ∀ S, under g a S → ∃ z ∈ U, z ∈ S) : tail p u a ≤ r * b := by
  have hh : 1 * tail p u a ≤ U.card * b := by
    refine pay hp U 1 fun S hs => ?_
    obtain ⟨z,hz,hz'⟩ := ht S hs
    exact_mod_cast (show 1 ≤ (U ∩ S).card from card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩)
  rw [one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hc hp.nn)

lemma missing (hp : menu p u g b) (hx : b < tail p u a) (x : Fin m) :
    ∃ S, under g a S ∧ x ∉ S := by
  by_contra! hn
  apply hx.not_ge
  simpa using (hit (a:=a) hp (U:={x}) 1 (by simp) (fun S hs => ⟨x,by simp,hn S hs⟩))

lemma through (hp : menu p u g b) (ha : 0 < a)
    (hs : under g a S) {X Y : Bundle m}
    (hX : block g a X) (hY : block g a Y) (hx : Disjoint S X) (hy : Disjoint S Y)
    (r : ℝ) (hr : ((X ∩ Y).card : ℝ) + 1 ≤ r) : tail p u a ≤ r*b := by
  obtain ⟨e,he⟩ := transversal (by rw [hp.base]; exact ha) hs hX hY hx hy
  refine hit hp r (le_trans ?_ hr) he
  exact_mod_cast card_insert_le e (X ∩ Y)

lemma wide (hp : menu p u g b) (ha : 0 < a) (ht : b < tail p u a)
    (H : barrier g h a c T) (hr : under h c R) :
    (T.card - (3:ℝ)) * tail p u a ≤ T.card * b := by
  refine pay hp T _ fun S hs => ?_
  have ht' : (T \ S).card ≤ 3 := by
    by_contra! hn
    obtain ⟨x,y,z,w,hx,hy,hz,hw,hxy,hxz,hxw,hyz,hyw,hzw⟩ := three_lt_card_iff.mp hn
    simp only [mem_sdiff] at hx hy hz hw
    have hdi : Disjoint ({x,y} : Bundle m) {z,w} := by simp [hxz.symm,hxw.symm,hyz.symm,hyw.symm]
    have hh := through hp ha hs (two H hr hx.1 hy.1 hxy) (two H hr hz.1 hw.1 hzw)
      (by simp [hx,hy]) (by simp [hz,hw]) 1 (by rw [disjoint_iff_inter_eq_empty.mp hdi]; simp)
    exact ht.not_ge (by simpa using hh)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show T.card ≤ (T ∩ S).card + 3 by have := card_sdiff_add_card_inter T S; omega)

lemma both (hp : menu p u g b) (hq : menu q v h d) (ha : 0 < a)
    (ht : b < tail p u a) (ht' : d < tail q v c) (H : barrier g h a c T) :
    (T.card - (1:ℝ)) * tail p u a ≤ T.card * b := by
  refine pay hp T _ fun S hs => ?_
  have hle : (T \ S).card ≤ 1 := by
    by_contra! hn
    obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp hn
    simp only [mem_sdiff] at hx hy
    obtain ⟨A,hA,hx'⟩ := missing hq ht' x
    obtain ⟨B,hB,hy'⟩ := missing hq ht' y
    have hdi : Disjoint ({x} : Bundle m) {y} := by simp [hxy]
    have hh := through hp ha hs (one H hA hx.1 hx') (one H hB hy.1 hy')
      (by simp [hx]) (by simp [hy]) 1 (by rw [disjoint_iff_inter_eq_empty.mp hdi]; simp)
    exact ht.not_ge (by simpa using hh)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show T.card ≤ (T ∩ S).card + 1 by have := card_sdiff_add_card_inter T S; omega)

lemma middle (hp : menu p u g b) (ha : 0 < a) (hk : 4 ≤ T.card)
    (H : barrier g h a c T) (hr : under h c R) : tail p u a ≤ 2*b := by
  by_contra! ht
  have hw : ((T.card:ℝ) - 2) * tail p u a ≤ T.card * b := by
    refine pay hp T _ fun S hs => ?_
    have hle : (T \ S).card ≤ 2 := by
      by_contra! hn
      obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp hn
      simp only [mem_sdiff] at hx hy hz
      exact ht.not_ge (through hp ha hs (two H hr hx.1 hy.1 hxy) (two H hr hx.1 hz.1 hxz)
        (by simp [hx,hy]) (by simp [hx,hz]) 2 (by
          have he : ({x,y} : Bundle m) ∩ {x,z} = {x} := by
            ext w; simp; grind
          simp [he]; norm_num))
    rw [sub_le_iff_le_add]
    exact_mod_cast (show T.card ≤ (T ∩ S).card + 2 by have := card_sdiff_add_card_inter T S; omega)
  have hk' : (4:ℝ) ≤ T.card := by exact_mod_cast hk
  nlinarith only [mul_lt_mul_of_pos_left ht (show 0 < (T.card:ℝ) - 2 by linarith),
    mul_le_mul_of_nonneg_right hk' hp.nn, hw]

end HalfBarrier
end

noncomputable section
namespace HalfBarrier
open Finset HalfMenus
set_option maxHeartbeats 1500000
variable {m : ℕ} {g h p q u v : Price m} {a a' c b d W : ℝ} {T S R : Bundle m}

lemma triple (hp : menu p u g b) (ha : 0 < a) (hk : 2 ≤ T.card)
    (H : barrier g h a c T) (hr : under h c R)
    (ht : 2*b < tail p u a) :
    ∃ U : Bundle m, U.card ≤ 3 ∧
      (∀ S, under g a S → ∃ z ∈ U, z ∈ S) ∧ 2 ≤ (U ∩ T).card := by
  obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp hk
  have hev : ∃ S, under g a S ∧ Disjoint S {x,y} := by
    by_contra! hn
    apply ht.not_ge
    apply hit hp (U:={x,y}) 2 (by exact_mod_cast (card_le_two (a:=x) (b:=y)))
    intro S hs
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (hn S hs)
    exact ⟨z,hz',hz⟩
  obtain ⟨S,hs,hs'⟩ := hev
  have hbl := two H hr hx hy hxy
  obtain ⟨e,he⟩ := transversal (by rw [hp.base]; exact ha) hs hbl hbl hs' hs'
  rw [inter_self] at he
  refine ⟨{e,x,y},card_le_three,he,?_⟩
  exact one_lt_card_iff.mpr ⟨x,y,by simp [hx],by simp [hy],hxy⟩

lemma small (hp : menu p u g b) (ha : 0 < a) (hk : 2 ≤ T.card)
    (H : barrier g h a c T) (hr : under h c R) : tail p u a ≤ 3*b := by
  by_cases ht : 2*b < tail p u a
  · obtain ⟨U,hU,hh,_⟩ := triple hp ha hk H hr ht
    exact hit hp 3 (by exact_mod_cast hU) hh
  linarith only [ht,hp.nn]

lemma swap (hs : under g a' S) (hr : under h c R)
    (hw : ∀ X Y, Disjoint X Y → g X + h Y ≤ W) (hbig : W < a' + c) :
    under h c S := by
  have h' (X) (hx : a' ≤ g X) : c ≤ h X := by
    refine (splits hr X).resolve_right ?_
    intro hy
    linarith only [hw X (univ \ X) disjoint_sdiff,hbig,hx,hy]
  exact fun A B hab => (hs A B hab).imp (h' _) (h' _)

lemma top (hp : menu p u g b) (hr : under h c R)
    (hw : ∀ X Y, Disjoint X Y → g X + h Y ≤ W) (hbig : W < a' + c) :
    tail p u a' ≤ b := by
  by_contra! ht
  obtain ⟨S,hs⟩ := hp.some (hp.nn.trans_lt ht)
  obtain ⟨e,he⟩ := shared_good hs hr hw hbig hp.base
  obtain ⟨U,hU,hu⟩ := missing hp ht e
  linarith only [(he U hu).1 _ hU,hbig]

lemma cross (hp : menu p u g b) (ha : 0 < a) (hk : 2 ≤ T.card)
    (H : barrier g h a c T) (hr : under h c R)
    (hw : ∀ X Y, Disjoint X Y → g X + h Y ≤ W) (hbig : W < a' + c) (hle : a ≤ a') :
    tail p u a + tail p u a' ≤ 3*b := by
  by_cases ht : 2*b < tail p u a
  · have hall (S) (hs : under g a' S) : T ⊆ S := by
      intro x hx
      by_contra hn
      have hbl := one H (swap hs hr hw hbig) hx hn
      obtain ⟨B,hB,hx'⟩ := missing hp (show b < tail p u a by linarith [hp.nn]) x
      exact ht.not_ge (through hp ha hB hbl hbl (by simp [hx']) (by simp [hx']) 2 (by simp; norm_num))
    obtain ⟨U,hU,h1,h2⟩ := triple hp ha hk H hr ht
    refine le_trans ?_ ((hp.load_sum U).trans
      (mul_le_mul_of_nonneg_right (show (U.card:ℝ) ≤ 3 by exact_mod_cast hU) hp.nn))
    rw [tail,tail,← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    by_cases hu : a' ≤ u S
    · rw [if_pos hu,if_pos (hle.trans hu),← two_mul]
      apply mul_le_mul_of_nonneg_right _ (hp.prob.1 S)
      exact_mod_cast h2.trans (card_le_card (inter_subset_inter (Subset.refl U) (hall S (hp.atLevel hu))))
    rw [if_neg hu,add_zero]
    split
    · rename_i hs
      obtain ⟨z,hz,hz'⟩ := h1 S (hp.atLevel hs)
      have hn : (1:ℝ) ≤ (U ∩ S).card := by
        exact_mod_cast (show 1 ≤ (U ∩ S).card from card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (hp.prob.1 S)
    exact mul_nonneg (Nat.cast_nonneg _) (hp.prob.1 S)
  linarith only [ht,top hp hr hw hbig]

end HalfBarrier
end
noncomputable section
namespace HalfBarrier
open Finset HalfMenus
set_option maxHeartbeats 1500000
variable {m : ℕ} {g h p q u v : Price m} {a a' c c' b d W R : ℝ} {T S : Bundle m}

lemma broad (hp : menu p u g b) (ha : 0 < a)
    (H : barrier g h a c T) (hr : under h c S) :
    (T.card - (3:ℝ)) * tail p u a ≤ T.card * b := by
  rcases le_or_gt (tail p u a) b with hle|ht
  · have hx : 0 ≤ tail p u a := sum_nonneg fun U _ => by split; exact hp.prob.1 U; exact le_rfl
    linarith only [hx,mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α:=ℝ) T.card)]
  exact wide hp ha ht H hr

lemma arm (hp : menu p u g b) (ha : 0 < a) (hk : 2 ≤ T.card)
    (H : barrier g h a c T) (hr : under h c S)
    (hr1 : R ≤ 1) (hr2 : R ≤ (T.card:ℝ) * (1-(b+d)) ∨ R ≤ 3 * (1-(b+d))) (hbd : b+d ≤ 1) :
    tail p u a + d ≤ 4/3 + (1-R) := by
  have h2 : (2:ℝ) ≤ T.card := by exact_mod_cast hk
  have hn : 0 ≤ 1-(b+d) := sub_nonneg.mpr hbd
  have ht := hp.atMost a
  by_cases hh0 : R ≤ 3 * (1-(b+d))
  · linarith only [hr1,hh0,ht,small hp ha hk H hr]
  replace hr2 := hr2.resolve_right hh0
  by_cases h0 : T.card ≤ 3
  · have h3 : (T.card:ℝ) ≤ 3 := by exact_mod_cast h0
    linarith only [hr1,hr2,ht,mul_le_mul_of_nonneg_right h3 hn,small hp ha hk H hr]
  by_cases h1 : T.card ≤ 6
  · have h6 : (T.card:ℝ) ≤ 6 := by exact_mod_cast h1
    linarith only [hr1,hr2,ht,mul_le_mul_of_nonneg_right h6 hn,middle hp ha (by omega) H hr]
  have h6 : (6:ℝ) ≤ T.card := by exact_mod_cast (show 6 ≤ T.card by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ) by linarith)
  linarith only [broad hp ha H hr,hr1,hr2,h6,ht,
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hr1)]

lemma charge (hp : menu p u g b) (hq : menu q v h d) (ha : 0 < a) (hc : 0 < c)
    (hk : 2 ≤ T.card) (H : barrier g h a c T)
    (hr1 : R ≤ 1) (hr2 : R ≤ (T.card:ℝ) * (1-(b+d)) ∨ R ≤ 3 * (1-(b+d))) (hbd : b+d ≤ 1) :
    tail p u a + tail q v c ≤ 4/3 + (1-R) := by
  by_cases hp0 : 0 < tail p u a
  · by_cases hq0 : 0 < tail q v c
    · obtain ⟨A,hA⟩ := hp.some hp0
      obtain ⟨B,hB⟩ := hq.some hq0
      rcases le_or_gt (tail q v c) d with hd|hd
      · exact (add_le_add le_rfl hd).trans (arm hp ha hk H hB hr1 hr2 hbd)
      rcases le_or_gt (tail p u a) b with hb|hb
      · rw [add_comm] at hr2 hbd
        rw [add_comm]
        exact (add_le_add le_rfl hb).trans (arm hq hc hk H.flip hA hr1 hr2 hbd)
      have h2 : (2:ℝ) ≤ T.card := by exact_mod_cast hk
      by_cases hh0 : R ≤ 3 * (1-(b+d))
      · have hx : 0 ≤ 1-(b+d) := sub_nonneg.mpr hbd
        have hs : 0 ≤ 4/3 + (1-R) - 2*(b+d) := by linarith
        apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ) - 1 by linarith)
        linarith only [both hp hq ha hb hd H,both hq hp hc hd hb H.flip,
          mul_nonneg (sub_nonneg.mpr h2) (add_nonneg hp.nn hq.nn),
          mul_nonneg (show 0 ≤ (T.card:ℝ)-1 by linarith) hs]
      replace hr2 := hr2.resolve_right hh0
      apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ) - 1 by linarith)
      linarith only [both hp hq ha hb hd H,both hq hp hc hd hb H.flip,hr2,h2,
        mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hr1)]
    linarith only [hr1,hq0,hp.atMost a]
  linarith only [hr1,hp0,hq.atMost c]

lemma doubleCharge (hp : menu p u g b) (hq : menu q v h d) (ha : 0 < a) (hc : 0 < c)
    (hk : 2 ≤ T.card) {U V : Bundle m} (hu : under g (u U) U) (hv : under h (v V) V)
    (H : barrier g h a (v V) T) (K : barrier h g c (u U) T)
    (hw : ∀ X Y, Disjoint X Y → g X + h Y ≤ W)
    (hbig : W < a' + v V) (hbig' : W < c' + u U) (he : a ≤ a') (he' : c ≤ c')
    (hr1 : R ≤ 1) (hr2 : R ≤ (T.card:ℝ) * (1-(b+d)) ∨ R ≤ 3 * (1-(b+d))) (hbd : b+d ≤ 1) :
    (tail p u a + tail p u a') + (tail q v c + tail q v c') ≤ 5/2 + (1-R) := by
  have hw' : ∀ X Y, Disjoint X Y → h X + g Y ≤ W :=
    fun X Y hd => by rw [add_comm]; exact hw Y X hd.symm
  have hn : 0 ≤ 1-(b+d) := sub_nonneg.mpr hbd
  by_cases hh0 : R ≤ 3 * (1-(b+d))
  · linarith only [cross hp ha hk H hv hw hbig he,cross hq hc hk K hu hw' hbig' he',hh0]
  replace hr2 := hr2.resolve_right hh0
  by_cases h0 : T.card ≤ 6
  · have h6 : (T.card:ℝ) ≤ 6 := by exact_mod_cast h0
    linarith only [cross hp ha hk H hv hw hbig he,cross hq hc hk K hu hw' hbig' he',
      hr1,hr2,mul_le_mul_of_nonneg_right h6 hn]
  have h6 : (7:ℝ) ≤ T.card := by exact_mod_cast (show 7 ≤ T.card by omega)
  have h2 := broad hp ha H hv
  have h3 := broad hq hc K hu
  have h4 := top hp hv hw hbig
  have h5 := top hq hu hw' hbig'
  have hh : (T.card - (3:ℝ)) * ((tail p u a + tail p u a') + (tail q v c + tail q v c')) ≤
      (2*T.card - (3:ℝ)) * (b+d) := by
    linarith only [h2,h3,mul_le_mul_of_nonneg_left (add_le_add h4 h5)
      (show 0 ≤ (T.card:ℝ)-3 by linarith)]
  apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ)-3 by linarith)
  have h6' := mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr hr1)
  by_cases hx : T.card ≤ 8
  · have h8 : (T.card:ℝ) ≤ 8 := by exact_mod_cast hx
    have hl : 8*(b+d) ≤ 8-R := by linarith only [hr2,mul_le_mul_of_nonneg_right h8 hn]
    linarith only [hh,h6,h6',hr1,hr2,hl,mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (T.card:ℝ)-7 by linarith)]
  have h9 : (9:ℝ) ≤ T.card := by exact_mod_cast (show 9 ≤ T.card by omega)
  linarith only [hh,h9,h6',hr1,mul_le_mul_of_nonneg_left hbd
    (show 0 ≤ 2*(T.card:ℝ)-3 by linarith)]

end HalfBarrier
end
noncomputable section
namespace HalfBarrier
open Finset HalfMenus
set_option maxHeartbeats 1500000
variable {m : ℕ} {g h p q u v : Price m} {b d : ℝ}

def rev (p u : Price m) (x : ℝ) := ∑ S, min (u S) x * p S

lemma rev.le (hp : menu p u g b) (x : ℝ) : rev p u x ≤ x := by
  have ht := sum_le_sum (s:=univ) fun S _ => mul_le_mul_of_nonneg_right (min_le_right (u S) x) (hp.prob.1 S)
  rw [← mul_sum,hp.prob.2,mul_one] at ht
  exact ht

lemma rev.eq (p u : Price m) {x : ℝ} (hu : ∀ S, u S ≤ x) :
    rev p u x = ∑ S, u S * p S :=
  sum_congr rfl fun S _ => by rw [min_eq_left (hu S)]

lemma segment (hp : menu p u g b) {x y a : ℝ} (hxy : x ≤ y)
    (ht : ∀ S, x < u S → a ≤ u S) :
    rev p u y - rev p u x ≤ (y-x)*tail p u a := by
  rw [rev,rev,tail,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [← sub_mul]
  rcases le_or_gt (u S) x with hs|hs
  · rw [min_eq_left hs,min_eq_left (hs.trans hxy),sub_self,zero_mul]
    apply mul_nonneg (sub_nonneg.mpr hxy)
    split; exact hp.prob.1 S; exact le_rfl
  rw [if_pos (ht S hs),min_eq_right hs.le]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (min_le_right _ _) le_rfl) (hp.prob.1 S)

lemma cut (hp : menu p u g b) {x y : ℝ} (hxy : x < y) :
    ∃ a, x < a ∧ a ≤ y ∧ rev p u y - rev p u x ≤ (y-x)*tail p u a := by
  let D := insert y ((univ.image u).filter fun r => x < r)
  obtain ⟨a,ha,hm⟩ := exists_min_image D id ⟨y,mem_insert_self _ _⟩
  refine ⟨a,?_,hm y (mem_insert_self _ _),segment hp hxy.le ?_⟩
  · rcases mem_insert.mp ha with h|h
    · exact h.symm ▸ hxy
    exact (mem_filter.mp h).2
  intro S hs
  exact hm _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ S),hs⟩))

lemma pairCut (hp : menu p u g b) (hq : menu q v h d) {E C x y : ℝ} (hxy : x ≤ y)
    (h : ∀ a c, x < a → a ≤ y → E-y < c → c ≤ E-x → E < a+c →
      tail p u a + tail q v c ≤ C) :
    rev p u y - rev p u x + (rev q v (E-x) - rev q v (E-y)) ≤ (y-x)*C := by
  suffices aux : ∀ (D : Finset ℝ) (l r : ℝ), x ≤ l → l ≤ r → r ≤ y →
      (∀ S, l < u S → u S < r → u S ∈ D) →
      rev p u r - rev p u l + (rev q v (E-l) - rev q v (E-r)) ≤ (r-l)*C from
    aux (univ.image u) x y le_rfl hxy le_rfl (fun S _ _ => mem_image_of_mem _ (mem_univ S))
  intro D
  refine Finset.strongInductionOn D ?_
  intro D ih l r hxl hlr hry hd
  rcases hlr.eq_or_lt with he|hl
  · subst r; simp
  by_cases hx : ∃ S, l < u S ∧ u S < r
  · obtain ⟨S,h1,h2⟩ := hx
    have hh := ih (D.erase (u S)) (erase_ssubset (hd S h1 h2))
    have hl' := hh l (u S) hxl h1.le (h2.le.trans hry) (fun A hA hA' =>
      mem_erase.mpr ⟨hA'.ne,hd A hA (hA'.trans h2)⟩)
    have hr' := hh (u S) r (hxl.trans h1.le) h2.le hry (fun A hA hA' =>
      mem_erase.mpr ⟨hA.ne',hd A (h1.trans hA) hA'⟩)
    linarith only [hl',hr']
  have hp' := segment hp hl.le (a:=r) (fun S hS => le_of_not_gt fun hS' => hx ⟨S,hS,hS'⟩)
  obtain ⟨c,hc,hc',hq'⟩ := cut hq (show E-r < E-l by linarith)
  have ht := h r c (hxl.trans_lt hl) hry (by linarith) (by linarith) (by linarith)
  linarith only [hp',hq',mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hl.le)]

end HalfBarrier
end

noncomputable section
namespace HalfBarrier
open Finset HalfMenus
set_option maxHeartbeats 1800000
variable {m : ℕ} {g h p q u v : Price m} {W E R b d : ℝ} {T U V : Bundle m}

structure cap (g h : Price m) (T : Bundle m) (W E : ℝ) : Prop where
  full : ∀ X Y, Disjoint X Y → g X + h Y ≤ W
  saveAt : ∀ X Y, Disjoint X Y → ∀ e ∈ T, e ∉ X ∪ Y → g X + h Y ≤ E

lemma cap.flip (hw : cap g h T W E) : cap h g T W E where
  full X Y hxy := by rw [add_comm]; exact hw.full Y X hxy.symm
  saveAt X Y hxy e he hn := by
    rw [add_comm]
    exact hw.saveAt Y X hxy.symm e he (by rwa [union_comm])

lemma cap.force (hw : cap g h T W E) {a c : ℝ} (hc : E < a+c) :
    barrier g h a c T := by
  intro X Y hX hY hxy e he
  by_contra hn
  linarith only [hw.saveAt X Y hxy e he hn,hX,hY,hc]

lemma cap.peak (hw : cap g h T W E) (hk : 2 ≤ T.card) (hh : h ∅ = 0)
    {S : Bundle m} {a : ℝ} (hs : under g a S) : a ≤ E := by
  obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp hk
  rcases splits hs {x} with ha|ha
  · linarith only [hh,ha,hw.saveAt {x} ∅ (by simp) y hy (by simp [hxy.symm])]
  linarith only [hh,ha,hw.saveAt (univ \ {x}) ∅ (by simp) x hx (by simp)]

lemma fee (hp : menu p u g b) (hq : menu q v h d) (hk : 2 ≤ T.card)
    (hw : cap g h T W E) (hr1 : R ≤ 1) (hr2 : R ≤ (T.card:ℝ) * (1-(b+d)) ∨ R ≤ 3 * (1-(b+d))) (hbd : b+d ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ E) :
    rev p u y - rev p u x + (rev q v (E-x) - rev q v (E-y)) ≤
      (y-x)*(4/3 + (1-R)) := by
  apply pairCut hp hq hxy
  intro a c ha _ hc _ ht
  exact charge hp hq (hx.trans_lt ha) (by linarith) hk (hw.force ht) hr1 hr2 hbd

lemma upperFee (hp : menu p u g b) (hq : menu q v h d) (hw : cap g h T W E)
    {x y : ℝ} (hx : W ≤ x + v V) (hxy : x ≤ y) :
    rev p u y - rev p u x ≤ (y-x) * b := by
  rcases hxy.eq_or_lt with he|hl
  · subst y; simp
  obtain ⟨a,ha,_,ht⟩ := cut hp hl
  exact ht.trans (mul_le_mul_of_nonneg_left
    (top hp (hq.cover V) hw.full (by linarith)) (sub_nonneg.mpr hxy))

lemma duplex (hp : menu p u g b) (hq : menu q v h d) (hk : 2 ≤ T.card)
    (hw : cap g h T W E) (hr1 : R ≤ 1) (hr2 : R ≤ (T.card:ℝ) * (1-(b+d)) ∨ R ≤ 3 * (1-(b+d))) (hbd : b+d ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ W-E) (hs'' : s ≤ u U + v V - W) :
    let x := E - v V
    let y := E - u U
    rev p u (x+s) - rev p u x + (rev p u (u U) - rev p u (u U-s)) +
    (rev q v (y+s) - rev q v y + (rev q v (v V) - rev q v (v V-s))) ≤
      s*(5/2 + (1-R)) := by
  dsimp only
  rcases hs.eq_or_lt with he|hl
  · rw [← he]; simp
  have hu := hw.peak hk hq.base (hp.cover U)
  have hv := hw.flip.peak hk hp.base (hq.cover V)
  obtain ⟨a,ha,ha1,hA⟩ := cut hp (show E-v V < E-v V+s by linarith)
  obtain ⟨a',ha',_,hA'⟩ := cut hp (show u U-s < u U by linarith)
  obtain ⟨c,hc,hc1,hC⟩ := cut hq (show E-u U < E-u U+s by linarith)
  obtain ⟨c',hc',_,hC'⟩ := cut hq (show v V-s < v V by linarith)
  have hn := doubleCharge hp hq (a:=a) (c:=c) (a':=a') (c':=c') (by linarith) (by linarith)
    hk (U:=U) (V:=V) (hp.cover U) (hq.cover V) (hw.force (by linarith))
    (hw.flip.force (by linarith)) hw.full (by linarith) (by linarith) (by linarith)
    (by linarith) hr1 hr2 hbd
  linarith only [hA,hA',hC,hC',mul_le_mul_of_nonneg_left hn hs]

end HalfBarrier
end
noncomputable section
namespace HalfBarrier
open Finset HalfMenus
set_option maxHeartbeats 2400000
variable {m : ℕ} {g h p q u v : Price m} {W E R b d : ℝ} {T U V : Bundle m}

lemma pieces (D L : ℝ) (hd : 0 < D) (hl : 0 ≤ L) :
    ∃ s t r : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ r ∧ s+t ≤ L ∧ D = 2*s+t+r ∧ (r = 0 ∨ s = L) ∧
      (s = 0 ∨ s+t = L) := by
  rcases le_or_gt D L with h|h
  · exact ⟨0,D,0,le_rfl,hd.le,le_rfl,by linarith,by ring,Or.inl rfl,Or.inl rfl⟩
  rcases le_or_gt D (2*L) with h'|h'
  · exact ⟨D-L,2*L-D,0,by linarith,by linarith,le_rfl,by linarith,by ring,Or.inl rfl,Or.inr (by ring)⟩
  exact ⟨L,0,D-2*L,hl,le_rfl,by linarith,by linarith,by ring,Or.inr rfl,Or.inr (by ring)⟩

lemma account (hp : menu p u g b) (hq : menu q v h d) (hk : 2 ≤ T.card)
    (hw : cap g h T W E) (hr1 : R ≤ 1) (hr2 : R ≤ (T.card:ℝ) * (1-(b+d)) ∨ R ≤ 3 * (1-(b+d))) (hbd : b+d ≤ 1)
    (hE : E ≤ W) (U V : Bundle m) :
    rev p u (u U) + rev q v (v V) + (W-E)*R ≤ 7/6*W := by
  have hu := hw.peak hk hq.base (hp.cover U)
  have hv := hw.flip.peak hk hp.base (hq.cover V)
  have hn : 0 ≤ E := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    linarith only [hp.base,hq.base,hw.saveAt ∅ ∅ (by simp) x hx (by simp)]
  rcases le_or_gt (u U + v V) E with hab|hab
  · linarith only [hE,hn,hab,rev.le hp (u U),rev.le hq (v V),
      mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hE)]
  obtain ⟨s,t,r,hs,ht,hr,hst,he,hr',hs'⟩ := pieces (u U + v V - E) (W-E)
    (sub_pos.mpr hab) (sub_nonneg.mpr hE)
  let x := E-v V
  let y := E-u U
  have h1 :
      rev p u (x+s) - rev p u x + (rev p u (u U) - rev p u (u U-s)) +
      (rev q v (y+s) - rev q v y + (rev q v (v V) - rev q v (v V-s))) ≤
      s*(5/2 + (1-R)) := by
    rcases hs' with hs0|hl
    · rw [hs0]; simp
    exact duplex hp hq hk hw hr1 hr2 hbd hs (by linarith) (by linarith)
  have he1 : x + (2*s+t+r) = u U := by unfold x; linarith
  have he2 : y + (2*s+t+r) = v V := by unfold y; linarith
  have h2 :
      rev p u (x+s+t) - rev p u (x+s) + (rev q v (y+s+t) - rev q v (y+s)) ≤
      t*(4/3 + (1-R)) := by
    rcases hr' with hr0|hl
    · have h := fee hp hq hk hw hr1 hr2 hbd (x:=x+s) (y:=x+s+t)
        (by unfold x; linarith) (by linarith) (by linarith)
      rw [show E-(x+s) = y+s+t by unfold x y; linarith,
        show E-(x+s+t) = y+s by unfold x y; linarith,
        show x+s+t-(x+s) = t by ring] at h
      exact h
    rw [show t = 0 by linarith]; simp
  have h3 :
      rev p u (u U-s) - rev p u (x+s+t) + (rev q v (v V-s) - rev q v (y+s+t)) ≤ r := by
    rcases hr' with hr0|hl
    · rw [show u U-s = x+s+t by linarith,show v V-s = y+s+t by linarith]; linarith
    have hg := upperFee hp hq hw (V:=V) (x:=x+s+t) (y:=u U-s) (by unfold x; linarith) (by linarith)
    have hh := upperFee hq hp hw.flip (V:=U) (x:=y+s+t) (y:=v V-s) (by unfold y; linarith) (by linarith)
    rw [show u U-s-(x+s+t) = r by linarith] at hg
    rw [show v V-s-(y+s+t) = r by linarith] at hh
    linarith only [hg,hh,mul_le_mul_of_nonneg_left hbd hr]
  have hh : 2*t+3*s ≤ W := by linarith
  have hx := rev.le hp x
  have hy := rev.le hq y
  have hxy : x + y = E-(2*s+t+r) := by unfold x y; linarith
  linarith only [h1,h2,h3,hh,hx,hy,hxy,mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr hr1)]

end HalfBarrier
end

open Finset

theorem half_bundle_price_reserve_options
    {m : ℕ} (b d W E R : ℝ) (T : Finset (Fin m)) (p q g h u v : Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1) (hk : 2 ≤ T.card)
    (he : E ≤ W) (hr1 : R ≤ 1) (hr2 : R ≤ (T.card:ℝ) * (1-(b+d)) ∨ R ≤ 3 * (1-(b+d)))
    (hp : p ∈ Lottery ℝ (Finset (Fin m))) (hq : q ∈ Lottery ℝ (Finset (Fin m)))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S A B, S ⊆ A ∪ B → u S ≤ g A ∨ u S ≤ g B)
    (ht : ∀ S A B, S ⊆ A ∪ B → v S ≤ h A ∨ v S ≤ h B)
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W)
    (ho : ∀ A B, Disjoint A B → ∀ e ∈ T, e ∉ A ∪ B → g A + h B ≤ E) :
    (∑ S, u S * p S) + (∑ S, v S * q S) + (W-E)*R ≤ 7/6*W := by
  have hp0 : HalfBarrier.menu p u g b := ⟨hb,hp,hp',hg0,hs⟩
  have hq0 : HalfBarrier.menu q v h d := ⟨hd,hq,hq',hh0,ht⟩
  have hd0 : HalfBarrier.cap g h T W E := ⟨hw,ho⟩
  obtain ⟨U,_,hu⟩ := exists_max_image univ u univ_nonempty
  obtain ⟨V,_,hv⟩ := exists_max_image univ v univ_nonempty
  have h0 := HalfBarrier.account hp0 hq0 hk hd0 hr1 hr2 hbd he U V
  rwa [HalfBarrier.rev.eq p u (fun S => hu S (mem_univ _)),
    HalfBarrier.rev.eq q v (fun S => hv S (mem_univ _))] at h0
