import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsFourArrangedStart
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsFourUpperPair
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.Tcs.G

/-!
# epmms_four_agents_exact_partition

Topic: fair_division   Node: 90be9097ac45

Provenance: formalization of a published result. Source: arXiv:2612.28336, Theorem 3.1. The argument here uses minimum sums of squares for the upper redivisions.

For four agents and any number of goods every nonnegative additive instance admits an exact epistemic pairwise maximin share allocation.
-/

set_option maxHeartbeats 2000000
open Finset E3130
namespace E3130
variable {m : ℕ} {u : J4 → Fin m → ℝ} {x : J4 → Goods m} {a b c d z : J4}
lemma common4 (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u) (arr : arranged u x a b c d z)
    {h k} (ch : likes u x c h) (dk : likes u x d k) : h=k := by
  obtain ⟨hx,e,az,B,cn,dn⟩ := arr
  have hz : h ≠ z := by rintro rfl;exact cn ch
  have kz : k ≠ z := by rintro rfl;exact dn dk
  by_contra ne
  obtain ⟨w,hw⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z,h,k} : Finset J4).card < (univ : Finset J4).card by
      rw [card_univ,Fintype.card_fin]
      simp [Ne.symm hz,Ne.symm kz,ne])
  simp at hw
  exact bad (win4 hx e (show quad z w h k by grind [quad]) az (B w (by grind)) ch dk)

lemma lower4 (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u) (arr : arranged u x a b c d z)
    {h w k} (p : quad z h w k) (ch : likes u x c h) (dk : likes u x d h)
    (top : ∀ t, vslot u x c t ≤ vslot u x c h) :
    vslot u x c w < vslot u x c z ∧ vslot u x c k < vslot u x c z := by
  have dn (t) (nt : t ≠ h) : ¬ likes u x d t := fun g => nt (common4 hu bad arr ch g).symm
  obtain ⟨hx,e,az,B,cn,dz⟩ := arr
  let v := vslot u x c
  have move (l r) (q : quad z h l r) (t : v r ≤ v l) : v l < v z := by
    by_contra! ge
    have p' : quad z r h l := by grind [quad]
    have g := epmms_four_upper_pair hu bad hx e p' az (B _ (by grind [quad]))
      (dn _ (by grind [quad])) (bottom4 p' (top _) ge (top _) t)
    exact dz g.1
  rcases le_total (v k) (v w) with q|q
  · exact ⟨move w k p q,q.trans_lt (move w k p q)⟩
  have g := move k w (by grind [quad]) q
  exact ⟨q.trans_lt g,g⟩

lemma move4 (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u) (arr : arranged u x a b c d z) :
    ∃ y w, arranged u y b c a d w ∧ vslot u y d w < vslot u x d z := by
  have h0 := arr
  obtain ⟨hx,e,az,B,cn,dn⟩ := h0
  obtain ⟨h,ch,tc⟩ := fav u hu x hx c
  obtain ⟨l,dl,td⟩ := fav u hu x hx d
  have hl := common4 hu bad arr ch dl
  subst l
  have zh : z ≠ h := by rintro rfl; exact cn ch
  obtain ⟨w,k,p⟩ := complete4 zh
  obtain ⟨cw,ck⟩ := lower4 hu bad arr p ch dl tc
  have arr' : arranged u x a b d c z := ⟨hx,by grind [quad],az,B,dn,cn⟩
  obtain ⟨dw,dk⟩ := lower4 hu bad arr' p dl ch td
  have nd (r) (nr : r ≠ h) : ¬ likes u x d r := fun g => nr (common4 hu bad arr ch g).symm
  have step (r s) (q : quad z h r s) (lr : vslot u x c r ≤ vslot u x c s)
      (rz : vslot u x c r < vslot u x c z) (sz : vslot u x c s < vslot u x c z)
      (rd : vslot u x d r < vslot u x d z) :
      ∃ y w, arranged u y b c a d w ∧ vslot u y d w < vslot u x d z := by
    have ar : ¬ likes u x a r := by
      intro g
      have q' : quad r s z h := by grind [quad]
      have f := epmms_four_upper_pair hu bad hx e q' g (B _ (by grind [quad]))
        (nd _ (by grind [quad])) (bottom4 q' rz.le (tc _) sz.le (tc _))
      exact nd _ (by grind [quad]) f.1
    have least : ∀ j, vslot u x c r ≤ vslot u x c j := by
      intro j
      rcases cover4 q j with ej|ej|ej|ej <;> subst j
      · exact rz.le
      · exact tc _
      · exact le_rfl
      · exact lr
    obtain ⟨y,hy,f,ac⟩ := upper u hu x hx c {r} (by
      intro t ht j _; rw [mem_singleton.mp ht]; exact least j)
    have yr := f r (by simp)
    refine ⟨y,r,⟨hy,by grind [quad],?_,fun j ne => ac _ (by simpa),?_,?_⟩,?_⟩
    · unfold likes;rw [yr];exact B _ (by grind [quad])
    · unfold likes;rw [yr];exact ar
    · unfold likes;rw [yr];exact nd _ (by grind [quad])
    · unfold vslot;rw [yr];exact rd
  rcases le_total (vslot u x c w) (vslot u x c k) with le|le
  · exact step w k p le cw ck dw
  exact step k w (by grind [quad]) le ck cw dk
end E3130

theorem epmms_four_agents_exact_partition (m : ℕ) (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) :
    ∃ σ : Fin m → Fin 4, is_alpha_epmms_goods 1 u σ := by
  classical
  change Sol u
  by_contra bad
  obtain ⟨x,a,b,c,d,z,h⟩ := epmms_four_arranged_start hu bad
  let L := univ.filter fun B : Goods m =>
    ∃ y i j k w, arranged u y i j k d w ∧ y w = B
  have l : x z ∈ L := mem_filter.mpr ⟨mem_univ _,x,a,b,c,z,h,rfl⟩
  obtain ⟨B,hB,mn⟩ := exists_min_image L (worth (u d)) ⟨_,l⟩
  obtain ⟨y,i,j,k,w,arr,rfl⟩ := (mem_filter.mp hB).2
  obtain ⟨t,f,r,lt⟩ := move4 hu bad arr
  exact lt.not_ge (mn (t f) (mem_filter.mpr ⟨mem_univ _,t,j,k,i,f,r,rfl⟩))
