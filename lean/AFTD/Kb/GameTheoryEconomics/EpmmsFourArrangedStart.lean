import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsFourUpperPair
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.Tcs.G

/-!
# epmms_four_arranged_start

Topic: fair_division   Node: 5741cc97d7bf

Provenance: helper lemma. arXiv:2612.28336, Theorem 3.1, Step 1.

A hypothetical four-agent counterexample admits an arrangement with one distinguished bundle accepted by one agent and rejected by two others, with the remaining agent accepting all three other bundles.
-/

set_option maxHeartbeats 2000000
open Finset E3130
namespace E3130
lemma extreme4 {z : J4} (v : J4 → ℝ) :
    ∃ w h k, quad z w h k ∧ (∀ t, t ≠ z → v w ≤ v t) ∧ v k ≤ v h := by
  obtain ⟨w,hw,minw⟩ := exists_min_image (univ.erase z) v (card_pos.mp (by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];decide))
  have wz := (mem_erase.mp hw).1
  obtain ⟨h,k,p⟩ := complete4 wz.symm
  have e (t) (ht : t ≠ z) := minw t (mem_erase.mpr ⟨ht,mem_univ _⟩)
  rcases le_total (v k) (v h) with s|s
  · exact ⟨w,h,k,p,e,s⟩
  exact ⟨w,k,h,by grind [quad],e,s⟩
lemma bottom4 {z w h k : J4} {v : J4 → ℝ} (p : quad z w h k)
    (a : v z ≤ v h) (b : v z ≤ v k) (c : v w ≤ v h) (d : v w ≤ v k) :
    ∀ f ∈ ({z,w} : Finset J4), ∀ t, t ∉ ({z,w} : Finset J4) → v f ≤ v t := by
  intro f hf t ht
  have := cover4 p t
  simp only [mem_insert,mem_singleton] at hf ht
  grind

lemma one_four {m : ℕ} {u : J4 → Fin m → ℝ} (hu : ∀ i g, 0 ≤ u i g)
    (bad : ¬ Sol u) {x : J4 → Goods m} (hx : part x)
    {a b c d z} (e : quad a b c d) (A : ∀ j, likes u x a j)
    (minz : ∀ j, vslot u x b z ≤ vslot u x b j) (C : likes u x c z) :
    likes u x d z ∧ ¬ (∀ j, vslot u x d z ≤ vslot u x d j) := by
  let v := vslot u x b
  obtain ⟨w,h,k,p,mw,kh⟩ := extreme4 (z:=z) v
  have wh := mw h (by grind [quad])
  have wk := mw k (by grind [quad])
  have bh : likes u x b h := by
    apply best u hu x hx
    intro t
    change v t ≤ v h
    have zh : v z ≤ v h := minz _
    have := cover4 p t
    grind
  have dw : ¬ likes u x d w := fun g => bad (win4 hx
    (show quad c d b a by grind [quad]) p C g bh (A _))
  have r := epmms_four_upper_pair hu bad hx (show quad c a b d by grind [quad])
    p C (A w) dw (bottom4 p (minz _) (minz _) wh wk)
  exact ⟨r.1,fun e => r.2.not_ge (e _)⟩
end E3130

theorem epmms_four_arranged_start {m : ℕ} {u : J4 → Fin m → ℝ} (hu : ∀ i g, 0 ≤ u i g)
    (bad : ¬ Sol u) : ∃ x a b c d z, arranged u x a b c d z := by
  obtain ⟨x,hx,A⟩ := divider u hu 0
  have first (b c d z) (e : quad 0 b c d) (m : ∀ j, vslot u x b z ≤ vslot u x b j)
      (h : ¬ (likes u x c z ∨ likes u x d z)) :
      ∃ y a b c d z, arranged u y a b c d z := by
    obtain ⟨y,hy,fy,ay⟩ := upper u hu x hx b {z} (by
      intro i hi j _
      rw [mem_singleton.mp hi]
      exact m j)
    have yz := fy z (by simp)
    refine ⟨y,0,b,c,d,z,hy,e,?_,fun j hj => ay j (by simpa),?_,?_⟩
    · unfold likes; rw [yz]; exact A _
    · unfold likes; rw [yz]; exact fun g => h (Or.inl g)
    · unfold likes; rw [yz]; exact fun g => h (Or.inr g)
  by_contra none
  have claim (b c d z) (e : quad 0 b c d) (m : ∀ j, vslot u x b z ≤ vslot u x b j) :
      likes u x c z ∧ ¬ (∀ j, vslot u x c z ≤ vslot u x c j) := by
    have w : likes u x c z ∨ likes u x d z := by
      by_contra h
      exact none (first b c d z e m h)
    have hd := w.elim (fun h => (one_four hu bad hx e A m h).1) id
    exact one_four hu bad hx (show quad 0 b d c by grind [quad]) A m hd
  obtain ⟨r,hr⟩ := last (i:=1) u x
  obtain ⟨s,hs⟩ := last (i:=2) u x
  obtain ⟨t,ht⟩ := last (i:=3) u x
  have i := claim 1 2 3 r (by unfold quad;decide) hr
  have j := claim 2 3 1 s (by unfold quad;decide) hs
  have k := claim 3 1 2 t (by unfold quad;decide) ht
  have rs : r ≠ s := by rintro rfl;exact i.2 hs
  have st : s ≠ t := by rintro rfl;exact j.2 ht
  have tr : t ≠ r := by rintro rfl;exact k.2 hr
  obtain ⟨z,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r,s,t} : Finset J4).card < (univ : Finset J4).card by
      rw [card_univ,Fintype.card_fin]
      simp [rs,st,Ne.symm tr])
  have p : quad r s t z := by simp at hz;grind [quad]
  exact bad (win4 hx (show quad 2 3 1 0 by unfold quad;decide) p i.1 j.1 k.1 (A _))
