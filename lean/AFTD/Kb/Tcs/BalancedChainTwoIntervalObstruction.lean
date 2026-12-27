import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainBridgeConvex
import AFTD.Kb.Tcs.BalancedChainBridgeObstruction

/-!
# balanced_chain_two_interval_obstruction

Topic: combinatorics   Node: fa70a684e921

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

On the 384 ordered labels there is a 192-set N such that no nested sequence indexed by the naturals up to rank 50 has size i and twice its intersection size with N within one of i, with its complement a union of at most two intervals, at all ranks i from zero through 50.
-/

namespace BridgeWord
open Finset
private def seg (p k : ℕ) : Finset (Fin 384) :=
  univ.filter fun x => p ≤ x.val ∧ x.val < p+k

private theorem inSeg {p k : ℕ} {x : Fin 384} :
    x ∈ seg p k ↔ p ≤ x.val ∧ x.val < p+k := by
  simp [seg]

private theorem len (p k : ℕ) (h : p+k < 384) : (seg p k).card = k := by
  have e : seg p k = Ico (⟨p,by omega⟩ : Fin 384) ⟨p+k,h⟩ := by
    ext x
    rw [inSeg,mem_Ico]
    rfl
  rw [e, Fin.card_Ico]
  simp

private def slot (i : Fin 192) : Fin 384 :=
  ⟨28+43*(i.val/24)+i.val%24+3*(i.val%24/12), by omega⟩

private theorem distinct : Function.Injective slot := by
  intro i j h
  have := congrArg Fin.val h
  simp only [slot] at this
  have hq : i.val/24 = j.val/24 := by omega
  have hs : i.val%24/12 = j.val%24/12 := by
    rcases lt_trichotomy (i.val%24) (j.val%24) with h1|h1|h1 <;> omega
  exact Fin.ext (by omega)

private theorem locate (x : Fin 384) (hx : x ∈ univ.image slot) :
    ∃ r : ℕ, r < 8 ∧ x ∈ seg (28+43*r) 12 ∪ seg (28+43*r+15) 12 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  refine ⟨i.val/24, by omega, ?_⟩
  simp only [mem_union,inSeg,slot]
  omega

end BridgeWord

open Finset BridgeWord
set_option maxHeartbeats 2400000 in

theorem balanced_chain_two_interval_obstruction :
    ∃ N : Finset (Fin 384), N.card = 192 ∧
      ¬ ∃ A : ℕ → Finset (Fin 384), Monotone A ∧
      ∀ i, i ≤ 50 → (A i).card = i ∧
        i ≤ 2 * (A i ∩ N).card + 1 ∧ 2 * (A i ∩ N).card ≤ i + 1 ∧
        ∃ a b c d : ℕ, ∀ x : Fin 384,
          x ∉ A i ↔ (a ≤ x.val ∧ x.val < b) ∨ (c ≤ x.val ∧ x.val < d) := by
  classical
  let N := univ.image slot
  refine ⟨N,by unfold N; rw [card_image_of_injective _ distinct]; simp,?_⟩
  rintro ⟨A,hm,h⟩
  have hc := fun i hi => (h i hi).1
  have hd := fun i hi => And.intro (h i hi).2.1 (h i hi).2.2.1
  have bounds (x : Fin 384) (hx : x ∈ N) : 28 ≤ x.val ∧ x.val < 356 := by
    obtain ⟨g,hg,hx⟩ := locate x hx
    simp only [mem_union,inSeg] at hx
    omega
  have cv := balanced_chain_bridge_convex A N bounds hm hd hc (fun i hi => (h i hi).2.2.2)
  have c2 : (A 2 ∩ N).card = 1 := by have := hd 2 (by decide); omega
  obtain ⟨x,hx⟩ := card_eq_one.mp c2
  have hx' : x ∈ A 2 ∩ N := hx.symm ▸ mem_singleton_self _
  obtain ⟨g,hg,hg'⟩ := locate x (mem_inter.mp hx').2
  let p := 28+43*g
  let P := seg p 12
  let R := seg (p+15) 12
  let M := seg (p+12) 3
  have px : p ≤ x.val ∧ x.val < p+27 := by
    simp only [mem_union,inSeg] at hg'
    unfold p
    omega
  have pp : 28 ≤ p ∧ p+27 ≤ 356 := by unfold p; omega
  have sizes : P.card = 12 ∧ R.card = 12 ∧ M.card = 3 :=
    ⟨len _ _ (by omega),len _ _ (by omega),len _ _ (by omega)⟩
  have disM : Disjoint M N := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨j,hj,s⟩ := locate z hz'
    simp only [M,inSeg,p] at hz
    simp only [mem_union,inSeg] at s
    omega
  have bad : ∃ i : ℕ, i ≤ 50 ∧ ¬ (A i ∩ N) ⊆ P ∪ R := by
    refine ⟨50,le_rfl,fun e => ?_⟩
    have := (card_le_card e).trans (card_union_le _ _)
    have := hd 50 le_rfl
    omega
  let t := Nat.find bad
  obtain ⟨ht,hn⟩ : t ≤ 50 ∧ ¬ (A t ∩ N) ⊆ P ∪ R := Nat.find_spec bad
  have et : 2 < t := by
    by_contra! hle
    apply hn
    intro w hw
    have hh : w ∈ A 2 ∩ N := mem_inter.mpr
      ⟨hm hle (mem_inter.mp hw).1,(mem_inter.mp hw).2⟩
    rw [hx,mem_singleton] at hh
    exact hh.symm ▸ hg'
  let v := t-1
  have vt : v < t := by unfold v; omega
  have vn : A v ∩ N ⊆ P ∪ R := by
    by_contra hh
    exact Nat.find_min bad vt ⟨by omega,hh⟩
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
  obtain ⟨ya,yn⟩ := mem_inter.mp hy
  have yv : y ∉ A v := fun hy => hy' (vn (mem_inter.mpr ⟨hy,yn⟩))
  have lone : A t \ A v = {y} := by
    have he := card_sdiff_add_card_eq_card (show A v ⊆ A t from hm vt.le)
    rw [hc t ht,hc v (by omega)] at he
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ya,yv⟩))
      (by rw [card_singleton]; unfold v at *; omega)).symm
  have outside : y.val+16 < p ∨ p+43 ≤ y.val := by
    obtain ⟨j,hj,loc⟩ := locate y yn
    simp only [mem_union,inSeg] at loc
    simp only [P,R,p,mem_union,inSeg] at hy'
    unfold p
    omega
  let b := if y.val < p then p-16 else p+27
  have bys := bounds y yn
  have bo : (b+16 = p ∧ y.val < b) ∨ (b = p+27 ∧ b+16 ≤ y.val) := by
    unfold b
    split <;> omega
  let J := seg b 16
  have bnd : 28 ≤ b ∧ b+16 ≤ 356 := by omega
  have jsize : J.card = 16 := len _ _ (by omega)
  have JN : Disjoint J N := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨j,hj,s⟩ := locate z hz'
    rw [inSeg] at hz
    simp only [mem_union,inSeg] at s
    unfold p at bo
    omega
  have jv : J ⊆ A v := by
    intro w hw
    rw [inSeg] at hw
    have xa := hm et.le (mem_inter.mp hx').1
    have wt : w ∈ A t := by
      rcases bo with left|right
      · exact cv t ht y w x (by omega) (by omega) (by omega) (by omega) ya xa
      · exact cv t ht x w y (by omega) (by omega) (by omega) (by omega) xa ya
    by_contra no
    have hh : w ∈ A t \ A v := mem_sdiff.mpr ⟨wt,no⟩
    rw [lone,mem_singleton] at hh
    subst w
    omega
  have hit : ∃ i, i ≤ v ∧ (A i ∩ J).Nonempty :=
    ⟨v,le_rfl,by
      rw [inter_eq_right.mpr jv]
      exact card_pos.mp (by omega)⟩
  let u := Nat.find hit
  obtain ⟨uv,z,hz⟩ : u ≤ v ∧ (A u ∩ J).Nonempty := Nat.find_spec hit
  obtain ⟨za,zj⟩ := mem_inter.mp hz
  have up : 0 < u := by have := hc u (by omega); have := card_pos.mpr (show (A u).Nonempty from ⟨z,za⟩); omega
  have jb : 15 ≤ (J \ A u).card := by
    have step := card_sdiff_add_card_eq_card (show A (u-1) ⊆ A u from hm (by omega))
    rw [hc u (by omega),hc (u-1) (by omega)] at step
    have sub : J ∩ A u ⊆ A u \ A (u-1) := by
      intro w hw
      refine mem_sdiff.mpr ⟨(mem_inter.mp hw).2, fun wm => ?_⟩
      exact Nat.find_min hit (show u-1 < u by omega)
        ⟨by omega,w,mem_inter.mpr ⟨wm,(mem_inter.mp hw).1⟩⟩
    have := card_le_card sub
    have := card_sdiff_add_card_inter J (A u)
    omega
  have core (L F : Finset (Fin 384)) (l : L.card = 12) (r : F.card = 12)
      (hn : A v ∩ N ⊆ L ∪ F)
      (hl : ∀ i, u ≤ i → i ≤ v → (A i ∩ L).Nonempty → M ⊆ A i)
      (hr : ∀ i, u ≤ i → i ≤ v → (A i ∩ M).Nonempty → F ⊆ A i) : False :=
    balanced_chain_bridge_obstruction A N L F (J \ A u) M u v uv hm
      (fun i _ hi => hd i (by omega)) (fun i _ hi => hc i (by omega))
      l.le r.le jb sizes.2.2.ge
      (disjoint_left.mpr (fun _ hw => disjoint_left.mp JN (mem_sdiff.mp hw).1)) disM
      (disjoint_left.mpr (fun _ hw => (mem_sdiff.mp hw).2))
      (fun _ hw => jv (mem_sdiff.mp hw).1) hn hl hr
  rw [inSeg] at zj
  rcases bo with left|right
  · apply core R P sizes.2.1 sizes.1 (by rw [union_comm]; exact vn)
    all_goals
      rintro i ui iv ⟨w,hw⟩ a ha
      obtain ⟨wa,ws⟩ := mem_inter.mp hw
      rw [inSeg] at ws ha
      exact cv i (by omega) z a w (by omega) (by omega) (by omega) (by omega) (hm ui za) wa
  · apply core P R sizes.1 sizes.2.1 vn
    all_goals
      rintro i ui iv ⟨w,hw⟩ a ha
      obtain ⟨wa,ws⟩ := mem_inter.mp hw
      rw [inSeg] at ws ha
      exact cv i (by omega) w a z (by omega) (by omega) (by omega) (by omega) wa (hm ui za)
