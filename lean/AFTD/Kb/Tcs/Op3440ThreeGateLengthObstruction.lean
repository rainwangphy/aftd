import AFTD.Prelude
import AFTD.Kb.Tcs.Support

/-!
# op3440_three_gate_length_obstruction

Topic: graphs   Node: 0628a620e444

Provenance: helper lemma. Auxiliary three-contact model in work on OP-3440, arXiv:2612.14683, Conjecture 1. Experiments 61516 and 61518. The example tests a proposed estimate for an exterior component, leaving the original conjecture open.

For each nonempty set X count its outside neighbors plus the number of the three designated gates meeting X. There exists a graph on 0 through 22, with gates the whole vertex set, the singleton 5 and the singleton 11, in which the count is always at least three. There is a simple path P of length 22 from 0 to 22. For every pair of simple paths R from an arbitrary vertex to 11 and S from 5 to 11, the sum of their orders is strictly smaller than the order of P.
-/

namespace OP3440.Stretched
open SimpleGraph SimpleGraph.Walk Finset

lemma spine (G : SimpleGraph (Fin 23))
    (hs : ∀ x y : Fin 23, x.val + 1 = y.val → G.Adj x y) :
    ∃ P : G.Walk 0 22, P.IsPath ∧ P.length = 22 := by
  have aux (n : ℕ) (x : Fin 23) (hx : x.val + n = 22) :
      ∃ q : G.Walk x 22, q.IsPath ∧ q.length = n ∧ ∀ y ∈ q.support, x.val ≤ y.val := by
    induction n generalizing x with
    | zero =>
      have h : x = 22 := Fin.ext (by simpa using hx)
      subst x
      exact ⟨.nil,IsPath.nil,rfl,by simp⟩
    | succ n ih =>
      let y : Fin 23 := ⟨x.val+1,by omega⟩
      have hy : x.val+1 = y.val := rfl
      obtain ⟨r,hr,he,hm⟩ := ih y (by omega)
      let e := hs x y hy
      refine ⟨cons e r,(cons_isPath_iff _ _).mpr ⟨hr,?_⟩,by simp [he],?_⟩
      · intro h; have := hm _ h; omega
      intro z hz
      rw [support_cons,List.mem_cons] at hz
      rcases hz with rfl|h
      · exact le_rfl
      have := hm _ h
      omega
  obtain ⟨q,hq,he,_⟩ := aux 22 0 rfl
  exact ⟨q,hq,he⟩

lemma bound (p : Fin 23 → Fin 23) (d : Fin 23 → ℕ)
    (hd : ∀ x, d x ≤ 6) (step : ∀ x, p x ≠ x → d (p x) + 1 = d x)
    (G : SimpleGraph (Fin 23))
    (adj : ∀ x y, G.Adj x y → x ≠ y ∧ ((y = 11 ∨ p x = y) ∨ x = 11 ∨ p y = x)) :
    ∀ {x t : Fin 23} (q : G.Walk x t), t = 11 → q.IsPath →
      q.length ≤ d x + 7 ∧ (p x ∉ q.support → q.length + d x ≤ 7) := by
    intro x t q
    induction q with
    | nil =>
      intro _ _
      simp only [length_nil]
      exact ⟨Nat.zero_le _, fun _ => by rw [zero_add]; exact (hd _).trans (by decide)⟩
    | @cons x y t e q ih =>
      intro htz hq
      subst t
      obtain ⟨ht,hn⟩ := (cons_isPath_iff e q).mp hq
      have hx : x ≠ 11 := fun h => hn (h.symm ▸ q.end_mem_support)
      rw [length_cons]
      by_cases hy : y = 11
      · subst y
        rw [(isPath_iff_nil.mp ht).eq_nil]
        have := hd x
        simp only [length_nil]
        omega
      obtain ⟨hu,hv⟩ := ih rfl ht
      have he0 : x ≠ y ∧ ((y = 11 ∨ p x = y) ∨ x = 11 ∨ p y = x) := adj x y e
      rcases he0.2 with (h|h)|h|h
      · contradiction
      · have he := step x (by rw [h]; exact he0.1.symm)
        rw [h] at he
        exact ⟨by omega, fun h' => (h' (by rw [h,support_cons]; simp)).elim⟩
      · contradiction
      · have he := step y (by rw [h]; exact he0.1)
        rw [h] at he
        have := hv (by rw [h]; exact hn)
        omega

end OP3440.Stretched

open SimpleGraph SimpleGraph.Walk Finset in
theorem op3440_three_gate_length_obstruction :
    ∃ G : SimpleGraph (Fin 23),
      (∀ X : Finset (Fin 23), X.Nonempty →
        ∃ D : Finset (Fin 23), (∀ v, v ∈ D ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v) ∧
          3 ≤ D.card + 1 + (if 5 ∈ X then 1 else 0) + (if 11 ∈ X then 1 else 0)) ∧
      ∃ P : G.Walk 0 22, P.IsPath ∧ P.length = 22 ∧
        ∀ a : Fin 23, ∀ (R : G.Walk a 11) (S : G.Walk 5 11), R.IsPath → S.IsPath →
          R.length + S.length + 1 < P.length := by
  let p (x : Fin 23) := if x.val = 17 then (5 : Fin 23) else
    if x.val = 11 ∨ x.val = 5 then x else if x.val < 5 ∨ (11 < x.val ∧ x.val < 17) then x+1 else x-1
  let d (x : Fin 23) := if x.val ≤ 11 then x.val - 5 + (5 - x.val) else x.val - 17 + (17 - x.val) + 1
  let G := SimpleGraph.fromRel fun i j : Fin 23 => j = 11 ∨ p i = j
  have hd : ∀ x, d x ≤ 6 := by unfold d; decide +kernel
  have drop : ∀ x, x ≠ 11 → x ≠ 5 → p x ≠ 11 ∧ d (p x) + 1 = d x := by
    unfold d p
    decide +kernel
  have step : ∀ x, p x ≠ x → d (p x) + 1 = d x := by unfold p d; decide +kernel
  have bound := @OP3440.Stretched.bound p d hd step G (fun _ _ e => e)
  refine ⟨G,?_,?_⟩
  · intro X hX
    classical
    let D := univ.filter fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v
    have mem : ∀ v, v ∈ D ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v := fun _ => by simp [D]
    refine ⟨D,mem,?_⟩
    by_cases hz : (11 : Fin 23) ∈ X
    · by_cases hb : (5 : Fin 23) ∈ X
      · simp [hb,hz]
      have hc : 0 < D.card := card_pos.mpr ⟨5,(mem _).mpr ⟨hb,11,hz,by unfold G p; decide⟩⟩
      simp only [if_pos hz,if_neg hb]
      omega
    obtain ⟨x,hx,hm⟩ := exists_min_image X d hX
    have hxz : x ≠ 11 := by rintro rfl; contradiction
    have hzd : (11 : Fin 23) ∈ D := (mem _).mpr ⟨hz,x,hx,hxz,.inl (.inl rfl)⟩
    by_cases hb : (5 : Fin 23) ∈ X
    · have := card_pos.mpr (show D.Nonempty from ⟨_,hzd⟩)
      simp only [if_pos hb,if_neg hz]
      omega
    obtain ⟨hne,hde⟩ := drop x hxz (by rintro rfl; contradiction)
    have hp : p x ∉ X := by intro hh; have := hm _ hh; omega
    have hpd : p x ∈ D := (mem _).mpr
      ⟨hp,x,hx,fun h => hp (h ▸ hx),.inl (.inr rfl)⟩
    have hc := card_le_card (show ({p x,11} : Finset (Fin 23)) ⊆ D from
      insert_subset hpd (singleton_subset_iff.mpr hzd))
    rw [card_pair hne] at hc
    simp only [if_neg hb,if_neg hz]
    omega
  obtain ⟨P,hp,he⟩ := OP3440.Stretched.spine G (by
    unfold G p
    decide +kernel)
  refine ⟨P,hp,he,?_⟩
  intro a R S hr hs
  have h1 := (bound R rfl hr).1
  have h2 := (bound S rfl hs).1
  have hd5 : d 5 = 0 := by rfl
  have := hd a
  rw [he]
  omega
