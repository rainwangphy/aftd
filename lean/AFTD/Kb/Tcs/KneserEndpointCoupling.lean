import AFTD.Prelude
import AFTD.Kb.Tcs.KneserEndpointOrientation
import AFTD.Kb.Tcs.KneserEndpointPairStrict

/-!
# kneser_endpoint_coupling

Topic: combinatorics   Node: 9308136d7d91

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

Let s ≥ 2 and m be natural. The loss g(r,j,a) for a status a in {0,1,2} is respectively binomial(r,j), binomial(r−1,j), or zero. There is a single status rule q(j,a,b,t), used for t from 0 to m−1. For every b ≤ a and 1 ≤ j ≤ m the average enlarged loss g(m+1,j,q) equals g(m,j,a)+g(m,j−1,b). For two inputs (j,a,b),(k,c,d) with b ≤ a, d ≤ c, j+k ≤ m+1, assume a=2 forces d=0, c=2 forces b=0, b=2 forces c=0 and d=2 forces a=0. If j+k ≤ m also require a=2 to force c=0 and c=2 to force a=0. Then each output 2 forces the other output 0 for every t. Finally suppose k=h, 1 ≤ h ≤ j, j+h+s=m+1 with the same status conditions. Exclude (a,b)=(2,0) at 2j=m+1, and exclude (a,b)=(c,d)=(1,0) at j=h. The sum over t of the smaller enlarged loss is strictly less than m times the sum of g(m,j,a) and g(m,h,c). All average statements mean the sum equals m times the given number.
-/

def kneser_endpoint_status (m j : ℕ) (rev : ℕ → Bool) (a b : Fin 3) (t : ℕ) : Fin 3 :=
  let z := if rev j then m-1-t else t
  if a = 0 then 0 else if b = 2 then 2 else
  if a = 2 ∧ 2*j = m+1 then
    if b = 1 ∧ z < j-1 then 2 else 1
  else if b = 0 ∧ z < j-1 then 0
  else if a = 2 ∧ j ≤ z then 2 else 1

def kneser_endpoint_loss (m j : ℕ) (a : Fin 3) : ℕ :=
  if a = 0 then m.choose j else if a = 1 then (m-1).choose j else 0

theorem kneser_endpoint_status_events (m j : ℕ) (rev : ℕ → Bool)
    (a b : Fin 3) (hab : b ≤ a) (t : ℕ) :
    let z := if rev j then m-1-t else t
    let q := kneser_endpoint_status m j rev a b t
    (q = 0 ↔ a = 0 ∨ (b = 0 ∧ z < j-1 ∧ (a ≠ 2 ∨ 2*j ≠ m+1))) ∧
    (q = 2 ↔ b = 2 ∨ (a = 2 ∧ ((2*j = m+1 ∧ b = 1 ∧ z < j-1) ∨
      (2*j ≠ m+1 ∧ j ≤ z)))) := by
  dsimp only [kneser_endpoint_status]
  generalize (if rev j then m-1-t else t) = z
  split_ifs <;> omega

theorem kneser_endpoint_status_cross {m j k : ℕ} (rev : ℕ → Bool)
    (a b c d : Fin 3) (hab : b ≤ a) (hcd : d ≤ c)
    (he : j+k = m+1) (hr : j ≠ k → rev j ≠ rev k)
    (hc : (a = 2 → d = 0) ∧ (c = 2 → b = 0))
    (hc' : (b = 2 → c = 0) ∧ (d = 2 → a = 0))
    (t : ℕ) (ht : t < m) :
    (kneser_endpoint_status m j rev a b t = 2 →
      kneser_endpoint_status m k rev c d t = 0) ∧
    (kneser_endpoint_status m k rev c d t = 2 →
      kneser_endpoint_status m j rev a b t = 0) := by
  have go (u v : ℕ) (p q r w : Fin 3) (hp : q ≤ p) (hs : w ≤ r)
      (hu : u+v = m+1) (hv : u ≠ v → rev u ≠ rev v)
      (hpr : p = 2 → w = 0) (hrp : r = 2 → q = 0) (hqr : q = 2 → r = 0)
      (hf : kneser_endpoint_status m u rev p q t = 2) :
      kneser_endpoint_status m v rev r w t = 0 := by
    apply (kneser_endpoint_status_events m v rev r w hs t).1.mpr
    rcases (kneser_endpoint_status_events m u rev p q hp t).2.mp hf with hq | ⟨h2, h⟩
    · exact Or.inl (hqr hq)
    · refine Or.inr ⟨hpr h2, ?_⟩
      rcases h with ⟨e,hq,z⟩ | ⟨e,z⟩
      · have eq : u = v := by omega
        subst v
        exact ⟨z, Or.inl (by omega)⟩
      · refine ⟨?_, Or.inr (by omega)⟩
        have hne := hv (by omega)
        cases eu : rev u <;> cases ev : rev v <;>
          simp [eu, ev] at hne z ⊢ <;> omega
  exact ⟨go j k a b c d hab hcd he hr hc.1 hc.2 hc'.1,
    go k j c d a b hcd hab (by omega) (fun e => (hr e.symm).symm) hc.2 hc.1 hc'.2⟩

theorem kneser_endpoint_status_apart {m j k s : ℕ} (rev : ℕ → Bool)
    (b d : Fin 3) (hb : b ≤ 1) (hd : d ≤ 1)
    (he : j+k+s = m+1) (hr : j ≠ k → rev j ≠ rev k)
    (hn : j ≠ k ∨ b ≠ 0 ∨ d ≠ 0)
    (t : ℕ) (ht : t < m) :
    kneser_endpoint_loss (m+1) j (kneser_endpoint_status m j rev 1 b t) ≤ m.choose j ∨
    kneser_endpoint_loss (m+1) k (kneser_endpoint_status m k rev 1 d t) ≤ m.choose k := by
  have good (u : ℕ) (q : Fin 3) (h : q ≠ 0) :
      kneser_endpoint_loss (m+1) u q ≤ m.choose u := by
    unfold kneser_endpoint_loss
    rw [if_neg h, Nat.add_sub_cancel]
    split <;> omega
  by_cases ea : kneser_endpoint_status m j rev 1 b t = 0
  · right
    apply good
    intro ec
    have u := (kneser_endpoint_status_events m j rev 1 b hb t).1.mp ea
    have v := (kneser_endpoint_status_events m k rev 1 d hd t).1.mp ec
    have hne := hr (by omega)
    cases ej : rev j <;> cases ek : rev k <;>
      simp [ej, ek] at hne u v <;> omega
  · exact Or.inl (good _ _ ea)

open Finset in
theorem kneser_endpoint_status_counts {m j : ℕ} (hj : 1 ≤ j) (hm : j ≤ m)
    (rev : ℕ → Bool) (a b : Fin 3) (hab : b ≤ a) :
    ((range m).filter (fun t => kneser_endpoint_status m j rev a b t = 0)).card =
      (if a = 0 then m else if b = 0 ∧ (a ≠ 2 ∨ 2*j ≠ m+1) then j-1 else 0) ∧
    ((range m).filter (fun t => kneser_endpoint_status m j rev a b t = 2)).card =
      (if b = 2 then m else if a = 2 ∧ (b ≠ 0 ∨ 2*j ≠ m+1) then m-j else 0) := by
  let z (t : ℕ) := if rev j then m-1-t else t
  have low (u : ℕ) (hu : u ≤ m) :
      ((range m).filter (fun t => z t < u)).card = u := by
    cases e : rev j
    · have eq : (range m).filter (fun t => z t < u) = range u := by
        ext t
        simp [z,e]
        omega
      rw [eq, card_range]
    · have eq : (range m).filter (fun t => z t < u) = Ico (m-u) m := by
        ext t
        simp [z,e]
        omega
      rw [eq, Nat.card_Ico]
      omega
  have high : ((range m).filter (fun t => j ≤ z t)).card = m-j := by
    have e := card_filter_add_card_filter_not (s := range m) (fun t => z t < j)
    rw [low j hm, card_range] at e
    have eq : (range m).filter (fun t => ¬ z t < j) =
        (range m).filter (fun t => j ≤ z t) := by
      ext t
      simp only [mem_filter, not_lt]
    rw [eq] at e
    omega
  have ev (t : ℕ) :
      (kneser_endpoint_status m j rev a b t = 0 ↔
        a = 0 ∨ (b = 0 ∧ z t < j-1 ∧ (a ≠ 2 ∨ 2*j ≠ m+1))) ∧
      (kneser_endpoint_status m j rev a b t = 2 ↔
        b = 2 ∨ (a = 2 ∧ ((2*j = m+1 ∧ b = 1 ∧ z t < j-1) ∨
          (2*j ≠ m+1 ∧ j ≤ z t)))) :=
    kneser_endpoint_status_events m j rev a b hab t
  constructor
  · by_cases h : a = 0
    · rw [if_pos h]
      refine Eq.trans ?_ (card_range m)
      apply congrArg Finset.card
      ext t
      simp only [mem_filter, mem_range, (ev t).1]
      omega
    rw [if_neg h]
    by_cases e : b = 0 ∧ (a ≠ 2 ∨ 2*j ≠ m+1)
    · rw [if_pos e]
      refine Eq.trans ?_ (low (j-1) (by omega))
      apply congrArg Finset.card
      ext t
      simp only [mem_filter, mem_range, (ev t).1]
      omega
    · rw [if_neg e, card_eq_zero]
      ext t
      simp only [mem_filter, mem_range, (ev t).1]
      constructor
      · intro ht
        exfalso
        omega
      · simp
  · by_cases h : b = 2
    · rw [if_pos h]
      refine Eq.trans ?_ (card_range m)
      apply congrArg Finset.card
      ext t
      simp only [mem_filter, mem_range, (ev t).2]
      omega
    rw [if_neg h]
    by_cases e : a = 2 ∧ (b ≠ 0 ∨ 2*j ≠ m+1)
    · rw [if_pos e]
      by_cases center : 2*j = m+1
      · refine Eq.trans ?_ ((low (j-1) (by omega)).trans (show j-1 = m-j by omega))
        apply congrArg Finset.card
        ext t
        simp only [mem_filter, mem_range, (ev t).2]
        omega
      · refine Eq.trans ?_ high
        apply congrArg Finset.card
        ext t
        simp only [mem_filter, mem_range, (ev t).2]
        omega
    · rw [if_neg e, card_eq_zero]
      ext t
      simp only [mem_filter, mem_range, (ev t).2]
      constructor
      · intro ht
        exfalso
        omega
      · simp

open Finset in
theorem kneser_endpoint_status_marginals {m j : ℕ} (hj : 1 ≤ j) (hm : j ≤ m)
    (rev : ℕ → Bool) (a b : Fin 3) (hab : b ≤ a) :
    (∑ t ∈ range m, kneser_endpoint_loss (m+1) j (kneser_endpoint_status m j rev a b t)) =
      m * (kneser_endpoint_loss m j a + kneser_endpoint_loss m (j-1) b) := by
  have pos : 1 ≤ m := hj.trans hm
  have point (q : Fin 3) :
      kneser_endpoint_loss (m+1) j q + (if q = 2 then m.choose j else 0) =
        m.choose j + (if q = 0 then m.choose (j-1) else 0) := by
    unfold kneser_endpoint_loss
    rw [Nat.add_sub_cancel, Nat.choose_succ_left m j hj]
    split_ifs <;> omega
  have total :
      (∑ t ∈ range m, (kneser_endpoint_loss (m+1) j (kneser_endpoint_status m j rev a b t) +
          if kneser_endpoint_status m j rev a b t = 2 then m.choose j else 0)) =
        ∑ t ∈ range m, (m.choose j +
          if kneser_endpoint_status m j rev a b t = 0 then m.choose (j-1) else 0) :=
    sum_congr rfl fun _ _ => point _
  obtain ⟨e,f⟩ := kneser_endpoint_status_counts hj hm rev a b hab
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at total
  simp only [sum_const, card_range, smul_eq_mul, e, f] at total
  have p : m*m.choose j = m*(m-1).choose (j-1) + m*(m-1).choose j := by
    rw [← Nat.mul_add, ← Nat.choose_eq_choose_pred_add pos hj]
  have r : m*(m-1).choose (j-1) = j*m.choose j := by
    have w := Nat.add_one_mul_choose_eq (m-1) (j-1)
    rw [Nat.sub_add_cancel pos, Nat.sub_add_cancel hj, Nat.mul_comm (m.choose j)] at w
    exact w
  have v : m*m.choose (j-1) = j*m.choose j + (j-1)*m.choose (j-1) := by
    have w := Nat.choose_succ_right_eq m (j-1)
    rw [Nat.sub_add_cancel hj] at w
    rw [Nat.mul_comm j, w, Nat.mul_comm (m.choose (j-1)), ← Nat.add_mul,
      Nat.sub_add_cancel (show j-1 ≤ m by omega)]
  have u : (m-j)*m.choose j + j*m.choose j = m*m.choose j := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hm]
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases ha : a = 0
  · have hb : b = 0 := by omega
    subst a
    subst b
    simp [kneser_endpoint_loss, Nat.mul_add, n02] at total ⊢
    omega
  by_cases sa : a = 1
  · subst a
    rcases (show b = 0 ∨ b = 1 by omega) with h | h <;> subst b <;>
      simp [kneser_endpoint_loss, Nat.mul_add, n01.symm, n02, n12] at total ⊢ <;>
      omega
  have fa : a = 2 := by omega
  subst a
  by_cases hb : b = 0
  · subst b
    by_cases center : 2*j = m+1
    · have c : m.choose j = m.choose (j-1) := Nat.choose_symm_of_eq_add (by omega)
      have mc : m*m.choose j = m*m.choose (j-1) := congrArg (m * ·) c
      simp [kneser_endpoint_loss, n02, n02.symm, n12.symm, center] at total ⊢
      omega
    · simp [kneser_endpoint_loss, n02, n02.symm, n12.symm, center] at total ⊢
      omega
  rcases (show b = 1 ∨ b = 2 by omega) with h | h <;> subst b <;>
    simp [kneser_endpoint_loss, n01.symm, n02.symm, n12, n12.symm] at total ⊢ <;>
    omega

open Finset in
theorem kneser_endpoint_status_bounds {m j : ℕ} (hj : 1 ≤ j) (hm : j ≤ m)
    (rev : ℕ → Bool) (a b : Fin 3) (hab : b ≤ a) :
    let x := fun t => kneser_endpoint_loss (m+1) j (kneser_endpoint_status m j rev a b t)
    (∀ t, x t ≤ (m+1).choose j) ∧
    (∑ t ∈ range m, x t) ≤ m * (kneser_endpoint_loss m j a + m.choose (j-1)) ∧
    (a = 2 → (b ≠ 0 ∨ 2*j ≠ m+1) → ((range m).filter (fun t => 0 < x t)).card ≤ j) ∧
    (a = 1 → ((range m).filter (fun t => m.choose j < x t)).card ≤ j-1) := by
  have le (n r : ℕ) (q : Fin 3) : kneser_endpoint_loss n r q ≤ n.choose r := by
    unfold kneser_endpoint_loss
    split_ifs
    · exact le_rfl
    · exact Nat.choose_le_choose r (by omega)
    · exact Nat.zero_le _
  dsimp only
  refine ⟨fun _ => le _ _ _, ?_, ?_, ?_⟩
  · rw [kneser_endpoint_status_marginals hj hm rev a b hab]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (le _ _ _) _)
  · intro ha ok
    have f := (kneser_endpoint_status_counts hj hm rev a b hab).2
    have large : m-j ≤ ((range m).filter
        (fun t => kneser_endpoint_status m j rev a b t = 2)).card := by
      rw [f, if_pos (And.intro ha ok)]
      split <;> omega
    have e := card_filter_add_card_filter_not (s := range m)
      (fun t => kneser_endpoint_status m j rev a b t = 2)
    rw [card_range] at e
    refine le_trans (card_le_card (t := (range m).filter
      (fun t => ¬ kneser_endpoint_status m j rev a b t = 2)) ?_) (by omega)
    intro t ht
    obtain ⟨u,v⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨u, ?_⟩
    intro h2
    rw [h2] at v
    simp [kneser_endpoint_loss, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at v
  · intro ha
    have e := (kneser_endpoint_status_counts hj hm rev a b hab).1
    rw [if_neg (show a ≠ 0 by omega)] at e
    have small : ((range m).filter (fun t => kneser_endpoint_status m j rev a b t = 0)).card ≤
        j-1 := by split_ifs at e <;> omega
    refine le_trans (card_le_card ?_) small
    intro t ht
    obtain ⟨u,v⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨u, ?_⟩
    by_contra h0
    unfold kneser_endpoint_loss at v
    rw [if_neg h0, Nat.add_sub_cancel] at v
    split at v <;> omega

theorem kneser_endpoint_status_between (m j : ℕ) (rev : ℕ → Bool)
    (a b : Fin 3) (hab : b ≤ a) (t : ℕ) :
    b ≤ kneser_endpoint_status m j rev a b t ∧ kneser_endpoint_status m j rev a b t ≤ a := by
  have f := kneser_endpoint_status_events m j rev a b hab t
  obtain ⟨lo,hi⟩ := f
  omega

open Finset in
theorem kneser_endpoint_coupling {m s : ℕ} (hs : 2 ≤ s) :
    let g (r j : ℕ) (a : Fin 3) := if a = 0 then r.choose j else
      if a = 1 then (r-1).choose j else 0
    ∃ q : ℕ → Fin 3 → Fin 3 → ℕ → Fin 3,
      (∀ j, 1 ≤ j → j ≤ m → ∀ a b, b ≤ a →
        (∑ t ∈ range m, g (m+1) j (q j a b t)) =
          m * (g m j a + g m (j-1) b)) ∧
      (∀ j k, j+k ≤ m+1 → ∀ a b c d, b ≤ a → d ≤ c →
        (a = 2 → d = 0 ∧ (j+k ≤ m → c = 0)) →
        (c = 2 → b = 0 ∧ (j+k ≤ m → a = 0)) →
        (b = 2 → c = 0) → (d = 2 → a = 0) →
        ∀ t ∈ range m, (q j a b t = 2 → q k c d t = 0) ∧ (q k c d t = 2 → q j a b t = 0)) ∧
      (∀ j h, 1 ≤ h → h ≤ j → j+h+s = m+1 → ∀ a b c d, b ≤ a → d ≤ c →
        (a = 2 → c = 0) → (c = 2 → a = 0) →
        (2*j = m+1 → a = 2 → b ≠ 0) →
        (j = h → a = 1 → c = 1 → b ≠ 0 ∨ d ≠ 0) →
        (∑ t ∈ range m, min (g (m+1) j (q j a b t)) (g (m+1) h (q h c d t))) <
          m * (g m j a + g m h c)) := by
  obtain ⟨rev,hr⟩ := kneser_endpoint_orientation m s (by omega)
  let q (j : ℕ) := kneser_endpoint_status m j rev
  refine ⟨q,?_,?_,?_⟩
  · intro j hj jm a b hab
    exact kneser_endpoint_status_marginals hj jm rev a b hab
  · intro j k le a b c d hab hcd ac ca bc da t ht
    by_cases e : j+k = m+1
    · exact kneser_endpoint_status_cross rev a b c d hab hcd e (fun h => hr j k h (Or.inl e))
        ⟨fun ha => (ac ha).1,fun hc => (ca hc).1⟩ ⟨bc,da⟩ t (mem_range.mp ht)
    have u := kneser_endpoint_status_between m j rev a b hab t
    have v := kneser_endpoint_status_between m k rev c d hcd t
    change (kneser_endpoint_status m j rev a b t = 2 → kneser_endpoint_status m k rev c d t = 0) ∧
      (kneser_endpoint_status m k rev c d t = 2 → kneser_endpoint_status m j rev a b t = 0)
    omega
  intro j h hh hj he a b c d hab hcd ac ca ex ey
  obtain ⟨cx,_,fx,sx⟩ := kneser_endpoint_status_bounds (show 1 ≤ j by omega)
    (show j ≤ m by omega) rev a b hab
  obtain ⟨cy,sy,_,ty⟩ := kneser_endpoint_status_bounds hh
    (show h ≤ m by omega) rev c d hcd
  refine kneser_endpoint_pair_strict hs hh hj he a c
    (fun t => kneser_endpoint_loss (m+1) j (q j a b t))
    (fun t => kneser_endpoint_loss (m+1) h (q h c d t)) ⟨ac,ca⟩
    (fun t _ => ⟨cx t,cy t⟩) (fun _ => sy) (fun ha => fx ha (by omega)) sx ty ?_
  rintro rfl rfl t ht
  exact kneser_endpoint_status_apart rev b d hab hcd he
    (fun hne => hr j h hne (Or.inr he)) (by omega) t (mem_range.mp ht)
