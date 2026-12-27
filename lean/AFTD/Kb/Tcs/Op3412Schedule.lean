import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# op3412_schedule

Topic: combinatorics   Node: 4580f24da8fb

Provenance: helper lemma. Auxiliary result for OP-3412, arXiv:2612.14000, Question 9.2(b).

In a tournament with the arcs internal to either colour increasing a rank, compress the ranks to consecutive integers within each class. The directed cross-colour edges can be listed by nondecreasing sum of their endpoint ranks with clocks meeting at equal times, counting earlier incidences from each initial rank. Each vertex sees as many events as there are vertices of the opposite colour.
-/

private lemma op3412_incident_length {n : ℕ} (c : Fin n → Bool)
    (edge : Fin n → Fin n → Fin n × Fin n)
    (he : ∀ x z, edge x z = (x,z) ∨ edge x z = (z,x))
    (p : List (Fin n × Fin n)) (hn : p.Nodup) (x : Fin n)
    (hp : ∀ u v, (u,v) ∈ p → c u ≠ c v ∧ edge u v = (u,v) ∧ edge v u = (u,v)) :
    (p.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
      (Finset.univ.filter (fun z => c z ≠ c x ∧ edge x z ∈ p)).card := by
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  symm
  apply Finset.card_nbij (edge x)
  · intro z hz
    have h := (Finset.mem_filter.mp hz).2.2
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨h, ?_⟩
    rcases he x z with e | e <;> simp [e]
  · intro z _ w _ eq
    rcases he x z with hz | hz <;> rcases he x w with hw | hw <;>
      rw [hz, hw, Prod.mk.injEq] at eq <;> grind
  · rintro ⟨u,v⟩ huv
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at huv
    obtain ⟨hcol, h₁, h₂⟩ := hp u v huv.1
    rcases huv.2 with rfl | rfl
    · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol.symm, h₁.symm ▸ huv.1⟩, h₁⟩
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol, h₂.symm ▸ huv.1⟩, h₂⟩

theorem op3412_schedule {n : ℕ} (T : Digraph (Fin n)) (ht : digraph_is_tournament T)
    (c : Fin n → Bool) (r : Fin n → ℕ)
    (hr : ∀ x y, c x = c y → T.Adj x y → r x < r y) :
    ∃ (a : Fin n → ℕ) (l : List (Fin n × Fin n)),
      (∀ x y, c x = c y → T.Adj x y → a x < a y) ∧
      (∀ x y, T.Adj x y → c x ≠ c y → (x,y) ∈ l) ∧
      l.Pairwise (fun e f => a e.1 + a e.2 ≤ a f.1 + a f.2) ∧
      (∀ (p q : List (Fin n × Fin n)) (x y : Fin n), l = p ++ (x,y)::q →
        x ≠ y ∧ a x + (p.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
          a y + (p.filter (fun e => decide (e.1 = y ∨ e.2 = y))).length) ∧
      (∀ x, (l.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
        (Finset.univ.filter (fun y => c y ≠ c x)).card) ∧
      (∀ b : Bool, Set.BijOn a (↑(Finset.univ.filter (fun x => c x = b)) : Set (Fin n))
        (↑(Finset.range (Finset.univ.filter (fun x => c x = b)).card) : Set ℕ)) := by
  classical
  let prev (x : Fin n) := Finset.univ.filter (fun y => c y = c x ∧ r y < r x)
  let a (x : Fin n) := (prev x).card
  have hlt (x y : Fin n) (hc : c x = c y) (h : r x < r y) : a x < a y := by
    apply Finset.card_lt_card
    constructor
    · intro z hz
      obtain ⟨_, hz, hrz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.trans hc, hrz.trans h⟩
    · intro hsub
      have hx : x ∈ prev y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h⟩
      exact (lt_irrefl _) (Finset.mem_filter.mp (hsub hx)).2.2
  have hinj (x y : Fin n) (hc : c x = c y) (he : a x = a y) : x = y := by
    by_contra h
    by_cases hadj : T.Adj x y
    · exact (hlt x y hc (hr x y hc hadj)).ne he
    · have hy : T.Adj y x := (ht.2 y x (Ne.symm h)).mpr hadj
      exact (hlt y x hc.symm (hr y x hc.symm hy)).ne he.symm
  let edge (x y : Fin n) := if T.Adj x y then (x,y) else (y,x)
  have he (x y : Fin n) : edge x y = (x,y) ∨ edge x y = (y,x) := by
    unfold edge
    split <;> simp
  let tm (e : Fin n × Fin n) := a e.1 + a e.2
  have heTime (x y : Fin n) : tm (edge x y) = a x + a y := by
    rcases he x y with h | h <;> rw [h] <;> simp [tm, add_comm]
  let arcs := Finset.univ.filter (fun e : Fin n × Fin n => T.Adj e.1 e.2 ∧ c e.1 ≠ c e.2)
  let l := arcs.toList.mergeSort (fun e f => decide (tm e ≤ tm f))
  have hn : l.Nodup := List.nodup_mergeSort.mpr (Finset.nodup_toList _)
  have hl (x y : Fin n) : (x,y) ∈ l ↔ T.Adj x y ∧ c x ≠ c y := by
    simp [l, arcs]
  have heMem (x z : Fin n) (h : c z ≠ c x) : edge x z ∈ l := by
    have hne : z ≠ x := fun e => h (congrArg c e)
    unfold edge
    split
    · exact (hl _ _).mpr ⟨by assumption, h.symm⟩
    · exact (hl _ _).mpr ⟨(ht.2 z x hne).mpr (by assumption), h⟩
  have hp (u v : Fin n) (huv : (u,v) ∈ l) :
      c u ≠ c v ∧ edge u v = (u,v) ∧ edge v u = (u,v) := by
    obtain ⟨ha, hc⟩ := (hl u v).mp huv
    have hne : u ≠ v := fun e => hc (congrArg c e)
    exact ⟨hc, if_pos ha, if_neg ((ht.2 u v hne).mp ha)⟩
  have hs : l.Pairwise (fun e f => tm e ≤ tm f) := by
    have h := List.pairwise_mergeSort (le := fun e f => decide (tm e ≤ tm f))
      (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun x y => by simp [le_total]) arcs.toList
    simpa using h
  refine ⟨a, l, fun x y hc ht' => hlt _ _ hc (hr _ _ hc ht'),
    fun x y ha hc => (hl _ _).mpr ⟨ha, hc⟩, hs, ?_, ?_, ?_⟩
  · intro p q x y heq
    have hm : (x,y) ∈ l := by rw [heq]; simp
    obtain ⟨hcol, hxy, hyx⟩ := hp x y hm
    have hs' := hs
    have hn' := hn
    rw [heq, List.pairwise_append] at hs'
    rw [heq, List.nodup_append] at hn'
    have hpd (u v : Fin n) (huv : (u,v) ∈ p) := hp u v (by rw [heq]; simp [huv])
    have count (u v : Fin n) (hc : c u ≠ c v) (hev : edge u v = (x,y)) :
        (p.filter (fun e => decide (e.1 = u ∨ e.2 = u))).length = a v := by
      rw [op3412_incident_length c edge he p hn'.1 u hpd]
      change _ = (prev v).card
      congr 1
      ext z
      simp only [prev, Finset.mem_filter, Finset.mem_univ, true_and]
      have hc' : c z ≠ c u ↔ c z = c v :=
        (show ∀ i j k : Bool, i ≠ j → (k ≠ i ↔ k = j) by decide) _ _ _ hc
      rw [hc']
      refine and_congr_right fun hcv => ?_
      have tuv : tm (x,y) = a u + a v := by rw [← hev, heTime]
      constructor
      · intro hmem
        have ht' := hs'.2.2 (edge u z) hmem (x,y) (by simp)
        change tm (edge u z) ≤ tm (x,y) at ht'
        rw [heTime, tuv] at ht'
        have haz : a z < a v := by
          by_contra! h
          have he' : a z = a v := by omega
          have hz := hinj z v hcv he'
          subst z
          exact hn'.2.2 (edge u v) hmem (x,y) (by simp) hev
        by_contra! h
        rcases h.eq_or_lt with e | e
        · by_cases hne : v = z
          · subst z; exact (lt_irrefl _) haz
          · by_cases ha : T.Adj v z
            · exact (hr _ _ hcv.symm ha).ne e
            · exact (hr _ _ hcv ((ht.2 z v (Ne.symm hne)).mpr ha)).ne e.symm
        · exact (hlt _ _ hcv.symm e).not_ge haz.le
      · intro hrz
        have ht' : tm (edge u z) < tm (x,y) := by
          rw [heTime, tuv]
          exact Nat.add_lt_add_left (hlt _ _ hcv hrz) _
        have hmem := heMem u z (hc'.mpr hcv)
        rw [heq, List.mem_append, List.mem_cons] at hmem
        rcases hmem with h | h | h
        · exact h
        · exact (ht'.ne (congrArg tm h)).elim
        · exact (ht'.not_ge ((List.pairwise_cons.mp hs'.2.1).1 _ h)).elim
    rw [count x y hcol hxy, count y x hcol.symm hyx, add_comm]
    exact ⟨fun h => hcol (congrArg c h), rfl⟩
  · intro x
    rw [op3412_incident_length c edge he l hn x hp]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun h => ⟨h, heMem x y h⟩⟩
  · intro b
    let s := Finset.univ.filter (fun x => c x = b)
    have maps : Set.MapsTo a (s : Set (Fin n)) (↑(Finset.range s.card) : Set ℕ) := by
      intro x hx
      apply Finset.mem_range.mpr
      apply Finset.card_lt_card
      constructor
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hy).2.1.trans (Finset.mem_filter.mp hx).2⟩
      · intro hsub
        exact (lt_irrefl _) (Finset.mem_filter.mp (hsub hx)).2.2
    have inj : Set.InjOn a (s : Set (Fin n)) := by
      intro x hx y hy he'
      exact hinj _ _ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he'
    exact ⟨maps, inj, Finset.surjOn_of_injOn_of_card_le a maps inj (by simp)⟩
