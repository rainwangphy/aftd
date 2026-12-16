import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.G

/-!
# trace_no_clash_teaching_one_stable_two

Topic: learning   Node: 8e6ada69fcfb

Provenance: original. Related work: AFTD open problem OP-3800 (a question raised here, building on arXiv:2612.23478, Lemma 39 and Theorem 2); its case p = 1, on every finite domain. The paper proves only the reverse inequality.

Let H be a nonempty class of functions X → Bool on a finite set X. If has_trace_no_clash_teaching H 1, then has_stable_sample_compression H 2. A sample is a finite set S of labelled examples (x,b) in X × Bool; it is realizable by H if some h in H has h(x) = b for every (x,b) in S. has_stable_sample_compression H k means: there is one map A from finite sets of labelled examples to functions X → Bool such that for every sample S realizable by H, A(S) agrees with every example of S, and some C ⊆ S with at most k examples satisfies A(R) = A(S) for every R with C ⊆ R ⊆ S. A(S) need not lie in H. has_trace_no_clash_teaching H p means: for every finite U ⊆ X separately, there is a map T from functions U → Bool to finite subsets of U such that, over the restrictions of members of H to U, every T(g) has at most p points and any two distinct restrictions g, h differ at some point of T(g) ∪ T(h).
-/

namespace TraceTeachingStable

abbrev Rule (X : Type*) := Finset (X × Bool) × (X → Bool)

/-- The first rule of `L` matching `S` predicts every label of `S`. -/
def Covers {X : Type*} (L : List (Rule X)) (S : Finset (X × Bool)) : Prop :=
  ∃ L₁ c L₂, L = L₁ ++ c :: L₂ ∧ c.1 ⊆ S ∧ (∀ d ∈ L₁, ¬ d.1 ⊆ S) ∧ ∀ e ∈ S, c.2 e.1 = e.2

theorem stable_of_rules {X : Type*} (H : Set (X → Bool)) (k : ℕ) (L : List (Rule X))
    (hcard : ∀ c ∈ L, c.1.card ≤ k) (hcov : ∀ S, is_realizable_sample H S → Covers L S) :
    has_stable_sample_compression H k := by
  classical
  have fnd : ∀ (L₁ L₂ : List (Rule X)) c (R : Finset (X × Bool)), c.1 ⊆ R →
      (∀ d ∈ L₁, ¬ d.1 ⊆ R) → (L₁ ++ c :: L₂).find? (fun d => decide (d.1 ⊆ R)) = some c := by
    intro L₁ L₂ c R hc hd
    rw [List.find?_append, List.find?_eq_none.2 (by simpa using hd)]
    simp [hc]
  refine ⟨fun S => ((L.find? (fun d => decide (d.1 ⊆ S))).map Prod.snd).getD (fun _ => false), fun S hS => ?_⟩
  obtain ⟨L₁, c, L₂, hL, hc, hd, hcons⟩ := hcov S hS
  have eS := fnd L₁ L₂ c S hc hd
  rw [← hL] at eS
  refine ⟨by simpa [eS] using hcons, c.1, hc, hcard c (by simp [hL]), fun R h1 h2 => ?_⟩
  have eR := fnd L₁ L₂ c R h1 (fun d hd' h => hd d hd' (h.trans h2))
  rw [← hL] at eR
  simp only [eS, eR]

theorem covers_append_left {X : Type*} {L M : List (Rule X)} {S : Finset (X × Bool)}
    (h : Covers L S) : Covers (L ++ M) S := by
  obtain ⟨L₁, c, L₂, rfl, h1, h2, h3⟩ := h
  exact ⟨L₁, c, L₂ ++ M, by simp, h1, h2, h3⟩

theorem covers_append_right {X : Type*} {L M : List (Rule X)} {S : Finset (X × Bool)}
    (hL : ∀ d ∈ L, ¬ d.1 ⊆ S) (h : Covers M S) : Covers (L ++ M) S := by
  obtain ⟨L₁, c, L₂, rfl, h1, h2, h3⟩ := h
  refine ⟨L ++ L₁, c, L₂, by simp, h1, ?_, h3⟩
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · exact hL d hd
  · exact h2 d hd

/-- Outside the live coordinates `W` the sample carries the default labels. -/
def Live {X : Type*} (W : Finset X) (δ : X → Bool) (S : Finset (X × Bool)) : Prop :=
  ∀ e ∈ S, e.1 ∈ W ∨ e.2 = δ e.1

/-- The half of `K` with label `v` at `x`. -/
def half {X : Type*} (K : Set (X → Bool)) (x : X) (v : Bool) : Set (X → Bool) := {h | h ∈ K ∧ h x = v}

/-- A nonempty half on a live coordinate, minimal under inclusion. -/
theorem exists_min_half {X : Type*} [Fintype X] (K : Set (X → Bool)) (hK : K.Nonempty)
    (W : Finset X) (hW : W.Nonempty) :
    ∃ x ∈ W, ∃ v, (half K x v).Nonempty ∧
      ∀ y ∈ W, ∀ w, (half K y w).Nonempty → (∀ h ∈ half K y w, h x = v) →
        ∀ h ∈ half K x v, h y = w := by
  classical
  obtain ⟨k, hk⟩ := hK
  obtain ⟨x0, hx0⟩ := hW
  let Q : Finset (X × Bool) := (W ×ˢ Finset.univ).filter (fun e => (half K e.1 e.2).Nonempty)
  have hQ : Q.Nonempty := ⟨(x0, k x0), Finset.mem_filter.2 ⟨by simp [hx0], k, hk, rfl⟩⟩
  obtain ⟨e, he, hmin⟩ := Q.exists_min_image (fun e => (half K e.1 e.2).ncard) hQ
  obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
  refine ⟨e.1, (Finset.mem_product.1 he1).1, e.2, he2, fun y hy w hne hsub h hh => ?_⟩
  have hle := hmin (y, w) (Finset.mem_filter.2 ⟨by simp [hy], hne⟩)
  have hs : half K y w ⊆ half K e.1 e.2 := fun g hg => ⟨hg.1, hsub g hg⟩
  have := Set.eq_of_subset_of_ncard_le hs hle (Set.toFinite _)
  rw [← this] at hh
  exact hh.2

theorem live_erase {X : Type*} [DecidableEq X] {W : Finset X} {δ : X → Bool} {S : Finset (X × Bool)}
    {x : X} {v : Bool} (hS : Live W δ S) (hx : (x, v) ∉ S) :
    Live (W.erase x) (Function.update δ x (!v)) S := by
  intro e he
  by_cases hex : e.1 = x
  · right
    rw [hex, Function.update_self]
    have : e.2 ≠ v := by
      intro h; apply hx; rw [← hex, ← h]; exact he
    revert this; cases e.2 <;> cases v <;> simp
  · rw [Function.update_of_ne hex, Finset.mem_erase]
    exact (hS e he).imp (fun h => ⟨hex, h⟩) id

/-- A class shattering no pair of live coordinates has ordered one-example rules. -/
theorem rules_one {X : Type*} [Fintype X] (K : Set (X → Bool)) (n : ℕ) :
    ∀ (W : Finset X) (δ : X → Bool), W.card = n →
    (∀ x ∈ W, ∀ y ∈ W, ∃ a b, ∀ h ∈ K, ¬ (h x = a ∧ h y = b)) →
    ∃ L : List (Rule X), (∀ c ∈ L, c.1.card ≤ 1) ∧
      ∀ S, is_realizable_sample K S → Live W δ S → Covers L S := by
  classical
  induction n with
  | zero =>
    intro W δ hW _
    refine ⟨[(∅, δ)], by simp, fun S _ hl => ⟨[], (∅, δ), [], rfl, by simp, by simp, fun e he => ?_⟩⟩
    rw [Finset.card_eq_zero] at hW
    subst hW
    exact ((hl e he).resolve_left (by simp)).symm
  | succ n ih =>
    intro W δ hW hsh
    rcases K.eq_empty_or_nonempty with hK | hK
    · refine ⟨[], by simp, fun S ⟨h, hh, _⟩ _ => ?_⟩
      rw [hK] at hh; exact hh.elim
    obtain ⟨x, hx, v, ⟨k, hk⟩, hmin⟩ := exists_min_half K hK W (Finset.card_pos.1 (by omega))
    have hconst : ∀ y ∈ W, ∀ h ∈ half K x v, h y = k y := by
      intro y hy h hh
      by_contra hne
      have sp : ∀ a b, ∃ g ∈ K, g x = a ∧ g y = b := by
        intro a b
        have hb : ∃ g ∈ half K x v, g y = b := by
          by_cases h1 : k y = b
          · exact ⟨k, hk, h1⟩
          · refine ⟨h, hh, ?_⟩
            revert hne h1; cases h y <;> cases k y <;> cases b <;> simp
        by_cases hav : a = v
        · obtain ⟨g, hg, hgb⟩ := hb
          exact ⟨g, hg.1, hav ▸ hg.2, hgb⟩
        · by_contra hcon
          push Not at hcon
          obtain ⟨g, hg, hgb⟩ := hb
          have hall := hmin y hy b ⟨g, hg.1, hgb⟩ (fun g' hg' => by
            by_contra hc
            refine hcon g' hg'.1 ?_ hg'.2
            revert hc hav; cases g' x <;> cases a <;> cases v <;> simp)
          exact hne ((hall h hh).trans (hall k hk).symm)
      obtain ⟨a, b, hab⟩ := hsh x hx y hy
      obtain ⟨g, hg, h1⟩ := sp a b
      exact hab g hg h1
    obtain ⟨L, hL1, hL2⟩ := ih (W.erase x) (Function.update δ x (!v))
      (by rw [Finset.card_erase_of_mem hx]; omega)
      (fun a ha b hb => hsh a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
    refine ⟨[({(x, v)}, fun y => if y ∈ W then k y else δ y)] ++ L, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · rw [List.mem_singleton.1 hc]; simp
      · exact hL1 c hc
    · intro S hS hl
      by_cases hm : (x, v) ∈ S
      · apply covers_append_left
        refine ⟨[], _, [], rfl, by simpa using hm, by simp, fun e he => ?_⟩
        obtain ⟨h, hh, hc⟩ := hS
        by_cases hew : e.1 ∈ W
        · simp only [hew, if_true]
          rw [← hc e he, hconst e.1 hew h ⟨hh, hc _ hm⟩]
        · simp only [hew, if_false]
          exact ((hl e he).resolve_left hew).symm
      · exact covers_append_right (by simpa using hm) (hL2 S hS (live_erase hl hm))

/-- The forbidden three-coordinate pattern: a half shattering `y, z` whose other half
still takes both values at `y` and at `z`. -/
def Pattern {X : Type*} (H : Set (X → Bool)) (x y z : X) (v : Bool) : Prop :=
  (∀ a b, ∃ h ∈ H, h x = v ∧ h y = a ∧ h z = b) ∧
    (∀ a, ∃ h ∈ H, h x = (!v) ∧ h y = a) ∧ ∀ b, ∃ h ∈ H, h x = (!v) ∧ h z = b

theorem rules_two {X : Type*} [Fintype X] (H : Set (X → Bool)) (hH : H.Nonempty)
    (hpat : ∀ x y z v, ¬ Pattern H x y z v) (n : ℕ) :
    ∀ (W : Finset X) (δ : X → Bool), W.card = n →
    ∃ L : List (Rule X), (∀ c ∈ L, c.1.card ≤ 2) ∧
      ∀ S, is_realizable_sample H S → Live W δ S → Covers L S := by
  classical
  induction n with
  | zero =>
    intro W δ hW
    refine ⟨[(∅, δ)], by simp, fun S _ hl => ⟨[], (∅, δ), [], rfl, by simp, by simp, fun e he => ?_⟩⟩
    rw [Finset.card_eq_zero] at hW
    subst hW
    exact ((hl e he).resolve_left (by simp)).symm
  | succ n ih =>
    intro W δ hW
    obtain ⟨x, hx, v, _, hmin⟩ := exists_min_half H hH W (Finset.card_pos.1 (by omega))
    have hsh : ∀ y ∈ W, ∀ z ∈ W, ∃ a b, ∀ h ∈ half H x v, ¬ (h y = a ∧ h z = b) := by
      intro y hy z hz
      by_contra hcon
      push Not at hcon
      have cross : ∀ u ∈ W, (∀ a, ∃ h ∈ half H x v, h u = a) → ∀ a, ∃ h ∈ H, h x = (!v) ∧ h u = a := by
        intro u hu hboth a
        by_contra hc
        push Not at hc
        obtain ⟨g, hg, hga⟩ := hboth a
        have hall := hmin u hu a ⟨g, hg.1, hga⟩ (fun g' hg' => by
          have := fun h => hc g' hg'.1 h hg'.2
          revert this; cases g' x <;> cases v <;> simp)
        obtain ⟨g', hg', hga'⟩ := hboth (!a)
        have := (hall g' hg').symm.trans hga'
        revert this; cases a <;> simp
      refine hpat x y z v ⟨fun a b => ?_, cross y hy fun a => ?_, cross z hz fun b => ?_⟩
      · obtain ⟨h, hh, h1⟩ := hcon a b; exact ⟨h, hh.1, hh.2, h1⟩
      · obtain ⟨h, hh, h1⟩ := hcon a a; exact ⟨h, hh, h1.1⟩
      · obtain ⟨h, hh, h1⟩ := hcon b b; exact ⟨h, hh, h1.2⟩
    obtain ⟨L, hL1, hL2⟩ := rules_one (half H x v) W.card W δ rfl hsh
    obtain ⟨M, hM1, hM2⟩ := ih (W.erase x) (Function.update δ x (!v))
      (by rw [Finset.card_erase_of_mem hx]; omega)
    refine ⟨L.map (fun c => (insert (x, v) c.1, c.2)) ++ M, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hL1 d hd))
      · exact hM1 c hc
    · intro S hS hl
      by_cases hm : (x, v) ∈ S
      · apply covers_append_left
        obtain ⟨h, hh, hc⟩ := hS
        obtain ⟨L₁, c, L₂, rfl, h1, h2, h3⟩ := hL2 S ⟨h, ⟨hh, hc _ hm⟩, hc⟩ hl
        refine ⟨L₁.map (fun c => (insert (x, v) c.1, c.2)), (insert (x, v) c.1, c.2),
          L₂.map (fun c => (insert (x, v) c.1, c.2)), by simp,
          Finset.insert_subset hm h1, ?_, h3⟩
        intro d hd
        obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
        exact fun hs => h2 d' hd' ((Finset.subset_insert _ _).trans hs)
      · refine covers_append_right ?_ (hM2 S hS (live_erase hl hm))
        intro d hd
        obtain ⟨d', _, rfl⟩ := List.mem_map.1 hd
        exact fun hs => hm (hs (Finset.mem_insert_self _ _))

/-- Six words: `(v,·,·)` four times and two opposite words on the other side. -/
def word (s : Bool) : Fin 6 → Fin 3 → Bool :=
  ![![true, false, false], ![true, false, true], ![true, true, false], ![true, true, true],
    ![false, false, s], ![false, true, !s]]

theorem word_clash : ∀ s : Bool, ∀ t0 t1 t2 t3 t4 t5 : Fin 4,
    ∃ i j : Fin 6, i < j ∧ ∀ k : Fin 3,
      (k.castSucc = ![t0, t1, t2, t3, t4, t5] i ∨ k.castSucc = ![t0, t1, t2, t3, t4, t5] j) →
        word s i k = word s j k := by
  decide +kernel

theorem word_dist : ∀ s : Bool, ∀ i j : Fin 6, i < j → ∃ k, word s i k ≠ word s j k := by
  decide +kernel

theorem no_pattern {X : Type*} (H : Set (X → Bool)) (ht : has_trace_no_clash_teaching H 1)
    (x y z : X) (v : Bool) : ¬ Pattern H x y z v := by
  classical
  rintro ⟨h1, h2, h3⟩
  -- two opposite words on the other side
  obtain ⟨s, ⟨p, hp, hpx, hpy, hpz⟩, ⟨q, hq, hqx, hqy, hqz⟩⟩ : ∃ s,
      (∃ h ∈ H, h x = (!v) ∧ h y = false ∧ h z = s) ∧ ∃ h ∈ H, h x = (!v) ∧ h y = true ∧ h z = !s := by
    obtain ⟨a, ha, hax, hay⟩ := h2 false
    obtain ⟨b, hb, hbx, hby⟩ := h2 true
    by_cases hab : b z = !(a z)
    · exact ⟨a z, ⟨a, ha, hax, hay, rfl⟩, b, hb, hbx, hby, hab⟩
    · have hab' : b z = a z := by revert hab; cases b z <;> cases a z <;> simp
      obtain ⟨c, hc, hcx, hcz⟩ := h3 (!(a z))
      by_cases hcy : c y = true
      · exact ⟨a z, ⟨a, ha, hax, hay, rfl⟩, c, hc, hcx, hcy, hcz⟩
      · exact ⟨!(a z), ⟨c, hc, hcx, by simpa using hcy, hcz⟩, b, hb, hbx, hby, by simp [hab']⟩
  choose r hrH hrx hry hrz using h1
  let U : Finset X := {x, y, z}
  obtain ⟨T, hT1, hT2⟩ := ht U
  let w : Fin 6 → X → Bool := ![r false false, r false true, r true false, r true true, p, q]
  let pt : Fin 3 → X := ![x, y, z]
  have hw : ∀ i, w i ∈ H := by
    intro i; fin_cases i <;> first | exact hrH _ _ | exact hp | exact hq
  have hval : ∀ i k, w i (pt k) = (if k = 0 then (word s i 0 == v) else word s i k) := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [w, pt, word, hrx, hry, hrz, hpx, hpy, hpz, hqx, hqy, hqz] 
  have hptU : ∀ u ∈ U, ∃ k, pt k = u := by
    intro u hu
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  -- the taught coordinate, `3` when there is none
  have hcode : ∀ i, ∃ t : Fin 4, ∀ u ∈ T (U.restrict (w i)), ∃ k : Fin 3, k.castSucc = t ∧ pt k = u.1 := by
    intro i
    have hc := hT1 _ ⟨w i, hw i, rfl⟩
    rcases (T (U.restrict (w i))).eq_empty_or_nonempty with he | ⟨u, hu⟩
    · exact ⟨3, by simp [he]⟩
    · obtain ⟨k, hk⟩ := hptU u.1 u.2
      refine ⟨k.castSucc, fun u' hu' => ⟨k, rfl, ?_⟩⟩
      rw [hk, Finset.card_le_one.1 hc u' hu' u hu]
  choose t htc using hcode
  obtain ⟨i, j, hij, hall⟩ := word_clash s (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have et : ![t 0, t 1, t 2, t 3, t 4, t 5] = t := by
    funext i; fin_cases i <;> rfl
  rw [et] at hall
  have hdist : ∃ k, word s i k ≠ word s j k := by
    exact word_dist s i j hij
  have hne : U.restrict (w i) ≠ U.restrict (w j) := by
    intro he
    obtain ⟨k, hk⟩ := hdist
    have hk' : w i (pt k) = w j (pt k) :=
      congrFun he ⟨pt k, by fin_cases k <;> simp [U, pt]⟩
    rw [hval, hval] at hk'
    by_cases h0 : k = 0
    · subst h0
      revert hk hk'
      simp only [if_true]
      cases word s i 0 <;> cases word s j 0 <;> cases v <;> simp
    · simp only [h0, if_false] at hk'; exact hk hk'
  obtain ⟨u, hu, hd⟩ := hT2 _ ⟨w i, hw i, rfl⟩ _ ⟨w j, hw j, rfl⟩ hne
  apply hd
  have fin : ∀ k : Fin 3, pt k = u.1 → word s i k = word s j k → w i u.1 = w j u.1 := by
    intro k hk he
    rw [← hk, hval, hval]
    by_cases h0 : k = 0
    · subst h0; rw [he]
    · simp only [h0, if_false, he]
  rcases hu with hu | hu
  · obtain ⟨k, hk, hkt⟩ := htc i u hu
    exact fin k hkt (hall k (Or.inl hk))
  · obtain ⟨k, hk, hkt⟩ := htc j u hu
    exact fin k hkt (hall k (Or.inr hk))

end TraceTeachingStable

theorem trace_no_clash_teaching_one_stable_two {X : Type*} [Fintype X] (H : Set (X → Bool)) (hH : H.Nonempty)
    (ht : has_trace_no_clash_teaching H 1) : has_stable_sample_compression H 2 := by
  obtain ⟨L, h1, h2⟩ := TraceTeachingStable.rules_two H hH
    (TraceTeachingStable.no_pattern H ht) _ Finset.univ (fun _ => false) rfl
  exact TraceTeachingStable.stable_of_rules H 2 L h1
    fun S hS => h2 S hS (fun e _ => Or.inl (Finset.mem_univ _))
