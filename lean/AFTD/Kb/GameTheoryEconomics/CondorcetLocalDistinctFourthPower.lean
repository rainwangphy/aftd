import AFTD.Prelude

/-!
# condorcet_local_distinct_fourth_power

Topic: social_choice   Node: eb4acbb3a4df

Provenance: helper lemma. OP-4157, IN-2563 local scoring approach, 2026-12-22. A fresh reduction using a uniform truncation radius and a high-girth common predecessor graph. Related lower bounds https://hexagonmath.org/pdf/2611.00898v1 and upper bound https://arxiv.org/abs/2506.22133 .

For any radius-r rule and a four-branch tree with distinct labels through depth r+1, the fourth power of the fraction of root scores below j is at most the fraction of assignments for which all four child scores are below j.
-/

open Finset
set_option maxHeartbeats 4500000

theorem condorcet_local_distinct_fourth_power
    {X : Type} [Fintype X] [DecidableEq X] {r N : ℕ} (hN : 0 < N)
    (f : (List (Fin 4) → Fin N) → ℕ)
    (loc : ∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v)
    (c : List (Fin 4) → X)
    (inj : ∀ p w : List (Fin 4), p.length ≤ r+1 → w.length ≤ r+1 → c p = c w → p = w)
    (j : ℕ) :
    (Finset.univ.filter (fun u : X → Fin N => f (fun p => u (c p)) < j)).card ^ 4 ≤
      (Finset.univ.filter (fun u : X → Fin N =>
        (Finset.univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))) < j)).card *
          Fintype.card (X → Fin N) ^ 3 := by
  classical
  let V := X → Fin N
  let J := Fin 4 → V
  let A := univ.filter (fun u : V => f (fun p => u (c p)) < j)
  let B := univ.filter (fun u : V => (univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))) < j)
  let D := Fintype.piFinset (fun _ : Fin 4 => A)
  let mark (x : X) := ∃ p : List (Fin 4), p.length ≤ r ∧ c p = x
  let child (x : X) := ∃ i, ∃ p : List (Fin 4), p.length ≤ r ∧ c (i :: p) = x
  let pack (u : V) (v : J) (x : X) :=
    if h : child x then v h.choose (c h.choose_spec.choose) else u x
  let store (u : V) (v : J) (i : Fin 4) (x : X) :=
    if h : mark x then u (c (i :: h.choose)) else v i x
  have take (u : V) (v : J) (i : Fin 4) (p : List (Fin 4)) (hp : p.length ≤ r) :
      pack u v (c (i::p)) = v i (c p) := by
    have h : child (c (i::p)) := ⟨i,p,hp,rfl⟩
    unfold pack
    rw [dif_pos h]
    obtain ⟨h1,h2⟩ := List.cons.inj (inj _ _ (by simpa using h.choose_spec.choose_spec.1)
      (by simpa using hp) h.choose_spec.choose_spec.2)
    rw [h2,h1]
  have give (u : V) (v : J) (i : Fin 4) (p : List (Fin 4)) (hp : p.length ≤ r) :
      store u v i (c p) = u (c (i::p)) := by
    have h : mark (c p) := ⟨p,hp,rfl⟩
    unfold store
    rw [dif_pos h,inj _ _ (h.choose_spec.1.trans (Nat.le_succ _)) (hp.trans (Nat.le_succ _)) h.choose_spec.2]
  let F : V × J → V × J := fun z => (pack z.1 z.2,store z.1 z.2)
  have inv : Function.Involutive F := by
    rintro ⟨u,v⟩
    apply Prod.ext
    · funext x
      by_cases h : child x
      · obtain ⟨i,p,hp,rfl⟩ := h
        exact (take (pack u v) (store u v) i p hp).trans (give u v i p hp)
      · simp [F,pack,h]
    · funext i x
      by_cases h : mark x
      · obtain ⟨p,hp,rfl⟩ := h
        exact (give (pack u v) (store u v) i p hp).trans (take u v i p hp)
      · simp [F,store,h]
  have fg : ((univ : Finset V) ×ˢ D).card ≤ (B ×ˢ (univ : Finset J)).card := by
    refine card_le_card_of_injOn F ?_ inv.injective.injOn
    rintro ⟨u,v⟩ h
    have hv := Fintype.mem_piFinset.mp (mem_product.mp h).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    apply (Finset.sup_lt_iff (by
      have hi := (mem_filter.mp (hv 0)).2
      exact Nat.zero_lt_of_lt hi)).mpr
    intro i _
    change f (fun p => pack u v (c (i::p))) < j
    rw [loc _ _ (take u v i)]
    exact (mem_filter.mp (hv i)).2
  letI : Nonempty V := ⟨fun _ => ⟨0,hN⟩⟩
  have sz : D.card = A.card ^ 4 := by simp [D,Fintype.card_piFinset]
  rw [card_product,card_product,card_univ,card_univ,sz] at fg
  have sj : Fintype.card J = Fintype.card V ^ 4 := by
    exact (Fintype.card_fun (α:=Fin 4) (β:=V)).trans (by rw [Fintype.card_fin])
  rw [sj,pow_succ (Fintype.card V) 3,← mul_assoc,mul_comm _ (Fintype.card V)] at fg
  exact Nat.le_of_mul_le_mul_left fg Fintype.card_pos
