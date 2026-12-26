import AFTD.Prelude

/-!
# ks2_tile_coloring

Topic: np_completeness   Node: e3b0aae83a32

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Section 4. Direct finite tableau construction from the knowledge base definition of nondeterministic polynomial time.

For a finite set of sites, one tile per site, unary admissibility tests and binary compatibility tests at offsets one and w, satisfiability is equivalent to proper Boolean coloring of the explicit incidence family ks2_tile_edge. Each site has its own reference and complementary reference.
-/

open Finset
open scoped Classical

abbrev ks2_tile_vertex (q : ℕ) := Option (Option (Fin q))
abbrev ks2_tile_label (q : ℕ) := Unit ⊕ Unit ⊕ Bool ⊕ Fin q ⊕ Bool × Fin q × Fin q

def ks2_tile_bound (q : ℕ) : ℕ :=
  3 * (Fintype.card (ks2_tile_label q) + Fintype.card (ks2_tile_vertex q))

def ks2_tile_step (w : ℕ) (b : Bool) : ℕ := if b then w else 1

def ks2_tile_sat {q : ℕ} (n w : ℕ) (allow : ℕ → Fin q → Prop)
    (ok : Bool → ℕ → Fin q → Fin q → Prop) : Prop :=
  ∃ f : Fin n → Fin q, (∀ i, allow i.val (f i)) ∧
    ∀ (b : Bool) (i j : Fin n), j.val = i.val + ks2_tile_step w b →
      ok b i.val (f i) (f j)

def ks2_tile_dummy {q : ℕ} (i j : ℕ) (x : ks2_tile_vertex q) : Prop :=
  j = i ∧ (x = none ∨ x = some none)

def ks2_tile_hit {q : ℕ} (n w : ℕ) (allow : ℕ → Fin q → Prop)
    (ok : Bool → ℕ → Fin q → Fin q → Prop)
    (i : ℕ) (l : ks2_tile_label q) (j : ℕ) (x : ks2_tile_vertex q) : Prop :=
  match l with
  | .inl _ => ks2_tile_dummy i j x
  | .inr (.inl _) => j = i ∧ x ≠ none
  | .inr (.inr (.inl b)) =>
      if i + ks2_tile_step w b < n then
        (j = i ∧ x = some none) ∨ (j = i + ks2_tile_step w b ∧ x = none)
      else ks2_tile_dummy i j x
  | .inr (.inr (.inr (.inl a))) =>
      if allow i a then ks2_tile_dummy i j x
      else j = i ∧ (x = none ∨ x = some (some a))
  | .inr (.inr (.inr (.inr (b,a,d)))) =>
      if i + ks2_tile_step w b < n ∧ ¬ ok b i a d then
        (j = i ∧ (x = none ∨ x = some (some a))) ∨
        (j = i + ks2_tile_step w b ∧ x = some (some d))
      else ks2_tile_dummy i j x

noncomputable def ks2_tile_edge {q : ℕ} (n w : ℕ) (allow : ℕ → Fin q → Prop)
    (ok : Bool → ℕ → Fin q → Fin q → Prop)
    (e : Fin n × ks2_tile_label q) : Finset (Fin n × ks2_tile_vertex q) :=
  univ.filter fun v => ks2_tile_hit n w allow ok e.1.val e.2 v.1.val v.2

theorem ks2_tile_mem {n w q : ℕ} {allow : ℕ → Fin q → Prop}
    {ok : Bool → ℕ → Fin q → Fin q → Prop} {i j : Fin n}
    {l : ks2_tile_label q} {x : ks2_tile_vertex q} :
    (j,x) ∈ ks2_tile_edge n w allow ok (i,l) ↔
      ks2_tile_hit n w allow ok i.val l j.val x := by
  simp only [ks2_tile_edge, mem_filter, mem_univ, true_and]

theorem ks2_tile_offsets {n w q : ℕ} {allow : ℕ → Fin q → Prop}
    {ok : Bool → ℕ → Fin q → Fin q → Prop} {i j : Fin n}
    {l : ks2_tile_label q} {x : ks2_tile_vertex q}
    (h : (j,x) ∈ ks2_tile_edge n w allow ok (i,l)) :
    j.val = i.val ∨ j.val = i.val + 1 ∨ j.val = i.val + w := by
  rw [ks2_tile_mem] at h
  rcases l with _ | (_ | (b | (a | ⟨b,a,d⟩)))
  · exact .inl h.1
  · exact .inl h.1
  · cases b <;> simp only [ks2_tile_hit, ks2_tile_dummy, ks2_tile_step, Bool.false_eq_true,
      if_false, if_true] at h <;> split at h <;> tauto
  · simp only [ks2_tile_hit, ks2_tile_dummy] at h
    split at h <;> exact .inl h.1
  · cases b <;> simp only [ks2_tile_hit, ks2_tile_dummy, ks2_tile_step, Bool.false_eq_true,
      if_false, if_true] at h <;> split at h <;> tauto

theorem ks2_tile_lower {n w q : ℕ} {allow : ℕ → Fin q → Prop}
    {ok : Bool → ℕ → Fin q → Fin q → Prop} (hq : 0 < q)
    (e : Fin n × ks2_tile_label q) :
    2 ≤ (ks2_tile_edge n w allow ok e).card := by
  rcases e with ⟨i,l⟩
  apply one_lt_card.mpr
  rcases l with _ | (_ | (b | (a | ⟨b,a,d⟩)))
  · exact ⟨(i,none), ks2_tile_mem.mpr ⟨rfl,.inl rfl⟩,
      (i,some none), ks2_tile_mem.mpr ⟨rfl,.inr rfl⟩, by simp⟩
  · exact ⟨(i,some none), ks2_tile_mem.mpr ⟨rfl,by simp⟩,
      (i,some (some ⟨0,hq⟩)), ks2_tile_mem.mpr ⟨rfl,by simp⟩, by simp⟩
  · by_cases h : i.val + ks2_tile_step w b < n
    · refine ⟨(i,some none), ?_, (⟨_,h⟩,none), ?_, by simp⟩ <;>
        simp [ks2_tile_mem, ks2_tile_hit, h]
    · refine ⟨(i,none), ?_, (i,some none), ?_, by simp⟩ <;>
        simp [ks2_tile_mem, ks2_tile_hit, h, ks2_tile_dummy]
  · by_cases h : allow i.val a
    · refine ⟨(i,none), ?_, (i,some none), ?_, by simp⟩ <;>
        simp [ks2_tile_mem, ks2_tile_hit, h, ks2_tile_dummy]
    · refine ⟨(i,none), ?_, (i,some (some a)), ?_, by simp⟩ <;>
        simp [ks2_tile_mem, ks2_tile_hit, h]
  · by_cases h : i.val + ks2_tile_step w b < n ∧ ¬ ok b i.val a d
    · refine ⟨(i,none), ?_, (i,some (some a)), ?_, by simp⟩ <;>
        simp only [ks2_tile_mem, ks2_tile_hit, if_pos h] <;> tauto
    · refine ⟨(i,none), ?_, (i,some none), ?_, by simp⟩ <;>
        simp only [ks2_tile_mem, ks2_tile_hit, if_neg h, ks2_tile_dummy] <;> tauto

theorem ks2_tile_upper {n w q : ℕ} {allow : ℕ → Fin q → Prop}
    {ok : Bool → ℕ → Fin q → Fin q → Prop}
    (e : Fin n × ks2_tile_label q) :
    (ks2_tile_edge n w allow ok e).card ≤ ks2_tile_bound q := by
  rcases e with ⟨i,l⟩
  let atStep := fun k : ℕ => if h : i.val+k < n then (⟨i.val+k,h⟩ : Fin n) else i
  let S : Finset (Fin n) := {i, atStep 1, atStep w}
  have sc : S.card ≤ 3 := card_le_three
  have hs (j : Fin n) (k : ℕ) (h : j.val = i.val+k) : j = atStep k := by
    have hk : i.val+k < n := h ▸ j.isLt
    simp only [atStep, dif_pos hk]
    exact Fin.ext h
  have sub : ks2_tile_edge n w allow ok (i,l) ⊆ S ×ˢ (univ : Finset (ks2_tile_vertex q)) := by
    rintro ⟨j,x⟩ hj
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    simp only [S,mem_insert,mem_singleton]
    rcases ks2_tile_offsets hj with h | h | h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (hs j 1 h))
    · exact .inr (.inr (hs j w h))
  apply (card_le_card sub).trans
  rw [card_product,card_univ]
  exact Nat.mul_le_mul sc (Nat.le_add_left _ _)

theorem ks2_tile_degree {n w q : ℕ} {allow : ℕ → Fin q → Prop}
    {ok : Bool → ℕ → Fin q → Fin q → Prop}
    (v : Fin n × ks2_tile_vertex q) :
    (univ.filter (fun e => v ∈ ks2_tile_edge n w allow ok e)).card ≤ ks2_tile_bound q := by
  rcases v with ⟨j,x⟩
  let predSite := fun k : ℕ => (⟨j.val-k,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin n)
  let S : Finset (Fin n) := {j, predSite 1, predSite w}
  have sc : S.card ≤ 3 := card_le_three
  have hs (i : Fin n) (k : ℕ) (h : j.val = i.val+k) : i = predSite k :=
    Fin.ext (show i.val = j.val-k by omega)
  have sub : univ.filter (fun e => (j,x) ∈ ks2_tile_edge n w allow ok e) ⊆
      S ×ˢ (univ : Finset (ks2_tile_label q)) := by
    rintro ⟨i,l⟩ hi
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    simp only [S,mem_insert,mem_singleton]
    rcases ks2_tile_offsets (mem_filter.mp hi).2 with h | h | h
    · exact .inl (Fin.ext h.symm)
    · exact .inr (.inl (hs i 1 h))
    · exact .inr (.inr (hs i w h))
  apply (card_le_card sub).trans
  rw [card_product,card_univ]
  exact Nat.mul_le_mul sc (Nat.le_add_right _ _)

theorem ks2_tile_coloring {n w q : ℕ} {allow : ℕ → Fin q → Prop}
    {ok : Bool → ℕ → Fin q → Fin q → Prop} :
    ks2_tile_sat n w allow ok ↔
      ∃ g : Fin n × ks2_tile_vertex q → Bool, ∀ e, ¬ ∃ b : Bool,
        ∀ v ∈ ks2_tile_edge n w allow ok e, g v = b := by
  constructor
  · rintro ⟨f,hf,hpair⟩
    let g : Fin n × ks2_tile_vertex q → Bool := fun v =>
      match v.2 with
      | none => true
      | some none => false
      | some (some a) => decide (f v.1 = a)
    refine ⟨g,?_⟩
    rintro ⟨i,l⟩ ⟨b,h⟩
    have hs (j : Fin n) (x : ks2_tile_vertex q) (hh : ks2_tile_hit n w allow ok i.val l j.val x) :
        g (j,x) = b := h _ (ks2_tile_mem.mpr hh)
    have hd : g (i,none) ≠ g (i,some none) := by simp [g]
    have inactive (hen : ∀ x, ks2_tile_dummy i.val i.val x → ks2_tile_hit n w allow ok i.val l i.val x) :
        False := hd ((hs i none (hen _ ⟨rfl,.inl rfl⟩)).trans
          (hs i (some none) (hen _ ⟨rfl,.inr rfl⟩)).symm)
    rcases l with _ | (_ | (u | (a | ⟨u,a,d⟩)))
    · exact inactive (fun _ h' => h')
    · have hB := hs i (some none) ⟨rfl,by simp⟩
      have hX := hs i (some (some (f i))) ⟨rfl,by simp⟩
      simpa [g] using hB.trans hX.symm
    · by_cases hu : i.val + ks2_tile_step w u < n
      · let j : Fin n := ⟨_,hu⟩
        have hB := hs i (some none) (by simp [ks2_tile_hit,hu])
        have hT := hs j none (by simp [ks2_tile_hit,hu,j])
        simpa [g] using hB.trans hT.symm
      · apply inactive
        simp [ks2_tile_hit,hu]
    · by_cases ha : allow i.val a
      · apply inactive
        simp [ks2_tile_hit,ha]
      · have hT := hs i none (by simp [ks2_tile_hit,ha])
        have hX := hs i (some (some a)) (by simp [ks2_tile_hit,ha])
        have he : f i = a := by simpa [g] using hX.trans hT.symm
        exact ha (he ▸ hf i)
    · by_cases hu : i.val + ks2_tile_step w u < n ∧ ¬ ok u i.val a d
      · let j : Fin n := ⟨_,hu.1⟩
        have hT := hs i none (by simp only [ks2_tile_hit,if_pos hu] <;> tauto)
        have hX := hs i (some (some a)) (by simp only [ks2_tile_hit,if_pos hu] <;> tauto)
        have hY := hs j (some (some d)) (by simp only [ks2_tile_hit,if_pos hu,j] <;> tauto)
        have he : f i = a := by simpa [g] using hX.trans hT.symm
        have hd' : f j = d := by simpa [g] using hY.trans hT.symm
        apply hu.2
        rw [← he, ← hd']
        exact hpair u i j rfl
      · apply inactive
        simp only [ks2_tile_hit,if_neg hu,imp_self,forall_const]
  · rintro ⟨g,hg⟩
    have binary (x y z : Bool) (hx : x ≠ z) (hy : y ≠ z) : x = y := by
      cases x <;> cases y <;> cases z <;> simp_all
    have hTB (i : Fin n) : g (i,none) ≠ g (i,some none) := by
      intro eq
      apply hg (i,.inl ())
      refine ⟨g (i,none),?_⟩
      rintro ⟨j,x⟩ h
      rw [ks2_tile_mem] at h
      change j.val = i.val ∧ (x = none ∨ x = some none) at h
      obtain ⟨hj,hx⟩ := h
      obtain rfl := Fin.ext hj
      rcases hx with rfl | rfl
      · rfl
      · exact eq.symm
    have hlink (u : Bool) (i j : Fin n) (hij : j.val = i.val + ks2_tile_step w u) :
        g (j,none) = g (i,none) := by
      apply binary _ _ _ _ (hTB i)
      intro eq
      have hu : i.val + ks2_tile_step w u < n := hij ▸ j.isLt
      apply hg (i,.inr (.inr (.inl u)))
      refine ⟨g (i,some none),?_⟩
      rintro ⟨r,x⟩ h
      simp only [ks2_tile_mem,ks2_tile_hit,if_pos hu] at h
      rcases h with ⟨hr,rfl⟩ | ⟨hr,rfl⟩
      · rw [Fin.ext hr]
      · rw [Fin.ext (hr.trans hij.symm)]
        exact eq
    have choice (i : Fin n) : ∃ a : Fin q, g (i,some (some a)) = g (i,none) := by
      by_contra! bad
      apply hg (i,.inr (.inl ()))
      refine ⟨g (i,some none),?_⟩
      rintro ⟨j,x⟩ h
      change (j,x) ∈ ks2_tile_edge n w allow ok _ at h
      rw [ks2_tile_mem] at h
      change j.val = i.val ∧ x ≠ none at h
      obtain ⟨hj,hx⟩ := h
      rw [Fin.ext hj]
      rcases x with _ | (_ | a)
      · exact (hx rfl).elim
      · rfl
      · exact binary _ _ _ (bad a) (hTB i).symm
    choose f hf using choice
    refine ⟨f,?_,?_⟩
    · intro i
      by_contra bad
      apply hg (i,.inr (.inr (.inr (.inl (f i)))))
      refine ⟨g (i,none),?_⟩
      rintro ⟨j,x⟩ h
      simp only [ks2_tile_mem,ks2_tile_hit,if_neg bad] at h
      obtain ⟨hj,hx⟩ := h
      rw [Fin.ext hj]
      rcases hx with rfl | rfl
      · rfl
      · exact hf i
    · intro u i j hij
      by_contra bad
      have hu : i.val + ks2_tile_step w u < n ∧ ¬ ok u i.val (f i) (f j) :=
        ⟨hij ▸ j.isLt,bad⟩
      apply hg (i,.inr (.inr (.inr (.inr (u,f i,f j)))))
      refine ⟨g (i,none),?_⟩
      rintro ⟨r,x⟩ h
      simp only [ks2_tile_mem,ks2_tile_hit,if_pos hu] at h
      rcases h with ⟨hr,hx⟩ | ⟨hr,rfl⟩
      · rw [Fin.ext hr]
        rcases hx with rfl | rfl
        · rfl
        · exact hf i
      · rw [Fin.ext (hr.trans hij.symm)]
        exact (hf j).trans (hlink u i j hij)
