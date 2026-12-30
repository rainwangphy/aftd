import AFTD.Prelude
import AFTD.Kb.Tcs.OneVertexGluing

/-!
# first_moment_gluing_subgraph_exists

Topic: graphs   Node: b0aff271e515

Provenance: formalization of a published result. Source: arXiv:2612.43846 Lemma 4

Let H be an 8-vertex simple graph with a designated root vertex v_star, and let G be an (one_vertex_gluing H v_star)-free finite simple graph on vertex type V. Then there exists a vertex subset s : Finset V such that the induced subgraph G[s] is H-free, and the number of edges in G[s] is at least ((e(G) : ℝ) - 7 * |V|) / 2^16.
-/

/-- Two copies of `H` rooted at the same vertex `v` that are otherwise disjoint produce a copy of
the one-vertex gluing of `H` at `v_star` inside `G`. -/
lemma first_moment_gluing_subgraph_exists_glue_copy_aux
    {V_H : Type*} [Fintype V_H] {H : SimpleGraph V_H} {v_star : V_H}
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (f g : H.Copy G) (v : V) (hf : f v_star = v) (hg : g v_star = v)
    (hdisj : ∀ x, x ∈ (Finset.univ.image (fun y : V_H => g y)) \ {v} →
      x ∉ (Finset.univ.image (fun y : V_H => f y))) :
    Nonempty ((one_vertex_gluing H v_star).Copy G) := by
  classical
  let φ : V_H ⊕ {x : V_H // x ≠ v_star} → V := fun z =>
    match z with
    | Sum.inl x => g x
    | Sum.inr y => f y.1
  have hmap_rel : ∀ {a b : V_H ⊕ {x : V_H // x ≠ v_star}},
      (one_vertex_gluing H v_star).Adj a b → G.Adj (φ a) (φ b) := by
    intro a b hab
    rcases a with x | x <;> rcases b with y | y
    · simp only [one_vertex_gluing] at hab
      simpa [φ] using g.toHom.map_adj hab
    · simp only [one_vertex_gluing] at hab
      rcases hab with ⟨rfl, hxy⟩
      simpa [φ, hg, hf] using f.toHom.map_adj hxy
    · simp only [one_vertex_gluing] at hab
      rcases hab with ⟨rfl, hxy⟩
      have h := f.toHom.map_adj hxy
      simpa [φ, hg, hf, G.adj_comm] using h
    · simp only [one_vertex_gluing] at hab
      simpa [φ] using f.toHom.map_adj hab
  have hinj : Function.Injective φ := by
    intro a b hab
    rcases a with x | x <;> rcases b with y | y
    · simp only [φ] at hab
      have hxy := g.injective hab
      subst hxy; rfl
    · simp only [φ] at hab
      exfalso
      by_cases hx : x = v_star
      · have hfx : f y.1 = f v_star := by
          rw [← hab, hx, hg, hf]
        exact y.2 (f.injective hfx)
      · have hmemA : g x ∈ Finset.univ.image (fun z : V_H => g z) := by
          rw [Finset.mem_image]; exact ⟨x, Finset.mem_univ _, rfl⟩
        have hnev : g x ≠ v := by
          intro hgx
          exact hx (g.injective (hgx.trans hg.symm))
        have hmem : g x ∈ (Finset.univ.image (fun z : V_H => g z)) \ {v} := by
          rw [Finset.mem_sdiff]
          exact ⟨hmemA, by simpa using hnev⟩
        have hmemf : g x ∈ Finset.univ.image (fun z : V_H => f z) := by
          rw [Finset.mem_image]; exact ⟨y.1, Finset.mem_univ _, hab.symm⟩
        exact hdisj (g x) hmem hmemf
    · simp only [φ] at hab
      exfalso
      by_cases hy : y = v_star
      · have hfx : f x.1 = f v_star := by
          rw [hab, hy, hg, hf]
        exact x.2 (f.injective hfx)
      · have hmemA : g y ∈ Finset.univ.image (fun z : V_H => g z) := by
          rw [Finset.mem_image]; exact ⟨y, Finset.mem_univ _, rfl⟩
        have hney : g y ≠ v := by
          intro hgy
          exact hy (g.injective (hgy.trans hg.symm))
        have hmem : g y ∈ (Finset.univ.image (fun z : V_H => g z)) \ {v} := by
          rw [Finset.mem_sdiff]
          exact ⟨hmemA, by simpa using hney⟩
        have hmemf : g y ∈ Finset.univ.image (fun z : V_H => f z) := by
          rw [Finset.mem_image]; exact ⟨x.1, Finset.mem_univ _, hab⟩
        exact hdisj (g y) hmem hmemf
    · simp only [φ] at hab
      have hxy := f.injective hab
      have hsub : x = y := Subtype.ext hxy
      subst hsub; rfl
  exact ⟨⟨⟨φ, hmap_rel⟩, hinj⟩⟩

/-- First-moment graph gluing lemma: every H*-free graph contains an H-free induced subgraph with at least (e(G) - 7n)/2^16 edges. -/
theorem first_moment_gluing_subgraph_exists
    {V_H : Type*} [Fintype V_H] (hH : Fintype.card V_H = 8)
    (H : SimpleGraph V_H) (v_star : V_H)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (one_vertex_gluing H v_star).Free G) :
    ∃ s : Finset V, H.Free (G.induce (s : Set V)) ∧
      (((G.edgeFinset.card : ℝ) - 7 * (Fintype.card V : ℝ)) / 2 ^ 16 ≤
        (((G.induce (s : Set V)).edgeFinset.card : ℝ))) := by
  classical
  let rootCopy : (v : V) → Option {f : H.Copy G // f v_star = v} := fun v =>
    if h : Nonempty {f : H.Copy G // f v_star = v} then some h.some else none
  let U : V → Finset V := fun v =>
    match rootCopy v with
    | none => ∅
    | some f => (Finset.univ.image (fun x : V_H => f.1 x)) \ {v}
  have hU_card : ∀ v, (U v).card ≤ 7 := by
    intro v
    cases hv : rootCopy v with
    | none => simp [U, hv]
    | some f =>
      simp only [U, hv]
      have himg : (Finset.univ.image (fun x : V_H => f.1 x)).card = 8 := by
        have hc := Finset.card_image_of_injective
          (s := (Finset.univ : Finset V_H)) (f := fun x : V_H => f.1 x) f.1.injective
        simpa [Finset.card_univ, hH] using hc
      have hmem : v ∈ Finset.univ.image (fun x : V_H => f.1 x) := by
        rw [Finset.mem_image]
        exact ⟨v_star, Finset.mem_univ _, f.2⟩
      rw [← Finset.erase_eq, Finset.card_erase_of_mem hmem, himg]
  have hU_inter : ∀ (v : V) (f : H.Copy G), f v_star = v →
      ∃ x ∈ U v, x ∈ (Finset.univ.image (fun y : V_H => f y)) := by
    intro v f hfv
    by_contra hno
    push Not at hno
    have hex : Nonempty {f : H.Copy G // f v_star = v} := ⟨⟨f, hfv⟩⟩
    have hroot : rootCopy v = some hex.some := by
      simp only [rootCopy]
      rw [dif_pos hex]
    have hgroot : hex.some.1 v_star = v := hex.some.2
    have hUseq : U v = (Finset.univ.image (fun x : V_H => hex.some.1 x)) \ {v} := by
      simp only [U, hroot]
    have hdisj : ∀ x, x ∈ (Finset.univ.image (fun y : V_H => hex.some.1 y)) \ {v} →
        x ∉ (Finset.univ.image (fun y : V_H => f y)) := by
      intro x hx
      exact hno x (by rwa [hUseq])
    have hcopy := first_moment_gluing_subgraph_exists_glue_copy_aux f hex.some v hfv hgroot hdisj
    exact hG hcopy
  let S : Finset V → Finset V := fun W => W.filter (fun w => U w ∩ W = ∅)
  have h_free : ∀ (W : Finset V), H.Free (G.induce ((S W : Finset V) : Set V)) := by
    intro W hcont
    obtain ⟨f⟩ := hcont
    let fG : H.Copy G :=
      ((SimpleGraph.Embedding.induce ((S W : Finset V) : Set V)).toCopy).comp f
    have hval : ∀ y : V_H, fG y = (f y).val := by
      intro y
      rfl
    let v : V := (f v_star).val
    have hfv : fG v_star = v := hval v_star
    obtain ⟨x, hxU, hximg⟩ := hU_inter v fG hfv
    obtain ⟨y, hyuniv, hyx⟩ := Finset.mem_image.mp hximg
    have hmemv : v ∈ S W := (f v_star).2
    have hmemx : x ∈ S W := by
      have hxy : x = (f y).val := by rw [← hyx, hval]
      rw [hxy]
      exact (f y).2
    have hxW : x ∈ W := (Finset.mem_filter.mp hmemx).1
    have hvcond : U v ∩ W = ∅ := (Finset.mem_filter.mp hmemv).2
    have hxint : x ∈ U v ∩ W := Finset.mem_inter.mpr ⟨hxU, hxW⟩
    rw [hvcond] at hxint
    exact Finset.notMem_empty x hxint
  have hU_irrefl : ∀ v, v ∉ U v := by
    intro v hv
    cases hrc : rootCopy v with
    | none => simp [U, hrc] at hv
    | some f =>
      simp only [U, hrc, Finset.mem_sdiff, Finset.mem_singleton] at hv
      exact hv.2 trivial
  set n : ℕ := Fintype.card V
  have card_subset_disjoint : ∀ (X Y : Finset V), X ∩ Y = ∅ →
      (Finset.univ.filter (fun W : Finset V => X ⊆ W ∧ Y ∩ W = ∅)).card
        = 2 ^ (n - (X ∪ Y).card) := by
    intro X Y hXY
    let Z : Finset V := Finset.univ \ (X ∪ Y)
    have hset : Finset.univ.filter (fun W : Finset V => X ⊆ W ∧ Y ∩ W = ∅)
        = Z.powerset.image (fun T => X ∪ T) := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · intro ⟨hXW, hYW⟩
        refine ⟨W \ X, ?_, ?_⟩
        · intro a ha
          rw [Finset.mem_sdiff] at ha
          simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
          intro haXY
          rcases haXY with haX | haY
          · exact ha.2 haX
          · have : a ∈ Y ∩ W := Finset.mem_inter.mpr ⟨haY, ha.1⟩
            rw [hYW] at this
            exact Finset.notMem_empty a this
        · ext a
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (haX | ⟨haW, _⟩)
            · exact hXW haX
            · exact haW
          · intro haW
            by_cases haX : a ∈ X
            · exact Or.inl haX
            · exact Or.inr ⟨haW, haX⟩
      · rintro ⟨T, hTZ, rfl⟩
        constructor
        · intro a ha
          exact Finset.mem_union_left T ha
        · rw [← Finset.not_nonempty_iff_eq_empty]
          rintro ⟨a, ha⟩
          rw [Finset.mem_inter, Finset.mem_union] at ha
          rcases ha with ⟨haY, haX | haT⟩
          · have : a ∈ X ∩ Y := Finset.mem_inter.mpr ⟨haX, haY⟩
            rw [hXY] at this
            exact Finset.notMem_empty a this
          · have haZ := hTZ haT
            simp only [Z, Finset.mem_sdiff, Finset.mem_union] at haZ
            exact haZ.2 (Or.inr haY)
    rw [hset]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ (X ∪ Y))]
      simp [Finset.card_univ, n]
    · intro T hT T' hT' hEq
      rw [Finset.mem_coe, Finset.mem_powerset] at hT hT'
      simp only at hEq
      have hTdisj : ∀ a, a ∈ T → a ∉ X := by
        intro a haT haX
        have haZ := hT haT
        simp only [Z, Finset.mem_sdiff, Finset.mem_union] at haZ
        exact haZ.2 (Or.inl haX)
      have hT'disj : ∀ a, a ∈ T' → a ∉ X := by
        intro a haT' haX
        have haZ := hT' haT'
        simp only [Z, Finset.mem_sdiff, Finset.mem_union] at haZ
        exact haZ.2 (Or.inl haX)
      ext a
      constructor
      · intro haT
        have : a ∈ X ∪ T' := by rw [← hEq]; exact Finset.mem_union_right X haT
        rcases Finset.mem_union.mp this with h | h
        · exact False.elim (hTdisj a haT h)
        · exact h
      · intro haT'
        have : a ∈ X ∪ T := by rw [hEq]; exact Finset.mem_union_right X haT'
        rcases Finset.mem_union.mp this with h | h
        · exact False.elim (hT'disj a haT' h)
        · exact h
  have bad_bound :
      (G.edgeFinset.filter (fun e => (e.toFinset ∩ e.toFinset.biUnion U).Nonempty)).card
        ≤ 7 * n := by
    have sym2_eq_of_mem : ∀ {e : Sym2 V} {v a : V},
        v ∈ e.toFinset → a ∈ e.toFinset → v ≠ a → e = s(v, a) := by
      intro e v a hv ha hne
      induction e using Sym2.ind with
      | h x y =>
        rw [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton] at hv ha
        rcases hv with rfl | rfl <;> rcases ha with rfl | rfl
        · exact absurd rfl hne
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne
    let bad : Finset (Sym2 V) :=
      G.edgeFinset.filter (fun e => (e.toFinset ∩ e.toFinset.biUnion U).Nonempty)
    let sig : Finset (Σ v : V, V) := Finset.univ.sigma (fun v => U v)
    let f : (Σ v : V, V) → Sym2 V := fun p => s(p.1, p.2)
    have hsub : bad ⊆ sig.image f := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heE, a, ha⟩ := he
      rw [Finset.mem_inter, Finset.mem_biUnion] at ha
      obtain ⟨ha_e, v, hv_e, haUv⟩ := ha
      have hne : v ≠ a := by
        intro hva
        have haUv' : v ∈ U v := by rwa [← hva] at haUv
        exact hU_irrefl v haUv'
      have heq : e = s(v, a) := sym2_eq_of_mem hv_e ha_e hne
      rw [Finset.mem_image]
      refine ⟨⟨v, a⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        exact ⟨Finset.mem_univ v, haUv⟩
      · exact heq.symm
    have hc1 : bad.card ≤ (sig.image f).card := Finset.card_le_card hsub
    have hc2 : (sig.image f).card ≤ sig.card := Finset.card_image_le
    have hcs : sig.card = ∑ v : V, (U v).card := by
      simp [sig, Finset.card_sigma]
    have hsum_le : (∑ v : V, (U v).card) ≤ ∑ _v : V, (7 : ℕ) :=
      Finset.sum_le_sum (fun v _ => hU_card v)
    have hsum7 : (∑ _v : V, (7 : ℕ)) = 7 * n := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    calc bad.card ≤ sig.card := le_trans hc1 hc2
      _ = ∑ v : V, (U v).card := hcs
      _ ≤ ∑ _v : V, (7 : ℕ) := hsum_le
      _ = 7 * n := hsum7
  have good_count : ∀ e ∈ G.edgeFinset, e.toFinset ∩ e.toFinset.biUnion U = ∅ →
      ((2 ^ n : ℕ) : ℝ) ≤
        ((Finset.univ.filter (fun W : Finset V => e.toFinset ⊆ S W)).card : ℝ) * ((2 ^ 16 : ℕ) : ℝ) := by
    intro e he hgood
    have subset_iff : ∀ (X W : Finset V),
        X ⊆ S W ↔ X ⊆ W ∧ (X.biUnion U) ∩ W = ∅ := by
      intro X W
      constructor
      · intro h
        constructor
        · intro x hx
          exact (Finset.mem_filter.mp (h hx)).1
        · rw [← Finset.not_nonempty_iff_eq_empty]
          rintro ⟨a, ha⟩
          rw [Finset.mem_inter, Finset.mem_biUnion] at ha
          obtain ⟨haBi, haW⟩ := ha
          obtain ⟨x, hxX, haUx⟩ := haBi
          have hxout : U x ∩ W = ∅ := (Finset.mem_filter.mp (h hxX)).2
          have haU : a ∈ U x ∩ W := Finset.mem_inter.mpr ⟨haUx, haW⟩
          rw [hxout] at haU
          exact Finset.notMem_empty a haU
      · rintro ⟨hXW, hY⟩ x hx
        rw [Finset.mem_filter]
        constructor
        · exact hXW hx
        · rw [← Finset.not_nonempty_iff_eq_empty]
          rintro ⟨a, ha⟩
          rw [Finset.mem_inter] at ha
          have haBi : a ∈ X.biUnion U := by
            rw [Finset.mem_biUnion]; exact ⟨x, hx, ha.1⟩
          have haY : a ∈ (X.biUnion U) ∩ W := Finset.mem_inter.mpr ⟨haBi, ha.2⟩
          rw [hY] at haY
          exact Finset.notMem_empty a haY
    have card_edge : e.toFinset.card = 2 := by
      induction e using Sym2.ind with
      | h x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rw [Sym2.toFinset_mk_eq, Finset.card_pair]
        exact G.ne_of_adj he
    let X : Finset V := e.toFinset
    let Y : Finset V := X.biUnion U
    have hfilt : Finset.univ.filter (fun W : Finset V => e.toFinset ⊆ S W)
        = Finset.univ.filter (fun W : Finset V => X ⊆ W ∧ Y ∩ W = ∅) := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact subset_iff X W
    have hcard : (Finset.univ.filter (fun W : Finset V => e.toFinset ⊆ S W)).card
        = 2 ^ (n - (X ∪ Y).card) := by
      rw [hfilt]
      exact card_subset_disjoint X Y hgood
    have hYcard : Y.card ≤ 14 := by
      have h1 : Y.card ≤ ∑ a ∈ X, (U a).card := Finset.card_biUnion_le
      have h2 : (∑ a ∈ X, (U a).card) ≤ ∑ _a ∈ X, (7 : ℕ) :=
        Finset.sum_le_sum (fun a _ => hU_card a)
      have h3 : (∑ _a ∈ X, (7 : ℕ)) = X.card * 7 := by
        rw [Finset.sum_const, smul_eq_mul]
      have h4 : X.card = 2 := card_edge
      omega
    have hk_le16 : (X ∪ Y).card ≤ 16 := by
      have hdisj : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr hgood
      have hcu := Finset.card_union_of_disjoint hdisj
      rw [hcu, card_edge]
      omega
    have hk_le_n : (X ∪ Y).card ≤ n := by
      have h := Finset.card_le_card (Finset.subset_univ (X ∪ Y))
      simpa [n] using h
    rw [hcard]
    have hpow_nat : 2 ^ n ≤ 2 ^ (n - (X ∪ Y).card) * 2 ^ 16 := by
      have hexp : n ≤ n - (X ∪ Y).card + 16 := by omega
      have h1 : 2 ^ n ≤ 2 ^ (n - (X ∪ Y).card + 16) :=
        Nat.pow_le_pow_right (by norm_num) hexp
      rw [pow_add] at h1
      exact h1
    exact_mod_cast hpow_nat
  have hΦ : ∀ W : Finset V,
      (((G.induce ((S W : Finset V) : Set V)).edgeFinset.card : ℝ))
        = ∑ e ∈ G.edgeFinset, (if e.toFinset ⊆ S W then (1:ℝ) else 0) := by
    intro W
    rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) (S W)]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.toFinset ⊆ S W <;> simp [h]
  have hsum : ∑ W : Finset V, ∑ e ∈ G.edgeFinset, (if e.toFinset ⊆ S W then (1:ℝ) else 0)
      = ∑ e ∈ G.edgeFinset, ((Finset.univ.filter (fun W : Finset V => e.toFinset ⊆ S W)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases h : e.toFinset ⊆ S W <;> simp [h]
  let good : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => e.toFinset ∩ e.toFinset.biUnion U = ∅)
  let bad : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => (e.toFinset ∩ e.toFinset.biUnion U).Nonempty)
  have hpart : good.card + bad.card = G.edgeFinset.card := by
    have hb : bad = {a ∈ G.edgeFinset | ¬ (a.toFinset ∩ a.toFinset.biUnion U = ∅)} := by
      ext e
      simp only [bad, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Finset.nonempty_iff_ne_empty.mp h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Finset.nonempty_iff_ne_empty.mpr h2⟩
    rw [hb]
    exact Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
      (p := fun e : Sym2 V => e.toFinset ∩ e.toFinset.biUnion U = ∅)
  have hgood_contrib : ∀ e ∈ good,
      (2 : ℝ) ^ n / (2 : ℝ) ^ 16 ≤
        ((Finset.univ.filter (fun W : Finset V => e.toFinset ⊆ S W)).card : ℝ) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨heE, hgoode⟩ := he
    have h := good_count e heE hgoode
    have hcast : (((2 ^ n : ℕ)) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
    have hcast2 : (((2 ^ 16 : ℕ)) : ℝ) = (2 : ℝ) ^ 16 := by push_cast; ring
    rw [hcast, hcast2] at h
    have hpos : (0:ℝ) < (2 : ℝ) ^ 16 := by positivity
    rw [div_le_iff₀ hpos]
    linarith
  have htot : (2 : ℝ) ^ n * (((G.edgeFinset.card : ℝ) - 7 * (n : ℝ)) / (2 : ℝ) ^ 16)
      ≤ ∑ W : Finset V, ((G.induce ((S W : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    have hgoodsub : good ⊆ G.edgeFinset := by
      intro e he; exact (Finset.mem_filter.mp he).1
    have hgoodcard : ((G.edgeFinset.card : ℝ) - 7 * (n : ℝ)) ≤ (good.card : ℝ) := by
      have hb := hpart
      have hbl := bad_bound
      have : (good.card : ℝ) + (bad.card : ℝ) = (G.edgeFinset.card : ℝ) := by
        exact_mod_cast hb
      have hb2 : (bad.card : ℝ) ≤ 7 * (n : ℝ) := by exact_mod_cast hbl
      linarith
    have hstep1 : (good.card : ℝ) * ((2 : ℝ) ^ n / (2 : ℝ) ^ 16)
        ≤ ∑ e ∈ good, ((Finset.univ.filter (fun W : Finset V => e.toFinset ⊆ S W)).card : ℝ) := by
      have := Finset.sum_le_sum hgood_contrib
      simpa [Finset.sum_const, smul_eq_mul] using this
    have hstep2 :
        ∑ e ∈ good, ((Finset.univ.filter (fun W : Finset V => e.toFinset ⊆ S W)).card : ℝ)
        ≤ ∑ e ∈ G.edgeFinset,
            ((Finset.univ.filter (fun W : Finset V => e.toFinset ⊆ S W)).card : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hgoodsub ?_
      intro e _ _
      exact Nat.cast_nonneg _
    have hsum' : ∑ W : Finset V, ((G.induce ((S W : Finset V) : Set V)).edgeFinset.card : ℝ)
        = ∑ e ∈ G.edgeFinset,
            ((Finset.univ.filter (fun W : Finset V => e.toFinset ⊆ S W)).card : ℝ) := by
      rw [← hsum]
      exact Finset.sum_congr rfl (fun W _ => hΦ W)
    rw [hsum']
    calc (2 : ℝ) ^ n * (((G.edgeFinset.card : ℝ) - 7 * (n : ℝ)) / (2 : ℝ) ^ 16)
        = ((G.edgeFinset.card : ℝ) - 7 * (n : ℝ)) * ((2 : ℝ) ^ n / (2 : ℝ) ^ 16) := by ring
      _ ≤ (good.card : ℝ) * ((2 : ℝ) ^ n / (2 : ℝ) ^ 16) := by
          apply mul_le_mul_of_nonneg_right hgoodcard (by positivity)
      _ ≤ _ := le_trans hstep1 hstep2
  have hcarduniv : (Fintype.card (Finset V) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_finset]
    push_cast
    ring
  set c : ℝ := ((G.edgeFinset.card : ℝ) - 7 * (n : ℝ)) / (2 : ℝ) ^ 16
  have hsum_const : ∑ _W ∈ (Finset.univ : Finset (Finset V)), c
      = (2 : ℝ) ^ Fintype.card V * c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcarduniv]
  have huniv : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
  have hex : ∃ W ∈ (Finset.univ : Finset (Finset V)), c ≤
      ((G.induce ((S W : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    refine Finset.exists_le_of_sum_le huniv ?_
    rw [hsum_const]
    simpa [c, n] using htot
  obtain ⟨W, -, hW⟩ := hex
  exact ⟨S W, h_free W, hW⟩
