import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalPiCovers
import AFTD.Kb.Tcs.HypergraphTau
import AFTD.Kb.Tcs.G

/-!
# hypergraph_minimal_pi_covers_le_of_tau_eq_succ

Topic: combinatorics   Node: acc277dbfc9f

Provenance: helper lemma. arXiv:2612.27071

For any $k$-uniform hypergraph $\mathcal{F}$ with covering number $\tau(\mathcal{F}) = i+1$ and $p \le k$, the number of minimal $(p,i)$-covers satisfies the real bound $|\mathcal{C}_{p,i}(\mathcal{F})| \le \frac{k^i}{p^i}\binom{k}{p}$.
-/

open Finset

noncomputable def hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 S : Finset V) : Finset V :=
  open scoped Classical in
  if h : ∃ f ∈ F, S ∩ f = ∅ then Classical.choose h else e0

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness_mem
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 S : Finset V)
    (he0 : e0 ∈ F) :
    hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 S ∈ F := by
  unfold hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact he0

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness_inter_empty
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 S : Finset V)
    (h : ∃ f ∈ F, S ∩ f = ∅) :
    S ∩ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 S = ∅ := by
  unfold hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness
  rw [dif_pos h]
  exact (Classical.choose_spec h).2

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_not_cover
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (i : ℕ)
    (ht : hypergraph_tau F = i + 1) (s : Finset V) (hs : s.card ≤ i) :
    ∃ f ∈ F, s ∩ f = ∅ := by
  by_contra hne
  have hcov : ∀ f ∈ F, (s ∩ f).Nonempty := by
    intro f hf
    by_contra hempty
    exact hne ⟨f, hf, Finset.not_nonempty_iff_eq_empty.mp hempty⟩
  have h1 : hypergraph_tau F ≤ s.card := by
    unfold hypergraph_tau
    exact Nat.sInf_le ⟨s, hcov, rfl⟩
  omega

noncomputable def hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) :
    ℕ → Finset (List V)
  | 0 => {([] : List V)}
  | m + 1 =>
      ((hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 m).biUnion fun l =>
        ((hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset).image
          fun x => l ++ [x]))

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_length
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) :
    ∀ (m : ℕ) {l : List V},
      l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 m → l.length = m
  | 0, l, hl => by
      simp [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes] at hl
      simpa using hl
  | m + 1, l, hl => by
      simp only [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes,
        Finset.mem_biUnion, Finset.mem_image] at hl
      rcases hl with ⟨l0, hl0, x, hx, rfl⟩
      simp [List.length_append,
        hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_length F e0 m hl0]

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_mem_succ
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) (m : ℕ) (l : List V) :
    l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 (m+1) ↔
      ∃ l0 ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 m,
        ∃ x ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l0.toFinset,
          l = l0 ++ [x] := by
  simp only [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes,
    Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨l0, hl0, x, hx, h⟩
    exact ⟨l0, hl0, x, hx, h.symm⟩
  · rintro ⟨l0, hl0, x, hx, h⟩
    exact ⟨l0, hl0, x, hx, h.symm⟩

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_nodup
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) (i : ℕ)
    (ht : hypergraph_tau F = i + 1) :
    ∀ (m : ℕ), m ≤ i → ∀ {l : List V},
      l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 m → l.Nodup
  | 0, hm, l, hl => by
      simp [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes] at hl
      subst hl; simp
  | m + 1, hm, l, hl => by
      rw [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_mem_succ] at hl
      rcases hl with ⟨l0, hl0, x, hx, rfl⟩
      have hm' : m ≤ i := by omega
      have hnod :=
        hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_nodup F e0 i ht m hm' hl0
      have hlen :=
        hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_length F e0 m hl0
      have hcard : l0.toFinset.card = m := by
        rw [List.toFinset_card_of_nodup hnod, hlen]
      have hex : ∃ f ∈ F, l0.toFinset ∩ f = ∅ :=
        hypergraph_minimal_pi_covers_le_of_tau_eq_succ_not_cover F i ht l0.toFinset (by omega)
      have hdisj :=
        hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness_inter_empty F e0 l0.toFinset hex
      have hxnotfin : x ∉ l0.toFinset := by
        intro hxin
        have hxint : x ∈ l0.toFinset ∩
            hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l0.toFinset :=
          Finset.mem_inter.mpr ⟨hxin, hx⟩
        rw [hdisj] at hxint
        simp at hxint
      have hxnot : x ∉ l0 := by simpa [List.mem_toFinset] using hxnotfin
      rw [List.nodup_append]
      refine ⟨hnod, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst b
      exact fun h => hxnot (h ▸ ha)

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_card_le
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) (k : ℕ)
    (he0 : e0 ∈ F) (hunif : ∀ f ∈ F, f.card = k) :
    ∀ m, (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 m).card ≤ k ^ m
  | 0 => by simp [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes]
  | m + 1 => by
      have hstep :
          (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 (m+1)).card ≤
            (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 m).card * k := by
        apply Finset.card_biUnion_le_card_mul
        intro l hl
        calc
          ((hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset).image
              (fun x => l ++ [x])).card ≤
              (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset).card :=
            Finset.card_image_le
          _ = k := hunif _ (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness_mem F e0 l.toFinset he0)
      calc
        (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 (m+1)).card
            ≤ (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 m).card * k := hstep
        _ ≤ k ^ m * k := Nat.mul_le_mul_right k
          (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_card_le F e0 k he0 hunif m)
        _ = k ^ (m+1) := by rw [pow_succ]

noncomputable def hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 C : Finset V) :
    ℕ → Finset (List V)
  | 0 => {([] : List V)}
  | m + 1 =>
      ((hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m).biUnion fun l =>
        ((C ∩ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset).image
          fun x => l ++ [x]))

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_subset
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 C : Finset V) :
    ∀ m, hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m ⊆
      hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 m
  | 0 => by simp [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes,
      hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes]
  | m + 1 => by
      intro l hl
      simp only [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes,
        hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes,
        Finset.mem_biUnion, Finset.mem_image] at hl ⊢
      rcases hl with ⟨l0, hl0, x, hx, rfl⟩
      exact ⟨l0, hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_subset F e0 C m hl0,
        x, (Finset.mem_inter.mp hx).2, rfl⟩

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_subset_cover
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 C : Finset V) :
    ∀ m {l : List V},
      l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m → ∀ x ∈ l, x ∈ C
  | 0, l, hl => by
      simp [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes] at hl
      subst hl; simp
  | m + 1, l, hl => by
      simp only [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes,
        Finset.mem_biUnion, Finset.mem_image] at hl
      rcases hl with ⟨l0, hl0, x, hx, rfl⟩
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · exact hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_subset_cover
          F e0 C m hl0 y hy
      · subst hy; exact (Finset.mem_inter.mp hx).1

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_card_ge
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 C : Finset V) (p i : ℕ)
    (ht : hypergraph_tau F = i + 1)
    (hCcov : ∀ f ∈ F, p ≤ (C ∩ f).card)
    (he0 : e0 ∈ F) :
    ∀ m ≤ i, p ^ m ≤
      (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m).card := by
  intro m
  induction m with
  | zero =>
      intro hm
      simp [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes]
  | succ m ih =>
      intro hm
      have hm' : m ≤ i := by omega
      let A : List V → Finset (List V) := fun l =>
        (C ∩ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset).image
          (fun x => l ++ [x])
      have hdisj : (↑(hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m) :
          Set (List V)).PairwiseDisjoint A := by
        intro l1 hl1 l2 hl2 hne
        change Disjoint (A l1) (A l2)
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [A, Finset.mem_image] at hy1 hy2
        rcases hy1 with ⟨x1, hx1, h1⟩
        rcases hy2 with ⟨x2, hx2, h2⟩
        have hEq : l1 ++ [x1] = l2 ++ [x2] := h1.trans h2.symm
        have hlen1 : l1.length = m :=
          hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_length F e0 m
            (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_subset F e0 C m hl1)
        have hlen2 : l2.length = m :=
          hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_length F e0 m
            (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_subset F e0 C m hl2)
        have hlEq : l1 = l2 := (List.append_inj hEq (by rw [hlen1, hlen2])).1
        exact hne hlEq
      have hAge : ∀ l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m,
          p ≤ (A l).card := by
        intro l hl
        have hpref : l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 m :=
          hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_subset F e0 C m hl
        have hlen : l.length = m :=
          hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_length F e0 m hpref
        have hnod : l.Nodup :=
          hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_nodup F e0 i ht m hm' hpref
        have hwmem :
            hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset ∈ F :=
          hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness_mem F e0 l.toFinset he0
        have hcov : p ≤
            (C ∩ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset).card :=
          hCcov _ hwmem
        have hAcard : (A l).card =
            (C ∩ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset).card := by
          apply Finset.card_image_of_injOn
          intro x hx y hy hxy
          have hsingle : [x] = [y] := (List.append_inj hxy rfl).2
          simpa using hsingle
        simpa [hAcard]
      have hsum : ∑ l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m, p ≤
          ∑ l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m, (A l).card :=
        Finset.sum_le_sum hAge
      have hconst :
          (∑ l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m, p) =
            (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m).card * p := by
        simpa using Finset.sum_const_nat
          (s := hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m) (m := p)
          (f := fun _ => p) (fun _ _ => rfl)
      have hcard_eq :
          (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C (m+1)).card =
            ∑ l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m, (A l).card := by
        change ((hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m).biUnion A).card = _
        exact Finset.card_biUnion hdisj
      calc
        p ^ (m + 1) = p ^ m * p := by rw [pow_succ]
        _ ≤ (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m).card * p := by
          exact Nat.mul_le_mul_right p (ih hm')
        _ = ∑ l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m, p := hconst.symm
        _ ≤ ∑ l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C m, (A l).card := hsum
        _ = (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C (m+1)).card :=
          hcard_eq.symm

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_mem_minimal_pi_covers
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (p i : ℕ) (C : Finset V) :
    C ∈ minimal_pi_covers F p i ↔
      C ⊆ F.biUnion id ∧ C.card = p + i ∧
      (∀ f ∈ F, p ≤ (C ∩ f).card) ∧
      (∀ C' ⊂ C, ∃ f ∈ F, (C' ∩ f).card < p) := by
  simp [minimal_pi_covers]

noncomputable def hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) (p i : ℕ) :
    Finset (List V × Finset V) :=
  (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 i).biUnion fun l =>
    (Finset.powersetCard p
      (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset)).image
        fun Y => (l, Y)

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects_card_le
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) (k p i : ℕ)
    (he0 : e0 ∈ F) (hunif : ∀ f ∈ F, f.card = k) :
    (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects F e0 p i).card ≤
      k ^ i * Nat.choose k p := by
  have h1 :
      (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects F e0 p i).card ≤
        (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 i).card *
          Nat.choose k p := by
    unfold hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects
    apply Finset.card_biUnion_le_card_mul
    intro l hl
    calc
      ((Finset.powersetCard p
          (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset)).image
            (fun Y => (l, Y))).card ≤
          (Finset.powersetCard p
            (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset)).card :=
        Finset.card_image_le
      _ = (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset).card.choose p :=
        Finset.card_powersetCard p _
      _ = k.choose p := by
        rw [hunif _ (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness_mem F e0 l.toFinset he0)]
  exact h1.trans (Nat.mul_le_mul_right (Nat.choose k p)
    (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_card_le F e0 k he0 hunif i))

noncomputable def hypergraph_minimal_pi_covers_le_of_tau_eq_succ_objects_of_cover
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) (p i : ℕ)
    (C : Finset V) : Finset (List V × Finset V) :=
  (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects F e0 p i).filter
    fun o => List.toFinset o.1 ∪ o.2 = C

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_objects_of_cover_card_ge
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 C : Finset V) (p i : ℕ)
    (he0 : e0 ∈ F) (ht : hypergraph_tau F = i + 1)
    (hC : C ∈ minimal_pi_covers F p i) :
    p ^ i ≤ (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_objects_of_cover F e0 p i C).card := by
  have hCprop :=
    (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_mem_minimal_pi_covers F p i C).mp hC
  have hCcard : C.card = p + i := hCprop.2.1
  have hCcov : ∀ f ∈ F, p ≤ (C ∩ f).card := hCprop.2.2.1
  let f : List V → List V × Finset V := fun l => (l, C \ l.toFinset)
  have hmem : ∀ l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C i,
      f l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_objects_of_cover F e0 p i C := by
    intro l hl
    have hpref : l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes F e0 i :=
      hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_subset F e0 C i hl
    have hlen : l.length = i :=
      hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_length F e0 i hpref
    have hnod : l.Nodup :=
      hypergraph_minimal_pi_covers_le_of_tau_eq_succ_prefixes_nodup F e0 i ht i le_rfl hpref
    have hlcard : l.toFinset.card = i := by
      rw [List.toFinset_card_of_nodup hnod, hlen]
    have hsubC : l.toFinset ⊆ C := by
      intro x hx
      exact hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_subset_cover
        F e0 C i hl x (by simpa [List.mem_toFinset] using hx)
    have hYcard : (C \ l.toFinset).card = p := by
      rw [Finset.card_sdiff_of_subset hsubC, hCcard, hlcard]
      omega
    have hex : ∃ g ∈ F, l.toFinset ∩ g = ∅ :=
      hypergraph_minimal_pi_covers_le_of_tau_eq_succ_not_cover F i ht l.toFinset (by omega)
    have hwdisj :=
      hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness_inter_empty F e0 l.toFinset hex
    have hInsub : C ∩ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset ⊆
        C \ l.toFinset := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxC, hxw⟩
      rw [Finset.mem_sdiff]
      refine ⟨hxC, ?_⟩
      intro hxl
      have hxint : x ∈ l.toFinset ∩
          hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset :=
        Finset.mem_inter.mpr ⟨hxl, hxw⟩
      rw [hwdisj] at hxint
      simp at hxint
    have hcov : p ≤
        (C ∩ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset).card :=
      hCcov _ (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness_mem F e0 l.toFinset he0)
    have hEqset : C ∩ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset =
        C \ l.toFinset := by
      apply Finset.eq_of_subset_of_card_le hInsub
      rw [hYcard]
      exact hcov
    have hYsubW : C \ l.toFinset ⊆
        hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset := by
      intro y hy
      have hy' : y ∈ C ∩
          hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset := by
        rw [hEqset]; exact hy
      exact (Finset.mem_inter.mp hy').2
    have hYmem : C \ l.toFinset ∈ Finset.powersetCard p
        (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_witness F e0 l.toFinset) :=
      Finset.mem_powersetCard.mpr ⟨hYsubW, hYcard⟩
    have hvobj : f l ∈ hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects F e0 p i := by
      unfold f hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects
      simp only [Finset.mem_biUnion, Finset.mem_image]
      exact ⟨l, hpref, C \ l.toFinset, hYmem, rfl⟩
    have hun : List.toFinset l ∪ (C \ l.toFinset) = C := by
      rw [Finset.union_sdiff_of_subset hsubC]
    rw [hypergraph_minimal_pi_covers_le_of_tau_eq_succ_objects_of_cover, Finset.mem_filter]
    exact ⟨hvobj, hun⟩
  have hinj : Set.InjOn f
      (↑(hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C i) : Set (List V)) := by
    intro l1 hl1 l2 hl2 h
    exact congrArg Prod.fst h
  have himgsub :
      (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C i).image f ⊆
        hypergraph_minimal_pi_covers_le_of_tau_eq_succ_objects_of_cover F e0 p i C := by
    intro o ho
    rcases Finset.mem_image.mp ho with ⟨l, hl, rfl⟩
    exact hmem l hl
  calc
    p ^ i ≤ (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C i).card :=
      hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes_card_ge
        F e0 C p i ht hCcov he0 i le_rfl
    _ = ((hypergraph_minimal_pi_covers_le_of_tau_eq_succ_cover_prefixes F e0 C i).image f).card := by
      rw [Finset.card_image_of_injOn hinj]
    _ ≤ (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_objects_of_cover F e0 p i C).card :=
      Finset.card_le_card himgsub

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_total_objects_ge
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) (p i : ℕ)
    (he0 : e0 ∈ F) (ht : hypergraph_tau F = i + 1) :
    (minimal_pi_covers F p i).card * p ^ i ≤
      (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects F e0 p i).card := by
  let O : Finset V → Finset (List V × Finset V) :=
    fun C => hypergraph_minimal_pi_covers_le_of_tau_eq_succ_objects_of_cover F e0 p i C
  have hdisj : (↑(minimal_pi_covers F p i) : Set (Finset V)).PairwiseDisjoint O := by
    intro C1 hC1 C2 hC2 hne
    change Disjoint (O C1) (O C2)
    rw [Finset.disjoint_left]
    intro o ho1 ho2
    have h1 : List.toFinset o.1 ∪ o.2 = C1 := (Finset.mem_filter.mp ho1).2
    have h2 : List.toFinset o.1 ∪ o.2 = C2 := (Finset.mem_filter.mp ho2).2
    exact hne (h1.symm.trans h2)
  have hsub : (minimal_pi_covers F p i).biUnion O ⊆
      hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects F e0 p i := by
    intro o ho
    rw [Finset.mem_biUnion] at ho
    rcases ho with ⟨C, hC, hoC⟩
    exact (Finset.mem_filter.mp hoC).1
  have hcardUnion : ((minimal_pi_covers F p i).biUnion O).card =
      ∑ C ∈ minimal_pi_covers F p i, (O C).card := Finset.card_biUnion hdisj
  have hle : ((minimal_pi_covers F p i).biUnion O).card ≤
      (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects F e0 p i).card :=
    Finset.card_le_card hsub
  have hsumge : (minimal_pi_covers F p i).card * p ^ i ≤
      ∑ C ∈ minimal_pi_covers F p i, (O C).card := by
    have hlow : ∀ C ∈ minimal_pi_covers F p i, p ^ i ≤ (O C).card := by
      intro C hC
      exact hypergraph_minimal_pi_covers_le_of_tau_eq_succ_objects_of_cover_card_ge
        F e0 C p i he0 ht hC
    have hconst : (∑ C ∈ minimal_pi_covers F p i, p ^ i) =
        (minimal_pi_covers F p i).card * p ^ i := by
      simpa using Finset.sum_const_nat (s := minimal_pi_covers F p i) (m := p ^ i)
        (f := fun _ => p ^ i) (fun _ _ => rfl)
    rw [← hconst]
    exact Finset.sum_le_sum hlow
  rw [hcardUnion] at hle
  exact hsumge.trans hle

lemma hypergraph_minimal_pi_covers_le_of_tau_eq_succ_int_ineq
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (e0 : Finset V) (k p i : ℕ)
    (he0 : e0 ∈ F) (hunif : ∀ f ∈ F, f.card = k)
    (ht : hypergraph_tau F = i + 1) :
    (minimal_pi_covers F p i).card * p ^ i ≤ k ^ i * Nat.choose k p := by
  exact (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_total_objects_ge F e0 p i he0 ht).trans
    (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_valid_objects_card_le F e0 k p i he0 hunif)

/-- The number of minimal (p,i)-covers when tau(F) = i+1 is at most (k^i / p^i) * Nat.choose k p in R. -/
theorem hypergraph_minimal_pi_covers_le_of_tau_eq_succ
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (k p i : ℕ)
    (hk : p ≤ k) (hunif : ∀ f ∈ F, f.card = k)
    (htau : hypergraph_tau F = i + 1) :
    ((minimal_pi_covers F p i).card : ℝ) ≤ (k ^ i : ℝ) / (p ^ i : ℝ) * (Nat.choose k p : ℝ) := by
  obtain ⟨e0, he0, _⟩ :=
    hypergraph_minimal_pi_covers_le_of_tau_eq_succ_not_cover F i htau ∅ (by simp)
  by_cases hp : p = 0
  · subst p
    cases i with
    | zero =>
        have hcardle : (minimal_pi_covers F 0 0).card ≤ 1 := by
          have hsub : minimal_pi_covers F 0 0 ⊆ ({∅} : Finset (Finset V)) := by
            intro C hC
            rw [Finset.mem_singleton]
            have hcard : C.card = 0 + 0 :=
              ((hypergraph_minimal_pi_covers_le_of_tau_eq_succ_mem_minimal_pi_covers F 0 0 C).mp hC).2.1
            simpa using Finset.card_eq_zero.mp hcard
          calc
            (minimal_pi_covers F 0 0).card ≤ ({∅} : Finset (Finset V)).card :=
              Finset.card_le_card hsub
            _ = 1 := by simp
        have hleR : ((minimal_pi_covers F 0 0).card : ℝ) ≤ (1 : ℝ) := by
          exact_mod_cast hcardle
        have hrhs : ((k ^ 0 : ℝ) / ((0 : ℕ) ^ 0 : ℝ) * (Nat.choose k 0 : ℝ)) = 1 := by
          norm_num
        rw [hrhs]
        exact hleR
    | succ j =>
        have hempty : minimal_pi_covers F 0 (j + 1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro C hC
          have hCprop :=
            (hypergraph_minimal_pi_covers_le_of_tau_eq_succ_mem_minimal_pi_covers
              F 0 (j + 1) C).mp hC
          have hCcard : C.card = 0 + (j + 1) := hCprop.2.1
          have hmin := hCprop.2.2.2
          have hssub : (∅ : Finset V) ⊂ C := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.empty_subset C, ?_⟩
            intro hEq
            have : C.card = 0 := by rw [← hEq]; simp
            omega
          obtain ⟨g, hg, hlt⟩ := hmin ∅ hssub
          simp at hlt
        rw [hempty]
        simp
  · have hInt := hypergraph_minimal_pi_covers_le_of_tau_eq_succ_int_ineq
      F e0 k p i he0 hunif htau
    have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    have hIntR : ((minimal_pi_covers F p i).card : ℝ) * (p : ℝ) ^ i ≤
        (k : ℝ) ^ i * (Nat.choose k p : ℝ) := by
      exact_mod_cast hInt
    have hpos : (0 : ℝ) < (p : ℝ) ^ i := pow_pos (by exact_mod_cast hp_pos) i
    calc
      ((minimal_pi_covers F p i).card : ℝ) ≤
          ((k : ℝ) ^ i * (Nat.choose k p : ℝ)) / (p : ℝ) ^ i := by
        rw [le_div_iff₀ hpos]
        simpa [mul_comm] using hIntR
      _ = (k ^ i : ℝ) / (p ^ i : ℝ) * (Nat.choose k p : ℝ) := by
        ring
