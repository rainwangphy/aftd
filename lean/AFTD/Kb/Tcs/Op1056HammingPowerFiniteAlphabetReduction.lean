import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056EdistEqHammingDist
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# op1056_hamming_power_finite_alphabet_reduction

Topic: combinatorics   Node: cdf403396aad

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; finite alphabet truncation for maximal codes.

Let I be information coordinates in two mixed Hamming products a and b, and suppose each product of the alphabet sizes on I is at most P. If every coordinate has the same alphabet size in a and b after truncation at P+1, then their powers at t-|I| are well-covered simultaneously.
-/

namespace WCPAlphabet
private theorem relabel {A B k : ℕ} (size : min A (k+1)=min B (k+1)) (f : Fin k → Fin A) :
    ∃ g : Fin k → Fin B, (∀ u v,g u=g v ↔ f u=f v) ∧
      ∀ b,∃ a,∀ u,b=g u ↔ a=f u := by
  classical
  by_cases eq : A=B
  · subst B; exact ⟨f,fun _ _ => Iff.rfl,fun b => ⟨b,fun _ => Iff.rfl⟩⟩
  have ha : k < A := by omega
  have hb : k < B := by omega
  let U := Finset.univ.image f
  have small : U.card ≤ k := by simpa [U] using (Finset.card_image_le (s:=(Finset.univ : Finset (Fin k))) (f:=f))
  let tag (u : Fin k) : U := ⟨f u,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let e := Fintype.equivFin U
  have cap : Fintype.card U ≤ B := by rw [Fintype.card_coe]; omega
  let g := fun u => Fin.castLE cap (e (tag u))
  have same (u v) : g u=g v ↔ f u=f v := by
    constructor
    · intro h
      have E : e (tag u)=e (tag v) := Fin.ext (congrArg (fun z : Fin B => z.val) h)
      exact congrArg Subtype.val (e.injective E)
    · intro h; have t : tag u=tag v := Subtype.ext h
      simp only [g,t]
  refine ⟨g,same,?_⟩
  intro b
  by_cases used : ∃ u,b=g u
  · obtain ⟨v,rfl⟩ := used; exact ⟨f v,same v⟩
  have miss : ∃ a : Fin A,a∉U := by
    by_contra! full
    have all : U=Finset.univ := Finset.eq_univ_of_forall full
    rw [all,Finset.card_univ,Fintype.card_fin] at small; omega
  obtain ⟨a,ha⟩ := miss
  refine ⟨a,fun u => ⟨fun h => False.elim (used ⟨u,h⟩),?_⟩⟩
  intro h; exfalso; apply ha; rw [h]; exact (tag u).property

private theorem transfer {n k r : ℕ} (a b : Fin n → ℕ)
    (h : ∀ i,min (a i) (k+1)=min (b i) (k+1))
    (C : Fin k → (i : Fin n) → Fin (a i))
    (sep : ∀ u v,u≠v → r < hammingDist (C u) (C v))
    (cover : ∀ x,∃ u,hammingDist x (C u) ≤ r) :
    ∃ D : Fin k → (i : Fin n) → Fin (b i),
      (∀ u v,u≠v → r < hammingDist (D u) (D v)) ∧
      ∀ x,∃ u,hammingDist x (D u) ≤ r := by
  classical
  choose F same sur using fun i => relabel (h i) (fun u => C u i)
  let D (u : Fin k) (i : Fin n) := F i u
  have dist (u v) : hammingDist (D u) (D v)=hammingDist (C u) (C v) := by
    unfold hammingDist; congr 1; ext i; simp [D,same]
  refine ⟨D,fun u v ne => (dist u v).symm ▸ sep u v ne,?_⟩
  intro x
  choose w hw using fun i => sur i (x i)
  obtain ⟨u,hu⟩ := cover w
  have eq : hammingDist x (D u)=hammingDist w (C u) := by
    unfold hammingDist; congr 1; ext i; simp [D,hw]
  exact ⟨u,eq.symm ▸ hu⟩
end WCPAlphabet

theorem op1056_maximal_code_size_alphabet_truncation (n k r : ℕ) (a b : Fin n → ℕ)
    (h : ∀ i,min (a i) (k+1)=min (b i) (k+1)) :
    (∃ C : Fin k → (i : Fin n) → Fin (a i),
      (∀ u v,u≠v → r < hammingDist (C u) (C v)) ∧ ∀ x,∃ u,hammingDist x (C u) ≤ r) ↔
    (∃ D : Fin k → (i : Fin n) → Fin (b i),
      (∀ u v,u≠v → r < hammingDist (D u) (D v)) ∧ ∀ x,∃ u,hammingDist x (D u) ≤ r) := by
  constructor
  · rintro ⟨C,hs,hc⟩; exact WCPAlphabet.transfer a b h C hs hc
  · rintro ⟨C,hs,hc⟩; exact WCPAlphabet.transfer b a (fun i => (h i).symm) C hs hc


theorem op1056_indexed_code_iff_maximal_size (t k r : ℕ) (a : Fin t → ℕ) :
    (∃ C : Fin k → (i : Fin t) → Fin (a i),
      (∀ u v,u≠v → r < hammingDist (C u) (C v)) ∧ ∀ x,∃ u,hammingDist x (C u) ≤ r) ↔
    ∃ S : Finset ((i : Fin t) → Fin (a i)), S.card=k ∧ Maximal (fun T : Finset _ =>
      (simple_graph_power (cartesian_product_complete_graphs a) r).IsIndepSet (T : Set _)) S := by
  classical
  let W := (i : Fin t) → Fin (a i)
  let G := simple_graph_power (cartesian_product_complete_graphs a) r
  have adj (u v : W) : G.Adj u v ↔ u≠v ∧ hammingDist u v ≤ r := by
    change (u≠v ∧ (cartesian_product_complete_graphs a).edist u v ≤ (r:ℕ∞)) ↔ _
    rw [op1056_edist_eq_hamming_dist,ENat.natCast_le_natCast]
  constructor
  · rintro ⟨C,sep,cover⟩
    have inj : Function.Injective C := by
      intro u v h; by_contra e; have := sep u v e; rw [h] at this; simp at this
    let S := Finset.univ.image C
    refine ⟨S,by simp [S,Finset.card_image_of_injective _ inj],?_,?_⟩
    · intro x hx y hy ne edge
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
      exact (not_lt_of_ge ((adj _ _).mp edge).2) (sep u v (fun e => ne (congrArg C e)))
    · intro T ht sub x hx
      by_contra miss
      obtain ⟨u,hu⟩ := cover x
      have mem : C u∈S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have ne : x≠C u := by intro e; exact miss (by simpa [e] using mem)
      exact ht hx (sub mem) ne ((adj _ _).mpr ⟨ne,hu⟩)
  · rintro ⟨S,size,max⟩
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa using size)).symm
    let C (u : Fin k) : W := (e u).val
    refine ⟨C,?_,?_⟩
    · intro u v ne; by_contra! le
      have diff : C u≠C v := fun h => ne (e.injective (Subtype.ext h))
      exact max.1 (e u).property (e v).property diff ((adj _ _).mpr ⟨diff,le⟩)
    · intro x; by_contra! far
      have sep (y : W) (hy : y∈S) : r < hammingDist x y := by
        obtain ⟨u,eq⟩ := e.surjective ⟨y,hy⟩
        simpa [C,eq] using far u
      have notmem : x∉S := by intro h; have := sep x h; simp at this
      have ind : G.IsIndepSet (↑(insert x S) : Set W) := by
        intro u hu v hv ne edge
        have h := ((adj _ _).mp edge).2
        by_cases ux : u=x
        · subst u
          have vm : v∈S := (Finset.mem_insert.mp hv).resolve_left (Ne.symm ne)
          exact (not_lt_of_ge h) (sep _ vm)
        have um : u∈S := (Finset.mem_insert.mp hu).resolve_left ux
        by_cases vx : v=x
        · subst v; rw [hammingDist_comm] at h; exact (not_lt_of_ge h) (sep _ um)
        exact max.1 um ((Finset.mem_insert.mp hv).resolve_left vx) ne edge
      exact notmem ((max.2 ind (Finset.subset_insert _ _)) (Finset.mem_insert_self _ _))

namespace WCPCap
private theorem size_bound {t k : ℕ} (a : Fin t → ℕ) (I : Finset (Fin t))
    (C : Fin k → (i : Fin t) → Fin (a i)) (sep : ∀ u v,u≠v → t-I.card < hammingDist (C u) (C v)) :
    k ≤ ∏ i∈I,a i := by
  classical
  let f (u : Fin k) (i : I) := C u i.val
  have inj : Function.Injective f := by
    intro u v h; by_contra ne
    have small : (Finset.univ.filter (fun i => C u i≠C v i)) ⊆ Iᶜ := by
      intro i hi; apply Finset.mem_compl.mpr; intro mem
      exact (Finset.mem_filter.mp hi).2 (congrFun h ⟨i,mem⟩)
    have H := Finset.card_le_card small
    rw [Finset.card_compl,Fintype.card_fin] at H
    exact (not_lt_of_ge H) (sep _ _ ne)
  have H := Fintype.card_le_of_injective _ inj
  simpa [Fintype.card_pi,Finset.prod_attach] using H
end WCPCap

theorem op1056_hamming_power_finite_alphabet_reduction {t : ℕ} (I : Finset (Fin t))
    (a b : Fin t → ℕ) (P : ℕ) (ha : ∏ i∈I,a i ≤ P) (hb : ∏ i∈I,b i ≤ P)
    (cap : ∀ i,min (a i) (P+1)=min (b i) (P+1)) :
    simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-I.card)) ↔
      simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs b) (t-I.card)) := by
  classical
  let good (c : Fin t → ℕ) (k : ℕ) := ∃ S : Finset ((i : Fin t) → Fin (c i)), S.card=k ∧
    Maximal (fun T : Finset _ => (simple_graph_power (cartesian_product_complete_graphs c) (t-I.card)).IsIndepSet (T : Set _)) S
  have send (c d : Fin t → ℕ) (hc : ∏ i∈I,c i ≤ P) (cap' : ∀ i,min (c i) (P+1)=min (d i) (P+1)) (k : ℕ)
      (w : good c k) : good d k := by
    obtain ⟨C,hs,hd⟩ := (op1056_indexed_code_iff_maximal_size _ _ _ _).mpr w
    have le := (WCPCap.size_bound c I C hs).trans hc
    have h (i : Fin t) : min (c i) (k+1)=min (d i) (k+1) := by have := cap' i; omega
    exact (op1056_indexed_code_iff_maximal_size _ _ _ _).mp
      ((op1056_maximal_code_size_alphabet_truncation t k (t-I.card) c d h).mp ⟨C,hs,hd⟩)
  have same (k) : good a k ↔ good b k :=
    ⟨send a b ha cap k,send b a hb (fun i => (cap i).symm) k⟩
  have wc (c : Fin t → ℕ) : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs c) (t-I.card))
      ↔ ∀ k l,good c k → good c l → k=l := by
    constructor
    · rintro w k l ⟨U,rfl,hu⟩ ⟨V,rfl,hv⟩; exact w U V hu hv
    · intro w U V hu hv; exact w _ _ ⟨U,rfl,hu⟩ ⟨V,rfl,hv⟩
  simp only [wc,same]
