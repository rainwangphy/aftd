import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TerminalPermutationSlotCard

/-!
# fixed_core_recognized_seed_extension_law

Topic: graphs   Node: cb6eb64ba7b1

Provenance: helper lemma. Conditional extraction from arXiv:2612.02091v1, Corollary 4.6, for the identifiable-terminal-seed route to Conjecture 4.4.

If the full subtree record laws of two leaf placements on the same core agree, suppose a common hull-size and attached-mass tag identifies a single s-terminal subset in each placement. The two recognized subsets can occupy different positions. After adjoining any k further distinct terminals, the entire histogram of hull sizes and attached masses is identical, with one count per k-subset of the remaining terminals.
-/

open Finset

namespace RecognizedSeed

noncomputable def seen {q : ℕ} (p : Equiv.Perm (Fin q)) (k : ℕ) : Finset (Fin q) :=
    ((univ : Finset (Fin q)).filter (fun i => i.val < k)).map p.toEmbedding

private theorem prefix_card {q k : ℕ} (p : Equiv.Perm (Fin q)) (hk : k ≤ q) :
    (seen p k).card = k := by
  classical
  rw [seen,card_map]
  let e : Fin k ↪ Fin q := Fin.castLEEmb hk
  have h : univ.filter (fun i : Fin q => i.val < k) = univ.map e := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_map]
    exact ⟨fun hx => ⟨⟨x.val,hx⟩,Fin.ext rfl⟩,
      fun ⟨z,hz⟩ => hz ▸ z.isLt⟩
  rw [h,card_map,card_univ,Fintype.card_fin]

private theorem prefix_mono {q : ℕ} (p : Equiv.Perm (Fin q)) : Monotone (seen p) := by
  intro k l h
  apply Finset.map_subset_map.mpr
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 h⟩

private theorem prefix_comp {q : ℕ} (p e : Equiv.Perm (Fin q)) (k : ℕ) :
    seen (p.trans e) k = (seen p k).map e.toEmbedding := by
  simp only [seen,map_map]; rfl

private def post {I : Type*} (e : Equiv.Perm I) : Equiv.Perm (Equiv.Perm I) where
  toFun p := p.trans e
  invFun p := p.trans e.symm
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

private def part {q : ℕ} (S T : Finset (Fin q)) (x : Fin q) : ℕ :=
    if x ∈ S then 0 else if x ∈ T then 1 else 2

private theorem part_counts {q : ℕ} (S T : Finset (Fin q)) (hST : S⊆T) (n : ℕ) :
    (univ.filter fun x => part S T x=n).card =
      if n=0 then S.card else if n=1 then T.card-S.card else if n=2 then q-T.card else 0 := by
  classical
  have h0 : univ.filter (fun x => part S T x=0) = S := by ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; by_cases a:x∈S <;> by_cases b:x∈T <;> simp [part,a,b]
  have h1 : univ.filter (fun x => part S T x=1) = T \ S := by ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; by_cases a:x∈S <;> by_cases b:x∈T <;> simp [part,a,b]
  have h2 : univ.filter (fun x => part S T x=2) = univ \ T := by
    ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; by_cases a:x∈S
    · simp [part,a,hST a]
    · by_cases b:x∈T <;> simp [part,a,b]
  rcases n with _|n
  · simp [h0]
  rcases n with _|n
  · simp [h1,card_sdiff_of_subset hST]
  rcases n with _|n
  · simp [h2,card_sdiff_of_subset (subset_univ T)]
  · have hn : univ.filter (fun x => part S T x=n+3) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x _
      unfold part
      split <;> (try split) <;> omega
    simp [hn]

private theorem match_sets {q : ℕ} {A B C D : Finset (Fin q)} (ha : A⊆C) (hb : B⊆D)
    (hs : A.card=B.card) (ht : C.card=D.card) :
    ∃ e : Equiv.Perm (Fin q), A.map e.toEmbedding=B ∧ C.map e.toEmbedding=D := by
  classical
  obtain ⟨e,he⟩ := terminal_flag_histogram_relabel (part A C) (part B D) (fun n => by
    rw [part_counts A C ha,part_counts B D hb,hs,ht])
  have hfirst (x) : e x ∈ B ↔ x ∈ A := by
    have h := he x
    by_cases h1 : x∈A <;> by_cases h2 : e x ∈B <;> by_cases h3 : x∈C <;>
      by_cases h4 : e x∈D <;> simp_all [part]
  have hsecond (x) : e x ∈ D ↔ x ∈ C := by
    have h := he x
    by_cases h1 : x∈A <;> by_cases h2 : e x∈B <;> by_cases h3 : x∈C <;>
      by_cases h4 : e x∈D <;> simp_all [part,Finset.subset_iff]
  refine ⟨e,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using (hfirst x).symm
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using (hsecond x).symm

noncomputable def fiber {q : ℕ} (s k : ℕ) (A C : Finset (Fin q)) : ℕ :=
    (univ.filter fun p : Equiv.Perm (Fin q) => seen p s=A ∧ seen p (s+k)=C).card

private theorem fiber_uniform {q s k : ℕ} {A B C D : Finset (Fin q)}
    (ha : A⊆C) (hb : B⊆D) (hs : A.card=B.card) (ht : C.card=D.card) :
    fiber s k A C=fiber s k B D := by
  classical
  obtain ⟨e,he,hf⟩ := match_sets ha hb hs ht
  apply terminal_filter_card_relabel _ _ _ _ (post e)
  intro p
  change (seen (p.trans e) s=B ∧ seen (p.trans e) (s+k)=D) ↔ _
  rw [prefix_comp,prefix_comp,← he,← hf]
  simp

private theorem projected_card {q s k : ℕ} {O : Finset (Fin q) → ℕ × ℕ}
    (A : Finset (Fin q)) (ha : A.card=s) (hk : s+k≤q) (u : ℕ × ℕ) :
    (univ.filter (fun p : Equiv.Perm (Fin q) => seen p s=A ∧ O (seen p (s+k))=u)).card =
      (((univ\A).powersetCard k).filter fun R => O (A ∪ R)=u).card *
        fiber s k (seen (Equiv.refl (Fin q)) s) (seen (Equiv.refl (Fin q)) (s+k)) := by
  classical
  let P := (univ : Finset (Equiv.Perm (Fin q))).filter (fun p => seen p s=A)
  let S := ((univ\A).powersetCard k).filter (fun R => O (A ∪ R)=u)
  let f := fun p : Equiv.Perm (Fin q) => seen p (s+k) \ A
  have hc (p : Equiv.Perm (Fin q)) (hp : p∈P) : A⊆seen p (s+k) := by
    rw [← (mem_filter.mp hp).2]
    exact prefix_mono p (by omega)
  have hall (p) (hp : p∈P) : f p ∈ (univ\A).powersetCard k := by
    apply mem_powersetCard.mpr
    refine ⟨sdiff_subset_sdiff (subset_univ _) (le_refl _),?_⟩
    change (seen p (s+k) \ A).card = k
    rw [card_sdiff_of_subset (hc p hp),prefix_card _ hk,ha]
    omega
  have hu (p) (hp : p∈P) : A ∪ f p = seen p (s+k) := union_sdiff_of_subset (hc p hp)
  have he : P.filter (fun p => f p ∈ S) = univ.filter (fun p => seen p s=A ∧ O (seen p (s+k))=u) := by
    ext p
    by_cases h : p ∈ P
    · have hp := (mem_filter.mp h).2
      simp only [mem_filter,h,S,mem_univ,hp,hall p h,hu p h,true_and]
    · have hp : seen p s ≠ A := by simpa [P] using h
      simp [h,hp]
  have hf (R) (hR : R∈S) :
      (P.filter (fun p => f p=R)).card =
        fiber s k (seen (Equiv.refl (Fin q)) s) (seen (Equiv.refl (Fin q)) (s+k)) := by
    have hsub := (mem_powersetCard.mp (mem_filter.mp hR).1).1
    have hcard := (mem_powersetCard.mp (mem_filter.mp hR).1).2
    have hd : Disjoint A R := Finset.disjoint_left.mpr (fun x hx hr => (mem_sdiff.mp (hsub hr)).2 hx)
    have he' : P.filter (fun p => f p=R) = univ.filter (fun p => seen p s=A ∧ seen p (s+k)=A ∪ R) := by
      ext p
      by_cases h : p∈P
      · have hp := (mem_filter.mp h).2
        simp only [mem_filter,h,mem_univ,true_and,hp]
        constructor
        · intro hh; rw [← hu p h,hh]
        · intro hh; change seen p (s+k) \ A = R; rw [hh,union_sdiff_cancel_left hd]
      · have hp : seen p s ≠ A := by simpa [P] using h
        simp [h,hp]
    rw [he']
    apply fiber_uniform subset_union_left (prefix_mono _ (by omega))
    · rw [ha,prefix_card _ (by omega)]
    · rw [card_union_of_disjoint hd,ha,hcard,prefix_card _ hk]
  rw [←he,←sum_card_fiberwise_eq_card_filter P S f,sum_congr rfl hf,sum_const]
  simp [S,smul_eq_mul]

end RecognizedSeed

namespace RecognizedSeed

noncomputable def obs {v m q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (S : Finset (Fin q)) : ℕ × ℕ :=
  let H := tree_metric_hull G (S.image t)
  (H.card,(univ.filter fun i => a i ∈ H).card)

private theorem obs_prefix {v m q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (p : Equiv.Perm (Fin q)) (k : ℕ) :
    obs G t a (seen p k) =
    ((coreDrawHull G (fun i => t (p i)) k).card,terminalHullMass G a (fun i => t (p i)) k) := by
  classical
  have h : (seen p k).image t = coreDrawPrefix (fun i => t (p i)) k := by
    ext x
    simp only [mem_image,seen,mem_map,mem_filter,mem_univ,true_and,
      coreDrawPrefix_mem,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩; exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact ⟨_,⟨i,hi,rfl⟩,rfl⟩
  simp only [obs,terminalHullMass,coreDrawHull,h]
  congr 1

theorem flag_coupling {v m q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (a b : Fin m → Fin v)
    (hf : ∀ f, fixed_core_terminal_flag_count G t a f=fixed_core_terminal_flag_count G t b f) :
    ∃ e : Equiv.Perm (Equiv.Perm (Fin q)), ∀ p j, 1≤j → j≤q →
      obs G t b (seen (e p) j)=obs G t a (seen p j) := by
  classical
  let word (c : Fin m → Fin v) (p : Equiv.Perm (Fin q)) (i : Fin q) := obs G t c (seen p (i.val+1))
  have hcount (c : Fin m → Fin v) (w : Fin q → ℕ × ℕ) :
      (univ.filter fun p => word c p=w).card =
        fixed_core_terminal_flag_count G t c
          (fun n => if h : 1≤n ∧ n≤q then w ⟨n-1,by omega⟩ else (0,0)) := by
    rw [terminal_flag_count_hull_description]
    congr 1
    ext p
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h j hj hq
      rw [← obs_prefix, dif_pos ⟨hj,hq⟩]
      have hh := congrFun h ⟨j-1,by omega⟩
      simpa only [word,show j-1+1=j by omega] using hh
    · intro h
      funext i
      have hh := h (i.val+1) (by omega) (by omega)
      rw [←obs_prefix,dif_pos ⟨by omega,by omega⟩] at hh
      exact hh
  obtain ⟨e,he⟩ := terminal_flag_histogram_relabel (word a) (word b)
    (fun w => (hcount a w).trans ((hf _).trans (hcount b w).symm))
  refine ⟨e,?_⟩
  intro p j hj hq
  have hh := congrFun (he p) ⟨j-1,by omega⟩
  simpa only [word,show j-1+1=j by omega] using hh

end RecognizedSeed

open Finset RecognizedSeed in
theorem fixed_core_recognized_seed_extension_law {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x, G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z, ∃ i,a i=t z) (hb : ∀ z, ∃ i,b i=t z)
    (hlaw : ∀ w, fixed_core_record_count G a w=fixed_core_record_count G b w)
    (A B : Finset (Fin q)) (s : ℕ) (hs : 0<s) (hA : A.card=s) (hB : B.card=s)
    (tag : ℕ × ℕ)
    (recA : ∀ S : Finset (Fin q), S.card=s → (obs G t a S=tag ↔ S=A))
    (recB : ∀ S : Finset (Fin q), S.card=s → (obs G t b S=tag ↔ S=B)) :
    ∀ k u, (((univ\A).powersetCard k).filter fun R => obs G t a (A ∪ R)=u).card =
      (((univ\B).powersetCard k).filter fun R => obs G t b (B ∪ R)=u).card := by
  classical
  obtain ⟨E,hE⟩ := flag_coupling G t a b (fixed_core_terminal_mass_flag_law hv G ht t henum a b ha hb hlaw)
  intro k u
  by_cases hk : s+k ≤ q
  · have hp (p : Equiv.Perm (Fin q)) : seen (E p) s=B ↔ seen p s=A := by
      rw [←recA _ (prefix_card _ (by omega)),←recB _ (prefix_card _ (by omega)),hE p s hs (by omega)]
    have h := terminal_filter_card_relabel
      (fun p => seen p s=A ∧ obs G t a (seen p (s+k))=u)
      (fun p => seen p s=B ∧ obs G t b (seen p (s+k))=u) (fun p => inferInstanceAs (Decidable (seen p s=A ∧ obs G t a (seen p (s+k))=u)))
      (fun p => inferInstanceAs (Decidable (seen p s=B ∧ obs G t b (seen p (s+k))=u))) E
      (fun p => by rw [hp p,hE p (s+k) (by omega) hk])
    have hmul := (projected_card (O := obs G t a) A hA hk u).symm.trans
      (h.trans (projected_card (O := obs G t b) B hB hk u))
    have pos : 0 < fiber s k (seen (Equiv.refl (Fin q)) s) (seen (Equiv.refl (Fin q)) (s+k)) :=
      card_pos.mpr ⟨Equiv.refl (Fin q),mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
    exact Nat.eq_of_mul_eq_mul_right pos hmul
  · have he (S : Finset (Fin q)) (hS : S.card=s) : (univ\S).powersetCard k=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T hT
      have h := mem_powersetCard.mp hT
      have hh := card_le_card h.1
      rw [h.2,card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin,hS] at hh
      have hh' := card_le_univ S
      simp only [Fintype.card_fin,hS] at hh'
      omega
    simp [he A hA,he B hB]
