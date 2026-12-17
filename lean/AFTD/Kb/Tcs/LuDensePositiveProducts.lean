import AFTD.Prelude

/-!
# lu_dense_positive_products

Topic: graphs   Node: 36d2a8c81a61

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing the leading coefficients of a product of split primes. Experiment 63812. See lu_split_prime_character_escape and the rough sieve in lu_rough_progression_bound.

A generating set A containing one in a finite abelian group G with |G|≤16|A| represents every element as a product of at most 2050 elements of A. For a shortest walk in A/A the translates of A at even positions are disjoint. Thus 32 differences suffice. For B=A^k set b=|BA|−|B|. Each translate by a letter or its inverse loses at most b points of B, so any translate loses at most 64b. Average the loss to obtain b≥|G|/2048 while |B|≤|G|/2, then use two products of the larger set.
-/

open scoped Pointwise

open Finset in
theorem lu_dense_positive_products {G : Type} [CommGroup G] [Finite G]
    (A : Finset G) (one : 1 ∈ A) (big : Nat.card G ≤ 16*A.card)
    (gen : Subgroup.closure (↑A : Set G) = ⊤) (g : G) :
    ∃ w : List G, w.length≤2050 ∧ (∀ t ∈ w, t ∈ A) ∧ w.prod=g := by
  classical
  let _ := Fintype.ofFinite G
  have grow (B : Finset G) (ne : B.Nonempty) (miss : B*A ≠ univ) :
      2*B.card+A.card ≤ 2*(B*A).card := by
    let C := univ.filter (fun p : Finset G × Finset G =>
      B ⊆ p.1 ∧ 1 ∈ p.2 ∧ p.1*p.2 ⊆ B*A ∧ p.1.card+p.2.card=B.card+A.card)
    have init : (B,A) ∈ C := mem_filter.mpr ⟨mem_univ _,Subset.rfl,one,Subset.rfl,rfl⟩
    obtain ⟨⟨S,T⟩,h,maxi⟩ := exists_max_image C (fun p => p.1.card) ⟨_,init⟩
    obtain ⟨bs,ht,st,c⟩ := (mem_filter.mp h).2
    change S.card + T.card = B.card + A.card at c
    have fixed (x : G) (hx : x ∈ S) : x • T ⊆ S := by
      have ok : mulDysonETransform x (S,T) ∈ C := by
        refine mem_filter.mpr ⟨mem_univ _,bs.trans subset_union_left,?_,
          (mulDysonETransform.subset x (S,T)).trans st,
          (mulDysonETransform.card x (S,T)).trans c⟩
        exact mem_inter.mpr ⟨ht,mem_smul_finset.mpr ⟨x,hx,by simp⟩⟩
      have e : S = S ∪ x • T := eq_of_subset_of_card_le subset_union_left
        (maxi _ ok)
      exact subset_union_right.trans e.symm.subset
    have inside : S ⊆ B*A := (subset_mul_left S ht).trans st
    have out : ∃ a ∈ A, ∃ x ∈ S, a*x ∉ S := by
      by_contra! allin
      have top : (⊤ : Subgroup G) ≤ MulAction.stabilizer G S := by
        rw [←gen,Subgroup.closure_le]
        intro a ha
        apply MulAction.mem_stabilizer_iff.mpr
        apply eq_of_subset_of_card_le _ (card_smul_finset a S).ge
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hz
        exact allin a ha x hx
      obtain ⟨b,hb⟩ := ne
      apply miss
      apply eq_univ_of_forall
      intro z
      apply inside
      have hzs : (z*b⁻¹) • S = S := MulAction.mem_stabilizer_iff.mp (top (Subgroup.mem_top _))
      rw [←hzs]
      exact mem_smul_finset.mpr ⟨b,bs hb,by simp⟩
    obtain ⟨a,ha,x,hx,fail⟩ := out
    have dis : Disjoint (a • ((x • T) ∩ B)) S := by
      apply disjoint_left.mpr
      intro z hz hs
      obtain ⟨u,hu,rfl⟩ := mem_smul_finset.mp hz
      obtain ⟨t,ht',rfl⟩ := mem_smul_finset.mp (mem_inter.mp hu).1
      have stab : t • S = S := by
        apply eq_of_subset_of_card_le _ (card_smul_finset t S).ge
        intro z hz
        obtain ⟨y,hy,rfl⟩ := mem_smul_finset.mp hz
        exact fixed y hy (mem_smul_finset.mpr ⟨t,ht',mul_comm y t⟩)
      apply fail
      have mem : t • (a*x) ∈ t • S := by
        rw [stab]
        change a*(x*t) ∈ S at hs
        change t*(a*x) ∈ S
        rwa [mul_comm,mul_assoc]
      obtain ⟨y,hy,eq⟩ := mem_smul_finset.mp mem
      exact (mul_left_cancel (show t*y=t*(a*x) from eq)) ▸ hy
    have sub : a • ((x • T) ∩ B) ∪ S ⊆ B*A := by
      refine union_subset ?_ inside
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_smul_finset.mp hz
      exact mem_mul.mpr ⟨y,(mem_inter.mp hy).2,a,ha,mul_comm y a⟩
    have d := card_le_card sub
    rw [card_union_of_disjoint dis, card_smul_finset] at d
    have e := card_union_add_card_inter (x • T) B
    rw [card_smul_finset] at e
    have u := card_le_card (union_subset (fixed x hx) (show B ⊆ S from bs))
    omega
  have words (i : ℕ) : ∃ B : Finset G, B.Nonempty ∧ (B=univ ∨ i*A.card+2≤2*B.card) ∧
      ∀ b ∈ B, ∃ w : List G, w.length≤ i ∧ (∀ t ∈ w, t ∈ A) ∧ w.prod=b := by
    induction i with
    | zero =>
      refine ⟨{1},singleton_nonempty _,Or.inr (by simp),?_⟩
      intro b hb
      exact ⟨[],by simp [mem_singleton.mp hb]⟩
    | succ i ih =>
      obtain ⟨B,ne,sz,rep⟩ := ih
      refine ⟨B*A,ne.mono (subset_mul_left B one),?_,?_⟩
      · by_cases h : B*A=univ
        · exact Or.inl h
        have s := sz.resolve_left (fun e => h (eq_univ_of_forall fun x =>
          subset_mul_left B one (by rw [e]; exact mem_univ x)))
        have inc := grow B ne h
        rw [Nat.succ_mul]
        exact Or.inr (by omega)
      · intro b hb
        obtain ⟨y,hy,a,ha,rfl⟩ := mem_mul.mp hb
        obtain ⟨w,len,letters,prod⟩ := rep y hy
        exact ⟨a::w,by simpa using len,by simp only [List.forall_mem_cons]; exact ⟨ha,letters⟩,by simp [prod,mul_comm]⟩
  obtain ⟨B,_,sz,rep⟩ := words 32
  have full : B=univ := by
    have c : B.card ≤ Nat.card G := by rw [Nat.card_eq_fintype_card]; exact card_le_univ B
    exact sz.resolve_right (by omega)
  obtain ⟨w,len,h,p⟩ := rep g (by rw [full]; exact mem_univ _)
  exact ⟨w,by omega,h,p⟩
