import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLayerCriterion

/-!
# ef1_four_secretive_no_selector

Topic: fair_division   Node: f7e76e808db5

Provenance: helper lemma. For OP-4560 and the label route to ef1_arbitrary_valuations_four_agents. Compare the predecessor labels in Lemmas 2–5 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf and the secretive setting in https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf.

The following property holds for m items exactly when m is at least four. For every rule selecting a reported slot from three votes on four slots, there exist three real set valuations and a fixed partition into four slots such that some reservation prevents assigning the observers to distinct other slots with EF1 against all four. Each observer has a unique favorite slot after deleting any one item. Applying the rule to these three favorites as the deleted item ranges over all items produces all four labels. For m at least five the partition has sizes differing by at most one. This is a local obstruction at a fixed partition.
-/

namespace EfReserve
open EfBalanced

def Top {m : ℕ} (v : Values m) (B : Slots m) (g : Fin m) (w : Fin 3 → Fin 4) : Prop :=
  ∀ i p, p ≠ w i → v i ((B p).erase g) < v i ((B (w i)).erase g)

def vote (a b : Fin 4) (i : Fin 3) := if i = 0 then a else b

end EfReserve

namespace EfReserve
open EfBalanced

lemma reorder {m : ℕ} (v : Values m) (B : Slots m) (hs : Split B)
    (he : 5 ≤ m → ∀ p q, (B p).card ≤ (B q).card+1) (hn : ¬Ready v B) (σ : Equiv.Perm (Fin 4)) :
    ∃ C : Slots m, Split C ∧ (5 ≤ m → ∀ p q, (C p).card ≤ (C q).card+1) ∧ ¬Ready v C ∧
      ∀ (g : Fin m) (w : Fin 3 → Fin 4), Top v B g w → Top v C g (σ ∘ w) := by
  let C : Slots m := B ∘ σ.symm
  have slot (p : Fin 4) : C (σ p) = B p := congrArg B (σ.symm_apply_apply p)
  refine ⟨C,?_,?_,?_,?_⟩
  · intro g
    obtain ⟨p,hp,huniq⟩ := hs g
    refine ⟨σ p,by change g ∈ C (σ p); rw [slot]; exact hp,fun q hq => ?_⟩
    exact σ.symm_apply_eq.mp (huniq (σ.symm q) hq)
  · exact fun hm p q => he hm (σ.symm p) (σ.symm q)
  · intro hc
    apply hn
    intro s
    obtain ⟨a,ha,hs',hacc⟩ := hc (σ s)
    refine ⟨σ.symm ∘ a,σ.symm.injective.comp ha,?_,?_⟩
    · exact fun i e => hs' i (σ.symm_apply_eq.mp e)
    · intro i p
      have h := hacc i (σ p)
      rw [slot] at h
      exact h
  · intro g w ht i p hne
    change v i ((C p).erase g) < v i ((C (σ (w i))).erase g)
    rw [slot]
    exact ht i (σ.symm p) (fun e => hne (σ.symm_apply_eq.mp e))

lemma perm4 (u v s t : Fin 4)
    (h : u ≠ v ∧ u ≠ s ∧ u ≠ t ∧ v ≠ s ∧ v ≠ t ∧ s ≠ t) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = u ∧ σ 1 = v ∧ σ 2 = s ∧ σ 3 = t := by
  obtain ⟨huv,hus,hut,hvs,hvt,hst⟩ := h
  let f : Fin 4 → Fin 4 := ![u,v,s,t]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,huv,hus,hut,hvs,hvt,hst,huv.symm,hus.symm,hut.symm,hvs.symm,hvt.symm,hst.symm]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),rfl,rfl,rfl,rfl⟩

end EfReserve

namespace EfReserve
open EfBalanced

def table : Fin 6 → Fin 4 → Fin 3 → Fin 4 :=
  ![![vote 2 0,vote 2 1,vote 2 2,vote 2 3],![vote 0 2,vote 1 2,vote 2 2,vote 3 2],
    ![vote 3 3,vote 3 2,vote 1 3,vote 0 3],![vote 3 3,vote 0 2,vote 1 3,vote 0 3],
    ![vote 3 3,vote 1 2,vote 1 3,vote 0 3],![vote 0 2,vote 3 2,vote 1 3,vote 0 3]]

def four (b : Fin 6) : Slots 4 :=
  if b < 2 then ![{0},{1},{2},{3}] else ![{2},{3},∅,{0,1}]

def grade (b : Fin 6) (i : Fin 3) (A : Finset (Fin 4)) : ℕ :=
  if b < 2 then
    if A = ∅ then 2 else if ((i = 0) ↔ (b = 0)) ∧ A = {2} then 3 else if A = {0} then 1 else 0
  else if i ≠ 0 then
    if A = {0,1} then 4 else if A = ∅ then 3
    else if A = {0} then 2 else if A = {1} then (if b = 5 then 1 else 5) else 0
  else if A = {1} then (if b = 5 then 4 else 6)
  else if A = {0} then (if b = 2 ∨ b = 5 then 6 else 4)
  else if A = {2} then (if b = 4 then 3 else 5)
  else if A = {3} then (if b = 4 then 5 else 3)
  else if A = {0,1} then 2 else 0

noncomputable def value (b : Fin 6) : Values 4 := fun i A => grade b i A

lemma four_split (b : Fin 6) : Split (four b) := by
  have h : ∀ (b : Fin 6) (g : Fin 4), ∃ i, g ∈ four b i ∧
      ∀ j, g ∈ four b j → j = i := by decide +kernel
  intro g
  obtain ⟨i,hi,hu⟩ := h b g
  exact ⟨i,hi,hu⟩

set_option maxHeartbeats 800000 in
lemma four_top (b : Fin 6) (g : Fin 4) : Top (value b) (four b) g (table b g) := by
  intro i p hne
  unfold value
  exact_mod_cast (show ∀ (b : Fin 6) (g : Fin 4) (i : Fin 3) (p : Fin 4),
    p ≠ table b g i → grade b i ((four b p).erase g) <
      grade b i ((four b (table b g i)).erase g) from by decide +kernel) b g i p hne

set_option maxHeartbeats 800000 in
lemma four_bad (b : Fin 6) : ¬Ready (value b) (four b) := by
  intro h
  obtain ⟨a,ha,hne,hacc⟩ := h 2
  let target (b : Fin 6) : Fin 4 := if b < 2 then 2 else 3
  have test : ∀ (b : Fin 6) (i : Fin 3) (p : Fin 4), p ≠ 2 →
      ¬ ((b = 0 → i ≠ 0) ∧ (b ≠ 0 → i ≠ 0 → p = 3)) →
      grade b i (four b p) < grade b i (four b (target b)) ∧
      ∀ g : Fin 4, grade b i ((four b p).erase g) < grade b i ((four b (target b)).erase g) := by
    unfold target
    decide +kernel
  have H (i : Fin 3) : (b = 0 → i ≠ 0) ∧ (b ≠ 0 → i ≠ 0 → a i = 3) := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := test b i _ (hne i) hn
    rcases hacc i (target b) with he|⟨g,_,he⟩
    · exact h₁.not_ge (by unfold value at he; exact_mod_cast he)
    exact (h₂ g).not_ge (by unfold value at he; exact_mod_cast he)
  by_cases hb : b = 0
  · exact (H 0).1 hb rfl
  exact (by decide : (1 : Fin 3) ≠ 2)
    (ha (((H 1).2 hb (by decide)).trans ((H 2).2 hb (by decide)).symm))

lemma strict_four (b : Fin 6) :
    ∃ t : Fin 3 → Fin 4, ∀ i p, p ≠ t i → value b i (four b p) < value b i (four b (t i)) := by
  have h : ∀ (b : Fin 6) (i : Fin 3), ∃ q : Fin 4,
      ∀ p, p ≠ q → grade b i (four b p) < grade b i (four b q) := by decide +kernel
  choose t ht using h b
  refine ⟨t,fun i p hp => ?_⟩
  unfold value
  exact_mod_cast ht i p hp
end EfReserve

namespace EfReserve

set_option maxHeartbeats 1000000 in
lemma unavoidable4 (L : (Fin 3 → Fin 4) → Fin 4) (hL : ∀ w, ∃ i, L w = w i) :
    ∃ (b : Fin 6) (σ : Equiv.Perm (Fin 4)), Function.Surjective fun g => L (σ ∘ table b g) := by
  by_contra hn
  let f (a b : Fin 4) := L (vote a b)
  have pick (a b) : f a b = a ∨ f a b = b := by
    obtain ⟨i,hi⟩ := hL (vote a b)
    unfold f
    rw [hi,vote]
    split <;> simp
  have diag (a) : f a a = a := (pick a a).elim id id
  have shift (σ : Equiv.Perm (Fin 4)) (a b) : L (σ ∘ vote a b) = f (σ a) (σ b) := by
    apply congrArg L
    funext i
    simp only [Function.comp_apply,vote]
    split <;> rfl
  have cover (a b e p : Fin 4)
      (hd : a ≠ b ∧ a ≠ e ∧ a ≠ p ∧ b ≠ e ∧ b ≠ p ∧ e ≠ p)
      (t : Fin 4) : t = a ∨ t = b ∨ t = e ∨ t = p := by
    obtain ⟨σ,h0,h1,h2,h3⟩ := perm4 a b e p hd
    obtain ⟨i,rfl⟩ := σ.surjective t
    fin_cases i <;> simp [h0,h1,h2,h3]
  have block (k : Fin 6) (σ : Equiv.Perm (Fin 4)) (a b e p : Fin 4)
      (hd : a ≠ b ∧ a ≠ e ∧ a ≠ p ∧ b ≠ e ∧ b ≠ p ∧ e ≠ p)
      (h : L (σ ∘ table k 0) = a ∧ L (σ ∘ table k 1) = b ∧
           L (σ ∘ table k 2) = e ∧ L (σ ∘ table k 3) = p) : False := by
    apply hn
    refine ⟨k,σ,fun t => ?_⟩
    rcases cover a b e p hd t with ht|ht|ht|ht
    · exact ⟨0,h.1.trans ht.symm⟩
    · exact ⟨1,h.2.1.trans ht.symm⟩
    · exact ⟨2,h.2.2.1.trans ht.symm⟩
    exact ⟨3,h.2.2.2.trans ht.symm⟩

  -- Write e → a when e ≠ a and the singleton vote a wins against two copies of e.
  -- Row zero forces a source for every a.
  have incoming (e : Fin 4) : ∃ a, a ≠ e ∧ f e a = e := by
    by_contra! h
    have other (x) (hx : x ≠ e) : f e x = x := (pick e x).resolve_left (h x hx)
    obtain ⟨a,b,p,hab,hae,hap,hbe,hbp,hep⟩ :=
      (show ∀ e : Fin 4, ∃ a b p, a ≠ b ∧ a ≠ e ∧ a ≠ p ∧ b ≠ e ∧ b ≠ p ∧ e ≠ p
        from by decide +kernel) e
    have hd : a ≠ b ∧ a ≠ e ∧ a ≠ p ∧ b ≠ e ∧ b ≠ p ∧ e ≠ p :=
      ⟨hab,hae,hap,hbe,hbp,hep⟩
    obtain ⟨σ,h0,h1,h2,h3⟩ := perm4 a b e p hd
    exact block 0 σ a b e p hd
      (by simp [table,shift,h0,h1,h2,h3,diag,other a hae,other b hbe,other p hep.symm])

  -- Two outgoing edges from p would force the same three outcomes from e
  -- by rows two through four. Row one rules that out.
  have unique (p a b : Fin 4) (hpa : p ≠ a) (hpb : p ≠ b)
      (ha : f a p = a) (hb : f b p = b) : a = b := by
    by_contra hab
    obtain ⟨e,hae,hbe,hep⟩ :=
      (show ∀ a b p : Fin 4, ∃ e, a ≠ e ∧ b ≠ e ∧ e ≠ p from by decide +kernel) a b p
    have hd : a ≠ b ∧ a ≠ e ∧ a ≠ p ∧ b ≠ e ∧ b ≠ p ∧ e ≠ p :=
      ⟨hab,hae,hpa.symm,hbe,hpb.symm,hep⟩
    obtain ⟨σ,h0,h1,h2,h3⟩ := perm4 a b e p hd
    have hd' : p ≠ e ∧ p ≠ b ∧ p ≠ a ∧ e ≠ b ∧ e ≠ a ∧ b ≠ a :=
      ⟨hep.symm,hpb,hpa,hbe.symm,hae.symm,Ne.symm hab⟩
    by_cases hpe : f p e = e
    · exact block 2 σ p e b a hd' (by simp [table,shift,h0,h1,h2,h3,diag,ha,hb,hpe])
    by_cases heA : f a e = e
    · exact block 3 σ p e b a hd' (by simp [table,shift,h0,h1,h2,h3,diag,ha,hb,heA])
    by_cases heB : f b e = e
    · exact block 4 σ p e b a hd' (by simp [table,shift,h0,h1,h2,h3,diag,ha,hb,heB])
    exact block 1 σ a b e p hd (by
      simp [table,shift,h0,h1,h2,h3,diag,(pick a e).resolve_right heA,
        (pick b e).resolve_right heB,(pick p e).resolve_right hpe])

  -- Row five rules out disjoint edges e → a and p → b.
  have intersect (a b e p : Fin 4)
      (hd : a ≠ b ∧ a ≠ e ∧ a ≠ p ∧ b ≠ e ∧ b ≠ p ∧ e ≠ p)
      (ha : f a e = a) (hb : f b p = b) : False := by
    obtain ⟨σ,h0,h1,h2,h3⟩ := perm4 a b e p hd
    obtain ⟨hab,hae,hap,hbe,hbp,hep⟩ := hd
    have he : f p e = e := (pick p e).resolve_left fun h =>
      hap (unique e a p hae.symm hep ha h)
    have hp : f a p = p := (pick a p).resolve_left fun h =>
      hab (unique p a b hap.symm hbp.symm h hb)
    exact block 5 σ a e b p ⟨hae,hab,hap,hbe.symm,hep,hbp⟩
      (by simp [table,shift,h0,h1,h2,h3,ha,hb,he,hp])

  -- Fix e → a. Both remaining targets must have source a.
  obtain ⟨e,hea,ha⟩ := incoming 0
  obtain ⟨b,p,hab,hap,hbe,hbp,hep⟩ :=
    (show ∀ a e : Fin 4, a ≠ e → ∃ b p, a ≠ b ∧ a ≠ p ∧ b ≠ e ∧ b ≠ p ∧ e ≠ p
      from by decide +kernel) 0 e hea.symm
  have hd : 0 ≠ b ∧ 0 ≠ e ∧ 0 ≠ p ∧ b ≠ e ∧ b ≠ p ∧ e ≠ p :=
    ⟨hab,hea.symm,hap,hbe,hbp,hep⟩
  obtain ⟨s,hs,hb⟩ := incoming b
  have hs0 : s = 0 := by
    rcases cover 0 b e p hd s with h|h|h|h
    · exact h
    · exact (hs h).elim
    · subst s; exact (hab (unique e 0 b hea hbe.symm ha hb)).elim
    subst s
    exact (intersect 0 b e p hd ha hb).elim
  subst s
  obtain ⟨t,ht,hp⟩ := incoming p
  rcases cover 0 b e p hd t with h|h|h|h
  · subst t; exact hbp (unique 0 b p hab hap hb hp)
  · subst t; exact intersect 0 p e b ⟨hap,hea.symm,hab,hep.symm,hbp.symm,hbe.symm⟩ ha hp
  · subst t; exact hap (unique e 0 p hea hep ha hp)
  exact ht h

end EfReserve

namespace EfReserve
open EfBalanced Finset

lemma pack {m : ℕ} (d : Fin 4 → ℕ) (hd : ∑ i, d i = m) :
    ∃ B : Slots m, Split B ∧ ∀ i, (B i).card = d i := by
  let e : (Σ i, Fin (d i)) ≃ Fin m :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hd])
  let f (i : Fin 4) (j : Fin (d i)) := e ⟨i,j⟩
  refine ⟨fun i => univ.image (f i),?_,?_⟩
  · intro g
    obtain ⟨⟨i,j⟩,h⟩ := e.surjective g
    refine ⟨i,mem_image.mpr ⟨j,mem_univ _,h⟩,fun k hk => ?_⟩
    obtain ⟨l,_,he⟩ := mem_image.mp hk
    exact congrArg Sigma.fst (e.injective (he.trans h.symm))
  intro i
  have hi : Function.Injective (f i) := fun _ _ h => eq_of_heq (Sigma.mk.inj (e.injective h)).2
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]

lemma include_slots {m : ℕ} (A : Slots 4) (ha : Split A) (B : Slots m) (hb : Split B)
    (hle : ∀ p, (A p).card ≤ (B p).card) :
    ∃ e : Fin 4 ↪ Fin m, ∀ p x, e x ∈ B p ↔ x ∈ A p := by
  have hs (x) : ∃ p, x ∈ A p := (ha x).exists
  choose s hs using hs
  have he (p : Fin 4) : Nonempty (↥(A p) ↪ ↥(B p)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_coe]; exact hle p)
  let j (p) := (he p).some
  let g (x : Fin 4) := (j (s x) ⟨x,hs x⟩).val
  have hg (x) : g x ∈ B (s x) := (j (s x) ⟨x,hs x⟩).property
  have aux (p x) (hx : x ∈ A p) : g x = (j p ⟨x,hx⟩).val := by
    have : p = s x := (ha x).unique hx (hs x)
    subst p
    rfl
  have hi : Function.Injective g := by
    intro x y h
    have heq : s y = s x := (hb (g y)).unique (hg y) (h ▸ hg x)
    have hy : y ∈ A (s x) := heq ▸ hs y
    rw [aux _ x (hs x),aux _ y hy] at h
    exact congrArg Subtype.val ((j (s x)).injective (Subtype.ext h))
  refine ⟨⟨g,hi⟩,fun p x => ?_⟩
  change g x ∈ B p ↔ _
  constructor
  · intro h
    exact (hb (g x)).unique (hg x) h ▸ hs x
  intro h
  rw [aux p x h]
  exact (j p ⟨x,h⟩).property

lemma pad {m : ℕ} (hm : 4 ≤ m) (b : Fin 6) :
    ∃ (B : Slots m) (e : Fin 4 ↪ Fin m), Split B ∧
      (5 ≤ m → ∀ p q, (B p).card ≤ (B q).card+1) ∧ (∀ p x, e x ∈ B p ↔ x ∈ four b p) := by
  by_cases h4 : m = 4
  · subst m
    exact ⟨four b,Function.Embedding.refl _,four_split b,by omega,fun _ _ => Iff.rfl⟩
  let d : Fin 4 → ℕ := ![(m+2)/4,(m+1)/4,m/4,(m+3)/4]
  have hsum : ∑ i, d i = m := by
    rw [Fin.sum_univ_four]
    simp [d]
    omega
  obtain ⟨B,hB,hs⟩ := pack d hsum
  have cap : ∀ (b : Fin 6) (p : Fin 4), (four b p).card ≤ if p = 3 then 2 else 1 := by
    decide +kernel
  have hle (p) : (four b p).card ≤ (B p).card := by
    rw [hs]
    refine (cap b p).trans ?_
    fin_cases p <;> simp [d] <;> omega
  obtain ⟨e,he⟩ := include_slots _ (four_split b) B hB hle
  refine ⟨B,e,hB,?_,he⟩
  have bounds (p) : m/4 ≤ d p ∧ d p ≤ m/4+1 := by
    fin_cases p <;> simp [d] <;> omega
  intro _ p q
  rw [hs,hs]
  exact (bounds p).2.trans (Nat.add_le_add_right (bounds q).1 1)

end EfReserve

namespace EfReserve
open EfBalanced Finset

lemma neutral {m : ℕ} (v : Values 4) (A : Slots 4) (w : Fin 4 → Fin 3 → Fin 4)
    (ht : ∀ g, Top v A g (w g)) (hn : ¬ Ready v A)
    (t : Fin 3 → Fin 4) (hs : ∀ i p, p ≠ t i → v i (A p) < v i (A (t i)))
    (B : Slots m) (e : Fin 4 ↪ Fin m)
    (hB : ∀ p x, e x ∈ B p ↔ x ∈ A p) :
    ∃ (u : Values m) (z : Fin m → Fin 3 → Fin 4), ¬ Ready u B ∧
      (∀ g, Top u B g (z g)) ∧ ∀ x, z (e x) = w x := by
  let pull (D : Finset (Fin m)) := univ.filter fun x : Fin 4 => e x ∈ D
  let u : Values m := fun i D => v i (pull D)
  have base_eq (p : Fin 4) : pull (B p) = A p := by
    ext x
    simp [pull,hB]
  have old_eq (p : Fin 4) (x : Fin 4) :
      pull ((B p).erase (e x)) = (A p).erase x := by
    ext y
    simp only [pull,mem_filter,mem_univ,true_and,mem_erase,hB,Ne,e.injective.eq_iff]
  have new_eq (g : Fin m) (hg : ¬∃ x, e x = g) (p : Fin 4) :
      pull ((B p).erase g) = A p := by
    ext x
    have hx : e x ≠ g := fun h => hg ⟨x,h⟩
    simp [pull,hx,hB]
  have hbad : ¬ Ready u B := by
    intro h
    apply hn
    intro s
    obtain ⟨a,ha,hne,hacc⟩ := h s
    refine ⟨a,ha,hne,fun i p => ?_⟩
    rcases hacc i p with hle | ⟨g,hg,hle⟩
    · exact Or.inl (by simpa only [u,base_eq] using hle)
    by_cases ho : ∃ x, e x = g
    · obtain ⟨x,rfl⟩ := ho
      refine Or.inr ⟨x,?_,?_⟩
      · simpa only [mem_union,hB] using hg
      · simpa only [u,old_eq] using hle
    exact Or.inl (by simpa only [u,new_eq g ho] using hle)
  have hsel (g : Fin m) :
      ∃ y : Fin 3 → Fin 4, Top u B g y ∧ ∀ x, e x = g → y = w x := by
    by_cases ho : ∃ x, e x = g
    · obtain ⟨x,rfl⟩ := ho
      refine ⟨w x,?_,fun j hj => congrArg w (e.injective hj).symm⟩
      intro i p hp
      simpa only [u,old_eq] using ht x i p hp
    refine ⟨t,?_,fun x hx => (ho ⟨x,hx⟩).elim⟩
    intro i p hp
    simpa only [u,new_eq g ho] using hs i p hp
  exact ⟨u,fun g => (hsel g).choose,hbad,fun g => (hsel g).choose_spec.1,
    fun x => (hsel (e x)).choose_spec.2 x rfl⟩

end EfReserve

open EfReserve EfBalanced in
theorem ef1_four_secretive_no_selector (m : ℕ) :
    4 ≤ m ↔
    ∀ L : (Fin 3 → Fin 4) → Fin 4, (∀ w, ∃ i, L w = w i) →
      ∃ (v : Values m) (B : Slots m) (w : Fin m → Fin 3 → Fin 4),
        Split B ∧ (5 ≤ m → ∀ p q, (B p).card ≤ (B q).card+1) ∧ ¬ Ready v B ∧
        (∀ g, Top v B g (w g)) ∧ Function.Surjective (L ∘ w) := by
  constructor
  · intro hm L hL
    obtain ⟨b,σ,hσ⟩ := unavoidable4 L hL
    obtain ⟨B,e,hB,he,hmap⟩ := pad hm b
    obtain ⟨t,ht⟩ := strict_four b
    obtain ⟨u,z,hbad,hz,hze⟩ :=
      neutral _ _ _ (four_top b) (four_bad b) t ht B e hmap
    obtain ⟨C,hs,hc,hn,h⟩ := reorder u B hB he hbad σ
    refine ⟨u,C,fun g => σ ∘ z g,hs,hc,hn,fun g => h g _ (hz g),fun p => ?_⟩
    obtain ⟨x,hx⟩ := hσ p
    refine ⟨e x,?_⟩
    change L (σ ∘ z (e x)) = p
    rw [hze]
    exact hx
  intro h
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := h (fun w => w 0) (fun _ => ⟨0,rfl⟩)
  simpa using Fintype.card_le_of_surjective _ hs
