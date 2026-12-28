import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.Tcs.IsRainbowPartitionFree

/-!
# anti_ramsey_partition_shifted_star

Topic: combinatorics   Node: 62a002228261

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates. Shift the private colour construction in arXiv:2612.30376 by one layer to test the leading coefficient in anti_ramsey_partition_large_stability.

For r at least eight, there is a rainbow-partition-free colouring with binom(r−1,ceil(r/2)+1)+1 colours in which every colour occurs strictly below size floor(r/2).
-/

namespace ARShift
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ}
abbrev Obj (r : ℕ) := Finset (Fin r)
abbrev Dom (r : ℕ) := {S : Obj r // S.Nonempty ∧ S ≠ univ}

lemma option_free {α : Type} (f : Obj r → Option α) (hc : ∀ A, f Aᶜ = f A)
    (single : ∀ A B, Disjoint A B → f A ≠ none → f B ≠ none → f A = f B) :
    is_rainbow_partition_free (α := Fin r) (fun S => f S.val) := by
  intro P hp e
  have ok (A) (ha : A ∈ P.parts) : A.Nonempty ∧ A ≠ univ := by
    refine ⟨P.nonempty_of_mem_parts ha,?_⟩
    intro eq
    have zero : P.parts ⊆ {A} := by
      intro B hb
      refine mem_singleton.mpr ?_
      by_contra h
      obtain ⟨x,hx⟩ := P.nonempty_of_mem_parts hb
      exact disjoint_left.mp (P.disjoint hb ha h) hx (by rw [eq];exact mem_univ _)
    have c := card_le_card zero
    rw [card_singleton] at c
    omega
  have inj (A) (ha : A ∈ P.parts) (B) (hb : B ∈ P.parts) (g : f A = f B) : A = B :=
    e ha hb (ok _ ha) (ok _ hb) g
  have same (A) (ha : A ∈ P.parts) (B) (hb : B ∈ P.parts)
      (h : f A ≠ none) (g : f B ≠ none) : A = B := by
    by_contra ne
    exact ne (inj _ ha _ hb (single _ _ (P.disjoint ha hb ne) h g))
  obtain ⟨A,ha,B,hb,ne⟩ := one_lt_card.mp hp
  have cover : P.parts ⊆ {A,B} := by
    intro C h
    simp only [mem_insert,mem_singleton]
    by_contra! notAB
    have a : f A = none ∨ f B = none := by
      by_contra! nn
      exact ne (same _ ha _ hb nn.1 nn.2)
    have c : f C ≠ none := by
      intro eq
      rcases a with aa|bb
      · exact notAB.1 (inj _ h _ ha (eq.trans aa.symm))
      exact notAB.2 (inj _ h _ hb (eq.trans bb.symm))
    have aa : f A = none := by
      by_contra hn
      exact notAB.1 (same _ h _ ha c hn)
    have bb : f B = none := by
      by_contra hn
      exact notAB.2 (same _ h _ hb c hn)
    exact ne (inj _ ha _ hb (aa.trans bb.symm))
  have eq : B = Aᶜ := by
    ext x
    rw [mem_compl]
    constructor
    · exact fun h => disjoint_left.mp (P.disjoint hb ha ne.symm) h
    intro hn
    obtain ⟨C,hC,xc⟩ := P.exists_mem (a := x) (mem_univ _)
    rcases mem_insert.mp (cover hC) with eq|eq
    · exact (hn (eq ▸ xc)).elim
    exact (mem_singleton.mp eq) ▸ xc
  exact ne (inj _ ha _ hb (by rw [eq,hc]))

lemma finite {α : Type} [Fintype α] (g : Dom r → α) (sur : Function.Surjective g)
    (free : is_rainbow_partition_free (α := Fin r) g) (k n : ℕ)
    (size : Fintype.card α = n) (lo : ∀ i, ∃ S : Dom r, g S = i ∧ S.val.card < k) :
    ∃ f : Dom r → Fin n, Function.Surjective f ∧ is_rainbow_partition_free (α := Fin r) f ∧
      ∀ i, ∃ S : Dom r, f S = i ∧ S.val.card < k := by
  let e := Fintype.equivFinOfCardEq size
  refine ⟨e ∘ g,e.surjective.comp sur,?_,?_⟩
  · intro P h j
    apply free P h
    intro X hx Y hy a b eq
    exact j hx hy a b (congrArg e eq)
  intro i
  obtain ⟨S,t,b⟩ := lo (e.symm i)
  exact ⟨S,by simp [t],b⟩
end
end ARShift

open Finset in
theorem anti_ramsey_partition_shifted_star (r : ℕ) (hr : 8 ≤ r) :
    ∃ f : {S : Finset (Fin r) // S.Nonempty ∧ S ≠ univ} →
        Fin ((r-1).choose ((r+1)/2+1)+1),
      Function.Surjective f ∧ is_rainbow_partition_free (α := Fin r) f ∧
      ∀ i, ∃ S, f S = i ∧ S.val.card < r/2 := by
  classical
  let v : Fin r := ⟨0,by omega⟩
  let U := (univ : Finset (Fin r)).erase v
  let m := (r+1)/2+1
  have cu : U.card = r-1 := by simp [U]
  let G := powersetCard m U
  let F : Finset (Fin r) → Option ↥G := fun S =>
    if h : S ∈ G then some ⟨S,h⟩ else if e : Sᶜ ∈ G then some ⟨Sᶜ,e⟩ else none
  have sz {S : Finset (Fin r)} (h : S ∈ G) : S.card = m := (mem_powersetCard.mp h).2
  have av {S : Finset (Fin r)} (h : S ∈ G) : v ∉ S :=
    fun e => (mem_erase.mp ((mem_powersetCard.mp h).1 e)).1 rfl
  have big : r < 2*m := by unfold m; omega
  have comp (S : Finset (Fin r)) : F Sᶜ = F S := by
    by_cases h : S ∈ G
    · have hn : Sᶜ ∉ G := by
        intro i
        have := sz i
        rw [card_compl,Fintype.card_fin] at this
        have := sz h
        omega
      simp [F,h,hn]
    simp [F,h]
  have rules (S : Finset (Fin r)) (he : F S ≠ none) : S ∈ G ∨ Sᶜ ∈ G := by
    by_contra! a
    simp [F,a] at he
  have one (A B : Finset (Fin r)) (a : A ∈ G) (b : Bᶜ ∈ G) (dj : Disjoint A B) :
      F A = F B := by
    have eq := eq_of_subset_of_card_le (disjoint_compl_right_iff.mp
      (show Disjoint A (Bᶜ)ᶜ by simpa using dj)) ((sz b).trans (sz a).symm).le
    rw [eq,comp]
  have sing (A B : Finset (Fin r)) (dj : Disjoint A B) (a : F A ≠ none)
      (b : F B ≠ none) : F A = F B := by
    rcases rules A a with p|p <;> rcases rules B b with q|q
    · have e := card_le_univ (A ∪ B)
      rw [card_union_of_disjoint dj,sz p,sz q,Fintype.card_fin] at e
      omega
    · exact one A B p q dj
    · exact (one B A q p dj.symm).symm
    have x : v ∈ A := by by_contra i; exact av p (mem_compl.mpr i)
    have y : v ∈ B := by by_contra i; exact av q (mem_compl.mpr i)
    exact (disjoint_left.mp dj x y).elim
  let g : ARShift.Dom r → Option ↥G := fun S => F S.val
  have lo : ∀ i, ∃ S : ARShift.Dom r, g S = i ∧ S.val.card < r/2 := by
    intro i
    cases i with
    | none =>
      have h : ({v} : Finset (Fin r)) ≠ univ := ARMix.ne_top (by simp;omega)
      have x : ({v} : Finset (Fin r)) ∉ G := fun e => av e (mem_singleton_self _)
      have y : ({v} : Finset (Fin r))ᶜ ∉ G := by
        intro h
        have := sz h
        rw [card_compl,Fintype.card_fin,card_singleton] at this
        unfold m at this
        omega
      exact ⟨⟨{v},singleton_nonempty _,h⟩,by simp [g,F,x,y],by simp;omega⟩
    | some X =>
      have c : (X.valᶜ).card = r-m := by rw [card_compl,Fintype.card_fin,sz X.property]
      have t : 0 < (X.valᶜ).card ∧ (X.valᶜ).card < r/2 := by unfold m at c;omega
      refine ⟨⟨X.valᶜ,card_pos.mp t.1,ARMix.ne_top (by omega)⟩,?_,t.2⟩
      change F X.valᶜ = some X
      rw [comp]
      simp [F,X.property]
  exact ARShift.finite g (fun i => ⟨(lo i).choose,(lo i).choose_spec.1⟩)
    (ARShift.option_free F comp sing) _ _ (by rw [Fintype.card_option,Fintype.card_coe, show G.card = U.card.choose m from card_powersetCard _ _,cu]) lo
