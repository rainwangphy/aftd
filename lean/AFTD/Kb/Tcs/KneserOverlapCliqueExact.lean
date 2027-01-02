import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCliqueShift
import AFTD.Kb.Tcs.KneserOverlapCliqueDecode

/-!
# kneser_overlap_clique_exact

Topic: combinatorics   Node: a7da2c58cd3d

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

The balanced prefix upper bound b is equivalent to a bound on the total of 2f+g for integer labels on k-sets. Red f increases with prefix counts, g decreases, and two red labels at paths whose heights sum to at most zero are bounded by one red label at any common upper path. For two paths whose heights sum to at least −2s, their g labels plus twice the red label at a common lower path total at most two. The g labels also split into ordered zero-one labels for the two cross-intersecting partners with a separate mixed inequality. The smaller partner vanishes whenever the path never falls below −s.
-/

open Finset in
theorem kneser_overlap_clique_exact {k s b : ℕ} :
    let K := (range (2*k+s)).powersetCard k
    let L (A B : Finset ℕ) := ∀ j ≤ 2*k+s, (A ∩ range j).card ≤ (B ∩ range j).card
    (∀ H X : Finset (Finset ℕ), H ⊆ K → X ⊆ K →
      (∀ A ∈ H, ∀ B ∈ H, ¬Disjoint A B) → Disjoint H X →
      H.card + X.card ≤ ((K \ H).filter fun A => ∃ B ∈ X, Disjoint B A).card + b) ↔
    (∀ f g : Finset ℕ → ℕ,
      (∀ A ∈ K, 2*f A + g A ≤ 2) →
      (∀ A ∈ K, ∀ B ∈ K, Disjoint A B → f A + f B ≤ 1 ∧ g A + g B ≤ 2) →
      (∀ A ∈ K, ∀ B ∈ K, L A B → f A ≤ f B ∧ g B ≤ g A) →
      (∀ A ∈ K, ∀ B ∈ K, (∀ j ≤ 2*k+s, (A ∩ range j).card + (B ∩ range j).card ≤ j) →
        ∀ U ∈ K, L A U → L B U → f A + f B ≤ f U) →
      (∀ A ∈ K, ∀ B ∈ K, (∀ j ≤ 2*k+s, j ≤ (A ∩ range j).card + (B ∩ range j).card + s) →
        ∀ V ∈ K, L V A → L V B → g A + g B + 2*f V ≤ 2) →
      (∃ x z : Finset ℕ → ℕ,
        (∀ A ∈ K, g A = x A + z A ∧ x A ≤ z A ∧ z A + f A ≤ 1) ∧
        (∀ A ∈ K, (∀ j ≤ 2*k+s, j ≤ 2*(A ∩ range j).card + s) → x A = 0) ∧
        (∀ A ∈ K, ∀ B ∈ K, L A B → x B ≤ x A ∧ z B ≤ z A) ∧
        (∀ A ∈ K, ∀ B ∈ K, (∀ j ≤ 2*k+s, j ≤ (A ∩ range j).card + (B ∩ range j).card + s) →
          ∀ V ∈ K, L V A → L V B → x A + z B + f V ≤ 1)) →
      (∑ A ∈ K, (2*f A + g A)) ≤ K.card + b) := by
  classical
  intro K L
  constructor
  · intro hyp f g cap edge _ _ _ _
    exact kneser_overlap_clique_decode (k := k) (s := s) hyp f g cap edge
  intro hyp H X uh ux int hx
  let Y := (K \ H).filter fun A => ∃ B ∈ X, Disjoint B A
  let Z := (K \ H) \ Y
  have uz : Z ⊆ K \ H := sdiff_subset
  have hz : Disjoint H Z := disjoint_sdiff_self_right.mono_right uz
  have xz : ∀ A ∈ X, ∀ B ∈ Z, ¬Disjoint A B := by
    intro A a B z d
    obtain ⟨m,e⟩ := mem_sdiff.mp z
    exact e (mem_filter.mpr ⟨m,A,a,d⟩)
  obtain ⟨R,P,Q,r,p,q,cr,cp,cq,dp,dq,ir,pq,mon,red,blue⟩ :=
    kneser_overlap_clique_shift H X Z uh ux (uz.trans sdiff_subset) hx hz int xz
  let I (S : Finset (Finset ℕ)) (A : Finset ℕ) := if A ∈ S then 1 else 0
  let f := I R
  let g A := I P A + I Q A
  have cap (A) (_ : A ∈ K) : 2*f A + g A ≤ 2 := by
    have x : A ∈ R → A ∈ P → False := fun a => Finset.disjoint_left.mp dp a
    have y : A ∈ R → A ∈ Q → False := fun a => Finset.disjoint_left.mp dq a
    dsimp [f,g,I]
    split_ifs <;> first | omega | contradiction | tauto
  have order (A) (a : A ∈ K) (B) (b : B ∈ K) (e : L A B) :
      f A ≤ f B ∧ g B ≤ g A := by
    obtain ⟨u,v,w⟩ := mon A a B b e
    have inc (S : Finset (Finset ℕ)) (A B) (m : A ∈ S → B ∈ S) : I S A ≤ I S B := by
      unfold I
      by_cases h : A ∈ S
      · rw [if_pos h,if_pos (m h)]
      simp [h]
    exact ⟨inc R _ _ u,Nat.add_le_add (inc P _ _ v) (inc Q _ _ w)⟩
  have boundR (A B : Finset ℕ) (bad : A ∈ R → B ∈ R → False) : f A + f B ≤ 1 := by
    dsimp [f,I]
    split_ifs <;> first | omega | tauto
  have boundB (A B : Finset ℕ) (v : A ∈ P → B ∈ Q → False)
      (w : B ∈ P → A ∈ Q → False) : g A + g B ≤ 2 := by
    have pair (A B) (h : A ∈ P → B ∈ Q → False) : I P A + I Q B ≤ 1 := by
      unfold I
      split_ifs <;> first | omega | tauto
    unfold g
    have x := pair A B v
    have y := pair B A w
    omega
  have mix (A) (a : A ∈ K) (B) (b : B ∈ K)
      (fail : ∀ j ≤ 2*k+s, j ≤ (A ∩ range j).card + (B ∩ range j).card + s)
      (V) (v : V ∈ K) (va : L V A) (vb : L V B) : g A + g B + 2*f V ≤ 2 := by
    have le := boundB A B (by
      intro x y
      obtain ⟨j,e,h⟩ := blue A x B y
      exact (fail j e).not_gt h) (by
      intro x y
      obtain ⟨j,e,h⟩ := blue B x A y
      have := fail j e
      omega)
    have p₁ := (order V v A a va).2
    have p₂ := (order V v B b vb).2
    have := cap V v
    omega
  have result : (∑ A ∈ K, (2*f A + g A)) ≤ K.card + b := by
    refine hyp f g cap ?_ order ?_ mix ?_
    · intro A a B b ab
      exact ⟨boundR A B (fun x y => ir A x B y ab),
        boundB A B (fun x y => pq A x B y ab) (fun x y => pq B x A y ab.symm)⟩
    · intro A a B b fail U u au bu
      have le := boundR A B (by
        intro x y
        obtain ⟨j,e,h⟩ := red A x B y
        exact (fail j e).not_gt h)
      have l₁ := (order A a U u au).1
      have l₂ := (order B b U u bu).1
      omega
    · refine ⟨fun A => g A / 2,fun A => (g A + 1) / 2,?_,?_,?_,?_⟩
      · intro A a
        have := cap A a
        dsimp only
        omega
      · intro A a up
        have refl : L A A := fun _ _ => le_rfl
        have u := mix A a A a (by intro j hj; have := up j hj; omega) A a refl refl
        dsimp only
        omega
      · intro A a B b ab
        have := (order A a B b ab).2
        dsimp only
        omega
      · intro A a B b fail V v va vb
        have := mix A a B b fail V v va vb
        dsimp only
        omega
  have count (S : Finset (Finset ℕ)) (sub : S ⊆ K) : (∑ A ∈ K, I S A) = S.card := by
    have e : K.filter (fun A => A ∈ S) = S := by
      ext A
      rw [mem_filter]
      exact ⟨And.right, fun a => ⟨sub a,a⟩⟩
    unfold I
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
  dsimp only [f,g] at result
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,count R r,count P p,count Q q,cr,cp,cq] at result
  have cy : Y ⊆ K \ H := filter_subset _ _
  have eq : Z.card = K.card - H.card - Y.card := by
    unfold Z
    rw [card_sdiff_of_subset cy,card_sdiff_of_subset uh]
  change H.card + X.card ≤ Y.card + b
  omega
