import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.LatinSquareIs

/-!
# has_index_one_oa_two_four_iff

Topic: combinatorics   Node: 12fa2bfee5f4

Provenance: formalization of a published result. Source: Introduction to Coding Theory, 2nd ed., Section 3.4, equivalence recalled after Theorem 4.8 on strength-two arrays and mutually orthogonal Latin squares, specialized to four columns. The Lean formulation uses injectivity on the finite square.

For v ≥ 2, an index-one OA(2,4,v) exists if and only if there are two Latin squares L and M on Fin v such that the ordered pairs of their entries distinguish all cells.
-/

theorem has_index_one_oa_two_four_iff {v : ℕ} (hv : 2 ≤ v) :
    has_index_one_oa 2 4 v ↔
      ∃ L M : Fin v → Fin v → Fin v, latin_square_is L ∧ latin_square_is M ∧
        Function.Injective (fun x : Fin v × Fin v => (L x.1 x.2, M x.1 x.2)) := by
  constructor
  · rintro ⟨_, _, A, hA⟩
    have pair (i j : Fin 4) (hij : i ≠ j) (a b : Fin v) :
        ∃! r, r ∈ A ∧ r i = a ∧ r j = b := by
      have hin : Function.Injective (![i,j] : Fin 2 → Fin 4) := by
        intro u w
        fin_cases u <;> fin_cases w <;> simp [hij, Ne.symm hij]
      simpa [Fin.forall_fin_two, and_assoc] using hA ![i,j] hin ![a,b]
    choose R hR using fun a b => (pair 0 1 (by decide) a b).exists
    have inj (i j : Fin 4) (hij : i ≠ j) (x y z w : Fin v)
        (hi : R x y i = R z w i) (hj : R x y j = R z w j) : x = z ∧ y = w := by
      have e := (pair i j hij (R z w i) (R z w j)).unique
        (show R x y ∈ A ∧ _ from ⟨(hR x y).1, hi, hj⟩) ⟨(hR z w).1,rfl,rfl⟩
      exact ⟨(hR x y).2.1.symm.trans ((congrFun e 0).trans (hR z w).2.1),
        (hR x y).2.2.symm.trans ((congrFun e 1).trans (hR z w).2.2)⟩
    have latin (i : Fin 4) (h0 : 0 ≠ i) (h1 : 1 ≠ i) :
        latin_square_is (fun a b => R a b i) :=
      ⟨fun a b c h => (inj 0 i h0 a b a c ((hR a b).2.1.trans (hR a c).2.1.symm) h).2,
       fun a b c h => (inj 1 i h1 b a c a ((hR b a).2.2.trans (hR c a).2.2.symm) h).1⟩
    refine ⟨_, _, latin 2 (by decide) (by decide), latin 3 (by decide) (by decide), ?_⟩
    intro x y e
    exact Prod.ext_iff.mpr (inj 2 3 (by decide) _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
  · rintro ⟨L,M,⟨lr,lc⟩,⟨mr,mc⟩,ho⟩
    let R (x : Fin v × Fin v) : Fin 4 → Fin v := ![x.1, x.2, L x.1 x.2, M x.1 x.2]
    refine ⟨hv, by decide, Set.range R, ?_⟩
    intro c hc y
    have hne : c 0 ≠ c 1 := hc.ne (by decide)
    let F (x : Fin v × Fin v) := (R x (c 0), R x (c 1))
    have hi : Function.Injective F := by
      suffices ∀ i j : Fin 4, i ≠ j → ∀ x z, R x i = R z i → R x j = R z j → x = z from
        fun x z h => this _ _ hne x z (congrArg Prod.fst h) (congrArg Prod.snd h)
      rintro i j hij ⟨a,b⟩ ⟨d,e⟩
      have orth : L a b = L d e → M a b = M d e → (a,b) = (d,e) :=
        fun hl hm => ho (Prod.ext hl hm)
      have lrow : a = d → L a b = L d e → b = e := by rintro rfl hh; exact lr a hh
      have lcol : b = e → L a b = L d e → a = d := by rintro rfl hh; exact lc b hh
      have mrow : a = d → M a b = M d e → b = e := by rintro rfl hh; exact mr a hh
      have mcol : b = e → M a b = M d e → a = d := by rintro rfl hh; exact mc b hh
      fin_cases i <;> fin_cases j <;> simp [R] at hij ⊢ <;> grind
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hi) (y 0,y 1)
    refine ⟨R x, ⟨⟨x,rfl⟩, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact congrArg Prod.fst hx
      · exact congrArg Prod.snd hx
    · rintro _ ⟨⟨z,rfl⟩,hz⟩
      exact congrArg R (hi ((show F z = (y 0,y 1) from Prod.ext (hz 0) (hz 1)).trans hx.symm))
