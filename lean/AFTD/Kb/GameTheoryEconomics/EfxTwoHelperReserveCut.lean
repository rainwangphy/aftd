import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_two_helper_reserve_cut

Topic: fair_division   Node: e1904bae539b

Provenance: original. Related work: OP-7, IN-3744. Extend the free-pair comparison in efx_three_agents_additive_exists by an alternating assignment of regular agents. See the campaign note pair-cut.md and experiments 98021, 98023, 98036. The choice comparison occurs in arXiv:2301.10632, Theorem 2 Case 2, and compare arXiv:2611.37774. Here regulars may have different preferences and need only permit the specified permutations.

Let n,m be natural numbers. Each of n agents has a strictly positive real value for each of m goods and values bundles by summing. Fix a complete assignment σ of the m goods to the n agents, and distinct agents p and q. Write X(i) for the bundle of i under σ. A regular agent means any i different from both p and q. Write pass(i,Y,Z) when for every good x in Z, i values Z with x removed at most as much as Y. For two bundles Y and Z, free(Y,Z) means there is a single h equal to p or q with pass(h,Z,Y) and pass(h,Z,X(j)) for every regular j. Assume all five conditions. First, pass(i,X(i),X(j)) holds for every regular i and every j, including p and q. Second, for each j different from q there exists a permutation π of all n agent indices fixing q with π(p)=j such that pass(i,X(π(i)),X(l)) holds for every regular i and every l, including p and q. Third, free(X(p),X(q)) holds. Fourth, for each x in X(q), free(X(p) with x added, X(q) with x removed) fails. Fifth, for any disjoint Y,Z whose union is X(p) union X(q), if free(Y,Z) holds then pass(i,X(i),Y) holds for every regular i. Under these assumptions there exists a complete EFX assignment of the goods for the given valuations.
-/

set_option maxHeartbeats 900000
namespace EfxReserveCut
open Finset EfxTwin
variable {m n : ℕ}
variable {u : Fin n → Fin m → ℝ} {p q : Fin n} {σ : Fin m → Fin n}
abbrev Row (u : Fin n → Fin m → ℝ) (i : Fin n) := V (u i)
abbrev X (σ : Fin m → Fin n) := bundle_of σ
def Good (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (i : Fin n) (B : Bag m) :=
  ∀ j, Pass (u i) B (X σ j)
def Takes (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (p q h : Fin n) (B C : Bag m) :=
  Pass (u h) B C ∧ ∀ j, j ≠ p → j ≠ q → Pass (u h) B (X σ j)
def Free (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (p q : Fin n) (A Z : Bag m) :=
  Takes u σ p q p Z A ∨ Takes u σ p q q Z A

lemma toGood (hu : ∀ i x, 0 < u i x) {i : Fin n} (t : Takes u σ p q i (X σ q) (X σ p)) :
    Good u σ i (X σ q) := by
  intro j
  by_cases a : j = p
  · exact a.symm ▸ t.1
  by_cases b : j = q
  · rw [b]; exact pass_le (hu i) le_rfl
  exact t.2 _ a b

lemma get {π : Equiv.Perm (Fin n)} (e : ∀ i, Good u σ i (X σ (π i))) :
    ∃ ρ, is_efx_goods u ρ := by
  refine ⟨fun x => π.symm (σ x),?_⟩
  intro i j _
  rw [bundle_of_permute_agents,bundle_of_permute_agents]
  exact e i (π j)

lemma pin (pq : p ≠ q) (hu : ∀ i x, 0 < u i x)
    (back : ∀ j, j ≠ q → ∃ π : Equiv.Perm (Fin n), π q = q ∧ π p = j ∧
      ∀ i, i ≠ p → i ≠ q → Good u σ i (X σ (π i)))
    (hz : Free u σ p q (X σ p) (X σ q)) (no : ¬ ∃ ρ, is_efx_goods u ρ) :
    ∀ h, h = p ∨ h = q → ∃ x ∈ X σ q, ∀ j, j ≠ q →
      Row u h (X σ j) < Row u h ((X σ q).erase x) := by
  have g : Good u σ p (X σ q) ∨ Good u σ q (X σ q) := hz.imp (toGood hu) (toGood hu)
  have mp (a : Good u σ p (X σ q)) (j) (hj : j ≠ q) (b : Good u σ q (X σ j)) : False := by
    obtain ⟨π,c,d,y⟩ := back j hj
    apply no
    apply get (π := (Equiv.swap p q).trans π) (σ := σ)
    intro i
    by_cases e : i = p
    · simpa only [e, Equiv.trans_apply,Equiv.swap_apply_left,c] using a
    by_cases l : i = q
    · simpa only [l, Equiv.trans_apply,Equiv.swap_apply_right,d] using b
    simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne e l] using y i e l
  have mq (b : Good u σ q (X σ q)) (j) (hj : j ≠ q) (a : Good u σ p (X σ j)) : False := by
    obtain ⟨π,c,d,y⟩ := back j hj
    apply no
    apply get (π := π) (σ := σ)
    intro i
    by_cases e : i = p
    · rwa [e,d]
    by_cases l : i = q
    · rwa [l,c]
    exact y i e l
  have must (i : Fin n) (reject : ∀ j, j ≠ q → Good u σ i (X σ j) → False) :
      Good u σ i (X σ q) ∧ ∃ x ∈ X σ q, ∀ j, j ≠ q →
        Row u i (X σ j) < Row u i ((X σ q).erase x) := by
    obtain ⟨j,hj,high⟩ := (univ.erase q).exists_max_image (fun l => Row u i (X σ l))
      ⟨p,mem_erase.mpr ⟨pq,mem_univ _⟩⟩
    have m (l) (hl : l ≠ q) : Row u i (X σ l) ≤ Row u i (X σ j) :=
      high _ (mem_erase.mpr ⟨hl,mem_univ _⟩)
    have fail : ¬ Pass (u i) (X σ j) (X σ q) := by
      intro f
      apply reject j (mem_erase.mp hj).1
      intro l
      by_cases e : l = q
      · rwa [e]
      exact pass_le (hu i) (m l e)
    unfold Pass at fail
    push Not at fail
    obtain ⟨x,hx,h⟩ := fail
    refine ⟨?_,x,hx,fun l hl => (m l hl).trans_lt h⟩
    intro l
    by_cases e : l = q
    · rw [e]; exact pass_le (hu i) le_rfl
    exact pass_le (hu i) ((m l e).trans (h.le.trans
      ((sm (hu i)).monotone (erase_subset _ _))))
  have a := must p (mq (g.elim (fun v => (must q (mp v)).1) id))
  rintro _ (rfl|rfl)
  · exact a.2
  · exact (must _ (mp a.1)).2

lemma sep (σ : Fin m → Fin n) (pq : p ≠ q) : Disjoint (X σ p) (X σ q) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact pq (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2)

lemma recut {P Q : Bag m} (pq : p ≠ q) (d : Split (X σ p ∪ X σ q) P Q) :
    ∃ ρ : Fin m → Fin n, X ρ p = P ∧ X ρ q = Q ∧
      ∀ i, i ≠ p → i ≠ q → X ρ i = X σ i := by
  let ρ : Fin m → Fin n := fun x => if x ∈ P then p else if x ∈ Q then q else σ x
  have t (x) : (x ∈ P ∨ x ∈ Q) ↔ (σ x = p ∨ σ x = q) := by
    have h := (Finset.ext_iff.mp d.2) x
    simpa only [X,bundle_of,mem_union,mem_filter,mem_univ,true_and] using h
  have dj (x) : x ∈ P → x ∉ Q := fun hx => disjoint_left.mp d.1 hx
  refine ⟨ρ,?_,?_,?_⟩
  · ext x
    have z := t x
    simp only [X,bundle_of,ρ,mem_filter,mem_univ,true_and]
    split_ifs <;> grind
  · ext x
    have z := t x
    have y := dj x
    simp only [X,bundle_of,ρ,mem_filter,mem_univ,true_and]
    split_ifs <;> grind
  · intro i ip iq
    ext x
    have z := t x
    simp only [X,bundle_of,ρ,mem_filter,mem_univ,true_and]
    split_ifs <;> grind

lemma debt (pq : p ≠ q) (hu : ∀ i x, 0 < u i x)
    (tight : ∀ x ∈ X σ q, ¬ Free u σ p q (insert x (X σ p)) ((X σ q).erase x))
    (h : Fin n) (hh : h = p ∨ h = q)
    (pin : ∃ x ∈ X σ q, ∀ j, j ≠ q → Row u h (X σ j) < Row u h ((X σ q).erase x)) :
    ∃ P Q, Split (X σ p ∪ X σ q) P Q ∧
      ∀ j, j ≠ q → Row u h (X σ j) < Row u h P ∧ Row u h (X σ j) < Row u h Q := by
  obtain ⟨x,hx,a⟩ := pin
  have b : Row u h ((X σ q).erase x) < Row u h (insert x (X σ p)) := by
    by_contra! l
    have d : Takes u σ p q h ((X σ q).erase x) (insert x (X σ p)) :=
      ⟨pass_le (hu h) l,fun j _ hj => pass_le (hu h) (a j hj).le⟩
    apply tight x hx
    rcases hh with rfl|rfl
    · exact Or.inl d
    · exact Or.inr d
  exact ⟨_,_,Split.move ⟨sep σ pq,rfl⟩ hx,fun j hj => ⟨(a j hj).trans b,a j hj⟩⟩

lemma done (pq : p ≠ q)
    (reg : ∀ i, i ≠ p → i ≠ q → Good u σ i (X σ i))
    (safe : ∀ Y Z, Split (X σ p ∪ X σ q) Y Z → Free u σ p q Y Z →
      ∀ i, i ≠ p → i ≠ q → Pass (u i) (X σ i) Y)
    {P Q} (d : Split (X σ p ∪ X σ q) P Q)
    (a : Takes u σ p q p P Q) (b : Takes u σ p q q Q P) :
    ∃ ρ, is_efx_goods u ρ := by
  obtain ⟨ρ,x,y,w⟩ := recut pq d
  refine ⟨ρ,?_⟩
  intro i j ij
  change Pass (u i) (X ρ i) (X ρ j)
  by_cases ip : i = p
  · subst i
    rw [x]
    by_cases jq : j = q
    · rw [jq,y]; exact a.1
    · rw [w _ ij.symm jq]; exact a.2 _ ij.symm jq
  by_cases iq : i = q
  · subst i
    rw [y]
    by_cases jp : j = p
    · rw [jp,x]; exact b.1
    · rw [w _ jp ij.symm]; exact b.2 _ jp ij.symm
  rw [w _ ip iq]
  by_cases jp : j = p
  · rw [jp,x]; exact safe _ _ d (Or.inr b) i ip iq
  by_cases jq : j = q
  · rw [jq,y]; exact safe _ _ d.rev (Or.inl a) i ip iq
  rw [w _ jp jq]
  exact reg i ip iq j

lemma main (pq : p ≠ q) (hu : ∀ i x, 0 < u i x)
    (reg : ∀ i, i ≠ p → i ≠ q → Good u σ i (X σ i))
    (back : ∀ j, j ≠ q → ∃ π : Equiv.Perm (Fin n), π q = q ∧ π p = j ∧
      ∀ i, i ≠ p → i ≠ q → Good u σ i (X σ (π i)))
    (hz : Free u σ p q (X σ p) (X σ q))
    (tight : ∀ x ∈ X σ q, ¬ Free u σ p q (insert x (X σ p)) ((X σ q).erase x))
    (safe : ∀ Y Z, Split (X σ p ∪ X σ q) Y Z → Free u σ p q Y Z →
      ∀ i, i ≠ p → i ≠ q → Pass (u i) (X σ i) Y) :
    ∃ ρ, is_efx_goods u ρ := by
  by_contra no
  have demand := pin pq hu back hz no
  obtain ⟨L,R,d,v⟩ := debt pq hu tight p (Or.inl rfl) (demand p (Or.inl rfl))
  obtain ⟨U,W,e,w⟩ := debt pq hu tight q (Or.inr rfl) (demand q (Or.inr rfl))
  obtain ⟨j,hj,high⟩ := (univ.erase q).exists_max_image (fun l => Row u p (X σ l))
    ⟨p,mem_erase.mpr ⟨pq,mem_univ _⟩⟩
  have h := v j (mem_erase.mp hj).1
  obtain ⟨P,Q,c,l,r,f,g⟩ := balanced (hu p) d h.1 h.2
  have a {Y Z} (y : Row u p (X σ j) < Row u p Y) (z : Pass (u p) Y Z) :
      Takes u σ p q p Y Z :=
    ⟨z,fun t _ tq => pass_le (hu p) ((high t (mem_erase.mpr ⟨tq,mem_univ _⟩)).trans y.le)⟩
  have b {Y Z} (cut : Split (X σ p ∪ X σ q) Y Z) (y : Row u q Y ≤ Row u q Z) :
      Takes u σ p q q Z Y := by
    refine ⟨pass_le (hu q) y,?_⟩
    intro t _ tq
    apply pass_le (hu q)
    obtain ⟨s,z⟩ := w t tq
    change Row u q _ ≤ Row u q _
    have su : Row u q U + Row u q W = Row u q Y + Row u q Z :=
      (e.sum _).trans (cut.sum _).symm
    linarith
  rcases le_total (Row u q P) (Row u q Q) with o|o
  · exact no (done pq reg safe c (a l f) (b c o))
  · exact no (done pq reg safe c.rev (a r g) (b c.rev o))
end EfxReserveCut

theorem efx_two_helper_reserve_cut {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 < u i x) (σ : Fin m → Fin n) (p q : Fin n) (pq : p ≠ q) :
    let X := bundle_of σ
    let pass := fun (i : Fin n) (Y Z : Finset (Fin m)) =>
      ∀ x ∈ Z, additive_valuation (u i) (Z.erase x) ≤ additive_valuation (u i) Y
    let free := fun (Y Z : Finset (Fin m)) =>
      ∃ h, (h = p ∨ h = q) ∧ pass h Z Y ∧ ∀ j, j ≠ p → j ≠ q → pass h Z (X j)
    (∀ i, i ≠ p → i ≠ q → ∀ j, pass i (X i) (X j)) →
    (∀ j, j ≠ q → ∃ π : Equiv.Perm (Fin n), π q = q ∧ π p = j ∧
      ∀ i, i ≠ p → i ≠ q → ∀ l, pass i (X (π i)) (X l)) →
    free (X p) (X q) →
    (∀ x ∈ X q, ¬ free (insert x (X p)) ((X q).erase x)) →
    (∀ Y Z, Disjoint Y Z → Y ∪ Z = X p ∪ X q → free Y Z →
      ∀ i, i ≠ p → i ≠ q → pass i (X i) Y) →
    ∃ ρ, is_efx_goods u ρ := by
  intro X pass free reg back hz tight safe
  have iff (Y Z) : free Y Z ↔ EfxReserveCut.Free u σ p q Y Z := by
    constructor
    · rintro ⟨h,rfl|rfl,a⟩
      · exact Or.inl a
      · exact Or.inr a
    · rintro (a|a)
      · exact ⟨p,Or.inl rfl,a⟩
      · exact ⟨q,Or.inr rfl,a⟩
  exact EfxReserveCut.main (σ := σ) pq hu reg back ((iff _ _).mp hz)
    (fun x hx h => tight x hx ((iff _ _).mpr h))
    (fun Y Z h a => safe Y Z h.1 h.2 ((iff _ _).mpr a))
