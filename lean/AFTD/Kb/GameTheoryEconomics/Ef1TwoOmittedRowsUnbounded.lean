import AFTD.Prelude

/-!
# ef1_two_omitted_rows_unbounded

Topic: fair_division   Node: 1103051a3411

Provenance: original. Related work: Original. Related work: OP-4560 and Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three arbitrary agents. The common ranking theorem at https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/ gives existence for three agreeing orders and a binary fourth. This tests transferring such solutions to other profiles.

Let n ≥ 3 and r ≥ 0 be natural numbers and choose any distinguished agent t in Fin n. The items are triples in Fin n × Fin n × Fin (r+1). Each agent i other than t values a bundle by the number of its items with first coordinate i. Agent t has constant value zero. These actual valuations have an EF1 allocation. Here an allocation assigns every item to an agent and an EF1 comparison permits at most one deletion total from the two bundles. For every pair of distinct agents a,b both different from t there exists an allocation f with the following properties. For every replacement profile w of n real set functions such that for each i other than t, w i gives equal values to any two bundles on which all actual agents except a and b agree individually, some permutation of the recipient labels of f is EF1 for w. The replacement w t is arbitrary. For every EF1 allocation g for the actual valuations and every permutation p of the recipient labels, strictly more than r items have different recipients in g and p composed with f.
-/

namespace EfOmittedDistance
open Finset
abbrev Item (n r : ℕ) := Fin n × Fin n × Fin (r+1)
abbrev Board (n r : ℕ) := Item n r → Fin n
abbrev Rows (n r : ℕ) := Fin n → Finset (Item n r) → ℝ
variable {n r : ℕ}

def bag (f : Board n r) (s : Fin n) := univ.filter fun x => f x = s

def fine (v : Rows n r) (f : Board n r) :=
  ∀ i j, v i (bag f j) ≤ v i (bag f i) ∨
    ∃ x ∈ bag f i ∪ bag f j, v i ((bag f j).erase x) ≤ v i ((bag f i).erase x)

def counted (i : Fin n) (X : Finset (Item n r)) := X.filter fun x => x.1 = i

def actual (t : Fin n) : Rows n r :=
  fun i X => if i = t then 0 else ((counted i X).card : ℝ)

def mix (a b : Fin n) : Board n r :=
  fun x => if x.1 = a ∨ x.1 = b then a else x.2.1

lemma split (t a b i : Fin n) (ia : i ≠ a) (ib : i ≠ b)
    (s u : Fin n) :
    actual t i (bag (mix (r:=r) a b) s) = actual t i (bag (mix (r:=r) a b) u) := by
  have card (j : Fin n) : (counted i (bag (mix (r:=r) a b) j)).card = r+1 := by
    have e : counted i (bag (mix (r:=r) a b) j) =
        univ.image (fun k : Fin (r+1) => (i,j,k)) := by
      ext ⟨x,y,z⟩
      by_cases h : x = i
      · subst x
        simp [counted,bag,mix,ia.symm,ib.symm,eq_comm]
      simp [counted,bag,h,Ne.symm h]
    rw [e,card_image_of_injective _ (by intro x y h; simpa using h)]
    simp
  simp only [actual,card]

lemma far (hn : 3 ≤ n) {t i s : Fin n} (ti : i ≠ t) (si : i ≠ s)
    {g : Board n r} (good : fine (actual t) g)
    (C : Finset (Item n r)) (close : C.card ≤ r)
    (fixed : ∀ x : Item n r, x.1 = i → x ∉ C → g x = s) : False := by
  have h (X : Finset (Item n r)) (sub : X ⊆ bag g i) :
      (counted i X).card ≤ r := by
    apply le_trans (card_le_card (show counted i X ⊆ C from ?_)) close
    intro x hx
    by_contra e
    exact si (((mem_filter.mp (sub (mem_filter.mp hx).1)).2.symm).trans
      (fixed x (mem_filter.mp hx).2 e))
  have block (x : Item n r) : r < (counted i ((bag g s).erase x)).card := by
    let L := univ.image (fun d : Fin n × Fin (r+1) => (i,d))
    have c : L.card = n * (r+1) := by
      unfold L
      rw [card_image_of_injective _ (by intro u v e; simpa using e)]
      simp
    have sub : L ⊆ insert x (C ∪ counted i ((bag g s).erase x)) := by
      intro y hy
      obtain ⟨d,_,rfl⟩ := mem_image.mp hy
      by_cases eq : (i,d) = x
      · exact mem_insert.mpr (.inl eq)
      by_cases lost : (i,d) ∈ C
      · exact mem_insert_of_mem (mem_union_left _ lost)
      have hg : (i,d) ∈ bag g s := mem_filter.mpr ⟨mem_univ _,fixed _ rfl lost⟩
      exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr
        ⟨mem_erase.mpr ⟨eq,hg⟩,rfl⟩))
    have le := (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) 1))
    have many := Nat.mul_le_mul_right (r+1) hn
    omega
  rcases good i s with raw|⟨x,_,e⟩
  · simp only [actual,if_neg ti,Nat.cast_le] at raw
    have sub : counted i ((bag g s).erase (i,i,0)) ⊆ counted i (bag g s) :=
      filter_subset_filter _ (erase_subset _ _)
    exact (block (i,i,0)).not_ge ((card_le_card sub).trans (raw.trans (h _ Subset.rfl)))
  simp only [actual,if_neg ti,Nat.cast_le] at e
  exact (block x).not_ge (e.trans (h _ (erase_subset _ _)))
end EfOmittedDistance

open Finset EfOmittedDistance in
/-- A bounded number of transfers cannot in general repair a proxy that omits two observers. -/
theorem ef1_two_omitted_rows_unbounded {n : ℕ} (hn : 3 ≤ n) (r : ℕ) (t : Fin n) :
    (∃ g : Board n r, fine (actual t) g) ∧
    ∀ a b : Fin n, a ≠ t → b ≠ t → a ≠ b →
      ∃ f : Board n r,
        (∀ w : Rows n r,
          (∀ i, i ≠ t → ∀ X Y, (∀ j, j ≠ a → j ≠ b → actual t j X = actual t j Y) →
            w i X = w i Y) → ∃ p : Equiv.Perm (Fin n), fine w (p ∘ f)) ∧
        ∀ g : Board n r, fine (actual t) g → ∀ p : Equiv.Perm (Fin n),
          r < (univ.filter (fun x => g x ≠ p (f x))).card := by
  classical
  have : Nonempty (Fin n) := ⟨t⟩
  constructor
  · let g : Board n r := fun x => x.1
    refine ⟨g,fun i j => Or.inl ?_⟩
    by_cases h : j = i
    · subst j
      exact le_rfl
    have e : counted i (bag g j) = ∅ := by
      ext x
      simp [counted,bag,g]
      grind
    simp only [actual,e,card_empty,Nat.cast_zero]
    split <;> simp
  intro a b ha hb ab
  let f : Board n r := mix a b
  refine ⟨f,?_,?_⟩
  · intro w res
    obtain ⟨s,_,best⟩ := exists_max_image univ (fun i => w t (bag f i)) univ_nonempty
    let p := Equiv.swap s t
    have e (j) : bag (p ∘ f) j = bag f (p.symm j) := by
      ext x
      simp only [bag,mem_filter,mem_univ,true_and,Function.comp_apply]
      exact p.eq_symm_apply.symm
    refine ⟨p,fun i j => Or.inl ?_⟩
    rw [e,e]
    by_cases h : i = t
    · subst i
      have hps : p.symm t = s := by simp [p]
      rw [hps]
      exact best _ (mem_univ _)
    exact (res i h _ _ (fun k ka kb => EfOmittedDistance.split (r:=r) t a b k ka kb (p.symm j) (p.symm i))).le
  intro g good p
  by_contra! h
  by_cases e : a = p a
  · exact far (s:=p a) hn hb (by rw [← e]; exact ab.symm) good _ h (fun x hx hc => by
      simpa [f,mix,hx] using hc)
  exact far hn ha e good _ h (fun x hx hc => by simpa [f,mix,hx] using hc)
