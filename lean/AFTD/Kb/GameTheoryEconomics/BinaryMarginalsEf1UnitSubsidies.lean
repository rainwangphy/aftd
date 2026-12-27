import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.HasBinaryMarginals
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# binary_marginals_ef1_unit_subsidies

Topic: fair_division   Node: 1881946f7a64

Provenance: original. Related work: OP-4563, IN-2947. Achieving Envy-Freeness with Limited Subsidies under Dichotomous Valuations (https://arxiv.org/abs/2201.07419), Section 5 and Appendix C, asks for the additional EF1 guarantee. Related to arXiv:2610.14994, Sections 2 and 5. Experiment 83307.

For every positive number n of agents and natural number m of goods, assume each agent has a real-valued set function on the goods, zero on the empty set, with every marginal value either zero or one. There is a complete allocation that is envy-free up to one good without subsidies, together with subsidies each equal to zero or one that eliminate all envy. Moreover for every nonempty bundle there is a single good in it whose removal leaves a bundle that every agent values, even after adding one to that value, at most as much as that agent's own bundle with its own subsidy.
-/

set_option maxHeartbeats 1600000
namespace BinaryMarket
open Finset
variable {n m : ℕ}
abbrev Profile (n m : ℕ) := Fin n → Finset (Fin m) → ℝ
abbrev Menu (n m : ℕ) := Fin n → Finset (Fin m)

def Bit (x : ℝ) := x = 0 ∨ x = 1

structure Legal (v : Profile n m) (B : Menu n m) (u : Fin n → ℝ) : Prop where
  bit : ∀ j, Bit (v j (B j) - u j)
  clears : ∀ i j, v i (B j) - u i ≤ v j (B j) - u j
  hide : ∀ j, (B j).Nonempty → ∃ g ∈ B j, ∀ i, v i ((B j).erase g) ≤ u i

variable {v : Profile n m} {B : Menu n m} {u : Fin n → ℝ}

lemma integral (hv : ∀ i, v i ∅ = 0 ∧ has_binary_marginals (v i))
    (i) (S : Finset (Fin m)) : ∃ z : ℤ, v i S = z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [(hv i).1]⟩
  | @insert g S h ih =>
    obtain ⟨z,e⟩ := ih
    rcases (hv i).2 S g h with H|H
    · exact ⟨z,H.trans e⟩
    exact ⟨z+1,by simp [H,e]⟩

lemma gap (hv : ∀ i, v i ∅ = 0 ∧ has_binary_marginals (v i))
    (ok : Legal v B u) (i) (S) {b : ℝ} (hb : Bit b)
    (lt : v i S - u i < b) : v i S - u i + 1 ≤ b := by
  obtain ⟨a,e⟩ := integral hv i S
  obtain ⟨d,f⟩ := integral hv i (B i)
  have step (x y : ℤ) (h : (x : ℝ) < y) : (x : ℝ) + 1 ≤ y := by
    have l : x < y := by exact_mod_cast h
    exact_mod_cast (show x + 1 ≤ y by omega)
  rcases ok.bit i with hi|hi <;> rcases hb with h|h
  · linarith only [step a d (by linarith only [lt,hi,h,e,f]),hi,h,e,f]
  · have q := step a (d+1) (by push_cast; linarith only [lt,hi,h,e,f])
    push_cast at q
    linarith only [q,hi,h,e,f]
  · have q := step (a+1) d (by push_cast; linarith only [lt,hi,h,e,f])
    push_cast at q
    linarith only [q,hi,h,e,f]
  · linarith only [step a d (by linarith only [lt,hi,h,e,f]),hi,h,e,f]

lemma normalize (hv : ∀ i, v i ∅ = 0 ∧ has_binary_marginals (v i))
    (init : ∃ u, Legal v B u) :
    ∃ u, Legal v B u ∧ ∃ r : Fin n → ℕ, ∀ j, ¬ v j (B j) - u j = 0 →
      ∃ i, v i (B j) - u i = v j (B j) - u j ∧ r i < r j := by
  classical
  let zeros := fun u : Fin n → ℝ => univ.filter fun j => v j (B j) - u j = 0
  let F := univ.filter fun S : Finset (Fin n) => ∃ u, Legal v B u ∧ zeros u = S
  have mem (u) (legal : Legal v B u) : zeros u ∈ F :=
    mem_filter.mpr ⟨mem_univ _,u,legal,rfl⟩
  obtain ⟨w,hw⟩ := init
  obtain ⟨Z,hZ,high⟩ := exists_max_image F card ⟨_,mem w hw⟩
  obtain ⟨u,ok,rfl⟩ := (mem_filter.mp hZ).2
  refine ⟨u,ok,Charity.rank (fun j => v j (B j) - u j = 0)
    (fun j i => v i (B j) - u i = v j (B j) - u j) ?_⟩
  intro S non pos
  by_contra no
  let y := fun j => if j ∈ S then u j + 1 else u j
  have inc (i) : u i ≤ y i := by unfold y; split <;> linarith
  have zero (j) (js : j ∈ S) : v j (B j) - y j = 0 := by
    have one := (ok.bit j).resolve_left (pos j js)
    rw [show y j = u j + 1 from if_pos js]
    linarith only [one]
  have next : Legal v B y := by
    constructor
    · intro j
      by_cases h : j ∈ S
      · exact Or.inl (zero j h)
      simpa only [y,if_neg h] using ok.bit j
    · intro i j
      by_cases hj : j ∈ S
      · by_cases hi : i ∈ S
        · simp only [y,if_pos hi,if_pos hj]
          linarith only [ok.clears i j]
        have ne : v i (B j) - u i ≠ v j (B j) - u j :=
          fun eq => no ⟨j,hj,i,hi,eq⟩
        have l := gap hv ok i (B j) (ok.bit j) (lt_of_le_of_ne (ok.clears i j) ne)
        simp only [y,if_pos hj,if_neg hi]
        linarith only [l]
      rw [show y j = u j from if_neg hj]
      linarith only [ok.clears i j,inc i]
    · intro j hj
      obtain ⟨g,hg,low⟩ := ok.hide j hj
      exact ⟨g,hg,fun i => (low i).trans (inc i)⟩
  have st : zeros u ⊂ zeros y := by
    constructor
    · intro j hj
      have e := (mem_filter.mp hj).2
      have js : j ∉ S := fun a => pos j a e
      exact mem_filter.mpr ⟨mem_univ _,by simpa only [y,if_neg js] using e⟩
    intro back
    obtain ⟨j,hj⟩ := non
    exact pos j hj (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ _,zero j hj⟩))).2
  exact (card_lt_card st).not_ge (high _ (mem y next))

lemma winner (hv : ∀ i, v i ∅ = 0 ∧ has_binary_marginals (v i))
    (ok : Legal v B u) (j) (hj : v j (B j) - u j = 0)
    (g) (hg : g ∉ B j) :
    ∃ a, v a (B j) - u a = 0 ∧ Bit (v a (insert g (B j)) - u a) ∧
      ∀ i, v i (insert g (B j)) - u i ≤ v a (insert g (B j)) - u a := by
  have bound (i) : v i (B j) - u i ≤ 0 := (ok.clears i j).trans hj.le
  by_cases high : ∃ i, 0 < v i (insert g (B j)) - u i
  · obtain ⟨a,h⟩ := high
    have inc : v a (insert g (B j)) = v a (B j) + 1 := by
      rcases (hv a).2 _ g hg with e|e
      · linarith only [h,e,bound a]
      exact e
    have tight : v a (B j) - u a = 0 := by
      apply (bound a).eq_or_lt.resolve_right
      intro p
      have t := gap hv ok a (B j) (show Bit 0 from Or.inl rfl) p
      linarith only [t,h,inc]
    refine ⟨a,tight,Or.inr (by linarith only [tight,inc]),?_⟩
    intro i
    rcases (hv i).2 _ g hg with e|e <;> linarith only [bound i,e,tight,inc]
  push Not at high
  have stay : v j (insert g (B j)) - u j = 0 := by
    rcases (hv j).2 _ g hg with e|e <;> linarith only [high j,hj,e]
  exact ⟨j,hj,Or.inl stay,fun i => (high i).trans stay.ge⟩

lemma step (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ has_binary_marginals (v i))
    (init : ∃ u, Legal v B u) (g : Fin m) (free : ∀ j, g ∉ B j) :
    ∃ (b : Fin n) (π : Equiv.Perm (Fin n)) (C : Menu n m),
      (∀ j, C (π j) = if j = b then insert g (B j) else B j) ∧ ∃ u, Legal v C u := by
  classical
  obtain ⟨u,ok,r,down⟩ := normalize hv init
  let Z := fun j => v j (B j) - u j = 0
  have arr (j) : ∃ a, (v a (B j) - u a = v j (B j) - u j) ∧
      (¬ Z j → r a < r j) ∧ (Z j →
        Bit (v a (insert g (B j)) - u a) ∧
        ∀ i, v i (insert g (B j)) - u i ≤ v a (insert g (B j)) - u a) := by
    by_cases e : Z j
    · obtain ⟨a,old,new⟩ := winner hv ok j e g (free j)
      exact ⟨a,old.trans (Eq.symm e),fun h => (h e).elim,fun _ => new⟩
    obtain ⟨a,eq,d⟩ := down j e
    exact ⟨a,eq,fun _ => d,fun h => (e h).elim⟩
  choose f tight lo offer using arr
  obtain ⟨s,π,⟨b,bs,bz⟩,yes,no⟩ := Charity.rotate hn Z r f lo
  let D := fun j => if j = b then insert g (B j) else B j
  let C := fun i => D (π.symm i)
  have cp (j) : C (π j) = D j := by simp [C]
  have cb : C (π b) = insert g (B b) := by simp [cp,D]
  have rest (j) (ne : j ≠ b) : C (π j) = B j := by simp [cp,D,ne]
  have price (j) : v (π j) (B j) - u (π j) = v j (B j) - u j := by
    by_cases h : j ∈ s
    · rw [yes j h]; exact tight j
    rw [no j h]
  refine ⟨b,π,C,cp,u,?_,?_,?_⟩
  · intro k
    obtain ⟨j,rfl⟩ := π.surjective k
    by_cases e : j = b
    · subst j; rw [cb,yes b bs]; exact (offer b bz).1
    rw [rest j e,price]
    exact ok.bit j
  · intro i k
    obtain ⟨j,rfl⟩ := π.surjective k
    by_cases e : j = b
    · subst j; rw [cb,yes b bs]; exact (offer b bz).2 i
    rw [rest j e,price]
    exact ok.clears i j
  · intro k
    obtain ⟨j,rfl⟩ := π.surjective k
    by_cases e : j = b
    · subst j; rw [cb]
      intro _
      refine ⟨g,mem_insert_self _ _,fun i => ?_⟩
      rw [erase_insert (free b)]
      exact sub_nonpos.mp ((ok.clears i b).trans (le_of_eq bz))
    rw [rest _ e]
    exact ok.hide j

lemma assemble (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ has_binary_marginals (v i))
    (T : Finset (Fin m)) :
    ∃ B : Menu n m, Charity.Apart B ∧ (∀ x, x ∈ T ↔ ∃ j, x ∈ B j) ∧ ∃ u, Legal v B u := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅,fun _ _ _ => by simp,by simp,fun _ => 0,?_,?_,?_⟩
    · intro j; exact Or.inl (by simp [(hv j).1])
    · intro i j; simp [(hv i).1,(hv j).1]
    · intro j; simp
  | @insert g T h ih =>
    obtain ⟨B,d,cover,legal⟩ := ih
    have free (i) : g ∉ B i := fun e => h ((cover g).mpr ⟨i,e⟩)
    obtain ⟨b,π,C,cp,next⟩ := step hn hv legal g free
    have test (j x) : x ∈ C (π j) ↔ (x = g ∧ j = b) ∨ x ∈ B j := by
      rw [cp]
      by_cases e : j = b <;> simp [e]
    refine ⟨C,?_,?_,next⟩
    · intro i j ne
      obtain ⟨a,rfl⟩ := π.surjective i
      obtain ⟨c,rfl⟩ := π.surjective j
      have ac : a ≠ c := fun h => ne (congrArg π h)
      refine disjoint_left.mpr ?_
      intro x hx hy
      rcases (test a x).mp hx with ⟨rfl,e⟩|ha
      · rcases (test c _).mp hy with ⟨_,f⟩|hc
        · exact ac (e.trans f.symm)
        exact free c hc
      rcases (test c _).mp hy with ⟨rfl,_⟩|hc
      · exact free a ha
      exact disjoint_left.mp (d a c ac) ha hc
    · intro x
      rw [mem_insert,cover]
      constructor
      · rintro (rfl|⟨i,hi⟩)
        · exact ⟨π b,(test _ _).mpr (.inl ⟨rfl,rfl⟩)⟩
        exact ⟨π i,(test _ _).mpr (.inr hi)⟩
      rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := π.surjective i
      exact ((test _ _).mp hi).imp And.left (fun a => ⟨j,a⟩)

end BinaryMarket

open BinaryMarket Finset

theorem binary_marginals_ef1_unit_subsidies {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ has_binary_marginals (v i)) :
    ∃ (A : Fin m → Fin n) (p : Fin n → ℝ), allocation_is_ef1 v A ∧
      (∀ i, p i = 0 ∨ p i = 1) ∧
      (∀ i j, v i (allocation_bundle A j) + p j ≤ v i (allocation_bundle A i) + p i) ∧
      ∀ j, (allocation_bundle A j).Nonempty →
        ∃ g ∈ allocation_bundle A j, ∀ i,
          v i ((allocation_bundle A j).erase g) + 1 ≤ v i (allocation_bundle A i) + p i := by
  classical
  obtain ⟨B,d,cover,u,ok⟩ := assemble hn hv univ
  choose A ha using (fun x => (cover x).mp (mem_univ x))
  have fiber (i) : allocation_bundle A i = B i := by
    ext x
    constructor
    · intro e; exact (mem_filter.mp e).2 ▸ ha x
    intro hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra ne
    exact disjoint_left.mp (d _ _ ne) (ha x) hx
  let p := fun i => 1 - (v i (B i) - u i)
  have bit (i) : p i = 0 ∨ p i = 1 := by
    unfold p
    rcases ok.bit i with e|e <;> simp [e]
  have low (i) : u i ≤ v i (B i) := by
    rcases ok.bit i with e|e <;> linarith only [e]
  have high (i) : 0 ≤ v i (B i) := by
    induction B i using Finset.induction_on with
    | empty => exact (hv i).1.ge
    | @insert g S h ih => rcases (hv i).2 S g h with e|e <;> linarith only [e,ih]
  refine ⟨A,p,?_,bit,?_,?_⟩
  · intro i j
    rw [fiber,fiber]
    rcases (B j).eq_empty_or_nonempty with e|non
    · left; rw [e,(hv i).1]; exact high i
    obtain ⟨g,mem,h⟩ := ok.hide j non
    exact Or.inr ⟨g,mem,(h i).trans (low i)⟩
  · intro i j
    rw [fiber,fiber]
    unfold p
    linarith only [ok.clears i j]
  · intro j
    rw [fiber]
    intro non
    obtain ⟨g,mem,h⟩ := ok.hide j non
    refine ⟨g,mem,fun i => ?_⟩
    rw [fiber]
    unfold p
    linarith only [h i]
