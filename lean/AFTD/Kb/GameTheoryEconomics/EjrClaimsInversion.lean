import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrClaimsSeed
import AFTD.Kb.GameTheoryEconomics.EjrClaimsCompletion

/-!
# ejr_claims_inversion

Topic: social_choice   Node: 408620a04aa9

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

If a finite system of claims cannot be realized, there is a chain of at least two steps. Each step joins members of an allowed test family and increases the charge strictly. Label size increases on the first step and deadline decreases on the last step.
-/

namespace EJRSchedule
open Finset EJRBarrier
variable {J : Type} [Fintype J] [DecidableEq J] {m : ℕ}
def link (P : Claims J m) (i j : J) : Prop :=
  near P i j ∧ P.rate i < P.rate j

def rising (P : Claims J m) (j : J) : Prop :=
  ∃ a b, link P a b ∧ (P.T a).card < (P.T b).card ∧ Relation.ReflTransGen (link P) b j

lemma restrict (P : Claims J m) {F} (hf : P.test F)
    {i j : J} (fi : i ∈ F) (fj : j ∈ F) : near P i j := ⟨F,hf,fi,fj⟩

lemma alone (P : Claims J m) (i : J) : near P i i := by
  obtain ⟨F,h,f⟩ := P.real i
  exact ⟨F,h,f,f⟩

def picks (P : Claims J m) (A M : Finset J) : Prop :=
  A ⊆ M ∧
  (∀ F, P.test F → ∀ i ∈ A, i ∈ F → ∀ j ∈ A, j ∈ F → i = j) ∧
  (∀ j ∈ M, ∃ i ∈ A, near P i j ∧ P.rate i ≤ P.rate j ∧ (P.T j).card ≤ (P.T i).card)

lemma harvest (P : Claims J m) (M : Finset J)
    (ok : ∀ j ∈ M, ¬rising P j) : ∃ A, picks P A M := by
  classical
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases ne : M.Nonempty
    case neg => exact ⟨∅,empty_subset _,by simp,fun _ h => False.elim (ne ⟨_,h⟩)⟩
    obtain ⟨a,ha,low⟩ := exists_min_image M (P.rate) ne
    let H := M.filter fun i => P.rate i = P.rate a
    obtain ⟨i,hi,high⟩ := exists_max_image H (fun i => (P.T i).card) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    obtain ⟨im,eq⟩ := mem_filter.mp hi
    let R := M.filter fun j => ¬near P i j
    have sub : R ⊆ M := filter_subset _ _
    have lt : R ⊂ M :=
      ⟨sub,fun s => (mem_filter.mp (s im)).2 (alone P i)⟩
    obtain ⟨A,s,h,b⟩ := ih R lt (fun u p => ok u (sub p))
    refine ⟨insert i A,insert_subset im (s.trans sub),?_,?_⟩
    · intro F hf j ja fj u ua fu
      rcases mem_insert.mp ja with ji|ja <;> rcases mem_insert.mp ua with ui|ua
      · exact ji.trans ui.symm
      · subst j
        exact ((mem_filter.mp (s ua)).2 (restrict P hf fj fu)).elim
      · subst u
        exact ((mem_filter.mp (s ja)).2 (restrict P hf fu fj)).elim
      exact h F hf j ja fj u ua fu
    intro j jm
    by_cases comp : near P i j
    · have le := eq.le.trans (low j jm)
      refine ⟨i,mem_insert_self _ _,comp,le,?_⟩
      rcases le.eq_or_lt with e|p
      · exact high j (mem_filter.mpr ⟨jm,e.symm.trans eq⟩)
      exact le_of_not_gt fun r => ok j jm ⟨i,j,⟨comp,p⟩,r,Relation.ReflTransGen.refl⟩
    obtain ⟨u,ua,rest⟩ := b j (mem_filter.mpr ⟨jm,comp⟩)
    exact ⟨u,mem_insert_of_mem ua,rest⟩

end EJRSchedule

open Finset EJRBarrier EJRSchedule

theorem ejr_claims_inversion {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (P : Claims J m) (bad : ¬realizes P) :
    ∃ a b i j : J, link P a b ∧ (P.T a).card < (P.T b).card ∧
      Relation.ReflTransGen (link P) b i ∧ link P i j ∧ (P.due j) < (P.due i) := by
  classical
  let M := univ.filter fun j => ¬rising P j
  let L := univ.filter (rising P)
  obtain ⟨A,s,h,p⟩ := harvest P M (fun j hj => (mem_filter.mp hj).2)
  have init : seed P A L := by
    refine ⟨h,?_,?_⟩
    · intro j jl
      exact p j (mem_filter.mpr ⟨mem_univ _,fun r => jl (mem_filter.mpr ⟨mem_univ _,r⟩)⟩)
    intro F hf i ia fi j jl fj
    apply le_of_not_gt
    intro lt
    obtain ⟨a,b,ab,rise,path⟩ := (mem_filter.mp jl).2
    exact (mem_filter.mp (s ia)).2 ⟨a,b,ab,rise,path.tail ⟨restrict P hf fj fi,lt⟩⟩
  by_contra no
  apply bad
  apply ejr_claims_seed P A L init
  intro j jl i il F hf fj fi drop
  apply le_of_not_gt
  intro lt
  obtain ⟨a,b,ab,rise,path⟩ := (mem_filter.mp il).2
  exact no ⟨a,b,i,j,ab,rise,path,⟨restrict P hf fi fj,lt⟩,drop⟩
