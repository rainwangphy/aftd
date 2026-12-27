import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSingleSupporter
import AFTD.Kb.GameTheoryEconomics.Ef1FourInactive
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedSoleLike
import AFTD.Kb.GameTheoryEconomics.Ef1FourResilient
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonPair
import AFTD.Kb.GameTheoryEconomics.Ef1FourPositiveUnion
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_four_three_eligible

Topic: fair_division   Node: 5258d8c20843

Provenance: helper lemma. For the six-item case of OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Auxiliary lemma of the singleton eligibility argument.

Suppose four agents on six items each rank all singletons and empty without ties. If exactly three items are a favorite singleton or above empty for someone, there is a complete EF1 allocation with at most one deletion total per comparison.
-/

namespace EfThree
open Ef1SmallPairs EfRepeat EfRich Finset
variable {v : Profile} {H : Finset Item} {u : Val} {a b c : Item} {i j : Agent}

/-- Two distinct eligible items cannot both qualify only as a favorite. -/
lemma bothActive (ne : u {b} ≠ u {c}) (hb : Eligible u b) (hc : Eligible u c) :
    u ∅ ≤ u {b} ∧ u ∅ ≤ u {c} := by
  rcases hb with hb|hb <;> rcases hc with hc|hc
  · exact ⟨hb,hc⟩
  · exact ⟨hb,hb.trans (hc b)⟩
  · exact ⟨hc.trans (hb c),hc⟩
  exact (ne (le_antisymm (hc b) (hb c))).elim

lemma classify (strict : ∀ x y, x ≠ y → u {x} ≠ u {y}) (ne : u {a} ≠ u ∅)
    (ea : Eligible u a) :
    u ∅ < u {a} ∨ ((∀ x, u {x} ≤ u ∅) ∧ (∀ x, u {x} ≤ u {a}) ∧
      (∀ x, Eligible u x → x = a)) := by
  rcases lt_or_ge (u ∅) (u {a}) with g|g
  · exact Or.inl g
  have h : ∀ x, u {x} ≤ u {a} := Or.resolve_left ea (fun q => ne (le_antisymm g q))
  refine Or.inr ⟨fun x => (h x).trans g,h,?_⟩
  intro x ex
  by_contra e
  exact ne (le_antisymm g (bothActive (strict x a e) ex ea).2)

lemma remaining (hH : H.card = 3) (hc : c ∈ H) :
    ∃ a b, a ≠ b ∧ Rest a b c ∧ H = {c,a,b} := by
  have h : (H.erase c).card = 2 := by rw [card_erase_of_mem hc,hH]
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp h
  have ea := (mem_erase.mp (show a ∈ H.erase c by rw [e]; simp)).1
  have eb := (mem_erase.mp (show b ∈ H.erase c by rw [e]; simp)).1
  exact ⟨a,b,ab,⟨Ne.symm ea,Ne.symm eb⟩,by rw [← insert_erase hc,e]⟩

lemma complete (hH : H.card = 3) (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ x y z, Six a b c x y z ∧ x ∉ H ∧ y ∉ H ∧ z ∉ H := by
  have hu : (univ : Finset Item).card = 6 := by simp [Item]
  have h : (univ \ H).card = 3 := by rw [card_sdiff_of_subset (subset_univ _),hu,hH]
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp h
  have hx := (mem_sdiff.mp (show x ∈ univ \ H by rw [e]; simp)).2
  have hy := (mem_sdiff.mp (show y ∈ univ \ H by rw [e]; simp)).2
  have hz := (mem_sdiff.mp (show z ∈ univ \ H by rw [e]; simp)).2
  have diff {p q : Item} (hp : p ∈ H) (hq : q ∉ H) : p ≠ q := fun g => hq (g ▸ hp)
  exact ⟨x,y,z,⟨ab,ac,diff ha hx,diff ha hy,diff ha hz,bc,diff hb hx,diff hb hy,diff hb hz,
    diff hc hx,diff hc hy,diff hc hz,xy,xz,yz⟩,hx,hy,hz⟩

structure Failure (v : Profile) (H : Finset Item) : Prop where
  size : H.card = 3
  eligible : ∀ x, x ∈ H ↔ ∃ i, Eligible (v i) x
  strict : ∀ i x y, x ≠ y → v i {x} ≠ v i {y}
  no : ¬ Solution v

namespace Failure
variable (p : Failure v H)
include p

lemma low (i : Agent) (x : Item) (hx : x ∉ H) : v i {x} ≤ v i ∅ :=
  le_of_not_ge (fun g => hx ((p.eligible x).mpr ⟨i,Or.inl g⟩))

/-- If a mark loses every supporter when one observer is omitted, the other
three observers are confined to the two remaining marks. -/
lemma backup (i : Agent) (hc : c ∈ H) : ∃ j, j ≠ i ∧ Eligible (v j) c := by
  by_contra h
  obtain ⟨k,hk⟩ := (p.eligible c).mp hc
  have e : k = i := Classical.byContradiction fun ne => h ⟨k,ne,hk⟩
  subst k
  obtain ⟨a,b,ab,he,eq⟩ := remaining p.size hc
  apply p.no
  refine ef1_four_single_supporter ab he ((p.eligible a).mp (by rw [eq]; simp))
    ((p.eligible b).mp (by rw [eq]; simp)) hk ?_ ?_
  · intro j ji z hz ez
    have hm := (p.eligible z).mpr ⟨j,ez⟩
    have e : z = c := by simpa [eq,hz.1,hz.2] using hm
    exact h ⟨j,ji,e ▸ ez⟩
  intro z hz ne
  exact p.low i z (by simp [eq,hz.1,hz.2,ne])

/-- If only one observer is left for a pair of marks, both this observer
and the omitted one support both. The two others share a sole favorite. -/
lemma pair (ij : i ≠ j) (hb : b ∈ H) (hc : c ∈ H) (bc : b ≠ c)
    (only : ∀ k x, k ≠ i → (x = b ∨ x = c) → Eligible (v k) x → k = j) : False := by
  have both (x : Item) (hx : x ∈ H) (e : x = b ∨ x = c) :
      Eligible (v i) x ∧ Eligible (v j) x := by
    obtain ⟨k,ki,ek⟩ := p.backup i hx
    obtain ⟨l,lj,el⟩ := p.backup j hx
    have kj := only k x ki e ek
    have li : l = i := Classical.byContradiction fun g => lj (only l x g e el)
    exact ⟨li ▸ el,kj ▸ ek⟩
  have eb := both b hb (Or.inl rfl)
  have ec := both c hc (Or.inr rfl)
  have ht : ((H.erase b).erase c).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm bc,hc⟩),card_erase_of_mem hb,p.size]
  obtain ⟨a,eq⟩ := card_eq_one.mp ht
  have ha := mem_erase.mp (show a ∈ (H.erase b).erase c by rw [eq]; simp)
  obtain ⟨ab,ma⟩ := mem_erase.mp ha.2
  obtain ⟨x,y,z,t,hx,hy,hz⟩ := complete p.size ma hb hc ab ha.1 bc
  have one (k : Agent) (ki : k ≠ i) (kj : k ≠ j) : Lonely (v k) a := by
    intro w wa ew
    have wb : w ≠ b := fun g => kj (only k w ki (Or.inl g) ew)
    have wc : w ≠ c := fun g => kj (only k w ki (Or.inr g) ew)
    have mem : w ∈ (H.erase b).erase c :=
      mem_erase.mpr ⟨wc,mem_erase.mpr ⟨wb,(p.eligible w).mpr ⟨k,ew⟩⟩⟩
    exact wa (by simpa [eq] using mem)
  obtain ⟨A,ai,aj⟩ := (show ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j by decide +kernel) i j
  obtain ⟨B,s⟩ := nextAgent ai aj ij
  exact p.no (ef1_four_repeated_sole_like s.reserve t
    (EfSparse.apexOf (one A ai aj)) (EfSparse.apexOf (one B s.bd.symm s.cd.symm))
    (bothActive (p.strict i b c bc) eb.1 ec.1) (bothActive (p.strict j b c bc) eb.2 ec.2)
    (fun k => ⟨p.low k x hx,p.low k y hy,p.low k z hz⟩))

/-- Apply the finite matching criterion on the three marks after an omission. -/
lemma matched (i : Agent) :
    ∃ f : Item → Agent, Set.InjOn f H ∧ ∀ x ∈ H, f x ≠ i ∧ Eligible (v (f x)) x := by
  classical
  let F (x : ↥H) := univ.filter (fun j => j ≠ i ∧ Eligible (v j) x.val)
  have ins (s : Finset ↥H) (x : ↥H) (hx : x ∈ s) (j : Agent) (ji : j ≠ i)
      (e : Eligible (v j) x.val) : j ∈ s.biUnion F :=
    mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,ji,e⟩⟩
  suffices ∀ s : Finset ↥H, s.card ≤ (s.biUnion F).card by
    obtain ⟨q,inj,hq⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp this
    let f (x : Item) := if h : x ∈ H then q ⟨x,h⟩ else i
    refine ⟨f,?_,?_⟩
    · intro x hx y hy eq
      change x ∈ H at hx
      change y ∈ H at hy
      have h : q ⟨x,hx⟩ = q ⟨y,hy⟩ := by simpa only [f,dif_pos hx,dif_pos hy] using eq
      exact congrArg Subtype.val (inj h)
    intro x hx
    simpa only [f,dif_pos hx] using (mem_filter.mp (hq ⟨x,hx⟩)).2
  intro s
  by_contra! bad
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) bad)
  obtain ⟨k,ki,ek⟩ := p.backup i x.property
  have hk := ins s x hx k ki ek
  have hp := card_pos.mpr (show (s.biUnion F).Nonempty from ⟨k,hk⟩)
  have ht : Fintype.card ↥H = 3 := (Fintype.card_coe H).trans p.size
  have hs : s.card ≤ 3 := (card_le_univ s).trans_eq ht
  have sz : s.card = 2 ∨ s.card = 3 := by omega
  rcases sz with h2|h3
  · obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp h2
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (s.biUnion F).card = 1 by omega)
    have kj : k = j := by simpa [hj] using hk
    have ji : j ≠ i := kj ▸ ki
    apply p.pair (Ne.symm ji) b.property c.property (fun g => bc (Subtype.ext g))
    intro l z li e el
    rcases e with e|e
    · subst z
      simpa [hj] using ins s b (by rw [eq]; simp) l li el
    subst z
    simpa [hj] using ins s c (by rw [eq]; simp) l li el
  have hs' := eq_univ_of_card s (h3.trans ht.symm)
  have sub : univ.erase i ⊆ s.biUnion F := by
    intro j hj
    obtain ⟨z,hz⟩ := EfRich.top (v j)
    have mz := (p.eligible z).mpr ⟨j,Or.inr hz⟩
    exact ins s ⟨z,mz⟩ (by rw [hs']; exact mem_univ _) j (mem_erase.mp hj).1 (Or.inr hz)
  have hl := card_le_card sub
  have hu : (univ.erase i).card = 3 := by simpa [Agent] using card_erase_of_mem (mem_univ i)
  omega

end Failure
end EfThree

open EfRich Ef1SmallPairs in
theorem ef1_four_three_eligible (v : Fin 4 → Finset (Fin 6) → ℝ) (H : Finset (Fin 6))
    (hH : H.card = 3) (hE : ∀ x, x ∈ H ↔ ∃ i, Eligible (v i) x)
    (hS : ∀ i x y, x ≠ y → v i {x} ≠ v i {y}) (h0 : ∀ i x, v i {x} ≠ v i ∅) :
    Solution v := by
  by_contra no
  have p : EfThree.Failure v H := ⟨hH,hE,hS,no⟩
  have good := fun i x => EfThree.classify (u:=v i) (a:=x) (hS i) (h0 i x)
  apply no
  by_cases off : ∃ i, ∀ x, v i {x} ≤ v i ∅
  · exact ef1_four_inactive v H (fun i x => Eligible (v i) x) hH good
      (fun _ _ e => Or.inl e.le) p.low p.matched off
  apply ef1_four_resilient v H hH p.low
  intro i
  obtain ⟨f,inj,hf⟩ := p.matched i
  refine ⟨f,inj,?_⟩
  intro x hx
  obtain ⟨ne,e⟩ := hf x hx
  exact ⟨ne,(good (f x) x e).resolve_right (fun h => off ⟨f x,h.1⟩)⟩
