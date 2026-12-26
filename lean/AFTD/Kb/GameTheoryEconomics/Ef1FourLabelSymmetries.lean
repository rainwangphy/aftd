import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLabelCriterion

/-!
# ef1_four_label_symmetries

Topic: fair_division   Node: 6b4a1ea27676

Provenance: helper lemma. Step toward ef1_arbitrary_valuations_four_agents (OP-4560), extending the local argument of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf, §4 to four agents.

Fix an involution of four slots without fixed points. There is a popular vote rule with the common missing-label property of ef1_four_label_criterion which commutes with all slot permutations preserving the involution. On a two-against-two tie it chooses the side containing voter zero exactly if the two slots are partners. With injective votes it picks voter zero’s vote. No popular rule with the common missing-label property commutes with every slot permutation.
-/

namespace FourVotes
open Finset
variable {w : Vote} {p q : Fin 4} {J : Fin 4 → Fin 4}

lemma second (hp : Popular w p) (hq : Popular w q) (hne : p ≠ q) :
    voters w q = (voters w p)ᶜ := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    exact mem_compl.mpr fun hi' => hne ((mem_voters.mp hi').symm.trans (mem_voters.mp hi))
  · unfold Popular at hp hq
    rw [card_compl,Fintype.card_fin]
    omega

lemma dichotomy (hp : Popular w p) (hq : Popular w q) (hne : p ≠ q) (i : Fin 4) :
    w i = q ↔ w i ≠ p := by
  rw [← mem_voters,second hp hq hne,mem_compl,mem_voters]

lemma unique_other (hp : Popular w p) (hq : Popular w q) (hne : p ≠ q)
    {r : Fin 4} (hr : Popular w r) (hne' : r ≠ p) : r = q := by
  obtain ⟨i,_,_,hi,_⟩ := pop_iff.mp hr
  exact hi.symm.trans ((dichotomy hp hq hne i).mpr (hi ▸ hne' : w i ≠ p))

def Correct (J : Fin 4 → Fin 4) (w : Vote) (p : Fin 4) :=
  (Function.Injective w → p = w 0) ∧
  (¬ Function.Injective w → Popular w p ∧
    ∀ q, q ≠ p → Popular w q → (w 0 = p ↔ J p = q))

lemma partners (hj : Function.Involutive J) (hp : Popular w p) (hq : Popular w q)
    (hne : p ≠ q) : (w 0 = q ↔ J q = p) ↔ ¬ (w 0 = p ↔ J p = q) := by
  rw [dichotomy hp hq hne,show J q = p ↔ J p = q from
    ⟨fun h => h ▸ hj q,fun h => h ▸ hj p⟩]
  tauto

lemma correct_unique (hj : Function.Involutive J) {p q : Fin 4} (hp : Correct J w p)
    (hq : Correct J w q) : p = q := by
  by_cases h : Function.Injective w
  · exact (hp.1 h).trans (hq.1 h).symm
  by_contra he
  obtain ⟨ap,bp⟩ := hp.2 h
  obtain ⟨aq,bq⟩ := hq.2 h
  exact ((partners hj ap aq he).mp (bq _ he ap)) (bp _ (Ne.symm he) aq)

lemma correct_exists (hj : Function.Involutive J) (w : Vote) : ∃ p, Correct J w p := by
  by_cases h : Function.Injective w
  · exact ⟨w 0,fun _ => rfl,fun hn => (hn h).elim⟩
  have hs : ∃ p, Popular w p := by
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,he,hn⟩ := h
    exact ⟨_,pop_iff.mpr ⟨i,j,hn,he,rfl⟩⟩
  obtain ⟨p,hp⟩ := hs
  by_cases ok : ∀ q, q ≠ p → Popular w q → (w 0 = p ↔ J p = q)
  · exact ⟨p,fun hi => (h hi).elim,fun _ => ⟨hp,ok⟩⟩
  simp only [not_forall, _root_.not_imp] at ok
  obtain ⟨q,hq,ha,hb⟩ := ok
  refine ⟨q,fun hi => (h hi).elim,fun _ => ⟨ha,?_⟩⟩
  intro r hr hc
  rw [unique_other ha hp hq hc hr]
  exact (partners hj hp ha hq.symm).mpr hb

lemma reindex (e : Equiv.Perm (Fin 4)) (p : Fin 4) :
    Popular (e ∘ w) (e p) ↔ Popular w p := by
  simp only [pop_iff,Function.comp_apply,Equiv.apply_eq_iff_eq]

lemma partner_rule (hj : Function.Involutive J) (hfix : ∀ p, J p ≠ p) :
    ∃ L : Rule, Selects L ∧ Star L ∧ (∀ w, Correct J w (L w)) ∧
      ∀ e : Equiv.Perm (Fin 4), (∀ p, e (J p) = J (e p)) →
        ∀ w : Vote, L (e ∘ w) = e (L w) := by
  choose L hl using correct_exists hj
  refine ⟨L, fun w h => ((hl w).2 h).1,?_,hl,?_⟩
  · intro S hS s
    have valid (t) (ht : t ≠ s) (he : (0 : Fin 4) ∈ S ↔ J s = t) :
        L (split S s t) = s := by
      have hs := split_pop hS s t
      have hst : split S s t 0 = s ↔ (0 : Fin 4) ∈ S := by
        by_cases h : (0 : Fin 4) ∈ S <;> simp [split,h,ht]
      refine correct_unique hj (hl _) ⟨fun h => (no_inj hs h).elim,fun _ => ⟨hs,?_⟩⟩
      intro r hr ha
      obtain ⟨i,_,_,hi,_⟩ := pop_iff.mp ha
      unfold split at hi
      split at hi
      · exact (hr hi.symm).elim
      rw [← hi]
      exact hst.trans he
    by_cases h : (0 : Fin 4) ∈ S
    · exact ⟨J s,hfix s,valid _ (hfix s) (iff_of_true h rfl)⟩
    have hne : ∃ t : Fin 4, t ≠ s ∧ t ≠ J s := by
      by_contra! hf
      have hu : (univ : Finset (Fin 4)) ⊆ {s,J s} := by
        intro t _
        by_cases he : t = s
        · simp [he]
        · simp [hf t he]
      have hcard := card_le_card hu
      simp [Ne.symm (hfix s)] at hcard
    obtain ⟨t,ht,ht'⟩ := hne
    exact ⟨t,ht,valid _ ht (iff_of_false h ht'.symm)⟩
  · intro e he w
    apply correct_unique hj (hl _)
    have hi : Function.Injective (e ∘ w) ↔ Function.Injective w :=
      ⟨fun h _ _ hh => h (congrArg e hh),fun h => e.injective.comp h⟩
    refine ⟨fun h => congrArg e ((hl _).1 (hi.mp h)),fun h => ?_⟩
    obtain ⟨hp,hq⟩ := (hl w).2 (mt hi.mpr h)
    refine ⟨(reindex e _).mpr hp,?_⟩
    intro q hne hpop
    obtain ⟨t,rfl⟩ := e.surjective q
    rw [Function.comp_apply, ← he, e.injective.eq_iff, e.injective.eq_iff]
    exact hq t (mt (congrArg e) hne) ((reindex e t).mp hpop)

lemma impossible (L : Rule) (hs : Star L)
    (he : ∀ (e : Equiv.Perm (Fin 4)) (w : Vote), L (e ∘ w) = e (L w)) : False := by
  let S : Finset (Fin 4) := {0,1}
  have hS : S.card = 2 := by decide
  obtain ⟨t,ht,h1⟩ := hs S hS 0
  obtain ⟨u,hu,h2⟩ := hs Sᶜ (by simp [card_compl,hS]) 0
  let e := (Equiv.swap t u).trans (Equiv.swap (0 : Fin 4) u)
  have he0 : e 0 = u := by simp [e,Equiv.swap_apply_def,ht.symm,hu.symm]
  have het : e t = 0 := by simp [e]
  have heq : e ∘ split S 0 t = split Sᶜ 0 u := by
    funext i
    by_cases h : i ∈ S <;> simp [split,h,he0,het]
  have hz := he e (split S 0 t)
  rw [heq,h1,h2,he0] at hz
  exact hu hz.symm
end FourVotes

open FourVotes in
theorem ef1_four_label_symmetries (J : Fin 4 → Fin 4) (hj : Function.Involutive J)
    (hfix : ∀ p, J p ≠ p) :
    (∃ L : Rule, Selects L ∧ Local L ∧ (∀ w, Correct J w (L w)) ∧
      ∀ e : Equiv.Perm (Fin 4), (∀ p, e (J p) = J (e p)) →
        ∀ w : Vote, L (e ∘ w) = e (L w)) ∧
    ¬ ∃ L : Rule, Selects L ∧ Local L ∧
      ∀ (e : Equiv.Perm (Fin 4)) (w : Vote), L (e ∘ w) = e (L w) := by
  obtain ⟨L,hp,hs,hc,he⟩ := partner_rule hj hfix
  refine ⟨⟨L,hp,(ef1_four_label_criterion L hp).mpr hs,hc,he⟩,?_⟩
  rintro ⟨l,ha,hb,hf⟩
  exact impossible l ((ef1_four_label_criterion l ha).mp hb) hf
