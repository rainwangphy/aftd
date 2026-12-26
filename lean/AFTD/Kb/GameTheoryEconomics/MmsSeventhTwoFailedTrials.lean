import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_seventh_two_failed_trials

Topic: fair_division   Node: 7a0d4cb7d158

Provenance: helper lemma. OP-4106, IN-2833. Private opening points of the game in mms_single_deletion_orientation. Local bid responses for subadditive_one_seventh_mms. See state/campaigns/subadditive_one_seventh_mms/response.md and arXiv:2612.31277 §3.

With a monotone winning family, losing pairs and no seven-set losing cover, take any three boards covering the universe on which one cannot force a win playing second. Each board has a private point such that the three points together win. Any fourth board that together with the first board and either of the other two covers the universe must win moving second.
-/

set_option maxHeartbeats 1400000
namespace MmsSeventhOpenings
open Finset
variable {α : Type} [DecidableEq α] {W : Finset α → Prop}

def hole (W : Finset α → Prop) (U : Finset α) (a : α) : Prop :=
  ∃ A B, ¬ W A ∧ ¬ W B ∧ ∀ x ∈ U, x = a ∨ x ∈ A ∨ x ∈ B

lemma denial (m : Monotone W) (z : α) (U : Finset α)
    (h : ¬ MmsPicking.play U W false) : ∃ a, hole W U a := by
  by_cases n : U.Nonempty
  · rw [MmsPicking.second n] at h
    push Not at h
    obtain ⟨a,_,k⟩ := h
    have b : ¬ ∀ S ⊆ U.erase a, W S ∨ W (U.erase a \ S) := fun t => k (MmsPicking.start m t)
    push Not at b
    obtain ⟨A,_,p,q⟩ := b
    refine ⟨a,A,_,p,q,?_⟩
    intro x hx
    by_cases xa : x = a
    · exact .inl xa
    by_cases alt : x ∈ A
    · exact .inr (.inl alt)
    exact .inr (.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨xa,hx⟩,alt⟩))
  have lose := mt (MmsPicking.finish n false).mpr h
  exact ⟨z,∅,∅,lose,lose,fun x hx => (n ⟨x,hx⟩).elim⟩

omit [DecidableEq α] in
lemma avoid_six (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ z, ∀ j, z ∉ f j)
    (A B C D E F V : Finset α)
    (a : ¬ W A) (b : ¬ W B) (c : ¬ W C) (d : ¬ W D) (e : ¬ W E) (f : ¬ W F) (v : ¬ W V) :
    ∃ x, x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ D ∧ x ∉ E ∧ x ∉ F ∧ x ∉ V := by
  obtain ⟨x,hx⟩ := rank ![A,B,C,D,E,F,V] (by
    intro i
    fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e | exact f | exact v)
  exact ⟨x,hx 0,hx 1,hx 2,hx 3,hx 4,hx 5,hx 6⟩

lemma isolate (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ z, ∀ j, z ∉ f j)
    (small : ∀ a b : α, ¬ W {a,b}) {U V T : Finset α} {a b c : α}
    (hu : hole W U a) (hv : hole W V b) (ht : hole W T c)
    (cov : ∀ x, x ∈ U ∨ x ∈ V ∨ x ∈ T) :
    (a ∈ U ∧ a ∉ V ∧ a ∉ T) ∧ W {a,b,c} := by
  obtain ⟨A,B,la,lb,sa⟩ := hu
  obtain ⟨C,D,lc,ld,sb⟩ := hv
  obtain ⟨E,F,le,lf,sc⟩ := ht
  have key (M : Finset α) (bad : ¬ W M) :
      ∃ x, x ∉ M ∧ (x ∈ U → x = a) ∧ (x ∈ V → x = b) ∧ (x ∈ T → x = c) := by
    obtain ⟨x,A',B',C',D',E',F',J⟩ := avoid_six rank _ _ _ _ _ _ _ la lb lc ld le lf bad
    exact ⟨x,J,fun t => (sa x t).resolve_right (not_or.mpr ⟨A',B'⟩),
      fun t => (sb x t).resolve_right (not_or.mpr ⟨C',D'⟩),
      fun t => (sc x t).resolve_right (not_or.mpr ⟨E',F'⟩)⟩
  constructor
  · obtain ⟨x,r,f,g,h⟩ := key _ (small b c)
    simp only [mem_insert,mem_singleton,not_or] at r
    have k : x ∉ V := fun t => r.1 (g t)
    have l : x ∉ T := fun t => r.2 (h t)
    have u := (cov x).resolve_right (not_or.mpr ⟨k,l⟩)
    exact f u ▸ (show x ∈ U ∧ x ∉ V ∧ x ∉ T from ⟨u,k,l⟩)
  by_contra bad
  obtain ⟨x,r,f,g,h⟩ := key _ bad
  apply r
  simp only [mem_insert,mem_singleton]
  exact (cov x).imp f (Or.imp g h)
end MmsSeventhOpenings

open MmsSeventhOpenings

theorem mms_seventh_two_failed_trials {α : Type} [DecidableEq α]
    (W : Finset α → Prop) (m : Monotone W)
    (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ z, ∀ j, z ∉ f j)
    (small : ∀ a b : α, ¬ W {a,b})
    (K U V : Finset α)
    (bad : ¬ MmsPicking.play K W false) (u : ¬ MmsPicking.play U W false)
    (v : ¬ MmsPicking.play V W false) (cov : ∀ x, x ∈ K ∨ x ∈ U ∨ x ∈ V) :
    (∃ a ∈ K, ∃ b ∈ U, ∃ c ∈ V, W {a,b,c} ∧
      a ∉ U ∧ a ∉ V ∧ b ∉ K ∧ b ∉ V ∧ c ∉ K ∧ c ∉ U) ∧
    ∀ T : Finset α, (∀ x, x ∈ K ∨ x ∈ U ∨ x ∈ T) →
      (∀ x, x ∈ K ∨ x ∈ V ∨ x ∈ T) → MmsPicking.play T W false := by
  have emp : ¬ W ∅ := fun w => bad (by
      by_cases ne : K.Nonempty
      · exact (MmsPicking.second ne).mpr (fun _ _ => MmsPicking.start m
          (fun _ _ => .inl (m (Finset.empty_subset _) w)))
      exact (MmsPicking.finish ne false).mpr w)
  obtain ⟨z,_⟩ := rank (fun _ => ∅) (fun _ => emp)
  obtain ⟨a,ha⟩ := denial m z K bad
  obtain ⟨b,hb⟩ := denial m z U u
  obtain ⟨c,hc⟩ := denial m z V v
  obtain ⟨⟨ak,au,av⟩,w⟩ := isolate rank small ha hb hc cov
  obtain ⟨bu,bk,bv⟩ := (isolate rank small hb ha hc (fun x => by specialize cov x; tauto)).1
  obtain ⟨cv,ck,cu⟩ := (isolate rank small hc ha hb (fun x => by specialize cov x; tauto)).1
  refine ⟨⟨a,ak,b,bu,c,cv,w,au,av,bk,bv,ck,cu⟩,?_⟩
  intro T h k
  by_contra lose
  obtain ⟨d,hd⟩ := denial m z T lose
  have bt := (isolate rank small hb ha hd (fun x => by specialize h x; tauto)).1.2.2
  exact (k b).elim bk (fun q => q.elim bv bt)
