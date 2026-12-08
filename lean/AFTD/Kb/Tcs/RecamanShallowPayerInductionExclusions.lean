import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanRigidPeeling
import AFTD.Kb.Tcs.RecamanShallowTaggedFactorExclusions
import AFTD.Kb.Tcs.RecamanDeepTwoVacancyWordCertificate
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.C

/-!
# recaman_shallow_payer_induction_exclusions

Topic: combinatorics   Node: 54f9baa09318

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The small-window classification and the finite forbidden factors are internal reductions.

Thirty-one explicit marked sign patterns are impossible inside a walk tagged by the descents already assigned to shallow witnesses. A dash in a pattern accepts either kind of descent.
-/

namespace RecamanPayerRaw
open ShallowTag ShallowFrontier RecamanPairSearch
set_option maxRecDepth 16384

def forbidden : List String := [
  "P--",
  "P++-",
  "P-++++++",
  "P-+++++-",
  "P-++++--",
  "P-+++--++++-",
  "P-+++--+++--",
  "P+---",
  "P-+--",
  "P+P",
  "P+-+---",
  "P+-++-P",
  "P+-+P",
  "P+--+--",
  "P-++---",
  "P-+-+--",
  "P+-++-+-",
  "P-+++-++",
  "P-+++---",
  "P+-+-+---",
  "P-+++-+-P",
  "P-+-+-+--",
  "P+--+++---",
  "P-++-+++-+",
  "P-+++-+-+-P",
  "P-++--+++---",
  "P-+-+++-+---",
  "P+--+++-+-+-P",
  "P-++--++++-+-+",
  "P-+-+++-+-+---",
  "P-+-++-+++-+-+"]

def direct (p : String) : Bool :=
  (List.range (p.length+1)).any fun k => schema ⟨p,k⟩

def certified (p : String) : Bool :=
  direct p || ((p.toList[0]? == some 'P' && noFirstHit (bits p.toList)) &&
    (direct (p.push '+') && direct (p.push '-')))

theorem certs : forbidden.all certified = true := by
  set_option maxHeartbeats 0 in decide +kernel

theorem direct_excludes {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bd : a+n≤ N) (p : String) (hp : direct p=true) :
    matchesPattern p.toList (tags u a n)=false := by
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hp
  exact exclude_rule u hu a n bd ⟨p,k⟩ hk

theorem raw_excludes {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bd : a+n ≤ N) (p : String) (hp : p∈forbidden) :
    matchesPattern p.toList (tags u a n)=false := by
  have hc := List.all_eq_true.mp certs p hp
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · exact direct_excludes u hu a n bd p h
  obtain ⟨old,exts⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨starts,miss⟩ := Bool.and_eq_true_iff.mp old
  obtain ⟨up,down⟩ := Bool.and_eq_true_iff.mp exts
  apply Bool.eq_false_iff.mpr
  intro yes
  by_cases last : a+n=N
  · have first := matches_paid yes 0 (beq_iff_eq.mp starts)
    have allMiss : noFirstHit (bits (tags u a n))=true := (matches_bits yes) ▸ miss
    have pen : pending (tags u a n)=true := by
      apply List.any_eq_true.mpr
      exact ⟨_,(List.mem_tails _ _).mpr (List.suffix_refl _),
        Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr first,allMiss⟩⟩
    rw [terminal_not_pending u hu a n last] at pen
    contradiction
  · let c := tag u (a+n)
    have mx : a+(n+1)≤ N := by omega
    have cg : c∈ShallowTag.alphabet := tags_alpha u (a+n) 1 c (by simp [c,tags_one])
    have impossible (x : Char) (hcert : direct (p.push x)=true) (matchC : letterMatches x c=true) : False := by
      have no := direct_excludes u hu a (n+1) mx (p.push x) hcert
      have one : matchesPattern [x] [c]=true := by simp [matchesPattern,matchC]
      have both := match_append yes one
      rw [String.toList_push,tags_add,tags_one] at no
      change matchesPattern (p.toList++[x]) (tags u a n++[c])=false at no
      rw [both] at no
      contradiction
    simp only [ShallowTag.alphabet,List.mem_cons,List.not_mem_nil,or_false] at cg
    rcases cg with h|h|h
    · exact impossible '-' down (by rw [h]; decide)
    · exact impossible '+' up (by rw [h]; decide)
    · exact impossible '-' down (by rw [h]; decide)

end RecamanPayerRaw

theorem recaman_shallow_payer_induction_exclusions {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bd : a+n≤ N) (p : String) (hp : p∈([
  "P--",
  "P++-",
  "P-++++++",
  "P-+++++-",
  "P-++++--",
  "P-+++--++++-",
  "P-+++--+++--",
  "P+---",
  "P-+--",
  "P+P",
  "P+-+---",
  "P+-++-P",
  "P+-+P",
  "P+--+--",
  "P-++---",
  "P-+-+--",
  "P+-++-+-",
  "P-+++-++",
  "P-+++---",
  "P+-+-+---",
  "P-+++-+-P",
  "P-+-+-+--",
  "P+--+++---",
  "P-++-+++-+",
  "P-+++-+-+-P",
  "P-++--+++---",
  "P-+-+++-+---",
  "P+--+++-+-+-P",
  "P-++--++++-+-+",
  "P-+-+++-+-+---",
  "P-+-++-+++-+-+"] : List String)) :
    ShallowTag.matchesPattern p.toList (ShallowTag.tags u a n)=false := by exact RecamanPayerRaw.raw_excludes u hu a n bd p hp
