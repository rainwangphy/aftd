import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnCeiling
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_two_split_prices

Topic: fair_division   Node: 88905222b45b

Provenance: helper lemma. OP-3130, IN-2742. Step in the paired turn route in state/campaigns/exact_epmms_all_additive_goods.md. AFTD experiments 79306–79456. Compare arXiv:2612.06515 Section 6 on pairwise acceptance and arXiv:2612.28336 on the four-agent case.

Partition into B,X,S,T. Suppose a voter rejects X, cannot divide B with X into two approvals and prices T no higher than X. If the voter rejects S too then S has two positive price splits different even up to exchange of sides, and has at least three goods.
-/

open E3130 Finset
namespace E3130.Joint

lemma twoTiny {m : ℕ} {v : Fin m → ℝ} {S U W : Goods m}
    (nn : ∀ j, 0 ≤ v j) (s : S.card ≤ 2) (h : U ⊆ S) (k : W ⊆ S)
    (u : 0 < worth v U) (u' : 0 < worth v (S \ U))
    (w : 0 < worth v W) (w' : 0 < worth v (S \ W)) :
    worth v U = worth v W ∨ worth v U = worth v (S \ W) := by
  have pos {T : Goods m} (ht : 0 < worth v T) : 0 < T.card := by
    by_contra! z
    have e : T = ∅ := card_eq_zero.mp (by omega)
    simp [e,worth,additive_valuation] at ht
  have cu := pos u
  have cu' := pos u'
  have cw := pos w
  have cw' := pos w'
  have du := card_sdiff_of_subset h
  have dw := card_sdiff_of_subset k
  have one : U.card = 1 := by omega
  obtain ⟨j,ej⟩ := card_eq_one.mp one
  have js : j ∈ S := h (by simp [ej])
  by_cases jw : j ∈ W
  · have sub : U ⊆ W := by rw [ej]; exact singleton_subset_iff.mpr jw
    exact .inl (congrArg (worth v) (eq_of_subset_of_card_le sub (by omega)))
  have sub : U ⊆ S \ W := by
    rw [ej]
    exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨js,jw⟩)
  exact .inr (congrArg (worth v) (eq_of_subset_of_card_le sub (by omega)))

end E3130.Joint

set_option maxHeartbeats 2500000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a : Fin 4}
  {A B K L S T X Y : Goods m} {v : Fin m → ℝ}

def twoPrices (v : Fin m → ℝ) (S : Goods m) :=
  ∃ U ⊆ S, ∃ W ⊆ S, 0 < worth v U ∧ 0 < worth v (S \ U) ∧
    0 < worth v W ∧ 0 < worth v (S \ W) ∧
    worth v U ≠ worth v W ∧ worth v U ≠ worth v (S \ W)

lemma twoPrices.large (z : twoPrices v S) (nn : ∀ j, 0 ≤ v j) : 2 < S.card := by
  obtain ⟨U,h,W,k,t,l,f,g,p,q⟩ := z
  exact lt_of_not_ge fun r => (twoTiny nn r h k t l f g).elim p q

lemma triad (nn : ∀ j, 0 ≤ v j) (p : four K L S T)
    (kl : ok v K L) (ks : ¬ok v K S) (sl : ¬ok v S L) : twoPrices v S := by
  obtain ⟨P,ps,U,us,pu,pu'⟩ :=
    (epmms_failure_iff_double_split _ _ _ p.bc.dj).mp ks
  obtain ⟨W,ws,Q,qs,wq,wq'⟩ :=
    (epmms_failure_iff_double_split _ _ _ p.ab.bc.ab.dj).mp sl
  have no := fun f => (epmms_failure_iff_double_split v K L p.dj).mpr f kl
  have nz (D : Goods m) : 0 ≤ worth v D := sum_nonneg fun j _ => nn j
  have sm : worth v K < worth v S :=
    lt_of_not_ge fun z => ks (epmms_ok_of_value _ _ _ z p.bc.dj)
  have eqU := worth_diff v us
  have eqW := worth_diff v ws
  refine ⟨U,us,W,ws,(nz _).trans_lt pu,(nz _).trans_lt pu',?_,?_,?_,?_⟩
  · by_contra! z
    exact no ⟨∅,empty_subset _,Q,qs,by simpa [worth,additive_valuation] using
      ((nz _).trans_lt wq),by rw [sdiff_empty]; linarith only [sm,eqW,z,wq']⟩
  · by_contra! z
    exact no ⟨K,Subset.rfl,Q,qs,by linarith only [sm,eqW,z,wq],
      by simpa [worth,additive_valuation] using ((nz _).trans_lt wq')⟩
  · intro eq
    exact no ⟨P,ps,Q,qs,pu.trans (eq.trans_lt wq),
      by linarith only [eqU,eqW,pu',eq,wq']⟩
  intro eq
  exact no ⟨K \ P,sdiff_subset,Q,qs,by linarith only [eqU,eqW,pu',eq,wq],
    by rw [Finset.sdiff_sdiff_eq_self ps];exact pu.trans (eq.trans_lt wq')⟩

lemma rejectedPair (hu : ∀ k j, 0 ≤ u k j) (p : four K L S T)
    (kl : ok (u a) K L) (tk : worth (u a) T ≤ worth (u a) K)
    (nk : ¬takes u a K) (ns : ¬takes u a S) : twoPrices (u a) S := by
  have ks : ¬ok (u a) K S := fun t => nk (Sieve.bid (hu a) p.ab.bc tk kl t)
  have sm := lt_of_not_ge fun z => ks (epmms_ok_of_value _ _ _ z p.bc.dj)
  exact triad (hu a) p kl ks (fun t =>
    ns (Sieve.bid (hu a) p (tk.trans sm.le) (epmms_ok_of_value _ _ _ sm.le p.bc.dj.symm) t))
end E3130.Joint
open E3130.Joint

theorem epmms_two_split_prices {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a : Fin 4) (B X S T : Goods m)
    (p : four B X S T) (rx : ¬takes u a X) (no : ¬double u a (B ∪ X))
    (tx : worth (u a) T ≤ worth (u a) X) (ns : ¬takes u a S) :
    twoPrices (u a) S ∧ 2 < S.card := by
  obtain ⟨K,k,nk,good,lim⟩ := highestRejected rx no
  have z := rejectedPair hu (p.replace disjoint_sdiff (union_sdiff_of_subset k)) good
    (tx.trans (lim X subset_union_right rx)) nk ns
  exact ⟨z,z.large (hu a)⟩
