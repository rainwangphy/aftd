import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticOmissionCrossingTransfer
import AFTD.Kb.Tcs.QuarticHalfCrossingIdentity

/-!
# quartic_pair_flexibility_of_omissions

Topic: graphs   Node: 19689744c273

Provenance: original. Related work: OP-3798, proposed here from the restricted compatibility counts. Compare https://www.dpmms.cam.ac.uk/~agt2/HC.pdf Theorem 2.1 on pair parity, arXiv:2304.05299 Theorem 5.17 on tree partitions, and the three-edge parity identity in this campaign.

For a connected simple quartic graph on at least five vertices, pin an incident edge p of a vertex v to zero. Suppose the unordered two-tree partition count of G minus v is two modulo four. Use the binary code C of even edge sets with that pin, represented locally by the two incident bit differences. The form is the sum of local determinants. For a test word z the weight of x is half the number of nonzero local determinants with z, reduced modulo two. For a site i and local vector y, the omission is the sum of weights of pinned words x zero at i and compatible with exactly two pinned words whose values at i have determinant zero with y. Compatibility means all local determinants vanish. Let e,f be edges. Suppose there are local vectors u(i) such that on every pinned word x their form with x equals the sum of the e and f bits. Suppose for some pinned word z the sum of the omissions for i and u(i) differs from the sum of the e and f bits of z. Then G has a decomposition into two Hamilton cycles with e and f together, and another with e and f on different cycles.
-/

open Q3798Graph Q3798Plane Q3798Fourier Q3798Cross in
open scoped Classical in
theorem quartic_pair_flexibility_of_omissions {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (n : 5≤Fintype.card I) (v : I) (hp : p∈star G v)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (e f : G.edgeSet) (u : I → P) (z : pinned G p)
    (labels : ∀ x : pinned G p, form ((coding G reg p hc).X x) u=x.val e+x.val f)
    (test : (∑ i, omission (coding G reg p hc) i (u i) z) ≠ z.val e+z.val f) :
    let pair := fun A B : SimpleGraph I =>
      Disjoint A B ∧ A ⊔ B=G ∧ A.Connected ∧ A.IsRegularOfDegree 2 ∧
        B.Connected ∧ B.IsRegularOfDegree 2
    (∃ A B : SimpleGraph I, pair A B ∧ e.val∈A.edgeSet ∧ f.val∈A.edgeSet) ∧
    (∃ A B : SimpleGraph I, pair A B ∧ e.val∈A.edgeSet ∧ f.val∈B.edgeSet) := by
  classical
  intro pair
  let C := coding G reg p hc
  have hit (b:F) : ∃ X ∈ parts G tour,e∈X ∧ enc X f=1+b := by
    have r := quartic_omission_crossing_transfer G reg p hc n v hp m u z b
    change (∑ x : pinned G p, if dec x.val ∈ parts G tour ∧ form (C.X x) u=b
      then phi C z x else 0) = form (C.X z) u + ∑ i, omission C i (u i) z at r
    have nn : form (C.X z) u + ∑ i, omission C i (u i) z≠0 := by
      intro k
      exact test ((add_left_cancel (k.trans (dbl _).symm)).trans (labels z))
    obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (r ▸ nn : (∑ x : pinned G p,
      if dec x.val ∈ parts G tour ∧ form (C.X x) u=b then phi C z x else 0)≠0)
    split at hx
    · next H =>
      have t := (labels x).symm.trans H.2
      rcases (by decide : ∀ t:F,t=0 ∨ t=1) (x.val e) with a|a
      · refine ⟨(dec x.val)ᶜ,?_,?_,?_⟩
        · rw [parts_mem,compl_compl]
          exact ((parts_mem _ _ _).mp H.1).symm
        · rw [Finset.mem_compl,←enc_zero,enc_dec,a]
        rw [enc_compl,enc_dec,←t,a,zero_add]
      exact ⟨dec x.val,H.1,(enc_eq _ _).mp (by rw [enc_dec,a]),by
        rw [enc_dec,←t,a,←add_assoc,dbl,zero_add]⟩
    exact (hx rfl).elim
  have both (X) (h : X∈parts G tour) : pair (graph G X) (graph G Xᶜ) := by
    have t := (parts_mem G _ _).mp h
    have q := graph_pair G X
    exact ⟨q.1,q.2,t.1.1,t.1.2,t.2.1,t.2.2⟩
  constructor
  · obtain ⟨X,h,r,s⟩ := hit 0
    exact ⟨_,_,both X h,(graph_mem G X e).mpr r,(graph_mem G X f).mpr
      ((enc_eq _ _).mp (by simpa using s))⟩
  obtain ⟨X,h,r,s⟩ := hit 1
  exact ⟨_,_,both X h,(graph_mem G X e).mpr r,(graph_mem G Xᶜ f).mpr
    (Finset.mem_compl.mpr ((enc_zero _ _).mp (by simpa [dbl] using s)))⟩
