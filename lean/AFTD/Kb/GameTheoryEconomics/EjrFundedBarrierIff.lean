import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPathGapIff
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfFundedCores
import AFTD.Kb.GameTheoryEconomics.EjrCampClock

/-!
# ejr_funded_barrier_iff

Topic: social_choice   Node: d7bcfd047be4

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

For a nonempty subelectorate S there is no funded plan precisely when a family R containing the empty set admits these certificates. For each W in R there is a time k at most m, with all strict claims of groups of at least two covered before k and W locally affordable at k. Some nonempty T has at least two voters in S approving T but fewer than |T| choices in W, and their number times k+1 exceeds |T| times |S|. For every c whose insertion leaves R, some Q inside W plus c contains c and the number of its supporters in S (approving any of Q) times k+1 is at most |Q| times |S|.
-/

namespace EJRPaths
open Finset EJRCamp EJRBarrier
variable {n m : ℕ}
def covered (A : Fin n → Ballot m) (S : Finset (Fin n)) (k : ℕ) (W : Ballot m) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ G ⊆ S, 2 ≤ G.card → l*S.card < (k+1)*G.card →
    l ≤ (common A G).card → ∃ i ∈ G, l ≤ (A i ∩ W).card
def paid (A : Fin n → Ballot m) (S : Finset (Fin n)) (k : ℕ) (W : Ballot m) : Prop :=
  ∀ L ⊆ S, (W \ L.biUnion A).card ≤ quota S.card (S.card - L.card) k
def low (A : Fin n → Ballot m) (S : Finset (Fin n)) (W T : Ballot m) :=
  S.filter fun i => T ⊆ A i ∧ (A i ∩ W).card < T.card
def fans (A : Fin n → Ballot m) (S : Finset (Fin n)) (Q : Ballot m) :=
  S.filter fun i => ¬ Disjoint (A i) Q

variable {A : Fin n → Ballot m} {S : Finset (Fin n)} {W : Ballot m} {k : ℕ}

lemma unmet : ¬ covered A S k W ↔
    ∃ T : Ballot m, T.Nonempty ∧ 2 ≤ (low A S W T).card ∧
        T.card * S.card < (k+1)*(low A S W T).card := by
  classical
  constructor
  · intro h
    unfold covered at h
    push Not at h
    obtain ⟨l,pl,G,gs,two,lt,cap,short⟩ := h
    obtain ⟨T,tc,sz⟩ := exists_subset_card_eq cap
    have gl : G ⊆ low A S W T := by
      intro i gi
      exact mem_filter.mpr ⟨gs gi,fun _ ct => (mem_filter.mp (tc ct)).2 i gi,sz.symm ▸ short i gi⟩
    refine ⟨T,card_pos.mp (sz.symm ▸ pl),two.trans (card_le_card gl),?_⟩
    rw [sz]
    exact lt.trans_le (Nat.mul_le_mul_left _ (card_le_card gl))
  rintro ⟨T,ne,two,lt⟩ ok
  have sub : T ⊆ common A (low A S W T) := by
    intro c ct
    exact mem_filter.mpr ⟨mem_univ _,fun _ hi => (mem_filter.mp hi).2.1 ct⟩
  obtain ⟨i,hi,le⟩ := ok T.card (card_pos.mpr ne) _ (filter_subset _ _) two lt (card_le_card sub)
  exact (mem_filter.mp hi).2.2.not_ge le

lemma beyond (pos : 0 < S.card) : ¬ paid A S k W ↔
    ∃ Q ⊆ W, Q.Nonempty ∧ (k+1)*(fans A S Q).card ≤ Q.card * S.card := by
  classical
  constructor
  · intro h
    unfold paid at h
    push Not at h
    obtain ⟨L,ls,lt⟩ := h
    let Q := W \ L.biUnion A
    have sub : fans A S Q ⊆ S \ L := by
      intro i hi
      obtain ⟨is,hd⟩ := mem_filter.mp hi
      refine mem_sdiff.mpr ⟨is,fun il => hd (disjoint_left.mpr fun c ci cq => ?_)⟩
      exact (mem_sdiff.mp cq).2 (mem_biUnion.mpr ⟨i,il,ci⟩)
    have b := Nat.div_lt_iff_lt_mul pos |>.mp lt
    refine ⟨Q,sdiff_subset,card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) lt),?_⟩
    apply (Nat.mul_le_mul_left (k+1) (card_le_card sub)).trans
    rw [card_sdiff_of_subset ls]
    unfold Q
    omega
  rintro ⟨Q,qw,ne,large⟩ ok
  let L := S \ fans A S Q
  have sub : Q ⊆ W \ L.biUnion A := by
    intro c cq
    refine mem_sdiff.mpr ⟨qw cq,fun h => ?_⟩
    obtain ⟨i,il,ci⟩ := mem_biUnion.mp h
    obtain ⟨is,nf⟩ := mem_sdiff.mp il
    exact nf (mem_filter.mpr ⟨is,fun hd => disjoint_left.mp hd ci cq⟩)
  have fs : fans A S Q ⊆ S := filter_subset _ _
  have eq : S.card - L.card = (fans A S Q).card := by
    unfold L
    rw [card_sdiff_of_subset fs,Nat.sub_sub_self (card_le_card fs)]
  have bd := (card_le_card sub).trans (ok L sdiff_subset)
  rw [eq] at bd
  have b := (Nat.le_div_iff_mul_le pos).mp bd
  have q := Nat.mul_pos (card_pos.mpr ne) pos
  omega
end EJRPaths

open EJRPaths Finset EJRBarrier EJRCamp

theorem ejr_funded_barrier_iff {n m : ℕ} (A : Fin n → Ballot m)
    (S : Finset (Fin n)) (pos : 0 < S.card) :
    ¬ funded A S ↔ ∃ R : Finset (Ballot m), ∅ ∈ R ∧
      ∀ W ∈ R, ∃ k ≤ m, ∃ T : Ballot m,
        T.Nonempty ∧ 2 ≤ (low A S W T).card ∧
        T.card * S.card < (k+1) * (low A S W T).card ∧
        (∀ j < k, covered A S j W) ∧ paid A S k W ∧
        ∀ c : Fin m, insert c W ∉ R → ∃ Q ⊆ insert c W, c ∈ Q ∧
          (k+1) * (fans A S Q).card ≤ Q.card * S.card := by
  classical
  have early : ∀ {k t W}, k ≤ t → covered A S t W → covered A S k W := by
    intro k t W le ok l pl G gs two due many
    exact ok l pl G gs two (due.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))) many
  have more : ∀ {k V W}, V ⊆ W → covered A S k V → covered A S k W := by
    intro k V W sub ok l pl G gs two due many
    obtain ⟨i,hi,u⟩ := ok l pl G gs two due many
    exact ⟨i,hi,u.trans (card_le_card (inter_subset_inter Subset.rfl sub))⟩
  have less : ∀ {k V W}, V ⊆ W → paid A S k W → paid A S k V := by
    intro k V W sub ok L ls
    exact (card_le_card (sdiff_subset_sdiff sub Subset.rfl)).trans (ok L ls)
  have later {k t W} (le : k ≤ t) (h : paid A S k W) : paid A S t W :=
    fun L ls => (h L ls).trans (EJRCamp.mono _ _ le)
  have nil : ∀ k, paid A S k ∅ := by intro k L _; simp
  change ¬ pass m (covered A S) (paid A S) ↔ _
  rw [ejr_path_gap_iff m (covered A S) (paid A S) early more less nil]
  constructor
  · rintro ⟨R,⟨root,missing,cross⟩,cheap⟩
    refine ⟨R,root,fun W r => ?_⟩
    have miss : ∃ k, k ≤ m ∧ ¬ covered A S k W := ⟨m,le_rfl,missing W r⟩
    let k := Nat.find miss
    obtain ⟨km,bad⟩ := Nat.find_spec miss
    obtain ⟨T,ne,two,lt⟩ := unmet.mp bad
    have money := cheap W r k km bad
    refine ⟨k,km,T,ne,two,lt,?_,money,?_⟩
    · intro j jk
      by_contra f
      exact jk.not_ge (Nat.find_min' miss ⟨jk.le.trans km,f⟩)
    intro c out
    obtain ⟨j,jm,f,p⟩ := cross W r c out
    have no : ¬ paid A S k (insert c W) :=
      fun h => p (later (Nat.find_min' miss ⟨jm,f⟩) h)
    obtain ⟨Q,sub,nq,large⟩ := (beyond pos).mp no
    refine ⟨Q,sub,?_,large⟩
    by_contra h
    have qw : Q ⊆ W := fun a ha => (mem_insert.mp (sub ha)).resolve_left
      (fun e => h (e ▸ ha))
    exact (beyond pos).mpr ⟨Q,qw,nq,large⟩ money
  rintro ⟨R,root,row⟩
  refine ⟨R,⟨root,?_,?_⟩,?_⟩
  · intro W r ok
    obtain ⟨k,km,T,ne,two,lt,_⟩ := row W r
    exact unmet.mpr ⟨T,ne,two,lt⟩ (early km ok)
  · intro W r c out
    obtain ⟨k,km,T,ne,two,lt,_,_,f⟩ := row W r
    obtain ⟨Q,qw,cq,large⟩ := f c out
    exact ⟨k,km,unmet.mpr ⟨T,ne,two,lt⟩,(beyond pos).mpr ⟨Q,qw,⟨c,cq⟩,large⟩⟩
  intro W r j _ f
  obtain ⟨k,_,_,_,_,_,e,p,_⟩ := row W r
  exact later (not_lt.mp (fun jk => f (e j jk))) p
