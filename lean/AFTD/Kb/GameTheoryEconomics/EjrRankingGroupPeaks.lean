import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRankingPairPeaks
import AFTD.Kb.GameTheoryEconomics.EjrSharedSuffices
import AFTD.Kb.GameTheoryEconomics.EjrPairWaveBridge
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_ranking_group_peaks

Topic: social_choice   Node: 521b70dcb4a0

Provenance: original. Related work: IN-3699, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare arXiv:2612.35194 pp. 2, 13 and 19, and arXiv:2612.41297 p. 23. Extends ejr_ranking_pair_peaks by replacing disjoint pools with all sets of types having common approvals. Uses the shared budget lemma ejr_shared_suffices. Experiments 97129 and 97136 include overlaps, exhausted common sets and an example passing no candidate split.

Let n be positive and let A assign to each voter in Fin n an approval ballot on Fin m. A type is one distinct ballot, with weight the number of its voters. Consider every group of at least two types having a candidate approved by all its types. Give such a group the sum of its type weights as mass. Suppose EJRCredit.peaks. Whenever a group e has at least two common candidates and a type v in e belongs to a group of strictly smaller mass, every group meeting e and omitting v has strictly smaller mass than e. Then a permutation assigning positions to candidates gives EJR at every prefix size k at most m. In particular candidate supports can have arbitrary size, and the condition is automatic when any two distinct ballots share at most one candidate.
-/

open Finset EJRWave EJRShared
namespace EJRCredit
open EJRLive (due first_due bought boughtHits used includes totalMass price)

variable {α : Type} [Fintype α] [DecidableEq α]

def dominates (w : α → ℕ) (C : Load α) (e : Edge α) (v : α) : Prop :=
  ∀ u ∈ e, ∀ g, u ∈ g → v ∉ g → 0 < C g → mass w g < mass w e

def peaks (w : α → ℕ) (C : Load α) : Prop :=
  ∀ e, 2 ≤ C e → ∀ v ∈ e, ∀ f, v ∈ f → 0 < C f → mass w f < mass w e →
    dominates w C e v

def active (C : Load α) : Prop := ∀ e, 0 < C e → 0 < e.card

structure Safe (w : α → ℕ) (C : Load α) (N k : ℕ) (x : Load α) : Prop where
  bound : ∀ e, x e ≤ C e
  dom : ∀ e, 0 < C e → ∀ v ∈ e, dominates w C e v →
    ∀ u ∈ e, min (C e) (hits x u) ≤ hits x v
  stop : ∀ f, 0 < x f → ∀ v ∈ f, ∀ e, v ∈ e → mass w f < mass w e → C e ≤ hits x v
  paid : ∀ f, 0 < x f → ∀ v ∈ f, hits x v * N ≤ k * mass w f

variable {w : α → ℕ} {C x : Load α} {N k : ℕ}
lemma priced (hw : ∑ v, w v = N) (hn : 0 < N) (hc : active C) (h : Safe w C N k x) (e : Edge α)
    (hpos : 0 < x e) : N.factorial / mass w e * mass w e = N.factorial := by
  apply Nat.div_mul_cancel
  apply Nat.dvd_factorial _ (totalMass hw e)
  by_contra! he
  have eq : mass w e = 0 := by omega
  obtain ⟨v,hv⟩ := card_pos.mp (hc e (hpos.trans_le (h.bound e)))
  have hh : 0 < hits x v := hpos.trans_le (used hv)
  have pay := h.paid e hpos v hv
  rw [eq, mul_zero] at pay
  exact (Nat.mul_pos hh hn).not_ge pay


lemma price_limit (hw : ∑ v, w v = N) (hn : 0 < N) (hc : active C)
    (h : Safe w C N k x) (v : α) :
    N * (price w N x v + N.factorial * (k * w v / N - hits x v)) ≤
      N.factorial * k * w v := by
  have easy : price w N x v ≤ N.factorial * hits x v := by
    unfold price hits
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    by_cases hv : v ∈ e
    · rw [if_pos hv, if_pos hv]
      calc
        _ ≤ x e * (N.factorial / mass w e) * mass w e :=
          Nat.mul_le_mul_left _ (includes hv)
        _ ≤ _ := by
          rw [mul_assoc, mul_comm N.factorial]
          exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    simp [hv]
  by_cases small : hits x v ≤ k * w v / N
  · calc
      _ ≤ N * (N.factorial * hits x v + N.factorial * (k * w v / N - hits x v)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right easy _)
      _ = N.factorial * (k * w v / N * N) := by
        rw [← mul_add, Nat.add_sub_of_le small]; ring
      _ ≤ _ := by
        rw [mul_assoc N.factorial k]
        exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge small), mul_zero, add_zero]
  apply Nat.le_of_mul_le_mul_left _ (lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge small))
  rw [← mul_assoc, mul_comm (hits x v) (N.factorial * k * w v)]
  unfold price
  conv_rhs => unfold hits
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro e _
  by_cases hv : v ∈ e
  · rw [if_pos hv,if_pos hv]
    by_cases hx : 0 < x e
    · calc
        _ ≤ k * mass w e * (x e * (N.factorial / mass w e) * w v) :=
          Nat.mul_le_mul_right _ (h.paid e hx v hv)
        _ = k * x e * (N.factorial / mass w e * mass w e) * w v := by ring
        _ = _ := by rw [priced hw hn hc h e hx]; ring
    simp [Nat.eq_zero_of_not_pos hx]
  simp [hv]

lemma budget (hw : ∑ v, w v = N) (hn : 0 < N) (hc : active C)
    (h : Safe w C N k x) :
    (∑ e, x e) + (∑ v : α, (k * w v / N - hits x v)) ≤ k := by
  have total : (∑ v : α, price w N x v) = N.factorial * ∑ e : Edge α, x e := by
    unfold price
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro e _
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, mul_assoc]
    change x e * (N.factorial / mass w e * mass w e) = _
    by_cases he : 0 < x e
    · rw [priced hw hn hc h e he, mul_comm]
    simp [Nat.eq_zero_of_not_pos he]
  have charge := sum_le_sum (s := univ) (fun v _ => price_limit hw hn hc h v)
  rw [← mul_sum, sum_add_distrib, total, ← mul_sum, ← mul_sum, hw, mul_comm _ N,
    ← mul_add] at charge
  have rem := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left charge hn)
    (Nat.factorial_pos N)
  exact rem

set_option maxHeartbeats 800000 in
lemma take_due (hc : active C) (hp : peaks w C) (h : Safe w C N k x)
    {f : Edge α} {r : ℕ} (hd : due w C N k x f r)
    (before : ∀ e, 0 < C e → mass w f < mass w e →
      ∃ u ∈ e, min (C e) r ≤ hits x u) :
    Safe w C N k (bought x f) := by
  have cf := hd.1.trans_le hd.2.1
  have prev (g) (hg : 0 < bought x f g) (ne : g ≠ f) : 0 < x g := by
    simpa [bought, ne] using hg
  constructor
  · intro e
    by_cases eq : e = f
    · subst e
      obtain ⟨a,ha⟩ := card_pos.mp (hc f cf)
      simpa [bought] using (Nat.succ_le_of_lt
        ((used (x := x) ha).trans_lt (hd.2.2.2 a ha))).trans hd.2.1
    simpa [bought,eq] using h.bound e
  · intro e ce v hv vd u hu
    have old := h.dom e ce v hv vd u hu
    rw [boughtHits, boughtHits]
    by_cases uf : u ∈ f
    · rw [if_pos uf]
      by_cases vf : v ∈ f
      · rw [if_pos vf]; omega
      obtain ⟨a,ha,hit⟩ := before e ce (vd u hu f uf vf cf)
      have dom := h.dom e ce v hv vd a ha
      have small := hd.2.2.2 u uf
      omega
    rw [if_neg uf]; omega
  · intro g hg v hv e he lt
    rw [boughtHits]
    by_cases eq : g = f
    · subst g
      rw [if_pos hv]
      by_cases twice : 2 ≤ C e
      · have ce : 0 < C e := by omega
        obtain ⟨a,ha,hit⟩ := before e ce lt
        have small := hd.2.2.2 v hv
        by_cases av : a = v
        · subst a; omega
        have dom := h.dom e ce v he (hp e twice v he f hv cf lt) a ha
        omega
      omega
    have old := h.stop g (prev g hg eq) v hv e he lt
    omega
  · intro g hg v hv
    rw [boughtHits]
    by_cases vf : v ∈ f
    · rw [if_pos vf]
      have le : mass w f ≤ mass w g := by
        by_contra! small
        have stuck := h.stop g (prev g hg (by rintro rfl; omega)) v hv f vf small
        exact (hd.2.2.2 v vf).not_ge (hd.2.1.trans stuck)
      exact (Nat.mul_le_mul_right N (Nat.succ_le_of_lt (hd.2.2.2 v vf))).trans
        (hd.2.2.1.trans (Nat.mul_le_mul_left k le))
    rw [if_neg vf,add_zero]
    exact h.paid g (prev g hg (by rintro rfl; contradiction)) v hv


variable {n m : ℕ}

def common (A : Fin n → Finset (Fin m)) (f : Edge (Atom A)) :=
  (publicSet A).filter fun c => 1 < f.card ∧ ∀ v ∈ f, c ∈ v.val

def capacity (A : Fin n → Finset (Fin m)) : Load (Atom A) := fun f => (common A f).card

lemma nontrivial (A : Fin n → Finset (Fin m)) : active (capacity A) := by
  intro f hf
  obtain ⟨_,hc⟩ := card_pos.mp (show 0 < (common A f).card from hf)
  exact lt_trans Nat.zero_lt_one (mem_filter.mp hc).2.1

structure Realizes (A : Fin n → Finset (Fin m)) (x : Load (Atom A)) (W : Finset (Fin m)) : Prop where
  pub : W ⊆ publicSet A
  size : W.card ≤ ∑ e, x e
  marks : ∀ v : Atom A, hits x v ≤ (v.val ∩ W).card

variable {A : Fin n → Finset (Fin m)} {p : Load (Atom A)} {W : Finset (Fin m)}

lemma extend {f : Edge (Atom A)} {r : ℕ} (h : Realizes A p W)
    (hd : due (counts A) (capacity A) n k p f r) :
    ∃ U, W ⊆ U ∧ Realizes A (bought p f) U := by
  classical
  have total : (∑ e, bought p f e) = (∑ e, p e) + 1 := by
    simp [bought,sum_add_distrib]
  by_cases ex : common A f ⊆ W
  · refine ⟨W,Subset.rfl,h.pub,?_,?_⟩
    · rw [total]; exact h.size.trans (Nat.le_succ _)
    intro v
    rw [boughtHits]
    by_cases hv : v ∈ f
    · rw [if_pos hv]
      have incl : common A f ⊆ v.val ∩ W := fun _ hc =>
        mem_inter.mpr ⟨(mem_filter.mp hc).2.2 v hv,ex hc⟩
      exact (Nat.succ_le_of_lt (hd.2.2.2 v hv)).trans (hd.2.1.trans (card_le_card incl))
    simpa [hv] using h.marks v
  obtain ⟨c,hc,out⟩ := not_subset.mp ex
  refine ⟨insert c W,subset_insert _ _,insert_subset (mem_filter.mp hc).1 h.pub,?_,?_⟩
  · rw [total,card_insert_of_notMem out]
    exact Nat.add_le_add_right h.size _
  intro v
  rw [boughtHits]
  by_cases hv : v ∈ f
  · rw [if_pos hv]
    have sub : insert c (v.val ∩ W) ⊆ v.val ∩ insert c W := by
      apply insert_subset
      · exact mem_inter.mpr ⟨(mem_filter.mp hc).2.2 v hv,mem_insert_self _ _⟩
      exact inter_subset_inter Subset.rfl (subset_insert _ _)
    have l := card_le_card sub
    rw [card_insert_of_notMem (by simp [out])] at l
    exact (Nat.add_le_add_right (h.marks v) 1).trans l
  rw [if_neg hv,add_zero]
  exact (h.marks v).trans (card_le_card (inter_subset_inter Subset.rfl (subset_insert _ _)))

def accounted (A : Fin n → Finset (Fin m)) (k : ℕ) (p : Load (Atom A)) :=
  ∀ e, 0 < capacity A e →
    ∃ v ∈ e, min (capacity A e) (k * mass (counts A) e / n) ≤ hits p v

set_option maxHeartbeats 800000 in
lemma fill (hn : 0 < n) (hp : peaks (counts A) (capacity A))
    (h : Safe (counts A) (capacity A) n k p) (hw : Realizes A p W) :
    ∃ y U, W ⊆ U ∧ Realizes A y U ∧ Safe (counts A) (capacity A) n k y ∧ accounted A k y := by
  classical
  induction eq : ∑ e, (capacity A e - p e) using Nat.strong_induction_on generalizing p W with
  | h d ih =>
    by_cases need : ∃ f r, due (counts A) (capacity A) n k p f r
    · obtain ⟨f,r,hd,earlier⟩ := first_due hn need
      have hs := take_due (nontrivial A) hp h hd earlier
      obtain ⟨T,wt,ht⟩ := extend hw hd
      have le : p ≤ bought p f := fun e => Nat.le_add_right _ _
      have less : (∑ e, (capacity A e - bought p f e)) < d := by
        rw [← eq]
        apply sum_lt_sum (fun e _ => Nat.sub_le_sub_left (le e) _)
        refine ⟨f,mem_univ _,?_⟩
        have b := hs.bound f
        simp only [bought,if_true] at b ⊢
        omega
      obtain ⟨y,U,tu,good⟩ := ih _ less hs ht rfl
      exact ⟨y,U,wt.trans tu,good⟩
    refine ⟨p,W,Subset.rfl,hw,h,?_⟩
    intro e ce
    obtain ⟨a,ha⟩ := card_pos.mp (nontrivial A e ce)
    by_contra! bad
    have pos := (Nat.zero_le _).trans_lt (bad a ha)
    exact need ⟨e,_,pos,min_le_left _ _,(Nat.le_div_iff_mul_le hn).mp (min_le_right _ _),bad⟩


lemma mixedOK (hn : 0 < n) (h : Realizes A p W) (a : accounted A k p) :
    mixed A k W := by
  intro l hl G coh diff
  obtain ⟨i, hi, j, hj, ne⟩ := diff
  let e := G.image (ballotAt A)
  have hG : 1 < e.card := by
    refine one_lt_card.mpr ⟨ballotAt A i, mem_image_of_mem _ hi, ballotAt A j,
      mem_image_of_mem _ hj, ?_⟩
    exact fun h => ne (congrArg (fun v : Atom A => v.val) h)
  have lo : l ≤ capacity A e := by
    change l ≤ (common A e).card
    refine coh.2.trans (card_le_card ?_)
    intro c hc
    have hall := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, i, j, ne, hall i hi, hall j hj⟩,
      hG, ?_⟩
    intro v hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact hall b hb
  have gm : G.card ≤ mass (counts A) e := by
    have sub : G ⊆ e.biUnion (fun v => voters A v.val) := by
      intro a ha
      exact mem_biUnion.mpr ⟨ballotAt A a, mem_image_of_mem _ ha,
        mem_filter.mpr ⟨mem_univ a, rfl⟩⟩
    exact (card_le_card sub).trans card_biUnion_le
  have lq : l ≤ k * mass (counts A) e / n := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    rw [Nat.mul_comm k]
    exact coh.1.trans (Nat.mul_le_mul_right k gm)
  obtain ⟨v, hv, b⟩ := a e (hl.trans lo)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  exact ⟨a, ha, ((le_min lo lq).trans b).trans (h.marks (ballotAt A a))⟩

lemma costOK (hn : 0 < n) (h : Realizes A p W) (s : Safe (counts A) (capacity A) n k p) :
    cost A k W ≤ k := by
  apply le_trans _ (budget (counts_sum A) hn (nontrivial A) s)
  unfold cost
  apply Nat.add_le_add h.size
  rw [← sum_coe_sort (classes A) (fun V => need A V k - (V ∩ W).card)]
  apply sum_le_sum
  intro v _
  have hle : need A v.val k ≤ k * counts A v / n := by
    rw [Nat.mul_comm k]
    exact min_le_left _ _
  exact tsub_le_tsub hle (h.marks v)

set_option maxHeartbeats 1000000 in
lemma planExists (hn : 0 < n) (hp : peaks (counts A) (capacity A)) : EJRShared.plan A := by
  let Ready (k : ℕ) := { z : Load (Atom A) × Finset (Fin m) //
    Realizes A z.1 z.2 ∧ Safe (counts A) (capacity A) n k z.1 ∧ accounted A k z.1 }
  have make (k) (p : Load (Atom A)) (W : Finset (Fin m))
      (h : Safe (counts A) (capacity A) n k p) (hw : Realizes A p W) :
      ∃ y : Ready k, W ⊆ y.val.2 := by
    obtain ⟨y,U,sub,ok⟩ := fill hn hp h hw
    exact ⟨⟨(y,U),ok⟩,sub⟩
  have seed : Safe (counts A) (capacity A) n 0 (fun _ => 0) := by
    constructor <;> simp [hits]
  have initial : Realizes A (fun _ => 0) ∅ := by
    constructor <;> simp [hits]
  have step (k) (z : Ready k) : ∃ y : Ready (k+1), z.val.2 ⊆ y.val.2 := by
    have s := z.property.2.1
    refine make _ _ _ ⟨s.bound,s.dom,s.stop,?_⟩ z.property.1
    exact fun e he v hv =>
      (s.paid e he v hv).trans (Nat.mul_le_mul_right _ (Nat.le_succ k))
  let run : (k : ℕ) → Ready k := Nat.rec (motive := Ready)
    (make 0 _ _ seed initial).choose (fun k z => (step k z).choose)
  refine ⟨fun k => (run k).val.2,monotone_nat_of_le_succ ?_,?_⟩
  · exact fun k => (step k (run k)).choose_spec
  intro k _
  obtain ⟨h,s,a⟩ := (run k).property
  exact ⟨h.pub,mixedOK hn h a,costOK hn h s⟩

end EJRCredit

theorem ejr_ranking_group_peaks {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (hp : EJRCredit.peaks (EJRWave.counts A) (EJRCredit.capacity A)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  exact ejr_shared_suffices A hn (EJRCredit.planExists hn hp)
