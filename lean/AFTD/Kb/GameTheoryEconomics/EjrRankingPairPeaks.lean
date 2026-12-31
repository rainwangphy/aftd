import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPairWaveBridge
import AFTD.Kb.GameTheoryEconomics.EjrSharedSuffices
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_pair_peaks

Topic: social_choice   Node: 884b812ffc80

Provenance: original. Related work: IN-3699, OP-22. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare arXiv:2612.35194 pp. 2, 13 and 19 and arXiv:2612.41297 p. 23. Use the shared-purchase budget from ejr_pair_wave_bridge. Experiments 96969, 96972 and 96973 tested purchases at successive pair deadlines including profiles outside the hypothesis. The proof takes a direct purchase whenever the earliest unmet claim is reached.

Let n be positive and let A assign to each voter in Fin n a set of approved candidates from Fin m. A type consists of all voters with one distinct ballot, and its weight is the number of those voters. Suppose each candidate is approved by at most two types. Join two types by an edge if some candidate has exactly those two approving types. Give an edge mass equal to the sum of the two type weights and capacity equal to the number of such candidates. Assume EJRLive.peaks. For each edge of capacity at least two, if one endpoint has an incident edge of strictly smaller mass then every other edge at the opposite endpoint has strictly smaller mass than the given edge. Then there exists a permutation σ of Fin m assigning positions such that, for every natural k ≤ m, the set of candidates c with position σ(c) less than k satisfies is_ejr_committee A at k.
-/

open Finset EJRWave
namespace EJRLive
variable {α : Type} [Fintype α] [DecidableEq α]

def fastest (w : α → ℕ) (C : Load α) (e : Edge α) (u : α) : Prop :=
  ∀ g, u ∈ g → 0 < C g → g ≠ e → mass w g < mass w e

def peaks (w : α → ℕ) (C : Load α) : Prop :=
  ∀ e, 2 ≤ C e → ∀ v ∈ e, ∀ f, v ∈ f → 0 < C f → mass w f < mass w e →
    ∀ u ∈ e, u ≠ v → fastest w C e u

structure Safe (w : α → ℕ) (C : Load α) (N k : ℕ) (x : Load α) : Prop where
  bound : ∀ e, x e ≤ C e
  dom : ∀ e, 0 < C e → ∀ u ∈ e, fastest w C e u →
    ∀ v ∈ e, min (C e) (hits x u) ≤ hits x v
  stop : ∀ f, 0 < x f → ∀ v ∈ f, ∀ e, v ∈ e → mass w f < mass w e → C e ≤ hits x v
  paid : ∀ f, 0 < x f → ∀ v ∈ f, hits x v * N ≤ k * mass w f

variable {w : α → ℕ} {C x : Load α} {N k : ℕ}

omit [DecidableEq α] in
lemma totalMass (hw : ∑ v, w v = N) (e : Edge α) : mass w e ≤ N :=
  (sum_le_sum_of_subset (subset_univ e)).trans_eq hw

omit [Fintype α] [DecidableEq α] in
lemma includes {e : Edge α} {v : α} (hv : v ∈ e) : w v ≤ mass w e :=
  single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hv

lemma used {e : Edge α} {v : α} (hv : v ∈ e) : x e ≤ hits x v := by
  unfold hits
  exact (if_pos hv).symm.le.trans (single_le_sum (f := fun a => if v ∈ a then x a else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ e))

def price (w : α → ℕ) (N : ℕ) (x : Load α) (v : α) :=
  ∑ e : Edge α, if v ∈ e then x e * (N.factorial / mass w e) * w v else 0

lemma priced (hw : ∑ v, w v = N) (hn : 0 < N) (hc : goodCaps C) (h : Safe w C N k x) (e : Edge α)
    (hpos : 0 < x e) : N.factorial / mass w e * mass w e = N.factorial := by
  apply Nat.div_mul_cancel
  apply Nat.dvd_factorial _ (totalMass hw e)
  by_contra! he
  have eq : mass w e = 0 := by omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [hc e (hpos.trans_le (h.bound e))]; omega)
  have hh : 0 < hits x v := hpos.trans_le (used hv)
  have pay := h.paid e hpos v hv
  rw [eq, mul_zero] at pay
  exact (Nat.mul_pos hh hn).not_ge pay


lemma price_limit (hw : ∑ v, w v = N) (hn : 0 < N) (hc : goodCaps C)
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

lemma budget (hw : ∑ v, w v = N) (hn : 0 < N) (hc : goodCaps C)
    (h : Safe w C N k x) :
    (∑ v : α, (hits x v + 2 * (k * w v / N - hits x v))) ≤ 2 * k + 1 := by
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
  rw [sum_add_distrib, wave_total hc h.bound, ← mul_sum]
  omega

def bought (x : Load α) (f : Edge α) : Load α :=
  fun e => x e + if e = f then 1 else 0

lemma boughtHits (x : Load α) (f : Edge α) (v : α) :
    hits (bought x f) v = hits x v + if v ∈ f then 1 else 0 := by
  classical
  unfold hits
  have split (e : Edge α) : (if v ∈ e then bought x f e else 0) =
      (if v ∈ e then x e else 0) + if e = f then (if v ∈ f then 1 else 0) else 0 := by
    by_cases he : e = f
    · subst e; by_cases hv : v ∈ f <;> simp [bought,hv]
    simp [bought,he]
  simp_rw [split]
  rw [sum_add_distrib]
  simp

def due (w : α → ℕ) (C : Load α) (N k : ℕ) (x : Load α) (f : Edge α) (r : ℕ) :=
  0 < r ∧ r ≤ C f ∧ r * N ≤ k * mass w f ∧ ∀ v ∈ f, hits x v < r

set_option maxHeartbeats 1200000 in
lemma first_due (hn : 0 < N)
    (hex : ∃ f r, due w C N k x f r) :
    ∃ f r, due w C N k x f r ∧
      ∀ e, 0 < C e → mass w f < mass w e → ∃ u ∈ e, min (C e) r ≤ hits x u := by
  classical
  let L := ∑ e : Edge α, C e
  let events := ((univ : Finset (Edge α)) ×ˢ range (L+1)).filter
    (fun a => due w C N k x a.1 a.2)
  have event (f r) : (f,r) ∈ events ↔ due w C N k x f r := by
    simp only [events,mem_filter,mem_product,mem_univ,true_and,mem_range]
    exact and_iff_right_of_imp fun h => Nat.lt_succ_of_le
      (h.2.1.trans (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_univ f)))
  obtain ⟨g,s,gs⟩ := hex
  obtain ⟨⟨f,r⟩,he,earliest⟩ := exists_min_image events
    (fun a => (a.2 : ℚ) / mass w a.1) ⟨(g,s),(event g s).mpr gs⟩
  have hd := (event f r).mp he
  refine ⟨f,r,hd,?_⟩
  intro e ce lt
  by_contra! bad
  have dueE : due w C N k x e (min (C e) r) :=
    ⟨lt_min ce hd.1,min_le_left _ _, le_trans (Nat.mul_le_mul_right _ (min_le_right _ _))
      (hd.2.2.1.trans (Nat.mul_le_mul_left _ lt.le)),bad⟩
  have early : (r : ℚ) / mass w f ≤ (↑(min (C e) r) : ℚ) / mass w e :=
    earliest _ ((event _ _).mpr dueE)
  have fp : 0 < mass w f := Nat.pos_of_ne_zero fun z => by
    have hl := hd.2.2.1
    rw [z,mul_zero] at hl
    exact (Nat.mul_pos hd.1 hn).not_ge hl
  have rp : (0 : ℚ) < r := by exact_mod_cast hd.1
  have mf : (0 : ℚ) < mass w f := by exact_mod_cast fp
  have mm : (mass w f : ℚ) < mass w e := by exact_mod_cast lt
  have le : (↑(min (C e) r) : ℚ) ≤ r := by exact_mod_cast min_le_right (C e) r
  exact (div_lt_div_of_pos_left rp mf mm).not_ge
    (early.trans (div_le_div_of_nonneg_right le (mf.trans mm).le))

set_option maxHeartbeats 800000 in
lemma take_due (hc : goodCaps C) (hp : peaks w C) (h : Safe w C N k x)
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
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f.card by rw [hc f cf]; omega)
      simpa [bought] using (Nat.succ_le_of_lt
        ((used (x := x) ha).trans_lt (hd.2.2.2 a ha))).trans hd.2.1
    simpa [bought,eq] using h.bound e
  · intro e ce u hu hu' v hv
    have old := h.dom e ce u hu hu' v hv
    rw [boughtHits, boughtHits]
    by_cases uf : u ∈ f
    · rw [if_pos uf]
      by_cases vf : v ∈ f
      · rw [if_pos vf]; omega
      have lt := hu' f uf cf (by rintro rfl; contradiction)
      obtain ⟨a,ha,hit⟩ := before e ce lt
      have auv : a = u ∨ a = v := by
        have uv : u ≠ v := by rintro rfl; contradiction
        have sub : ({u,v} : Finset α) ⊆ e := by
          intro i hi
          simp only [mem_insert,mem_singleton] at hi
          rcases hi with rfl | rfl <;> assumption
        have eq := eq_of_subset_of_card_le sub (by simp [hc e ce,uv])
        rw [← eq] at ha
        simpa using ha
      have small := hd.2.2.2 u uf
      rcases auv with rfl | rfl <;> omega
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
        have dom := h.dom e ce a ha (hp e twice v he f hv cf lt a ha av) v he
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

set_option maxHeartbeats 800000 in
lemma fill (hc : goodCaps C) (hp : peaks w C) (hn : 0 < N)
    (h : Safe w C N k x) :
    ∃ y, x ≤ y ∧ Safe w C N k y ∧
      ∀ e, 0 < C e → ∃ v ∈ e, min (C e) (k * mass w e / N) ≤ hits y v := by
  classical
  induction deq : ∑ e, (C e - x e) using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases need : ∃ f r, due w C N k x f r
    · obtain ⟨f,r,hd,earlier⟩ := first_due hn need
      have hs := take_due hc hp h hd earlier
      have le : x ≤ bought x f := fun e => Nat.le_add_right _ _
      have less : (∑ e, (C e - bought x f e)) < d := by
        rw [← deq]
        apply sum_lt_sum (fun e _ => Nat.sub_le_sub_left (le e) (C e))
        refine ⟨f,mem_univ _,?_⟩
        have b := hs.bound f
        simp only [bought, if_true] at b ⊢
        omega
      obtain ⟨y,ly,ys,yc⟩ := ih _ less hs rfl
      exact ⟨y,le.trans ly,ys,yc⟩
    refine ⟨x,le_rfl,h,?_⟩
    intro e ce
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < e.card by rw [hc e ce]; omega)
    by_contra! bad
    have pos := (Nat.zero_le _).trans_lt (bad a ha)
    exact need ⟨e,_,pos,min_le_left _ _,(Nat.le_div_iff_mul_le hn).mp (min_le_right _ _),bad⟩

set_option maxHeartbeats 800000 in
lemma plan (hc : goodCaps C) (hp : peaks w C) (hn : 0 < N) (hw : ∑ v, w v = N) :
    solve w C N := by
  let Ready (k : ℕ) := { x : Load α // Safe w C N k x ∧ fits w C N k x }
  have make (k) (x : Load α) (h : Safe w C N k x) : ∃ y : Ready k, x ≤ y.val := by
    obtain ⟨y,l,s,c⟩ := fill hc hp hn h
    exact ⟨⟨y,s,s.bound,c,budget hw hn hc s⟩,l⟩
  have seed : Safe w C N 0 (fun _ => 0) := by
    constructor <;> simp [hits]
  have step (k) (z : Ready k) : ∃ y : Ready (k+1), z.val ≤ y.val := by
    have s := z.property.1
    refine make _ _ ⟨s.bound,s.dom,s.stop,?_⟩
    exact fun e he v hv =>
      (s.paid e he v hv).trans (Nat.mul_le_mul_right _ (Nat.le_succ k))
  let run : (k : ℕ) → Ready k := Nat.rec (motive := Ready)
    (make 0 _ seed).choose (fun k z => (step k z).choose)
  refine ⟨fun k => (run k).val,monotone_nat_of_le_succ ?_,fun k => (run k).property.2⟩
  exact fun k => (step k (run k)).choose_spec

end EJRLive

theorem ejr_ranking_pair_peaks {n m : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n)
    (two : ∀ c : Fin m, ((Finset.univ.filter fun i => c ∈ A i).image A).card ≤ 2)
    (hp : EJRLive.peaks (EJRWave.counts A) (EJRWave.caps A)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  obtain ⟨hc,hw,bridge⟩ := ejr_pair_wave_bridge A hn two
  exact ejr_shared_suffices A hn (bridge (EJRLive.plan hc hp hn hw))
