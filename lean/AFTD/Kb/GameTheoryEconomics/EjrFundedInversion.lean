import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrClaimsInversion
import AFTD.Kb.GameTheoryEconomics.EjrFundedIffDiverse
import AFTD.Kb.GameTheoryEconomics.EjrFundedBarrierIff
import AFTD.Kb.GameTheoryEconomics.EjrCampClock
import AFTD.Kb.GameTheoryEconomics.EjrClaimsCompletion
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative
import AFTD.Kb.GameTheoryEconomics.EjrPathGapIff
import AFTD.Kb.GameTheoryEconomics.EjrRankingBarrierIff
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfFundedCores

/-!
# ejr_funded_inversion

Topic: social_choice   Node: 82e25285fbf5

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

If a nonempty subelectorate has no funded plan, then there is a chain of at least two directed steps between pairs (W,T) of committees and nonempty labels. The voters of a pair approve T but approve fewer than |T| members of W, and have at least two distinct ballots. The deadline floor(|T| times subelectorate size divided by the number of these voters) is at most the number of candidates. Consecutive voter groups intersect and strictly decrease in size, label size rises on the first step, and deadline drops on the last.
-/

namespace EJRSchedule
open Finset EJRBarrier EJRCamp EJRPaths
variable {J : Type} [Fintype J] {m n : ℕ}

def shared (G : J → Finset (Fin n)) (S : Finset (Fin n)) (F : Finset J) : Prop :=
  ∃ v ∈ S, ∀ j ∈ F, v ∈ G j

lemma limit_lt {N : ℕ} (pos : 0 < N) (k : ℕ) : (k:ℚ)+1-1/N < k+1 := by
  exact sub_lt_self _ (by positivity)

lemma strict_due {N a k l : ℕ} (pa : 0 < a) (h : a ≤ N) (due : l*N < (k+1)*a) :
    (l:ℚ) * ((N:ℚ) / a) ≤ k + 1 - 1/(N:ℚ) := by
  have pos := pa.trans_le h
  have le : (l:ℚ)*N+1 ≤ ((k:ℚ)+1)*a := by exact_mod_cast Nat.succ_le_of_lt due
  have cast : (a:ℚ) ≤ N := by exact_mod_cast h
  have r : 1/(N:ℚ) * a ≤ 1 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    exact cast
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),sub_mul]
  linarith

def make (A : Fin n → Ballot m) (S : Finset (Fin n)) (pos : 0 < S.card)
    (G : J → Finset (Fin n)) (W T : J → Ballot m) (K : J → ℕ)
    (gs : ∀ j, G j ⊆ S) (gn : ∀ j, (G j).Nonempty)
    (votes : ∀ j, ∀ i ∈ G j, T j ⊆ A i ∧ (A i ∩ W j).card < (T j).card)
    (km : ∀ j, K j ≤ m) (due : ∀ j, (T j).card * S.card < (K j+1)*(G j).card) :
    Claims J m where
  W := W
  T := T
  due := K
  rate j := (S.card:ℚ) / (G j).card
  limit k := (k:ℚ)+1-1/S.card
  test := shared G S
  allowed := by
    rintro F ⟨v,hv,f⟩ j fj
    have sub : F.biUnion T ⊆ A v := by
      intro c hc
      obtain ⟨i,fi,a⟩ := mem_biUnion.mp hc
      exact (votes i v (f i fi)).1 a
    exact (card_le_card (inter_subset_inter sub Subset.rfl)).trans_lt (votes j v (f j fj)).2
  real := by
    intro j
    obtain ⟨i,hi⟩ := gn j
    exact ⟨{j},⟨i,gs j hi,fun u hu => (mem_singleton.mp hu).symm ▸ hi⟩,mem_singleton_self _⟩
  pos := by
    intro j
    have h := card_pos.mpr (gn j)
    positivity
  nonneg := by
    intro k
    have o : (1:ℚ) ≤ S.card := by exact_mod_cast pos
    have h : 1/(S.card:ℚ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact o)
    exact sub_nonneg.mpr (h.trans (le_add_of_nonneg_left (by positivity)))
  mono := by intro a b h; dsimp; gcongr
  fits j := strict_due (card_pos.mpr (gn j)) (card_le_card (gs j)) (due j)
  time := km

lemma actual {P : Claims J m} (A : Fin n → Ballot m) (S : Finset (Fin n))
    (pos : 0 < S.card) (G : J → Finset (Fin n))
    (test : P.test = shared G S)
    (rate : ∀ j, P.rate j = (S.card:ℚ) / (G j).card)
    (bound : ∀ k, P.limit k < (k:ℚ)+1)
    (gs : ∀ j, G j ⊆ S) (gn : ∀ j, (G j).Nonempty)
    (votes : ∀ j, ∀ i ∈ G j, P.T j ⊆ A i) (h : realizes P) :
    ∃ U : ℕ → Ballot m, Monotone U ∧ (∀ j, ¬U (P.due j) ⊆ P.W j) ∧ ∀ k, paid A S k (U k) := by
  classical
  obtain ⟨U,x,mu,skip,no,debit⟩ := h
  refine ⟨U,mu,skip,?_⟩
  intro k L ls
  let V := L.biUnion A
  let F (i : Fin n) := univ.filter fun j => i ∈ G j
  have share (i) (hi : i ∈ S) : P.test (F i) := by
    rw [test]
    exact ⟨i,hi,fun j hj => (mem_filter.mp hj).2⟩
  have sumcost : ((expense P (x k) V:ℕ):ℚ) * S.card ≤
      ∑ i ∈ S \ L, load P.rate (F i) (x k) := by
    unfold expense load F
    simp only [Nat.cast_sum,sum_mul,sum_filter]
    rw [sum_comm (s:=S \ L)]
    apply sum_le_sum
    intro j _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    split
    case isTrue =>
      have := P.pos j
      simp only [Nat.cast_zero,zero_mul]
      positivity
    next miss =>
      have eq : ((S \ L).filter fun i => i ∈ G j) = G j := by
        ext i
        simp only [mem_filter,mem_sdiff,and_iff_right_iff_imp]
        intro hi
        refine ⟨gs j hi,fun il => miss ?_⟩
        exact fun c hc => mem_biUnion.mpr ⟨i,il,votes j i hi hc⟩
      have g : (0:ℚ) < (G j).card := by exact_mod_cast card_pos.mpr (gn j)
      rw [eq,rate]
      apply le_of_eq
      field_simp
  by_cases e : (S \ L).Nonempty
  · have lt := sum_lt_sum_of_nonempty e (fun i h => (debit (F i) (share i (mem_sdiff.mp h).1) k).trans_lt (bound k))
    rw [sum_const,nsmul_eq_mul,mul_comm _ ((k:ℚ)+1)] at lt
    have pay : expense P (x k) V * S.card < (k+1)*(S \ L).card := by
      exact_mod_cast sumcost.trans_lt lt
    rw [card_sdiff_of_subset ls] at pay
    exact (no k _).trans (below pos pay)
  have emp := not_nonempty_iff_eq_empty.mp e
  rw [emp,sum_empty] at sumcost
  have z : expense P (x k) V * S.card ≤ 0 := by exact_mod_cast sumcost
  have free := (Nat.eq_zero_of_le_zero z)
  have ee := (Nat.mul_eq_zero.mp free).resolve_right pos.ne'
  exact (no k _).trans (ee.le.trans (Nat.zero_le _))
end EJRSchedule

namespace EJRSchedule
open Finset EJRBarrier EJRCamp EJRPaths
variable {m n : ℕ}
abbrev Mark (m : ℕ) := Ballot m × Ballot m

def live (A : Fin n → Ballot m) (S : Finset (Fin n)) (p : Mark m) : Prop :=
  p.2.Nonempty ∧ (∃ i ∈ low A S p.1 p.2, ∃ j ∈ low A S p.1 p.2, A i ≠ A j) ∧
    p.2.card * S.card / (low A S p.1 p.2).card ≤ m

def priority (A : Fin n → Ballot m) (S : Finset (Fin n)) (p : Mark m) : ℕ :=
  p.2.card * S.card / (low A S p.1 p.2).card

lemma exists_live (A : Fin n → Ballot m) (S : Finset (Fin n)) {W : Ballot m} {k : ℕ}
    (hk : k ≤ m) (no : ¬ diverse A S k W) :
    ∃ T, live A S (W,T) ∧ priority A S (W,T) ≤ k := by
  unfold diverse at no
  push Not at no
  obtain ⟨l,hl,G,gs,⟨i,hi,j,hj,ne⟩,due,cap,fail⟩ := no
  obtain ⟨T,tc,t⟩ := exists_subset_card_eq cap
  have sub : G ⊆ low A S W T := by
    intro v hv
    refine mem_filter.mpr ⟨gs hv,fun c hc => (mem_filter.mp (tc hc)).2 v hv,?_⟩
    rw [t]
    exact fail v hv
  have pos : 0 < (low A S W T).card := card_pos.mpr ⟨i,sub hi⟩
  have le : priority A S (W,T) ≤ k := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    change T.card * S.card < _
    rw [t]
    exact due.trans_le (Nat.mul_le_mul_left _ (card_le_card sub))
  exact ⟨T,⟨card_pos.mp (t.symm ▸ hl),⟨i,sub hi,j,sub hj,ne⟩,le.trans hk⟩,le⟩

lemma by_live {A : Fin n → Ballot m} {S : Finset (Fin n)} (pos : 0 < S.card)
    (U : ℕ → Ballot m) (mu : Monotone U) (money : ∀ k, paid A S k (U k))
    (out : ∀ p : Mark m, live A S p → ¬U (priority A S p) ⊆ p.1) : funded A S := by
  apply (ejr_funded_iff_diverse A S pos).mpr
  refine ⟨U,mu,fun k hk => ⟨money k,?_⟩⟩
  by_contra no
  obtain ⟨T,h,le⟩ := exists_live A S hk no
  exact out (U k,T) h (mu le)

def contact (A : Fin n → Ballot m) (S : Finset (Fin n)) (p q : Mark m) : Prop :=
  live A S p ∧ live A S q ∧
    (∃ v ∈ low A S p.1 p.2, v ∈ low A S q.1 q.2) ∧
    (low A S q.1 q.2).card < (low A S p.1 p.2).card
end EJRSchedule

open Finset EJRBarrier EJRCamp EJRPaths EJRSchedule

theorem ejr_funded_inversion {n m : ℕ} (A : Fin n → Ballot m) (S : Finset (Fin n))
    (pos : 0 < S.card) (bad : ¬funded A S) :
    ∃ a b i j : Mark m, contact A S a b ∧ a.2.card < b.2.card ∧
      Relation.ReflTransGen (contact A S) b i ∧ contact A S i j ∧
      priority A S j < priority A S i := by
  classical
  let J := {p : Mark m // live A S p}
  let W := fun j : J => j.val.1
  let T := fun j : J => j.val.2
  let G := fun j : J => low A S (W j) (T j)
  let K := fun j : J => priority A S j.val
  have gs (j : J) : G j ⊆ S := filter_subset _ _
  have gn (j : J) : (G j).Nonempty := by
    obtain ⟨i,hi,_⟩ := j.property.2.1
    exact ⟨i,hi⟩
  have votes (j : J) (i) (h : i ∈ G j) : T j ⊆ A i ∧ (A i ∩ W j).card < (T j).card :=
    (mem_filter.mp h).2
  have km (j : J) : K j ≤ m := j.property.2.2
  have due (j : J) : (T j).card * S.card < (K j+1)*(G j).card :=
    (Nat.div_lt_iff_lt_mul (card_pos.mpr (gn j))).mp (Nat.lt_succ_self (K j))
  let P := make A S pos G W T K gs gn votes km due
  have fail : ¬ realizes P := by
    intro ha
    obtain ⟨U,mu,skip,pay⟩ := actual (P:=P) A S pos G rfl (fun _ => rfl)
      (limit_lt pos) gs gn (fun j i h => (votes j i h).1) ha
    exact bad (by_live pos U mu pay (fun p h => skip ⟨p,h⟩))
  have rel {i j : J} (z : link P i j) : contact A S i.val j.val := by
    obtain ⟨⟨F,⟨v,hv,f⟩,fi,fj⟩,lt⟩ := z
    refine ⟨i.property,j.property,⟨v,f i fi,f j fj⟩,?_⟩
    have a := card_pos.mpr (gn i)
    have b := card_pos.mpr (gn j)
    change (S.card:ℚ)/(G i).card < (S.card:ℚ)/(G j).card at lt
    have le := (div_lt_div_iff₀ (by positivity : (0:ℚ) < (G i).card)
      (by positivity : (0:ℚ) < (G j).card)).mp lt
    have less := lt_of_mul_lt_mul_left le (Nat.cast_nonneg _)
    change (G j).card < (G i).card
    exact_mod_cast less
  obtain ⟨a,b,i,j,l,t,path,r,k⟩ := ejr_claims_inversion P fail
  refine ⟨a.val,b.val,i.val,j.val,rel l,t,?_,rel r,k⟩
  clear r k
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact ih.tail (rel e)
