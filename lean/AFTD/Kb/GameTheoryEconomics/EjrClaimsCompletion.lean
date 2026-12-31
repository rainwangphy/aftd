import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRankingBarrierIff
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative

/-!
# ejr_claims_completion

Topic: social_choice   Node: f9f9d6d162c8

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

For finite claims with committee W, nonempty label T, deadline, positive charge per choice and a monotone budget, let the allowed test families be jointly compatible, cover the indices and have each claim’s full charge within budget by its deadline. Suppose the remaining claims L have nondecreasing unit charges over strictly increasing deadlines on each allowed family. A partial plan as in possible, which already excludes committees outside L and reserves enough distinct chosen labels for earlier charges on each still threatened family, extends in the sense that there exists a plan realizing all claims with the required expense and charge bounds.
-/

namespace EJRSchedule
open Finset EJRBarrier
structure Claims (J : Type) (m : ℕ) where
  W : J → Ballot m
  T : J → Ballot m
  due : J → ℕ
  rate : J → ℚ
  limit : ℕ → ℚ
  test : Finset J → Prop
  allowed : ∀ F, test F → compatible W T F
  real : ∀ i, ∃ F, test F ∧ i ∈ F
  pos : ∀ i, 0 < rate i
  nonneg : ∀ k, 0 ≤ limit k
  mono : Monotone limit
  fits : ∀ i, (T i).card * rate i ≤ limit (due i)
  time : ∀ i, due i ≤ m

variable {J : Type} [Fintype J] {m : ℕ}

def near (P : Claims J m) (i j : J) := ∃ F, P.test F ∧ i ∈ F ∧ j ∈ F

def expense (P : Claims J m) (x : J → ℕ) (V : Ballot m) :=
  ∑ i, if P.T i ⊆ V then 0 else x i

def load (q : J → ℚ) (F : Finset J) (x : J → ℕ) : ℚ :=
  ∑ i ∈ F, (x i : ℚ) * q i

def realizes (P : Claims J m) : Prop :=
  ∃ U : ℕ → Ballot m, ∃ x : ℕ → J → ℕ, Monotone U ∧
    (∀ i, ¬U (P.due i) ⊆ P.W i) ∧
    (∀ k V, (U k \ V).card ≤ expense P (x k) V) ∧
    ∀ F, P.test F → ∀ k, load P.rate F (x k) ≤ P.limit k

lemma missing (P : Claims J m) (i : J) : ¬P.T i ⊆ P.W i := by
  obtain ⟨F,h,f⟩ := P.real i
  exact fun s => (P.allowed F h i f).not_ge
    (card_le_card (subset_inter (fun _ u => mem_biUnion.mpr ⟨i,f,u⟩) s))

lemma load_more [DecidableEq J] (q : J → ℚ) (F : Finset J) (x : J → ℕ) (j : J) :
    load q F (fun i => x i + if i = j then 1 else 0) =
      load q F x + if j ∈ F then q j else 0 := by
  simp only [load,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_mul,ite_mul,
    one_mul,zero_mul,sum_add_distrib,Finset.sum_ite_eq']

def possible (P : Claims J m) (L : Finset J)
    (U : ℕ → Ballot m) (x : ℕ → J → ℕ) (B : Finset J → Ballot m) : Prop :=
  Monotone U ∧ (∀ i, i ∉ L → ¬U (P.due i) ⊆ P.W i) ∧
    (∀ k V, (U k \ V).card ≤ expense P (x k) V) ∧
    (∀ F : Finset J, P.test F → ∀ k, load (P.rate) F (x k) ≤ P.limit k) ∧
    ∀ j ∈ L, U (P.due j) ⊆ P.W j → ∀ F : Finset J, P.test F → j ∈ F →
      B F ⊆ F.biUnion P.T ∩ U (P.due j) ∧ ∀ k,
      load (P.rate) F (x k) ≤ ((B F).card:ℚ) * P.rate j

lemma pay_step [DecidableEq J] (P : Claims J m) {L : Finset J}
    {U : ℕ → Ballot m} {x : ℕ → J → ℕ} {B : Finset J → Ballot m} (ok : possible P L U x B)
    {j : J} (jl : j ∈ L)
    (first : ∀ i ∈ L, (P.due j) ≤ (P.due i))
    (cheap : ∀ i ∈ L, ∀ F, P.test F → j ∈ F → i ∈ F → P.rate j ≤ P.rate i) :
    ∃ U' x' B', possible P (L.erase j) U' x' B' := by
  classical
  obtain ⟨mu,av,num,charge,before⟩ := ok
  by_cases h : U (P.due j) ⊆ P.W j
  case neg =>
    refine ⟨U,x,B,mu,?_,num,charge,fun i hi => before i (mem_erase.mp hi).2⟩
    intro i miss
    by_cases e : i = j
    · exact e.symm ▸ h
    exact av i (fun a => miss (mem_erase.mpr ⟨e,a⟩))
  obtain ⟨c,ct,cw⟩ := not_subset.mp (missing P j)
  let U' (k : ℕ) := if (P.due j) ≤ k then insert c (U k) else U k
  let x' (k : ℕ) := if (P.due j) ≤ k then (fun i => x k i + if i = j then 1 else 0) else x k
  have sub (k : ℕ) : U k ⊆ U' k := by unfold U'; split <;> simp
  have step (F : Finset J) (k : ℕ) :
      load (P.rate) F (x' k) = load (P.rate) F (x k) +
        if (P.due j) ≤ k ∧ j ∈ F then P.rate j else 0 := by
    by_cases a : (P.due j) ≤ k
    · simp only [x',if_pos a,load_more,a,true_and]
    simp [x',a]
  let B' (F : Finset J) := if j ∈ F then insert c (B F) else B F
  refine ⟨U',x',B',?_,?_,?_,?_,?_⟩
  · intro a b le
    by_cases ja : (P.due j) ≤ a
    · simp only [U',if_pos ja,if_pos (ja.trans le)]
      exact insert_subset_insert c (mu le)
    simpa only [U',if_neg ja] using (mu le).trans (sub b)
  · intro i miss ui
    by_cases e : i = j
    · subst i
      exact cw (ui (by simp [U']))
    exact av i (fun il => miss (mem_erase.mpr ⟨e,il⟩)) ((sub _).trans ui)
  · intro k V
    by_cases a : (P.due j) ≤ k
    case neg => simpa [U',x',a] using num k V
    have eq : expense P (x' k) V = expense P (x k) V + if P.T j ⊆ V then 0 else 1 := by
      unfold expense
      rw [show (if P.T j ⊆ V then 0 else 1 : ℕ) =
        ∑ i, if i = j then (if P.T i ⊆ V then 0 else 1) else 0 by simp, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases e : i = j
      · subst i
        by_cases v : P.T j ⊆ V <;> simp [x',a,v]
      simp [x',a,e]
    rw [eq]
    by_cases included : P.T j ⊆ V
    · rw [if_pos included,add_zero]
      apply le_trans _ (num k V)
      apply card_le_card
      intro u hu
      obtain ⟨hw,hv⟩ := mem_sdiff.mp hu
      simp only [U',if_pos a,mem_insert] at hw
      exact mem_sdiff.mpr ⟨hw.resolve_left (fun e => hv (e.symm ▸ included ct)),hv⟩
    rw [if_neg included]
    have sub' : U' k \ V ⊆ insert c (U k \ V) := by
      intro u hu
      obtain ⟨hw,hv⟩ := mem_sdiff.mp hu
      simp only [U',if_pos a,mem_insert] at hw
      exact mem_insert.mpr (hw.imp_right fun z => mem_sdiff.mpr ⟨z,hv⟩)
    exact (card_le_card sub').trans ((card_insert_le _ _).trans (Nat.add_le_add_right (num k V) 1))
  · intro F hf k
    rw [step]
    split
    case isFalse => simpa using charge F hf k
    next p =>
      obtain ⟨s,z0⟩ := before j jl h F hf p.2
      have ub := (card_le_card (s.trans (inter_subset_inter Subset.rfl h))).trans_lt (P.allowed F hf j p.2)
      have z := z0 k
      have lt : ((B F).card:ℚ) + 1 ≤ (P.T j).card := by exact_mod_cast Nat.succ_le_of_lt ub
      have nn : 0 ≤ P.rate j := (P.pos _).le
      calc
        _ ≤ (((B F).card:ℚ)+1) * P.rate j := by rw [add_mul,one_mul]; gcongr
        _ ≤ ((P.T j).card:ℚ) * P.rate j := mul_le_mul_of_nonneg_right lt nn
        _ ≤ P.limit (P.due j) := P.fits j
        _ ≤ P.limit k := P.mono p.1
  intro i il ui F hf ii
  have le := first i (mem_erase.mp il).2
  obtain ⟨s,old⟩ := before i (mem_erase.mp il).2 ((sub _).trans ui) F hf ii
  have nn : 0 ≤ P.rate i := (P.pos _).le
  have ss := s.trans (inter_subset_inter Subset.rfl (sub (P.due i)))
  by_cases jf : j ∈ F
  case neg =>
    simp only [B',if_neg jf]
    refine ⟨ss,fun k => ?_⟩
    rw [step]; simpa [jf] using old k
  have inF : c ∈ F.biUnion P.T := mem_biUnion.mpr ⟨j,jf,ct⟩
  have out : c ∉ B F := fun hc => cw (h (mem_inter.mp ((before j jl h F hf jf).1 hc)).2)
  simp only [B',if_pos jf]
  refine ⟨insert_subset (mem_inter.mpr ⟨inF,by simp [U',le]⟩) ss,fun k => ?_⟩
  rw [step,card_insert_of_notMem out,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add (old k) (by split; exact cheap i (mem_erase.mp il).2 F hf jf ii; exact nn)

def aligned (P : Claims J m) (L : Finset J) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, ∀ F, P.test F → i ∈ F → j ∈ F →
    (P.due i) < (P.due j) → P.rate i ≤ P.rate j

lemma discharge (P : Claims J m) (L : Finset J) (ord : aligned P L)
    (start : ∃ U x B, possible P L U x B) : realizes P := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    obtain ⟨U,x,B,s⟩ := start
    by_cases ne : L.Nonempty
    case neg =>
      exact ⟨U,x,s.1,fun j => s.2.1 j (fun h => ne ⟨_,h⟩),s.2.2.1,s.2.2.2.1⟩
    obtain ⟨a,ha,small⟩ := exists_min_image L (fun i => (P.due i)) ne
    let D := L.filter fun i => (P.due i) = (P.due a)
    obtain ⟨j,hj,low⟩ := exists_min_image D (P.rate) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    obtain ⟨jl,eq⟩ := mem_filter.mp hj
    have first (i) (hi : i ∈ L) : (P.due j) ≤ (P.due i) := eq.le.trans (small i hi)
    apply ih _ (erase_ssubset jl)
    · exact fun i hi u hu => ord i (mem_erase.mp hi).2 u (mem_erase.mp hu).2
    apply pay_step P s jl first
    intro i il F hf jf fi
    rcases (first i il).eq_or_lt with h|h
    · exact low i (mem_filter.mpr ⟨il,h.symm.trans eq⟩)
    exact ord j jl i il F hf jf fi h

end EJRSchedule

open Finset EJRBarrier EJRSchedule

theorem ejr_claims_completion {J : Type} [Fintype J] {m : ℕ} (P : Claims J m) (L : Finset J) (ord : aligned P L)
    (start : ∃ U x B, possible P L U x B) : realizes P := by
  exact discharge P L ord start
