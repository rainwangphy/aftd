import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_mean_rank_gap

Topic: social_choice   Node: ef0d03efc1c1

Provenance: original. Related work: OP-22, IN-3090. Experiments 90074, 90076 and 90081. A proposed sufficient condition for all-prefix EJR was total rank at most nr for each group with r common approvals. Compare arXiv:1612.01434, which measures representation in prefixes, and the ranking question in arXiv:2007.01795. The bound is sharp for this profile only.

There is an approval profile A on 31 voters and seven candidates with the following sharp bound. A ranking is a permutation σ of Fin 7 mapping each candidate c to its zero-based position. Its prefix of length k consists of all candidates c with σ(c) < k. For any subset G of the voters, available(G) counts the candidates approved by every member of G. For a natural number r, total(σ,G,r) sums over voters in G the number of prefix lengths k in {0,1,2,3,4,5,6} for which the voter approves fewer than r candidates in the prefix. For every σ there exist a natural r and a voter subset G with 1 ≤ r, r ≤ available(G) and 32r ≤ total(σ,G,r). There also exists one ranking σ with both of the following properties. For every G and every natural r including zero with r ≤ available(G), total(σ,G,r) ≤ 32r. For every natural k from 0 through 7 inclusive, including the empty committee at k=0, the prefix is an EJR committee of size k for A.
-/

namespace EJRDelay
open Finset
private abbrev V := Fin 31
private abbrev C := Fin 7
private abbrev T := Fin 3
private abbrev Order := Equiv.Perm C
private def ty (v : V) : T := if v.val < 7 then 0 else if v.val < 19 then 1 else 2
private def w (i : T) : ℕ := if i = 0 then 7 else 12
private def B (i : T) : Finset C :=
  if i = 0 then {1,3,5,6} else if i = 1 then {0,2,4,5,6} else {0,1,2,3,4}
private def A (v : V) := B (ty v)
private def seg (σ : Order) (k : ℕ) : Finset C := univ.filter fun c => (σ c).val < k
private def hits (σ : Order) (i : T) (k : ℕ) := (B i ∩ seg σ k).card
private def wait (σ : Order) (i : T) (r : ℕ) := ((range 7).filter fun k => hits σ i k < r).card
private def group (I : Finset T) := univ.filter fun v => ty v ∈ I
private def common (I : Finset T) := (univ.filter fun c => ∀ i ∈ I, c ∈ B i).card
private def value (σ : Order) (r : ℕ) (I : Finset T) := ∑ i ∈ I, w i * wait σ i r

private lemma counts (i : T) : (univ.filter (fun v : V => ty v = i)).card = w i := by
  fin_cases i <;> decide

private lemma expand (σ : Order) (r : ℕ) (I : Finset T) :
    (∑ v ∈ group I, wait σ (ty v) r) = value σ r I := by
  rw [← sum_fiberwise_of_maps_to (g:=ty) (s:=group I) (t:=I) (fun _ h => (mem_filter.mp h).2)]
  refine sum_congr rfl fun i hi => ?_
  have eq : (group I).filter (fun v => ty v = i) = univ.filter (fun v => ty v = i) := by
    ext v
    simp only [group,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro e
    rwa [e]
  rw [eq]
  calc
    _ = ∑ _v ∈ univ.filter (fun v => ty v = i), wait σ i r :=
      sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
    _ = _ := by rw [sum_const,counts,smul_eq_mul]

private lemma pref (σ : Order) {k : ℕ} (h : k ≤ 7) : (seg σ k).card = k := by
  calc
    _ = (univ.filter (fun c : Fin 7 => c.val < k)).card :=
      card_equiv σ (fun c => by simp [seg])
    _ = _ := by rw [Fin.card_filter_val_lt, min_eq_right h]

private lemma late (σ : Order) (i : T) {k r : ℕ} (hk : k < 7) (bad : hits σ i k < r) :
    k+1 ≤ wait σ i r := by
  rw [← card_range (k+1)]
  refine card_le_card fun j hj => mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hj; omega),?_⟩
  apply lt_of_le_of_lt _ bad
  refine card_le_card (inter_subset_inter_left ?_)
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2.trans_le (by have := mem_range.mp hj; omega)⟩

private lemma earliest (σ : Order) (i : T) {r : ℕ} (pos : 1 ≤ r) (hr : r ≤ 7) :
    r ≤ wait σ i r := by
  have ub : hits σ i (r-1) ≤ r-1 :=
    (card_le_card inter_subset_right).trans_eq (pref σ (by omega))
  have low := late σ i (k:=r-1) (r:=r) (by omega) (by omega)
  omega


private lemma balance (σ : Order) {k : ℕ} (hk : k ≤ 7) :
    hits σ 0 k + hits σ 1 k + hits σ 2 k = 2*k := by
  have eq (i : T) : hits σ i k = ∑ c ∈ seg σ k, if c ∈ B i then (1 : ℕ) else 0 := by
    rw [← card_filter,filter_mem_eq_inter,inter_comm,hits]
  rw [eq,eq,eq,← sum_add_distrib,← sum_add_distrib]
  have ev (c : C) : (if c ∈ B 0 then (1 : ℕ) else 0) +
      (if c ∈ B 1 then (1 : ℕ) else 0) + (if c ∈ B 2 then (1 : ℕ) else 0) = 2 := by
    fin_cases c <;> decide
  simp_rw [ev]
  rw [sum_const,pref σ hk,smul_eq_mul,Nat.mul_comm]

private lemma atThree (σ : Order) (i : T) (h : wait σ i 3 ≤ 4) : 2 ≤ hits σ i 3 := by
  have le : 3 ≤ hits σ i 4 := by
    by_contra! no
    have := late σ i (by decide) no
    omega
  have inc : seg σ 3 ⊆ seg σ 4 :=
    fun c hc => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2.trans (by decide)⟩
  have small : (seg σ 4 \ seg σ 3).card = 1 := by
    rw [card_sdiff_of_subset inc,pref σ (by decide),pref σ (by decide)]
  have sub : B i ∩ seg σ 4 ⊆ (B i ∩ seg σ 3) ∪ (seg σ 4 \ seg σ 3) := by
    intro c hc
    obtain ⟨a,b⟩ := mem_inter.mp hc
    by_cases old : c ∈ seg σ 3
    · exact mem_union_left _ (mem_inter.mpr ⟨a,old⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨b,old⟩)
  have b := le.trans ((card_le_card sub).trans (card_union_le _ _))
  unfold hits
  omega

private lemma lower (σ : Order) :
    ∃ (r : ℕ) (I : Finset T), 1 ≤ r ∧ r ≤ common I ∧ 32*r ≤ value σ r I := by
  by_contra! no
  have f := no 1 {0,1} (by decide) (by decide)
  have a := no 2 {0,1} (by decide) (by decide)
  have b := no 2 {0,2} (by decide) (by decide)
  have c := no 3 {1,2} (by decide) (by decide)
  simp [value,w] at f a b c
  have h1 := earliest σ 1 (r:=1) (by decide) (by decide)
  have b3 := earliest σ 1 (r:=3) (by decide) (by decide)
  have c3 := earliest σ 2 (r:=3) (by decide) (by decide)
  have lo : 1 ≤ hits σ 0 2 := by
    by_contra! bad
    have := late σ 0 (by decide) bad
    omega
  have b2 := atThree σ 1 (by omega)
  have c2 := atThree σ 2 (by omega)
  have sum : 5 ≤ hits σ 1 3 + hits σ 2 3 := by
    by_contra! bad
    have y := late σ 1 (k:=3) (r:=3) (by decide) (by omega)
    have z := late σ 2 (k:=3) (r:=3) (by decide) (by omega)
    omega
  have k := balance σ (k:=3) (by decide)
  have a2 := late σ 0 (k:=3) (r:=2) (by decide) (by omega)
  have lb : 2 ≤ hits σ 1 2 := by
    by_contra! bad
    have := late σ 1 (by decide) bad
    omega
  have lc : 2 ≤ hits σ 2 2 := by
    by_contra! bad
    have := late σ 2 (by decide) bad
    omega
  have := balance σ (k:=2) (by decide)
  omega


private def choices (G : Finset V) := (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card

private lemma upper (G : Finset V) (r : ℕ) (h : r ≤ choices G) :
    (∑ v ∈ G, wait (Equiv.refl C) (ty v) r) ≤ 32*r := by
  let I := G.image ty
  have sub : G ⊆ group I :=
    fun v hv => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hv⟩
  have ok : r ≤ common I := by
    apply h.trans
    refine card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hc).2 v hv
  have bound : r < 8 := by
    have u : common I ≤ 7 := (card_filter_le _ _).trans_eq (by simp [C])
    omega
  have table : ∀ (J : Finset T) (j : Fin 8), j.val ≤ common J →
      value (Equiv.refl C) j.val J ≤ 32*j.val := by decide +kernel
  exact (sum_le_sum_of_subset sub).trans ((expand _ _ _).le.trans (table I ⟨r,bound⟩ ok))

private lemma good {k : ℕ} (hk : k ≤ 7) : is_ejr_committee A k (seg (Equiv.refl C) k) := by
  refine ⟨pref _ hk,?_⟩
  intro r hr G co
  by_contra! bad
  have h : r*31 ≤ G.card*k := co.1
  have sz : 32*r < G.card*(k+1) := by
    have w := Nat.mul_le_mul_left G.card hk
    rw [Nat.mul_add,Nat.mul_one]
    omega
  by_cases full : k = 7
  · obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_mul_pos_right ((Nat.mul_pos hr (show 0 < 31 by decide)).trans_le h))
    apply not_lt_of_ge (co.2.trans (card_le_card ?_)) (bad v hv)
    intro c hc
    exact mem_inter.mpr ⟨(mem_filter.mp hc).2 v hv,mem_filter.mpr ⟨mem_univ _,full.symm ▸ c.isLt⟩⟩
  have le : (∑ _v ∈ G, (k+1)) ≤ ∑ v ∈ G, wait (Equiv.refl C) (ty v) r :=
    sum_le_sum fun v hv => late _ _ (by omega : k < 7) (bad v hv)
  rw [sum_const,smul_eq_mul] at le
  exact (not_lt_of_ge (le.trans (upper G r co.2))) sz
end EJRDelay


open Finset

theorem ejr_mean_rank_gap :
    ∃ A : Fin 31 → Finset (Fin 7),
      let total := fun (σ : Equiv.Perm (Fin 7)) (G : Finset (Fin 31)) (r : ℕ) =>
        ∑ i ∈ G, ((Finset.range 7).filter fun k =>
          (A i ∩ Finset.univ.filter (fun c => (σ c).val < k)).card < r).card
      let available := fun (G : Finset (Fin 31)) =>
        (Finset.univ.filter fun c => ∀ i ∈ G, c ∈ A i).card
      (∀ σ, ∃ (r : ℕ) (G : Finset (Fin 31)), 1 ≤ r ∧ r ≤ available G ∧ 32*r ≤ total σ G r) ∧
      (∃ σ, (∀ (G : Finset (Fin 31)) (r : ℕ), r ≤ available G → total σ G r ≤ 32*r) ∧
        ∀ k ≤ 7, is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k)) := by
  refine ⟨EJRDelay.A,fun σ => ?_,Equiv.refl _,EJRDelay.upper,fun _ hk => EJRDelay.good hk⟩
  obtain ⟨r,I,hr,cost,bound⟩ := EJRDelay.lower σ
  refine ⟨r,EJRDelay.group I,hr,cost.trans (card_le_card ?_),bound.trans (EJRDelay.expand σ r I).ge⟩
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,fun v hv => (mem_filter.mp hc).2 (EJRDelay.ty v) (mem_filter.mp hv).2⟩
