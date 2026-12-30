import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDenseReduction
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive

/-!
# not_ejr_prepaid_dense_prices

Topic: social_choice   Node: 0dcaa565292e

Provenance: helper lemma. IN-3549, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Strengthening of ejr_prepaid_schemes_exist using the deletion and extension argument of IN-3506. Proposed two-price step in ejr_prepaid_dense_reduction. A failure would rule out only this strengthening.

The next assertion is false. Give each voter mass a/n. Assume positive n,a, an integer t at least four, a set S among n voters, seeds D contained in S and a finite family F of subsets of S. Each demand has mass at least 1+1/t, more than one quota of mass outside D, and at least one seed. For every proper subfamily B, the number of demands in B plus the mass of voters in S outside both D and the union of B is strictly smaller than for F. Then F has an EJRPrepaid.scheme at scale t with prices at least t−1 on S and exactly t on D.
-/

namespace EJRBreak
open Finset EJRPrepaid EJRThree
abbrev I := Fin 3 × Fin 257
abbrev T : ℕ := 1000000
abbrev Q : ℕ := 1000000000000
def sd (i : I) : ℕ := if i.2=0 then 1 else 10
def pairSize (i j : I) : ℕ :=
  if i.1=j.1 then 1000000000 else if i.2=0 ∨ j.2=0 then 0 else 50
def due (i : I) (k : ℕ) : ℕ := (T-sd i)*k + T*(sd i)*(k+1-T)
def loss {n : ℕ} (D : Finset (Fin n)) (M : Blocks n) (S : Finset (Fin n))
    (P : Finset (Finset (Fin n))) (c : Fin n → ℕ) (v : Fin n) : ℕ :=
  if v ∈ D then 0 else
    (T-1)*(deg M v+jr (rest S D P) v-T-1) +
    (if c v = T then T+1-deg M v-jr (rest S D P) v else 0)

structure Data {n : ℕ} (D : Finset (Fin n)) (V : I → Finset (Fin n)) : Prop where
  inj : Function.Injective V
  size : ∀ i, (V i).card = Q+T
  seeds : ∀ i, (V i ∩ D).card = sd i
  sep : ∀ i j, i ≠ j → Disjoint (V i ∩ D) (V j)
  pairs : ∀ i j, i ≠ j → (V i ∩ V j).card = pairSize i j
  two : ∀ v, (univ.filter (fun i => v ∈ V i)).card ≤ 2
end EJRBreak

namespace EJRBreak
open Finset
namespace Incidence
set_option maxHeartbeats 1000000

lemma pairBound (i j : I) : pairSize i j ≤ 1000000000 := by
  unfold pairSize
  split_ifs <;> omega

lemma pairSymm (i j : I) : pairSize i j = pairSize j i := by
  unfold pairSize
  simp only [eq_comm (a := i.1) (b := j.1), or_comm]

def used (i : I) : ℕ := ∑ j ∈ (univ.erase i), pairSize i j
def count (i j : I) : ℕ := if j = i then Q+T-used i else pairSize i j

lemma usedBound (i : I) : used i ≤ 771000000000 := by
  unfold used
  refine (sum_le_card_nsmul _ _ 1000000000 (fun j _ => pairBound i j)).trans ?_
  have h : (univ.erase i).card ≤ 771 := by
    apply (card_le_univ _).trans
    simp [I, Fintype.card_prod]
  rw [smul_eq_mul]
  omega

lemma total (i : I) : ∑ j, count i j = Q+T := by
  rw [← add_sum_erase univ (count i) (mem_univ i)]
  have aux : (∑ j ∈ univ.erase i, count i j) = used i := by
    exact sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
  rw [aux, count, if_pos rfl]
  have h := usedBound i
  unfold Q T
  omega

lemma countBound (i j : I) : count i j ≤ 2*Q := by
  have h := pairBound i j
  unfold count
  split <;> unfold Q <;> first | unfold T; omega | omega

lemma sdBound (i : I) : sd i ≤ count i i := by
  have h := usedBound i
  rw [count, if_pos rfl]
  unfold sd Q T
  split <;> omega

variable {n : ℕ} (φ : (Finset I × Fin (2*Q)) ≃ Fin n)

def pool (s : Finset I) (m : ℕ) : Finset (Fin n) :=
  univ.filter fun v => (φ.symm v).1 = s ∧ (φ.symm v).2.val < m

lemma inPool {s : Finset I} {m : ℕ} {v : Fin n} :
    v ∈ pool φ s m ↔ (φ.symm v).1 = s ∧ (φ.symm v).2.val < m := by
  simp [pool]

lemma poolCard (s : Finset I) (m : ℕ) (h : m ≤ 2*Q) : (pool φ s m).card = m := by
  let g : Fin m → Fin n := fun k => φ (s, Fin.castLE h k)
  have inj : Function.Injective g := by
    intro k l eq
    have e := congrArg Prod.snd (φ.injective eq)
    exact Fin.ext (congrArg (@Fin.val (2*Q)) e)
  have image : pool φ s m = univ.image g := by
    ext v
    rw [inPool, mem_image]
    constructor
    · rintro ⟨a,b⟩
      refine ⟨⟨_, b⟩, mem_univ _, ?_⟩
      apply φ.symm.injective
      dsimp only [g]
      rw [φ.symm_apply_apply]
      exact Prod.ext a.symm (Fin.ext rfl)
    · rintro ⟨k, _, rfl⟩
      simp [g, k.isLt]
  rw [image, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

def row (i : I) : Finset (Fin n) :=
  univ.filter fun v => ∃ j : I, (φ.symm v).1 = {i,j} ∧ (φ.symm v).2.val < count i j
def seeds : Finset (Fin n) :=
  univ.filter fun v => ∃ j : I, v ∈ pool φ {j} (sd j)

lemma inRow {i : I} {v : Fin n} :
    v ∈ row φ i ↔ ∃ j : I, (φ.symm v).1 = {i,j} ∧ (φ.symm v).2.val < count i j := by
  simp only [row, mem_filter, mem_univ, true_and]

lemma key {i : I} {v : Fin n} (h : v ∈ row φ i) : i ∈ (φ.symm v).1 := by
  obtain ⟨j, e, _⟩ := (inRow φ (i:=i) (v:=v)).mp h
  rw [e]
  exact mem_insert_self _ _

lemma rowCard (i : I) : (row φ i).card = Q+T := by
  have eq : row φ i = univ.biUnion fun j : I => pool φ {i,j} (count i j) := by
    ext v
    simp only [inRow, mem_biUnion, mem_univ, true_and, inPool]
  rw [eq, card_biUnion, ← total i]
  · exact sum_congr rfl fun j _ => poolCard φ _ _ (countBound i j)
  intro j _ k _ hjk
  refine disjoint_left.mpr ?_
  intro v hj hk
  have e := ((inPool φ).mp hj).1.symm.trans ((inPool φ).mp hk).1
  have a : j = i ∨ j = k := by
    have hj' : j ∈ ({i,k} : Finset I) := e ▸ (by simp : j ∈ ({i,j} : Finset I))
    simpa using hj'
  have b : k = i ∨ k = j := by
    have hk' : k ∈ ({i,j} : Finset I) := e.symm ▸ (by simp : k ∈ ({i,k} : Finset I))
    simpa using hk'
  exact hjk ((a.resolve_right hjk).trans (b.resolve_right (Ne.symm hjk)).symm)

lemma slice (i : I) : row φ i ∩ seeds φ = pool φ {i} (sd i) := by
  ext v
  rw [mem_inter]
  constructor
  · rintro ⟨a,b⟩
    unfold seeds at b
    obtain ⟨j,hj⟩ := (mem_filter.mp b).2
    have hv := key φ a
    rw [((inPool φ).mp hj).1, mem_singleton] at hv
    subst j
    exact hj
  · intro h
    refine ⟨(inRow φ (i:=i) (v:=v)).mpr ⟨i, ?_, ((inPool φ).mp h).2.trans_le (sdBound i)⟩,
      mem_filter.mpr ⟨mem_univ _,i,h⟩⟩
    simpa using ((inPool φ).mp h).1

lemma intersection (i j : I) (ne : i ≠ j) :
    row φ i ∩ row φ j = pool φ {i,j} (pairSize i j) := by
  ext v
  rw [mem_inter, inPool]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨k,e,lt⟩ := (inRow φ (i:=i) (v:=v)).mp a
    have hk := key φ b
    rw [e, mem_insert, mem_singleton] at hk
    have eq := hk.resolve_left (Ne.symm ne)
    subst k
    rw [count, if_neg (Ne.symm ne)] at lt
    exact ⟨e,lt⟩
  · rintro ⟨a,b⟩
    refine ⟨(inRow φ (i:=i) (v:=v)).mpr ⟨j,a,?_⟩, (inRow φ (i:=j) (v:=v)).mpr ⟨i,a.trans (pair_comm _ _),?_⟩⟩
    · rwa [count,if_neg (Ne.symm ne)]
    · rwa [count,if_neg ne,pairSymm j i]

theorem data : Data (seeds φ) (row φ) := by
  have pair (i j : I) (ne : i ≠ j) : (row φ i ∩ row φ j).card = pairSize i j := by
    rw [intersection φ i j ne]
    exact poolCard φ _ _ ((pairBound i j).trans (by decide))
  refine ⟨?_, rowCard φ, ?_, ?_, pair, ?_⟩
  · intro i j eq
    by_contra ne
    have p := pair i j ne
    rw [eq, inter_self, rowCard] at p
    have h := pairBound i j
    unfold Q T at p
    omega
  · intro i
    rw [slice]
    exact poolCard φ _ _ ((sdBound i).trans (countBound i i))
  · intro i j ne
    rw [slice, disjoint_left]
    intro v h hj
    have a := key φ (i:=j) (v:=v) hj
    rw [((inPool φ).mp h).1, mem_singleton] at a
    exact ne a.symm
  · intro v
    by_cases h : ∃ i, v ∈ row φ i
    · obtain ⟨i,hi⟩ := h
      obtain ⟨j,e,_⟩ := (inRow φ (i:=i) (v:=v)).mp hi
      have sub : univ.filter (fun k => v ∈ row φ k) ⊆ (φ.symm v).1 :=
        fun _ hk => key φ (mem_filter.mp hk).2
      apply (card_le_card sub).trans
      rw [e]
      simpa using card_insert_le i ({j} : Finset I)
    · have emp : univ.filter (fun k => v ∈ row φ k) = ∅ :=
        by ext k; simp [show ¬ v ∈ row φ k from fun e => h ⟨k,e⟩]
      rw [emp, card_empty]
      omega

end Incidence

theorem ejr_break_data : ∃ (n a : ℕ), 0<n ∧ 0<a ∧ n=a*Q ∧
    ∃ (D : Finset (Fin n)) (V : I → Finset (Fin n)), Data D V := by
  let a := Fintype.card (Finset I) * 2
  have ha : 0 < a := Nat.mul_pos Fintype.card_pos (by decide)
  have eq : Fintype.card (Finset I × Fin (2*Q)) = a*Q := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_assoc _ _ _).symm
  let φ := Fintype.equivFinOfCardEq eq
  exact ⟨a*Q, a, Nat.mul_pos ha (by decide), ha, rfl, _, _, Incidence.data φ⟩

end EJRBreak

namespace EJRBreak
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
  {P : Finset (Finset (Fin n))} {M : Blocks n} {c : Fin n → ℕ}
  {m : I → ℕ}

lemma incidenceB (d : Data D V) (l : inside (univ.image V) M) :
    ∃ m : I → ℕ, (∀ v, deg M v = ∑ i : I, if v ∈ V i then m i else 0) ∧
      M.length = ∑ i, m i ∧ (∀ i, V i ∈ M → 1 ≤ m i) := by
  induction M with
  | nil => exact ⟨fun _ => 0,by simp [nil],by simp,by simp⟩
  | cons G M ih =>
    obtain ⟨i,_,rfl⟩ := mem_image.mp (l G List.mem_cons_self)
    obtain ⟨m,h,k,u⟩ := ih (fun G g => l G (List.mem_cons_of_mem _ g))
    refine ⟨fun j => m j + if i=j then 1 else 0,?_,?_,?_⟩
    · intro v
      have e (j) : (if v ∈ V j then m j+(if i=j then 1 else 0) else 0) =
          (if v ∈ V j then m j else 0) + if i=j then (if v ∈ V i then 1 else 0) else 0 := by
        by_cases x : i=j
        · subst j; by_cases w : v ∈ V i <;> simp [w]
        simp [x]
      simp only [more,h,e,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    · simp [k,sum_add_distrib]
    intro j g
    rcases List.mem_cons.mp g with eq|q
    · rw [d.inj eq]; simp
    exact (u j q).trans (Nat.le_add_right _ _)

def bucket (g : Fin 3) := univ.filter fun i : I => i.1=g

lemma bucket_card (g : Fin 3) : (bucket g).card = 257 := by
  have eq : bucket g = ({g} : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 257)) := by
    ext ⟨i,j⟩
    simp [bucket,eq_comm]
  simp [eq]

lemma byBucket (f : I → ℕ) :
    ∑ i, f i = ∑ g, ∑ i ∈ bucket g, f i := by
  simp only [bucket,sum_filter]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (g : Fin 3) (i : I) => if i.1=g then f i else 0)]
  simp

lemma sum_in {α : Type} {U : Finset α} (f : α → ℕ) {i j : α}
    (a : i ∈ U) (b : j ∈ U) (k : i ≠ j) :
    f i + f j ≤ ∑ v ∈ U, f v := by
  classical
  have e := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨k.symm,b⟩ : j ∈ U.erase i)
  exact (Nat.add_le_add_left e _).trans (le_of_eq (add_sum_erase U f a))

lemma protect (d : Data D V)
    (cnt : ∀ v, deg M v = ∑ i : I, if v ∈ V i then m i else 0)
    {i j : I} (ne : i ≠ j) (c : Fin n → ℕ) (P : Finset (Finset (Fin n))) :
    (V i ∩ V j).card*((T-1)*(m i + m j - T - 1)) ≤ ∑ v, loss D M univ P c v := by
  let L := loss D M univ P c
  calc
    _ = ∑ _v ∈ V i ∩ V j, (T-1)*(m i + m j - T - 1) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ v ∈ V i ∩ V j, L v := by
      apply sum_le_sum
      intro v hv
      obtain ⟨hi,hj⟩ := mem_inter.mp hv
      have x : v ∉ D := fun w => disjoint_left.mp (d.sep i j ne) (mem_inter.mpr ⟨hi,w⟩) hj
      have y : m i + m j ≤ deg M v := by
        rw [cnt]
        simpa only [if_pos hi,if_pos hj] using sum_in (fun a => if v ∈ V a then m a else 0)
          (mem_univ i) (mem_univ j) ne
      unfold L; rw [loss,if_neg x]
      exact (Nat.mul_le_mul_left _ (show m i+m j-T-1 ≤ deg M v+jr (rest univ D P) v-T-1 by omega)).trans
        (Nat.le_add_right _ _)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
end EJRBreak

namespace EJRBreak
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1800000

private theorem budgetIncidence {n : ℕ} (V : I → Finset (Fin n)) (x : I → ℕ)
    (A : Finset (Fin n)) :
    (∑ v ∈ A, ∑ i : I, if v ∈ V i then x i else 0) =
    ∑ i : I, (V i ∩ A).card * x i := by
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  have h : A.filter (fun v => v ∈ V i) = V i ∩ A := by
    ext v
    rw [mem_filter,mem_inter,and_comm]
  rw [← sum_filter,h,sum_const,smul_eq_mul]

theorem ejr_break_budget {n a : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    {P : Finset (Finset (Fin n))} {M : Blocks n} {c r : Fin n → ℕ}
    (d : Data D V) (ha : 0<a) (eq : n=a*Q)
    (s : EJRPrepaid.scheme univ D (univ.image V) P a T T M c r)
    (rate : ∀ v : Fin n, T-1 ≤ c v ∧ (v ∈ D → c v=T)) (m : I → ℕ)
    (cnt : ∀ v, EJRThree.deg M v = ∑ i : I, if v ∈ V i then m i else 0)
    (len : M.length = ∑ i, m i) :
    (∑ i, due i (m i)) + (∑ v, loss D M univ P c v) ≤ ((P.biUnion id) \ D).card := by
  obtain ⟨_,_,_,_,_,loc,bal,_⟩ := s
  have lower : T * (M.length*Q + (D.card+(univ : Finset (Fin n)).card)) ≤ ∑ v, r v := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [mul_assoc,add_mul,mul_assoc M.length,mul_comm Q a,←eq]
    exact bal
  have one (v : Fin n) (_ : v ∈ univ) :
      r v + loss D M univ P c v + (if v ∈ D then T*(deg M v+1-T) else 0) ≤
      T + (if v ∈ D then T else 0) + (T-1)*deg M v +
        (if v ∈ D then deg M v else 0) + jr ((P.biUnion id) \ D) v := by
    obtain ⟨cp,_,upper⟩ := loc v (mem_univ _)
    obtain ⟨lo,paid⟩ := rate v
    by_cases seed : v ∈ D
    · simp only [paid seed,initial,bonus,jr,rest,mem_sdiff,mem_univ,seed,loss,
        if_true,not_true_eq_false,and_false,false_and,if_false,T] at upper ⊢
      omega
    have rate' : c v = T ∨ c v = T-1 := by omega
    rcases rate' with rt|rt <;> by_cases p : v ∈ P.biUnion id <;>
      simp [rt,initial,bonus,jr,rest,seed,p,loss,T] at upper ⊢ <;> omega
  have all := sum_le_sum one
  have fil : univ.filter (fun v => v ∈ D) = D := by ext; simp
  simp only [sum_add_distrib,← sum_filter,fil,sum_const,smul_eq_mul,← mul_sum,
    sumJ (subset_univ ((P.biUnion id) \ D))] at all
  have hits : (∑ v, deg M v) = (Q+T)*M.length := by
    simp only [cnt,budgetIncidence,inter_univ,d.size,← mul_sum,len]
  have seedHits : (∑ v ∈ D, deg M v) = ∑ i : I, sd i * m i := by
    simp only [cnt,budgetIncidence,d.seeds]
  have seedLoss : (∑ i : I, sd i * (m i+1-T)) ≤ ∑ v ∈ D, (deg M v+1-T) := by
    simp_rw [← d.seeds]
    rw [← budgetIncidence V (fun i => m i+1-T) D]
    refine sum_le_sum ?_
    intro v hv
    by_cases ex : ∃ i, v ∈ V i
    · obtain ⟨i,hi⟩ := ex
      have excl (j : I) (_ : j ∈ univ) (ne : j ≠ i) : v ∉ V j :=
        fun hj => disjoint_left.mp (d.sep i j ne.symm) (mem_inter.mpr ⟨hi,hv⟩) hj
      rw [cnt,sum_eq_single_of_mem i (mem_univ _) (fun j hj ne => if_neg (excl j hj ne)),
        sum_eq_single_of_mem i (mem_univ _) (fun j hj ne => if_neg (excl j hj ne)),
        if_pos hi,if_pos hi]
    push Not at ex
    simp [ex]
  have per (i : I) (_ : i ∈ univ) :
      due i (m i) + sd i*m i = T*m i + T*(sd i*(m i+1-T)) := by
    have le : sd i ≤ T := by unfold sd T; split <;> omega
    unfold due
    rw [add_right_comm,←add_mul,Nat.sub_add_cancel le,mul_assoc T (sd i)]
  have payment := sum_congr (s₁:=univ) rfl per
  simp only [sum_add_distrib,← mul_sum,←len] at payment
  rw [hits,seedHits] at all
  simp only [T,Q] at payment seedLoss lower all
  omega

end EJRBreak

namespace EJRBreak
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1800000

theorem ejr_break_promo {n a : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    {P : Finset (Finset (Fin n))} (d : Data D V) (ha : 0<a) (eq : n=a*Q)
    (pf : P ⊆ univ.image V) (af : afford univ D a P) :
    let R := univ.filter (fun i => V i ∈ P)
    let W := ((P.biUnion id) \ D).card
    R.card ≤ 3 ∧ W ≤ R.card*Q+(∑ i ∈ R, (T-sd i)) ∧
      (W = R.card*Q+(∑ i ∈ R, (T-sd i)) →
       ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (V i ∩ V j).card = 0) := by
  intro R W
  let f := fun i => V i \ D
  have imageP : R.image V = P := by
    ext G
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (pf h)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
  have cardP : P.card = R.card := by
    rw [← imageP,card_image_of_injective _ d.inj]
  have rep : W = (R.biUnion f).card := by
    unfold W
    rw [← imageP]
    congr 1
    ext v
    simp [f,mem_biUnion]
    grind
  have lower : R.card*Q ≤ W := by
    have cut := card_sdiff_add_card_inter (univ \ D) (P.biUnion id)
    have e : (univ \ D) ∩ P.biUnion id = P.biUnion id \ D := by
      ext x
      simp [and_comm]
    rw [e] at cut
    change (rest univ D P).card + W = (univ \ D).card at cut
    unfold afford at af
    have fee : R.card*n = R.card*Q*a := by rw [eq,mul_comm a Q,← mul_assoc]
    rw [cardP,fee,← cut,add_mul] at af
    apply Nat.le_of_mul_le_mul_right _ ha
    omega
  have col (i) : (f i).card = Q+(T-sd i) := by
    have h := card_sdiff_add_card_inter (V i) D
    rw [d.seeds,d.size] at h
    have sdi : sd i ≤ T := by unfold sd T; split <;> omega
    dsimp only [f]
    omega
  have total : (∑ i ∈ R, (f i).card) = R.card*Q + ∑ i ∈ R, (T-sd i) := by
    simp only [col,sum_add_distrib,sum_const,smul_eq_mul]
  have both (i) (hi : i ∈ R) (j) (hj : j ∈ R) (ne : i ≠ j) :
      W + (V i ∩ V j).card ≤ R.card*Q + ∑ k ∈ R, (T-sd k) := by
    have ov : V i ∩ V j ⊆ f i ∩ (R.erase i).biUnion f := by
      intro v hv
      obtain ⟨vi,vj⟩ := mem_inter.mp hv
      have vd : v ∉ D := fun hd =>
        disjoint_left.mp (d.sep i j ne) (mem_inter.mpr ⟨vi,hd⟩) vj
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨vi,vd⟩,mem_biUnion.mpr
        ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,mem_sdiff.mpr ⟨vj,vd⟩⟩⟩
    have base : f i ∪ (R.erase i).biUnion f = R.biUnion f := by
      rw [← biUnion_insert,insert_erase hi]
    have h := card_union_add_card_inter (f i) ((R.erase i).biUnion f)
    rw [base,← rep] at h
    have le := card_le_card ov
    have rem : ((R.erase i).biUnion f).card ≤ ∑ k ∈ R.erase i, (f k).card := card_biUnion_le
    have es := sum_erase_add _ (fun k => (f k).card) hi
    rw [total] at es
    omega
  have cap : (∑ i ∈ R, (T-sd i)) ≤ 771*T := by
    have bound : R.card ≤ 771 := by
      simpa only [I,Fintype.card_prod,Fintype.card_fin] using card_le_univ R
    calc
      _ ≤ ∑ _i ∈ R, T := sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = R.card*T := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right T bound
  have inj : Set.InjOn Prod.fst (R : Set I) := by
    intro i hi j hj same
    by_contra ne
    have h := both i hi j hj ne
    rw [d.pairs _ _ ne,pairSize,if_pos same] at h
    change (∑ i ∈ R, (T-sd i)) ≤ 771000000 at cap
    omega
  refine ⟨?_,?_,?_⟩
  · rw [← card_image_of_injOn inj]
    simpa only [Fintype.card_fin] using card_le_univ (R.image Prod.fst)
  · rw [rep,←total]
    exact card_biUnion_le
  intro h i hi j hj ne
  have step := both i hi j hj ne
  omega

end EJRBreak

namespace EJRBreak
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1600000

private lemma leafTouch {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    (d : Data D V) {i j : I} (z : i.2=0) {v : Fin n} (hi : v ∈ V i) (hj : v ∈ V j) :
    i.1 = j.1 := by
  by_contra ne
  have ij : i ≠ j := fun h => ne (congrArg Prod.fst h)
  have h := card_pos.mpr (show (V i ∩ V j).Nonempty from ⟨v,mem_inter.mpr ⟨hi,hj⟩⟩)
  rw [d.pairs i j ij,pairSize,if_neg ne,if_pos (Or.inl z)] at h
  omega

private lemma leafCost {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    {M : Blocks n} {c : Fin n → ℕ} (d : Data D V) (m : I → ℕ)
    (cnt : ∀ v, deg M v = ∑ i : I, if v ∈ V i then m i else 0)
    (rate : ∀ v, c v ≤ T)
    (fee : ∀ i, (∀ v ∈ V i, initial D M v ≤ T) → T*Q ≤ ∑ v ∈ V i, c v)
    (P : Finset (Finset (Fin n))) (A : Fin 3 → ℕ)
    (peak : ∀ i : I, i.2 ≠ 0 → m i ≤ A i.1) (i : I) (z : i.2=0) :
    (T-1)*(T-1-m i-A i.1) ≤ ∑ v ∈ V i, loss D M univ P c v := by
  by_cases zero : T-1-m i-A i.1=0
  · rw [zero, Nat.mul_zero]
    exact Nat.zero_le _
  have bound (v) (vi : v ∈ V i) : deg M v ≤ m i + A i.1 := by
    let J := univ.filter (fun j => v ∈ V j)
    have ij : i ∈ J := mem_filter.mpr ⟨mem_univ _,vi⟩
    have one : (J.erase i).card ≤ 1 := by
      rw [card_erase_of_mem ij]
      have two : J.card ≤ 2 := d.two v
      omega
    have sub : ∑ j ∈ J.erase i, m j ≤ A i.1 := calc
      _ ≤ ∑ _j ∈ J.erase i, A i.1 := by
        apply sum_le_sum
        intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        have same := leafTouch d z vi (mem_filter.mp mem).2
        have c0 : j.2 ≠ 0 := fun h => ne (Prod.ext same.symm (h.trans z.symm))
        rw [same]
        exact peak j c0
      _ ≤ A i.1 := by
        rw [sum_const,nsmul_eq_mul,Nat.cast_id]
        simpa using Nat.mul_le_mul_right (A i.1) one
    rw [cnt,← sum_filter]
    change ∑ j ∈ J, m j ≤ _
    rw [← add_sum_erase J m ij]
    exact Nat.add_le_add_left sub _
  have low (v) (vi : v ∈ V i) : initial D M v ≤ T := by
    have b := bound v vi
    unfold initial bonus
    split <;> omega
  let H := (V i).filter (fun v => c v=T)
  have hH : T ≤ H.card := by
    have h : T*Q ≤ ∑ v ∈ V i, ((T-1)+(if c v=T then 1 else 0)) := by
      refine (fee i low).trans (sum_le_sum ?_)
      intro v _
      have := rate v
      split <;> omega
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,d.size,sum_boole] at h
    unfold H
    simp only [T,Q,Nat.cast_id] at h ⊢
    omega
  have count : T-1 ≤ (H \ D).card := by
    have q : (H ∩ D).card ≤ 1 := calc
      _ ≤ (V i ∩ D).card := card_le_card (inter_subset_inter (filter_subset _ _) Subset.rfl)
      _ = 1 := by rw [d.seeds,sd,if_pos z]
    have := card_sdiff_add_card_inter H D
    omega
  calc
    _ ≤ (H \ D).card * (T-1-m i-A i.1) := Nat.mul_le_mul_right _ count
    _ = ∑ _v ∈ H \ D, (T-1-m i-A i.1) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ v ∈ H \ D, loss D M univ P c v := by
      apply sum_le_sum
      intro v hv
      obtain ⟨vh,vd⟩ := mem_sdiff.mp hv
      obtain ⟨vi,vc⟩ := mem_filter.mp vh
      have b := bound v vi
      have jrb : jr (rest univ D P) v ≤ 1 := by unfold jr; split <;> omega
      rw [loss,if_neg vd,if_pos vc]
      omega
    _ ≤ ∑ v ∈ V i, loss D M univ P c v :=
      sum_le_sum_of_subset (sdiff_subset.trans (filter_subset _ _))

theorem ejr_break_leaf {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    {M : Blocks n} {c : Fin n → ℕ} (d : Data D V) (m : I → ℕ)
    (cnt : ∀ v, deg M v = ∑ i : I, if v ∈ V i then m i else 0)
    (rate : ∀ v, c v ≤ T)
    (fee : ∀ i, (∀ v ∈ V i, initial D M v ≤ T) → T*Q ≤ ∑ v ∈ V i, c v)
    (P : Finset (Finset (Fin n))) (A : Fin 3 → ℕ)
    (peak : ∀ i : I, i.2 ≠ 0 → m i ≤ A i.1) :
    ∑ g : Fin 3, (T-1)*(T-1-m (g,0)-A g) ≤ ∑ v, loss D M univ P c v := by
  let w := loss D M univ P c
  calc
    _ ≤ ∑ g : Fin 3, ∑ v ∈ V (g,0), w v := by
      exact sum_le_sum (fun g _ => leafCost d m cnt rate fee P A peak (g,0) rfl)
    _ = ∑ g : Fin 3, ∑ v, if v ∈ V (g,0) then w v else 0 := by
      refine sum_congr rfl (fun g _ => ?_)
      rw [← sum_filter]
      simp
    _ ≤ ∑ v, w v := by
      rw [sum_comm]
      apply sum_le_sum
      intro v _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
      have one : (univ.filter (fun g : Fin 3 => v ∈ V (g,0))).card ≤ 1 := by
        apply card_le_one.mpr
        intro g hg k hk
        exact leafTouch d (i:=(g,0)) (j:=(k,0)) rfl (mem_filter.mp hg).2 (mem_filter.mp hk).2
      simpa using Nat.mul_le_mul_right (w v) one
end EJRBreak

namespace EJRBreak
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1800000

private lemma pressureCount {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    {M : Blocks n} (d : Data D V) (m : I → ℕ)
    (cnt : ∀ v, deg M v = ∑ i : I, if v ∈ V i then m i else 0)
    {i : I} (mi : m i = 0) {v : Fin n} (vi : v ∈ V i) :
    deg M v = 0 ∨ ∃ j, j ≠ i ∧ v ∈ V j ∧ deg M v = m j := by
  by_cases other : ∃ j, j ≠ i ∧ v ∈ V j
  · obtain ⟨j,ji,vj⟩ := other
    refine .inr ⟨j,ji,vj,?_⟩
    have one : ((univ.filter (fun k => v ∈ V k)).erase i).card ≤ 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ i,vi⟩)]
      have := d.two v
      omega
    rw [cnt,sum_eq_single j,if_pos vj]
    · intro k _ kj
      by_cases ki : k=i
      · subst k; simp [mi]
      have vk : v ∉ V k := fun h => kj (card_le_one.mp one k
        (mem_erase.mpr ⟨ki,mem_filter.mpr ⟨mem_univ _,h⟩⟩) j
        (mem_erase.mpr ⟨ji,mem_filter.mpr ⟨mem_univ _,vj⟩⟩))
      exact if_neg vk
    · simp
  left
  rw [cnt]
  apply sum_eq_zero
  intro j _
  by_cases ji : j=i
  · subst j; simp [mi]
  exact if_neg (fun h => other ⟨j,ji,h⟩)

private lemma pressureCenter {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    {P : Finset (Finset (Fin n))} {M : Blocks n} {c : Fin n → ℕ}
    (d : Data D V) (m : I → ℕ)
    (cnt : ∀ v, deg M v = ∑ i : I, if v ∈ V i then m i else 0)
    (rate : ∀ v, c v ≤ T)
    (fee : ∀ i, (∀ v ∈ V i, initial D M v ≤ T) → T*Q ≤ ∑ v ∈ V i, c v)
    (small : ∀ i : I, i.2 ≠ 0 → m i ≤ T)
    (g : Fin 3) (i : I) (ig : i.1=g) (ic : i.2≠0) (mi : m i=0)
    (gap : ℕ) (pos : 0<gap) (up : gap ≤ T)
    (bound : ∀ i : I, i.1=g → m i+gap ≤ T+(if V i ∈ P then 1 else 0)) :
    500000*gap ≤ ∑ v ∈ V i, loss D M univ P c v := by
  have low (v) (vi : v ∈ V i) : initial D M v ≤ T := by
    unfold initial bonus
    rcases pressureCount d m cnt mi vi with e | ⟨j,ji,vj,e⟩
    · rw [e]; unfold T; split <;> omega
    have vd : v ∉ D := fun z => disjoint_left.mp (d.sep i j ji.symm)
      (mem_inter.mpr ⟨vi,z⟩) vj
    rw [if_neg vd,e,zero_add]
    by_cases jg : j.1=g
    · have b := bound j jg
      split at b <;> omega
    apply small
    intro zero
    have h := card_pos.mpr (show (V i ∩ V j).Nonempty from ⟨v,mem_inter.mpr ⟨vi,vj⟩⟩)
    rw [d.pairs i j ji.symm,pairSize,if_neg (fun h => jg (h.symm.trans ig)),
      if_pos (Or.inr zero)] at h
    omega
  let H := (V i).filter (fun v => c v=T)
  have hH : 1000000 ≤ H.card := by
    have z : T*Q ≤ ∑ v ∈ V i, ((T-1)+(if c v=T then 1 else 0)) := by
      refine (fee i low).trans (sum_le_sum ?_)
      intro v _
      have := rate v
      split <;> omega
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,d.size,sum_boole] at z
    unfold H
    simp only [T,Q,Nat.cast_id] at z ⊢
    omega
  let J := univ.filter (fun j : I => j.1 ≠ g)
  let out := J.biUnion (fun j => V i ∩ V j)
  have hJ : J.card ≤ 771 := calc
    _ ≤ Fintype.card I := card_le_univ J
    _ = 771 := by simp [I]
  have hout : out.card ≤ 771*50 := calc
    out.card ≤ ∑ j ∈ J, (V i ∩ V j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ J, 50 := by
      apply sum_le_sum
      intro j hj
      have jg := (mem_filter.mp hj).2
      have ij : i ≠ j := fun e => jg (e ▸ ig)
      rw [d.pairs i j ij,pairSize,if_neg (fun h => jg (h.symm.trans ig))]
      split <;> omega
    _ ≤ 771*50 := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hJ
  let R := (V i ∩ D) ∪ out
  let L := H \ R
  have hL : 500000 ≤ L.card := by
    have r : R.card ≤ 10+771*50 := by
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ hout)
      rw [d.seeds,sd,if_neg ic]
    have s := card_sdiff_add_card_inter H R
    have u : (H ∩ R).card ≤ R.card := card_le_card inter_subset_right
    unfold L
    omega
  have unit (v) (hv : v ∈ L) : gap ≤ loss D M univ P c v := by
    obtain ⟨vh,vr⟩ := mem_sdiff.mp hv
    obtain ⟨vi,vc⟩ := mem_filter.mp vh
    have vd : v ∉ D := fun a => vr (mem_union_left _ (mem_inter.mpr ⟨vi,a⟩))
    have jrb : jr (rest univ D P) v ≤ 1 := by unfold jr; split <;> omega
    have b : deg M v + jr (rest univ D P) v + gap ≤ T+1 := by
      rcases pressureCount d m cnt mi vi with e | ⟨j,_,vj,e⟩
      · omega
      have jg : j.1=g := by
        by_contra a
        exact vr (mem_union_right _ (mem_biUnion.mpr
          ⟨j,mem_filter.mpr ⟨mem_univ _,a⟩,mem_inter.mpr ⟨vi,vj⟩⟩))
      have cap := bound j jg
      split at cap
      · rename_i jp
        have vn : v ∉ rest univ D P := fun u => (mem_sdiff.mp u).2
          (mem_biUnion.mpr ⟨V j,jp,vj⟩)
        rw [jr,if_neg vn]
        omega
      omega
    rw [loss,if_neg vd,if_pos vc]
    omega
  calc
    500000*gap ≤ L.card*gap := Nat.mul_le_mul_right _ hL
    _ = ∑ _v ∈ L, gap := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ v ∈ L, loss D M univ P c v := sum_le_sum unit
    _ ≤ ∑ v ∈ V i, loss D M univ P c v :=
      sum_le_sum_of_subset (sdiff_subset.trans (filter_subset _ _))

theorem ejr_break_pressure {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    {P : Finset (Finset (Fin n))} {M : Blocks n} {c : Fin n → ℕ}
    (d : Data D V) (m : I → ℕ)
    (cnt : ∀ v, deg M v = ∑ i : I, if v ∈ V i then m i else 0)
    (rate : ∀ v, c v ≤ T)
    (fee : ∀ i, (∀ v ∈ V i, initial D M v ≤ T) → T*Q ≤ ∑ v ∈ V i, c v)
    (small : ∀ i : I, i.2 ≠ 0 → m i ≤ T)
    (g : Fin 3) (A : Finset I) (many : 200 ≤ A.card)
    (empty : ∀ i ∈ A, i.1=g ∧ i.2≠0 ∧ m i=0)
    (gap : ℕ) (pos : 0<gap) (up : gap ≤ T)
    (bound : ∀ i : I, i.1=g → m i+gap ≤ T+(if V i ∈ P then 1 else 0)) :
    50000000*gap ≤ ∑ v, loss D M univ P c v := by
  let w := loss D M univ P c
  have z : 200 * (500000*gap) ≤ 2 * ∑ v, w v := calc
    _ ≤ A.card * (500000*gap) := Nat.mul_le_mul_right _ many
    _ = ∑ _i ∈ A, (500000*gap) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ i ∈ A, ∑ v ∈ V i, w v := by
      apply sum_le_sum
      intro i hi
      obtain ⟨ig,ic,mi⟩ := empty i hi
      exact pressureCenter d m cnt rate fee small g i ig ic mi gap pos up bound
    _ = ∑ i ∈ A, ∑ v, if v ∈ V i then w v else 0 := by
      refine sum_congr rfl (fun i _ => ?_)
      rw [← sum_filter]
      simp
    _ ≤ 2 * ∑ v, w v := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro v _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      refine le_trans (card_le_card ?_) (d.two v)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  change 50000000*gap ≤ ∑ v, w v
  omega

end EJRBreak

namespace EJRBreak
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

lemma sandwich (f : Fin 3 → ℕ) (g : Fin 3) {b : ℕ}
    (lower : ∀ h, h ≠ g → b ≤ f h) (total : ∑ h, f h ≤ 3*(Q+T)) :
    f g + 2*b ≤ 3*(Q+T) := by
  refine le_trans ?_ total
  rw [← add_sum_erase _ f (mem_univ g)]
  apply Nat.add_le_add_left
  have e := sum_le_sum (s:=univ.erase g) (f:=fun _ => b) (g:=f)
    (fun h x => lower h (mem_erase.mp x).1)
  simpa [card_erase_of_mem] using e

lemma cheap (i : I) (k : ℕ) : (T-10)*k ≤ due i k := by
  unfold due
  apply le_trans _ (Nat.le_add_right _ _)
  exact Nat.mul_le_mul_right k (by unfold sd; split <;> omega)

lemma belongs {i : I} {g : Fin 3} : i ∈ bucket g ↔ i.1=g := by simp [bucket]

lemma unspent {U : Finset I} (m : I → ℕ) (hc : U.card=255)
    (h : ∑ i ∈ U, m i ≤ 40) : 200 ≤ (U.filter fun i => m i = 0).card := by
  have e := card_filter_add_card_filter_not (s:=U) (fun i => m i = 0)
  have u : (U.filter fun i => ¬ m i = 0).card ≤ ∑ i ∈ U, m i := by
    calc
      _ = ∑ _i ∈ U.filter (fun i => ¬ m i = 0), 1 := by simp
      _ ≤ ∑ i ∈ U.filter (fun i => ¬ m i = 0), m i := by
        exact sum_le_sum (fun i hi => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  omega
lemma dform (i : I) (k s : ℕ) (e : sd i = s) : (T-s)*k+T*s*(k+1-T)=due i k := by
  subst s
  rfl

theorem ejr_break_peaks {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    {P : Finset (Finset (Fin n))} {M : Blocks n} {c : Fin n → ℕ}
    (d : Data D V) (m : I → ℕ)
    (cnt : ∀ v, deg M v = ∑ i : I, if v ∈ V i then m i else 0)
    (rate : ∀ v, c v ≤ T)
    (fee : ∀ i, (∀ v ∈ V i, initial D M v ≤ T) → T*Q ≤ ∑ v ∈ V i, c v)
    (cap : (∑ i, due i (m i)) + (∑ v, loss D M univ P c v) ≤ 3*(Q+T)) :
    (∀ i : I, i.2 ≠ 0 → m i ≤ T) ∧
    (∀ g : Fin 3, ∃ A : Finset I, 200 ≤ A.card ∧ ∀ i ∈ A, i.1=g ∧ i.2≠0 ∧ m i=0) ∧
    ∀ i j : I, i ≠ j → i.2≠0 → j.2≠0 → m i+m j ≤ T+70000 := by
  have pair (i j : I) (e : i ≠ j) (x : i.2≠0) (y : j.2≠0) :
      m i+m j ≤ T+70000 := by
    have l : 50 ≤ (V i ∩ V j).card := by
      rw [d.pairs i j e,pairSize]
      by_cases h : i.1=j.1 <;> simp [h,x,y]
    have b := (Nat.mul_le_mul_right _ l).trans (protect d cnt e c P)
    unfold T Q at *
    omega
  let C := fun g => (bucket g).erase (g,0)
  have inC (g : Fin 3) (i : I) : i ∈ C g ↔ i.1=g ∧ i.2≠0 := by
    rcases i with ⟨u,v⟩
    simp only [C,mem_erase,belongs,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.2,fun e => h.1 (Prod.ext h.2 e)⟩, fun h => ⟨fun e => h.2 (congrArg Prod.snd e),h.1⟩⟩
  have pk (g) : ∃ i ∈ C g, ∀ j ∈ C g, m j ≤ m i :=
    exists_max_image (C g) m ⟨(g,1),(inC g _).mpr ⟨rfl,one_ne_zero⟩⟩
  choose p mem large using pk
  have info (g) := (inC g _).mp (mem g)
  let A := fun g => m (p g)
  let L := fun g => m (g,0)
  let U := fun g => (C g).erase (p g)
  let E := fun g => ∑ i ∈ U g, m i
  have peak (i : I) (x : i.2≠0) : m i ≤ A i.1 := large _ i ((inC i.1 i).mpr ⟨rfl,x⟩)
  let J := fun g => (∑ i ∈ bucket g, due i (m i)) + (T-1)*(T-1-L g-A g)
  have total : ∑ g, J g ≤ 3*(Q+T) := by
    unfold J
    rw [sum_add_distrib,← byBucket (fun i => due i (m i))]
    exact (Nat.add_le_add_left (ejr_break_leaf d m cnt rate fee P A peak) _).trans cap
  have low (g) : (T-1)*L g + ((T-10)*A g + T*10*(A g+1-T) + (T-10)*E g) +
      (T-1)*(T-1-L g-A g) ≤ J g := by
    have rest : (T-10)*E g ≤ ∑ i ∈ U g, due i (m i) := by
      rw [show E g = ∑ i ∈ U g, m i from rfl,mul_sum]
      exact sum_le_sum fun i _ => cheap i (m i)
    have ll : (T-1)*L g ≤ due (g,0) (m (g,0)) :=
      (Nat.le_add_right _ _).trans (le_of_eq (dform (g,0) (L g) 1 rfl))
    have aa : (T-10)*A g + T*10*(A g+1-T) = due (p g) (m (p g)) :=
      dform (p g) (A g) 10 (if_neg (info g).2)
    apply Nat.add_le_add_right
    rw [← add_sum_erase _ _ (show (g,0) ∈ bucket g from belongs.mpr rfl)]
    apply Nat.add_le_add ll
    rw [aa,← add_sum_erase _ _ (mem g)]
    exact Nat.add_le_add_left rest _
  have base (g) : Q-11*T+(T-10)*E g ≤ J g ∧ Q-2*T ≤ J g+9*A g := by
    have b := low g
    unfold T Q at *
    omega
  have high (g) : J g + 2*(Q-11*T) ≤ 3*(Q+T) :=
    sandwich J g (fun h _ => (Nat.le_add_right _ _).trans (base h).1) total
  have small (g) : A g ≤ T := by
    by_contra! z
    have near (h) (ne : h ≠ g) : Q-3*T ≤ J h := by
      have k := pair (p h) (p g) (by
        intro v
        exact ne ((info h).1.symm.trans ((congrArg Prod.fst v).trans (info g).1))) (info h).2 (info g).2
      change A h + A g ≤ T+70000 at k
      have b := (base h).2
      unfold T Q at *
      omega
    have b := low g
    have u := sandwich J g near total
    unfold T Q at *
    omega
  refine ⟨fun i x => (peak i x).trans (small _),?_,pair⟩
  intro g
  have e : E g ≤ 40 := by
    have b := (base g).1
    have s := high g
    unfold T Q at *
    omega
  have card : (U g).card = 255 := by
    rw [show U g = (C g).erase (p g) from rfl,card_erase_of_mem (mem g)]
    dsimp only [C]
    rw [card_erase_of_mem (show (g,0) ∈ bucket g from belongs.mpr rfl),bucket_card]
  refine ⟨_,unspent m card e,?_⟩
  intro i x
  obtain ⟨l,r⟩ := mem_filter.mp x
  obtain ⟨a,b⟩ := (inC g i).mp (mem_erase.mp l).2
  exact ⟨a,b,r⟩
end EJRBreak

namespace EJRBreak
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

theorem ejr_break_gap {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    {P : Finset (Finset (Fin n))} {M : Blocks n} {c : Fin n → ℕ}
    (d : Data D V) (m : I → ℕ)
    (cnt : ∀ v, deg M v = ∑ i : I, if v ∈ V i then m i else 0)
    (rate : ∀ v, c v ≤ T)
    (fee : ∀ i, (∀ v ∈ V i, initial D M v ≤ T) → T*Q ≤ ∑ v ∈ V i, c v)
    (small : ∀ i : I, i.2 ≠ 0 → m i ≤ T)
    (plenty : ∀ g : Fin 3, ∃ A : Finset I, 200 ≤ A.card ∧
      ∀ i ∈ A, i.1=g ∧ i.2≠0 ∧ m i=0)
    (cap : (∑ i, due i (m i)) + (∑ v, loss D M univ P c v) ≤ 3*(Q+T)) :
    ∃ O : Finset I, O.card=3 ∧ ∀ i ∈ O, T+(if V i ∈ P then 1 else 0) ≤ m i := by
  let δ (i : I) := min T (T+(if V i ∈ P then 1 else 0)-m i)
  have pick (g : Fin 3) : ∃ i ∈ bucket g, ∀ j ∈ bucket g, δ i ≤ δ j :=
    exists_min_image _ δ (card_pos.mp (by rw [bucket_card]; decide))
  choose h hb best using pick
  obtain ⟨g,_,top⟩ := exists_max_image univ (fun b => δ (h b)) univ_nonempty
  let gap := δ (h g)
  have high (b : Fin 3) : δ (h b) ≤ gap := top b (mem_univ b)
  have zero : gap = 0 := by
    by_contra ne
    have pos : 0 < gap := Nat.pos_of_ne_zero ne
    have up : gap ≤ T := min_le_left _ _
    have bound (i : I) (ig : i.1 = g) : m i + gap ≤ T+(if V i ∈ P then 1 else 0) := by
      have low : gap ≤ T+(if V i ∈ P then 1 else 0)-m i :=
        (best g i (mem_filter.mpr ⟨mem_univ _,ig⟩)).trans (min_le_right _ _)
      omega
    obtain ⟨A, many, empty⟩ := plenty g
    have pay := ejr_break_pressure d m cnt rate fee small g A many empty gap pos up bound
    have total : 3*((T-10)*(T-gap)) ≤ ∑ i, due i (m i) := by
      rw [byBucket]
      calc
        _ = ∑ _b : Fin 3, (T-10)*(T-gap) := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
        _ ≤ _ := by
          apply sum_le_sum
          intro b _
          have low : T-m (h b) ≤ gap :=
            le_trans (le_min (Nat.sub_le _ _) (Nat.sub_le_sub_right (Nat.le_add_right _ _) _))
              (high b)
          have seed : sd (h b) ≤ 10 := by unfold sd; split <;> decide
          have charge : (T-10)*(T-gap) ≤ due (h b) (m (h b)) := by
            unfold due
            exact le_trans (Nat.mul_le_mul (Nat.sub_le_sub_left seed _)
              (show T-gap ≤ m (h b) by omega)) (Nat.le_add_right _ _)
          exact charge.trans (single_le_sum (f:=fun i => due i (m i))
            (fun _ _ => Nat.zero_le _) (hb b))
    unfold T at total
    unfold T Q at cap
    omega
  have side (b : Fin 3) : (h b).1 = b := (mem_filter.mp (hb b)).2
  have inj : Function.Injective h := fun i j eq =>
    (side i).symm.trans ((congrArg Prod.fst eq).trans (side j))
  refine ⟨univ.image h, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  intro i hi
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  have z := high b
  rw [zero] at z
  unfold δ T at z
  unfold T
  omega

end EJRBreak

namespace EJRBreak
open Finset
set_option maxHeartbeats 1000000

lemma countDue (i : I) (k : ℕ) (hk : T ≤ k) : Q ≤ due i k := by
  unfold due
  have l : sd i = 1 ∨ sd i = 10 := by unfold sd; split <;> simp
  unfold T Q at *
  rcases l with l|l <;> rw [l] <;> clear l <;> omega

lemma countDueBoth (i : I) (k : ℕ) (hk : T + 1 ≤ k) : Q + (T-sd i) + 1 ≤ due i k := by
  unfold due
  have l : sd i = 1 ∨ sd i = 10 := by unfold sd; split <;> simp
  unfold T Q at *
  rcases l with l|l <;> rw [l] <;> clear l <;> omega

lemma countFirst (i : I) (k : ℕ) (hk : 1 ≤ k) : T-sd i ≤ due i k := by
  exact le_trans (Nat.le_mul_of_pos_right _ hk) (Nat.le_add_right _ _)

theorem ejr_break_count {n : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    (d : Data D V) (R O : Finset I) (m : I → ℕ) (rk : R.card≤3) (ok : O.card=3)
    (p : ∀ i ∈ R, 1 ≤ m i)
    (u : ∀ i ∈ O, T+(if i ∈ R then 1 else 0) ≤ m i)
    (two : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → i.2 ≠ 0 → j.2 ≠ 0 → False)
    (bal : (∑ i, due i (m i)) ≤ R.card*Q+(∑ i ∈ R, (T-sd i)))
    (rigid : (∑ i, due i (m i)) = R.card*Q+(∑ i ∈ R, (T-sd i)) →
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (V i ∩ V j).card = 0) : False := by
  have lower : O.card*Q + (∑ i ∈ R, (T-sd i)) + (R ∩ O).card ≤ ∑ i, due i (m i) := by
    have each (i : I) :
        (if i ∈ O then Q else 0) + (if i ∈ R then T-sd i else 0) +
        (if i ∈ R ∩ O then 1 else 0) ≤ due i (m i) := by
      by_cases ho : i ∈ O
      · have b := u i ho
        by_cases hr : i ∈ R
        · rw [if_pos hr] at b
          rw [if_pos ho, if_pos hr, if_pos (mem_inter.mpr ⟨hr,ho⟩)]
          exact countDueBoth i _ b
        · rw [if_neg hr, add_zero] at b
          simp only [ho, hr, mem_inter, and_true, if_true, if_false, add_zero]
          exact countDue i _ b
      · by_cases hr : i ∈ R
        · simp only [ho, hr, mem_inter, and_false, if_true, if_false, add_zero, zero_add]
          exact countFirst i _ (p i hr)
        · simp [hr, ho]
    have h := sum_le_sum (s := univ) (fun i _ => each i)
    simpa only [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one] using h
  have tight : (∑ i, due i (m i)) = R.card*Q+(∑ i ∈ R, (T-sd i)) := by
    unfold Q at lower bal ⊢
    omega
  have combined : (R ∪ O).card = 6 := by
    have h := card_union_add_card_inter R O
    unfold Q at lower bal
    omega
  have ro : (R.filter (fun i => i.2 ≠ 0)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi, ni⟩ := mem_filter.mp hi
    obtain ⟨hj, nj⟩ := mem_filter.mp hj
    by_contra ne
    have e := rigid tight i hi j hj ne
    rw [d.pairs i j ne, pairSize] at e
    simp [ni, nj] at e
    split at e <;> omega
  have oo : (O.filter (fun i => i.2 ≠ 0)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi, ni⟩ := mem_filter.mp hi
    obtain ⟨hj, nj⟩ := mem_filter.mp hj
    exact by_contra (fun ne => two i hi j hj ne ni nj)
  have nonzero : ((R ∪ O).filter (fun i => i.2 ≠ 0)).card ≤ 2 := by
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add ro oo)
  have zero : ((R ∪ O).filter (fun i => i.2 = 0)).card ≤ 3 := by
    have sub : (R ∪ O).filter (fun i => i.2 = 0) ⊆
        univ.image (fun i : Fin 3 => (i, (0 : Fin 257))) := by
      intro i hi
      exact mem_image.mpr ⟨i.1, mem_univ _, Prod.ext rfl (mem_filter.mp hi).2.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have partition := card_filter_add_card_filter_not (s := R ∪ O) (fun i => i.2 = 0)
  rw [combined] at partition
  exact (show ¬ 6 ≤ 5 by decide) (partition ▸ Nat.add_le_add zero nonzero)

end EJRBreak

namespace EJRBreak
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1600000

theorem ejr_break_no_floor
    {n a : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)}
    (d : Data D V) (ha : 0<a) (eq : n=a*Q) :
    ¬ EJRReserve.fixed univ D (univ.image V) a T := by
  rintro ⟨P,M,c,r,s,floor⟩
  have low (v : Fin n) : T-1 ≤ c v ∧ (v ∈ D → c v = T) := floor v (mem_univ v)
  obtain ⟨m,cnt,len,used⟩ := incidenceB d s.2.2.2.1
  have budget := ejr_break_budget d ha eq s low m cnt len
  obtain ⟨_,pf,af,_,pm,localRate,_,pay⟩ := s
  let R := univ.filter (fun i => V i ∈ P)
  obtain ⟨rk,upper,rigid⟩ := ejr_break_promo d ha eq pf af
  have card : R.card ≤ 3 := rk
  have tot : (∑ i, due i (m i)) + (∑ v, loss D M univ P c v) ≤
      R.card*Q + (∑ i ∈ R, (T-sd i)) := budget.trans upper
  have cap : (∑ i, due i (m i)) + (∑ v, loss D M univ P c v) ≤ 3*(Q+T) := by
    have bd : (∑ i ∈ R, (T-sd i)) ≤ R.card*T := calc
      _ ≤ ∑ _i ∈ R, T := sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = R.card*T := by rw [sum_const,smul_eq_mul]
    exact tot.trans ((Nat.add_le_add_left bd _).trans
      ((mul_add R.card Q T).symm.le.trans (Nat.mul_le_mul_right _ card)))
  have rate (v) : c v ≤ T := (localRate v (mem_univ v)).1
  have fee (i) (hi : ∀ v ∈ V i, initial D M v ≤ T) : T*Q ≤ ∑ v ∈ V i, c v := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [mul_assoc,mul_comm Q a,←eq]
    exact pay (V i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩) hi
  obtain ⟨small,plenty,pair⟩ := ejr_break_peaks d m cnt rate fee cap
  obtain ⟨O,ok,u⟩ := ejr_break_gap d m cnt rate fee small plenty cap
  have p (i) (hi : i ∈ R) : 1 ≤ m i := used i (pm _ (mem_filter.mp hi).2)
  have threshold (i) (hi : i ∈ O) : T+(if i ∈ R then 1 else 0) ≤ m i := by
    simpa only [R,mem_filter,mem_univ,true_and] using u i hi
  have two (i) (hi : i ∈ O) (j) (hj : j ∈ O)
      (ne : i ≠ j) (ni : i.2 ≠ 0) (nj : j.2 ≠ 0) : False := by
    have b := pair i j ne ni nj
    have li := u i hi
    have lj := u j hj
    unfold T at b li lj
    omega
  have bal : (∑ i, due i (m i)) ≤ R.card*Q + (∑ i ∈ R, (T-sd i)) :=
    (Nat.le_add_right _ _).trans tot
  refine ejr_break_count d R O m card ok p threshold two bal ?_
  intro tight
  exact rigid (le_antisymm upper
    (tight.ge.trans ((Nat.le_add_right _ _).trans budget)))

end EJRBreak

namespace EJRBreak
open Finset

theorem ejr_break_link
    (no : ∀ {n a : ℕ} {D : Finset (Fin n)} {V : I → Finset (Fin n)},
      Data D V → 0<a → n=a*Q → ¬ EJRReserve.fixed univ D (univ.image V) a T) :
  ¬ (
    ∀ (n a t : ℕ), 0<n → 0<a → 4≤t →
    ∀ (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))), D ⊆ S →
    (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) →
    (∀ G ∈ F, n < (G \ D).card*a) → (∀ G ∈ F, ∃ i ∈ G, i ∈ D) →
    EJRReserve.dense S D F a → EJRReserve.fixed S D F a t) := by
  intro solve
  obtain ⟨n,a,hn,ha,eq,D,V,d⟩ := ejr_break_data
  have h : ∀ G ∈ univ.image V, G ⊆ univ ∧ (T+1)*n ≤ G.card*(T*a) := by
    intro G g
    obtain ⟨i,_,rfl⟩ := mem_image.mp g
    refine ⟨subset_univ _,?_⟩
    rw [d.size]
    calc
      _ = (T+1)*(a*Q) := congrArg ((T+1)*·) eq
      _ ≤ (Q+T)*(T*a) := by apply le_of_eq; unfold T Q; ring
  have big : ∀ G ∈ univ.image V, n < (G \ D).card*a := by
    intro G g
    obtain ⟨i,_,rfl⟩ := mem_image.mp g
    have count := card_sdiff_add_card_inter (V i) D
    rw [d.size,d.seeds,sd,T] at count
    have gt : Q < (V i \ D).card := by split at count <;> omega
    exact (eq.trans (Nat.mul_comm a Q)).trans_lt (Nat.mul_lt_mul_of_pos_right gt ha)
  have ht : 4 ≤ T := by decide
  apply no d ha eq
  apply EJRReserve.solveLarge ht h big
  intro B b dense seeds
  exact solve n a T hn ha ht univ D B (subset_univ _)
    (fun G g => h G (b g)) (fun G g => big G (b g)) seeds dense

end EJRBreak

theorem not_ejr_prepaid_dense_prices :
  ¬ (
    ∀ (n a t : ℕ), 0<n → 0<a → 4≤t →
    ∀ (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))), D ⊆ S →
    (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) →
    (∀ G ∈ F, n < (G \ D).card*a) → (∀ G ∈ F, ∃ i ∈ G, i ∈ D) →
    EJRReserve.dense S D F a → EJRReserve.fixed S D F a t) := by
  exact EJRBreak.ejr_break_link EJRBreak.ejr_break_no_floor
