import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairSortedShifts
import AFTD.Kb.GameTheoryEconomics.RankPairReflectedParity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_mirror_shifts

Topic: social_choice   Node: 882f1ae34fe2

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Strengthening of AFTD's tournament_scores_unit_ballots_mirror to actual binary X-rays, https://math.mit.edu/~apost/papers/xray.pdf#page=9 and arXiv:2608.01442. The sorted scores d give T(i)=d(i)+i. Experiments 101426–101427, 101445.

For any natural n let T be a strictly increasing list of n integers on zero-based indices. Every positive deviation T(i)−2i precedes every negative deviation. Suppose there is a permutation mir of the indices with T(x)+T(mir(x))=2x+2mir(x) for every x. Then two permutations of 0 through n−1 have entries summing to T at every position.
-/

open Finset
open scoped Classical

namespace RankMirror

def SortedShifts : Prop :=
  ∀ (n : ℕ) (T L : Fin n → ℤ),
    StrictMono T → Monotone L →
    (∃ Q : Equiv.Perm (Fin n), ∀ i, T i - 2 * (i.val : ℤ) = L (Q i)) →
    (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if ∀ i, T i = (x.1 i).val + ((x.2 i).val : ℤ) + L (x.2 i) then (1 : ZMod 2) else 0) = 1

def Full {n : ℕ} (f : Fin n ⊕ Fin n → ℤ) := Function.Injective f ∧
  ∀ i, -(n:ℤ) ≤ f i ∧ f i < n

def ReflectedParity : Prop :=
  ∀ (n : ℕ) (T U V : Fin n → ℤ), (∀ i, -1 ≤ T i) →
    Full (Sum.elim V (fun i => -1 - U i)) →
    (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if ∀ i, T i = (x.1 i).val + U (x.2 i) then (1 : ZMod 2) else 0) =
    (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if ∀ i, T i = (x.1 i).val + V (x.2 i) then (1 : ZMod 2) else 0)

def shift {n : ℕ} (T : Fin n → ℤ) (i : Fin n) := T i - 2*(i.val : ℤ)
def labels {n : ℕ} (L : Fin n → ℤ) (i : Fin n) := (i.val : ℤ) + L i

lemma strict_labels {n : ℕ} {L : Fin n → ℤ} (h : Monotone L) : StrictMono (labels L) := by
  intro i j ij
  have := h ij.le
  unfold labels
  omega

lemma at_least {n : ℕ} {T : Fin n → ℤ} (st : StrictMono T) (lo : ∀ i, -1 ≤ T i)
    (i : Fin n) : (i.val : ℤ) - 1 ≤ T i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i.val = 0
    · have := lo i
      omega
    let j : Fin n := ⟨i.val-1,by omega⟩
    have e : j.val = i.val - 1 := rfl
    have ji : j < i := by omega
    have := ih j ji
    have := st ji
    omega

lemma odd (sorted : SortedShifts) {n : ℕ} {T : Fin n → ℤ} (st : StrictMono T) :
    ∃ (L : Fin n → ℤ) (S : Equiv.Perm (Fin n)),
      Monotone L ∧ (∀ i, L i = shift T (S i)) ∧
      (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        if ∀ i, T i = (x.1 i).val + labels L (x.2 i) then (1 : ZMod 2) else 0) = 1 := by
  let S := Tuple.sort (shift T)
  let L := shift T ∘ S
  have h : Monotone L := Tuple.monotone_sort (shift T)
  refine ⟨L,S,h,fun i => rfl,?_⟩
  have re : ∃ Q : Equiv.Perm (Fin n), ∀ i, T i - 2 * (i.val : ℤ) = L (Q i) := by
    refine ⟨S.symm,fun i => ?_⟩
    change shift T i = shift T (S (S.symm i))
    rw [Equiv.apply_symm_apply]
  refine Eq.trans ?_ (sorted n T L st h re)
  apply sum_congr rfl
  intro x _
  split <;> split <;> simp_all [labels,add_assoc]

lemma exists_pair {n : ℕ} {T U : Fin n → ℤ}
    (count : (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if ∀ i, T i = (x.1 i).val + U (x.2 i) then (1 : ZMod 2) else 0) = 1) :
    ∃ A B : Equiv.Perm (Fin n), ∀ i, T i = (A i).val + U (B i) := by
  by_contra no
  have z : (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if ∀ i, T i = (x.1 i).val + U (x.2 i) then (1 : ZMod 2) else 0) = 0 := by
    refine sum_eq_zero fun x _ => if_neg ?_
    exact fun e => no ⟨x.1,x.2,e⟩
  exact one_ne_zero (count.symm.trans z)

/-- Enumerate the unused integers after reflecting the column labels
    across the midpoint of the interval from -n to n-1. -/
lemma unused {n : ℕ} (U : Fin n → ℤ) (inj : Function.Injective U)
    (bound : ∀ i, -(n:ℤ) ≤ U i ∧ U i < n) :
    ∃ V : Fin n → ℤ, Full (Sum.elim V (fun i => -1 - U i)) := by
  let W (i : Fin n) := -1 - U i
  let I := Ico (-(n:ℤ)) (n:ℤ)
  let A := univ.image W
  have wi : Function.Injective W := by
    intro i j e
    apply inj
    unfold W at e
    omega
  have wb (i) : W i ∈ I := by
    have := bound i
    apply mem_Ico.mpr
    unfold W
    omega
  have sub : A ⊆ I := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact wb _
  have qty : (I \ A).card = n := by
    rw [card_sdiff_of_subset sub]
    simp only [I,A,Int.card_Ico,card_image_of_injective _ wi,card_univ,Fintype.card_fin]
    omega
  let V := (I \ A).orderEmbOfFin qty
  have vb (j) : V j ∈ I ∧ V j ∉ A := mem_sdiff.mp ((I \ A).orderEmbOfFin_mem qty j)
  refine ⟨V,?_,?_⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (V.injective (show V i = V j from h))
    · exact False.elim ((vb i).2 (mem_image.mpr ⟨j,mem_univ _,h.symm⟩))
    · exact False.elim ((vb j).2 (mem_image.mpr ⟨i,mem_univ _,h⟩))
    · exact congrArg Sum.inr (wi (show W i = W j from h))
  · rintro (i|i)
    · exact mem_Ico.mp (vb i).1
    · exact mem_Ico.mp (wb i)

def Match {p q : ℕ} (L : Fin p → ℤ) (K : Fin q → ℤ) : Prop :=
  ∀ c : ℤ, 0 < c →
    (univ.filter fun i => c ≤ L i).card = (univ.filter fun j => K j ≤ -c).card

lemma sorted_match {p q : ℕ} {A L : Fin p → ℤ} {B K : Fin q → ℤ}
    (m : Match A B) (P : Equiv.Perm (Fin p)) (Q : Equiv.Perm (Fin q))
    (h : ∀ i, L i = A (P i)) (g : ∀ j, K j = B (Q j)) : Match L K := by
  intro c hc
  calc
    _ = (univ.filter fun i => c ≤ A i).card := by
      refine card_bij (fun i _ => P i) ?_ (fun i _ j _ e => P.injective e) ?_
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(h i) ▸ (mem_filter.mp hi).2⟩
      · intro i hi
        obtain ⟨j,rfl⟩ := P.surjective i
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [h]; exact (mem_filter.mp hi).2⟩,rfl⟩
    _ = _ := m c hc
    _ = _ := by
      symm
      refine card_bij (fun i _ => Q i) ?_ (fun i _ j _ e => Q.injective e) ?_
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(g i) ▸ (mem_filter.mp hi).2⟩
      · intro i hi
        obtain ⟨j,rfl⟩ := Q.surjective i
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [g]; exact (mem_filter.mp hi).2⟩,rfl⟩

lemma upper_cut {p : ℕ} {L : Fin p → ℤ} (ord : Monotone L) (i : Fin p) (c : ℤ) :
    c ≤ L i ↔ p-1-i.val < (univ.filter fun t => c ≤ L t).card := by
  constructor
  · intro le
    have sub : Ici i ⊆ univ.filter (fun t => c ≤ L t) := by
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _,le.trans (ord (mem_Ici.mp ht))⟩
    have b := card_le_card sub
    rw [Fin.card_Ici] at b
    omega
  · intro h
    by_contra! bad
    have sub : (univ.filter fun t => c ≤ L t) ⊆ Ioi i := by
      intro t ht
      apply mem_Ioi.mpr
      by_contra! le
      exact bad.not_ge ((mem_filter.mp ht).2.trans (ord le))
    have b := card_le_card sub
    rw [Fin.card_Ioi] at b
    omega

lemma lower_cut {q : ℕ} {K : Fin q → ℤ} (ord : Monotone K) (j : Fin q) (c : ℤ) :
    K j ≤ -c ↔ j.val < (univ.filter fun t => K t ≤ -c).card := by
  constructor
  · intro le
    have sub : Iic j ⊆ univ.filter (fun t => K t ≤ -c) := by
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _,(ord (mem_Iic.mp ht)).trans le⟩
    have b := card_le_card sub
    rw [Fin.card_Iic] at b
    omega
  · intro h
    by_contra! bad
    have sub : (univ.filter fun t => K t ≤ -c) ⊆ Iio j := by
      intro t ht
      apply mem_Iio.mpr
      by_contra! le
      exact bad.not_ge ((ord le).trans (mem_filter.mp ht).2)
    have b := card_le_card sub
    rw [Fin.card_Iio] at b
    omega

lemma align {p q : ℕ} {L : Fin p → ℤ} {K : Fin q → ℤ}
    (lo : Monotone L) (ko : Monotone K) (lp : ∀ i, 0 ≤ L i) (kn : ∀ j, K j ≤ 0)
    (m : Match L K) :
    (∀ i : Fin p, ∀ j : Fin q, p-1-i.val = j.val → L i = -K j) ∧
    (∀ i : Fin p, q ≤ p-1-i.val → L i = 0) ∧
    (∀ j : Fin q, p ≤ j.val → K j = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro i j ij
    have h (c : ℤ) (hc : 0 < c) : c ≤ L i ↔ K j ≤ -c := by
      rw [upper_cut lo i c,lower_cut ko j c,ij,m c hc]
    have := lp i
    have := kn j
    rcases lt_trichotomy (L i) (-K j) with a|a|a
    · have := h (-K j) (by omega)
      omega
    · exact a
    · have := h (L i) (by omega)
      omega
  · intro i hi
    have h := upper_cut lo i 1
    rw [m 1 (by omega)] at h
    have t := card_le_univ (univ.filter fun j => K j ≤ -1)
    rw [Fintype.card_fin] at t
    have := lp i
    omega
  · intro j hj
    have h := lower_cut ko j 1
    rw [← m 1 (by omega)] at h
    have t := card_le_univ (univ.filter fun i => 1 ≤ L i)
    rw [Fintype.card_fin] at t
    have := kn j
    omega

/-- The left labels read backwards, translated by p, are the reflections
    of the sorted right labels, with surplus zeros at the longer end. -/
lemma separate {p q : ℕ} {L : Fin p → ℤ} {K V : Fin q → ℤ}
    (lo : Monotone L) (ko : Monotone K) (lp : ∀ i, 0 ≤ L i)
    (kn : ∀ j, K j ≤ 0) (kb : ∀ j, -(q:ℤ) ≤ K j)
    (m : Match L K) (full : Full (Sum.elim V (fun j => -1 - labels K j))) :
    (∀ i, 0 ≤ labels L i ∧ labels L i < (p:ℤ)+q) ∧
    (∀ j, 0 ≤ (p:ℤ)+V j ∧ (p:ℤ)+V j < (p:ℤ)+q) ∧
    Function.Injective V ∧
    ∀ i j, labels L i ≠ (p:ℤ)+V j := by
  obtain ⟨agree,leftZero,rightZero⟩ := align lo ko lp kn m
  have vb (j) : -(q:ℤ) ≤ V j ∧ V j < q := full.2 (Sum.inl j)
  have avoid (j k) : V j ≠ -1 - labels K k :=
    fun e => Sum.inl_ne_inr (full.1 (a₁ := Sum.inl j) (a₂ := Sum.inr k) e)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have := lp i
    unfold labels
    by_cases h : q ≤ p-1-i.val
    · have := leftZero i h
      omega
    let k : Fin q := ⟨p-1-i.val,by omega⟩
    have := agree i k rfl
    have := kb k
    omega
  · intro j
    have := vb j
    refine ⟨?_,by omega⟩
    by_contra! neg
    let k : Fin q := ⟨(-1 - V j).toNat,by omega⟩
    have e : k.val = (-1 - V j).toNat := rfl
    have z := rightZero k (by omega)
    apply avoid j k
    unfold labels
    omega
  · intro i j e
    exact Sum.inl.inj (full.1 (a₁ := Sum.inl i) (a₂ := Sum.inl j) e)
  · intro i j eq
    unfold labels at eq
    by_cases h : q ≤ p-1-i.val
    · have := leftZero i h
      have := vb j
      omega
    let k : Fin q := ⟨p-1-i.val,by omega⟩
    have e : k.val = p-1-i.val := rfl
    have := agree i k rfl
    apply avoid j k
    unfold labels
    omega

/-- Assemble a permutation from two disjoint lists of integer labels on
    an arbitrary partition of the rows. -/
lemma pack {n p q : ℕ} (size : n = p+q) (e : Fin p ⊕ Fin q ≃ Fin n)
    (l : Fin p → ℤ) (r : Fin q → ℤ)
    (lb : ∀ i, 0 ≤ l i ∧ l i < (p:ℤ)+q) (rb : ∀ j, 0 ≤ r j ∧ r j < (p:ℤ)+q)
    (li : Function.Injective l) (ri : Function.Injective r)
    (cross : ∀ i j, l i ≠ r j) :
    ∃ A : Equiv.Perm (Fin n), (∀ i, ((A (e (Sum.inl i))).val : ℤ) = l i) ∧
      ∀ j, ((A (e (Sum.inr j))).val : ℤ) = r j := by
  let f : Fin p ⊕ Fin q → Fin n :=
    Sum.elim (fun i => ⟨(l i).toNat,by have := lb i; omega⟩)
      (fun j => ⟨(r j).toNat,by have := rb j; omega⟩)
  have lval (i) : ((f (Sum.inl i)).val : ℤ) = l i :=
    Int.toNat_of_nonneg (lb i).1
  have rval (j) : ((f (Sum.inr j)).val : ℤ) = r j :=
    Int.toNat_of_nonneg (rb j).1
  have inj : Function.Injective f := by
    intro u v h
    have a := congrArg (fun x : Fin n => (x.val : ℤ)) h
    rcases u with i|i <;> rcases v with j|j <;> simp only [lval,rval] at a
    · exact congrArg Sum.inl (li a)
    · exact False.elim (cross i j a)
    · exact False.elim (cross j i a.symm)
    · exact congrArg Sum.inr (ri a)
  let W := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [size]⟩)
  refine ⟨e.symm.trans W,?_,?_⟩
  · intro i
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact lval i
  · intro j
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact rval j

/-- Split the rows into two arbitrary subsequences. After subtracting 2p
    on the second, the shifts from the diagonal must have opposite signs
    and match away from zero. The second subsequence may start at -1. -/
lemma join (sorted : SortedShifts) (reflected : ReflectedParity)
    {n p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (T : Fin n → ℤ) (X : Fin p → ℤ) (Y : Fin q → ℤ)
    (tx : ∀ i, T (e (Sum.inl i)) = X i)
    (ty : ∀ j, T (e (Sum.inr j)) = 2*(p:ℤ) + Y j)
    (sx : StrictMono X) (sy : StrictMono Y)
    (px : ∀ i, 0 ≤ shift X i) (ny : ∀ j, shift Y j ≤ 0) (byl : ∀ j, -1 ≤ Y j)
    (m : Match (shift X) (shift Y)) :
    ∃ A B : Equiv.Perm (Fin n), ∀ i, T i = (A i).val + ((B i).val : ℤ) := by
  have size : n = p+q := by simpa using Fintype.card_congr e.symm
  obtain ⟨L,S,lo,ls,a⟩ := odd sorted sx
  obtain ⟨K,R,ko,kr,b⟩ := odd sorted sy
  have lp (i) : 0 ≤ L i := by rw [ls]; exact px _
  have kn (j) : K j ≤ 0 := by rw [kr]; exact ny _
  have kb (j) : -(q:ℤ) ≤ K j := by
    rw [kr,shift]
    have := at_least sy byl (R j)
    omega
  have bound (j) : -(q:ℤ) ≤ labels K j ∧ labels K j < q := by
    have := kb j
    have := kn j
    unfold labels
    omega
  obtain ⟨V,full⟩ := unused (labels K) (strict_labels ko).injective bound
  obtain ⟨lb,rb,vi,cross⟩ := separate lo ko lp kn kb (sorted_match m S R ls kr) full
  obtain ⟨A,B,ab⟩ := exists_pair a
  obtain ⟨C,D,cd⟩ := exists_pair ((reflected q Y (labels K) V byl full).symm.trans b)
  obtain ⟨P,pl,pr⟩ := pack size e
    (fun i => ((A i).val : ℤ)) (fun j => (p:ℤ)+(C j).val)
    (by intro i; omega) (by intro j; omega)
    (by intro i k h; exact A.injective (Fin.ext (Int.ofNat_injective h)))
    (by intro j k h; exact C.injective (Fin.ext (Int.ofNat_injective (add_left_cancel h))))
    (by intro i j; omega)
  obtain ⟨Q,ql,qr⟩ := pack size e
    (fun i => labels L (B i)) (fun j => (p:ℤ)+V (D j))
    (fun i => lb (B i)) (fun j => rb (D j))
    ((strict_labels lo).injective.comp B.injective)
    (by intro j k h; exact D.injective (vi (add_left_cancel h)))
    (fun i j => cross (B i) (D j))
  refine ⟨P,Q,fun i => ?_⟩
  obtain ⟨i|j,rfl⟩ := e.surjective i
  · rw [tx,pl,ql,ab]
  · rw [ty,pr,qr,cd]
    omega

lemma match_mirror {n p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    {D : Fin n → ℤ} {A : Fin p → ℤ} {B : Fin q → ℤ}
    (xa : ∀ i, D (e (Sum.inl i)) = A i)
    (yb : ∀ j, D (e (Sum.inr j)) = B j)
    (pa : ∀ i, 0 ≤ A i) (nb : ∀ j, B j ≤ 0)
    (mir : Equiv.Perm (Fin n)) (hm : ∀ i, D (mir i) = -D i) :
    Match A B := by
  intro c hc
  calc
    _ = (univ.filter fun i => c ≤ D i).card := by
      refine card_bij (fun i _ => e (Sum.inl i)) ?_ ?_ ?_
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,by rw [xa]; exact (mem_filter.mp hi).2⟩
      · exact fun _ _ _ _ a => Sum.inl.inj (e.injective a)
      · intro k hk
        have le := (mem_filter.mp hk).2
        obtain ⟨i|j,rfl⟩ := e.surjective k
        · rw [xa] at le
          exact ⟨i,mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩
        · rw [yb] at le
          have := nb j
          omega
    _ = (univ.filter fun j => D j ≤ -c).card := by
      refine card_bij (fun i _ => mir i) ?_ (fun _ _ _ _ a => mir.injective a) ?_
      · intro i hi
        have := (mem_filter.mp hi).2
        have := hm i
        exact mem_filter.mpr ⟨mem_univ _,by omega⟩
      · intro k hk
        obtain ⟨j,rfl⟩ := mir.surjective k
        have := (mem_filter.mp hk).2
        have := hm j
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
    _ = _ := by
      symm
      refine card_bij (fun j _ => e (Sum.inr j)) ?_ ?_ ?_
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _,by rw [yb]; exact (mem_filter.mp hj).2⟩
      · exact fun _ _ _ _ a => Sum.inr.inj (e.injective a)
      · intro k hk
        have le := (mem_filter.mp hk).2
        obtain ⟨i|j,rfl⟩ := e.surjective k
        · rw [xa] at le
          have := pa i
          omega
        · rw [yb] at le
          exact ⟨j,mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩

/-- Cut immediately before the first negative deviation. Strict increase
    makes this deviation exactly -1 whenever such a row exists. -/
lemma separator {n : ℕ} {T : Fin n → ℤ} (st : StrictMono T)
    (ho : ∀ x y, 0 < shift T x → shift T y < 0 → x < y)
    (mir : Equiv.Perm (Fin n)) (hm : ∀ i, shift T (mir i) = -shift T i) :
    ∃ p : ℕ, p ≤ n ∧ (∀ i : Fin n, i.val < p → 0 ≤ shift T i) ∧
      ∀ j : Fin n, p ≤ j.val → shift T j ≤ 0 ∧ 2*(p:ℤ) - 1 ≤ T j := by
  let N := univ.filter fun i => shift T i < 0
  by_cases anyNeg : N.Nonempty
  · let k := N.min' anyNeg
    have neg : shift T k < 0 := (mem_filter.mp (N.min'_mem anyNeg)).2
    have first (i : Fin n) (lt : i.val < k.val) : 0 ≤ shift T i := by
      by_contra! bad
      have h : k ≤ i := N.min'_le _ (mem_filter.mpr ⟨mem_univ _,bad⟩)
      omega
    have before := ho (mir k) k (by rw [hm]; omega) neg
    let l : Fin n := ⟨k.val-1,by omega⟩
    have val : l.val = k.val - 1 := rfl
    have pos := first l (by omega)
    unfold shift at pos
    refine ⟨k.val,k.isLt.le,first,fun j kj => ⟨?_,?_⟩⟩
    · by_contra! h
      have := ho j k h neg
      omega
    · have := st (show l < j by omega)
      omega
  refine ⟨n,le_rfl,?_,fun j hj => by omega⟩
  intro i _
  by_contra! bad
  exact anyNeg ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩

lemma mirror (sorted : SortedShifts) (reflected : ReflectedParity)
    {n : ℕ} (T : Fin n → ℤ) (st : StrictMono T)
    (ho : ∀ x y, 0 < shift T x → shift T y < 0 → x < y)
    (mir : Equiv.Perm (Fin n)) (hm : ∀ i, shift T (mir i) = -shift T i) :
    ∃ A B : Equiv.Perm (Fin n), ∀ i, T i = (A i).val + ((B i).val : ℤ) := by
  obtain ⟨p,pn,first,last⟩ := separator st ho mir hm
  obtain ⟨q,eq⟩ : ∃ q, n = p+q := ⟨n-p,by omega⟩
  subst n
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  let X (i : Fin p) := T (e (Sum.inl i))
  let Y (j : Fin q) := T (e (Sum.inr j)) - 2*(p:ℤ)
  have l (i) : (e (Sum.inl i)).val = i.val := rfl
  have r (j) : (e (Sum.inr j)).val = p + j.val := rfl
  have sx : StrictMono X := fun _ _ ij => st ij
  have sy : StrictMono Y := by
    intro j k jk
    have le : e (Sum.inr j) < e (Sum.inr k) := by
      have := r j
      have := r k
      omega
    exact sub_lt_sub_right (st le) _
  have ax (i) : shift T (e (Sum.inl i)) = shift X i := by
    simp only [shift,l,X]
  have by' (j) : shift T (e (Sum.inr j)) = shift Y j := by
    simp only [shift,r,Y]
    omega
  have px (i) : 0 ≤ shift X i := by
    rw [← ax]
    exact first _ (by rw [l]; omega)
  have bound (j) := last (e (Sum.inr j)) (by rw [r]; omega)
  have ny (j) : shift Y j ≤ 0 := by rw [← by']; exact (bound j).1
  have byl (j) : -1 ≤ Y j := by
    have := (bound j).2
    unfold Y
    omega
  exact join sorted reflected e T X Y (fun i => rfl) (fun j => by unfold Y; omega)
    sx sy px ny byl (match_mirror e ax by' px ny mir hm)

end RankMirror

theorem rank_pair_mirror_shifts (n : ℕ) (T : Fin n → ℤ) (st : StrictMono T)
    (ho : ∀ x y : Fin n, 2*(x.val:ℤ) < T x → T y < 2*(y.val:ℤ) → x < y)
    (mir : Equiv.Perm (Fin n))
    (hm : ∀ x, T x + T (mir x) = 2*(x.val:ℤ) + 2*(mir x).val) :
    ∃ A B : Equiv.Perm (Fin n), ∀ i, T i = (A i).val + ((B i).val : ℤ) := by
  refine RankMirror.mirror rank_pair_sorted_shifts rank_pair_reflected_parity T st ?_ mir ?_
  · intro x y a b
    unfold RankMirror.shift at a b
    exact ho _ _ (by omega) (by omega)
  · intro x
    have := hm x
    unfold RankMirror.shift
    omega
