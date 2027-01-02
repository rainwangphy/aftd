import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_reflected_parity

Topic: social_choice   Node: 74ff43f25e4e

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Parity duality for the column labels in a rank pairing, used with rank_pair_sorted_shifts. Compare the X-ray conjecture https://math.mit.edu/~apost/papers/xray.pdf#page=9. AFTD experiments 101426–101427.

Take an arbitrary natural n and three integer lists T,U,V on Fin n, with each T(i)≥−1. Assume RankReflect.full for the concatenation of V and the list of −1−U(i), meaning all 2n entries are distinct and each is at least −n and strictly less than n. Then the number of ordered pairs of permutations A,B of Fin n with T(i)=A(i)+U(B(i)) for all i is congruent modulo two to the corresponding count with V replacing U.
-/

open Finset
open scoped Classical

namespace RankReflect

noncomputable section
variable {n : ℕ}
abbrev X (n : ℕ) := Fin n ⊕ Fin n
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
open Sum

def labels (T U : Fin n → ℤ) (P : Perm n) : X n → ℤ :=
  Sum.elim (fun i => T i - (P i).val) (fun j => -1 - U j)

def good (f : X n → ℤ) (M : X n → X n) : Prop :=
  Function.Involutive M ∧ ∀ i, f i + f (M i) = -1

def one (f : X n → ℤ) (M : X n → X n) : ZMod 2 :=
  if good f M then 1 else 0

def eqn (T U : Fin n → ℤ) (P Q : Perm n) : ZMod 2 :=
  if ∀ i, T i = (P i).val + U (Q i) then 1 else 0

lemma dbl (z : ZMod 2) : z + z = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 from rfl,zero_mul]

def cross (Q : Perm n) : X n → X n :=
  Sum.elim (inr ∘ Q) (inl ∘ Q.symm)

lemma cross_inj : Function.Injective (cross (n := n)) := by
  intro P Q h
  apply Equiv.ext
  intro i
  simpa [cross] using congrArg (fun f : X n → X n => f (inl i)) h

lemma classified (M : X n → X n) (hi : Function.Involutive M)
    (h : ∀ i j, M (inl i) ≠ inl j) : ∃ Q, cross Q = M := by
  have e (i) : ∃ j, M (inl i) = inr j := by
    cases v : M (inl i) with
    | inl j => exact (h _ _ v).elim
    | inr j => exact ⟨_,rfl⟩
  choose q pq using e
  have inj : Function.Injective q := by
    intro i j ij
    have z := hi.injective ((pq i).trans ((congrArg inr ij).trans (pq j).symm))
    exact inl.inj z
  let Q := Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj)
  refine ⟨Q,?_⟩
  have eq (i) : M (inl i) = inr (Q i) := pq _
  funext x
  cases x with
  | inl i => exact (eq i).symm
  | inr i =>
    have t := hi (inl (Q.symm i))
    rw [eq,Equiv.apply_symm_apply] at t
    exact t.symm

lemma cross_sum (T U : Fin n → ℤ) (P Q : Perm n) :
    one (labels T U P) (cross Q) = eqn T U P Q := by
  have iff' : good (labels T U P) (cross Q) ↔ ∀ i, T i = (P i).val + U (Q i) := by
    constructor
    · intro h i
      have := h.2 (inl i)
      simp [cross,labels] at this
      omega
    intro h
    constructor
    · rintro (i|j) <;> simp [cross]
    · rintro (i|j)
      · simp only [cross,labels,elim_inl,elim_inr,Function.comp_apply]
        have := h i
        omega
      · have := h (Q.symm j)
        rw [Equiv.apply_symm_apply] at this
        simp only [cross,labels,elim_inl,elim_inr,Function.comp_apply]
        omega
  simp only [one,eqn,iff']

lemma cancel_pair (T U : Fin n → ℤ) (M : X n → X n) (hi : Function.Involutive M)
    {i j : Fin n} (e : M (inl i) = inl j) :
    ∑ P : Perm n, one (labels T U P) M = 0 := by
  by_cases same : i = j
  · subst j
    apply sum_eq_zero
    intro P _
    apply if_neg
    intro h
    have z := h.2 (inl i)
    rw [e] at z
    omega
  let W := Equiv.swap i j
  have rev : M (inl j) = inl i := by rw [← e,hi _]
  have flip (P : Perm n) (h : good (labels T U P) M) :
      good (labels T U (W.trans P)) M := by
    refine ⟨hi,?_⟩
    have z := h.2 (inl i)
    rw [e] at z
    simp only [labels,elim_inl] at z
    have same_at (x : X n) (a : x ≠ inl i) (b : x ≠ inl j) :
        labels T U (W.trans P) x = labels T U P x := by
      rcases x with x|x
      · simp only [ne_eq,inl.injEq] at a b
        simp [labels,W,Equiv.swap_apply_of_ne_of_ne a b]
      · rfl
    intro x
    by_cases a : x = inl i
    · simp [a,e,labels,W]; omega
    by_cases b : x = inl j
    · simp [b,rev,labels,W]; omega
    rw [same_at x a b,same_at (M x) (fun h => b (hi.injective (h.trans rev.symm)))
      (fun h => a (hi.injective (h.trans e.symm)))]
    exact h.2 x
  have back (P : Perm n) : W.trans (W.trans P) = P := by ext; simp [W]
  apply sum_ninvolution (fun P => W.trans P)
  · intro P
    have test : good (labels T U (W.trans P)) M ↔ good (labels T U P) M :=
      ⟨fun h => by simpa only [back] using flip _ h,flip P⟩
    simp only [one,test,dbl]
  · intro P _ a
    exact same (P.injective (by simpa [W] using congrArg (fun Q : Perm n => Q i) a.symm))
  · exact fun _ => mem_univ _
  · exact back

lemma expand (T U : Fin n → ℤ) :
    (∑ P : Perm n, ∑ M : X n → X n, one (labels T U P) M) =
    ∑ P : Perm n, ∑ Q : Perm n, eqn T U P Q := by
  rw [sum_comm, sum_comm (f := fun P Q : Perm n => eqn T U P Q)]
  let S := univ.image (cross (n:=n))
  rw [← sum_subset (subset_univ S) (f := fun M => ∑ P : Perm n, one (labels T U P) M)]
  · unfold S
    rw [sum_image cross_inj.injOn]
    simp only [cross_sum]
  intro M _ h
  by_cases hi : Function.Involutive M
  · by_cases ex : ∃ i j, M (inl i) = inl j
    · obtain ⟨i,j,e⟩ := ex
      exact cancel_pair T U M hi e
    push Not at ex
    obtain ⟨Q,rfl⟩ := classified M hi ex
    exact (h (mem_image_of_mem _ (mem_univ Q))).elim
  exact sum_eq_zero fun P _ => if_neg (fun e => hi e.1)

lemma cancel_collision (f : X n → ℤ) (bad : ¬Function.Injective f) :
    ∑ M : X n → X n, one f M = 0 := by
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨a,b,e,ne⟩ := bad
  let W := Equiv.swap a b
  let g (M : X n → X n) (i : X n) := W (M (W i))
  have ew (x) : f (W x) = f x := by
    by_cases xa : x = a
    · simp [xa,W,e]
    by_cases xb : x = b
    · simp [xb,W,e]
    simp [W,Equiv.swap_apply_of_ne_of_ne xa xb]
  have back (M) : g (g M) = M := by funext i; simp [g,W]
  have flip (M) (h : good f M) : good f (g M) := by
    constructor
    · intro i
      simp [g,W,h.1 _]
    intro i
    change f i + f (W (M (W i))) = -1
    simpa only [ew] using h.2 (W i)
  apply sum_ninvolution g
  · intro M
    have eq : good f (g M) ↔ good f M :=
      ⟨fun h => by simpa only [back] using flip _ h,flip M⟩
    simp only [one,eq,dbl]
  · intro M hn hg
    have h : good f M := by by_contra he; exact hn (if_neg he)
    have ua : M a ≠ a := by
      intro eq
      have z := h.2 a
      rw [eq] at z
      omega
    have ub : M a ≠ b := by
      intro eq
      have z := h.2 a
      rw [eq,e] at z
      omega
    have z := congrFun hg b
    have ma : M a = M b := by simpa [g,W,Equiv.swap_apply_of_ne_of_ne ua ub] using z
    exact ne (h.1.injective ma)
  · exact fun _ => mem_univ _
  · exact back

def full (f : X n → ℤ) := Function.Injective f ∧
  ∀ i, -(n:ℤ) ≤ f i ∧ f i < n

lemma cover {f : X n → ℤ} (h : full f) {a : ℤ} (lo : -(n:ℤ) ≤ a) (hi : a < n) :
    ∃ i, f i = a := by
  have v : univ.image f = Ico (-(n:ℤ)) (n:ℤ) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_Ico.mpr (h.2 j)
    rw [card_image_of_injective _ h.1,card_univ,Int.card_Ico]
    simp only [X,Fintype.card_sum,Fintype.card_fin]
    omega
  have ha := mem_Ico.mpr (And.intro lo hi)
  rw [← v] at ha
  simpa only [mem_image,mem_univ,true_and] using ha

lemma match_count (f : X n → ℤ) (low : ∀ i, -(n:ℤ) ≤ f i) :
    ∑ M : X n → X n, one f M = if full f then 1 else 0 := by
  by_cases hf : full f
  · rw [if_pos hf]
    have inv (i) : ∃ j, f j = -1 - f i := by
      have := hf.2 i
      exact cover hf (by omega) (by omega)
    choose M hM using inv
    have goodM : good f M := by
      constructor
      · intro i
        apply hf.1
        rw [hM,hM]
        omega
      intro i
      rw [hM]
      omega
    rw [sum_eq_single_of_mem M (mem_univ _) _]
    · exact if_pos goodM
    intro N _ ne
    apply if_neg
    intro hn
    apply ne
    funext i
    apply hf.1
    rw [hM]
    have := hn.2 i
    omega
  rw [if_neg hf]
  by_cases inj : Function.Injective f
  · apply sum_eq_zero
    intro M _
    apply if_neg
    intro hm
    apply hf
    refine ⟨inj,fun i => ⟨low i,?_⟩⟩
    have := low (M i)
    have := hm.2 i
    omega
  exact cancel_collision f inj

lemma converted (T U V : Fin n → ℤ) (P : Perm n)
    (h : full (Sum.elim V (fun i => -1 - U i))) :
    (if full (labels T U P) then (1 : ZMod 2) else 0) =
      ∑ Q : Perm n, eqn T V P Q := by
  let f := Sum.elim V (fun i => -1 - U i)
  have curve (Q : Perm n) (hq : ∀ i, T i = (P i).val + V (Q i)) :
      full (labels T U P) := by
    have e : labels T U P = f ∘ (Equiv.sumCongr Q (Equiv.refl _)) := by
      funext x
      rcases x with i|j
      · simp only [labels,f,Function.comp_apply,Equiv.sumCongr_apply,Sum.map_inl,
          elim_inl,hq,add_sub_cancel_left]
      · rfl
    rw [e]
    exact ⟨h.1.comp (Equiv.sumCongr Q (Equiv.refl _)).injective,fun _ => h.2 _⟩
  by_cases hf : full (labels T U P)
  · rw [if_pos hf]
    have find (i : Fin n) : ∃ j, labels T U P (inl i) = V j := by
      obtain ⟨a,b⟩ := hf.2 (inl i)
      obtain ⟨j|j,e⟩ := cover h a b
      · exact ⟨j,e.symm⟩
      · have hh : labels T U P (inr j) = labels T U P (inl i) := e
        exact (Sum.inr_ne_inl (hf.1 hh)).elim
    choose q hq using find
    have inj : Function.Injective q := by
      intro i j e
      exact inl.inj (hf.1 ((hq i).trans ((congrArg V e).trans (hq j).symm)))
    let Q := Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj)
    have e (i) : T i = (P i).val + V (Q i) := by
      have hi : T i - (P i).val = V (Q i) := hq i
      omega
    rw [sum_eq_single_of_mem Q (mem_univ _) _]
    · exact (if_pos e).symm
    intro R _ ne
    apply if_neg
    intro hr
    apply ne
    apply Equiv.ext
    intro i
    have eq : V (R i) = V (Q i) := add_left_cancel ((hr i).symm.trans (e i))
    exact inl.inj (h.1 (a₁ := inl (R i)) (a₂ := inl (Q i)) eq)
  rw [if_neg hf]
  exact (sum_eq_zero fun Q _ => if_neg (fun hq => hf (curve Q hq))).symm

end
end RankReflect

theorem rank_pair_reflected_parity (n : ℕ) (T U V : Fin n → ℤ)
    (lo : ∀ i, -1 ≤ T i)
    (h : RankReflect.full (Sum.elim V (fun i => -1 - U i))) :
    (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if ∀ i, T i = (x.1 i).val + U (x.2 i) then (1 : ZMod 2) else 0) =
    (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if ∀ i, T i = (x.1 i).val + V (x.2 i) then (1 : ZMod 2) else 0) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑ P : RankReflect.Perm n, ∑ Q, RankReflect.eqn T U P Q) =
    ∑ P : RankReflect.Perm n, ∑ Q, RankReflect.eqn T V P Q
  rw [← RankReflect.expand]
  apply sum_congr rfl
  intro P _
  have low : ∀ i, -(n:ℤ) ≤ RankReflect.labels T U P i := by
    rintro (i|j)
    · simp only [RankReflect.labels,Sum.elim_inl]
      have := lo i
      omega
    exact (h.2 (Sum.inr j)).1
  rw [RankReflect.match_count _ low,RankReflect.converted T U V P h]
