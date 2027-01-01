import AFTD.Prelude
import AFTD.Kb.Tcs.UlamInsertionBranches
import AFTD.Kb.Tcs.UlamExtensionLayerBound
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_cross_extension_deficit

Topic: combinatorics   Node: 47b78ca51da7

Provenance: original. Related work: IN-3898. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Theorem 1.2 and Section 6 Problem 2. Both ask for the size and rigidity of a single family. This two-family bound concerns extensions of incompatible orders. Experiment 100592 tested small instances. It generalizes ulam_insertion_card_bound to arbitrary numbers of insertions.

Let n and t be natural numbers and S a subset of Fin n of size s with 3 ≤ t ≤ s. Let a and b be permutations of Fin n whose restrictions to S have UBound.dist a b S greater than s minus t, so their longest common subsequence on S has length less than t. Let F and G be nonempty finite sets of permutations of Fin n. Every member of F agrees in relative order with a on S, and every member of G agrees with b on S. Suppose that for every f in F and every g in G the longest common subsequence of f and g has length at least t. Then the cardinality of F plus the cardinality of G plus (t−1) to the power n−s is at most n.descFactorial (n−s) plus one. A permutation maps positions to labels, so relative orders compare inverse images.
-/

namespace UFibre
open UBound Finset

variable {n : ℕ}

private noncomputable def part (F : Fam n) (S : Pool n) (x : Fin n) (i : ℕ) : Fam n :=
  F.filter fun a => rk a S x = i

private lemma part_eq {F : Fam n} {S : Pool n} {x : Fin n} {i : ℕ} {a f u : Word n}
    (af : ∀ z ∈ F, Same z a S) (hf : f ∈ part F S x i) (hu : u ∈ part F S x i) :
    Same u f (insert x S) := by
  obtain ⟨hm,e⟩ := mem_filter.mp hf
  obtain ⟨hn,h⟩ := mem_filter.mp hu
  have same := (af u hn).trans (af f hm).symm
  refine fillRank u f (insert x S) {x} (same.mono ?_) ?_
  · intro z hz
    obtain ⟨i',j⟩ := mem_sdiff.mp hz
    exact (mem_insert.mp i').resolve_left fun e' => j (mem_singleton.mpr e')
  intro z hz
  have zx := mem_singleton.mp (mem_inter.mp hz).2
  subst z
  simpa [rk,filter_insert] using h.trans e.symm

private lemma part_bound {S : Pool n} {x : Fin n} {F : Fam n} {a : Word n}
    (af : ∀ u ∈ F, Same u a S) (i : ℕ) :
    (part F S x i).card ≤ n.descFactorial (n - (insert x S).card) := by
  classical
  by_cases h : (part F S x i).Nonempty
  · obtain ⟨f,hf⟩ := h
    have sub : part F S x i ⊆ cylinder f (univ \ insert x S) := by
      intro u hu
      exact mem_cylinder.mpr (by simpa using part_eq af hf hu)
    have e := card_le_card sub
    rwa [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at e
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

private lemma part_total (F : Fam n) (S : Pool n) (x : Fin n) :
    ∑ i ∈ range (S.card + 1), (part F S x i).card = F.card := by
  have bound (p : Word n) (_ : p ∈ F) : rk p S x ∈ range (S.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
  exact (sum_card_fiberwise_eq_card_filter F _ (fun p => rk p S x)).trans
      (congrArg card (filter_true_of_mem bound))

private lemma part_pos {F : Fam n} (ne : F.Nonempty) (S : Pool n) (x : Fin n) :
    ∃ i ∈ range (S.card+1), 0 < (part F S x i).card := by
  obtain ⟨a,ha⟩ := ne
  exact ⟨rk a S x,mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _))),
    card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩⟩

private lemma params {k r : ℕ} (r2 : 2 ≤ r) (room : k + (r+1) ≤ n) :
    r^k ≤ n.descFactorial k ∧ (n.descFactorial k = 1 ∨ r ≤ r^k) ∧
      r*r^k ≤ (r-1)*n.descFactorial k + 1 := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    obtain ⟨l,_,_⟩ := ih (by omega)
    have h : 0 < r^k := pow_pos (by omega) _
    have m : r+2 ≤ n-k := by omega
    rw [pow_succ,Nat.descFactorial_succ]
    refine ⟨by rw [mul_comm]; exact Nat.mul_le_mul (by omega) l,
      Or.inr (Nat.le_mul_of_pos_left _ h),?_⟩
    have ra : r*r ≤ (r-1)*(n-k) := by
      calc
        _ ≤ (r-1)*(r+2) := by
          have e : r-1+1 = r := by omega
          nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ m
    calc
      _ = (r*r)*r^k := by ring
      _ ≤ (r-1)*(n-k)*n.descFactorial k := Nat.mul_le_mul ra l
      _ ≤ _ := by rw [mul_assoc]; omega

private lemma thick {F : Fam n} {S : Pool n} {x : Fin n} {u : ℕ} (pu : 0 < u)
    {I : Finset ℕ} (h : I.Nonempty)
    (inc : ∀ i ∈ I, u ≤ (part F S x i).card) :
    ∃ H : Fam n, H ⊆ F ∧ H.Nonempty ∧
      (∀ f ∈ H, u ≤ (part F S x (rk f S x)).card) ∧
      I ⊆ H.image (fun f => rk f S x) := by
  let H := F.filter fun f => u ≤ (part F S x (rk f S x)).card
  have sub : I ⊆ H.image (fun f => rk f S x) := by
    intro i hi
    obtain ⟨f,hf⟩ := card_pos.mp (pu.trans_le (inc i hi))
    obtain ⟨ff,e⟩ := mem_filter.mp hf
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨ff,by rw [e]; exact inc i hi⟩,e⟩
  exact ⟨H,filter_subset _ _,by obtain ⟨i,hi⟩ := h; obtain ⟨f,hf,_⟩ := mem_image.mp (sub hi); exact ⟨f,hf⟩,
    fun _ hf => (mem_filter.mp hf).2,sub⟩

lemma inductive_bound {r : ℕ} (r2 : 2 ≤ r) (k : ℕ) (S : Pool n)
    (sz : S.card + k = n) (hr : r+1 ≤ S.card)
    (a b : Word n) (bad : S.card ≤ UBound.dist a b S + r)
    (F G : Fam n) (nf : F.Nonempty) (ng : G.Nonempty)
    (af : ∀ f ∈ F, Same f a S) (bg : ∀ g ∈ G, Same g b S)
    (co : ∀ f ∈ F, ∀ g ∈ G, r+1 ≤ ulam_lcs n f g) :
    F.card + G.card + r^k ≤ n.descFactorial k + 1 := by
  classical
  induction k generalizing S a b F G with
  | zero =>
    have allS : S = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; omega)
    obtain ⟨f,hf⟩ := nf
    obtain ⟨g,hg⟩ := ng
    obtain ⟨D,_,hd,hD⟩ := deletion f g S
    have sm : Same a b (S \ D) :=
      ((af f hf).symm.mono sdiff_subset).trans (hD.trans ((bg g hg).mono sdiff_subset))
    have le := (UBound.dist_le sm).trans hd.le
    rw [allS,dist_univ f g] at le
    rw [allS,card_univ,Fintype.card_fin] at bad
    have := co f hf g hg
    omega
  | succ k ih =>
    obtain ⟨x,_,hx⟩ : ∃ x ∈ (univ : Pool n), x ∉ S := by
      by_contra! h
      have := card_le_card (show (univ : Pool n) ⊆ S from fun z hz => h z hz)
      rw [card_univ,Fintype.card_fin] at this
      omega
    have sz' : (insert x S).card + k = n := by rw [card_insert_of_notMem hx]; omega
    have dr : n-(insert x S).card = k := by omega
    obtain ⟨pl,aux,gap⟩ := params (n:=n) (k:=k) r2 (by omega)
    let A := fun i => (part F S x i).card
    let B := fun i => (part G S x i).card
    have ca (i : ℕ) (_ : i ∈ range (S.card+1)) : A i ≤ n.descFactorial k := by
      simpa only [dr] using (part_bound (x:=x) af i)
    have cb (i : ℕ) (_ : i ∈ range (S.card+1)) : B i ≤ n.descFactorial k := by
      simpa only [dr] using (part_bound (x:=x) bg i)
    have comb := ulam_extension_layer_bound A B r2 (by omega : r+1 ≤ S.card+1) pl
      (pow_pos (by omega) _) aux gap ca cb (part_pos nf S x) (part_pos ng S x)
    rw [Nat.descFactorial_succ,show n-k=S.card+1 by omega, pow_succ',← part_total F S x,
      ← part_total G S x]
    apply comb
    intro u v pu pv high hu hv
    obtain ⟨X,xf,xn,fx,ix⟩ := thick (F:=F) (S:=S) (x:=x) pu hu fun _ hi => (mem_filter.mp hi).2
    obtain ⟨Y,yg,yn,gy,jy⟩ := thick (F:=G) (S:=S) (x:=x) pv hv fun _ hj => (mem_filter.mp hj).2
    have good (f) (hf : f ∈ X) (g) (hg : g ∈ Y) :
        UBound.dist f g (insert x S) + r < (insert x S).card := by
      by_contra! h
      have ft : f ∈ part F S x (rk f S x) := mem_filter.mpr ⟨xf hf,rfl⟩
      have gt : g ∈ part G S x (rk g S x) := mem_filter.mpr ⟨yg hg,rfl⟩
      have small := ih (insert x S) sz' (by omega) f g h _ _ ⟨f,ft⟩ ⟨g,gt⟩
        (fun _ hh => part_eq af ft hh) (fun _ hh => part_eq bg gt hh)
        (fun i fi j gj => co i (mem_filter.mp fi).1 j (mem_filter.mp gj).1)
      have := fx f hf
      have := gy g hg
      omega
    have bnd := ulam_insertion_branches hx bad X Y xn yn (fun f hf => af f (xf hf))
      (fun g hg => bg g (yg hg)) good
    exact (Nat.add_le_add_right (Nat.add_le_add (card_le_card ix) (card_le_card jy)) r).trans bnd

end UFibre

theorem ulam_cross_extension_deficit {n t : ℕ} (S : UBound.Pool n)
    (ht : 3 ≤ t) (ts : t ≤ S.card) (a b : UBound.Word n)
    (bad : S.card < UBound.dist a b S + t)
    (F G : UBound.Fam n) (nf : F.Nonempty) (ng : G.Nonempty)
    (af : ∀ f ∈ F, UBound.Same f a S) (bg : ∀ g ∈ G, UBound.Same g b S)
    (co : ∀ f ∈ F, ∀ g ∈ G, t ≤ ulam_lcs n f g) :
    F.card + G.card + (t-1)^(n-S.card) ≤ n.descFactorial (n-S.card) + 1 := by
  have room : S.card ≤ n := by simpa using Finset.card_le_univ S
  exact UFibre.inductive_bound (r:=t-1) (by omega) _ S (by omega) (by omega)
    a b (by omega) F G nf ng af bg (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)])
