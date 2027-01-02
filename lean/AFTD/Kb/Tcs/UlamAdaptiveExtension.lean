import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPeakPolicy
import AFTD.Kb.Tcs.UlamGapMarkLayer
import AFTD.Kb.Tcs.UlamInsertionBranches
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_adaptive_extension

Topic: combinatorics   Node: 9998103f4344

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

Take integers p≥0 and t≥p+2. A nonnegative integer score V(F,S) on a family and an anchor subset is zero for empty families and at most |F| when all labels are anchors. At each proper subset S one can choose a new label common to all families so that for each F its score is at most the sum over insertion ranks of the scores for the corresponding subfamilies with that label added to S, plus p extra copies of one term. Take two prescribed orders on S whose longest common subsequence has length below t. If F and G extend the respective orders and every cross pair shares a subsequence of length t, their two scores sum to at most (n+p) descending n−|S|.
-/

open Finset UBound
set_option maxHeartbeats 1200000
namespace UGapMark
variable {n p : ℕ} {V : Fam n → Pool n → ℕ}

lemma support (pol : Policy p V) {F : Fam n} {S : Pool n} {x : Fin n} {I : Finset ℕ} (h : I.Nonempty)
    (pos : ∀ i ∈ I, 0 < branches V F S x i) :
    ∃ H : Fam n, H ⊆ F ∧ H.Nonempty ∧
      (∀ f ∈ H, rk f S x ∈ I) ∧ I ⊆ H.image (fun f => rk f S x) := by
  let H := F.filter fun f => rk f S x ∈ I
  have cover : I ⊆ H.image (fun f => rk f S x) := by
    intro i hi
    have ne : (slice F S x i).Nonempty := by
      by_contra bad
      have b := pos i hi
      rw [branches, not_nonempty_iff_eq_empty.mp bad, pol.2.1] at b
      omega
    obtain ⟨f,hf⟩ := ne
    obtain ⟨ff,e⟩ := mem_filter.mp hf
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨ff,by rw [e]; exact hi⟩,e⟩
  refine ⟨H,filter_subset _ _,?_,fun f hf => (mem_filter.mp hf).2,cover⟩
  obtain ⟨i,hi⟩ := h
  obtain ⟨f,hf,_⟩ := mem_image.mp (cover hi)
  exact ⟨f,hf⟩

lemma cap (pol : Policy p V) (k : ℕ) (S : Pool n)
    (sz : S.card + k = n) (a : Word n) (F : Fam n) (af : ∀ f ∈ F, Same f a S) :
    V F S ≤ (n+p).descFactorial k := by
  classical
  induction k generalizing S a F with
  | zero =>
    have allS : S = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; omega)
    subst S
    have sub : F ⊆ cylinder a ∅ := fun u hu => mem_cylinder.mpr (by simpa using af u hu)
    exact (pol.1 F).trans ((card_le_card sub).trans (by simp [card_cylinder]))
  | succ k ih =>
    obtain ⟨x,hx,h⟩ := pol.2.2 S (by omega)
    obtain ⟨i,_,le⟩ := h F
    have eq : (insert x S).card + k = n := by rw [card_insert_of_notMem hx]; omega
    have each (u : ℕ) : branches V F S x u ≤ (n+p).descFactorial k := by
      by_cases ne : (slice F S x u).Nonempty
      · obtain ⟨f,hf⟩ := ne
        exact ih (insert x S) eq f _ (fun _ hu => fixed af hf hu)
      rw [branches, not_nonempty_iff_eq_empty.mp ne, pol.2.1]
      exact Nat.zero_le _
    apply le.trans
    apply (Nat.add_le_add (sum_le_sum fun u _ => each u) (Nat.mul_le_mul_left p (each i))).trans
    rw [sum_const,card_range,smul_eq_mul,Nat.descFactorial_succ,show n+p-k=S.card+1+p by omega]
    exact (Nat.add_mul _ _ _).ge

lemma pair (pol : Policy p V) {r : ℕ} (r2 : p+1 ≤ r) (k : ℕ) (S : Pool n)
    (sz : S.card + k = n) (a b : Word n) (bad : S.card ≤ UBound.dist a b S + r)
    (F G : Fam n) (af : ∀ f ∈ F, Same f a S) (bg : ∀ g ∈ G, Same g b S)
    (co : ∀ f ∈ F, ∀ g ∈ G, r+1 ≤ ulam_lcs n f g) :
    V F S + V G S ≤ (n+p).descFactorial k := by
  classical
  induction k generalizing S a b F G with
  | zero =>
    by_cases nf : F.Nonempty
    · by_cases ng : G.Nonempty
      · have allS : S = univ :=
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
        have upper : ulam_lcs n f g ≤ n := by
          unfold ulam_lcs
          exact Finset.sup_le fun s _ => by simpa using (card_le_univ s)
        omega
      rw [not_nonempty_iff_eq_empty.mp ng, pol.2.1, add_zero]
      exact cap pol 0 S sz a F af
    rw [not_nonempty_iff_eq_empty.mp nf, pol.2.1, zero_add]
    exact cap pol 0 S sz b G bg
  | succ k ih =>
    obtain ⟨x,hx,h⟩ := pol.2.2 S (by omega)
    obtain ⟨i,hi,fi⟩ := h F
    obtain ⟨j,hj,gj⟩ := h G
    have eq : (insert x S).card + k = n := by rw [card_insert_of_notMem hx]; omega
    let L := (n+p).descFactorial k
    have each (H : Fam n) (z : Word n) (ord : ∀ u ∈ H, Same u z S) (u : ℕ)
        (_ : u < S.card + 1) : branches V H S x u ≤ L := by
      by_cases ne : (slice H S x u).Nonempty
      · obtain ⟨f,hf⟩ := ne
        exact cap pol k (insert x S) eq f _ (fun _ hu => fixed ord hf hu)
      rw [branches, not_nonempty_iff_eq_empty.mp ne, pol.2.1]
      exact Nat.zero_le _
    apply (Nat.add_le_add fi gj).trans
    rw [Nat.descFactorial_succ,show n+p-k=S.card+1+p by omega]
    apply ulam_gap_mark_layer p _ _ i j hi hj (each F a af) (each G b bg)
    intro X Y sx sy nx ny high
    obtain ⟨u,hu⟩ := nx
    obtain ⟨v,hv⟩ := ny
    obtain ⟨P,pf,pn,px,xp⟩ := support (F:=F) (S:=S) (x:=x) pol ⟨u,hu⟩
      (fun z hz => by have := high z hz v hv; have := each G b bg v (mem_range.mp (sy hv)); omega)
    obtain ⟨Q,qg,qn,qy,yq⟩ := support (F:=G) (S:=S) (x:=x) pol ⟨v,hv⟩
      (fun z hz => by have := high u hu z hz; have := each F a af u (mem_range.mp (sx hu)); omega)
    have good (f) (hf : f ∈ P) (g) (hg : g ∈ Q) :
        UBound.dist f g (insert x S) + r < (insert x S).card := by
      by_contra! hbad
      have ft : f ∈ slice F S x (rk f S x) := mem_filter.mpr ⟨pf hf,rfl⟩
      have gt : g ∈ slice G S x (rk g S x) := mem_filter.mpr ⟨qg hg,rfl⟩
      have small := ih (insert x S) eq f g hbad _ _
        (fun _ hh => fixed af ft hh) (fun _ hh => fixed bg gt hh)
        (fun i t j u => co i (mem_filter.mp t).1 j (mem_filter.mp u).1)
      exact (not_lt_of_ge small) (high _ (px f hf) _ (qy g hg))
    have bnd := ulam_insertion_branches hx bad P Q pn qn (fun f hf => af f (pf hf))
      (fun g hg => bg g (qg hg)) good
    have := card_le_card xp
    have := card_le_card yq
    omega

end UGapMark

theorem ulam_adaptive_extension {n t p : ℕ} (ht : p+2 ≤ t)
    (V : Fam n → Pool n → ℕ) (pol : UGapMark.Policy p V)
    (S : Pool n) (a b : Word n) (bad : S.card < UBound.dist a b S + t)
    (F G : Fam n) (af : ∀ f ∈ F, Same f a S) (bg : ∀ g ∈ G, Same g b S)
    (co : ∀ f ∈ F, ∀ g ∈ G, t ≤ ulam_lcs n f g) :
    V F S + V G S ≤ (n+p).descFactorial (n-S.card) := by
  have room : S.card ≤ n := by simpa using card_le_univ S
  exact UGapMark.pair pol (r:=t-1) (by omega) _ S (by omega) a b (by omega)
    F G af bg (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)])
