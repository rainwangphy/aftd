import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainManyPairs
import AFTD.Kb.Tcs.BalancedChainDifferenceSupport
import AFTD.Kb.Tcs.BalancedChainWindowSampling
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# balanced_chain_profile_rare

Topic: combinatorics   Node: dc96a52518ca

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Fix D and positive L,H. For some N consider 2HN successive blocks of three ranks, with half-rank starting at k and spaced by L. Suppose at least 2N blocks have a rank with at most D available sets. If all three copies of each site are independently colored with eight colors and every site with all copies zero is pinned positive, at most a fraction 1/H of colorings can have an increasing sequence using those families and balanced by any extension of the pins.
-/

open Finset in
set_option maxHeartbeats 2600000 in
theorem balanced_chain_profile_rare (D L H : ℕ) (lp : 0 < L) (hp : 0 < H) :
    ∃ N : ℕ, 0 < N ∧ ∀ {α : Type} [Fintype α] [DecidableEq α]
      (k : ℕ) (V : ℕ → Finset (Finset α)) (J : Finset ℕ),
      J ⊆ range (2*H*N) → 2*N ≤ J.card →
      (∀ j ∈ J, ∃ i ≤ 2, (V (3*j+i)).card ≤ D) →
      ∀ S : Finset (α × Fin 3 → Fin 8),
      (∀ f ∈ S, ∃ (Y : Finset α) (X : ℕ → Finset α), Monotone X ∧
        (∀ x : α, (∀ i, f (x,i) = 0) → x ∈ Y) ∧
        ∀ c < 3*(2*H*N), X c ∈ V c ∧ (X c).card = 2*(k+c*L) ∧
          (Y ∩ X c).card = k+c*L) →
      H*S.card ≤ Fintype.card (α × Fin 3 → Fin 8) := by
  classical
  let R := 2*(6*H)*L
  obtain ⟨n,sample⟩ := balanced_chain_window_sampling (2*D*R*3) H
  let N := n*(2*H)+1
  refine ⟨N,Nat.succ_pos _,?_⟩
  intro α _ _ k V J sub big narrow S serve
  obtain ⟨I,ins,ni,pairs⟩ := balanced_chain_many_pairs hp J sub big
  have large : n ≤ I.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*H by omega)
    exact le_trans (Nat.le_succ _) ni
  have get (i : ℕ) (hi : i ∈ I) : ∃ s t : ℕ,
      6*H*i ≤ s ∧ s < t ∧ t < 6*H*(i+1) ∧
      (V s).card ≤ D ∧ (V t).card ≤ D := by
    obtain ⟨s,hs,t,ht,a,b,c⟩ := pairs i hi
    obtain ⟨u,hu,su⟩ := narrow s hs
    obtain ⟨v,hv,tv⟩ := narrow t ht
    rw [show 6*H*i = 3*(2*H*i) by ring,show 6*H*(i+1) = 3*(2*H*(i+1)) by ring]
    exact ⟨3*s+u,3*t+v,by omega,by omega,by omega,su,tv⟩
  choose! s t endpoints using get
  choose W size reach using fun i => balanced_chain_difference_support (V (s i) ∪ V (t i)) R
  let U := fun i => W i ×ˢ (univ : Finset (Fin 3))
  have small (i) (hi : i ∈ I) : (U i).card ≤ 2*D*R*3 := by
    have e := endpoints i hi
    have a : (V (s i) ∪ V (t i)).card ≤ 2*D :=
      (card_union_le _ _).trans (by omega)
    rw [show U i = W i ×ˢ (univ : Finset (Fin 3)) from rfl,card_product,
      card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((size i).trans (Nat.mul_le_mul_right _ a))
  refine le_trans (Nat.mul_le_mul_left H (card_le_card ?_)) (sample I U large small)
  intro f hf
  obtain ⟨Y,X,mono,pins,ok⟩ := serve f hf
  have diff (i) (hi : i ∈ I) : ∃ z : α × Fin 3, z.1 ∈ X (t i) \ X (s i) ∧
      z ∈ U i ∧ f z ≠ 0 := by
    obtain ⟨lo,lt,up,-,-⟩ := endpoints i hi
    have it : i+1 ≤ N := mem_range.mp (ins hi)
    have last := Nat.mul_le_mul_left (6*H) it
    rw [show 6*H*N = 3*(2*H*N) by ring] at last
    obtain ⟨hx,cx,bx⟩ := ok (s i) (by omega)
    obtain ⟨hy,cy,by'⟩ := ok (t i) (by omega)
    have inc := mono lt.le
    have dc : (X (t i) \ X (s i)).card ≤ R := by
      rw [card_sdiff_of_subset inc,cx,cy]
      rw [Nat.mul_add,mul_one] at up
      have z := Nat.mul_le_mul_right L (show t i ≤ s i + 6*H by omega)
      rw [add_mul] at z
      unfold R
      rw [show 2*(6*H)*L = 2*(6*H*L) by ring]
      omega
    have all := reach i _ (mem_union_left _ hx) _ (mem_union_right _ hy) inc dc
    have existsNeg : ∃ x ∈ X (t i) \ X (s i), x ∉ Y := by
      by_contra! no
      have eq : (Y ∩ X (t i)) \ (Y ∩ X (s i)) = X (t i) \ X (s i) := by
        ext x
        have nx := no x
        simp only [mem_sdiff,mem_inter] at nx ⊢
        tauto
      have e := congrArg Finset.card eq
      rw [card_sdiff_of_subset (inter_subset_inter (Subset.refl _) inc),
        card_sdiff_of_subset inc,bx,by',cx,cy] at e
      have := Nat.mul_lt_mul_of_pos_right lt lp
      omega
    obtain ⟨x,dx,ny⟩ := existsNeg
    have ex := mt (pins x) ny
    push Not at ex
    obtain ⟨a,ha⟩ := ex
    exact ⟨(x,a),dx,mem_product.mpr ⟨all dx,mem_univ _⟩,ha⟩
  by_cases has : I.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp has]
    exact mem_filter.mpr ⟨mem_univ _,fun P ps => by
      rw [Finset.subset_empty.mp ps]
      simp⟩
  obtain ⟨ii,hii⟩ := has
  obtain ⟨zz,_⟩ := diff ii hii
  letI : Nonempty α := ⟨zz.1⟩
  choose! z hz uz nz using diff
  have sep (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) : z i ≠ z j := by
    intro eq
    have a := (endpoints i hi).2.2.1
    have b := (endpoints j hj).1
    have c := Nat.mul_le_mul_left (6*H) (show i+1 ≤ j from lt)
    have x := (mem_sdiff.mp (hz i hi)).1
    rw [eq] at x
    exact (mem_sdiff.mp (hz j hj)).2 (mono (by omega : t i ≤ s j) x)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro P pi
  apply card_le_card_of_injOn z
  · exact fun i hi => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,uz i (pi hi)⟩,nz i (pi hi)⟩
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt fun l => sep j i (pi hj) (pi hi) l eq.symm)
    (le_of_not_gt fun l => sep i j (pi hi) (pi hj) l eq)
