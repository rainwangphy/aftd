import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairSpareLimit
import AFTD.Kb.GameTheoryEconomics.BalancedTriangleProposals

/-!
# balanced_pair_single_bad

Topic: fair_division   Node: 38f4828d9eee

Provenance: helper lemma. IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. Bottleneck for a matching route on pairs. The stronger zero-unsafe condition failed in experiments 87144, 87155, 87159 and 87161. See the packets campaign note.

For each positive n and each family of n symmetric real pair scores on three copies of Fin n, the items can be permuted into n indexed pairs and n leftover items as follows. Agent i owns pair i. A leftover d is unsafe at pair j when some observer strictly prefers all three pairs in the triple formed at j using d to their own pair. Some pair has no unsafe leftover and every pair has at most one unsafe leftover. The observers may differ between witnesses.
-/

open Finset Limit3145
set_option maxHeartbeats 1500000
namespace Match3290
variable {n : ℕ}

lemma layout {C : Fin n → Finset (X n)}
    (sz : ∀ i, (C i).card = 2) (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∃ p : Equiv.Perm (X n),
      (∀ i, C i = {p (first i),p (second i)}) ∧ (∀ d i, p (spare d) ∉ C i) := by
  classical
  choose a b ab eq using fun i => card_eq_two.mp (sz i)
  let src : Fin n ⊕ Fin n → X n := Sum.elim first second
  let dst : Fin n ⊕ Fin n → X n := Sum.elim a b
  have hs : Function.Injective src := by
    rintro (i|i) (j|j) e <;> simp [src,first,second] at e ⊢ <;> exact e
  have uniq (i j) (x) (hi : x ∈ C i) (hj : x ∈ C j) : i = j :=
    Classical.byContradiction fun ne => disjoint_left.mp (sep i j ne) hi hj
  have am (i) : a i ∈ C i := by simp [eq]
  have bm (i) : b i ∈ C i := by simp [eq]
  have hd : Function.Injective dst := by
    rintro (i|i) (j|j) e
    · change a i = a j at e
      rw [uniq i j _ (am i) (e.symm ▸ am j)]
    · change a i = b j at e
      have h := uniq i j _ (am i) (e.symm ▸ bm j)
      subst j; exact (ab i e).elim
    · change b i = a j at e
      have h := uniq i j _ (bm i) (e.symm ▸ am j)
      subst j; exact (ab i e.symm).elim
    · change b i = b j at e
      rw [uniq i j _ (bm i) (e.symm ▸ bm j)]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair src dst hs hd
  have ci (i) : C i = {p (first i),p (second i)} := by
    rw [show p (first i) = a i from hp (.inl i),show p (second i) = b i from hp (.inr i)]
    exact eq i
  refine ⟨p,ci,fun d i => ?_⟩
  simp [ci,spare,first,second]

lemma floorExists {B : Type} [Fintype B] (v : B → B → ℝ) (T : Finset B) :
    ∃ t : ℝ, T.card = 3 →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → t ≤ v x y) ∧
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ t = v x y := by
  classical
  by_cases sz : T.card = 3
  · let D := (T ×ˢ T).filter (fun z => z.1 ≠ z.2)
    obtain ⟨a,b,c,ab,_,_,eq⟩ := card_eq_three.mp sz
    have ne : D.Nonempty := ⟨(a,b),by simp [D,eq,ab]⟩
    obtain ⟨⟨x,y⟩,mem,mn⟩ := exists_min_image D (fun z => v z.1 z.2) ne
    obtain ⟨m,xy⟩ := mem_filter.mp mem
    obtain ⟨xm,ym⟩ := mem_product.mp m
    exact ⟨v x y,fun _ => ⟨fun l hl k hk ne =>
      mn (l,k) (mem_filter.mpr ⟨mem_product.mpr ⟨hl,hk⟩,ne⟩),x,xm,y,ym,xy,rfl⟩⟩
  exact ⟨0,fun eq => (sz eq).elim⟩

lemma min_le_edge {B : Type} {a b c x y : B} [DecidableEq B] (v : B → B → ℝ)
    (s : ∀ x y, v x y = v y x)
    (hx : x ∈ ({c,a,b} : Finset B)) (hy : y ∈ ({c,a,b} : Finset B)) (xy : x ≠ y) :
    min (v a b) (min (v a c) (v b c)) ≤ v x y := by
  simp only [mem_insert,mem_singleton] at hx hy
  simp only [min_le_iff]
  rcases hx with h|h|h <;> rcases hy with k|k|k <;> subst x <;> subst y
  · exact (xy rfl).elim
  · exact .inr (.inl (s a c).le)
  · exact .inr (.inr (s b c).le)
  · exact .inr (.inl le_rfl)
  · exact (xy rfl).elim
  · exact .inl le_rfl
  · exact .inr (.inr le_rfl)
  · exact .inl (s a b).le
  · exact (xy rfl).elim

lemma rich (hn : 0 < n) (S : Finset (X n)) (sm : S.card ≤ 2 * (Fintype.card (Fin n) - 1)) :
    ∃ R : Finset (X n), True ∧ R.card = 3 ∧ Disjoint R S := by
  have len : 3 ≤ Sᶜ.card := by
    rw [card_compl]
    simp only [X,Fintype.card_sum,Fintype.card_fin] at sm ⊢
    omega
  obtain ⟨R,sub,sz⟩ := exists_subset_card_eq len
  exact ⟨R,trivial,sz,disjoint_left.mpr (fun _ hr => mem_compl.mp (sub hr))⟩
end Match3290
open Match3290

theorem balanced_pair_single_bad (n : ℕ) (hn : 0 < n)
    (v : Fin n → (Fin n ⊕ Fin n ⊕ Fin n) → (Fin n ⊕ Fin n ⊕ Fin n) → ℝ)
    (sym : ∀ i x y, v i x y = v i y x) :
    ∃ p : Equiv.Perm (Fin n ⊕ Fin n ⊕ Fin n),
      (∃ j, ∀ d i, Limit3145.triangle (v i) p j d ≤ Limit3145.pair (v i) p i) ∧
      ∀ j d e, (∃ i, Limit3145.pair (v i) p i < Limit3145.triangle (v i) p j d) →
        (∃ i, Limit3145.pair (v i) p i < Limit3145.triangle (v i) p j e) → d = e := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  choose u hu using fun i T => floorExists (v i) T
  obtain ⟨C,W,h,sep,⟨j₀,z⟩,safe⟩ := balanced_triangle_proposals (fun _ => True) u (rich hn)
  obtain ⟨p,ci,free⟩ := layout (fun k => (h k).1) sep
  have own (i) : u i (W i) ≤ pair (v i) p i := by
    have sub := (h i).2.1
    rw [ci] at sub
    exact (hu i (W i) (h i).2.2.1).1 _ (sub (mem_insert_self ..)) _
      (sub (by simp : p (second i) ∈ ({p (first i), p (second i)} : Finset (X n))))
      (by simp [first,second])
  have lower (j d i) : triangle (v i) p j d ≤ u i (insert (p (spare d)) (C j)) := by
    have sz : (insert (p (spare d)) (C j)).card = 3 := by
      rw [card_insert_of_notMem (free d j),(h j).1]
    obtain ⟨x,hx,y,hy,xy,eq⟩ := (hu i _ sz).2
    rw [eq]
    rw [ci] at hx hy
    exact min_le_edge (v i) (sym i) hx hy xy
  have only (j d) (bad : ∃ i, pair (v i) p i < triangle (v i) p j d) :
      insert (p (spare d)) (C j) = W j := by
    obtain ⟨i,lt⟩ := bad
    by_contra ne
    exact lt.not_ge ((lower j d i).trans ((safe j _ (free d) trivial ne i).trans (own i)))
  refine ⟨p,⟨j₀,fun d i => (lower j₀ d i).trans ((z _ (free d) trivial i).trans (own i))⟩,?_⟩
  intro j d e bd be
  have eq := (only j d bd).trans (only j e be).symm
  have mem : p (spare d) ∈ insert (p (spare e)) (C j) := by rw [← eq]; simp
  have de := p.injective ((mem_insert.mp mem).resolve_right (free d j))
  simpa [spare] using de
