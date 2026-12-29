import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePairPool
import AFTD.Kb.GameTheoryEconomics.BalancedPairTailMatching
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_threshold_pool

Topic: fair_division   Node: 702456c9b8f2

Provenance: original. Related work: IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Combining balanced_triple_pair_pool and balanced_pair_tail_matching in the residual instance. Compare balanced_triple_pivot_dichotomy. See pool.md and experiments 91169 and 91228.

Let α and ι be finite types with decidable equality, for items and observers respectively. Let V be a finite subset of α, let r and s be natural numbers, and assume |V| = 3|ι| + s and r < |ι|. Give each observer i a real value vᵢ on finite subsets of α and a real threshold tᵢ. Call a triple high if some observer values it strictly above its own threshold. Suppose every family of pairwise disjoint high triples contained in V has size at most r. For each i, each pair p in V and each set L of items in V outside p, including the empty L, suppose that if vᵢ(p ∪ {x}) < tᵢ for all x in L then both |L| ≤ s and |L| + r ≤ s + 1. In particular the hypotheses require r ≤ s + 1. Then there are pairwise disjoint triples Cᵢ contained in V, indexed by ι, with vᵢ(Cᵢ) ≥ tᵢ for each i. At least one Cⱼ is not high. Furthermore for every j and every two items x and y of V outside all the Cᵢ, if all triples in Cⱼ ∪ {x} are high and all triples in Cⱼ ∪ {y} are high then x = y.
-/

open Finset Pivot3290
set_option maxHeartbeats 1600000
namespace Threshold3369
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype ι]
    {T V : Finset α} {P : ι → Finset α} {H : Finset α → Prop} {r s : ℕ}

omit [DecidableEq ι] in
lemma produce [Fintype α] (size : V.card = 3 * Fintype.card ι + s) (lt : r < Fintype.card ι)
    (inside : ∀ p, H p → p ⊆ V)
    (bound : ∀ M : Family α, (∀ e ∈ M, e.card = 3 ∧ H e) → apart M → M.card ≤ r) :
    ∃ Z ⊆ V, Z.card = s+(Fintype.card ι-r) ∧
      ∃ P : ι → Finset α, (∀ i, (P i).card = 2 ∧ P i ⊆ V ∧ Disjoint (P i) Z ∧
        PairPool3369.quiet H Z (P i)) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
  classical
  let F := (univ : Finset (Family α)).filter fun B =>
     (∀ a ∈ B, a.card = 3 ∧ H a) ∧ apart B
  have non : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [apart]⟩⟩
  obtain ⟨M,mem,mx⟩ := exists_max_image F card non
  obtain ⟨high,sep⟩ := (mem_filter.mp mem).2
  have lim := bound M high sep
  let U := V \ M.biUnion id
  have sub : M.biUnion id ⊆ V := biUnion_subset.mpr (fun a ha => inside _ (high a ha).2)
  have hm : optimal H U M := by
    refine ⟨?_,sep,fun N a b => mx N (mem_filter.mpr ⟨mem_univ _,a,b⟩)⟩
    intro e he
    exact ⟨(high e he).1,(high e he).2,disjoint_left.mpr (fun x hx xu =>
      (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨e,he,hx⟩))⟩
  have lu : U.card = 2*(Fintype.card ι-M.card-1+1)+(s+(Fintype.card ι-M.card)) := by
    unfold U
    rw [card_sdiff_of_subset sub,size,size_tiles high sep]
    omega
  obtain ⟨W,wu,cw,B,cb,ap,p⟩ := PairPool3369.parts hm (Subset.refl _) _ _ lu
  obtain ⟨Z,zw,cz⟩ := exists_subset_card_eq (show s+(Fintype.card ι-r) ≤ W.card by omega)
  let e : ι ≃ ↥B := Fintype.equivOfCardEq (by rw [Fintype.card_coe]; omega)
  refine ⟨Z,zw.trans (wu.trans sdiff_subset),cz,fun i => (e i).val,?_,?_⟩
  · intro i
    obtain ⟨c,h,off,q⟩ := p _ (e i).property
    exact ⟨c,h.trans (union_subset sub sdiff_subset),off.mono_right zw,
      fun x hx y hy => q x (zw hx) y (zw hy)⟩
  · intro i j ne
    exact ap _ (e i).property _ (e j).property (fun eq => ne (e.injective (Subtype.ext eq)))

omit [DecidableEq ι] [Fintype ι] in
lemma joined {i j : ι} {x y : α}
    (ap : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (out : ∀ i, Disjoint (P i) T)
    (ne : i ≠ j) (xy : x ≠ y) (xt : x ∈ T) (yt : y ∈ T) :
    Disjoint (insert x (P i)) (insert y (P j)) := by
  have xi := disjoint_right.mp (out j) xt
  have yj := disjoint_right.mp (out i) yt
  exact disjoint_left.mpr (by
    intro z hx hy
    rcases mem_insert.mp hx with rfl | h
    · exact xi ((mem_insert.mp hy).resolve_left xy)
    rcases mem_insert.mp hy with rfl | h'
    · exact yj h
    exact disjoint_left.mp (ap i j ne) h h')

omit [Fintype ι] in
lemma keepRank (cp : ∀ i, (P i).card = 2)
    (ap : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (out : ∀ i, Disjoint (P i) T)
    (bound : ∀ M : Family α, (∀ e ∈ M, e.card = 3 ∧ H e) → apart M → M.card ≤ r)
    (B : Finset ι) (g : ↥B → α) (inj : Function.Injective g)
    (hi : ∀ i : ↥B, g i ∈ T ∧ H (insert (g i) (P i.val))) : B.card ≤ r := by
  let X := fun i : ↥B => insert (g i) (P i.val)
  have sep : ∀ i j : ↥B, i ≠ j → Disjoint (X i) (X j) :=
    fun i j ne => joined ap out (fun h => ne (Subtype.ext h)) (mt (@inj i j) ne)
      (hi i).1 (hi j).1
  have xi : Function.Injective X := by
    intro i j eq
    by_contra ne
    have hj : g i ∈ X j := eq ▸ mem_insert_self .. 
    exact disjoint_left.mp (sep i j ne) (mem_insert_self ..) hj
  rw [← card_attach,← card_image_of_injective _ xi]
  refine bound _ ?_ ?_
  · intro R hR
    obtain ⟨i,_,rfl⟩ := mem_image.mp hR
    have no := disjoint_right.mp (out i.val) (hi i).1
    exact ⟨by unfold X; rw [card_insert_of_notMem no,cp],(hi i).2⟩
  · intro R hR S hS ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hR
    obtain ⟨j,_,rfl⟩ := mem_image.mp hS
    exact sep i j (fun e => ne (congrArg X e))

end Threshold3369

theorem balanced_triple_threshold_pool {α ι : Type} [DecidableEq α] [DecidableEq ι]
    [Fintype α] [Fintype ι] (V : Finset α) (r s : ℕ)
    (size : V.card = 3 * Fintype.card ι + s) (lt : r < Fintype.card ι)
    (v : ι → Finset α → ℝ) (t : ι → ℝ)
    (bound : ∀ M : Finset (Finset α),
      (∀ e ∈ M, e.card = 3 ∧ e ⊆ V ∧ ∃ i, t i < v i e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ r)
    (loss : ∀ i, ∀ p ⊆ V, p.card = 2 → ∀ L ⊆ V \ p,
      (∀ x ∈ L, v i (insert x p) < t i) → L.card ≤ s ∧ L.card + r ≤ s+1) :
    ∃ C : ι → Finset α, (∀ i, (C i).card = 3 ∧ C i ⊆ V ∧ t i ≤ v i (C i)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∃ j, ∀ i, v i (C j) ≤ t i) ∧
      ∀ j, ∀ x ∈ V, ∀ y ∈ V, (∀ i, x ∉ C i) → (∀ i, y ∉ C i) →
        (∀ W ⊆ insert x (C j), W.card = 3 → ∃ i, t i < v i W) →
        (∀ W ⊆ insert y (C j), W.card = 3 → ∃ i, t i < v i W) → x = y := by
  classical
  let H := fun e : Finset α => e ⊆ V ∧ ∃ i, t i < v i e
  obtain ⟨Z,zv,cz,P,p,sep⟩ := Threshold3369.produce size lt (H := H) (fun _ h => h.1) bound
  let T := V \ univ.biUnion P
  have pt : ∀ i, Disjoint (P i) T := by
    intro i
    exact disjoint_left.mpr (fun x hx h => (mem_sdiff.mp h).2
      (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
  have cp : ∀ i, (P i).card = 2 := fun i => (p i).1
  have zt : Z ⊆ T := by
    intro z hz
    refine mem_sdiff.mpr ⟨zv hz,?_⟩
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (p i).2.2.1 hi hz
  have ct : T.card = Fintype.card ι + s := by
    have sub : univ.biUnion P ⊆ V := biUnion_subset.mpr fun i _ => (p i).2.1
    unfold T
    rw [card_sdiff_of_subset sub, card_biUnion (fun i _ j _ => sep i j), size]
    simp only [cp,sum_const,card_univ,smul_eq_mul]
    omega
  let D := fun i => T.filter fun x => H (insert x (P i))
  let L := fun i => T.filter fun x => v i (insert x (P i)) < t i
  have few : ∀ i, (D i ∩ Z).card ≤ 1 := by
    intro i
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨c,d⟩ := mem_inter.mp hy
    exact (p i).2.2.2 x b y d (mem_filter.mp a).2 (mem_filter.mp c).2
  have low : ∀ i, (L i).card ≤ s ∧ (L i).card+r ≤ s+1 := by
    intro i
    apply loss i (P i) (p i).2.1 (cp i) (L i)
    · intro x hx
      have h := (mem_filter.mp hx).1
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,disjoint_right.mp (pt i) h⟩
    · exact fun _ hx => (mem_filter.mp hx).2
  obtain ⟨f,inj,ok,guard⟩ := balanced_pair_tail_matching r s lt T Z ct zt cz D L
    (fun _ => filter_subset ..) few low (fun B g hi h =>
      Threshold3369.keepRank cp sep pt (H := H) bound B g hi (fun i => mem_filter.mp (h i)))
  let C := fun i => insert (f i) (P i)
  have ft i := (mem_sdiff.mp (ok i)).1
  have cv i : C i ⊆ V := insert_subset (mem_sdiff.mp (ft i)).1 (p i).2.1
  have cc i : (C i).card = 3 := by
    unfold C
    rw [card_insert_of_notMem (disjoint_right.mp (pt i) (ft i)),cp]
  have ap : ∀ i j, i ≠ j → Disjoint (C i) (C j) := fun i j h =>
    Threshold3369.joined sep pt h (mt (@inj i j) h) (ft i) (ft j)
  refine ⟨C,fun i => ⟨cc i,cv i,le_of_not_gt (fun h => (mem_sdiff.mp (ok i)).2
    (mem_filter.mpr ⟨ft i,h⟩))⟩,ap,?_,?_⟩
  · by_contra! all
    have big : Function.Injective C := by
      intro i j eq
      by_contra ne
      have h : f i ∈ C j := eq ▸ mem_insert_self ..
      exact disjoint_left.mp (ap i j ne) (mem_insert_self ..) h
    have lim := bound (univ.image C) (by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact ⟨cc i,cv i,all i⟩) (by
      intro e he g hg ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      obtain ⟨j,_,rfl⟩ := mem_image.mp hg
      exact ap i j (fun h => ne (congrArg C h)))
    rw [card_image_of_injective _ big,card_univ] at lim
    omega
  · intro j x hx y hy fx fy ax ay
    have claim (z) (hz : z ∈ V) (free : ∀ i, z ∉ C i)
        (attack : ∀ W ⊆ insert z (C j), W.card = 3 → ∃ i, t i < v i W) :
        z ∈ D j ∧ ∀ i, f i ≠ z := by
      have fr : z ∈ T := by
        refine mem_sdiff.mpr ⟨hz,?_⟩
        intro h
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        exact free i (mem_insert_of_mem hi)
      have c : (insert z (P j)).card = 3 := by
        rw [card_insert_of_notMem (disjoint_right.mp (pt j) fr),cp]
      have sub : insert z (P j) ⊆ insert z (C j) :=
        insert_subset_insert z (subset_insert ..)
      exact ⟨mem_filter.mpr ⟨fr,insert_subset hz (p j).2.1,attack _ sub c⟩,
        fun i h => free i (mem_insert.mpr (.inl h.symm))⟩
    have dx := claim x hx fx ax
    have dy := claim y hy fy ay
    exact guard j (mem_filter.mpr ⟨ft j,cv j,ax _ (subset_insert ..) (cc j)⟩) x dx.1 y dy.1 dx.2 dy.2
