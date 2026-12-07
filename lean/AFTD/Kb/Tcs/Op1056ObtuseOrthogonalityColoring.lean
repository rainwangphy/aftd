import AFTD.Prelude

/-!
# op1056_obtuse_orthogonality_coloring

Topic: combinatorics   Node: 1a8557694584

Provenance: helper lemma. OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

For a finite indexed family of nonzero vectors in a real inner product space, suppose that the inner product of any two differently indexed vectors is nonpositive. There is an injectively indexed linearly independent subfamily and a coloring by the indices of this subfamily. Distinct indices with the same color have strictly negative inner product. Each color is used at most twice.
-/

namespace WCPObtuse
private theorem nonpos_coords {B E : Type*} [Fintype B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : B → E) (hb : LinearIndependent ℝ b) (ho : ∀ i j, i≠j → inner ℝ (b i) (b j) ≤ 0)
    (z : E) (hz : ∀ i, inner ℝ (b i) z ≤ 0) (w : B → ℝ) (hw : ∑ i,w i • b i = z) :
    ∀ i,w i ≤ 0 := by
  classical
  let p (i : B) := max (w i) 0
  let n (i : B) := max (-w i) 0
  let P := ∑ i,p i • b i
  let N := ∑ i,n i • b i
  have he : P = z+N := by
    rw [←hw, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [←add_smul]
    congr 1
    dsimp [p,n]; rcases le_total 0 (w i) with h|h <;> first | rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring | rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  have hPz : inner ℝ P z ≤ 0 := by
    dsimp [P]; rw [sum_inner]
    exact Finset.sum_nonpos fun i _ => by rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (hz i)
  have hPN : inner ℝ P N ≤ 0 := by
    dsimp [P,N]; rw [sum_inner]; apply Finset.sum_nonpos; intro i _
    rw [real_inner_smul_left,inner_sum]
    by_cases h : 0<w i
    · apply mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
      apply Finset.sum_nonpos; intro j _
      rw [real_inner_smul_right]
      by_cases hj : i=j
      · subst j; simp [n,max_eq_right (show -w i ≤ 0 by linarith)]
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (ho i j hj)
    · simp [p,max_eq_right (le_of_not_gt h)]
  have hz0 : P=0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hh : inner ℝ P P=inner ℝ P z+inner ℝ P N := by nth_rw 2 [he]; rw [inner_add_right]
    linarith [real_inner_self_nonneg (x:=P)]
  intro i
  have hh := Fintype.linearIndependent_iff.mp hb p hz0 i
  exact (le_max_left (w i) 0).trans (le_of_eq hh)
end WCPObtuse

theorem op1056_obtuse_orthogonality_coloring.{u,v} {T : Type u} [Fintype T] {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : T → E)
    (hn : ∀ x,0 < inner ℝ (v x) (v x)) (ho : ∀ x y,x≠y → inner ℝ (v x) (v y)≤0) :
    ∃ (B : Type u) (_ : Fintype B) (g : B → T), Function.Injective g ∧
      LinearIndependent ℝ (v ∘ g) ∧ ∃ f : T → B,
        (∀ x y,x≠y → f x=f y → inner ℝ (v x) (v y)<0) ∧
        (∀ b, letI := Classical.decEq B; ((Finset.univ : Finset T).filter (fun x => f x=b)).card ≤ 2) := by
  classical
  obtain ⟨B,g,hg,hspan,hb⟩ := exists_linearIndependent' ℝ v
  letI : Finite B := Finite.of_injective g hg
  letI : Fintype B := Fintype.ofFinite B
  let b := v ∘ g
  have hrepr (x : T) : ∃ w : B → ℝ, ∑ i,w i • b i=v x := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    change v x ∈ Submodule.span ℝ (Set.range (v ∘ g))
    rw [hspan]; exact Submodule.subset_span (Set.mem_range_self x)
  choose w hw using hrepr
  have hcross (x : T) (hx : x ∉ Set.range g) (i : B) : inner ℝ (b i) (v x)≤0 :=
    ho _ _ (fun e => hx ⟨i,e⟩)
  have hneg (x : T) (hx : x ∉ Set.range g) : ∀ i,w x i ≤ 0 :=
    WCPObtuse.nonpos_coords b hb (fun i j h => ho _ _ (hg.ne h)) (v x) (hcross x hx) (w x) (hw x)
  have hex (x : T) (hx : x ∉ Set.range g) : ∃ i,w x i<0 ∧ inner ℝ (b i) (v x)<0 := by
    have he : inner ℝ (v x) (v x)=∑ i,w x i*inner ℝ (b i) (v x) := by
      nth_rw 1 [←hw x]; rw [sum_inner]; simp [real_inner_smul_left]
    have hpos := hn x
    by_contra! none
    have ub : (∑ i,w x i*inner ℝ (b i) (v x))≤0 := Finset.sum_nonpos fun i _ => by
      rcases (hneg x hx i).lt_or_eq with hi|hi
      · exact mul_nonpos_of_nonpos_of_nonneg hi.le (none i hi)
      · simp [hi]
    linarith
  choose special hs using hex
  let f (x : T) := if h : x∈Set.range g then h.choose else special x h
  have fon (i : B) : f (g i)=i := by
    dsimp [f]; rw [dif_pos (Set.mem_range_self i)]
    exact hg (Exists.choose_spec (Set.mem_range_self i))
  have foff (x : T) (hx : x∉Set.range g) : w x (f x)<0 ∧ inner ℝ (b (f x)) (v x)<0 := by
    change w x (if h : x∈Set.range g then h.choose else special x h)<0 ∧ _
    simp only [f,dif_neg hx]; exact hs x hx
  have hinj (x y : T) (hx : x∉Set.range g) (hy : y∉Set.range g) (he : f x=f y) : x=y := by
    by_contra ne
    let z (i : B) := w y i*inner ℝ (b i) (v x)
    have hz (i : B) : 0≤z i := mul_nonneg_of_nonpos_of_nonpos (hneg y hy i) (hcross x hx i)
    have hl : 0<z (f x) := by
      apply mul_pos_of_neg_of_neg
      · rw [he]; exact (foff y hy).1
      · exact (foff x hx).2
    have hu : (∑ i,z i)≤0 := by
      have hh := ho y x (Ne.symm ne)
      nth_rw 1 [←hw y] at hh
      simpa only [z,sum_inner,real_inner_smul_left] using hh
    exact (not_lt_of_ge hu) (hl.trans_le (Finset.single_le_sum (fun i _ => hz i) (Finset.mem_univ _)))
  refine ⟨B,inferInstance,g,hg,hb,f,?_,?_⟩
  · intro x y ne he
    by_cases hx : x∈Set.range g <;> by_cases hy : y∈Set.range g
    · obtain ⟨i,rfl⟩ := hx; obtain ⟨j,rfl⟩ := hy
      rw [fon,fon] at he; exact (ne (congrArg g he)).elim
    · obtain ⟨i,rfl⟩ := hx; rw [fon] at he
      simpa [←he,b] using (foff y hy).2
    · obtain ⟨j,rfl⟩ := hy; rw [fon] at he
      rw [real_inner_comm]; simpa [he,b] using (foff x hx).2
    · exact (ne (hinj x y hx hy he)).elim
  · intro i
    let S := Finset.univ.filter (fun x => f x=i)
    have uniqueOff : (S.erase (g i)).card≤1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have get (x : T) (hx : x∈S.erase (g i)) : x∉Set.range g ∧ f x=i := by
        obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hx
        have hfi := (Finset.mem_filter.mp hm).2
        refine ⟨?_,hfi⟩
        rintro ⟨j,rfl⟩
        rw [fon] at hfi; exact hn (congrArg g hfi)
      exact hinj x y (get x hx).1 (get y hy).1 ((get x hx).2.trans (get y hy).2.symm)
    have hi : g i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fon _⟩
    change S.card≤2; rw [Finset.card_erase_of_mem hi] at uniqueOff; omega
