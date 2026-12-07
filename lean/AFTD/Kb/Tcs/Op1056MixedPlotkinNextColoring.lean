import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056ObtuseOrthogonalityColoring

/-!
# op1056_mixed_plotkin_next_coloring

Topic: combinatorics   Node: 359b4d25f3dc

Provenance: original. Related work: OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

In a mixed Hamming product of n alphabets a i ≥ 2, let C be any finite code of minimum Hamming distance at least r+1. If r+1 is at least the sum over coordinates of 1−1/(a i), there is a map from the full word space to 1+sum(a i−1) colors. On C it distinguishes every pair at distance exactly r+1, and each color contains at most two codewords.
-/

namespace WCPPlotkin
private theorem digit_gram (a : ℕ) (ha : 0<a) (i j : Fin a) :
    (∑ t : Fin a,((if i=t then (1:ℝ) else 0)-(a:ℝ)⁻¹)*
      ((if j=t then (1:ℝ) else 0)-(a:ℝ)⁻¹)) =
      (if i=j then (1:ℝ) else 0)-(a:ℝ)⁻¹ := by
  classical
  have hp : (a:ℝ)≠0 := by positivity
  have e (t : Fin a) :
      ((if i=t then (1:ℝ) else 0)-(a:ℝ)⁻¹)*((if j=t then (1:ℝ) else 0)-(a:ℝ)⁻¹) =
        (if i=t then (if j=i then 1 else 0) else 0)-
        (if i=t then (a:ℝ)⁻¹ else 0)-(if j=t then (a:ℝ)⁻¹ else 0)+(a:ℝ)⁻¹^2 := by
    split_ifs <;> first | subst_vars; contradiction | ring
  simp_rw [e]
  simp [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  field_simp
  by_cases h : i=j <;> simp [h,Ne.symm] <;> ring

private theorem compressed_independent {J : Type*} [Fintype J] (n : ℕ) (a : Fin n → ℕ)
    (ha : ∀ i,0<a i) (v : J → EuclideanSpace ℝ (Option (Σ i, Fin (a i))))
    (hv : LinearIndependent ℝ v) (hs : ∀ j i,∑ z : Fin (a i),v j (some ⟨i,z⟩)=0) :
    Fintype.card J ≤ 1+∑ i,(a i-1) := by
  classical
  let o (i : Fin n) : Fin (a i) := ⟨0,ha i⟩
  let K := Option (Σ i : Fin n, {z : Fin (a i) // z≠o i})
  let get : K → Option (Σ i, Fin (a i)) := Option.map (fun p => ⟨p.1,p.2.val⟩)
  let u (j : J) (k : K) : ℝ := v j (get k)
  have hi : LinearIndependent ℝ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro w h i
    apply Fintype.linearIndependent_iff.mp hv w _ i
    ext k
    have hk (c : K) : (∑ j,w j*v j (get c))=0 := by
      have hh := congrFun h c
      simpa [u,Finset.sum_apply] using hh
    have hc (k : Option (Σ i, Fin (a i))) :
        (∑ j,w j*v j k)=0 := by
      obtain _|⟨i,z⟩ := k
      · exact hk none
      by_cases hz : z=o i
      · subst z
        have all0 : (∑ z : Fin (a i),∑ j,w j*v j (some ⟨i,z⟩))=0 := by
          rw [Finset.sum_comm]; simp_rw [←Finset.mul_sum,hs,mul_zero,Finset.sum_const_zero]
        rwa [Finset.sum_eq_single (o i) (fun z _ h => hk (some ⟨i,⟨z,h⟩⟩)) (by simp)] at all0
      · exact hk (some ⟨i,⟨z,hz⟩⟩)
    simpa [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply] using hc k
  have bd := hi.fintype_card_le_finrank
  have card (i : Fin n) : Fintype.card {z : Fin (a i) // z≠o i}=a i-1 := by
    rw [Fintype.card_subtype_compl (· = o i),Fintype.card_subtype_eq,Fintype.card_fin]
  simpa [K,Fintype.card_sigma,card,add_comm] using bd
end WCPPlotkin

theorem op1056_mixed_plotkin_next_coloring (n r : ℕ) (a : Fin n → ℕ) (ha : ∀ i,2≤a i)
    (hmean : ∑ i,(1-(a i:ℝ)⁻¹) ≤ (r:ℝ)+1)
    (C : Finset (∀ i,Fin (a i))) (hsep : ∀ x∈C, ∀ y∈C, x≠y → r<hammingDist x y) :
    ∃ f : (∀ i,Fin (a i)) → Fin (1+∑ i,(a i-1)),
      (∀ x∈C,∀ y∈C,hammingDist x y=r+1 → f x≠f y) ∧
      (∀ j,(C.filter (fun x => f x=j)).card≤2) := by
  classical
  let E := EuclideanSpace ℝ (Option (Σ i,Fin (a i)))
  let s : ℝ := ∑ i,(1-(a i:ℝ)⁻¹)
  let d : ℝ := r+1
  let v (x : (∀ i,Fin (a i))) : E := WithLp.toLp 2 (fun k =>
    match k with
    | none => Real.sqrt (d-s)
    | some ⟨i,z⟩ => (if x i=z then (1:ℝ) else 0)-(a i:ℝ)⁻¹)
  have pos (i : Fin n) : 0<a i := by have := ha i; omega
  have gram (x y : ∀ i,Fin (a i)) : inner ℝ (v x) (v y)=d-(hammingDist x y:ℝ) := by
    rw [PiLp.inner_apply, Fintype.sum_option]
    simp only [RCLike.inner_apply,conj_trivial]
    change Real.sqrt (d-s)*Real.sqrt (d-s)+(∑ z : (Σ i,Fin (a i)),
      ((if y z.1=z.2 then (1:ℝ) else 0)-(a z.1:ℝ)⁻¹)*
      ((if x z.1=z.2 then (1:ℝ) else 0)-(a z.1:ℝ)⁻¹))=_
    rw [Real.mul_self_sqrt (sub_nonneg.mpr hmean),Fintype.sum_sigma]
    simp_rw [WCPPlotkin.digit_gram _ (pos _)]; try dsimp [s]
    have hd : (hammingDist x y:ℝ)=∑ i,if x i≠y i then (1:ℝ) else 0 := by
      simp only [hammingDist,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
    simp only [s,hd,Finset.sum_sub_distrib]
    have h (i : Fin n) : (if y i=x i then (1:ℝ) else 0)+(if x i≠y i then (1:ℝ) else 0)=1 := by
      by_cases e : x i=y i <;> simp [e,Ne.symm]
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
    rw [Finset.sum_add_distrib] at hh; linarith
  have center (x : ∀ i,Fin (a i)) (i : Fin n) : ∑ z : Fin (a i),v x (some ⟨i,z⟩)=0 := by
    change (∑ z : Fin (a i),((if x i=z then (1:ℝ) else 0)-(a i:ℝ)⁻¹))=0
    simp [Finset.sum_sub_distrib,show (a i:ℝ)≠0 by exact_mod_cast (pos i).ne']
  have hn (x : C) : 0 < inner ℝ (v x.val) (v x.val) := by rw [gram,hammingDist_self]; simp [d]; positivity
  have ho (x y : C) (h : x≠y) : inner ℝ (v x.val) (v y.val)≤0 := by
    rw [gram,sub_nonpos]; dsimp [d]
    exact_mod_cast hsep x x.property y y.property (fun e => h (Subtype.ext e))
  obtain ⟨B,FB,g,hg,hi,f,hcolor,hfiber⟩ := op1056_obtuse_orthogonality_coloring (fun x : C => v x.val) hn ho
  have hB := WCPPlotkin.compressed_independent n a pos _ hi (fun b i => center (g b).val i)
  let bmap (i : B) := Fin.castLE hB (Fintype.equivFin B i)
  have inj : Function.Injective bmap := by intro i j h; apply (Fintype.equivFin B).injective; apply Fin.ext; exact congrArg (fun z : Fin (1+∑ i,(a i-1)) => z.val) h
  let F (x : ∀ i,Fin (a i)) : Fin (1+∑ i,(a i-1)) := if hx : x∈C then bmap (f ⟨x,hx⟩) else ⟨0,by omega⟩
  refine ⟨F,?_,?_⟩
  · intro x hx y hy hd he
    have ne : x≠y := by rintro rfl; simp at hd
    have eq : f ⟨x,hx⟩=f ⟨y,hy⟩ := inj (by simpa [F,hx,hy] using he)
    have hh := hcolor ⟨x,hx⟩ ⟨y,hy⟩ (fun e => ne (congrArg Subtype.val e)) eq
    change inner ℝ (v x) (v y)<0 at hh
    rw [gram,hd,Nat.cast_add,Nat.cast_one] at hh; dsimp [d] at hh; linarith
  · intro j
    by_cases hj : ∃ b,bmap b=j
    · obtain ⟨b,rfl⟩ := hj
      let A := C.filter (fun x => F x=bmap b)
      let U := (Finset.univ : Finset C).filter (fun x => f x=b)
      have mem (x : A) : x.val∈C := (Finset.mem_filter.mp x.property).1
      let g' (x : A) : U := ⟨⟨x.val,mem x⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inj (by
        have hh := (Finset.mem_filter.mp x.property).2
        simpa [F,mem x] using hh)⟩⟩
      have H := Fintype.card_le_of_injective g' (by intro x y h; exact Subtype.ext (congrArg (fun u : U => u.val.val) h))
      rw [Fintype.card_coe,Fintype.card_coe] at H
      exact H.trans (hfiber b)
    · have he : C.filter (fun x => F x=j)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx; obtain ⟨hx,hj'⟩ := Finset.mem_filter.mp hx
        exact hj ⟨f ⟨x,hx⟩,by simpa [F,hx] using hj'⟩
      simp [he]
