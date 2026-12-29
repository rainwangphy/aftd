import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileFourContactOptimum
import AFTD.Kb.Tcs.IsGraphIndepRadius

/-!
# coloring_profile_projection_window

Topic: information   Node: 7f707e010985

Provenance: original. Related work: OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Reduce failure of the sorted grid bound to two distinct regimes. If the unit condition holds, the unit projection theorem and the zero-contact comparison force a failed cap. Otherwise take a violating unordered pair with the smallest gap. Moving either end inward gives the two strict contact inequalities. If the gap were wider than one step, the next grid point would satisfy the contact criterion.

Let F be a finite set of rows on Fin n with ColoringProjection.Budget z F E at z>0. Append three arbitrary rows R,S,T, and let r satisfy IsGraphIndepRadius for the covered graph of the resulting family. Write s,t,u for their respective cardinalities times z. Assume 2z≤s≤t≤u<1. Suppose that for all nonnegative integer multiples l,k of z with l≤k, l≤s and k≤min(t,u), we have E+l≤(1−s+l)((1−t+k)(1−u+k)−k+l). Assume r<z. Write f=(1−t)(1−u). Call the unit condition the existence of a real B satisfying E+l≤(1−s+l)(B+l) and B+k≤(1−t+k)(1−u+k) separately for all grid loads l≤s and k≤t. Then one of two cases occurs. In the first case s<f, the unit condition holds, and at least one of s+z<f and t+z<1−u holds. The second case has all of the following properties. We have f<s−z and the unit condition fails. There is a grid point j≥0 with j+z≤s, at which, writing x=1−s+j,y=1−t+j,w=1−u+j, we have 1−z<y+w<1, x+yw<1−z, 1<x+z+(y+z)(w+z), and (x+z)(yw+z)<E+j+z. Also there exist P,Q,V dominating the three singleton lengths of R,S,T with P+Q+V<1 and (1+P−Q−V)(1−s)+(1+Q−P−V)(1−t)+(1+V−P−Q)(1−u)−(3−P−Q−V)E < 1−P²−Q²−V²+2PQV.
-/

namespace ColoringCritical
open ColoringHigh Finset
noncomputable section

def UnitSlope (z E s t u : ℝ) : Prop :=
  ∃ B : ℝ, (∀ l : ℝ, grid z l → l ≤ s → E+l ≤ (1-s+l)*(B+l)) ∧
    ∀ k : ℝ, grid z k → k ≤ t → B+k ≤ (1-t+k)*(1-u+k)
end
end ColoringCritical
namespace ColoringCritical
open ColoringHigh Finset
noncomputable section
variable {z E s t u c A L l k : ℝ}

private lemma finiteGrid (zp : 0 < z) (gs : grid z s) :
    ∃ G : Finset ℝ, ∀ h : ℝ, h ∈ G ↔ grid z h ∧ h ≤ s := by
  classical
  obtain ⟨n,rfl⟩ := gs
  refine ⟨(range (n+1)).image (fun i : ℕ => (i:ℝ)*z), ?_⟩
  intro h
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hn : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact ⟨⟨i,rfl⟩,mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ n by exact_mod_cast hn) zp.le⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩
    have hn : (i:ℝ) ≤ n := (mul_le_mul_iff_left₀ zp).mp hi
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hn)),rfl⟩

private lemma smaller (zp : 0 < z) (gl : grid z l) (gk : grid z k) (kl : k < l) :
    k+z ≤ l ∧ grid z (l-z) := by
  obtain ⟨m,rfl⟩ := gl
  obtain ⟨n,rfl⟩ := gk
  have mn : (n:ℝ) < m := (mul_lt_mul_iff_left₀ zp).mp kl
  have h : n < m := by exact_mod_cast mn
  have h' : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m from h)
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h' zp.le]
  · refine ⟨m-1,?_⟩
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    ring

-- A minimum gap among pairs that violate the chain inequality without
-- the order constraint. Either inward move has a smaller gap.
private lemma nearest {G H : Finset ℝ}
    (bad : ∃ a ∈ G, ∃ b ∈ H, chain s t u a b < E) :
    ∃ a ∈ G, ∃ b ∈ H, chain s t u a b < E ∧
      ∀ i ∈ G, ∀ j ∈ H, i-j < a-b → E ≤ chain s t u i j := by
  classical
  let W := (G ×ˢ H).filter (fun p => chain s t u p.1 p.2 < E)
  have wn : W.Nonempty := by
    obtain ⟨a,ha,b,hb,h⟩ := bad
    exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h⟩⟩
  obtain ⟨p,hp,lo⟩ := Finset.exists_min_image W (fun r => r.1-r.2) wn
  obtain ⟨h,lt⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp h
  refine ⟨p.1,ha,p.2,hb,lt,?_⟩
  intro i hi j hj gap
  by_contra! fail
  exact gap.not_ge (lo (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,fail⟩))

private lemma inward (zp : 0 < z) (st : s ≤ t) (tu : t ≤ u)
    (gs : grid z s) (gt : grid z t) (test : tests z E s t u)
    (no : ¬UnitSlope z E s t u) :
    ∃ l k : ℝ, grid z l ∧ grid z k ∧ k+z ≤ l ∧ l ≤ s ∧
      chain s t u l k < E ∧ E ≤ chain s t u (l-z) k ∧ E ≤ chain s t u l (k+z) := by
  classical
  obtain ⟨G,gm⟩ := finiteGrid zp gs
  obtain ⟨H,hm⟩ := finiteGrid zp gt
  have bad : ∃ a ∈ G, ∃ b ∈ H, chain s t u a b < E := by
    by_contra! good
    apply no
    obtain ⟨j,hj,least⟩ := Finset.exists_min_image H
      (fun k => (1-t+k)*(1-u+k)-k) ⟨t,(hm t).mpr ⟨gt,le_rfl⟩⟩
    refine ⟨(1-t+j)*(1-u+j)-j,?_,?_⟩
    · intro l gl ls
      have h := good l ((gm l).mpr ⟨gl,ls⟩) j hj
      unfold chain at h
      exact (le_sub_iff_add_le.mp h)
    · intro k gk kt
      exact le_sub_iff_add_le.mp (least k ((hm k).mpr ⟨gk,kt⟩))
  obtain ⟨l,hl,k,hk,fail,ok⟩ := nearest bad
  obtain ⟨gl,ls⟩ := (gm l).mp hl
  obtain ⟨gk,kt⟩ := (hm k).mp hk
  have kl : k < l := by
    by_contra! lk
    exact fail.not_ge (test l k gl gk lk ls kt (kt.trans tu))
  obtain ⟨gap,prev⟩ := smaller zp gl gk kl
  refine ⟨l,k,gl,gk,gap,ls,fail,?_,?_⟩
  · exact ok (l-z) ((gm _).mpr ⟨prev,(sub_le_self _ zp.le).trans ls⟩)
      k hk (by linarith only [zp])
  · have more : grid z (k+z) := gk.add (show grid z z from ⟨1,by simp⟩)
    exact ok l hl (k+z) ((hm _).mpr ⟨more,(gap.trans ls).trans st⟩)
      (by linarith only [zp])

-- Taking the two first differences at the nearest violating pair yields
-- strict slack on each side of the contact inequalities.
private lemma strict_bounds (zp : 0 < z) (sl : s < 1) (ln : 0 ≤ l)
    (fail : chain s t u l k < E)
    (prev : E ≤ chain s t u (l-z) k) (later : E ≤ chain s t u l (k+z)) :
    1-s+k+(1-t+k)*(1-u+k) < 1-z-2*(l-k-z) ∧
    1-z < (1-t+k)+(1-u+k) := by
  have sub₁ : chain s t u l k - chain s t u (l-z) k =
      z*((1-t+k)*(1-u+k)-k+2*l-s-z) := by
    unfold chain
    ring
  have sub₂ : chain s t u l (k+z) - chain s t u l k =
      ((1-s+l)*z)*((1-t+k)+(1-u+k)-1+z) := by
    unfold chain
    ring
  constructor
  · have h : (1-t+k)*(1-u+k)-k+2*l-s-z < 0 := by
      apply (mul_lt_mul_iff_right₀ zp).mp
      rw [mul_zero,← sub₁]
      exact sub_neg.mpr (fail.trans_le prev)
    linarith only [h]
  · have p := mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr sl) ln) zp
    have h : 0 < (1-t+k)+(1-u+k)-1+z := by
      apply (mul_lt_mul_iff_right₀ p).mp
      rw [mul_zero,← sub₂]
      exact sub_pos.mpr (fail.trans_le later)
    linarith only [h]

-- A local slope also gives the short-grid lower bound for the deficit
-- of the common-load test at k. No global change of the given line is needed.
private lemma contactSlope {x y w B : ℝ}
    (zp : 0 < z) (xp : 0 < x) (below : x+y*w < 1-z) (above : 1-z < y+w)
    (base : B ≤ x*(y*w)) (later : B+z ≤ (x+z)*((y+z)*(w+z))) :
    ∃ β : ℝ, 0 < β ∧ x+y*w ≤ 1-z-β*(x+z) ∧ 1-z+β ≤ y+w ∧
      B+z ≤ (x+z)*(y*w+(1+β)*z) := by
  by_cases h : x+y*w ≤ 1-z-(y+w-1+z)*(x+z)
  · refine ⟨y+w-1+z,by linarith only [above],h,by linarith,?_⟩
    linarith only [later]
  · have p := add_pos xp zp
    let β := (1-z-(x+y*w))/(x+z)
    have pos : 0 < β := div_pos (sub_pos.mpr below) p
    have eq : β*(x+z) = 1-z-(x+y*w) := div_mul_cancel₀ _ p.ne'
    refine ⟨β,pos,by linarith only [eq],?_,?_⟩
    · have ub : β ≤ y+w-1+z := by
        apply (mul_le_mul_iff_left₀ p).mp
        linarith only [eq,h]
      linarith only [ub]
    · linarith only [base,congrArg (fun d : ℝ => d*z) eq]

lemma dichotomy (zp : 0 < z) (st : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (gs : grid z s) (gt : grid z t) (test : tests z E s t u) :
    UnitSlope z E s t u ∨
    ∃ j β : ℝ, grid z j ∧ j+z ≤ s ∧ 0 < β ∧
      1-s+j+(1-t+j)*(1-u+j) ≤ 1-z-β*(1-s+j+z) ∧
      1-z+β ≤ (1-t+j)+(1-u+j) ∧
      E+j+z ≤ (1-s+j+z)*((1-t+j)*(1-u+j)+(1+β)*z) := by
  by_cases ok : UnitSlope z E s t u
  · exact Or.inl ok
  right
  obtain ⟨l,k,gl,gk,gap,ls,fail,prev,later⟩ := inward zp st tu gs gt test ok
  have sl := st.trans_lt (tu.trans_lt ul)
  obtain ⟨low,high⟩ := strict_bounds zp sl (gl.nonneg zp) fail prev later
  have ks := gap.trans ls
  have ks' : k ≤ s := by linarith only [ks,zp]
  have h₀ := test k k gk gk le_rfl ks' (ks'.trans st) ((ks'.trans st).trans tu)
  have gz : grid z (k+z) := gk.add (show grid z z from ⟨1,by simp⟩)
  have h₁ := test _ _ gz gz le_rfl ks (ks.trans st) ((ks.trans st).trans tu)
  simp only [chain,sub_add_cancel] at h₀ h₁
  have xp := add_pos_of_pos_of_nonneg (sub_pos.mpr sl) (gk.nonneg zp)
  obtain ⟨β,bp,below,above,extra⟩ :=
    contactSlope (B := E+k) (y := 1-t+k) (w := 1-u+k) zp xp
      (by linarith only [low,gap]) high
      (by linarith only [h₀]) (by linarith only [h₁])
  exact ⟨k,β,gk,ks,bp,below,above,extra⟩

-- If neither neighbouring grid point gives the contact test, the
-- nearest violating pair must consist of consecutive grid lengths.
lemma singleton_gap (zp : 0 < z) (st : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (gs : grid z s) (gt : grid z t) (test : tests z E s t u)
    (no : ¬UnitSlope z E s t u)
    (miss : ∀ j : ℝ, grid z j → j ≤ s → 1 ≤ (1-t+j)+(1-u+j) →
      1-s+j+(1-t+j)*(1-u+j) ≤ 1 → False) :
    ∃ j : ℝ, grid z j ∧ j+z ≤ s ∧
      1-z < (1-t+j)+(1-u+j) ∧ (1-t+j)+(1-u+j) < 1 ∧
      1-s+j+(1-t+j)*(1-u+j) < 1-z ∧
      1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)) ∧
      chain s t u (j+z) j < E := by
  obtain ⟨l,k,gl,gk,gap,ls,fail,prev,later⟩ := inward zp st tu gs gt test no
  have sl := st.trans_lt (tu.trans_lt ul)
  obtain ⟨low,high⟩ := strict_bounds zp sl (gl.nonneg zp) fail prev later
  have ks := gap.trans ls
  have gz := gk.add (show grid z z from ⟨1,by simp⟩)
  have h₁ : (1-t+k)+(1-u+k) < 1 :=
    lt_of_not_ge fun h => miss k gk (by linarith only [zp,ks]) h
      (by linarith only [zp,low,gap])
  have h₂ : 1 < 1-s+(k+z)+(1-t+(k+z))*(1-u+(k+z)) :=
    lt_of_not_ge fun h => miss _ gz ks (by linarith only [zp,high]) h
  have eq : k+z = l := by
    by_contra ne
    have wide := (smaller zp gl gz (lt_of_le_of_ne gap ne)).1
    have zl : z < 1 := by linarith only [gk.nonneg zp,ks,sl]
    linarith only [wide,low,h₂,mul_lt_mul_of_pos_left h₁ zp,
      mul_lt_mul_of_pos_left zl zp]
  exact ⟨k,gk,ks,high,h₁,by linarith only [low,gap],h₂,by rwa [eq]⟩

lemma affine_tests (zp : 0 < z) (sl : s < 1) (tl : t < 1) (one : 1 ≤ c)
    (small : ∀ i : ℝ, grid z i → i ≤ s → E+i ≤ (1-s+i)*(A+c*i))
    (large : ∀ j : ℝ, grid z j → j ≤ t → A+c*j ≤ (1-t+j)*(L+j))
    (target : L ≤ 1-u) : tests z E s t u := by
  intro i j gi gj ij is' jt _
  have p := add_nonneg (sub_nonneg.mpr sl.le) (gi.nonneg zp)
  have q := add_nonneg (sub_nonneg.mpr tl.le) (gj.nonneg zp)
  have line : A+c*i ≤ (1-t+j)*(1-u+j)-j+i := by
    linarith only [large j gj jt,mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr ij),
      mul_le_mul_of_nonneg_left target q]
  unfold chain
  exact le_sub_iff_add_le.mpr ((small i gi is').trans (mul_le_mul_of_nonneg_left line p))

lemma grid_index {m : ℕ} {P : ℝ → Prop} (zp : 0 < z)
    (f : ∀ i : ℕ, i ≤ m → P ((i:ℝ)*z)) :
    ∀ l : ℝ, grid z l → l ≤ (m:ℝ)*z → P l := by
  intro l gl lm
  obtain ⟨i,rfl⟩ := gl
  have im := (mul_le_mul_iff_left₀ zp).mp lm
  exact f i (by exact_mod_cast im)

lemma nat_tests {m n : ℕ} (zp : 0 < z) (sl : (m:ℝ)*z < 1) (tl : (n:ℝ)*z < 1)
    (one : 1 ≤ c)
    (small : ∀ j : ℕ, j ≤ m → E+(j:ℝ)*z ≤ (1-(m:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z)))
    (large : ∀ j : ℕ, j ≤ n → A+c*((j:ℝ)*z) ≤ (1-(n:ℝ)*z+(j:ℝ)*z)*(L+(j:ℝ)*z))
    (target : L ≤ 1-u) : tests z E ((m:ℝ)*z) ((n:ℝ)*z) u := by
  exact affine_tests (A := A) zp sl tl one
    (grid_index (P := fun l => E+l ≤ (1-(m:ℝ)*z+l)*(A+c*l)) zp small)
    (grid_index (P := fun k => A+c*k ≤ (1-(n:ℝ)*z+k)*(L+k)) zp large)
    target

lemma nat_unit {m n : ℕ} (zp : 0 < z)
    (h : UnitSlope z E ((m:ℝ)*z) ((n:ℝ)*z) u) :
    ∃ B : ℝ, (∀ j : ℕ, j ≤ m → E+(j:ℝ)*z ≤ (1-(m:ℝ)*z+(j:ℝ)*z)*(B+(j:ℝ)*z)) ∧
      ∀ j : ℕ, j ≤ n → B+(j:ℝ)*z ≤ (1-(n:ℝ)*z+(j:ℝ)*z)*(1-u+(j:ℝ)*z) := by
  obtain ⟨B,h₁,h₂⟩ := h
  refine ⟨B,?_,?_⟩
  · intro j jm
    exact h₁ _ ⟨j,rfl⟩ (mul_le_mul_of_nonneg_right (by exact_mod_cast jm) zp.le)
  · intro j jn
    exact h₂ _ ⟨j,rfl⟩ (mul_le_mul_of_nonneg_right (by exact_mod_cast jn) zp.le)

open ColoringProjection in
lemma adjacent_gap {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) (lt : r < z) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → tests z E s t u →
    ¬UnitSlope z E s t u →
    ∃ j : ℝ, grid z j ∧ j+z ≤ s ∧
      1-z < (1-t+j)+(1-u+j) ∧ (1-t+j)+(1-u+j) < 1 ∧
      1-s+j+(1-t+j)*(1-u+j) < 1-z ∧
      1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)) ∧
      chain s t u (j+z) j < E := by
  intro s t u sz st tu ul test no
  apply singleton_gap zp st tu ul ⟨R.card,rfl⟩ ⟨S.card,rfl⟩ test no
  intro j gj js above below
  exact lt.not_ge (coloring_profile_projection_contact hr zp bd gj
    sz st tu ul js above below test)


open ColoringProjection in
lemma capped {n : ℕ} {F : Finset (Finset (Fin n))} {R S T : Finset (Fin n)} {r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → UnitSlope z E s t u →
    (1-t)*(1-u) ≤ s+z → 1-u ≤ t+z → z ≤ r := by
  intro s t u sz st tu ul h cap cap'
  have tl := tu.trans_lt ul
  have sl := st.trans_lt tl
  have zl : z < 1 := by linarith only [sz,sl]
  obtain ⟨B,l,k⟩ := nat_unit zp h
  have ub := k 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,zero_mul,add_zero] at ub
  change B ≤ (1-t)*(1-u) at ub
  have bound : B ≤ 1-s := by
    linarith only [st,ub,mul_nonneg (sub_nonneg.mpr tl.le)
      (show 0 ≤ u by linarith only [tu,st,sz,zp])]
  have first : Allows z E B R.card := by
    refine ⟨sl,?_,ub.trans cap,?_⟩
    · change s+B ≤ 1
      linarith only [bound]
    intro i hi
    linarith only [l i hi]
  have second : Allows z B (1-u) S.card := by
    refine ⟨tl,?_,cap',?_⟩
    · change t+(1-u) ≤ 1
      linarith only [tu]
    intro i hi
    linarith only [k i hi]
  exact coloring_profile_projection_lower hr zp zl (Budget.add (Budget.add bd first) second) le_rfl

end
end ColoringCritical

open ColoringHigh ColoringCritical ColoringProjection ColoringDiff Finset in
set_option maxHeartbeats 900000 in
theorem coloring_profile_projection_window {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) (small : r < z) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → tests z E s t u →
    (s < (1-t)*(1-u) ∧ UnitSlope z E s t u ∧
        (s+z < (1-t)*(1-u) ∨ t+z < 1-u)) ∨
    ((1-t)*(1-u) < s-z ∧ ¬ UnitSlope z E s t u ∧
     (∃ j : ℝ, grid z j ∧ j+z ≤ s ∧
       1-z < (1-t+j)+(1-u+j) ∧ (1-t+j)+(1-u+j) < 1 ∧
       1-s+j+(1-t+j)*(1-u+j) < 1-z ∧
       1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)) ∧
       chain s t u (j+z) j < E) ∧
     ∃ P Q V : ℝ,
       ((solo R S T).card:ℝ)*z ≤ P ∧ ((solo S R T).card:ℝ)*z ≤ Q ∧
       ((solo T R S).card:ℝ)*z ≤ V ∧ P+Q+V < 1 ∧
       (1+P-Q-V)*(1-s)+(1+Q-P-V)*(1-t)+(1+V-P-Q)*(1-u)-(3-P-Q-V)*E <
         1-P^2-Q^2-V^2+2*P*Q*V) := by
  intro s t u sz st tu ul test
  by_cases h : UnitSlope z E s t u
  · left
    have absent : s+z < (1-t)*(1-u) ∨ t+z < 1-u := by
      by_contra! ok
      exact small.not_ge (capped hr zp bd sz st tu ul h ok.1 ok.2)
    refine ⟨?_,h,absent⟩
    by_contra! hi
    rcases absent with a|b
    · linarith only [a,hi,zp]
    have zero : grid z 0 := ⟨0,by simp⟩
    have below : 1-s+0+(1-t+0)*(1-u+0) ≤ 1 := by linarith only [hi]
    exact small.not_ge (coloring_profile_projection_contact hr zp bd zero sz st tu ul
      (by change 0 ≤ s; linarith only [zp,sz])
      (by change 1 ≤ (1-t+0)+(1-u+0); linarith only [b,zp]) below test)
  right
  have gap := adjacent_gap hr zp bd small sz st tu ul test h
  have f : (1-t)*(1-u) < s-z := by
    obtain ⟨j,gj,_,_,_,low,_⟩ := gap
    have jn := gj.nonneg zp
    have tn := sub_nonneg.mpr (tu.trans_lt ul).le
    have un := sub_nonneg.mpr ul.le
    change 1-s+j+(1-t+j)*(1-u+j) < 1-z at low
    linarith only [low,jn,mul_nonneg tn jn,mul_nonneg un jn,sq_nonneg j]
  exact ⟨f,h,gap,coloring_profile_projection_deficit hr zp bd small sz st tu ul
    (f.le.trans (sub_le_self s zp.le)) test⟩
