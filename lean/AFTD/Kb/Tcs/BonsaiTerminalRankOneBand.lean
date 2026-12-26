import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# bonsai_terminal_rank_one_band

Topic: combinatorics   Node: f183183e0526

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Strengthening the total-degree bound for terminal quotients with vanishing two by two minors.

For two induced forests of equal size m with at most L leaves each, suppose the difference of their unweighted sample forms is (Y−X)W. If the coefficient matrix of W has rank at most one, every nonzero term has total degree d satisfying m−L ≤ d ≤ m−2.
-/

namespace BonsaiIdeals
open Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)}
variable {m r d i j L : ℕ} {F W : S}

/-- Evaluate the coefficient of the lowest possible total degree at z = -1. -/
def low (m r : ℕ) (F : S) : ℤ := ((stretch F).coeff (m-r)).eval (-1)

structure Profile (m r : ℕ) (F : S) : Prop where
  pos : 0 < r
  bound : r ≤ m
  value : low m r F = 0 ∨ low m r F = (-1)^m
  path : r = 1 → 2 * low m r F + 1 = (-1)^m

lemma first_product {f g : S} (lf : ∀ a < i, f.coeff a = 0)
    (lg : ∀ b < j, g.coeff b = 0) :
    (f*g).coeff (i+j) = f.coeff i * g.coeff j := by
  rw [coeff_mul,sum_eq_single_of_mem (i,j) (mem_antidiagonal.mpr rfl)]
  rintro ⟨a,b⟩ h ne
  have s : a+b=i+j := mem_antidiagonal.mp h
  change f.coeff a * g.coeff b = 0
  by_cases e : a < i
  · rw [lf a e,zero_mul]
  have : b < j := by
    by_contra! h
    exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rw [lg b this,mul_zero]

lemma first_zero (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    ∀ a < U.card - (BonsaiLeaf.tips A U).card, (stretch (BonsaiLeaf.form A U)).coeff a = 0 := by
  intro a h
  by_contra e
  have := (forest_band ha le_rfl e).1
  omega

lemma Profile.mul (f : Profile m r F) (g : Profile i j W)
    (lf : ∀ a < m-r, (stretch F).coeff a = 0)
    (lg : ∀ b < i-j, (stretch W).coeff b = 0) :
    Profile (m+i) (r+j) (F*W) := by
  have h := f.pos
  have k := g.pos
  have h' := f.bound
  have k' := g.bound
  have e : low (m+i) (r+j) (F*W) = low m r F * low i j W := by
    rw [low,low,low,map_mul,show m+i-(r+j)=m-r+(i-j) by omega,first_product lf lg,eval_mul]
  refine ⟨by omega,by omega,?_,fun u => by omega⟩
  rw [e,pow_add]
  rcases f.value with a|a <;> rcases g.value with b|b <;> simp [a,b]

def graft (m : ℕ) (F : S) : S := X*F+C ((X-1)*X^m)

lemma graft_eq (m : ℕ) (F : S) :
    stretch (graft m F) = C X * (X * stretch F) + (X-1)*X^m := by
  rw [graft,map_add,map_mul,stretchX,stretchC,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,mul_assoc]

lemma first : Profile 1 1 (graft 0 1) := by
  have e : low 1 1 (graft 0 1) = -1 := by
    simp [low,graft_eq]
  refine ⟨by decide,by decide,?_,?_⟩ <;> simp [e]

lemma sign (m : ℕ) : (-1 : ℤ)^m = 1 ∨ (-1 : ℤ)^m = -1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; rcases ih with h|h <;> simp [h]

lemma Profile.graft (f : Profile m r F) :
    Profile (m+1) r (BonsaiIdeals.graft m F) := by
  have h := f.pos
  have k := f.bound
  have eq : low (m+1) r (BonsaiIdeals.graft m F) = -low m r F - (if r=1 then 1 else 0) := by
    rw [low,graft_eq,show m+1-r=m-r+1 by omega,coeff_add,coeff_C_mul,coeff_X_mul,
      coeff_mul_X_pow',eval_add,eval_mul,eval_X]
    by_cases e : r=1
    · rw [if_pos (by omega : m ≤ m-r+1),show m-r+1-m=0 by omega]
      simp [low,e,sub_eq_add_neg]
    rw [if_neg (by omega : ¬ m ≤ m-r+1)]
    simp [low,e]
  refine ⟨h,by omega,?_,?_⟩
  · rw [eq,pow_succ]
    by_cases e : r=1
    · have a := f.path e
      have b := sign m
      rw [if_pos e]
      omega
    rw [if_neg e]
    have := f.value
    omega
  intro e
  rw [eq,pow_succ,if_pos e]
  have := f.path e
  omega

lemma profile (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (hu : U.Nonempty) :
    Profile U.card (BonsaiLeaf.tips A U).card (BonsaiLeaf.form A U) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨V,p⟩ := BonsaiLeaf.peel ha hu
    obtain ⟨x,hx,hroot⟩ := p.2.1
    by_cases hv : V = U
    · subst V
      rw [BonsaiLeaf.tree_form ha hx hroot,← card_erase_add_one hx]
      rcases (U.erase x).eq_empty_or_nonempty with z|a
      · have e : U = {x} := by rw [← insert_erase hx,z]; rfl
        have tip : BonsaiLeaf.tips A U = {x} := by rw [e]; simp [BonsaiLeaf.tips]
        rw [z,tip,card_singleton,card_empty,BonsaiLeaf.empty]
        exact first
      rw [BonsaiLeaf.tipStep ha hx hroot a]
      exact (ih _ (erase_ssubset hx) a).graft
    have l := Finset.ssubset_iff_subset_ne.mpr ⟨p.1,hv⟩
    have dj : Disjoint V (U \ V) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have c := card_union_of_disjoint dj
    rw [union_sdiff_of_subset p.1] at c
    have u : (U \ V).Nonempty := by
      have := card_lt_card l
      exact card_pos.mp (by omega)
    have f := ih _ l ⟨x,hx⟩
    have g := ih (U \ V) ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (p.1 hx))).2 hx⟩ u
    rw [BonsaiLeaf.tipPart p,c,BonsaiLeaf.part_form p]
    exact f.mul g (first_zero ha V) (first_zero ha (U \ V))

lemma low_value (ha : is_bonsai_ancestor_order A) (hl : (BonsaiLeaf.tips A U).card ≤ L)
    (hd : U.card = d+1+L) :
    ((stretch (BonsaiLeaf.form A U)).coeff (d+1)).eval (-1) = 0 ∨
      ((stretch (BonsaiLeaf.form A U)).coeff (d+1)).eval (-1) = (-1)^U.card := by
  rcases lt_or_eq_of_le hl with he|he
  · left
    rw [first_zero ha U _ (by omega),eval_zero]
  have h := (profile ha U (card_pos.mp (by omega))).value
  unfold low at h
  rwa [show U.card - (BonsaiLeaf.tips A U).card = d+1 by omega] at h

lemma lower_monomial (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card) (hl : (BonsaiLeaf.tips A U).card ≤ L)
    (hr : (BonsaiLeaf.tips B V).card ≤ L)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (hminor : ∀ i j k l : ℕ, (W.coeff i).coeff j * (W.coeff k).coeff l =
      (W.coeff i).coeff l * (W.coeff k).coeff j)
    (ne : (W.coeff i).coeff j ≠ 0) (hd : U.card = i+j+1+L) :
    (stretch W).coeff (i+j) = C ((W.coeff i).coeff j) * X^i := by
  ext k
  rw [coeff_C_mul_X_pow]
  by_cases e : k = i
  · subst k; rw [if_pos rfl,entry_add]
  rw [if_neg e,entry]
  split
  · rename_i h
    by_contra g
    have w := mul_ne_zero ne g
    rw [hminor] at w
    have a := (band ha hb size hl hr fac (left_ne_zero_of_mul w)).1
    have b := (band ha hb size hl hr fac (right_ne_zero_of_mul w)).1
    omega
  rfl

lemma strict_band (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card) (hl : (BonsaiLeaf.tips A U).card ≤ L)
    (hr : (BonsaiLeaf.tips B V).card ≤ L)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (hminor : ∀ i j k l : ℕ, (W.coeff i).coeff j * (W.coeff k).coeff l =
      (W.coeff i).coeff l * (W.coeff k).coeff j)
    {i j : ℕ} (ne : (W.coeff i).coeff j ≠ 0) :
    U.card < i+j+1+L ∧ i+j+1 < U.card := by
  obtain ⟨a,b⟩ := band ha hb size hl hr fac ne
  refine ⟨lt_of_le_of_ne a ?_,lt_of_le_of_ne b ?_⟩
  · intro h
    have x := low_value ha hl h
    have y := low_value hb hr (size.symm.trans h)
    rw [← size] at y
    have s := sign U.card
    have e := congrArg (Polynomial.eval (-1:ℤ)) (split_row fac (i+j))
    rw [lower_monomial ha hb size hl hr fac hminor ne h,eval_sub,eval_mul,eval_sub,eval_X,
      eval_one,eval_mul,eval_C,eval_pow,eval_X] at e
    have z : (W.coeff i).coeff j * (-1:ℤ)^i = 0 := by omega
    exact mul_ne_zero ne (pow_ne_zero i (by norm_num : (-1:ℤ) ≠ 0)) z
  · intro h
    have e := bonsai_terminal_rank_one_ideals ha hb size W fac hminor
    rw [← recover ha,← recover hb,← size,← h] at e
    have ss := split_row fac (i+j)
    rw [e,sub_self] at ss
    have hz := (mul_eq_zero.mp ss.symm).resolve_left
      (show (X-1:R) ≠ 0 by simpa using X_sub_C_ne_zero (1:ℤ))
    rw [← entry_add,hz,coeff_zero] at ne
    exact ne rfl

end
end BonsaiIdeals

open Polynomial in
theorem bonsai_terminal_rank_one_band
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    {L : ℕ} (hl : (BonsaiLeaf.tips A U).card ≤ L) (hr : (BonsaiLeaf.tips B V).card ≤ L)
    {W : Polynomial (Polynomial ℤ)}
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (hminor : ∀ i j k l : ℕ, (W.coeff i).coeff j * (W.coeff k).coeff l =
      (W.coeff i).coeff l * (W.coeff k).coeff j)
    {i j : ℕ} (ne : (W.coeff i).coeff j ≠ 0) :
    U.card < i+j+1+L ∧ i+j+1 < U.card := by
  exact BonsaiIdeals.strict_band ha hb size hl hr fac hminor ne
