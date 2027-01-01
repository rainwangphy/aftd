import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMaskedOrdersMeet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_rank_mesh

Topic: combinatorics   Node: 963718b90116

Provenance: helper lemma. IN-3847, OP-4544. Removing the union over all fine thresholds in URank.typical of ulam_masked_orders_meet. See state/campaigns/ulam_anticode_conjecture/monotone.md.

Let an N-cell alphabet be partitioned into R equal consecutive bins with N=RM. In a set X of strings of density at least 2^(−J), under the stated tail bound on R bins at least half the strings have empirical counts in the set of coordinates A within h+g of uniform at every fine threshold. Here Rg ≥ |A|.
-/

namespace URank
open Finset
open scoped Classical

variable {n N R M : ℕ} [NeZero N] [NeZero R]

def meshBin (M R : ℕ) (x : Fin n → ZMod N) : Fin n → ZMod R :=
  fun i => ((x i).val/M : ℕ)

omit [NeZero R] in
lemma bin_val (eq : N=R*M) (mp : 0 < M) (x : Fin n → ZMod N) (i : Fin n) :
    (meshBin M R x i).val = (x i).val/M := by
  apply ZMod.val_natCast_of_lt
  exact (Nat.div_lt_iff_lt_mul mp).mpr ((ZMod.val_lt _).trans_eq eq)

lemma bin_count (eq : N=R*M) (mp : 0 < M) (B : Finset (Fin n → ZMod N)) :
    B.card ≤ (B.image (meshBin M R)).card * M^n := by
  let Y := B.image (meshBin M R)
  let key : ↥B → ↥Y × (Fin n → Fin M) := fun x =>
    (⟨meshBin M R x.val, mem_image_of_mem _ x.property⟩,
      fun i => ⟨(x.val i).val%M, Nat.mod_lt _ mp⟩)
  have inj : Function.Injective key := by
    intro x y h
    apply Subtype.ext
    funext i
    apply ZMod.val_injective N
    have d : meshBin M R x.val = meshBin M R y.val := congrArg Subtype.val (congrArg Prod.fst h)
    have de := congrArg ZMod.val (congrFun d i)
    rw [bin_val eq mp, bin_val eq mp] at de
    have mo : (x.val i).val%M = (y.val i).val%M :=
      congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
    have a := Nat.mod_add_div (x.val i).val M
    rw [mo,de,Nat.mod_add_div] at a
    exact a.symm
  simpa only [Y,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective key inj

lemma bin_lift {h g : ℕ} (eq : N=R*M) (mp : 0 < M) (A : Finset (Fin n))
    (width : A.card ≤ R*g) (x : Fin n → ZMod N) (small : Typical A h (meshBin M R x)) :
    Typical A (h+g) x := by
  intro z
  let b := z.val/M
  have bn : b < R := (Nat.div_lt_iff_lt_mul mp).mpr ((ZMod.val_lt z).trans_eq eq)
  have zl : b*M ≤ z.val := Nat.div_mul_le_self _ _
  have zu : z.val < (b+1)*M := (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self b)
  let count (j : ℕ) := (A.filter fun i => (x i).val/M < j).card
  let num := (A.filter fun i => (x i).val < z.val).card
  have low : count b ≤ num := by
    apply card_le_card
    intro i hi
    obtain ⟨ia,lt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ia,((Nat.div_lt_iff_lt_mul mp).mp lt).trans_le zl⟩
  have high : num ≤ count (b+1) := by
    apply card_le_card
    intro i hi
    obtain ⟨ia,lt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ia,(Nat.div_lt_iff_lt_mul mp).mpr (lt.trans zu)⟩
  have coarse (j : ℕ) (hj : j < R) :
      R*count j ≤ A.card*j + R*h ∧ A.card*j ≤ R*count j + R*h := by
    simpa only [count,bin_val eq mp,ZMod.val_natCast_of_lt hj] using small (j : ZMod R)
  have upper : R*num ≤ A.card*(b+1)+R*h := by
    by_cases last : b+1 < R
    · exact (Nat.mul_le_mul_left R high).trans (coarse _ last).1
    have ub : num ≤ A.card := card_filter_le _ _
    have ab := Nat.mul_le_mul_left R ub
    rw [show b+1=R by omega,Nat.mul_comm A.card R]
    omega
  have lower := (coarse b bn).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left R low) (R*h))
  change N*num ≤ A.card*z.val+N*(h+g) ∧ A.card*z.val ≤ N*num+N*(h+g)
  rw [congrArg (fun d => d*num) eq, congrArg (fun d => d*(h+g)) eq]
  have pay := Nat.mul_le_mul_right M width
  constructor
  · nlinarith only [Nat.mul_le_mul_right M upper, Nat.mul_le_mul_left A.card zl, pay]
  · nlinarith only [Nat.mul_le_mul_right M lower, Nat.mul_le_mul_left A.card zu.le, pay]

end URank

open Finset URank
open scoped Classical

theorem ulam_rank_mesh {n N R M J h g : ℕ} [NeZero N] [NeZero R]
    (eq : N=R*M) (mp : 0 < M) (A : Finset (Fin n))
    (hp : 0 < h) (ha : h ≤ A.card) (width : A.card ≤ R*g)
    (cost : 4*(R : ℝ)*2^(J+1) ≤ Real.exp ((A.card : ℝ)*((h : ℝ)/A.card)^2/1024))
    (X : Finset (Fin n → ZMod N)) (mass : N^n ≤ 2^J * X.card) :
    ∃ Y ⊆ X, X.card ≤ 2*Y.card ∧ ∀ x ∈ Y, Typical A (h+g) x := by
  let Y := X.filter (Typical A (h+g))
  refine ⟨Y,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  by_contra! bad
  let B := X \ Y
  have loss : X.card ≤ 2*B.card := by
    have := le_card_sdiff Y X
    unfold B
    omega
  let C := B.image (meshBin M R)
  have dense : R^n ≤ 2^(J+1)*C.card := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos mp n)
    rw [← mul_pow,← eq,pow_succ,mul_assoc,mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ (loss.trans (Nat.mul_le_mul_left 2 (bin_count eq mp B))))
  obtain ⟨D,dc,sz,good⟩ := typical A hp ha cost C dense
  have cp : 0 < C.card := Nat.pos_of_mul_pos_left
    ((pow_pos (NeZero.pos _) n).trans_le dense)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (dc hy)
  obtain ⟨inX,out⟩ := mem_sdiff.mp hx
  exact out (mem_filter.mpr ⟨inX,bin_lift eq mp A width x (good _ hy)⟩)
