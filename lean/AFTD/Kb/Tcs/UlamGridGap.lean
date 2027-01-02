import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCutAverage
import AFTD.Kb.Tcs.UlamOrderMotion
import AFTD.Kb.Tcs.UlamIntervalShift
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamCutPathBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# ulam_grid_gap

Topic: combinatorics   Node: 1dd0764a85b9

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Uses the two-color variance bound ulam_trace_isoperimetry, the path lemma ulam_cut_average and colored matching from ulam_peel_matching. See state/campaigns/ulam_anticode_conjecture/swap-4048.md

Fix s. Consider T consisting of pairs of permutations of d symbols and nondecreasing profiles of s cuts. Assume changing one cut can only leave T at a set of at most 2(s+1)D pairs. For each endpoint there is a superset H of size at most |T|+D containing every two-list shuffle of the d−floor(d/3) end positions of a permutation in T, at profiles for which no cut is internal to these end positions and all cuts lie on the opposite side. Then T or its complement has at most K(s)D elements.
-/

set_option maxHeartbeats 1800000
set_option maxHeartbeats 900000
open Finset UBound UGapCuts
noncomputable section
open scoped Classical

lemma ulam_end_profiles {d s : ℕ} (first : Bool) (f : Profile d s → ℕ) :
    ∃ x : Profile d s,
      (∀ i : Fin s, if first = true then d-d/3 ≤ (x.val i).val else (x.val i).val ≤ d/3) ∧
      Fintype.card (Profile d s) * f x ≤ 3^s * (∑ y : Profile d s, f y) := by
  let shift := if first = true then d-d/3 else 0
  let compress (x : Profile d s) : Profile d s :=
    ⟨fun i => ⟨shift + (x.val i).val / 3,by
      have h := (x.val i).isLt
      unfold shift
      split <;> omega⟩,by
      intro i j hij
      have h : (x.val i).val ≤ (x.val j).val := x.property hij
      change shift + (x.val i).val / 3 ≤ shift + (x.val j).val / 3
      omega⟩
  -- The residues record the information lost in the compression.
  let key (x : Profile d s) : (Fin s → Fin 3) × Profile d s :=
    (fun i => ⟨(x.val i).val % 3,Nat.mod_lt _ (by decide)⟩,compress x)
  have inj : Function.Injective key := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have eq := congrArg (fun z : (Fin s → Fin 3) × Profile d s => (z.2.val i).val) h
    have rem := congrArg (fun z : (Fin s → Fin 3) × Profile d s => (z.1 i).val) h
    change shift + (x.val i).val / 3 = shift + (y.val i).val / 3 at eq
    change (x.val i).val % 3 = (y.val i).val % 3 at rem
    omega
  letI : Nonempty (Profile d s) := ⟨⟨fun _ => 0,fun _ _ _ => le_rfl⟩⟩
  obtain ⟨x,_,least⟩ := (univ : Finset (Profile d s)).exists_min_image
    (fun y => f (compress y)) univ_nonempty
  refine ⟨compress x,?_,?_⟩
  · intro i
    have h := (x.val i).isLt
    dsimp only [compress,shift]
    split <;> omega
  calc
    _ = ∑ _y : Profile d s, f (compress x) := by rw [sum_const,card_univ,smul_eq_mul]
    _ ≤ ∑ y : Profile d s, f (compress y) := sum_le_sum fun y hy => least y hy
    _ = ∑ z ∈ univ.image key, f z.2 := by rw [sum_image inj.injOn] <;> rfl
    _ ≤ ∑ z : (Fin s → Fin 3) × Profile d s, f z.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = _ := by
      simp only [Fintype.sum_prod_type,sum_const,card_univ,smul_eq_mul,
        Fintype.card_fun,Fintype.card_fin]

end

open Finset UBound UGapCuts
open scoped Classical
namespace USwap
variable {d s : ℕ}

abbrev Grid (d s : ℕ) := Word d × Profile d s

def Room (first : Bool) (x : Profile d s) :=
  ∀ i : Fin s, if first = true then d-d/3 ≤ (x.val i).val else (x.val i).val ≤ d/3

def frontSlots (d : ℕ) (first : Bool) : Pool d :=
  univ.filter fun i => if first = true then i.val < d-d/3 else d/3 ≤ i.val

lemma convex (first : Bool) : ∀ i ∈ frontSlots d first, ∀ j ∈ frontSlots d first,
    ∀ k : Fin d, i ≤ k → k ≤ j → k ∈ frontSlots d first := by
  intro i hi j hj k lo high
  simp only [frontSlots,mem_filter,mem_univ,true_and] at *
  split_ifs at * <;> omega

noncomputable def fiber (A : Finset (Grid d s)) (x : Profile d s) : Fam d :=
  univ.filter fun a => (a,x) ∈ A

lemma at_fiber (A : Finset (Grid d s)) (x : Profile d s) (a : Word d) :
    a ∈ fiber A x ↔ (a,x) ∈ A := by simp [fiber]

lemma sum_fiber (A : Finset (Grid d s)) : (∑ x, (fiber A x).card) = A.card := by
  have h : Set.MapsTo (fun z : Grid d s => z.2) ↑A ↑(univ : Finset (Profile d s)) := fun z _ => (show z.2 ∈ (univ : Finset (Profile d s)) from mem_univ _)
  refine Eq.trans ?_ (card_eq_sum_card_fiberwise h).symm
  refine sum_congr rfl fun x _ => ?_
  refine card_bij (fun a _ => (a,x)) (fun a ha =>
    mem_filter.mpr ⟨(at_fiber A x a).mp ha,rfl⟩) (fun _ _ _ _ h => congrArg Prod.fst h) ?_
  rintro ⟨a,y⟩ hy
  obtain ⟨ay,e⟩ := mem_filter.mp hy
  change y = x at e
  subst y
  exact ⟨a,(at_fiber _ _ _).mpr ay,rfl⟩

def Trace (I : Pool d) (T H : Fam d) :=
  ∀ a ∈ T, ∀ b : Word d, ∀ c : Fin d → Fin 2,
    (∀ i ∉ I, a i = b i) →
    (∀ x y, c x = c y → (pos a x < pos a y ↔ pos b x < pos b y)) → b ∈ H

noncomputable def err (T : Finset (Grid d s)) (Z : Fam d) : Finset (Grid d s) :=
  univ.filter fun a => ¬ (a ∈ T ↔ a.1 ∈ Z)

noncomputable def flip (Z : Fam d) (g : Word d) := Z.filter fun a => g.trans a ∉ Z

lemma flip_le (Z : Fam d) (T : Finset (Grid d s)) (g : Word d) (x : Profile d s) :
    (flip Z g).card ≤ (flip (fiber T x) g).card + 2*(fiber (err T Z) x).card := by
  let U := fiber (err T Z) x
  let V := univ.filter (fun a : Word d => g.trans a ∈ U)
  have sub : flip Z g ⊆ flip (fiber T x) g ∪ (U ∪ V) := by
    intro a ha
    obtain ⟨h,k⟩ := mem_filter.mp ha
    by_cases au : a ∈ U
    · exact mem_union_right _ (mem_union_left _ au)
    by_cases av : g.trans a ∈ U
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,av⟩))
    simp only [U,at_fiber,err,mem_filter,mem_univ,true_and,not_not] at au av
    exact mem_union_left _ (mem_filter.mpr
      ⟨(at_fiber _ _ _).mpr (au.mpr h),fun y => k (av.mp ((at_fiber _ _ _).mp y))⟩)
  have vl : V.card ≤ U.card := by
    refine card_le_card_of_injOn (fun a : Word d => g.trans a)
      (fun a ha => (mem_filter.mp ha).2) ?_
    intro a _ b _ ab
    apply Equiv.ext
    intro i
    obtain ⟨j,rfl⟩ := g.surjective i
    exact congrArg (fun w : Word d => w j) ab
  have l := (card_le_card sub).trans (card_union_le _ _)
  have h := card_union_le U V
  change _ ≤ _ + 2*U.card
  omega

lemma size_est (T : Finset (Grid d s)) (Z : Fam d) :
    T.card ≤ Fintype.card (Profile d s)*Z.card + (err T Z).card ∧
    Fintype.card (Profile d s)*Z.card ≤ T.card + (err T Z).card := by
  let Y : Finset (Grid d s) := Z ×ˢ univ
  have sz : Y.card = Fintype.card (Profile d s)*Z.card := by
    rw [show Y = Z ×ˢ univ from rfl, card_product,card_univ,mul_comm]
  have sub : T ⊆ Y ∪ err T Z := by
    intro a h
    simp only [Y,err,mem_union,mem_product,mem_filter,mem_univ,h,true_iff,and_true,true_and]
    tauto
  have sub' : Y ⊆ T ∪ err T Z := by
    intro a h
    have az := (mem_product.mp h).1
    simp only [err,mem_union,mem_filter,mem_univ,az,iff_true,true_and]
    tauto
  rw [← sz]
  exact ⟨(card_le_card sub).trans (card_union_le _ _),(card_le_card sub').trans (card_union_le _ _)⟩

end USwap
open USwap

set_option maxHeartbeats 180000
private lemma single_side {s d D k A : ℕ} (T H : Finset (Grid d s)) (Z : Fam d)
    (small : (err T Z).card ≤ A*D) (first : Bool) (sub : T ⊆ H) (pay : H.card ≤ T.card + D)
    (forced : ∀ x, Room first x → Trace (frontSlots d first) (fiber T x) (fiber H x))
    (rule : ∀ d : ℕ, ∀ I : Pool d, ∀ U V : Fam d, Trace I U V →
      (∀ i ∈ I, ∀ j ∈ I, ∀ l : Fin d, i ≤ l → l ≤ j → l ∈ I) →
      ∀ g : Word d, (∀ i ∉ I, g i = i) → (flip U g).card ≤ k*(V.card-U.card))
    (g : Word d) (fix : ∀ i ∉ frontSlots d first, g i = i) :
    (flip Z g).card * Fintype.card (Profile d s) ≤ (k+2)*3^s*(A+1)*D := by
  let P := Fintype.card (Profile d s)
  let L := (k+2)*3^s*(A+1)
  let f (x : Profile d s) := (fiber (err T Z) x).card + (fiber (H \ T) x).card
  obtain ⟨x,room,cheap⟩ := ulam_end_profiles first f
  have price : P * f x ≤ 3^s * ((A+1)*D) := by
    refine cheap.trans (Nat.mul_le_mul_left _ ?_)
    unfold f
    rw [sum_add_distrib,sum_fiber,sum_fiber,card_sdiff_of_subset sub,Nat.add_mul,one_mul]
    omega
  have localpay := rule d _ _ _ (forced x room) (convex _) g fix
  have eq : fiber (H \ T) x = fiber H x \ fiber T x := by
    ext a
    simp only [at_fiber,mem_sdiff]
  have sub' : fiber T x ⊆ fiber H x := by
    intro a ha
    exact (at_fiber _ _ _).mpr (sub ((at_fiber _ _ _).mp ha))
  have val : (fiber H x).card - (fiber T x).card ≤ f x := by
    unfold f
    rw [eq,card_sdiff_of_subset sub']
    omega
  have low : (flip (fiber T x) g).card ≤ k * f x :=
    localpay.trans (Nat.mul_le_mul_left _ val)
  have fac : (flip Z g).card ≤ (k+2) * f x := by
    rw [Nat.add_mul]
    exact (flip_le _ T _ x).trans (Nat.add_le_add low
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  calc
    _ ≤ (k+2)*f x*P := Nat.mul_le_mul_right _ fac
    _ = (k+2)*(P*f x) := by ring
    _ ≤ (k+2)*(3^s*((A+1)*D)) := Nat.mul_le_mul_left _ price
    _ = L*D := by unfold L; ring

private lemma both_sides {d J : ℕ} (Z : Fam d)
    (changeOrder : ∀ first : Bool, ∀ g : Word d, (∀ i ∉ frontSlots d first, g i = i) →
      (flip Z g).card ≤ J) :
    Z.card ≤ 6*J ∨ d.factorial ≤ Z.card + 6*J := by
  have pair := ulam_order_motion (D:=J) Z
    (fun g hg => changeOrder true g (by
      intro i hi
      simp only [frontSlots,mem_filter,mem_univ,if_true,true_and,not_lt] at hi
      exact hg i (by omega)))
    (fun g hg => changeOrder false g (by
      intro i hi
      simp [frontSlots] at hi
      exact hg i hi))
  exact pair

private lemma conclude {d s J A L D : ℕ} (T : Finset (Grid d s)) (Z : Fam d)
    (small : (err T Z).card ≤ A*D)
    (pair : Z.card ≤ 6*J ∨ d.factorial ≤ Z.card + 6*J)
    (pay : Fintype.card (Profile d s)*J ≤ L*D) :
    T.card ≤ (A+6*L)*D ∨ Fintype.card (Grid d s) ≤ T.card + (A+6*L)*D := by
  let P := Fintype.card (Profile d s)
  obtain ⟨l,r⟩ := size_est T Z
  have big : P*(6*J) ≤ 6*(L*D) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left 6 pay
  have full : Fintype.card (Grid d s) = P*d.factorial := by
    rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,mul_comm]
  rw [full,Nat.add_mul, Nat.mul_assoc 6 L D]
  change T.card ≤ P * Z.card + _ at l
  change P * Z.card ≤ _ at r
  rcases pair with a|b
  · have := Nat.mul_le_mul_left P a
    exact Or.inl (by omega)
  have le := Nat.mul_le_mul_left P b
  rw [Nat.mul_add] at le
  exact Or.inr (by omega)

private lemma err_accept {α : Type} [Fintype α] {s d : ℕ}
    (T E : Finset (α × Profile d s)) (C : ℕ)
    (avg : ∀ (T E : Finset (α × Profile d s)),
      (∀ a x y, (a,x) ∈ T → (a,y) ∉ T → Near x y → (a,y) ∈ E) →
      ∃ Z : Finset α, (univ.filter (fun q : α × Profile d s => ¬ (q ∈ T ↔ q.1 ∈ Z))).card ≤ C * E.card)
    (close : ∀ a x y, (a,x) ∈ T → (a,y) ∉ T → Near x y → (a,y) ∈ E) :
    ∃ Z : Finset α, ∀ Y : Finset (α × Profile d s),
      (∀ q, q ∈ Y ↔ ¬ (q ∈ T ↔ q.1 ∈ Z)) → Y.card ≤ C * E.card := by
  obtain ⟨Z,h⟩ := avg T E close
  refine ⟨Z,fun Y mem => ?_⟩
  refine le_trans ?_ h
  exact card_le_card (fun q hy => mem_filter.mpr ⟨mem_univ _,(mem q).mp hy⟩)

theorem ulam_grid_gap (s : ℕ) :
    ∃ K : ℕ, ∀ {d D : ℕ} (T E : Finset (Grid d s)),
    E.card ≤ 2*(s+1)*D →
    (∀ a x y, (a,x) ∈ T → (a,y) ∉ T → Near x y → (a,y) ∈ E) →
    (∀ first : Bool, ∃ H : Finset (Grid d s), T ⊆ H ∧ H.card ≤ T.card + D ∧
      ∀ x, Room first x → Trace (frontSlots d first) (fiber T x) (fiber H x)) →
    T.card ≤ K*D ∨ Fintype.card (Grid d s) ≤ T.card + K*D := by
  obtain ⟨C,_,avg⟩ := ulam_cut_average s
  obtain ⟨k,rule⟩ := ulam_interval_shift
  let A := C*(2*(s+1))
  let L := (k+2)*3^s*(A+1)
  refine ⟨A+6*L,?_⟩
  intro d D T E bound close side
  obtain ⟨Z,errZ⟩ := err_accept T E C (avg d (Word d)) close
  have small : (err T Z).card ≤ A*D := (errZ _ (by intro q; simp [err])).trans (by
    unfold A
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ bound)
  letI ne : Nonempty (Profile d s) := ⟨⟨fun _ => 0,fun _ _ _ => le_rfl⟩⟩
  let P := Fintype.card (Profile d s)
  have pp : 0 < P := Fintype.card_pos
  let J := L*D/P
  apply conclude (L:=L) T Z small (J:=J) _ (Nat.mul_div_le _ _)
  apply both_sides
  intro first g fix
  obtain ⟨H,sub,pay,forced⟩ := side first
  apply (Nat.le_div_iff_mul_le pp).mpr
  exact single_side T H Z small first sub pay forced rule g fix
