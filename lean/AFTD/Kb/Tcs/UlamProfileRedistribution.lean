import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_profile_redistribution

Topic: combinatorics   Node: d34c5d91c062

Provenance: helper lemma. IN-3890, OP-4544. Uniform sparse implication for ulam_growing_anticode. See state/campaigns/ulam_anticode_conjecture/redistribution.md and arXiv:2403.02276 Conjecture 1.

For 1000 ≤ t ≤ N and positive R,k with 1024 k²R ≤ t, consider nondecreasing maps from N cells to ranks 0 through t with some count greater than floor(N/R). A map together with k bits can be encoded injectively by another map and two ranks. The original cells can be permuted to the output in four decreasing pieces so that corresponding ranks differ by more than four.
-/

set_option maxHeartbeats 1200000
namespace USolid
open Finset

-- Each pair of corresponding parts can be matched in decreasing order.
lemma reverse_parts {N : ℕ} {α : Type} [DecidableEq α] (f g : Fin N → α)
    (eq : ∀ c, (univ.filter fun i => f i = c).card = (univ.filter fun i => g i = c).card) :
    ∃ p : Equiv.Perm (Fin N), (∀ i, g (p i) = f i) ∧
      (∀ i j, i < j → f i = f j → p j < p i) := by
  classical
  let L (c : α) := univ.filter fun i => f i = c
  let R (c : α) := univ.filter fun i => g i = c
  have size (c : α) : (R c).card = (L c).card := (eq c).symm
  let put (c : α) (i : Fin N) (hi : f i = c) : Fin N :=
    (R c).orderEmbOfFin (size c)
      (((L c).orderIsoOfFin rfl).symm ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).rev
  let p (i : Fin N) := put (f i) i rfl
  have atColor {i : Fin N} {c : α} (hi : f i = c) : p i = put c i hi := by
    subst c
    rfl
  have color (i : Fin N) : g (p i) = f i := by
    have mem : p i ∈ R (f i) := (R (f i)).orderEmbOfFin_mem (size (f i)) _
    exact (mem_filter.mp mem).2
  have anti (i j : Fin N) (lt : i < j) (ij : f i = f j) : p j < p i := by
    rw [atColor ij]
    unfold p put
    apply ((R (f j)).orderEmbOfFin (size (f j))).strictMono
    apply Fin.rev_lt_rev.mpr
    apply ((L (f j)).orderIsoOfFin rfl).symm.strictMono
    exact lt
  have inj : Function.Injective p := by
    intro i j same
    have ij := (color i).symm.trans ((congrArg g same).trans (color j))
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact ((anti i j lt ij).ne same.symm).elim
    · rfl
    exact ((anti j i gt ij.symm).ne same).elim
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),color,anti⟩

-- Rotate the ranks by half a circle. The four source intervals can redistribute
-- mass internally without coming close to any of their own target ranks.
lemma turn {t : ℕ} (ht : 1000 ≤ t) :
    ∃ (C : Fin (t+1) → Fin 4) (e : Equiv.Perm (Fin (t+1))),
      (∀ i j, C i = C j → i.val+4 < (e j).val ∨ (e j).val+4 < i.val) ∧
      (∀ i, t ≤ 8*(univ.filter fun j => C j = C i).card) ∧
      (∀ i j l, i ≤ j → j ≤ l → C i = C l → C i = C j) := by
  let u := (t+1)/4
  let a := (t+1)/2
  let b := t+1-a
  have qu : 4*u ≤ t+1 ∧ t+1 ≤ 4*u+3 := by unfold u; omega
  have ha : 2*a ≤ t+1 ∧ t+1 ≤ 2*a+1 := by unfold a; omega
  have hb : a+b = t+1 := by unfold b; omega
  let C (i : Fin (t+1)) : Fin 4 :=
    ⟨if i.val < u then 0 else if i.val < 2*u then 1 else if i.val < 3*u then 2 else 3,
      by split_ifs <;> omega⟩
  let r (i : Fin (t+1)) : Fin (t+1) :=
    ⟨if i.val < a then i.val+b else i.val-a,by split <;> omega⟩
  have inj : Function.Injective r := by
    intro i j eq
    have same := congrArg Fin.val eq
    apply Fin.ext
    dsimp only [r] at same
    split_ifs at same <;> omega
  have bounds (i : Fin (t+1)) :
      (C i).val*u ≤ i.val ∧ i.val < (C i).val*u + u + 3 := by
    dsimp only [C]
    split_ifs <;> omega
  have mono : Monotone C := by
    intro i j le
    change (C i).val ≤ (C j).val
    dsimp only [C]
    split_ifs <;> omega
  refine ⟨C,Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj),?_,?_,?_⟩
  · intro i j eq
    have hi := bounds i
    have hj := bounds j
    rw [eq] at hi
    change i.val+4 < (r j).val ∨ (r j).val+4 < i.val
    dsimp only [r]
    split <;> omega
  · intro i
    let c := (C i).val
    have hc : c ≤ 3 := Nat.le_of_lt_succ (C i).isLt
    have up := Nat.mul_le_mul_right u hc
    let pick (j : Fin u) : Fin (t+1) := ⟨c*u+j.val,by omega⟩
    have tag (j : Fin u) : C (pick j) = C i := by
      apply Fin.ext
      change (C (pick j)).val = c
      dsimp only [C,pick]
      rcases show c=0 ∨ c=1 ∨ c=2 ∨ c=3 by omega with h|h|h|h <;>
        have hcj := congrArg (fun a : ℕ => a*u) h <;> split_ifs <;> omega
    have bound : u ≤ (univ.filter fun j => C j = C i).card := by
      have sub : univ.image pick ⊆ univ.filter fun j => C j = C i := by
        refine image_subset_iff.mpr fun j _ => mem_filter.mpr ⟨mem_univ _,tag j⟩
      have distinct : Function.Injective pick := by
        intro j k eq
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
      have le := card_le_card sub
      rwa [card_image_of_injective _ distinct,card_univ,Fintype.card_fin] at le
    omega
  intro i j l ij jl eq
  exact le_antisymm (mono ij) ((mono jl).trans_eq eq.symm)

-- There are at most 16kR ranks with a large count. Each can spoil at most
-- k starts in the chosen interval.
lemma light {t N k R : ℕ} (rp : 0 < R) (kp : 0 < k)
    (big : 1024*k*R*k ≤ t) (nn : t ≤ N)
    (C : Fin (t+1) → Fin 4)
    (conv : ∀ i j l, i ≤ j → j ≤ l → C i = C l → C i = C j)
    (room : ∀ i, t ≤ 8*(univ.filter fun j => C j = C i).card)
    (w : Fin (t+1) → ℕ) (tot : ∑ i, w i = N) (h : Fin (t+1)) :
    ∃ j : Fin (t+1), j.val+k ≤ t+1 ∧ ∀ i : Fin (t+1), j.val ≤ i.val →
      i.val < j.val+k → C i = C h ∧ 16*k*R*w i ≤ N := by
  classical
  let Z := univ.filter fun i => N < 16*k*R*w i
  have np : 0 < N := lt_of_lt_of_le (by positivity : 0 < 1024*k*R*k) (big.trans nn)
  have few : Z.card ≤ 16*k*R := by
    apply le_of_mul_le_mul_right _ np
    calc
      _ = ∑ _i ∈ Z, N := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ Z, 16*k*R*w i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, 16*k*R*w i := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [← mul_sum,tot]
  let bad := Z.biUnion fun i => (range k).image fun l => i.val-l
  have cost : bad.card ≤ 16*k*R*k := calc
    _ ≤ ∑ i ∈ Z, ((range k).image fun l => i.val-l).card := card_biUnion_le
    _ ≤ ∑ _i ∈ Z, k := sum_le_sum fun i _ => card_image_le.trans_eq (card_range k)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ few
  let S := univ.filter fun j => C j = C h
  have ne : S.Nonempty := ⟨h,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let a := S.min' ne
  let b := S.max' ne
  have ac : C a = C h := (mem_filter.mp (S.min'_mem ne)).2
  have bc : C b = C h := (mem_filter.mp (S.max'_mem ne)).2
  have wide : t ≤ 8*(b.val+1-a.val) := by
    have sub : S.image Fin.val ⊆ Icc a.val b.val := by
      refine image_subset_iff.mpr fun i hi => mem_Icc.mpr ⟨S.min'_le i hi,S.le_max' i hi⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at le
    exact (room h).trans (Nat.mul_le_mul_left 8 le)
  have ample : 64*(16*k*R*k) ≤ t := by convert big using 1; ring
  have kk : k ≤ 16*k*R*k := Nat.le_mul_of_pos_left k (by positivity)
  have enough : bad.card < (Icc a.val (b.val+1-k)).card := by
    rw [Nat.card_Icc]
    omega
  obtain ⟨z,hz,ok⟩ := exists_mem_notMem_of_card_lt_card enough
  obtain ⟨lo,hi⟩ := mem_Icc.mp hz
  refine ⟨⟨z,by omega⟩,by dsimp only; omega,?_⟩
  intro i low high
  dsimp only at low high
  constructor
  · have first : a ≤ i := lo.trans low
    have last : i ≤ b := by omega
    exact (conv a i b first last (ac.trans bc.symm)).symm.trans ac
  by_contra! gt
  apply ok
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,gt⟩,
    mem_image.mpr ⟨i.val-z,mem_range.mpr (by omega),by omega⟩⟩

end USolid

namespace USolid
open Finset UFibre
variable {N t : ℕ}

abbrev Gap (N t : ℕ) := Fin N →o Fin (t+1)
def count (f : Gap N t) (j : Fin (t+1)) := (univ.filter fun i => f i = j).card
def before (f : Gap N t) (j : Fin (t+1)) := (univ.filter fun i => f i < j).card
def Thin (L : ℕ) (f : Gap N t) := ∀ j, count f j ≤ L

lemma weights (f : Gap N t) : ∑ i, count f i = N := by
  simpa [count] using (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=fun i => f i)
    (fun _ _ => mem_univ _)).symm

lemma before_le (f : Gap N t) (i : Fin (t+1)) : before f i ≤ N :=
  (card_le_univ _).trans_eq (Fintype.card_fin N)

lemma inc (f : Gap N t) : Monotone (before f) := by
  intro i j ij
  exact card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 ij⟩)

lemma span {L D : ℕ} {f : Gap N t} (thin : Thin L f)
    (i j : Fin (t+1)) (h : i.val ≤ j.val + D) :
    before f i ≤ before f j + D*L := by
  let P := univ.filter fun k => f k < j
  let T := (Finset.Ico j.val (j.val+D)).biUnion fun a =>
    univ.filter fun k => (f k).val = a
  have sub : (univ.filter fun k => f k < i) ⊆ P ∪ T := by
    intro k hk
    by_cases kj : f k < j
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,kj⟩)
    have := (mem_filter.mp hk).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨(f k).val,mem_Ico.mpr (by omega),by simp⟩)
  have lim : T.card ≤ D*L := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _a ∈ Finset.Ico j.val (j.val+D), L := by
        refine sum_le_sum fun a _ => ?_
        by_cases at' : a < t+1
        · exact (card_le_card (show (univ.filter fun k => (f k).val = a) ⊆
            univ.filter fun k => f k = ⟨a,at'⟩ from fun k hk =>
              mem_filter.mpr ⟨mem_univ _,Fin.ext (mem_filter.mp hk).2⟩)).trans (thin _)
        · have : (univ.filter fun k => (f k).val = a) = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun k hk => by have := (mem_filter.mp hk).2; omega
          simp [this]
      _ = _ := by simp
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl lim))

def bins (f g : Gap N t) (m : ℕ) (j : Fin (t+1)) :=
  (before f j + before g j)/m

lemma bins_cap {m L : ℕ} (mp : 0 < m) (lm : L ≤ m)
    {f : Gap N t} (thin : Thin L f) (g : Gap N t) (c : ℕ) :
    (univ.filter fun i => bins f g m (f i) = c).card ≤ 2*m := by
  let B := univ.filter fun i => bins f g m (f i) = c
  change B.card ≤ _
  by_cases bn : B.Nonempty
  · obtain ⟨a,ha,lo⟩ := B.exists_min_image (fun i => f i) bn
    obtain ⟨b,hb,hi⟩ := B.exists_max_image (fun i => f i) bn
    have le : f a ≤ f b := lo b hb
    have h1 := (Nat.le_div_iff_mul_le mp).mp (show c ≤ (before f (f a)+before g (f a))/m from
      ((mem_filter.mp ha).2).ge)
    have h2 := (Nat.div_lt_iff_lt_mul mp).mp (show (before f (f b)+before g (f b))/m < c+1 from
      Nat.lt_succ_of_le (mem_filter.mp hb).2.le)
    rw [Nat.succ_mul] at h2
    let P := univ.filter fun k => f k < f a
    have dis : Disjoint P B := disjoint_left.mpr fun k hk kb =>
      ((mem_filter.mp hk).2).not_ge (lo k kb)
    have sub : P ∪ B ⊆ (univ.filter fun k => f k < f b) ∪ (univ.filter fun k => f k = f b) := by
      intro k hk
      have l : f k ≤ f b := (mem_union.mp hk).elim
        (fun h => ((mem_filter.mp h).2.le.trans le)) (hi k)
      simpa only [mem_union,mem_filter,mem_univ,true_and] using l.lt_or_eq
    have cnt := (card_le_card sub).trans (card_union_le _ _)
    rw [card_union_of_disjoint dis] at cnt
    change before f (f a) + B.card ≤ before f (f b) + count f (f b) at cnt
    have h3 := inc g le
    have h4 := thin (f b)
    omega
  · simp [not_nonempty_iff_eq_empty.mp bn]

lemma bins_near {m L D : ℕ} (mp : 0 < m) (budget : 2*(D*L) ≤ m)
    {f g : Gap N t} (tf : Thin L f) (tg : Thin L g) (i j : Fin (t+1))
    (h : i.val ≤ j.val + D) : bins f g m i ≤ bins f g m j + 1 := by
  have h1 := span tf i j h
  have h2 := span tg i j h
  unfold bins
  calc
    _ ≤ (before f j + before g j + m)/m := Nat.div_le_div_right (by omega)
    _ = _ := Nat.add_div_right _ mp

end USolid

namespace USolid
open Finset UFibre
private def bag {N t : ℕ} (f : Fin N →o Fin (t+1)) : Sym (Fin (t+1)) N :=
  Sym.mk (List.ofFn (fun i => f i)) (by rw [Multiset.coe_card,List.length_ofFn])

private lemma bag_injective {N t : ℕ} :
    Function.Injective (bag (N := N) (t := t)) := by
  intro f g h
  have same : (List.ofFn (fun i => f i) : Multiset (Fin (t+1))) =
      (List.ofFn (fun i => g i) : Multiset (Fin (t+1))) :=
    congrArg (fun s : Sym (Fin (t+1)) N => (s : Multiset (Fin (t+1)))) h
  have lists : List.ofFn (fun i => f i) = List.ofFn (fun i => g i) :=
    List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr f.monotone)
      (List.sortedLE_ofFn_iff.mpr g.monotone) (Multiset.coe_eq_coe.mp same)
  exact DFunLike.coe_injective (List.ofFn_injective lists)

private lemma read_sorted {N t : ℕ} (l : List (Fin (t+1)))
    (len : l.length = N) (sorted : l.SortedLE) :
    ∃ f : Fin N →o Fin (t+1), List.ofFn (fun i => f i) = l := by
  subst N
  exact ⟨⟨l.get,sorted.monotone_get⟩,List.ofFn_get l⟩

private lemma bag_surjective {N t : ℕ} :
    Function.Surjective (bag (N := N) (t := t)) := by
  intro a
  let m : Multiset (Fin (t+1)) := a
  let l := m.sort (· ≤ ·)
  have len : l.length = N := (Multiset.length_sort (s := m) (· ≤ ·)).trans a.prop
  have sorted : l.SortedLE := List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  obtain ⟨f,hf⟩ := read_sorted l len sorted
  refine ⟨f,Sym.ext ?_⟩
  change (List.ofFn (fun i => f i) : Multiset (Fin (t+1))) = m
  rw [hf]
  exact Multiset.sort_eq _ _

private lemma count_bag {N t : ℕ} (f : Fin N →o Fin (t+1)) (j : Fin (t+1)) :
    (bag f : Multiset (Fin (t+1))).count j = (univ.filter fun i => f i = j).card := by
  change (List.ofFn (fun i => f i) : Multiset (Fin (t+1))).count j = _
  rw [← Fin.univ_val_map, Multiset.count_map, ← Finset.filter_val]
  change (univ.filter (fun i => j = f i)).card = _
  congr 1
  ext i
  simp [eq_comm]

variable {N t : ℕ}

lemma gap_ext {f g : Gap N t} (h : ∀ i, count f i = count g i) : f = g := by
  apply bag_injective
  apply Sym.ext
  apply Multiset.ext.mpr
  intro i
  rw [count_bag,count_bag]
  exact h i

lemma make_gap (w : Fin (t+1) → ℕ) (tot : ∑ i, w i = N) :
    ∃ f : Gap N t, ∀ i, count f i = w i := by
  let b : Sym (Fin (t+1)) N := Sym.mk (∑ i, Multiset.replicate (w i) i)
    (by rw [Multiset.card_sum]; simpa)
  obtain ⟨f,hf⟩ := bag_surjective b
  refine ⟨f,fun i => ?_⟩
  unfold count
  rw [← count_bag,hf]
  change Multiset.count i (∑ j, Multiset.replicate (w j) j) = _
  rw [Multiset.count_sum']
  simp [Multiset.count_replicate]

end USolid

namespace USolid
open Finset UFibre

section
variable {N t k R M : ℕ}

private def selected (J : Fin k → Fin (t+1)) (b : Fin k → Bool) : Finset (Fin (t+1)) :=
  (univ.filter fun l => b l = true).image J

-- The two saved ranks specify the donor and the start of the light interval.
-- After undoing the rotation, thresholding the new counts recovers the bits.
private def Tagged (M : ℕ) (e : Equiv.Perm (Fin (t+1))) (f : Gap N t)
    (b : Fin k → Bool) (z : Gap N t × Fin (t+1) × Fin (t+1)) : Prop :=
  ∃ J : Fin k → Fin (t+1),
    (∀ l, (J l).val = z.2.2.val + l.val) ∧
    (∀ l, M ≤ count z.1 (e (J l)) ↔ b l = true) ∧
    ∀ i, count z.1 (e i) + (if i = z.2.1 then (selected J b).card*M else 0) =
      count f i + (if i ∈ selected J b then M else 0)

private lemma decode {e : Equiv.Perm (Fin (t+1))} {f g : Gap N t}
    {b a : Fin k → Bool} {z : Gap N t × Fin (t+1) × Fin (t+1)}
    (hf : Tagged M e f b z) (hg : Tagged M e g a z) : f = g ∧ b = a := by
  obtain ⟨J,first,readF,balF⟩ := hf
  obtain ⟨I,second,readG,balG⟩ := hg
  have ij : I = J := funext fun l => Fin.ext ((second l).trans (first l).symm)
  subst I
  have ab : b = a := by
    funext l
    exact Bool.eq_iff_iff.mpr ((readF l).symm.trans (readG l))
  subst a
  refine ⟨gap_ext ?_,rfl⟩
  intro i
  exact Nat.add_right_cancel ((balF i).symm.trans (balG i))

-- Moving M cells to each selected rank preserves the total of any set
-- containing all the selected ranks together with the donor, or none of them.
private lemma conservation (w v : Fin (t+1) → ℕ) (S : Finset (Fin (t+1)))
    (h : Fin (t+1)) (M : ℕ)
    (bal : ∀ i, v i + (if i = h then S.card*M else 0) =
      w i + (if i ∈ S then M else 0))
    (T : Finset (Fin (t+1))) (closed : ∀ i ∈ S, i ∈ T ↔ h ∈ T) :
    ∑ i ∈ T, v i = ∑ i ∈ T, w i := by
  classical
  have part : T.filter (fun i => i ∈ S) = if h ∈ T then S else ∅ := by
    ext i
    by_cases hs : i ∈ S
    · by_cases ht : h ∈ T <;> simp [hs,ht,closed i hs]
    by_cases ht : h ∈ T <;> simp [hs,ht]
  have same : (∑ i ∈ T, if i = h then S.card*M else 0) =
      ∑ i ∈ T, if i ∈ S then M else 0 := by
    rw [sum_ite_eq',← sum_filter,part]
    by_cases ht : h ∈ T <;> simp [ht,smul_eq_mul]
  have tot := sum_congr (s₁ := T) rfl (fun i _ => bal i)
  rw [sum_add_distrib,sum_add_distrib,same] at tot
  exact Nat.add_right_cancel tot

private lemma color_mass (C : Fin (t+1) → Fin 4) (e : Equiv.Perm (Fin (t+1)))
    (y : Gap N t) (c : Fin 4) :
    (univ.filter fun i => C (e.symm (y i)) = c).card =
      ∑ i ∈ univ.filter (fun j => C j = c), count y (e i) := by
  let T := univ.filter fun j => C j = c
  let f (i : Fin N) := e.symm (y i)
  have eq (i : Fin (t+1)) : count y (e i) = (univ.filter fun j => f j = i).card := by
    unfold count
    exact congrArg card (filter_congr fun j _ => e.symm_apply_eq.symm)
  calc
    _ = (univ.filter fun i => f i ∈ T).card := by simp [T,f]
    _ = ∑ i ∈ T, (univ.filter fun j => f j = i).card :=
      (sum_card_fiberwise_eq_card_filter univ T f).symm
    _ = _ := sum_congr rfl fun i _ => (eq i).symm

private def Opposite (f y : Gap N t) : Prop :=
  ∃ q : Equiv.Perm (Fin N), ∃ c : Fin N → Fin 4,
    (∀ i, (f i).val+4 < (y (q i)).val ∨ (y (q i)).val+4 < (f i).val) ∧
    (∀ i j, i < j → c i = c j → q j < q i)

private lemma opposite_of_mass (C : Fin (t+1) → Fin 4) (e : Equiv.Perm (Fin (t+1)))
    (far : ∀ i j, C i = C j → i.val+4 < (e j).val ∨ (e j).val+4 < i.val)
    (f y : Gap N t)
    (same : ∀ c, (∑ i ∈ univ.filter (fun j => C j = c), count y (e i)) =
      ∑ i ∈ univ.filter (fun j => C j = c), count f i) :
    Opposite f y := by
  have size (c : Fin 4) :
      (univ.filter fun i => C (f i) = c).card =
      (univ.filter fun i => C (e.symm (y i)) = c).card := by
    rw [color_mass C e y c,same c]
    exact color_mass C (Equiv.refl _) f c
  obtain ⟨q,tag,rev⟩ := reverse_parts (fun i => C (f i))
    (fun i => C (e.symm (y i))) size
  refine ⟨q,fun i => C (f i),?_,rev⟩
  intro i
  simpa only [Equiv.apply_symm_apply] using
    far (f i) (e.symm (y (q i))) (tag i).symm

private lemma code_budget (rp : 0 < R) (kp : 0 < k)
    (big : 1024*k*R*k ≤ t) (nn : t ≤ N) :
    k*(N/(16*k*R)+1) ≤ N/R := by
  apply (Nat.le_div_iff_mul_le rp).mpr
  have scale : 16*k*R ≤ N := calc
    _ ≤ 1024*k*R := Nat.mul_le_mul_right R (Nat.mul_le_mul_right k (by decide))
    _ ≤ 1024*k*R*k := Nat.le_mul_of_pos_right _ kp
    _ ≤ N := big.trans nn
  have paid := Nat.div_mul_le_self N (16*k*R)
  have eq : 16*(k*(N/(16*k*R)+1)*R) = N/(16*k*R)*(16*k*R) + 16*k*R := by ring
  omega

private lemma encode_one (rp : 0 < R) (kp : 0 < k)
    (big : 1024*k*R*k ≤ t) (nn : t ≤ N)
    (C : Fin (t+1) → Fin 4) (e : Equiv.Perm (Fin (t+1)))
    (far : ∀ i j, C i = C j → i.val+4 < (e j).val ∨ (e j).val+4 < i.val)
    (room : ∀ i, t ≤ 8*(univ.filter fun j => C j = C i).card)
    (conv : ∀ i j l, i ≤ j → j ≤ l → C i = C l → C i = C j)
    (f : Gap N t) (b : Fin k → Bool) :
    ∃ z : Gap N t × Fin (t+1) × Fin (t+1), ¬ Thin (N/R) f →
      Tagged (N/(16*k*R)+1) e f b z ∧ Opposite f z.1 := by
  classical
  by_cases small : Thin (N/R) f
  · exact ⟨(f,0,0),fun no => (no small).elim⟩
  unfold Thin at small
  push Not at small
  obtain ⟨h,heavy⟩ := small
  obtain ⟨j,fit,good⟩ := light rp kp big nn C conv room (count f) (weights f) h
  let M := N/(16*k*R)+1
  have budget : k*M ≤ N/R := code_budget rp kp big nn
  have above : M < count f h := ((Nat.le_mul_of_pos_left M kp).trans budget).trans_lt heavy
  let J (l : Fin k) : Fin (t+1) := ⟨j.val+l.val,by omega⟩
  have inj : Function.Injective J := by
    intro l r eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have pale (l : Fin k) : C (J l) = C h ∧ count f (J l) < M := by
    have ok := good (J l) (Nat.le_add_right _ _) (Nat.add_lt_add_left l.isLt _)
    refine ⟨ok.1,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity : 0 < 16*k*R)).mpr ?_)⟩
    rw [Nat.mul_comm]
    exact ok.2
  let S := selected J b
  have cost : S.card*M ≤ count f h := by
    have sz : S.card ≤ k := card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin k))
    exact ((Nat.mul_le_mul_right M sz).trans budget).trans heavy.le
  have color (i : Fin (t+1)) (hi : i ∈ S) : C i = C h := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    exact (pale l).1
  have bit (l : Fin k) : J l ∈ S ↔ b l = true := by
    constructor
    · intro hl
      obtain ⟨r,hr,eq⟩ := mem_image.mp hl
      have rl := inj eq
      subst r
      exact (mem_filter.mp hr).2
    exact fun hl => mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩
  let v (i : Fin (t+1)) := count f i - (if i=h then S.card*M else 0) +
    (if i ∈ S then M else 0)
  have bal (i) : v i + (if i=h then S.card*M else 0) =
      count f i + (if i ∈ S then M else 0) := by
    unfold v
    by_cases eq : i = h
    · subst i
      rw [if_pos rfl]
      omega
    simp only [if_neg eq,Nat.sub_zero,add_zero]
  have tot : ∑ i, v (e.symm i) = N := by
    rw [Equiv.sum_comp e.symm v]
    exact (conservation (count f) v S h M bal univ
      (fun i _ => iff_of_true (mem_univ i) (mem_univ h))).trans (weights f)
  obtain ⟨y,read⟩ := make_gap (fun i => v (e.symm i)) tot
  have undo (i) : count y (e i) = v i := by rw [read,Equiv.symm_apply_apply]
  refine ⟨(y,h,j),fun _ => ⟨⟨J,fun _ => rfl,?_,?_⟩,?_⟩⟩
  · intro l
    change M ≤ count y (e (J l)) ↔ b l = true
    have below := (pale l).2
    have ne : J l ≠ h := by
      intro eq
      rw [eq] at below
      exact below.not_ge above.le
    rw [undo,← bit l]
    unfold v
    rw [if_neg ne]
    by_cases hl : J l ∈ S
    · rw [if_pos hl]; exact iff_of_true (Nat.le_add_left _ _) hl
    · rw [if_neg hl,Nat.sub_zero,add_zero]; exact iff_of_false below.not_ge hl
  · intro i
    change count y (e i) + (if i = h then S.card*M else 0) =
      count f i + (if i ∈ S then M else 0)
    rw [undo]
    exact bal i
  apply opposite_of_mass C e far f y
  intro c
  refine (sum_congr rfl (fun i _ => undo i)).trans ?_
  apply conservation (count f) v S h M bal
  intro i hi
  simp only [mem_filter,mem_univ,true_and,color i hi]

end

end USolid

open Finset USolid UFibre

theorem ulam_profile_redistribution {N t k R : ℕ} (rp : 0 < R) (kp : 0 < k)
    (big : 1024*k*R*k ≤ t) (nn : t ≤ N) (ht : 1000 ≤ t) :
    ∃ P : Gap N t → (Fin k → Bool) → Gap N t × Fin (t+1) × Fin (t+1),
      (∀ f b, ¬ Thin (N/R) f → ∃ q : Equiv.Perm (Fin N), ∃ c : Fin N → Fin 4,
        (∀ i, (f i).val+4 < ((P f b).1 (q i)).val ∨ ((P f b).1 (q i)).val+4 < (f i).val) ∧
        (∀ i j, i < j → c i = c j → q j < q i)) ∧
      (∀ f b g a, ¬ Thin (N/R) f → ¬ Thin (N/R) g → P f b = P g a → f=g ∧ b=a) := by
  classical
  obtain ⟨C,e,far,room,conv⟩ := USolid.turn ht
  choose P hp using USolid.encode_one rp kp big nn C e far room conv
  refine ⟨P,fun f b hf => (hp f b hf).2,?_⟩
  intro f b g a hf hg eq
  have left := (hp f b hf).1
  rw [eq] at left
  exact USolid.decode left (hp g a hg).1
