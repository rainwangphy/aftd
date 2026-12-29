import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedColoredPairProposals
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOnePairsTriples
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# balanced_ef_one_one_five_types

Topic: fair_division   Node: 8acff6373b5d

Provenance: original. Related work: IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. See types.md, experiment 90070 and the reduction of ef1_two_types_arbitrary_values by population residues. Theorems 2 and 3 handle identical valuations or prime-power populations. This result uses the count-vector formulation with identical items within each of t classes and arbitrary preferences across vectors.

Let n be a positive integer, t a natural number and c a vector of t natural item counts. Assume t is at most five, or t is at most six and the total count is divisible by n. Each of the n agents has an arbitrary real valuation on vectors of t natural counts. There exist allocation vectors A indexed by the agents whose coordinate totals equal c and whose sizes differ by at most one between any two agents. Size is the sum of the coordinates. For each ordered pair i,j there are count vectors X and Y coordinatewise bounded by the respective allocation vectors A i and A j, each having size at least its respective allocation size minus one, such that i values X at least as much as Y.
-/

open Finset

theorem balanced_type_token_realization {m : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (c : L → ℕ) (h : ∑ x, c x = m) :
    ∃ f : Fin m → L, ∀ x, (Finset.univ.filter fun z => f z = x).card = c x := by
  let e : Fin m ≃ (Σ x : L, Fin (c x)) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sigma]
    exact h.symm)
  refine ⟨fun z => (e z).1, ?_⟩
  intro x
  let g : Fin (c x) → Fin m := fun i => e.symm ⟨x, i⟩
  have hg : Function.Injective g := by
    intro i j hij
    have he : (⟨x, i⟩ : Σ y : L, Fin (c y)) = ⟨x, j⟩ := e.symm.injective hij
    exact Fin.ext (congrArg (fun p : Σ y : L, Fin (c y) => p.2.val) he)
  have hs : (univ.filter fun z => (e z).1 = x) = univ.image g := by
    ext z
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨_, hz⟩
      obtain ⟨⟨y, i⟩, rfl⟩ := e.symm.surjective z
      rw [e.apply_symm_apply] at hz
      change y = x at hz
      subst y
      exact ⟨i, mem_univ _, rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨mem_univ _, by simp [g]⟩
  rw [hs, card_image_of_injective _ hg, card_univ, Fintype.card_fin]

theorem balanced_type_histogram {n m t : ℕ} (f : Fin m → Fin t) (σ : Fin m → Fin n)
    (x : Fin t) :
    ∑ i : Fin n, ((bundle_of σ i).filter fun z => f z = x).card =
      (Finset.univ.filter fun z => f z = x).card := by
  calc
    _ = ∑ i : Fin n, ((univ.filter fun z => f z = x).filter fun z => σ z = i).card := by
      apply sum_congr rfl
      intro i _
      unfold bundle_of
      rw [Finset.filter_comm]
    _ = _ := by
      simpa using sum_card_fiberwise_eq_card_filter (univ.filter fun z => f z = x) univ σ

open Finset
set_option maxHeartbeats 1500000
namespace Types3290
abbrev V (t : ℕ) := Fin t → ℕ
abbrev Label (t : ℕ) := Option (Option (Fin t))
variable {n t m : ℕ}
def cut (A X : V t) := (∀ a, X a ≤ A a) ∧ (∑ a, A a) ≤ (∑ a, X a) + 1
def valid (c : V t) (v : Fin n → V t → ℝ) :=
  ∃ A : Fin n → V t, (∀ a, ∑ i, A i a = c a) ∧
    (∀ i j, (∑ a, A i a) ≤ (∑ a, A j a) + 1) ∧
    ∀ i j, ∃ X Y, cut (A i) X ∧ cut (A j) Y ∧ v i Y ≤ v i X

lemma floor (u : V t → ℝ) (A : V t) :
    ∃ r : ℝ, (∀ X, cut A X → r ≤ u X) ∧ ∃ X, cut A X ∧ r = u X := by
  classical
  let F := (Fintype.piFinset fun a => range (A a + 1)).filter (cut A)
  have mem (X : V t) : X ∈ F ↔ cut A X := by
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun a => mem_range.mpr (Nat.lt_succ_of_le (h.1 a)),h⟩⟩
  obtain ⟨Y,hy,mn⟩ := exists_min_image F u ⟨A,(mem A).mpr ⟨fun _ => le_rfl,by omega⟩⟩
  exact ⟨_,fun X h => mn X ((mem X).mpr h),Y,(mem Y).mp hy,rfl⟩

def point (x : Label t) (a : Fin t) := if x = some (some a) then 1 else 0
def occ {L : Type} [DecidableEq L] (x y l : L) : ℕ :=
  (if x = l then 1 else 0) + if y = l then 1 else 0
def row (b : V t) (dual : Bool) (x y : Label t) (a : Fin t) :=
  if dual then b a - (point x a + point y a) else b a + (point x a + point y a)

lemma small (x : Label t) : (∑ a, point x a) ≤ 1 := by
  rcases x with _|(_|j) <;> simp [point]

lemma step (b : V t) (dual : Bool) (x y z : Label t) :
    cut (row b dual x y) (fun a => min (row b dual x y a) (row b dual x z a)) := by
  refine ⟨fun _ => min_le_left _ _,?_⟩
  let r := if dual then z else y
  have le (a : Fin t) (_ : a ∈ univ) : row b dual x y a ≤
      min (row b dual x y a) (row b dual x z a) + point r a := by
    cases dual <;> simp only [row,r,Bool.false_eq_true,if_false,if_true] <;> omega
  have h := sum_le_sum le
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_left (small r) _)

lemma cap {L : Type} [DecidableEq L] {x y : L} (ne : x ≠ y) (a : L) :
    occ x y a ≤ 1 := by
  unfold occ
  split <;> split <;> simp_all

lemma counts {L : Type} [DecidableEq L] (f : Fin (2*n) → L) (X Y : Fin n → Fin (2*n))
    (bij : Function.Bijective (Sum.elim X Y)) (l : L) :
    (∑ i, occ (f (X i)) (f (Y i)) l) = (univ.filter fun x => f x = l).card := by
  let e := Equiv.ofBijective _ bij
  have eq := Equiv.sum_comp e (fun x => if f x = l then 1 else (0 : ℕ))
  rw [Fintype.sum_sum_type] at eq
  simpa only [e,Equiv.ofBijective_apply,Sum.elim_inl,Sum.elim_inr,occ,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul,mul_one] using eq

lemma rowcount (x y : Label t) :
    occ x y none + occ x y (some none) + (∑ a, (point x a + point y a)) = 2 := by
  rcases x with _|(_|j) <;> rcases y with _|(_|i) <;> simp [occ,point,sum_add_distrib]

lemma uniform (N D : Fin n → ℕ) (r : ℕ)
    (nle : ∀ i, N i ≤ 1) (dle : ∀ i, D i ≤ 1)
    (ns : ∑ i, N i = min n (2*n-r)) (ds : ∑ i, D i = n-r)
    (i j : Fin n) : N j + D j ≤ N i + D i + 1 := by
  by_cases sm : r ≤ n
  · have yes : N i = 1 := by
      by_contra h
      have lt : ∑ l, N l < ∑ _ : Fin n, 1 :=
        sum_lt_sum (fun l _ => nle l) ⟨i,mem_univ _,lt_of_le_of_ne (nle i) h⟩
      simp only [ns,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at lt
      omega
    have := nle j
    have := dle j
    omega
  have l : D j ≤ ∑ l, D l := single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have := nle j
  omega


lemma pair_layout (hn : 0 < n) (b c : V t) (dual : Bool)
    (few : ∀ a, c a ≤ n) (tot : (∑ a, c a) ≤ 2*n)
    (v : Fin n → V t → ℝ) :
    ∃ R : Fin n → V t,
      (∀ i a, R i a ≤ 1) ∧ (∀ a, ∑ i, R i a = c a) ∧
      (∀ i j, (∑ a, R i a) ≤ (∑ a, R j a) + 1) ∧
      let A := fun i a => if dual then b a - R i a else b a + R i a
      ∀ i j, ∃ X Y, cut (A i) X ∧ cut (A j) Y ∧ v i Y ≤ v i X := by
  classical
  let r := ∑ a, c a
  let q : Label t → ℕ
    | none => min n (2*n-r)
    | some none => n-r
    | some (some a) => c a
  have qsum : ∑ l, q l = 2*n := by
    rw [Fintype.sum_option,Fintype.sum_option]
    change min n (2*n-r) + (n-r + r) = 2*n
    unfold r
    omega
  obtain ⟨f,hf⟩ := balanced_type_token_realization q qsum
  have bound (l : Label t) : (univ.filter fun x => f x = l).card ≤ n := by
    rw [hf]
    rcases l with _|(_|a)
    · exact min_le_left _ _
    · exact Nat.sub_le _ _
    exact few a
  choose w hw using fun i => Types3290.floor (v i)
  let p := fun i x y => w i (row b dual (f x) (f y))
  have sym (i x y) : p i x y = p i y x := by
    suffices row b dual (f x) (f y) = row b dual (f y) (f x) by unfold p; rw [this]
    funext a
    unfold row
    rw [add_comm (point (f x) a)]
  obtain ⟨X,Y,bij,ne,mx⟩ := balanced_colored_pair_proposals n hn (Fintype.card_fin _) f bound p sym
  let N := fun i => occ (f (X i)) (f (Y i)) none
  let D := fun i => occ (f (X i)) (f (Y i)) (some none)
  let R := fun i a => point (f (X i)) a + point (f (Y i)) a
  have eq (l : Label t) := (counts f X Y bij l).trans (hf l)
  refine ⟨R,fun i a => cap (ne i) (some (some a)),fun a => eq (some (some a)),?_,?_⟩
  · intro i j
    have bal := uniform N D r (fun l => cap (ne l) _) (fun l => cap (ne l) _)
      (eq none) (eq (some none)) i j
    have cnt (l) : N l + D l + (∑ a, R l a) = 2 := rowcount _ _
    have := cnt i
    have := cnt j
    omega
  intro A i j
  obtain ⟨z,_,le⟩ := mx i
  obtain ⟨V',cut',eq'⟩ := (hw i (row b dual (f (X j)) (f (Y j)))).2
  have own := step b dual (f (X i)) (f (Y i)) (f z)
  have alt := step b dual (f (X i)) (f z) (f (Y i))
  rw [show (fun a => min (row b dual (f (X i)) (f z) a) (row b dual (f (X i)) (f (Y i)) a)) =
      (fun a => min (row b dual (f (X i)) (f (Y i)) a) (row b dual (f (X i)) (f z) a)) from
        funext (fun _ => min_comm _ _)] at alt
  exact ⟨_,V',own,cut',eq'.symm.le.trans ((le j).trans ((hw i _).1 _ alt))⟩

lemma surplus (hn : 0 < n) (c b d : V t) (v : Fin n → V t → ℝ)
    (eq : ∀ a, n * b a + d a = c a) (few : ∀ a, d a ≤ n)
    (tot : (∑ a, d a) ≤ 2*n) : valid c v := by
  obtain ⟨R,_,sum,bal,ef⟩ := pair_layout hn b d false few tot v
  refine ⟨fun i a => b a + R i a,?_,?_,ef⟩
  · intro a
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum] using
      (show (∑ _i : Fin n, b a) + (∑ i, R i a) = c a by
        simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum] using eq a)
  intro i j
  rw [sum_add_distrib,sum_add_distrib]
  have := bal i j
  omega

lemma deficit (hn : 0 < n) (c b d : V t) (v : Fin n → V t → ℝ)
    (eq : ∀ a, c a + d a = n * b a) (few : ∀ a, d a ≤ n)
    (tot : (∑ a, d a) ≤ 2*n) : valid c v := by
  obtain ⟨R,cap',sum,bal,ef⟩ := pair_layout hn b d true few tot v
  let A := fun i a => b a - R i a
  have split (i a) : A i a + R i a = b a := by
    have vv := cap' i a
    by_cases h : 0 < b a
    · exact Nat.sub_add_cancel (by omega)
    have z : b a = 0 := by omega
    have l : R i a ≤ ∑ j, R j a := single_le_sum (f := fun j => R j a)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [sum] at l
    have e := eq a
    rw [z,mul_zero] at e
    unfold A
    omega
  refine ⟨A,?_,?_,ef⟩
  · intro a
    have e : (∑ i, (A i a + R i a)) = ∑ _i : Fin n, b a :=
      sum_congr rfl (fun i _ => split i a)
    rw [sum_add_distrib,sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
    have := eq a
    omega
  intro i j
  have len (l) : (∑ a, A l a) + (∑ a, R l a) = ∑ a, b a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun a _ => split l a)
  have := bal j i
  have := len i
  have := len j
  omega


def hist (f : Fin m → Fin t) (S : Finset (Fin m)) : V t :=
  fun a => (S.filter fun z => f z = a).card

lemma size (f : Fin m → Fin t) (S : Finset (Fin m)) : ∑ a, hist f S a = S.card := by
  simpa [hist] using sum_card_fiberwise_eq_card_filter S univ f

lemma liftcut (f : Fin m → Fin t) (b : V t) (S X : Finset (Fin m))
    (sub : X ⊆ S) (le : X.card ≤ 1) :
    cut (fun a => b a + hist f S a) (fun a => b a + hist f (S \ X) a) := by
  refine ⟨fun a => Nat.add_le_add_left (card_le_card
    (filter_subset_filter _ sdiff_subset)) _,?_⟩
  rw [sum_add_distrib,sum_add_distrib,size,size,card_sdiff_of_subset sub]
  omega

lemma triples (c b d : V t) (v : Fin n → V t → ℝ)
    (eq : ∀ a, n * b a + d a = c a)
    (lo : 2*n < ∑ a, d a) (hi : (∑ a, d a) ≤ 3*n) : valid c v := by
  let m := ∑ a, d a
  obtain ⟨f,hf⟩ := balanced_type_token_realization (m := m) d rfl
  let u := fun i S => v i (fun a => b a + hist f S a)
  obtain ⟨σ,hσ,fair⟩ := balanced_ef_one_one_pairs_triples n m lo hi u
  let A := fun i a => b a + hist f (bundle_of σ i) a
  refine ⟨A,?_,?_,?_⟩
  · intro a
    have sum : ∑ i, hist f (bundle_of σ i) a = d a :=
      (balanced_type_histogram f σ a).trans (hf a)
    unfold A
    rw [sum_add_distrib,sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,eq]
  · intro i j
    unfold A
    rw [sum_add_distrib,sum_add_distrib,size,size]
    have := hσ i
    have := hσ j
    omega
  intro i j
  obtain ⟨X,xs,Y,ys,x,y,good⟩ := fair i j
  exact ⟨_,_,liftcut f b _ X xs x,liftcut f b _ Y ys y,good⟩

lemma reduce (hn : 0 < n) (c : V t) (v : Fin n → V t → ℝ)
    (h : (∑ a, c a % n) ≤ 3*n ∨ t*n ≤ (∑ a, c a % n) + 2*n) : valid c v := by
  let b := fun a => c a / n
  let d := fun a => c a % n
  have eq (a) : n * b a + d a = c a := Nat.div_add_mod _ _
  have few (a) : d a ≤ n := (Nat.mod_lt _ hn).le
  by_cases lo : (∑ a, d a) ≤ 2*n
  · exact surplus hn c b d v eq few lo
  by_cases hi : (∑ a, d a) ≤ 3*n
  · exact triples c b d v eq (lt_of_not_ge lo) hi
  have big : t*n ≤ (∑ a, d a) + 2*n := h.resolve_left hi
  refine deficit hn c (fun a => b a + 1) (fun a => n - d a) v ?_ (fun _ => Nat.sub_le _ _) ?_
  · intro a
    rw [mul_add,mul_one]
    have := eq a
    have := few a
    omega
  have sum : ∑ a, (n - d a + d a) = ∑ _a : Fin t, n :=
    sum_congr rfl (fun a _ => Nat.sub_add_cancel (few a))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
  omega
end Types3290

theorem balanced_ef_one_one_five_types {n t : ℕ} (hn : 0 < n)
    (c : Fin t → ℕ) (ht : t ≤ 5 ∨ (t ≤ 6 ∧ n ∣ ∑ a, c a))
    (v : Fin n → (Fin t → ℕ) → ℝ) :
    ∃ A : Fin n → Fin t → ℕ, (∀ a, ∑ i, A i a = c a) ∧
    (∀ i j, (∑ a, A i a) ≤ (∑ a, A j a) + 1) ∧
    ∀ i j, ∃ X Y : Fin t → ℕ,
      ((∀ a, X a ≤ A i a) ∧ (∑ a, A i a) ≤ (∑ a, X a) + 1) ∧
      ((∀ a, Y a ≤ A j a) ∧ (∑ a, A j a) ≤ (∑ a, Y a) + 1) ∧ v i Y ≤ v i X := by
  apply Types3290.reduce hn c v
  by_cases lo : (∑ a, c a % n) ≤ 3*n
  · exact .inl lo
  right
  rcases ht with le|⟨le,h⟩
  · have := Nat.mul_le_mul_right n le
    omega
  have eq : (∑ a, c a) = n * (∑ a, c a / n) + (∑ a, c a % n) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun a _ => (Nat.div_add_mod (c a) n).symm)
  have div : n ∣ (∑ a, c a % n) := by
    rw [eq] at h
    exact (Nat.dvd_add_right (dvd_mul_right n _)).mp h
  obtain ⟨x,hx⟩ := div
  have four : 4 ≤ x := by
    by_contra! hsmall
    have := Nat.mul_le_mul_left n (show x ≤ 3 by omega)
    rw [mul_comm n 3] at this
    omega
  have mul := Nat.mul_le_mul_left n four
  rw [mul_comm n 4] at mul
  have := Nat.mul_le_mul_right n le
  omega
