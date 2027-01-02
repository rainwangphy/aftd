import AFTD.Prelude
import AFTD.Kb.Tcs.UlamWalkConflictCut
import AFTD.Kb.Tcs.UlamLocalResamplingWalk
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_disjoint_walk_majorant

Topic: combinatorics   Node: c41535a911b3

Provenance: helper lemma. IN-3959, for ulam_three_regular_slices at OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/history-3959.md and unified-3959.md.

Run the uniform stationary walk of ulam_local_resampling_walk for n steps at b≥0 with 2b times the block count at most one. Assume nonempty local blocks of size at most d with weights in [0,1], site and strict conditional loads at most a≥0, and sum of expected weights Λ. Set t=nb. For an integer H≥0 and a unit interval test on the two endpoints, its expectation is at most 5t²·2^d aΛ + 2tΛ/(H+1) plus K_H times a sum over collections D of at most H distinct pairwise disjoint blocks, including the empty collection. Draw independent uniform x,y and test x against x with the union of D replaced by y. For each block in D multiply by the sum of its weights at x and y and its expected weight. Average the product. Here K_0=1 and K_(i+1)=1+6t(i+1)K_i.
-/

set_option maxHeartbeats 1800000
namespace UPath
open Finset UFilter UFans
open scoped BigOperators
noncomputable section

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  {B S : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ} {b t v : ℝ} {U : Finset ι} {f : (ι → A) → ℝ}

def ends (c : Finset ι → (ι → A) → ℝ) (f : (ι → A) → ℝ) (S : Finset (Finset ι))
    (x : ι → A) : ℝ :=
  𝔼 y, (∏ T ∈ S, (UFilter.rate c T x + c T y)) * f (mix (S.biUnion id) y x)

omit [Fintype ι] [Fintype A] [Nonempty A] in
private lemma ep_keep (hc : Local B c) {T V : Finset ι} (ht : T ∈ B)
    (hd : Disjoint T V) (z x : ι → A) : c T (mix V z x) = c T x := by
  have e : mix T (mix V z x) x = x := by
    funext i
    by_cases hi : i ∈ T
    · have ni : i ∉ V := fun hv => disjoint_left.mp hd hi hv
      simp [mix, hi, ni]
    simp [mix, hi]
  rw [← (hc T ht).2.2 (mix V z x) x, e]

omit [Nonempty A] in
private lemma ep_pos (hc : Local B c) {T : Finset ι} (ht : T ∈ B) (x y : ι → A) :
    0 ≤ UFilter.rate c T x + c T y :=
  add_nonneg (add_nonneg ((hc T ht).2.1 x).1
    (expect_nonneg fun u _ => ((hc T ht).2.1 u).1)) ((hc T ht).2.1 y).1

private lemma ep_repeat (hc : Local B c) (f : (ι → A) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ss : S ⊆ B) (dis : ∀ T ∈ S, ∀ U ∈ S, T ≠ U → Disjoint T U)
    {V : Finset ι} (hv : V ∈ S) (x : ι → A) :
    accept c V (ends c f S) x ≤ 3 * ends c f S x := by
  let g := fun y => (∏ T ∈ S.erase V, (UFilter.rate c T x + c T y)) * f (mix (S.biUnion id) y x)
  have nn (y) : 0 ≤ g y :=
    mul_nonneg (prod_nonneg fun T ht => ep_pos hc (ss (mem_erase.mp ht).2) x y) (hf _)
  have lower : UFilter.rate c V x * (𝔼 y, g y) ≤ ends c f S x := by
    rw [mul_expect, ends]
    refine expect_le_expect fun y _ => ?_
    rw [← mul_prod_erase S _ hv, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ((hc V (ss hv)).2.1 y).1) (nn y)
  have upper (z : ι → A) : ends c f S (mix V z x) ≤ 3 * (𝔼 y, g y) := by
    rw [ends, mul_expect]
    refine expect_le_expect fun y _ => ?_
    have fixed : mix (S.biUnion id) y (mix V z x) = mix (S.biUnion id) y x := by
      funext i
      by_cases hi : i ∈ S.biUnion id
      · simp only [mix, if_pos hi]
      have ni : i ∉ V := fun h => hi (mem_biUnion.mpr ⟨V,hv,h⟩)
      simp only [mix, if_neg hi, if_neg ni]
    have other : (∏ T ∈ S.erase V, (UFilter.rate c T (mix V z x) + c T y)) =
        ∏ T ∈ S.erase V, (UFilter.rate c T x + c T y) := by
      refine prod_congr rfl fun T ht => ?_
      obtain ⟨ne, hT⟩ := mem_erase.mp ht
      unfold UFilter.rate
      rw [ep_keep hc (ss hT) (dis T hT V hv ne) z x]
    have bound : UFilter.rate c V (mix V z x) + c V y ≤ 3 := by
      have h := (hc V (ss hv)).2.1
      have hm : (𝔼 u, c V u) ≤ 1 := expect_le univ_nonempty fun u _ => (h u).2
      exact (add_le_add (add_le_add (h (mix V z x)).2 hm) (h y).2).trans (by norm_num)
    rw [← mul_prod_erase S _ hv, mul_assoc, other, fixed]
    exact mul_le_mul_of_nonneg_right bound (nn y)
  calc
    _ ≤ 𝔼 z, (c V x + c V z) * (3 * (𝔼 y, g y)) :=
      expect_le_expect fun z _ => mul_le_mul_of_nonneg_left (upper z)
        (add_nonneg ((hc V (ss hv)).2.1 x).1 ((hc V (ss hv)).2.1 z).1)
    _ = 3 * (UFilter.rate c V x * (𝔼 y, g y)) := by
      rw [← expect_mul, expect_add_distrib, Fintype.expect_const, UFilter.rate, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by norm_num)

private lemma ep_fresh (hc : Local B c) (f : (ι → A) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ss : S ⊆ B) {V : Finset ι} (vB : V ∈ B) (hv : V ∉ S)
    (sep : ∀ T ∈ S, Disjoint T V) (x : ι → A) :
    accept c V (ends c f S) x ≤ ends c f (insert V S) x := by
  let F := fun y => (∏ T ∈ insert V S, (UFilter.rate c T x + c T y)) *
    f (mix ((insert V S).biUnion id) y x)
  change _ ≤ 𝔼 u, F u
  rw [← avmix V F, accept]
  refine expect_le_expect fun z _ => ?_
  rw [ends, mul_expect]
  refine expect_le_expect fun y _ => ?_
  have finalState : mix ((insert V S).biUnion id) (mix V z y) x =
      mix (S.biUnion id) y (mix V z x) := by
    rw [biUnion_insert]
    change mix (V ∪ S.biUnion id) (mix V z y) x = mix (S.biUnion id) y (mix V z x)
    funext i
    by_cases hi : i ∈ S.biUnion id
    · obtain ⟨T,ht,hT⟩ := mem_biUnion.mp hi
      have ni : i ∉ V := fun h => disjoint_left.mp (sep T ht) hT h
      have hu : i ∈ V ∪ S.biUnion id := mem_union_right _ hi
      simp only [mix, if_pos hi, if_pos hu, if_neg ni]
    by_cases vi : i ∈ V
    · have hu : i ∈ V ∪ S.biUnion id := mem_union_left _ vi
      simp only [mix, if_neg hi, if_pos vi, if_pos hu]
    have hu : i ∉ V ∪ S.biUnion id := fun h => (mem_union.mp h).elim vi hi
    simp only [mix, if_neg hi, if_neg vi, if_neg hu]
  have other : (∏ T ∈ S, (UFilter.rate c T x + c T (mix V z y))) =
      ∏ T ∈ S, (UFilter.rate c T (mix V z x) + c T y) := by
    refine prod_congr rfl fun T ht => ?_
    unfold UFilter.rate
    rw [ep_keep hc (ss ht) (sep T ht) z y, ep_keep hc (ss ht) (sep T ht) z x]
  have first : c V x + c V z ≤ UFilter.rate c V x + c V z :=
    add_le_add (le_add_of_nonneg_right
      (expect_nonneg fun u _ => ((hc V vB).2.1 u).1)) le_rfl
  unfold F
  rw [prod_insert hv, (hc V vB).2.2 z y, other, finalState, mul_assoc]
  exact mul_le_mul_of_nonneg_right first
    (mul_nonneg (prod_nonneg fun T ht => ep_pos hc (ss ht) (mix V z x) y) (hf _))

lemma add_edge (hc : Local B c) (f : (ι → A) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ss : S ⊆ B) (dis : ∀ T ∈ S, ∀ U ∈ S, T ≠ U → Disjoint T U)
    {V : Finset ι} (vB : V ∈ B) (new : yes S V) (x : ι → A) :
    accept c V (ends c f S) x ≤ 3 * ends c f (insert V S) x := by
  by_cases hv : V ∈ S
  · rw [insert_eq_of_mem hv]
    exact ep_repeat hc f hf ss dis hv x
  have sep (T) (ht : T ∈ S) : Disjoint T V := by
    by_contra h
    exact new T ht ⟨fun e => hv (e ▸ ht), h⟩
  have sub : insert V S ⊆ B := insert_subset_iff.mpr ⟨vB,ss⟩
  have nn : 0 ≤ ends c f (insert V S) x :=
    expect_nonneg fun y _ => mul_nonneg
      (prod_nonneg fun T ht => ep_pos hc (sub ht) x y) (hf _)
  exact (ep_fresh hc f hf ss vB hv sep x).trans (by linarith only [nn])


def family (B S : Finset (Finset ι)) (h : ℕ) : Finset (Finset (Finset ι)) :=
  B.powerset.filter fun D => D.card ≤ h ∧
    (∀ U ∈ D, yes D U) ∧ ∀ U ∈ D, yes S U

lemma in_family {h : ℕ} {D : Finset (Finset ι)} :
    D ∈ family B S h ↔ D ⊆ B ∧ D.card ≤ h ∧ (∀ U ∈ D, yes D U) ∧ ∀ U ∈ D, yes S U := by
  simp only [family,mem_filter,mem_powerset]

lemma add_in {h : ℕ} {D : Finset (Finset ι)} (hU : U ∈ B) (ok : yes S U)
    (hD : D ∈ family B (insert U S) h) :
    yes D U ∧ insert U D ∈ family B S (h+1) := by
  obtain ⟨db,dc,dd,ds⟩ := in_family.mp hD
  have ort (V) (hv : V ∈ D) : ¬ clash U V := ds V hv U (mem_insert_self _ _)
  have du : yes D U := by
    intro V hv bad
    exact ort V hv ⟨bad.1.symm,fun e => bad.2 e.symm⟩
  refine ⟨du,in_family.mpr ⟨insert_subset_iff.mpr ⟨hU,db⟩,?_,?_,?_⟩⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right dc _)
  · intro V hv W hw
    rcases mem_insert.mp hv with rfl|v
    · rcases mem_insert.mp hw with rfl|w
      · exact fun h => h.1 rfl
      exact du _ w
    rcases mem_insert.mp hw with rfl|w
    · exact ort _ v
    exact dd V v W w
  intro V hv
  rcases mem_insert.mp hv with rfl|v
  · exact ok
  exact fun W hw => ds V v W (mem_insert_of_mem hw)

lemma double {X : Type} [DecidableEq X] (d e : Finset (Finset X)) (u : X)
    (incl : ∀ t ∈ d, insert u t ∈ e) (g : Finset X → ℝ) (ng : ∀ s ∈ e, 0 ≤ g s) :
    (∑ t ∈ d, g (insert u t)) ≤ 2 * ∑ s ∈ e, if u ∈ s then g s else 0 := by
  classical
  calc
    _ = ∑ t ∈ d, ∑ s ∈ e, if insert u t = s then g s else 0 := by
      exact sum_congr rfl fun t ht => by simp [incl t ht]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun s hs => ?_
      by_cases us : u ∈ s
      · rw [if_pos us, ← sum_filter, sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (ng s hs)
        have sub : d.filter (fun t => insert u t = s) ⊆ ({s,s.erase u} : Finset (Finset X)) := by
          intro t ht
          have eq := (mem_filter.mp ht).2
          by_cases ut : u ∈ t
          · exact mem_insert.mpr (Or.inl (by simpa [ut] using eq))
          exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [←eq,erase_insert ut])))
        have b : (({s,s.erase u} : Finset (Finset X))).card ≤ 2 :=
          (card_insert_le _ _).trans (by simp)
        exact_mod_cast (card_le_card sub).trans b
      have ne (t : Finset X) : insert u t ≠ s := by
        rintro rfl
        exact us (mem_insert_self _ _)
      simp [us,ne]

lemma sizes {h : ℕ} (B S : Finset (Finset ι)) (g : Finset (Finset ι) → ℝ)
    (ng : ∀ D ∈ family B S h, 0 ≤ g D) :
    (∑ U ∈ B, ∑ D ∈ family B S h, if U ∈ D then g D else 0) ≤
      h * ∑ D ∈ family B S h, g D := by
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun D hd => ?_
  have d := in_family.mp hd
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (ng D hd)
  exact (card_le_card (show B.filter (fun U => U ∈ D) ⊆ D from fun _ h => (mem_filter.mp h).2)).trans
    d.2.1

def factor (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | h+1 => 1 + t * (factor t h * 3 * 2 * (↑(h+1:ℕ):ℝ))

lemma factor_pos (ht : 0 ≤ t) (h : ℕ) : 0 ≤ factor t h := by
  induction h with
  | zero => exact zero_le_one
  | succ h ih => rw [factor]; positivity

lemma ep_nonneg (hc : Local B c) (hf : ∀ x, 0 ≤ f x) {D : Finset (Finset ι)} (db : D ⊆ B)
    (x) : 0 ≤ ends c f D x :=
  expect_nonneg fun y _ => mul_nonneg (prod_nonneg fun T ht =>
    add_nonneg (rate_pos hc (db ht) x) ((hc T (db ht)).2.1 y).1) (hf _)

lemma singleton_cost (hc : Local B c) (hf : ∀ x, 0 ≤ f x) (h : ℕ) (S : Finset (Finset ι)) (x) :
    f x ≤ ∑ D ∈ family B S h, ends c f D x := by
  have z : (∅ : Finset (Finset ι)) ∈ family B S h := in_family.mpr (by simp)
  have n := single_le_sum (f := fun D => ends c f D x)
    (fun D hd => ep_nonneg hc hf (in_family.mp hd).1 x) z
  have m (y : ι → A) : mix ∅ y x = x := by funext; simp [mix]
  have e : ends c f ∅ x = f x := by simp [ends,m]
  exact e.symm.le.trans n


lemma eval_paths (hc : Local B c) (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t)
    (h : ℕ) (S : Finset (Finset ι)) (x) :
    paths B c f t h S x ≤ factor t h * ∑ D ∈ family B S h, ends c f D x := by
  induction h generalizing S x with
  | zero =>
    rw [paths,factor,one_mul]
    exact singleton_cost hc hf 0 S x
  | succ h ih =>
    let g := fun D => ends c f D x
    have ng (D) (hd : D ∈ family B S (h+1)) := ep_nonneg hc hf (in_family.mp hd).1 x
    have nt := factor_pos ht h
    have step (U) (hU : U ∈ B) :
        (if yes S U then accept c U (paths B c f t h (insert U S)) x else 0) ≤
        factor t h * 3 * 2 * ∑ D ∈ family B S (h+1), if U ∈ D then g D else 0 := by
      split
      next ok =>
        let L := family B (insert U S) h
        have incl (D) (hd : D ∈ L) := add_in hU ok hd
        refine (ac_mono hc hU x (ih (insert U S))).trans ?_
        have eq : accept c U (fun y => factor t h * ∑ D ∈ L, ends c f D y) x =
            factor t h * ∑ D ∈ L, accept c U (ends c f D) x := by
          simp only [accept,mul_sum,expect_sum_comm]
          refine sum_congr rfl fun D _ => ?_
          rw [mul_expect]
          exact expect_congr rfl fun y _ => by ring
        rw [eq]
        have major (D) (hd : D ∈ L) : accept c U (ends c f D) x ≤ 3 * g (insert U D) := by
          have d := in_family.mp hd
          apply add_edge hc f hf d.1 _ hU (incl D hd).1 x
          intro V hv W hw ne
          by_contra hn
          exact d.2.2.1 W hw V hv ⟨ne,hn⟩
        simp only [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((sum_le_sum major).trans ?_) nt
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (double L _ U (fun D hd => (incl D hd).2) g ng)
          (by norm_num)
      next =>
        exact mul_nonneg (by positivity) (sum_nonneg fun D hd => path_ite (ng D hd) le_rfl)
    have bound := sum_le_sum step
    rw [← mul_sum] at bound
    have a := bound.trans (mul_le_mul_of_nonneg_left (sizes B S g ng) (by positivity))
    refine (add_le_add (singleton_cost hc hf (h+1) S x)
      (mul_le_mul_of_nonneg_left a ht)).trans ?_
    rw [factor]
    unfold g
    exact le_of_eq (by ring)

end
end UPath

open scoped BigOperators

theorem ulam_disjoint_walk_majorant {ι A : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    {a b : ℝ} {d : ℕ} (hc : UFilter.Local B c) (hl : UFilter.Load B c d a) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1) {F : (ι → A) → (ι → A) → ℝ}
    (hf : ∀ x y, 0 ≤ F x y ∧ F x y ≤ 1) (n H : ℕ) :
    (𝔼 x, UFilter.walk B c b (F x) n x) ≤
      UPath.factor (n*b) H * (∑ D ∈ UPath.family B ∅ H, 𝔼 x, UPath.ends c (F x) D x) +
        (((n:ℝ)*b)^2 * (5 * 2^d * a * ∑ T ∈ B, 𝔼 x, c T x) +
         2*((n:ℝ)*b)*(1/((H:ℝ)+1))*(∑ T ∈ B, 𝔼 x, c T x)) := by
  refine (UPath.cut hc hb hb' hf n H).trans (add_le_add ?_ (add_le_add ?_ le_rfl))
  · rw [← Finset.expect_sum_comm, Finset.mul_expect]
    exact Finset.expect_le_expect fun x _ =>
      UPath.eval_paths hc (fun y => (hf x y).1) (by positivity) H ∅ x
  exact mul_le_mul_of_nonneg_left (UPath.pairs_small hc hl ha) (sq_nonneg _)
