import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingThreeFourFaceSources
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V

/-!
# no_clash_teaching_three_face_all_masks

Topic: learning   Node: 5e500ea789a7

Provenance: helper lemma. OP-3946, structural step for no_clash_teaching_critical_syndrome_size_le_seven

In dimension 2p+1 with positive p, take a critical-density binary class of density at least (2p+1)/(2p+2), with a no-clash assignment of at most p coordinates on each member. For any face of dimension at most three wholly in the class, every subset of the free coordinates is the intersection of exactly one vertex’s teaching set with the free coordinates.
-/

open Finset StablePuncture NCTriple
namespace NCProjection
open scoped Classical
variable {X : Type*} [Fintype X] {H : Set (Word X)} {T : Word X → Finset X}

lemma coeff (n p q k : ℕ) (hn : n=2*p+1) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    (q*n+q)*n.choose k = (q*n)*(p+1).choose k*2^k := by
  subst n
  interval_cases k
  · simp only [Nat.choose_one_right]; ring
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  calc
    _ = (q*(2*p+1)+q)*(Nat.factorial 2 * (2*p+1).choose 2) := by
      norm_num [Nat.factorial]; ring
    _ = q*(2*p+1)*(Nat.factorial 2 * (p+1).choose 2)*4 := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose,← Nat.descFactorial_eq_factorial_mul_choose]
      simp [Nat.descFactorial_succ]
      ring
    _ = _ := by norm_num [Nat.factorial]; ring

lemma small (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p) (S : Finset X) (v : Word X)
    (hS : 1 ≤ S.card) (hs : S.card ≤ 2) :
    ∃ w ∈ H, On w v S ∧ ∀ i ∈ S, i ∉ T w := by
  let F (w : Word X) := if w ∈ H then (univ \ T w) else (∅ : Finset X)
  let P := flags S.card F
  have mem {w : Word X} {R : Finset X} (h : (w,R) ∈ P) :
      w ∈ H ∧ R.card = S.card ∧ ∀ i ∈ R, i ∉ T w := by
    obtain ⟨inc,sz⟩ := mem_flags.mp h
    by_cases hw : w ∈ H
    · rw [show F w = univ \ T w from if_pos hw] at inc
      exact ⟨hw,sz,fun i hi => (mem_sdiff.mp (inc hi)).2⟩
    rw [show F w = ∅ from if_neg hw] at inc
    have := card_le_card inc
    rw [card_empty] at this
    omega
  have lower : H.ncard * (p+1).choose S.card ≤ P.card := by
    have le (w : Word X) (_ : w ∈ univ) :
        (if w ∈ H then (p+1).choose S.card else 0) ≤ (F w).card.choose S.card := by
      by_cases hw : w ∈ H
      · simp only [F,if_pos hw,card_sdiff_of_subset (subset_univ _),card_univ]
        have := ht w hw
        apply Nat.choose_le_choose
        omega
      simp [hw]
    have h := sum_le_sum le
    rw [← sum_filter,sum_const,smul_eq_mul,filtered H] at h
    unfold P
    rw [size_flags]
    exact h
  have dis : Set.PairwiseDisjoint (↑P : Set (Flag X)) cloud := by
    rintro ⟨w,R⟩ ha ⟨z,U⟩ hb hne
    rw [Function.onFun,disjoint_left]
    rintro ⟨x,V⟩ hax hbx
    obtain ⟨eq1,hw⟩ := mem_cloud.mp hax
    obtain ⟨eq2,hz⟩ := mem_cloud.mp hbx
    subst R; subst U
    obtain ⟨a,_,aa⟩ := mem ha
    obtain ⟨b,_,bb⟩ := mem hb
    obtain ⟨i,h,ne⟩ := G.nc _ a _ b (fun e => hne (by rw [e]))
    by_cases h' : i ∈ V
    · exact h.elim (aa i h') (bb i h')
    exact ne (hw.sym.trans hz i h')
  have sub : P.biUnion cloud ⊆ allFlags S.card := by
    rintro ⟨x,V⟩ he
    obtain ⟨⟨w,R⟩,h,hx⟩ := mem_biUnion.mp he
    exact mem_allFlags.mpr (by rw [(mem_cloud.mp hx).1]; exact (mem h).2.1)
  have eq : P.biUnion cloud = allFlags S.card := by
    apply eq_of_subset_of_card_le sub
    rw [card_biUnion dis,count_flags H]
    calc
      _ = H.ncard * (p+1).choose S.card * 2^S.card := by
        rw [countH G]; exact coeff _ _ _ _ hn hS hs
      _ ≤ P.card * 2^S.card := Nat.mul_le_mul_right _ lower
      _ = ∑ x ∈ P, (cloud x).card := by
        rw [← show ∑ _ ∈ P, 2^S.card = P.card*2^S.card by rw [sum_const,smul_eq_mul]]
        refine sum_congr rfl ?_
        rintro ⟨w,R⟩ h
        rw [cloud_card]
        exact congrArg (fun k : ℕ => 2^k) (mem h).2.1.symm
  obtain ⟨⟨w,R⟩,hw,ha⟩ := mem_biUnion.mp (show (v,S) ∈ P.biUnion cloud by rw [eq];simp)
  obtain ⟨rfl,h⟩ := mem_cloud.mp ha
  exact ⟨w,(mem hw).1,h.sym,(mem hw).2.2⟩

def full (H : Set (Word X)) (S : Finset X) (v : Word X) : Prop :=
  ∀ w, On w v S → w ∈ H

def agrees (T : Word X → Finset X) (R S : Finset X) (w : Word X) : Prop :=
  ∀ k ∈ S, (k ∈ T w ↔ k ∈ R)

lemma invert (z : ∀ (S : Finset X) (v : Word X), S.card ≤ 3 → full H S v →
    ∃! w, On w v S ∧ agrees T ∅ S w) (R S : Finset X) (v : Word X)
    (hs : S.card ≤ 3) (hf : full H S v) (hr : R ⊆ S) :
    ∃! w, On w v S ∧ agrees T R S w := by
  induction R using Finset.induction_on generalizing S v with
  | empty => exact z _ _ hs hf
  | @insert i R hi ih =>
    have his := hr (mem_insert_self i R)
    have rs : R ⊆ S := (subset_insert i R).trans hr
    have re : R ⊆ S.erase i := fun j h => mem_erase.mpr
      ⟨fun e => hi (e ▸ h),rs h⟩
    have old := ih S v hs hf rs
    obtain ⟨w,⟨hw,aw⟩,huniq⟩ := old
    have no : i ∉ T w := fun h => hi ((aw _ his).mp h)
    have side (b : Word X) (hb : On b v S) :
        ∃! u, On u b (S.erase i) ∧ agrees T R (S.erase i) u :=
      ih _ b (le_trans (card_le_card (erase_subset i S)) hs)
        (fun u hu => hf u ((hu.mono (erase_subset i S)).trans hb)) re
    have tog : On (StablePuncture.flip i w) v S := by
      intro k nk
      rw [other (show k ≠ i from fun h => nk (h.symm ▸ his)),hw k nk]
    obtain ⟨y,⟨hy,ay⟩,uy⟩ := side _ tog
    have yv := (hy.mono (erase_subset i S)).trans tog
    have mark : i ∈ T y := by
      by_contra h
      have eq : y = w := by
        refine huniq _ ⟨yv,fun k hk => ?_⟩
        by_cases e : k = i
        · subst k; simp [h,hi]
        exact ay _ (mem_erase.mpr ⟨e,hk⟩)
      have he := hy i (notMem_erase _ _)
      rw [eq,same] at he
      cases hwi : w i <;> simp [hwi] at he
    refine ⟨y,⟨yv,?_⟩,?_⟩
    · intro k hk
      by_cases e : k = i
      · subst k; simp [mark]
      simpa only [mem_insert,e,false_or] using ay _ (mem_erase.mpr ⟨e,hk⟩)
    · rintro u ⟨hu,au⟩
      have aue : agrees T R (S.erase i) u := by
        intro k hk
        obtain ⟨ne,h⟩ := mem_erase.mp hk
        simpa only [mem_insert,ne,false_or] using au _ h
      have ne : u i ≠ w i := by
        intro he
        have uz : On u w (S.erase i) := by
          intro k nk
          by_cases e : k = i
          · rwa [e]
          exact hu.trans hw.sym k (fun h => nk (mem_erase.mpr ⟨e,h⟩))
        have eq : u = w := (side w hw).unique ⟨uz,aue⟩
          ⟨fun _ _ => rfl,fun _ h => aw _ (erase_subset _ _ h)⟩
        exact no (eq ▸ (au i his).mpr (mem_insert_self _ _))
      refine uy _ ⟨fun k nk => ?_,aue⟩
      by_cases e : k = i
      · subst k; rw [same]; revert ne; cases u i <;> cases w i <;> decide
      rw [other e]
      exact hu.trans hw.sym k (fun h => nk (mem_erase.mpr ⟨e,h⟩))

end NCProjection
open NCProjection

theorem no_clash_teaching_three_face_all_masks
    {X : Type*} [Fintype X] (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    (R S : Finset X) (v : X → Bool) (hs : S.card ≤ 3)
    (hf : ∀ w : X → Bool, (∀ i ∉ S, w i = v i) → w ∈ H) (hr : R ⊆ S) :
    ∃! w : X → Bool, (∀ k ∉ S, w k = v k) ∧ ∀ k ∈ S, (k ∈ T w ↔ k ∈ R) := by
  classical
  have e (x : Word X) (k : X) :
      (x ∈ H ∧ k ∉ T x) ↔ ¬ (StablePuncture.flip k x ∈ H ∧ k ∉ T (StablePuncture.flip k x)) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [same]; cases x k <;> decide
    exact fun _ h => (other h x).symm
  have G : GoodMap H T :=
    ⟨no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T ht hc,hc,e,
     fun x k hx => (e x k).mpr (fun hh => hx hh.1)⟩
  refine NCProjection.invert (H := H) (T := T) ?_ R S v hs hf hr
  intro U x hu fullU
  apply existsUnique_of_exists_of_unique
  · have h : ∃ w ∈ H, On w x U ∧ ∀ i ∈ U, i ∉ T w := by
      by_cases empty : U.card = 0
      · have eu := card_eq_zero.mp empty
        subst U
        exact ⟨x,fullU x (fun _ _ => rfl),fun _ _ => rfl,by simp⟩
      by_cases three : U.card = 3
      · exact (no_clash_teaching_three_four_face_sources p hp hn H hd T ht hc U x
          (.inl ⟨three,fullU⟩)).exists
      exact small G p hn ht U x (by omega) (by omega)
    obtain ⟨w,_,hw,a⟩ := h
    exact ⟨w,hw,fun k hk => by simp [a k hk]⟩
  · rintro w z ⟨hw,aw⟩ ⟨hz,az⟩
    by_contra ne
    obtain ⟨i,h,di⟩ := hc _ (fullU _ hw) _ (fullU _ hz) ne
    have hi : i ∈ U := by
      by_contra ni
      exact di (hw.trans hz.sym i ni)
    exact notMem_empty i (h.elim (aw i hi).mp (az i hi).mp)
