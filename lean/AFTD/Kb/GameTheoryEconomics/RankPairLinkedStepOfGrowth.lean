import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairLinkedInduction
import AFTD.Kb.GameTheoryEconomics.RankPairConnectedTransfer
import AFTD.Kb.GameTheoryEconomics.BordaMonotoneRankSubsetBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.RankPairFromShifted

/-!
# rank_pair_linked_step_of_growth

Topic: social_choice   Node: cdc62d1d6df1

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Reduction of the connected transfer to a repair at fixed sums in a graph already known to realize those sums.

Fix a length n at least two. Assume that in any pair of rank permutations with strictly increasing row sums and every proper nonempty prefix exceeding the baseline 0+2+... by at least two, the largest label in the component of zero can be increased by repairing pairs at fixed sums unless it is already the top label. Then any joined pair admits a one-point transfer from the last row to the first which leaves the graph joined, whenever the resulting sums are strictly increasing.
-/

open Finset RankShift
namespace RankShift

def Deep {n : ℕ} (S : Fin n → ℕ) :=
  ∀ k : Fin n, 0 < k.val →
    2*(∑ i ∈ Iio k, i.val) + 2 ≤ ∑ i ∈ Iio k, S i

def Reach {n : ℕ} (A B : Equiv.Perm (Fin n)) (j : Fin n) :=
  ∀ P : Fin n → Prop, (∀ i, i.val = 0 → P i) → (∀ i, P (A i) ↔ P (B i)) → P j

def Grow (n : ℕ) :=
  ∀ A B : Equiv.Perm (Fin n),
    StrictMono (fun i => (A i).val + (B i).val) →
    Deep (fun i => (A i).val + (B i).val) →
    ∀ p : Fin n, p.val+1 < n → Reach A B p → (∀ j, Reach A B j → j ≤ p) →
      ∃ (C D : Equiv.Perm (Fin n)) (q : Fin n), p < q ∧ Reach C D q ∧
        ∀ i, (C i).val + (D i).val = (A i).val + (B i).val

private lemma reachTop {n : ℕ} (step : Grow n) (z : Fin n) (hz : z.val = 0)
    (S : Fin n → ℕ) (inc : StrictMono S) (deep : Deep S) (reg : Regular S) : Ready S := by
  classical
  let W (p : Fin n) := ∃ A B : Equiv.Perm (Fin n), Reach A B p ∧
    ∀ i, (A i).val + (B i).val = S i
  let U := univ.filter W
  have mem (j) : j ∈ U ↔ W j := by simp [U]
  obtain ⟨X,Y,h⟩ := reg
  have ok : U.Nonempty := ⟨z,(mem z).mpr ⟨X,Y,fun P base _ => base z hz,h⟩⟩
  let p := U.max' ok
  obtain ⟨A,B,hp,hs⟩ := (mem p).mp (max'_mem U ok)
  have top : p.val+1=n := by
    by_contra! ne
    have bound (j : Fin n) (hj : Reach A B j) : j ≤ p :=
      le_max' U j ((mem j).mpr ⟨A,B,hj,hs⟩)
    obtain ⟨C,D,q,lt,hq,t⟩ := step A B (by rw [funext hs]; exact inc)
      (by rw [funext hs]; exact deep) p (by omega) hp bound
    exact lt.not_ge (le_max' U q ((mem q).mpr ⟨C,D,hq,fun i => (t i).trans (hs i)⟩))
  refine ⟨A,B,?_,hs⟩
  intro a b lo hi R e
  rw [show b=p by omega]
  constructor
  · exact fun ha => hp R (fun i hi => show R i by rw [show i=a by omega]; exact ha) e
  · intro h
    by_contra bad
    exact hp (fun i => ¬R i) (fun i hi => show ¬R i by rw [show i=a by omega]; exact bad)
      (fun i => not_congr (e i)) h

private lemma baseSum {n : ℕ} (k : Fin n) (A : Equiv.Perm (Fin n)) (g : ℕ → ℕ)
    (mono : Monotone g) :
    (∑ i ∈ Iio k, g i.val) ≤ ∑ i ∈ Iio k, g (A i).val := by
  have inj : Function.Injective (@Fin.val n) := fun _ _ => Fin.ext
  have main := borda_monotone_rank_subset_bound n (Iio k) (fun i => (A i).val)
    (inj.comp A.injective).injOn g mono
  rw [← sum_image (f:=g) inj.injOn]
  have eq : (Iio k).image Fin.val = range (Iio k).card := by
    ext i
    rw [mem_image,mem_range,Fin.card_Iio]
    exact ⟨fun ⟨a,ha,t⟩ => by have : a < k := mem_Iio.mp ha; omega,
      fun lt => ⟨⟨i,lt.trans k.isLt⟩,mem_Iio.mpr lt,rfl⟩⟩
  rwa [eq]

private lemma strictSum {n : ℕ} (k : Fin n) (A : Equiv.Perm (Fin n))
    (h : ∃ i, i < k ∧ k ≤ A i) : (∑ i ∈ Iio k, i.val) < ∑ i ∈ Iio k, (A i).val := by
  obtain ⟨i,lt,hi⟩ := h
  let g (r : ℕ) := min r (k.val-1)
  have t := baseSum k A g (fun _ _ le => min_le_min_right _ le)
  have l : (∑ j ∈ Iio k, g j.val) = ∑ j ∈ Iio k, j.val := by
    refine sum_congr rfl fun j hj => min_eq_left ?_
    have := mem_Iio.mp hj
    omega
  rw [l] at t
  exact t.trans_lt (sum_lt_sum (fun _ _ => min_le_left _ _)
    ⟨i,mem_Iio.mpr lt,(min_le_right _ _).trans_lt (by omega)⟩)

private lemma leak {n : ℕ} (k : Fin n) (A : Equiv.Perm (Fin n))
    (ok : ¬ ∃ i, i < k ∧ k ≤ A i) : ∀ i, A i < k ↔ i < k := by
  have inside (i) (h : i < k) : A i < k := lt_of_not_ge (fun e => ok ⟨i,h,e⟩)
  have sub : (Iio k).image A ⊆ Iio k := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_Iio.mpr (inside _ (mem_Iio.mp hj))
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ A.injective])
  intro i
  constructor
  · intro h
    have mem := mem_Iio.mpr h
    rw [←eq] at mem
    obtain ⟨j,hj,t⟩ := mem_image.mp mem
    exact A.injective t ▸ mem_Iio.mp hj
  exact inside i

lemma margin {n : ℕ} (A B : Equiv.Perm (Fin n)) (S : Fin n → ℕ)
    (a b : Fin n) (lo : a.val=0) (hi : b.val+1=n) (c : Joined A B)
    (h : Raised (fun i => (A i).val + (B i).val) S) : Deep S := by
  intro k pos
  have cross : (∃ i, i < k ∧ k ≤ A i) ∨ ∃ i, i < k ∧ k ≤ B i := by
    by_contra e
    obtain ⟨u,v⟩ := not_or.mp e
    exact (show ¬b < k by omega) ((c a b lo hi (fun i => i < k)
      (fun i => (leak k A u i).trans (leak k B v i).symm)).mp (by omega))
  have old : 2*(∑ i ∈ Iio k, i.val) < ∑ i ∈ Iio k, ((A i).val + (B i).val) := by
    rw [sum_add_distrib]
    have u := baseSum k A id monotone_id
    have v := baseSum k B id monotone_id
    simp only [id_eq] at u v
    rcases cross with w|w
    · have := strictSum k A w; omega
    · have := strictSum k B w; omega
  have e (i) (t : i ∈ Iio k) :
      (A i).val + (B i).val + (if i = a then 1 else 0) = S i := by
    have x := h i
    have := mem_Iio.mp t
    dsimp only at x
    split_ifs at * <;> omega
  have s := sum_congr (s₁:=Iio k) rfl e
  have ka : a ∈ Iio k := mem_Iio.mpr (by omega)
  rw [sum_add_distrib,sum_ite_eq',if_pos ka] at s
  rw [←s]
  omega

end RankShift

theorem rank_pair_linked_step_of_growth (n : ℕ) (size : 2 ≤ n) (step : Grow n) : Move n := by
  intro A B S c inc h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have lo : a.val=0 := rfl
  have hi : b.val+1=n := by simp [b]; omega
  obtain ⟨E,F,t⟩ := rank_pair_connected_transfer n A B b a a b lo hi (c a b lo hi)
  apply RankShift.reachTop step a lo S inc (RankShift.margin A B S a b lo hi c h)
  refine ⟨E,F,fun i => ?_⟩
  have q := t i
  have r := h i
  dsimp only at r
  split_ifs at * <;> omega
