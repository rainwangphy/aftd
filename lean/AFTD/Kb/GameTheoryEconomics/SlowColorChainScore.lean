import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxSuperadditive
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# slow_color_chain_score

Topic: combinatorial_games   Node: d8e5ca7e07e8

Provenance: helper lemma. Step for slow_color_two_degenerate_chain, OP-4562, Hexagon 2612.07336v1 Question 7.1, second part. Reuses the block from sum_color_cost_degenerate_three_block_counterexample.

Suppose a finite simple graph contains distinct vertices indexed 0 through 25t+10. All intervals here exclude their right endpoint. Assume cost at least 22 on [25i,25i+11) for i from 0 through t. For each i from 0 through t−1 put u=25i and assume a triangle at positions u+11,u+23,u+24, costs at least 24 on [u,u+12), [u+12,u+24), [u+24,u+36), and cost at least 22 on [u+12,u+23). Also assume cost at least 26 on [u+24,u+37) if i+1<t. Then the slow-color cost of the graph is at least 2(25t+11)+t.
-/

set_option maxHeartbeats 1000000

noncomputable def slow_chain_cost {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → V) (l u : ℕ) : ℕ :=
  let S := (Finset.Ico l u).image f
  sumColorCost.aux G S.card S le_rfl

namespace SCChain
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def value (G : SimpleGraph V) (S : Finset V) : ℕ :=
  sumColorCost.aux G S.card S le_rfl

def seg (f : ℕ → V) (a b : ℕ) := (Ico a b).image f

lemma separate {f : ℕ → V} {N a b c d : ℕ} (inj : Set.InjOn f (Set.Iio N))
    (bc : b ≤ c) (bd : b ≤ N) (dd : d ≤ N) :
    Disjoint (seg f a b) (seg f c d) := by
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,e⟩ := mem_image.mp hw
  obtain ⟨_,ux⟩ := mem_Ico.mp hx
  obtain ⟨ly,uy⟩ := mem_Ico.mp hy
  have eq : y = x := inj (uy.trans_le dd) (ux.trans_le bd) e
  exact (ux.trans_le (bc.trans ly)).ne eq.symm

lemma remain {f : ℕ → V} {N a b d x : ℕ} (inj : Set.InjOn f (Set.Iio N))
    (up : d ≤ N) (xd : x < d) (bd : b ≤ d) (off : x < a ∨ b ≤ x) :
    seg f a b ⊆ seg f 0 d \ {f x} := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨lj,uj⟩ := mem_Ico.mp hj
  refine mem_sdiff.mpr ⟨mem_image.mpr ⟨j,mem_Ico.mpr ⟨Nat.zero_le _,uj.trans_le bd⟩,rfl⟩,?_⟩
  intro e
  have eq : j = x := inj (uj.trans_le (bd.trans up)) (xd.trans_le up) (mem_singleton.mp e)
  rcases off with h | h
  · exact (h.trans_le lj).ne eq.symm
  · exact (uj.trans_le h).ne eq

lemma three (G : SimpleGraph V) {A B C S : Finset V}
    (sa : A ⊆ S) (sb : B ⊆ S) (sc : C ⊆ S)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    value G A + value G B + value G C ≤ value G S := by
  have h₁ := slow_color_aux_superadditive G A B (A ∪ B)
    subset_union_left subset_union_right ab _ _ _ le_rfl le_rfl le_rfl
  have h₂ := slow_color_aux_superadditive G (A ∪ B) C S
    (union_subset sa sb) sc (disjoint_union_left.mpr ⟨ac,bc⟩) _ _ _ le_rfl le_rfl le_rfl
  exact (Nat.add_le_add h₁ (le_refl (value G C))).trans h₂

-- Numeric conditions that the three intervals are ordered and skip x.
def Fits (m d x a b c : ℕ) : Prop :=
  a ≤ m+12 ∧ a ≤ c ∧ b ≤ c ∧ a ≤ d ∧ b ≤ d ∧ x < d ∧
  a ≤ x ∧ (x < m+12 ∨ b ≤ x) ∧ x < c

lemma layouts (m d : ℕ) (h : m+36 ≤ d) :
    Fits m d (m+11) (m+11) (m+24) (m+24) ∧
    Fits m d (m+23) (m+12) (m+23) (m+24) ∧
    Fits m d (m+24) (m+12) (m+24) (m+25) := by
  unfold Fits
  repeat' apply And.intro
  all_goals omega

lemma pack (G : SimpleGraph V) {f : ℕ → V} {N m d x a b c : ℕ}
    (inj : Set.InjOn f (Set.Iio N)) (up : d ≤ N) (fit : Fits m d x a b c) :
    slow_chain_cost G f 0 a + slow_chain_cost G f (m+12) b + slow_chain_cost G f c d ≤
      value G (seg f 0 d \ {f x}) := by
  unfold Fits at fit
  obtain ⟨ab,ac,bc,ad,bd,xd,oa,ob,oc⟩ := fit
  exact three G (A := seg f 0 a) (B := seg f (m+12) b) (C := seg f c d)
    (remain inj up xd ad (Or.inr oa)) (remain inj up xd bd ob) (remain inj up xd le_rfl (Or.inl oc))
    (separate inj ab (ad.trans up) (bd.trans up)) (separate inj ac (ad.trans up) up)
    (separate inj bc (bd.trans up) up)

lemma mark (G : SimpleGraph V) (S : Finset V) (g : ℕ → V)
    (sub : ∀ x : ℕ, (x = 11 ∨ x = 23 ∨ x = 24) → g x ∈ S)
    (tri : ∀ x y : ℕ, (x = 11 ∨ x = 23 ∨ x = 24) →
      (y = 11 ∨ y = 23 ∨ y = 24) → x ≠ y → G.Adj (g x) (g y)) :
    ∃ x : ℕ, (x = 11 ∨ x = 23 ∨ x = 24) ∧ 3 + value G (S \ {g x}) ≤ value G S := by
  let T : Finset ℕ := {11,23,24}
  have iffT (x : ℕ) : x ∈ T ↔ x = 11 ∨ x = 23 ∨ x = 24 := by
    simp only [T,mem_insert,mem_singleton]
  have edge : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj (g x) (g y) :=
    fun x hx y hy => tri x y ((iffT x).mp hx) ((iffT y).mp hy)
  have size : (T.image g).card = 3 := by
    have h : Set.InjOn g (T : Set ℕ) := by
      intro x hx y hy e
      by_contra ne
      exact (edge x hx y hy ne).ne e
    rw [card_image_of_injOn h]
    change ({11,23,24} : Finset ℕ).card = 3
    decide
  have inside : T.image g ⊆ S := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact sub x ((iffT x).mp hx)
  obtain ⟨I,u,hu,im,ine,ind,bound⟩ := slow_color_aux_reply G S (T.image g) inside _ le_rfl
  have pos : 0 < (T.image g).card := by rw [size]; decide
  obtain ⟨v,hv⟩ := ine (card_pos.mp pos)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (im hv)
  have one : I = {g x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hv)
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (im hy)
    apply mem_singleton.mpr
    by_contra ne
    exact ind hy hv ne (edge j hj x hx (fun e => ne (congrArg g e)))
  refine ⟨x,(iffT x).mp hx,?_⟩
  rw [← one]
  rw [size] at bound
  have lo := slow_color_aux_mono G _ _ (S \ I) (S \ I) Subset.rfl le_rfl hu
  exact (Nat.add_le_add_left lo 3).trans bound

lemma fits_mark {m d x : ℕ} (hd : m+36 ≤ d) (hx : x = 11 ∨ x = 23 ∨ x = 24) :
    m+x < d := by omega

lemma totals (n w : ℕ) :
    51*(n+1)+w = 3 + (51*n+22 + 24 + (w+2)) ∧
    51*(n+1)+w = 3 + (51*n+24 + 22 + (w+2)) ∧
    51*(n+1)+w = 3 + (51*n+24 + 24 + w) := by
  exact ⟨by omega,by omega,by omega⟩

lemma advance (G : SimpleGraph V) {f : ℕ → V} {N : ℕ} (inj : Set.InjOn f (Set.Iio N))
    (m n : ℕ) (tri : ∀ x y : ℕ, (x = 11 ∨ x = 23 ∨ x = 24) →
      (y = 11 ∨ y = 23 ∨ y = 24) → x ≠ y → G.Adj (f (m+x)) (f (m+y)))
    (left : 51*n+22 ≤ slow_chain_cost G f 0 (m+11))
    (plus : 51*n+24 ≤ slow_chain_cost G f 0 (m+12))
    (hL : 22 ≤ slow_chain_cost G f (m+12) (m+23))
    (hF : 24 ≤ slow_chain_cost G f (m+12) (m+24))
    (d w : ℕ) (lo : m+36 ≤ d) (up : d ≤ N)
    (right : w ≤ slow_chain_cost G f (m+25) d)
    (incoming : w+2 ≤ slow_chain_cost G f (m+24) d) :
    51*(n+1)+w ≤ slow_chain_cost G f 0 d := by
  have sub : ∀ x : ℕ, (x = 11 ∨ x = 23 ∨ x = 24) → f (m+x) ∈ seg f 0 d :=
    fun x hx => mem_image.mpr ⟨m+x,mem_Ico.mpr ⟨Nat.zero_le _,fits_mark lo hx⟩,rfl⟩
  obtain ⟨x,hx,pay⟩ := mark G (seg f 0 d) (fun x => f (m+x)) sub tri
  obtain ⟨l₁,l₂,l₃⟩ := layouts m d lo
  obtain ⟨s₁,s₂,s₃⟩ := totals n w
  rcases hx with rfl | rfl | rfl
  · rw [s₁]
    have cost := Nat.add_le_add (Nat.add_le_add left hF) incoming
    exact (Nat.add_le_add_left (cost.trans (pack G inj up l₁)) 3).trans pay
  · rw [s₂]
    have cost := Nat.add_le_add (Nat.add_le_add plus hL) incoming
    exact (Nat.add_le_add_left (cost.trans (pack G inj up l₂)) 3).trans pay
  · rw [s₃]
    have cost := Nat.add_le_add (Nat.add_le_add plus hF) right
    exact (Nat.add_le_add_left (cost.trans (pack G inj up l₃)) 3).trans pay

lemma shift (i : ℕ) :
    25*i.succ = 25*i+25 ∧ 25*i.succ+11 = 25*i+36 ∧ 25*i.succ+12 = 25*i+37 := by
  exact ⟨by omega,by omega,by omega⟩

lemma bounds {i t : ℕ} (hi : i.succ ≤ t) :
    25*i+36 ≤ 25*t+11 ∧ 25*i+36 ≤ 25*i+37 ∧ (i.succ < t → 25*i+37 ≤ 25*t+11) := by
  exact ⟨by omega,by omega,fun _ => by omega⟩

lemma target (t : ℕ) : 2*(25*t+11)+t = 51*t+22 := by omega


-- Treat segment values as uninterpreted numbers while changing endpoints.
lemma propagate (t : ℕ) (F : ℕ → ℕ → ℕ)
    (hH : ∀ i ≤ t, 22 ≤ F (25*i) (25*i+11))
    (hB : ∀ i < t, 24 ≤ F (25*i) (25*i+12))
    (hL : ∀ i < t, 22 ≤ F (25*i+12) (25*i+23))
    (hF : ∀ i < t, 24 ≤ F (25*i+12) (25*i+24))
    (hI : ∀ i < t, 24 ≤ F (25*i+24) (25*i+36))
    (hD : ∀ i, i+1 < t → 26 ≤ F (25*i+24) (25*i+37))
    (stepAt : ∀ i < t, 51*i+22 ≤ F 0 (25*i+11) → 51*i+24 ≤ F 0 (25*i+12) →
      22 ≤ F (25*i+12) (25*i+23) → 24 ≤ F (25*i+12) (25*i+24) →
      ∀ d w : ℕ, 25*i+36 ≤ d → d ≤ 25*t+11 → w ≤ F (25*i+25) d →
        w+2 ≤ F (25*i+24) d → 51*(i+1)+w ≤ F 0 d) :
    2*(25*t+11)+t ≤ F 0 (25*t+11) := by
  have chain (i : ℕ) : i ≤ t →
      51*i+22 ≤ F 0 (25*i+11) ∧
      (i < t → 51*i+24 ≤ F 0 (25*i+12)) := by
    induction i with
    | zero =>
      intro hi
      exact ⟨hH 0 hi,hB 0⟩
    | succ i ih =>
      intro hi
      have lt : i < t := hi
      obtain ⟨left,plus⟩ := ih lt.le
      have step := stepAt i lt left (plus lt) (hL i lt) (hF i lt)
      obtain ⟨shift,s₁,s₂⟩ := SCChain.shift i
      obtain ⟨up,lo,last⟩ := SCChain.bounds hi
      constructor
      · have right := hH i.succ hi
        rw [s₁,shift] at right
        rw [s₁]
        exact step (25*i+36) 22 le_rfl up right (hI i lt)
      · intro h
        have right := hB i.succ h
        rw [s₂,shift] at right
        rw [s₂]
        exact step (25*i+37) 24 lo (last h) right (hD i h)
  have score := (chain t le_rfl).1
  rw [SCChain.target]
  exact score

lemma toGame (G : SimpleGraph V) (f : ℕ → V) (l u : ℕ) :
    slow_chain_cost G f l u ≤ sumColorCost G := by
  let A := (Ico l u).image f
  exact slow_color_aux_mono G A.card (Fintype.card V) A univ (subset_univ _) le_rfl le_rfl

end SCChain

open Finset

theorem slow_color_chain_score {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : ℕ) (f : ℕ → V)
    (inj : Set.InjOn f (Set.Iio (25*t+11)))
    (tri : ∀ i < t, ∀ x y : ℕ, (x = 11 ∨ x = 23 ∨ x = 24) →
      (y = 11 ∨ y = 23 ∨ y = 24) → x ≠ y → G.Adj (f (25*i+x)) (f (25*i+y)))
    (hH : ∀ i ≤ t, 22 ≤ slow_chain_cost G f (25*i) (25*i+11))
    (hB : ∀ i < t, 24 ≤ slow_chain_cost G f (25*i) (25*i+12))
    (hL : ∀ i < t, 22 ≤ slow_chain_cost G f (25*i+12) (25*i+23))
    (hF : ∀ i < t, 24 ≤ slow_chain_cost G f (25*i+12) (25*i+24))
    (hI : ∀ i < t, 24 ≤ slow_chain_cost G f (25*i+24) (25*i+36))
    (hD : ∀ i, i+1 < t → 26 ≤ slow_chain_cost G f (25*i+24) (25*i+37)) :
    2*(25*t+11)+t ≤ sumColorCost G := by
  have score := SCChain.propagate t (slow_chain_cost G f) hH hB hL hF hI hD
    (fun i hi => SCChain.advance G inj (25*i) i (tri i hi))
  exact score.trans (SCChain.toGame G f 0 (25*t+11))
