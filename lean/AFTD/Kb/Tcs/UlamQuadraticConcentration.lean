import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamFrequencyEncoding
import AFTD.Kb.Tcs.UlamCubicAnticode
import AFTD.Kb.Tcs.UlamWeightedPairCharge
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamCubicStructure
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_quadratic_concentration

Topic: combinatorics   Node: eea49f00dcdd

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Next bottleneck for ulam_anticode_conjecture. A short residual distance on most of a family would permit counting gaps relative to the complementary alphabet and reduce the quadratic position loss in the weighted anchor argument.

There is a positive integer C such that whenever 0<d≤n and C d²<n, any family F of permutations on n symbols with pairwise longest common subsequence length at least n−d and size at least the falling factorial (n)_d has the following property. There exist a set Q of labels, a reference permutation b, a natural t with t^6≤d, and a subfamily G of at least half the size of F such that |Q|≤d≤|Q|+t and every member of G is at distance at most t from b after restricting to the complement of Q.
-/

open UBound Finset

namespace UBound
open Finset
variable {n : ℕ}

noncomputable def priority2 (Q H : Word n → Pool n) (s : ℕ) (a b : Word n) :=
  s*jointCost Q H a b + (Q a).card + (Q b).card

lemma allowance2 {s u : ℕ} (hs : 32 ≤ s) (hu : s ≤ u) :
    s*(u/s) ≤ u ∧ u ≤ 2*(s*(u/s)) ∧ 6*(u/s) ≤ u := by
  have le := Nat.mul_div_le u s
  have ge : 1 ≤ u/s := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by simpa using hu)
  have := Nat.mul_le_mul_left s ge
  rw [mul_one] at this
  have := Nat.mod_lt u (show 0 < s by omega)
  have := Nat.mod_add_div u s
  have := Nat.mul_le_mul_right (u/s) hs
  omega

lemma budget2 {s d α β t q h l w r z e u : ℕ}
    (hs : 32 ≤ s) (uq : q+u=d) (ue : u ≤ 2*(s*e))
    (ra : r ≤ d) (zb : z ≤ d) (au : α ≤ d+e) (bu : β ≤ d+e)
    (ma : s*α+r+q ≤ s*t+r+z) (mb : s*β+z+q ≤ s*t+r+z)
    (hit : t+(q+2*h)+l ≤ α+β+e)
    (wide : w+2*r+2*z ≤ 4*t) :
    q+2*h+l ≤ d+6*e ∧ (d-r)+(d-z) ≤ 2*(s*((d+6*e-(q+2*h))-l)) ∧
      w ≤ 4*(u+3*e)+2*((d-r)+(d-z)) := by
  have tri := Nat.mul_le_mul_left s hit
  rw [Nat.mul_add s (t+(q+2*h)),Nat.mul_add s t,Nat.mul_add s (α+β),Nat.mul_add s α] at tri
  have sa := Nat.mul_le_mul_left s au
  have sb := Nat.mul_le_mul_left s bu
  rw [Nat.mul_add] at sa sb
  have net : 2*(s*(q+2*h+l)) + ((d-r)+(d-z)) ≤ 2*(s*(d+6*e)) := by
    rw [Nat.mul_add s (q+2*h),Nat.mul_add s d,show s*(6*e) = 6*(s*e) by ring]
    omega
  have le : q+2*h+l ≤ d+6*e := Nat.le_of_mul_le_mul_left
    (show s*(q+2*h+l) ≤ s*(d+6*e) by omega) (by omega)
  refine ⟨le,?_,by omega⟩
  rw [Nat.sub_sub,Nat.mul_sub]
  omega

end UBound

namespace UBound
open Finset
variable {n d s e : ℕ} {Q H : Word n → Pool n} {a b c : Word n} {W A B P : Pool n}

noncomputable def loss2 (Q H : Word n → Pool n) (a b : Word n) (J : Pool n) (d : ℕ)
    (c : Word n) : ℕ :=
  (jointCost Q H a c - d) + (jointCost Q H b c - d) + (H c ∩ J).card

lemma row2 (hs : 32 ≤ s)
    (va : valid Q H P d a) (vb : valid Q H P d b) (vc : valid Q H P d c)
    (ha : Tight Q H a c A) (hb : Tight Q H b c B)
    (sub : W ⊆ joint Q H a b) (eq : dist a b W = dist a b (joint Q H a b))
    (lim : W.card ≤ 2*dist a b (joint Q H a b))
    (le : loss2 Q H a b (coverSet Q H a b ∪ W) d c ≤ e)
    (ue : d-(Q c).card ≤ 2*(s*e))
    (ma : priority2 Q H s a c ≤ priority2 Q H s a b)
    (mb : priority2 Q H s b c ≤ priority2 Q H s a b) :
    let J := coverSet Q H a b ∪ W
    let l := length3 A B J (H c) (rareSet Q H c)
    let w := width3 J (rareSet Q H a) (rareSet Q H b)
    let δ := (d-(Q a).card)+(d-(Q b).card)
    let m := (Q c).card+2*(H c).card
    m+l ≤ d+6*e ∧ δ ≤ 2*(s*((d+6*e-m)-l)) ∧
      w ≤ 4*((d-(Q c).card)+3*e)+2*δ := by
  intro J l w δ m
  have inc : rareSet Q H c ⊆ A ∩ B :=
    subset_inter (Subset.trans subset_union_right ha.1) (Subset.trans subset_union_right hb.1)
  have dis : Disjoint (H c \ J) J := disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
  have sz := size_hit dis (show H c \ J ⊆ rareSet Q H c from
    Subset.trans sdiff_subset subset_union_right) inc
  have el : length3 A B J (H c \ J) (rareSet Q H c) = l := by
    have eJ : J ∪ (H c \ J) = J ∪ H c := by ext; simp
    unfold l length3 extras3
    rw [eJ]
  rw [vc.size,el] at sz
  have hit : jointCost Q H a b ≤ ((A ∪ B) ∩ J).card := hit_joint sub eq ha hb
  have span : w + 2*(Q a).card + 2*(Q b).card ≤ 4*jointCost Q H a b := by
    have one : rareSet Q H a ⊆ coverSet Q H a b := subset_union_left
    have two : rareSet Q H b ⊆ coverSet Q H a b := subset_union_right
    have := card_le_card one
    have := card_le_card two
    have := card_union_le (coverSet Q H a b) W
    have := va.size
    have := vb.size
    unfold w width3 jointCost J
    rw [card_sdiff_of_subset (one.trans subset_union_left),
      card_sdiff_of_subset (two.trans subset_union_left)]
    omega
  have low (i : Word n) (vi : valid Q H P d i) : (Q i).card ≤ d :=
    (card_le_card subset_union_left).trans vi.2.2
  unfold priority2 at ma mb
  rw [← ha.2.2] at ma
  rw [← hb.2.2] at mb
  change (jointCost Q H a c - d) + (jointCost Q H b c - d) + (H c ∩ J).card ≤ e at le
  rw [← ha.2.2,← hb.2.2] at le
  have := low c vc
  have := card_sdiff_add_card_inter (H c) J
  exact budget2 (l := l) (h := (H c).card) hs (by omega) ue (low a va) (low b vb)
    (by omega) (by omega) ma mb (by omega) span

end UBound

namespace UBound
open Finset
variable {n d : ℕ}

lemma lossTotal2 (F : Fam n) (Q H : Word n → Pool n) (a b : Word n) (J : Pool n)
    (hd : 0 < d) (hj : J.card ≤ 4*d)
    (thin : ∀ x, 1024*d * (F.filter fun i => x ∈ H i).card ≤ F.card)
    (la : 128 * (∑ j ∈ F, (jointCost Q H a j - d)) ≤ F.card)
    (lb : 128 * (∑ j ∈ F, (jointCost Q H b j - d)) ≤ F.card) :
    (∑ i ∈ F, loss2 Q H a b J d i) ≤ F.card := by
  have inc : (∑ i ∈ F, (H i ∩ J).card) =
      ∑ x ∈ J, (F.filter fun i => x ∈ H i).card := by
    have e (i : Word n) : H i ∩ J = J.filter (fun x => x ∈ H i) := by
      ext; simp [and_comm]
    simp only [e,card_filter]
    exact sum_comm
  have ct : 256 * (∑ i ∈ F, (H i ∩ J).card) ≤ F.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*d by omega)
    rw [← mul_assoc,show 4*d*256 = 1024*d by ring,inc,mul_sum]
    calc
      _ ≤ ∑ _x ∈ J, F.card := sum_le_sum (fun x _ => thin x)
      _ = J.card * F.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  unfold loss2
  rw [sum_add_distrib,sum_add_distrib]
  omega

lemma center2 (F : Fam n) (Q H : Word n → Pool n) (b : Word n) (d : ℕ)
    (avg : 128 * (∑ j ∈ F, (jointCost Q H b j - d)) ≤ F.card) :
    ∃ G ⊆ F, F.card ≤ 2*G.card ∧ ∀ i ∈ G, dist i b (univ \ Q b) ≤ d-(Q b).card := by
  classical
  let G := F.filter fun i => jointCost Q H b i ≤ d
  have gf : G ⊆ F := filter_subset _ _
  refine ⟨G,gf,?_,?_⟩
  · have ct : (F \ G).card ≤ ∑ j ∈ F, (jointCost Q H b j - d) := by
      calc
        _ = ∑ _j ∈ F \ G, 1 := by simp
        _ ≤ ∑ j ∈ F \ G, (jointCost Q H b j - d) := by
          refine sum_le_sum ?_
          intro j hj
          obtain ⟨jf,jg⟩ := mem_sdiff.mp hj
          have h : ¬jointCost Q H b j ≤ d := fun h => jg (mem_filter.mpr ⟨jf,h⟩)
          omega
        _ ≤ _ := Finset.sum_le_sum_of_subset sdiff_subset
    have := card_sdiff_add_card_eq_card gf
    omega
  intro i hi
  have le : jointCost Q H b i ≤ d := (mem_filter.mp hi).2
  obtain ⟨A,sub,ag,eq⟩ := tight_exists Q H b i
  have qa : Q b ⊆ A := Subset.trans subset_union_left (Subset.trans subset_union_left sub)
  have inc : (univ \ Q b) \ (A \ Q b) ⊆ univ \ A := by
    intro x hx
    simp at hx ⊢
    tauto
  exact (dist_le (ag.symm.mono inc)).trans (by rw [card_sdiff_of_subset qa,eq]; omega)

end UBound

namespace UBound
open Finset

lemma pick2 {α : Type} (F : Finset α) (u E : α → ℕ) {s d : ℕ}
    (hf : F.Nonempty) (hu : ∀ i ∈ F, 2*s+1 ≤ u i ∧ u i ≤ d)
    (he : ∑ i ∈ F, E i ≤ F.card) :
    ∃ L ⊆ F, F.card ≤ 2*d*L.card ∧ ∀ i ∈ L,
      (∑ j ∈ F, u j) ≤ 2*u i*F.card ∧ s*E i ≤ u i := by
  classical
  let M := ∑ j ∈ F, u j
  let P (i : α) := M ≤ 2*u i*F.card ∧ s*E i ≤ u i
  let L := F.filter P
  refine ⟨L, filter_subset _ _, ?_, fun i hi => (mem_filter.mp hi).2⟩
  have row (i : α) (hi : i ∈ F) :
      2*F.card*u i ≤ M + 2*F.card*s*E i + (if P i then 2*F.card*d else 0) := by
    by_cases h : P i
    · rw [if_pos h]
      exact (Nat.mul_le_mul_left _ (hu i hi).2).trans (Nat.le_add_left _ _)
    rw [if_neg h, add_zero]
    by_cases hw : M ≤ 2*u i*F.card
    · have bad : ¬s*E i ≤ u i := fun e => h ⟨hw,e⟩
      have e : 2*F.card*u i ≤ 2*F.card*(s*E i) :=
        Nat.mul_le_mul_left _ (lt_of_not_ge bad).le
      rw [← mul_assoc] at e
      exact e.trans (Nat.le_add_left _ _)
    · rw [mul_right_comm 2 F.card (u i)]
      exact (lt_of_not_ge hw).le.trans (Nat.le_add_right _ _)
  have upper : 2*M ≤ M + 2*s*F.card + 2*d*L.card := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hf)
    calc
      F.card * (2*M) = ∑ i ∈ F, 2*F.card*u i := by
        rw [← mul_sum]
        unfold M
        ring
      _ ≤ ∑ i ∈ F, (M + 2*F.card*s*E i + (if P i then 2*F.card*d else 0)) :=
        sum_le_sum row
      _ = F.card*M + 2*F.card*s*(∑ i ∈ F, E i) + L.card*(2*F.card*d) := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← mul_sum]
        simp only [sum_const, Nat.nsmul_eq_mul, L]
      _ ≤ F.card*M + 2*F.card*s*F.card + L.card*(2*F.card*d) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _) _
      _ = F.card * (M + 2*s*F.card + 2*d*L.card) := by ring
  have lower : 2*s*F.card + F.card ≤ M := by
    calc
      _ = ∑ _i ∈ F, (2*s+1) := by rw [sum_const, Nat.nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i hi => (hu i hi).1
  omega

end UBound

section
namespace UBound
open Finset

lemma optionSum2 {n d : ℕ} {Q H : Word n → Pool n} {P : Pool n}
    {F : Finset (Word n)} {a : Word n} {A : Pool n} {O : Fin n → Finset ℕ}
    {e u : ℕ} (ha : a ∈ F) (good : ∀ i ∈ F, valid Q H P d i)
    (freq : ∀ x, F.card * (O x).card ≤
      8192*d^2 * (F.filter fun i => x ∉ rareSet Q H i).card)
    (avg : 128 * (∑ j ∈ F, (jointCost Q H a j - d)) ≤ F.card)
    (ma : (∑ j ∈ F, (d - (Q j).card)) ≤ 2*u*F.card)
    (inc : Q a ⊆ A) (sz : A.card ≤ d+e) :
    (∑ x ∈ A, (O x).card) ≤ 8192*d^2*(2*u+1+(d-(Q a).card)+e) := by
  have row (j : Word n) (hj : j ∈ F) :
      (A.filter fun x => x ∉ rareSet Q H j).card ≤
        (d - (Q j).card) + (jointCost Q H a j - d) + ((d - (Q a).card) + e) := by
    let B := A.filter fun x => x ∉ rareSet Q H j
    have dis : Disjoint B (rareSet Q H j) :=
      disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2 hy
    have sub : B ∪ rareSet Q H j ⊆ (A \ Q a) ∪ coverSet Q H a j := by
      intro x hx
      rcases mem_union.mp hx with hb|hr
      · by_cases hq : x ∈ Q a
        · have hrare : x ∈ rareSet Q H a := mem_union.mpr (Or.inl hq)
          exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl hrare)))
        exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨(mem_filter.mp hb).1,hq⟩))
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr hr)))
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_union_of_disjoint dis,(good j hj).size,card_sdiff_of_subset inc] at h
    have hc : (coverSet Q H a j).card ≤ jointCost Q H a j := by
      unfold jointCost
      omega
    change B.card ≤ _
    omega
  have incidence :
      (∑ x ∈ A, (F.filter fun j => x ∉ rareSet Q H j).card) =
        ∑ j ∈ F, (A.filter fun x => x ∉ rareSet Q H j).card := by
    simp only [card_filter]
    exact sum_comm
  have excess : (∑ j ∈ F, (jointCost Q H a j - d)) ≤ F.card := by omega
  have total :
      (∑ x ∈ A, (F.filter fun j => x ∉ rareSet Q H j).card) ≤
        F.card * (2*u+1+(d-(Q a).card)+e) := by
    rw [incidence]
    calc
      _ ≤ ∑ j ∈ F, ((d - (Q j).card) + (jointCost Q H a j - d) +
          ((d - (Q a).card) + e)) := sum_le_sum row
      _ = (∑ j ∈ F, (d - (Q j).card)) + (∑ j ∈ F, (jointCost Q H a j - d)) +
          F.card * ((d - (Q a).card) + e) := by
        rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul]
      _ ≤ 2*u*F.card + F.card + F.card * ((d - (Q a).card) + e) :=
        Nat.add_le_add (Nat.add_le_add ma excess) (le_refl _)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show F.Nonempty from ⟨a,ha⟩))
  calc
    F.card * (∑ x ∈ A, (O x).card) = ∑ x ∈ A, F.card * (O x).card := mul_sum _ _ _
    _ ≤ ∑ x ∈ A, 8192*d^2 * (F.filter fun i => x ∉ rareSet Q H i).card :=
      sum_le_sum fun x _ => freq x
    _ = 8192*d^2 * ∑ x ∈ A, (F.filter fun i => x ∉ rareSet Q H i).card :=
      (mul_sum _ _ _).symm
    _ ≤ 8192*d^2 * (F.card * (2*u+1+(d-(Q a).card)+e)) :=
      Nat.mul_le_mul_left _ total
    _ = _ := by ring

end UBound
end

namespace UBound
open Finset
variable {n d : ℕ}

lemma boundPin2 (F : Fam n) (ne : F.Nonempty) (g : Word n → ℕ)
    (hd : 0 < d) (small : ∀ i ∈ F, g i ≤ 4*d) :
    ∃ u : ℕ, ∃ L ⊆ F, L.Nonempty ∧ F.card ≤ 8*d*L.card ∧ ∀ i ∈ L, g i = u := by
  obtain ⟨u,_,L,lf,ln,sz,fix⟩ := pin F ne g (range (8*d))
    (fun i hi => mem_range.mpr ((small i hi).trans_lt (by omega))) (card_range _).le
  exact ⟨u,L,lf,ln,sz,fix⟩

lemma cascade2 {f d l q h y v k : ℕ} (fl : f ≤ 2*d*l)
    (lq : l ≤ 8*d*q) (qh : q ≤ 8*d*h) (hy : h ≤ 8*d*y)
    (yv : y ≤ 8*d*v) (vk : v ≤ 8*d*k) : f ≤ (8*d)^6*k := by
  calc
    _ ≤ 8*d*(8*d*(8*d*(8*d*(8*d*(8*d*k))))) :=
      (fl.trans (Nat.mul_le_mul_right _ (show 2*d ≤ 8*d by omega))).trans
        (Nat.mul_le_mul_left _ (lq.trans (Nat.mul_le_mul_left _ (qh.trans
          (Nat.mul_le_mul_left _ (hy.trans (Nat.mul_le_mul_left _ (yv.trans
          (Nat.mul_le_mul_left _ vk)))))))))
    _ = _ := by ring

end UBound

namespace UBound

lemma small2 {n d q h k u e s y v p w z δ f K : ℕ}
    (hd : 0 < d) (room : 2^8192*d^2 ≤ n) (hs : 32 ≤ s)
    (low : 2^(16*s) ≤ d) (high : d ≤ 2^(32*s)) (hn : n ≤ 2^(128*s))
    (hu : 2^s+1000*s ≤ u) (se : s*e ≤ u) (uq : q+u=d)
    (eq : q+2*h+k=d+6*e) (lk : y+v ≤ k) (pl : 2*p ≤ y+v) (py : p ≤ y)
    (budget : δ ≤ 2*(s*(k-(y+v)))) (width : w ≤ 4*(u+3*e)+2*δ)
    (zle : z ≤ 2*u+1+δ+e) (lower : n^d < 2*f) (fk : f ≤ (8*d)^6*K)
    (count : 2^(8192*h) * K ≤ 2^(2^s : ℕ)*n^h * (n^p *
      (2^(w+2*p) * (16384*(2*d)^2)^(y-p) *
      (4^(h+k) * (2^(2*z) * (8192*d^2)^v * n^(q+h)))))) : False := by
  generalize (2:ℕ)^s = a at hu count
  have hn0 : 0 < n := (Nat.mul_pos (pow_pos (by decide : 0 < (2:ℕ)) 8192)
    (pow_pos hd 2)).trans_le room
  have fee : 2*(8*d)^6 ≤ 2^(19+192*s) := by
    calc
      _ ≤ 2*(8*2^(32*s))^6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ high) _)
      _ = _ := by
        rw [show (8:ℕ) = 2^3 by decide, ← pow_add, ← pow_mul, ← pow_succ',
          show (3+32*s)*6+1 = 19+192*s by omega]
  have loss : n^(6*e) ≤ 2^(768*u) := by
    calc
      _ ≤ (2^(128*s))^(6*e) := Nat.pow_le_pow_left hn _
      _ = 2^(768*(s*e)) := by rw [← pow_mul, show 128*s*(6*e) = 768*(s*e) by ring]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ se)
  let t := 19+192*s+a+(w+2*p)+16*(y-p)+2*(h+k)+2*z+13*v+768*u
  have te : t ≤ 1000*u+4*δ := by
    have fine := (Nat.mul_le_mul_right e hs).trans se
    unfold t
    omega
  have spare : 1000*u ≤ 8192*h+8192*(k-p) := by omega
  have scaled : 2^(4*δ) ≤ d^(2*(k-(y+v))) := by
    calc
      _ ≤ 2^((16*s)*(2*(k-(y+v)))) := Nat.pow_le_pow_right (by decide) (by
        rw [show (16*s)*(2*(k-(y+v))) = 32*(s*(k-(y+v))) by ring]
        omega)
      _ = (2^(16*s))^(2*(k-(y+v))) := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left low _
  have bits : 2^t * d^(2*((y-p)+v)) ≤ 2^(8192*h) * n^(k-p) := by
    calc
      _ ≤ 2^(8192*h+8192*(k-p)+4*δ) * d^(2*((y-p)+v)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (te.trans (Nat.add_le_add_right spare _)))
      _ = 2^(8192*h) * 2^(8192*(k-p)) * 2^(4*δ) * d^(2*((y-p)+v)) := by
        rw [pow_add, pow_add]
      _ ≤ 2^(8192*h) * 2^(8192*(k-p)) * d^(2*(k-(y+v))) * d^(2*((y-p)+v)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ scaled)
      _ = 2^(8192*h) * (2^8192*d^2)^(k-p) := by
        rw [mul_assoc _ (d^(2*(k-(y+v)))) _, ← pow_add d,
          show 2*(k-(y+v))+2*((y-p)+v) = 2*(k-p) by omega, mul_pow,
          ← pow_mul (2:ℕ) 8192 (k-p), ← pow_mul d 2 (k-p), mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)
  have bound : 2^(8192*h) * (2*f) * n^(6*e) ≤ 2^(8192*h) * n^d * n^(6*e) := by
    calc
      _ ≤ 2^(8192*h) * (2*((8*d)^6*K)) * n^(6*e) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fk))
      _ = (2*(8*d)^6) * (2^(8192*h)*K) * n^(6*e) := by ac_rfl
      _ ≤ 2^(19+192*s) * (2^a*n^h * (n^p *
          (2^(w+2*p) * (16384*(2*d)^2)^(y-p) *
          (4^(h+k) * (2^(2*z) * (8192*d^2)^v * n^(q+h)))))) * 2^(768*u) :=
        Nat.mul_le_mul (Nat.mul_le_mul fee count) loss
      _ = 2^t * d^(2*((y-p)+v)) * n^(h+p+(q+h)) := by
        unfold t
        rw [show 16384*(2*d)^2 = 2^16*d^2 by ring, show (8192:ℕ) = 2^13 by decide,
          show (4:ℕ) = 2^2 by decide, ← pow_mul (2:ℕ) 2 (h+k), Nat.mul_add 2 (y-p) v]
        simp only [pow_add, mul_pow, ← pow_mul]
        ac_rfl
      _ ≤ 2^(8192*h) * n^(k-p) * n^(h+p+(q+h)) := Nat.mul_le_mul_right _ bits
      _ = _ := by
        rw [mul_assoc, mul_assoc (2^(8192*h)) (n^d), ← pow_add n, ← pow_add n,
          show k-p+(h+p+(q+h)) = d+6*e by omega]
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left lower (pow_pos (by decide : 0 < (2:ℕ)) (8192*h)))
    (pow_pos hn0 (6*e)))

end UBound

namespace UBound
open Finset
variable {n d s : ℕ}

lemma from2 (F L : Fam n) (a b : Word n) (Q H A B : Word n → Pool n) (P J : Pool n)
    (options : Fin n → Finset ℕ)
    (hd : 0 < d) (hn : 0 < n) (room : 2^8192*d^2 ≤ n) (hs : 8193 ≤ s)
    (low : 2^(16*s) ≤ d) (high : d ≤ 2^(32*s)) (upper : n ≤ 2^(128*s))
    (lower : n^d < 2*F.card) (fa : a ∈ F)
    (sub : L ⊆ F) (fl : F.card ≤ 2*d*L.card)
    (hp : P.card ≤ 1024*d^2) (hj : J.card ≤ 4*d)
    (aj : rareSet Q H a ⊆ J) (bj : rareSet Q H b ⊆ J) (ag : Same a b (univ \ J))
    (opt : ∀ c ∈ F, ∀ x ∉ rareSet Q H c, pos c x ∈ options x)
    (freq : ∀ x, F.card * (options x).card ≤ 8192*d^2 * (F.filter fun i => x ∉ rareSet Q H i).card)
    (avg : 128 * (∑ j ∈ F, (jointCost Q H a j - d)) ≤ F.card)
    (val : ∀ c ∈ F, valid Q H P d c)
    (ta : ∀ i, Tight Q H a i (A i)) (tb : ∀ i, Tight Q H b i (B i))
    (hu : ∀ i ∈ L, 2^s+1000*s ≤ d-(Q i).card)
    (sel : ∀ i ∈ L, (∑ j ∈ F, (d-(Q j).card)) ≤ 2*(d-(Q i).card)*F.card ∧
      s*loss2 Q H a b J d i ≤ d-(Q i).card)
    (charge : ∀ i ∈ L, ∀ e : ℕ, loss2 Q H a b J d i ≤ e → d-(Q i).card ≤ 2*(s*e) →
      let l := length3 (A i) (B i) J (H i) (rareSet Q H i)
      let w := width3 J (rareSet Q H a) (rareSet Q H b)
      let δ := (d-(Q a).card)+(d-(Q b).card)
      let m := (Q i).card+2*(H i).card
      m+l ≤ d+6*e ∧ δ ≤ 2*(s*((d+6*e-m)-l)) ∧
        w ≤ 4*((d-(Q i).card)+3*e)+2*δ) : False := by
  classical
  have ln : L.Nonempty := by
    have pos := card_pos.mpr (show F.Nonempty from ⟨a,fa⟩)
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,card_empty,mul_zero] at fl
    omega
  have qsmall (i : Word n) (hi : i ∈ L) : (Q i).card ≤ d :=
    (card_le_card subset_union_left).trans (val i (sub hi)).2.2
  obtain ⟨q,D,dl,dn,ld,dq⟩ := boundPin2 L ln (fun i => (Q i).card) hd
    (fun i hi => (qsmall i hi).trans (by omega))
  obtain ⟨o,ho⟩ := id dn
  have qd : q ≤ d := (dq o ho).ge.trans (qsmall o (dl ho))
  let u := d-q
  let e := u/s
  have uq : q+u=d := Nat.add_sub_of_le qd
  have hlarge : 2^s+1000*s ≤ u := by
    have le := hu o (dl ho)
    rw [dq o ho] at le
    exact le
  have sg : 0 < s := by omega
  have more : s ≤ u := (show s ≤ 1000*s by omega).trans ((Nat.le_add_left _ _).trans hlarge)
  obtain ⟨se,ue,eu⟩ := allowance2 (by omega) more
  change s*e ≤ u at se
  change u ≤ 2*(s*e) at ue
  change 6*e ≤ u at eu
  have data (i : Word n) (hi : i ∈ D) :
      (∑ j ∈ F, (d-(Q j).card)) ≤ 2*u*F.card ∧ loss2 Q H a b J d i ≤ e := by
    have si := sel i (dl hi)
    rw [dq i hi] at si
    exact ⟨si.1,(Nat.le_div_iff_mul_le sg).mpr (by rw [mul_comm]; exact si.2)⟩
  have caps (i : Word n) (hi : i ∈ D) : (A i).card ≤ d+e ∧ (B i).card ≤ d+e := by
    have l := (data i hi).2
    unfold loss2 at l
    rw [← (ta i).2.2,← (tb i).2.2] at l
    omega
  obtain ⟨h,G,gd,gn,dg,gh⟩ := boundPin2 D dn (fun i => (H i).card) hd (by
    intro i hi
    have le : (H i).card ≤ d :=
      (card_le_card subset_union_right).trans (val i (sub (dl hi))).2.2
    omega)
  obtain ⟨y,I,ig,ine,gi,iy⟩ := boundPin2 G gn
    (fun i => (extras3 (A i) (B i) J (H i)).card) hd (by
      intro i hi
      have := caps i (gd hi)
      exact (card_le_card sdiff_subset).trans ((card_union_le _ _).trans (by omega)))
  obtain ⟨v,M,mi,mn,im,mv⟩ := boundPin2 I ine
    (fun i => (visible (A i) (B i) (rareSet Q H i)).card) hd (by
      intro i hi
      have := caps i (gd (ig hi))
      exact (card_le_card (Subset.trans sdiff_subset inter_subset_left)).trans (by omega))
  obtain ⟨p,K,km,kn,mk,kp⟩ := boundPin2 M mn
    (fun i => (smaller (A i) (B i) J (rareSet Q H i)).card) hd (by
      intro i hi
      have := caps i (gd (ig (mi hi)))
      refine (card_le_card (smaller_sub (show H i ⊆ rareSet Q H i from subset_union_right))).trans ?_
      exact (card_le_card sdiff_subset).trans ((card_union_le _ _).trans (by omega)))
  have ki := km.trans mi
  have kg := ki.trans ig
  have kd := kg.trans gd
  have kl := kd.trans dl
  have kf := kl.trans sub
  obtain ⟨c,hc⟩ := id kn
  have ch := charge c (kl hc) e (data c (kd hc)).2 (by rw [dq c (kd hc)]; exact ue)
  dsimp only at ch
  unfold length3 at ch
  rw [dq c (kd hc),iy c (ki hc),mv c (km hc),gh c (kg hc)] at ch
  let k := d+6*e-(q+2*h)
  have eq : q+2*h+k = d+6*e := Nat.add_sub_of_le (by omega)
  have pl := small_half (A c) (B c) J (H c) (rareSet Q H c) subset_union_right
  unfold length3 at pl
  rw [iy c (ki hc),mv c (km hc),kp c hc] at pl
  have py : p ≤ y := by
    rw [← kp c hc,← iy c (ki hc)]
    exact card_le_card (smaller_sub subset_union_right)
  let z := 2*u+1+(d-(Q a).card)+e
  have osl (i : Word n) (hi : i ∈ K) : ∑ x ∈ A i, (options x).card ≤ 8192*d^2*z :=
    optionSum2 fa val freq avg (data i (kd hi)).1
      (Subset.trans subset_union_left (Subset.trans subset_union_left (ta i).1))
      (caps i (kd hi)).1
  have count := ulam_frequency_encoding K a b A B Q H J P options hd hn kn hs
    (q := q) (h := h) (k := k) (p := p) (by omega) (by omega) hj hp aj bj ag
    (fun i _ => ta i) (fun i _ => tb i) (fun i hi => by have := caps i (kd hi); omega)
    (fun i hi => ⟨val i (kf hi),dq i (kd hi),gh i (kg hi)⟩)
    (y := y) (v := v) (fun i hi => ⟨iy i (ki hi),mv i (km hi),kp i hi⟩)
    osl (fun i hi => opt i (kf hi))
  exact small2 hd room (by omega) low high upper hlarge se uq eq (by omega) pl py ch.2.1 ch.2.2
    (z := z) (by unfold z; omega) lower (cascade2 fl ld dg gi im mk) count

end UBound

namespace UBound
open Finset
variable {n d s : ℕ}
lemma heavy2 (F : Fam n) (hd : 0 < d) (hn : 0 < n)
    (room : 2^8192*d^2 ≤ n) (hs : 8193 ≤ s)
    (low : 2^(16*s) ≤ d) (high : d ≤ 2^(32*s)) (upper : n ≤ 2^(128*s))
    (anti : Anti F d) (lower : n^d < 2*F.card) :
    ∃ (R : Pool n) (b : Word n) (G : Fam n), R.card ≤ d ∧
      d ≤ R.card+(2^s+1000*s) ∧ G ⊆ F ∧ F.card ≤ 2*G.card ∧
      ∀ a ∈ G, dist a b (univ \ R) ≤ 2^s+1000*s := by
  classical
  have hf := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨Q,H,P,options,ml,val,thin,opt,freq,avg⟩ := choice2 F hf hd anti
  by_cases hit : ∃ b ∈ F, d-(Q b).card ≤ 2^s+1000*s
  · obtain ⟨b,hb,le⟩ := hit
    obtain ⟨G,gf,gs,ga⟩ := center2 F Q H b d (avg b hb)
    exact ⟨Q b,b,G,(card_le_card subset_union_left).trans (val b hb).2.2,
      by omega,gf,gs,fun i hi => (ga i hi).trans le⟩
  have wide (i : Word n) (hi : i ∈ F) : 2^s+1000*s ≤ d-(Q i).card :=
    (lt_of_not_ge (fun h => hit ⟨i,hi,h⟩)).le
  obtain ⟨⟨a,b⟩,hab,mx⟩ := (F ×ˢ F).exists_max_image
    (fun z => priority2 Q H s z.1 z.2) (hf.product hf)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have max2 (i : Word n) (hi : i ∈ F) (j : Word n) (hj : j ∈ F) :
      priority2 Q H s i j ≤ priority2 Q H s a b := mx (i,j) (mem_product.mpr ⟨hi,hj⟩)
  have basele := (dist_mono a b (subset_univ (joint Q H a b))).trans (dist_of_lcs (anti a ha b hb))
  obtain ⟨W,ws,wl,we,ag⟩ := ulam_distance_witness (le_refl (dist a b (joint Q H a b)))
  have small := wl.trans (Nat.mul_le_mul_left _ basele)
  let J := coverSet Q H a b ∪ W
  have hj : J.card ≤ 4*d := by
    have ax : (rareSet Q H a).card ≤ d := (val a ha).2.2
    have bx : (rareSet Q H b).card ≤ d := (val b hb).2.2
    have := card_union_le (rareSet Q H a) (rareSet Q H b)
    have := card_union_le (rareSet Q H a ∪ rareSet Q H b) W
    unfold J coverSet
    omega
  have aj : rareSet Q H a ⊆ J := Subset.trans subset_union_left subset_union_left
  have bj : rareSet Q H b ⊆ J := Subset.trans subset_union_right subset_union_left
  have same : Same a b (univ \ J) := ag.mono (by
    intro x hx
    simp [J,joint,coverSet] at hx ⊢
    tauto)
  have lo (i : Word n) (hi : i ∈ F) : 2*s+1 ≤ d-(Q i).card := by
    exact (show 2*s+1 ≤ 1000*s by omega).trans ((Nat.le_add_left _ _).trans (wide i hi))
  have ht := lossTotal2 F Q H a b J hd hj thin (avg a ha) (avg b hb)
  obtain ⟨L,lf,fl,sel⟩ := pick2 F (fun i => d-(Q i).card) _ hf
    (fun i hi => ⟨lo i hi,Nat.sub_le d _⟩) ht
  choose A ta using fun c : Word n => tight_exists Q H a c
  choose B tb using fun c : Word n => tight_exists Q H b c
  exfalso
  refine from2 F L a b Q H A B P J options hd hn room hs low high upper lower ha lf fl ml hj
    aj bj same opt freq (avg a ha) val ta tb (fun i hi => wide i (lf hi)) sel ?_
  intro i hi e le ue
  exact row2 (s := s) (by omega) (val a ha) (val b hb) (val i (lf hi)) (ta i) (tb i) ws we wl le ue
    (max2 a ha i (lf hi)) (max2 b hb i (lf hi))

end UBound

open UBound Finset

theorem ulam_quadratic_concentration :
    ∃ C : ℕ, 0 < C ∧ ∀ (n d : ℕ) (F : Fam n), 0 < d → d ≤ n → C*d^2 < n →
      Anti F d → n.descFactorial d ≤ F.card →
      ∃ (Q : Pool n) (b : Word n) (t : ℕ) (G : Fam n),
        t^6 ≤ d ∧ Q.card ≤ d ∧ d ≤ Q.card+t ∧ G ⊆ F ∧ F.card ≤ 2*G.card ∧
        ∀ a ∈ G, UBound.dist a b (univ \ Q) ≤ t := by
  obtain ⟨C,hc,bc,sc⟩ := bigScale
  refine ⟨C,hc,?_⟩
  intro n d F hd _ room anti big
  by_cases high : 2^601*d^3 < n
  · have e : 2 * cubeCut d < n := by
      rw [cubeCut,← mul_assoc,← pow_succ']
      exact high
    obtain ⟨Q,b,hq,eq⟩ := at_target3 F anti big e
    refine ⟨Q,b,0,F,by simp,hq.le,by omega,Subset.rfl,by omega,?_⟩
    intro i hi
    rw [eq] at hi
    exact (dist_zero (mem_cylinder.mp hi)).le
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) room
  have rn := (Nat.mul_le_mul_right (d^2) bc).trans room.le
  have sm : 4*d^2 < n :=
    (Nat.mul_le_mul_right _ ((show 4 ≤ (2:ℕ)^8192 from
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ 8192 by decide)).trans bc)).trans_lt room
  have lower := (desc_lower sm).trans_le (Nat.mul_le_mul_left 2 big)
  obtain ⟨s,hs,low,up,nu,hu,exp⟩ := sc n d hd room (le_of_not_gt high)
  obtain ⟨R,b,G,r,th,gf,gs,ga⟩ := heavy2 F hd hn rn hs low up nu anti lower
  exact ⟨R,b,_,G,(Nat.pow_le_pow_left hu 6).trans exp,r,th,gf,gs,ga⟩
