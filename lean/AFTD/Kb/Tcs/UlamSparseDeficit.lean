import AFTD.Prelude
import AFTD.Kb.Tcs.UlamShortExterior
import AFTD.Kb.Tcs.UlamConditionedShifts
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRobustPopular

/-!
# ulam_sparse_deficit

Topic: combinatorics   Node: f6e8f3f08c98

Provenance: original. Related work: IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See state/campaigns/ulam_anticode_conjecture/coupling.md. Quantitative stability below the square-root scale. Compare the large-length stability in arXiv:2612.40620 and the pointwise exclusion in ulam_interval_exclusion. This is a cross-family statement requiring no within-family diameter bounds.

Let n=d+t with positive d and let r be a positive integer such that n+1≤2^r and 2^100 r²≤t. Fix an order v on a set V of t labels. Let F,G be finite sets of permutations of the n labels. Suppose F is nonempty and each of its permutations disagrees with v on V, while every permutation in G agrees with v on V. Every pair with one permutation in F and one in G must have a common subsequence of length at least t. Write M=n!/t!. If 2^(2^300 r^4)(M−|G|)≤M, then 2^(2^120 r^3)|F| < M−|G|.
-/

set_option maxHeartbeats 1200000
section

namespace UNear
open Finset UBound

-- A common order on a fixed set of positions determines each position.
private lemma slot_le {n : ℕ} {a b : Word n} {B : Pool n}
    (ord : Same a b B) (slots : B.image (pos a) = B.image (pos b))
    (i : Fin n) (hi : i ∈ B) : pos b i ≤ pos a i := by
  by_contra! lt
  let D := B.filter fun j => pos a j < pos b j
  have ne : D.Nonempty := ⟨i,mem_filter.mpr ⟨hi,lt⟩⟩
  obtain ⟨k,hk,first⟩ := D.exists_min_image (pos a) ne
  obtain ⟨kb,gap⟩ := mem_filter.mp hk
  have mem : pos a k ∈ B.image (pos b) := by
    rw [← slots]
    exact mem_image_of_mem (pos a) kb
  obtain ⟨j,jb,eq⟩ := mem_image.mp mem
  have earlier := (ord j jb k kb).mpr (eq.trans_lt gap)
  exact earlier.not_ge (first j (mem_filter.mpr ⟨jb,earlier.trans_eq eq.symm⟩))

-- Record the exterior positions and the projected word together.
private lemma projected_mass {n d : ℕ} (dn : d ≤ n) (V : Pool n)
    (size : (univ \ V).card = d) (u : Word n → Word d)
    (recover : ∀ x y, u x = u y → Same x y (univ \ V))
    (a : Word n) (F : Fam n) (same : ∀ x ∈ F, Same x a V)
    (l r : ℕ) (mass : l*n.descFactorial d ≤ r*F.card) :
    l*d.factorial ≤ r*(F.image u).card := by
  classical
  let B : Pool n := univ \ V
  let key (x : Word n) := (B.image (pos x),u x)
  let labels := (range n).powersetCard d ×ˢ F.image u
  have into (x : Word n) (hx : x ∈ F) : key x ∈ labels := by
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,mem_image_of_mem u hx⟩
    · exact image_subset_iff.mpr fun i _ => mem_range.mpr (x.symm i).isLt
    exact (card_image_of_injective B (show Function.Injective (pos x) from
      fun _ _ h => pos_inj x h)).trans size
  have inj : Set.InjOn key (F : Set (Word n)) := by
    intro x hx y hy eq
    have slots : B.image (pos x) = B.image (pos y) := congrArg Prod.fst eq
    have ord : Same x y B := recover x y (congrArg Prod.snd eq)
    refine UBound.fill x y B ?_ ?_
    · apply ((same x hx).trans (same y hy).symm).mono
      intro i hi
      by_contra hv
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨mem_univ _,hv⟩)
    exact fun i hi => le_antisymm (slot_le ord.symm slots.symm i hi) (slot_le ord slots i hi)
  have count : F.card ≤ n.choose d * (F.image u).card := by
    simpa only [labels,card_product,card_powersetCard,card_range] using
      card_le_card_of_injOn (s := F) (t := labels) key (fun x hx => into x hx) inj
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos dn)
  calc
    _ = l*n.descFactorial d := by rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]
    _ ≤ r*F.card := mass
    _ ≤ r*(n.choose d * (F.image u).card) := Nat.mul_le_mul_left _ count
    _ = _ := by ring

lemma approach {n d t J q D : ℕ} (dn : n=d+t) (pay : 2^20*(J+1) ≤ q^2)
    (large : 2^54*(1+Nat.clog 2 (d+1)) ≤ D) (V : Pool n) (vt : V.card=t)
    (a c : Word n) (F G : Fam n) (same : ∀ x ∈ F, Same x a V)
    (pure : ∀ y ∈ G, Same y c V) (mass : n.descFactorial d ≤ 2^J*F.card)
    (full : 3*n.descFactorial d ≤ 4*G.card)
    (cross : ∀ x ∈ F, ∀ y ∈ G, t ≤ ulam_lcs n x y) :
    UBound.dist c a V ≤ 2*D+q := by
  classical
  let B : Pool n := univ \ V
  have size : B.card = d := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ V),card_univ,Fintype.card_fin,vt]
    omega
  obtain ⟨u,e,inside,trace,metric,_,_⟩ := ULocal.project B size
  have all : univ.image e = B := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => inside i) ?_
    rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin,size]
  have recover (x y : Word n) (eq : u x = u y) : Same x y B := by
    rw [← all,← trace x y univ,eq]
    exact Same.refl _ _
  have dn' : d ≤ n := by omega
  have left := projected_mass dn' V size u recover a F same 1 (2^J) (by rwa [one_mul])
  have right := projected_mass dn' V size u recover c G pure 3 4 full
  rw [one_mul] at left
  obtain ⟨X,hX,Y,hY,short⟩ :=
    ulam_short_exterior pay large (F.image u) (G.image u) left right
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
  have transfer : UBound.dist c a V ≤ UBound.dist x y V := by
    obtain ⟨U,_,sz,matchV⟩ := deletion x y V
    have agree : Same c a (V \ U) :=
      ((pure y hy).symm.mono sdiff_subset).trans
        (matchV.symm.trans ((same x hx).mono sdiff_subset))
    exact (UBound.dist_le (U := U) agree).trans sz.le
  have dis : Disjoint V B := disjoint_left.mpr fun _ hi hb => (mem_sdiff.mp hb).2 hi
  have tot : V ∪ B = univ := union_sdiff_of_subset (subset_univ V)
  have combined := UBound.dist_add x y dis
  rw [tot,← metric x y,dist_univ (u x) (u y),dist_univ x y] at combined
  have long := cross x hx y hy
  omega

end UNear

end

section

namespace UNear
open Finset

private lemma power_loss {a b n : ℕ} (ab : a ≤ b) (up : b ≤ a+n) (k : ℕ) :
    b*b^k ≤ b*a^k + k*n*b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : a^k*b ≤ a^(k+1) + n*b^k := by
      calc
        _ ≤ a^k*(a+n) := Nat.mul_le_mul_left _ up
        _ = a^(k+1) + n*a^k := by rw [pow_succ]; ring
        _ ≤ _ := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab _))
    rw [pow_succ b k]
    linarith only [Nat.mul_le_mul_right b ih, Nat.mul_le_mul_left b step]

private lemma power_ratio {a b n : ℕ} (ab : a ≤ b) (up : b ≤ a+n)
    (small : 2*n^2 < b) : b^n ≤ 2*a^n := by
  have bp : 0 < b := by omega
  refine Nat.le_of_mul_le_mul_left ?_ bp
  linarith only [power_loss ab up n, Nat.mul_le_mul_right (b^n) small.le]

private lemma desc_ratios {n N : ℕ} (nn : N = (n+2)^6) :
    N^n ≤ 2*N.descFactorial n ∧ (N+n).descFactorial n ≤ 2*N^n := by
  have le : n ≤ N := by
    have h := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ 6 by decide)
    rw [pow_one] at h
    omega
  have room : 2*n^2 < N := by
    calc
      _ < 2*(n+2)^2 := by linarith only [Nat.zero_le n]
      _ ≤ (n+2)^4*(n+2)^2 := Nat.mul_le_mul_right _
        ((show 2 ≤ (2 : ℕ)^4 by decide).trans (Nat.pow_le_pow_left (by omega) _))
      _ = N := by rw [← pow_add, nn]
  constructor
  · have lower : (N-n)^n ≤ N.descFactorial n :=
      (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ N) n) n).trans
        (Nat.pow_sub_le_descFactorial N n)
    exact (power_ratio (a := N-n) (by omega) (by omega) room).trans
      (Nat.mul_le_mul_left 2 lower)
  · exact (Nat.descFactorial_le_pow (N+n) n).trans
      (power_ratio (a := N) (by omega) (by omega) (by omega))

private lemma factor_budget {n N r B : ℕ} (rp : 1 ≤ r) (nn : N = (n+2)^6)
    (nl : n+2 ≤ 2^(2*r)) (bb : B ≤ 2^80*r) :
    4*N^B ≤ 2^(2^90*r^2) := by
  have upper : N ≤ 2^(12*r) := by
    calc
      _ = (n+2)^6 := nn
      _ ≤ (2^(2*r))^6 := Nat.pow_le_pow_left nl _
      _ = _ := by rw [← pow_mul, show 2*r*6 = 12*r by ring]
  have r2 : 1 ≤ r^2 := by simpa using Nat.pow_le_pow_left rp 2
  have budget : 2+12*r*B ≤ 2^90*r^2 := by
    calc
      _ ≤ 2*r^2 + 12*r*(2^80*r) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ bb)
      _ = (2+12*2^80)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  calc
    _ ≤ 2^2*(2^(12*r))^B := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left upper _)
    _ = 2^(2+12*r*B) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) budget

lemma factors {n d t B L N r : ℕ} (dn : n = d+t) (rp : 1 ≤ r)
    (nn : N = (n+2)^6) (nl : n+2 ≤ 2^(2*r)) (bt : B ≤ t) (bb : B ≤ 2^80*r)
    (good : 2*((t+1)*(N-L+(t-B)).choose (t-B)) ≤ (N+(t-B)).choose (t-B)) :
    N.choose t * N^d ≤ 2*(n.descFactorial d*N.choose n) ∧
      n.descFactorial d*(N+n).choose n ≤ 2^(2^90*r^2) *
        (((N+(t-B)).choose (t-B) - (t+1)*(N-L+(t-B)).choose (t-B)) * N^d) := by
  have fac : t.factorial * n.descFactorial d = n.factorial := by
    simpa only [show n-d = t by omega] using
      Nat.factorial_mul_descFactorial (show d ≤ n by omega)
  obtain ⟨low, high⟩ := desc_ratios nn
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos t)
    calc
      _ = N.descFactorial t * N^d := by
        rw [Nat.descFactorial_eq_factorial_mul_choose N t, mul_assoc]
      _ ≤ N^t*N^d := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow N t)
      _ = N^n := by rw [← pow_add, show t+d = n by omega]
      _ ≤ 2*N.descFactorial n := low
      _ = _ := by
        rw [Nat.descFactorial_eq_factorial_mul_choose N n, ← fac]
        ring
  · let k := t-B
    let K := (N+k).choose k
    let W := K - (t+1)*(N-L+k).choose k
    have keep : K ≤ 2*W := by
      unfold W K k
      omega
    have base : N^k ≤ t.factorial*K := by
      calc
        _ ≤ (N+k+1-k)^k := Nat.pow_le_pow_left (by omega) _
        _ ≤ (N+k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
        _ = k.factorial*K := Nat.descFactorial_eq_factorial_mul_choose _ _
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.factorial_le (Nat.sub_le t B))
    have splitpow : N^n = N^B*N^k*N^d := by
      rw [← pow_add, ← pow_add, show B+k+d = n by unfold k; omega]
    have ratio : n.descFactorial d*(N+n).choose n ≤ 2*N^B*(K*N^d) := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos t)
      calc
        _ = (N+n).descFactorial n := by
          rw [← mul_assoc, fac, Nat.descFactorial_eq_factorial_mul_choose (N+n) n]
        _ ≤ 2*N^n := high
        _ = 2*N^B*(N^k*N^d) := by rw [splitpow]; ring
        _ ≤ 2*N^B*((t.factorial*K)*N^d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ base)
        _ = _ := by ring
    calc
      _ ≤ 2*N^B*(K*N^d) := ratio
      _ ≤ 2*N^B*((2*W)*N^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ keep)
      _ = (4*N^B)*(W*N^d) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (factor_budget rp nn nl bb)

end UNear

end

section

namespace UNear
open Finset

-- In a block of l rows each increment is at least the first increment.
private lemma increments (c j l : ℕ) :
    c.choose (j+1) + l * c.choose j ≤ (c+l).choose (j+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := Nat.choose_le_choose j (Nat.le_add_right c l)
    rw [Nat.succ_mul l, show c + l.succ = c+l+1 by omega, Nat.choose_succ_succ']
    omega

private lemma double_block (a l k : ℕ) (pay : a+1 ≤ l*k) :
    2 * (a+k).choose k ≤ (a+l+k).choose k := by
  cases k with
  | zero => simp at pay
  | succ j =>
    let c := a + (j+1)
    have rel : c.choose (j+1) * (j+1) = c.choose j * (a+1) := by
      rw [Nat.choose_succ_right_eq, show c-j = a+1 by dsimp [c]; omega]
    have grow : c.choose (j+1) ≤ l * c.choose j := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
      calc
        _ ≤ c.choose (j+1) * (l*(j+1)) := Nat.mul_le_mul_left _ pay
        _ = l * (c.choose (j+1) * (j+1)) := by ring
        _ = _ := by rw [rel, mul_assoc]
    calc
      _ = c.choose (j+1) + c.choose (j+1) := two_mul _
      _ ≤ c.choose (j+1) + l * c.choose j := Nat.add_le_add_left grow _
      _ ≤ (c+l).choose (j+1) := increments c j l
      _ = _ := by rw [show c+l = a+l+j.succ by dsimp [c]; omega]

private lemma blocks (a l k s : ℕ) (lp : 0 < l) (pay : a+s*l ≤ l*k) :
    2^s * (a+k).choose k ≤ (a+s*l+k).choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul s l] at pay ⊢
    rw [pow_succ', mul_assoc, ← Nat.add_assoc a (s*l) l]
    exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans
      (double_block (a+s*l) l k (by omega))

lemma chooseCost {n t N r : ℕ} (rp : 1 ≤ r) (nn : N=(n+2)^6) (tn : t ≤ n)
    (nl : n+2 ≤ 2^(2*r)) (wide : 2^100*r^2 ≤ t) :
    ∃ L : ℕ, L ≤ N ∧ (4*(2^60*r)+1)*L*20000 ≤ N ∧
      2*((t+1)*(N-L+(t-2^80*r)).choose (t-2^80*r)) ≤
        (N+(t-2^80*r)).choose (t-2^80*r) := by
  let k := t - 2^80*r
  let D := 2^90*r^2
  let s := 2*r+1
  let l := N / D
  have r2 : r ≤ r^2 := Nat.le_self_pow (by decide : 2 ≠ 0) r
  have dp : 0 < D := by dsimp [D]; omega
  have dk : 2*D ≤ k := by dsimp [D, k]; omega
  have nt : n+2 ≤ N := by
    rw [nn]
    exact Nat.le_self_pow (by decide : 6 ≠ 0) (n+2)
  have dn : D ≤ N := by dsimp [k] at dk; omega
  have lp : 0 < l := Nat.div_pos dn dp
  have bill : D*l ≤ N := Nat.mul_div_le _ _
  have pay : N ≤ l*k := by
    calc
      N = D*l + N%D := (Nat.div_add_mod N D).symm
      _ ≤ D*l + D*l :=
        Nat.add_le_add_left ((Nat.mod_lt N dp).le.trans (Nat.le_mul_of_pos_right _ lp)) _
      _ = l*(2*D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ dk
  have budget : (4*(2^60*r)+1)*s*20000 ≤ D := by
    calc
      _ ≤ (2^63*r)*(3*r)*20000 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by dsimp [s]; omega))
      _ = (2^63*3*20000)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide : (2:ℕ)^63*3*20000 ≤ 2^90)
  have sd : s ≤ D := by dsimp [s, D]; omega
  have ls : s*l ≤ N := (Nat.mul_le_mul_right _ sd).trans bill
  refine ⟨s*l, ls, ?_, ?_⟩
  · calc
      _ = ((4*(2^60*r)+1)*s*20000)*l := by ring
      _ ≤ D*l := Nat.mul_le_mul_right _ budget
      _ ≤ N := bill
  · have mult : 2*(t+1) ≤ 2^s := by
      dsimp only [s]
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (by omega)
    have h := blocks (N-s*l) l k s lp (by rw [Nat.sub_add_cancel ls]; exact pay)
    rw [Nat.sub_add_cancel ls] at h
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ mult).trans h

end UNear

end

section
namespace UNear

lemma price {r h J e : ℕ} (rp : 1 ≤ r) (huge : 2^300*r^4 ≤ h)
    (charge : J=h+2^120*r^3+r+3*r*e)
    (near : e ≤ 2*(2^60*r)+2^10*((J+1).sqrt+1)) :
    64*r*(2^90*r^2 + (J+1)) < 64*r*(h-1) + (J+1) := by
  let x := (J+1).sqrt
  have xh : 2^150*r^2 ≤ x := by
    apply Nat.le_sqrt.mpr
    rw [show 2^150*r^2*(2^150*r^2) = 2^300*r^4 by rw [mul_mul_mul_comm,← pow_add,← pow_add]]
    omega
  have rx : r ≤ x := by
    have := Nat.le_mul_of_pos_right r rp
    rw [sq] at xh
    omega
  have xp : 1 ≤ x := by omega
  have ex : e ≤ 2^62*x := by
    change e ≤ 2*(2^60*r)+2^10*(x+1) at near
    omega
  have extra : 2^90*r^2 + (J+1) + 1 ≤ h+2^92*(r*x) := by
    have re := Nat.mul_le_mul_left r ex
    have rr := Nat.mul_le_mul_left r rx
    have ww : 2^120*r^3 ≤ r*x := by
      exact le_trans (b := r*(2^150*r^2)) (by rw [show r*(2^150*r^2) = 2^150*r^3 by ring]; exact Nat.mul_le_mul_right _ (by decide)) (Nat.mul_le_mul_left r xh)
    have lx := Nat.le_mul_of_pos_right r xp
    rw [sq]
    rw [mul_assoc 3 r e] at charge
    rw [mul_left_comm r (2^62)] at re
    omega
  have fee := Nat.mul_le_mul_left (64*r) extra
  rw [Nat.mul_add (64*r) h,show 64*r*(2^92*(r*x))=2^98*r^2*x by ring] at fee
  have save := Nat.mul_le_mul_right x xh
  have lower : 0 < r^2*x := by positivity
  have sqr : x*x ≤ J+1 := Nat.sqrt_le _
  have hp : 0 < h := lt_of_lt_of_le (by positivity) huge
  have eq : 64*r*h = 64*r*(h-1)+64*r := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  rw [Nat.mul_add (64*r) _ 1,mul_one] at fee
  rw [mul_assoc (2^150)] at save
  rw [mul_assoc (2^98)] at fee
  omega

lemma expo {r h J : ℕ} {s : ℝ} (rp : 1 ≤ r) (se : s=2-1/(64*r))
    (cost : 64*r*(2^90*r^2+(J+1)) < 64*r*(h-1)+(J+1)) :
    (2:ℝ)^(2^90*r^2) * ((2:ℝ)^(J+1))^(s-1) < (2:ℝ)^(h-1) := by
  let k := 2^90*r^2
  have rr : (0:ℝ) < r := by exact_mod_cast rp
  have le : 64*(r:ℝ)*((k:ℝ)+((J+1:ℕ):ℝ)) <
      64*(r:ℝ)*((h-1:ℕ):ℝ)+((J+1:ℕ):ℝ) := by exact_mod_cast cost
  change (2:ℝ)^k * _ < _
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
  rw [se]
  field_simp
  linarith only [le]

lemma impossible {N n d t h J K A F G : ℕ} {s : ℝ}
    (nn : n ≤ N) (np : 0 < N) (dn : n=d+t) (sp : 1 < s)
    (ratio : N.choose t * N^d ≤ 2*(n.descFactorial d*N.choose n))
    (bill : n.descFactorial d*(N+n).choose n ≤ 2^K * (A*N^d))
    (big : n.descFactorial d ≤ 2^J*F)
    (tiny : 2^(h-1)*(n.descFactorial d - G) ≤ n.descFactorial d)
    (bound : (A:ℝ)*(N:ℝ)^d * (((F:ℝ)*N.choose n)/(N.choose t*(N:ℝ)^d))^(s-1) ≤
       ((n.descFactorial d - G : ℕ):ℝ)*(N+n).choose n)
    (strict : (2:ℝ)^K * ((2:ℝ)^(J+1))^(s-1) < (2:ℝ)^(h-1)) : False := by
  let M := n.descFactorial d
  let P := A*N^d
  let C := (N+n).choose n
  let R := ((F:ℝ)*N.choose n)/(N.choose t*(N:ℝ)^d)
  have pay : N.choose t * N^d ≤ 2^(J+1)*(F*N.choose n) := by
    refine ratio.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ big)).trans_eq ?_)
    ring
  have nr : (0:ℝ)<N := by exact_mod_cast np
  have ct : (0:ℝ)<N.choose t := by exact_mod_cast Nat.choose_pos (show t ≤ N by omega)
  have ample : (1:ℝ) ≤ (2:ℝ)^(J+1)*R := by
    unfold R
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast pay
  have amp := Real.one_le_rpow ample (sub_nonneg.mpr sp.le)
  have nr' : 0 ≤ R := by unfold R; positivity
  rw [Real.mul_rpow (by positivity) nr'] at amp
  have mp : 0 < M := Nat.descFactorial_pos.mpr (by omega)
  have cp : 0 < C := Nat.choose_pos (by omega)
  have pp : 0 < P := Nat.pos_of_ne_zero fun e => by
    have u : M*C ≤ 2^K*P := bill
    rw [e,mul_zero] at u
    exact (Nat.not_lt_of_le u) (Nat.mul_pos mp cp)
  have cheap : (2:ℝ)^(h-1) * ((M-G:ℕ):ℝ) * C ≤ (2:ℝ)^K * P :=
    by exact_mod_cast (Nat.mul_le_mul_right C tiny).trans bill
  have bd : (P:ℝ)*R^(s-1) ≤ ((M-G:ℕ):ℝ)*C := by
    unfold P
    rw [Nat.cast_mul,Nat.cast_pow]
    exact bound
  have cost : (2:ℝ)^(h-1) * ((P:ℝ)*R^(s-1)) ≤ (2:ℝ)^K * P :=
    (mul_le_mul_of_nonneg_left bd (by positivity)).trans (by rw [← mul_assoc]; exact cheap)
  have u : (2:ℝ)^(h-1) * R^(s-1) ≤ (2:ℝ)^K := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<P)
    exact le_trans (le_of_eq (by ring)) cost
  apply (not_lt_of_ge _ strict)
  calc
    _ ≤ (2:ℝ)^(h-1) * (((2:ℝ)^(J+1))^(s-1)*R^(s-1)) :=
      le_mul_of_one_le_right (by positivity) amp
    _ = ((2:ℝ)^(h-1) * R^(s-1)) * ((2:ℝ)^(J+1))^(s-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right u (by positivity)

end UNear

end

section
namespace UNear

lemma exponent {r N : ℕ} (rp : 1 ≤ r) (np : 0 < N) (nl : N ≤ 2^(12*r)) :
    ∃ s : ℝ, s=2-1/(64*r) ∧ 1 < s ∧ s < 2 ∧
      800*(1/20000) ≤ (s-1)*(N:ℝ)^(2*(s-2)) := by
  have rr : (1:ℝ) ≤ r := by exact_mod_cast rp
  have rp' : (0:ℝ) < r := by linarith
  let s : ℝ := 2-1/(64*r)
  have hp : 0 < 1/((64:ℝ)*r) := by positivity
  have bound : 1/((64:ℝ)*r) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have sn : 3/2 ≤ s := by unfold s; linarith
  have sl : s < 2 := by unfold s; linarith
  have le : (-1:ℝ) ≤ ((12*r:ℕ):ℝ)*(2*(s-2)) := by
    unfold s
    push_cast
    field_simp
    <;> linarith
  have low : (1:ℝ)/2 ≤ (N:ℝ)^(2*(s-2)) := calc
    _ = (2:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one,one_div]
    _ ≤ (2:ℝ)^(((12*r:ℕ):ℝ)*(2*(s-2))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) le
    _ = ((2:ℝ)^(12*r))^(2*(s-2)) := Real.rpow_natCast_mul (by norm_num) _ _
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast nl) (by linarith)
  exact ⟨s,rfl,by linarith,sl,by nlinarith⟩

lemma sizes {n t N r : ℕ} (rp : 1 ≤ r) (nn : N=(n+2)^6) (tn : t ≤ n)
    (nl : n+1 ≤ 2^r) (wide : 2^100*r^2 ≤ t) :
    ∃ L : ℕ, L ≤ N ∧
      (4*((2^60*r:ℕ):ℝ)+1)*L ≤ N*((1:ℝ)/20000) ∧
      2*((t+1)*(N-L+(t-2^80*r)).choose (t-2^80*r)) ≤ (N+(t-2^80*r)).choose (t-2^80*r) ∧
      2^80*r ≤ t ∧ n+2 ≤ 2^(2*r) ∧ N ≤ 2^(12*r) ∧
      12*(N : ℝ) < Real.exp (((2^60*r:ℕ):ℝ)*(1/20000)^2/1024) := by
  have nl' : n+2 ≤ 2^(2*r) := by
    refine le_trans (b := 2^(r+1)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ]
    omega
  obtain ⟨L,ln,small,good⟩ := chooseCost rp nn tn nl' wide
  have bt : 2^80*r ≤ t := by
    rw [sq] at wide
    have := Nat.le_mul_of_pos_right r rp
    omega
  refine ⟨L,ln,?_,good,bt,nl',?_,?_⟩
  · rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num : (0:ℝ)<20000)]
    exact_mod_cast small
  · rw [nn]
    exact (Nat.pow_le_pow_left nl' 6).trans_eq (by rw [← pow_mul]; ring_nf)
  have cl := (Nat.clog_le_of_le_pow nl : Nat.clog 2 (n+1) ≤ r)
  have charge : 2^54*(1+Nat.clog 2 (n+1)) ≤ 2^60*r := by omega
  have np : 0 < N := by rw [nn]; positivity
  have np' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : (12:ℝ)<96*n)
    (by positivity)) (USeq.cost nn charge)

end UNear

end

section
namespace UNear
open Finset UBound

lemma level {M B T H : ℕ} (hp : 1 ≤ H) (pos : 0 < B) (close : 2^H*T ≤ M) (cover : T ≤ B) :
    ∃ h : ℕ, H ≤ h ∧ M ≤ 2^h*B ∧ 2^(h-1)*T ≤ M := by
  classical
  let P := fun h : ℕ => H ≤ h ∧ M ≤ 2^h*B
  have ex : ∃ h, P h := by
    refine ⟨H+M,by omega,?_⟩
    exact (show M ≤ 2^(H+M) from (Nat.lt_two_pow_self (n:=H+M)).le.trans'
      (by omega)).trans (Nat.le_mul_of_pos_right _ pos)
  let h := Nat.find ex
  obtain ⟨hh,hb⟩ := (show P h from Nat.find_spec ex)
  refine ⟨h,hh,hb,?_⟩
  by_cases z : H=h
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 2) (show h-1 ≤ H by omega))) close
  have u : ¬P (h-1) := Nat.find_min ex (show h-1 < h by omega)
  have v : 2^(h-1)*B < M := lt_of_not_ge fun p => u ⟨by omega,p⟩
  exact (Nat.mul_le_mul_left _ cover).trans v.le

lemma select {n t d h W r : ℕ} (dn : n=d+t)
    (V : Pool n) (vt : V.card=t) (c : Word n) (F : Fam n) (fn : F.Nonempty)
    (ht : 4 ≤ t) (nl : n+1 ≤ 2^r)
    (mass : n.descFactorial d ≤ 2^h*(2^W*F.card)) :
    ∃ (e : ℕ) (U : Fam n) (a : Word n), U ⊆ F ∧ a ∈ U ∧ UBound.dist c a V = e ∧
      (∀ x ∈ U, Same x a V) ∧ n.descFactorial d ≤ 2^(h+W+r+3*r*e)*U.card := by
  let f := fun a => UBound.dist c a V
  have inside (a) (_ : a ∈ F) : f a ∈ range (n+1) := by
    obtain ⟨T,sub,card,_⟩ := deletion c a V
    have := card_le_card sub
    apply mem_range.mpr
    unfold f
    omega
  obtain ⟨e,_,H,hf,ne,high,eq⟩ := pin F fn f _ inside (card_range (n+1)).le
  obtain ⟨U,uh,fee,same⟩ := USlice.local_split H V c vt ht (u:=e) (fun a ha => (eq a ha).le)
    H (Subset.refl H) ne
  have pos := Nat.pos_of_mul_pos_left ((card_pos.mpr ne).trans_le fee)
  obtain ⟨a,au⟩ := card_pos.mp pos
  refine ⟨e,U,a,uh.trans hf,au,eq _ (uh au),fun x hx => same x hx a au,?_⟩
  have price : 2*t*(t+1) ≤ 2^(3*r) := by
    have a1 : 2 ≤ 2^r := by omega
    have a2 : t ≤ 2^r := by omega
    have a3 : t+1 ≤ 2^r := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3).trans_eq (by
      rw [show 3*r = r+r+r by omega,pow_add,pow_add])
  calc
    _ ≤ 2^h*(2^W*F.card) := mass
    _ ≤ 2^h*(2^W*(2^r*((2^(3*r))^e*U.card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (high.trans (Nat.mul_le_mul nl
        (fee.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left price _))))))
    _ = _ := by rw [pow_add,pow_add,pow_add,pow_mul _ (3*r) e]; ring

end UNear

end

open Finset UBound

theorem ulam_sparse_deficit {n d t r : ℕ} (dn : n=d+t) (dp : 0 < d)
    (rp : 1 ≤ r) (nl : n+1 ≤ 2^r) (wide : 2^100*r^2 ≤ t)
    (V : Pool n) (vt : V.card=t) (v : Word n) (F G : Fam n)
    (fn : F.Nonempty) (out : ∀ a ∈ F, ¬ Same a v V)
    (pure : ∀ c ∈ G, Same c v V)
    (cross : ∀ a ∈ F, ∀ c ∈ G, t ≤ ulam_lcs n a c)
    (tiny : 2^(2^300*r^4)*(n.descFactorial d - G.card) ≤ n.descFactorial d) :
    2^(2^120*r^3)*F.card < n.descFactorial d - G.card := by
  classical
  by_contra! bad
  have hp : 2 ≤ 2^300*r^4 := by
    have : 0 < r^4 := by positivity
    omega
  have ht : 4 ≤ t := by
    have : 0 < r^2 := by positivity
    omega
  obtain ⟨h,high,mass,loss⟩ := UNear.level (by omega) (by
    have := card_pos.mpr fn
    positivity) tiny bad
  obtain ⟨e,U,a,uf,au,eq,same,big⟩ := UNear.select dn V vt v F fn ht nl mass
  let J := h+2^120*r^3+r+3*r*e
  have crossU (x) (hx : x ∈ U) := cross x (uf hx)
  have dense : 3*n.descFactorial d ≤ 4*G.card := by
    have h4 : 4 ≤ 2^(2^300*r^4) := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    have := (Nat.mul_le_mul_right (n.descFactorial d - G.card) h4).trans tiny
    omega
  let D := 2^60*r
  let q := 2^10*((J+1).sqrt+1)
  have pay : 2^20*(J+1) ≤ q^2 := by
    have b : J+1 < ((J+1).sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
    unfold q
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ b.le
  have large : 2^54*(1+Nat.clog 2 (d+1)) ≤ D := by
    have := Nat.clog_le_of_le_pow (show d+1 ≤ 2^r by omega)
    unfold D
    omega
  have near := UNear.approach dn pay large V vt a v U G same pure big dense crossU
  rw [eq] at near
  have charge := UNear.price (J:=J) rp high rfl near
  let N := (n+2)^6
  have np : 0 < N := by unfold N; positivity
  haveI : NeZero N := ⟨np.ne'⟩
  have nn : n ≤ N := by
    have := Nat.pow_le_pow_right (by omega : 0 < n+2) (show 1 ≤ 6 by decide)
    rw [pow_one] at this
    unfold N
    omega
  obtain ⟨L,ln,ls,good,bt,n2,n12,cost⟩ :=
    UNear.sizes (N:=N) rp rfl (show t ≤ n by omega) nl wide
  obtain ⟨s,se,lo,hi,gain⟩ := UNear.exponent rp np n12
  have exc : 4*(D:ℝ)+1 ≤ ((1:ℝ)/20000)*((2^80*r:ℕ):ℝ) := by
    have rr : (1:ℝ) ≤ r := by exact_mod_cast rp
    unfold D
    push_cast
    linarith
  have bound := ulam_ambient_fibre dn dp nn (show 0 < D by unfold D; positivity)
    (by norm_num : (0:ℝ)<1/20000) le_rfl cost lo hi gain bt ln exc ls
    V vt a v (out a (uf au)) U G ⟨a,au⟩ same pure crossU
  obtain ⟨ratio,bill⟩ := UNear.factors dn rp (N:=N) rfl n2 bt le_rfl good
  exact UNear.impossible nn np dn lo ratio bill big loss bound (UNear.expo rp se charge)
