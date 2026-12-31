import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDenseReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_batch_ledger

Topic: social_choice   Node: d3e5cb9c1af4

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Purchase each member t−1 times, promote A and add q/(tL) to baseline prices on fresh voters of the union. Check both endpoints at the smallest relevant hit counts and charge repeated mass in the global budget.

Take n voters, seed set D inside S and integral t≥4. Measure mass as a times the number of voters and charge n per purchase. Demands in F lie in S and have mass at least (t+1)n/t. An active demand pays less than n at price one on seeds and (t−1)/t elsewhere. S(B) sums positive parts of fresh demand masses minus n. W(B) counts fresh mass with multiplicity beyond one. Take a family B of demands each with fresh mass greater than n, seed degree at most one in B, and a subfamily A affordable for promotion. Suppose 0<L, 0≤q≤L and q(|A|+|B|)n + t L S(B) + t² L W(B) ≤ L |A| n. If no prepaid scheme exists, some active demand G avoids each seed of B and all voters covered twice or more by B. Then q times its fresh overlap with B is strictly below L times its own fresh excess over n, for this same G.
-/

namespace EJRBatch
open Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B P Q : Finset (Finset (Fin n))}

def bill (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) (t L q : ℕ) (i : Fin n) :=
  (t-1)*L + L*jr D i + q*jr (fv D B) i

def credit (D : Finset (Fin n)) (A B : Finset (Finset (Fin n))) (t L q : ℕ) (i : Fin n) :=
  t*L*(1+jr D i+(t-1)*jr (zone B) i)+(L-q)*jr (fv D A) i -
    ((t-1)*L+q)*jr (fv D B) i

lemma fee (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) (G : Finset (Fin n))
    (t L q : ℕ) :
    (∑ i ∈ G, bill D B t L q i) = G.card*((t-1)*L)+L*(D ∩ G).card+q*(G ∩ fv D B).card := by
  have sum (X : Finset (Fin n)) : ∑ i ∈ G, jr X i = (G ∩ X).card := by
    have z : G.filter (fun i => i ∈ X) = G ∩ X := by ext;simp
    simp only [jr,← sum_filter,sum_const,smul_eq_mul,mul_one,z]
  simp only [bill,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,sum,inter_comm D G]

lemma miss {L q : ℕ} (ht : 4≤t) (size : (t+1)*n ≤ G.card*(t*a))
    (cheap : (∑ i ∈ G, bill D B t L q i)*a < t*L*n) :
    active D a t G ∧ q*(G ∩ fv D B).card*a < L*((G \ D).card*a - n) := by
  rw [fee] at cheap
  have act : active D a t G := by
    by_contra! z
    unfold active at z
    push Not at z
    linarith only [cheap,Nat.mul_le_mul_left L z,Nat.zero_le (q*(G ∩ fv D B).card*a)]
  have e := card_sdiff_add_card_inter G D
  rw [inter_comm] at e
  refine ⟨act,?_⟩
  have up : (G \ D).card*a ≤ (G \ D).card*a-n+n := by omega
  linarith only [cheap,Nat.mul_le_mul_left L size,
    congrArg (fun k => L*k*a) e, Nat.mul_le_mul_left L up,
    congrArg (fun k => L*k*G.card*a) (Nat.sub_add_cancel (show 1≤t by omega))]

lemma occ {i : Fin n} :
    i ∈ zone B ↔ 0 < deg B.toList i := by
  rw [← EJRReserve.pos_hits,Finset.toList_toFinset]
  rfl

lemma degFilter (B : Finset (Finset (Fin n))) (i : Fin n) :
    deg B.toList i = (B.filter fun G => i ∈ G).card := by
  unfold deg
  have e := B.nodup_toList.filter (fun G => decide (i ∈ G))
  rw [← List.toFinset_card_of_nodup e]
  congr 1
  ext
  simp

lemma cash {L q : ℕ} (ht : 4≤t) (lq : q ≤ L) (ab : A ⊆ B)
    {i : Fin n} (si : i ∈ S) :
    let h := initial D (copies B.toList (t-1)) i
    let u := jr (rest S D A) i
    bill D B t L q i ≤ t*L ∧ credit D A B t L q i ≤ t*L*(1+h) ∧
      credit D A B t L q i+bill D B t L q i*(t+1-h-u)+t*L*u ≤ t*L*(1+t) := by
  let low := 2*jr D i+(t-1)*jr (zone B) i
  have lower : low ≤ initial D (copies B.toList (t-1)) i := by
    have b : jr (zone B) i ≤ deg B.toList i := by
      unfold jr
      split
      next v => exact occ.mp v
      exact Nat.zero_le _
    unfold initial low
    rw [often,show bonus D i=2*jr D i by by_cases d : i ∈ D <;> simp [bonus,jr,d]]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _
  let u := jr (rest S D A) i
  have e : rest S D A = (S \ D) \ zone A := rfl
  suffices z : bill D B t L q i ≤ t*L ∧ credit D A B t L q i ≤ t*L*(1+low) ∧
      credit D A B t L q i+bill D B t L q i*(t+1-low-u)+t*L*u ≤ t*L*(1+t) from
    ⟨z.1,EJRStrip.local_mono z.1 z.2.1 z.2.2 lower le_rfl⟩
  have pay : credit D A B t L q i + ((t-1)*L+q)*jr (fv D B) i =
      t*L*(1+jr D i+(t-1)*jr (zone B) i)+(L-q)*jr (fv D A) i := by
    apply Nat.sub_add_cancel
    have le : (t-1)*L+q ≤ t*L := by
      linarith only [lq,congrArg (· * L) (Nat.sub_add_cancel (show 1≤t by omega))]
    have y : jr (fv D B) i ≤ 1 := by unfold jr; split <;> omega
    exact (Nat.mul_le_mul le y).trans ((Nat.mul_le_mul_left (t*L)
      (show 1 ≤ 1+jr D i+(t-1)*jr (zone B) i by omega)).trans (Nat.le_add_right _ _))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lq
  have sub : i ∈ zone A → i ∈ zone B := fun x => bigger ab x
  have tz : 4+k-1=3+k := by omega
  by_cases d : i ∈ D
  · by_cases b : i ∈ zone B <;>
      simp [bill,jr,low,u,e,zone_eq,si,d,b,tz,
        show 4+k+1-(2+(3+k))=0 by omega,show 4+k+1-2=3+k by omega] at pay ⊢ <;>
      repeat' first | apply And.intro | nlinarith
  by_cases b : i ∈ zone B
  · by_cases w : i ∈ zone A <;>
      simp [bill,jr,low,u,e,zone_eq,si,d,b,w,tz,show 4+k+1-(3+k)=2 by omega] at pay ⊢ <;>
      repeat' first | apply And.intro | nlinarith
  have w : i ∉ zone A := fun a => b (sub a)
  simp [bill,jr,low,u,e,zone_eq,si,d,b,w,tz] at pay ⊢
  repeat' first | apply And.intro | nlinarith

end EJRBatch
open EJRBatch Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000

theorem ejr_batch_ledger {n a t L q : ℕ} {S D : Finset (Fin n)}
    {F A B : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (lp : 0<L) (lq : q≤L) (ab : A ⊆ B) (bf : B ⊆ F) (s : thin D B)
    (paid : A.card*n ≤ (fv D A).card*a)
    (big : ∀ G ∈ B, n < (G \ D).card*a)
    (budget : q*(A.card+B.card)*n+t*L*surplus D B a+t*t*L*ovr D B a ≤ L*A.card*n)
    (fail : ¬possible S D F a t) :
    ∃ G ∈ F, active D a t G ∧ Disjoint G (D ∩ zone B) ∧
      (∀ i ∈ G, (B.filter fun H => i ∈ H).card ≤ 1) ∧
      q*(G ∩ fv D B).card*a < L*((G \ D).card*a - n) := by
  let M := copies B.toList (t-1)
  have sub := covered h bf
  have tp : 0 < t := by omega
  have asp := (cost (covered h (ab.trans bf))).mpr paid
  have scale : 0<t*L := Nat.mul_pos tp lp
  have money :
      t*L*(M.length*n+(D.card+S.card)*a) ≤ (∑ i ∈ S, credit D A B t L q i)*a := by
    have localSum : (∑ i ∈ S, (t*L*(1+jr D i+(t-1)*jr (zone B) i)+(L-q)*jr (fv D A) i)) ≤
        (∑ i ∈ S, credit D A B t L q i) + ∑ i ∈ S, ((t-1)*L+q)*jr (fv D B) i := by
      rw [← sum_add_distrib]
      exact sum_le_sum (fun i _ => by unfold credit; omega)
    have aSub : fv D A ⊆ S := by rw [zone_eq]; exact sdiff_subset.trans ((bigger ab).trans sub)
    have bs : fv D B ⊆ S := by rw [zone_eq]; exact sdiff_subset.trans sub
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,sumJ ds,sumJ sub,
      sumJ aSub,sumJ bs] at localSum
    have m := ejr_batch_union h bf s
    have x := sx big
    have y : (fv D B).card*a ≤ B.card*n+surplus D B a := by omega
    have l1 : t-1+1=t := by omega
    have l2 : L-q+q=L := by omega
    have len : M.length=(t-1)*B.card := by simp [M,long]
    rw [len]
    linarith only [Nat.mul_le_mul_right a localSum,budget,
      Nat.mul_le_mul_left ((t-1)*L) m,Nat.mul_le_mul_left (L-q) paid,
      Nat.mul_le_mul_left ((t-1)*L+q) y,
      congrArg (fun k => k*L*B.card*n) l1,congrArg (fun k => k*L*ovr D B a*t) l1,
      congrArg (fun k => k*L*surplus D B a) l1,congrArg (fun k => k*A.card*n) l2,
      Nat.zero_le (t*L*ovr D B a),Nat.mul_le_mul_right (surplus D B a) lq]
  have found : ∃ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) ∧
      (∑ i ∈ G, bill D B t L q i)*a < t*L*n := by
    by_contra! no
    apply fail
    refine ⟨A,t*L,M,bill D B t L q,credit D A B t L q,scale,ab.trans bf,asp,?_,?_,
      fun _ si => cash ht lq ab si,money,no⟩
    · intro G g
      exact bf (Finset.mem_toList.mp ((EJRThree.mem B.toList (t-1) G).mp g).2)
    exact fun G g => (EJRThree.mem B.toList (t-1) G).mpr ⟨by omega,Finset.mem_toList.mpr (ab g)⟩
  obtain ⟨G,g,l,z⟩ := found
  obtain ⟨ac,ineq⟩ := miss ht (h G g).2 z
  refine ⟨G,g,ac,disjoint_left.mpr ?_,?_,ineq⟩
  · intro i ig b
    have y := occ.mp (mem_inter.mp b).2
    have v := l i ig
    rw [initial,bonus,if_pos (mem_inter.mp b).1,often] at v
    have := Nat.mul_le_mul_left (t-1) y
    omega
  intro i ig
  rw [← degFilter]
  have v := l i ig
  rw [initial,often] at v
  by_contra! large
  have := Nat.mul_le_mul_left (t-1) large
  omega
