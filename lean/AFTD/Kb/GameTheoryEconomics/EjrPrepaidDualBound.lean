import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs

/-!
# ejr_prepaid_dual_bound

Topic: social_choice   Node: 71e68c707935

Provenance: helper lemma. IN-3506, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Dual obstruction to ejr_prepaid_schemes_exist for fixed promotions and a fixed prepaid list. A violation excludes all choices of prices and scales for these two lists. It is one direction of the linear programming interpretation tested by ejr_prepaid_dual.

Take a set S among n voters, seed D and a family F of voter sets. Give each voter in D two initial hits. Choose promotions P in F whose union in S outside D has cardinality times a at least n times the size of P. A prepaid list M in F must contain every promotion and may repeat members. Write h for initial hits plus memberships in M, u for the indicator of voters in S outside D and the promotions. For some positive integer K assign natural prices c and balances r. On S require c≤K, r≤K(1+h) and r+c max(0,t+1−h−u)+Ku≤K(1+t). Require a times the sum of balances in S to be at least K times the sum of n times the list length and a times the combined sizes of D and S. For each member of F on which h never exceeds t require a times the sum of its prices to be at least Kn. For natural n,a,t assume these conditions and that every member of F is contained in S. Fix a natural N, a list L from F whose members have h at most t throughout, and natural voter losses b. Let x be multiplicity in L. Assume b≤N and b max(0,t+1−h−u)≤x throughout S. Then N times (n times the length of M plus a times the size of D), plus n times the length of L, plus a times the sum of b in S, is at most a times the sum over S of N min(h,t+1−u)+x.
-/

namespace EJRPrepaid
open EJRThree Finset
set_option maxHeartbeats 1600000

lemma dualPoint {s h u d m N b K c r x : ℕ} (hu : u ≤ s) (dm : d = s - h - u) (mm : m = min h (s - u))
    (cp : c≤K) (lo : r≤K*(1+h)) (up : r+c*d+K*u≤K*s)
    (xv : d*b≤x) (bv : b≤N) :
    N*r + c*x + K*b ≤ K*(N*(1+m)+x) := by
  have eq : m+d+u = s := by omega
  have low : r≤K*(1+m) := by
    rcases le_total h (s-u) with l|l
    · rw [mm,min_eq_left l]
      exact lo
    have e : m+u = s := by omega
    linarith only [up,congrArg (fun z => K*z) e,Nat.zero_le (c*d),Nat.zero_le K]
  have a := Nat.mul_le_mul_left b up
  have bb := Nat.mul_le_mul_left (N-b) low
  have cc := Nat.mul_le_mul_right (x-d*b) cp
  have e := Nat.sub_add_cancel bv
  have f := Nat.sub_add_cancel xv
  linarith only [a,bb,cc,congrArg (fun z => K*b*z) eq,
    congrArg (fun z => z*r) e,congrArg (fun z => z*(K*(1+m))) e,
    congrArg (fun z => c*z) f,congrArg (fun z => K*z) f]

end EJRPrepaid
open EJRPrepaid EJRThree Finset

theorem ejr_prepaid_dual_bound {n a t K : ℕ} {S D : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} {M : Blocks n} {c r : Fin n → ℕ}
    (h : ∀ G ∈ F, G ⊆ S) (test : scheme S D F P a t K M c r)
    (N : ℕ) (L : Blocks n) (b : Fin n → ℕ)
    (un : ∀ G ∈ L, G ∈ F ∧ ∀ i ∈ G, initial D M i ≤ t)
    (loss : ∀ i ∈ S, b i≤N ∧ (t+1-initial D M i-jr (rest S D P) i)*b i≤deg L i) :
    N*(M.length*n + D.card*a) + L.length*n + (∑ i ∈ S, b i)*a ≤
      (∑ i ∈ S, (N*min (initial D M i) (t+1-jr (rest S D P) i) + deg L i))*a := by
  obtain ⟨kp,_,_,_,_,loc,bal,fee⟩ := test
  have v := priceSum (a:=a) (S:=S) L c (K*n) (by
    intro G g
    obtain ⟨f,w⟩ := un G g
    exact ⟨h G f,fee G f w⟩)
  have pt (i) (hi : i ∈ S) :
      N*r i + c i*deg L i + K*b i ≤
      K*(N+(N*min (initial D M i) (t+1-jr (rest S D P) i) + deg L i)) := by
    obtain ⟨cp,lo,up⟩ := loc i hi
    obtain ⟨bv,xv⟩ := loss i hi
    have l : jr (rest S D P) i≤t+1 := by unfold jr; split_ifs <;> omega
    have y := dualPoint (s:=t+1) l (h:=initial D M i) rfl
      (m:=min (initial D M i) (t+1-jr (rest S D P) i)) rfl cp lo
      (by simpa only [add_comm 1 t] using up) xv bv
    linarith only [y]
  have all := sum_le_sum pt
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at all ⊢
  apply Nat.le_of_mul_le_mul_left _ kp
  linarith only [Nat.mul_le_mul_right a all,v,Nat.mul_le_mul_left N bal]
