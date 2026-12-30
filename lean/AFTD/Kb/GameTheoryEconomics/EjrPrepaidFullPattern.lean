import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs

/-!
# ejr_prepaid_full_pattern

Topic: social_choice   Node: d943f2ac1428

Provenance: helper lemma. IN-3506, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Normal form for ejr_prepaid_schemes_exist using the extension proof of ejr_prepaid_adaptive. It restricts where one needs to test the price condition by allowing only lists that already work at full JR.

Take a set S among n voters, seed D and a family F of voter sets. Give each voter in D two initial hits. Choose promotions P in F whose union in S outside D has cardinality times a at least n times the size of P. A prepaid list M in F must contain every promotion and may repeat members. Write h for initial hits plus memberships in M, u for the indicator of voters in S outside D and the promotions. For some positive integer K assign natural prices c and balances r. On S require c≤K, r≤K(1+h) and r+c max(0,t+1−h−u)+Ku≤K(1+t). Require a times the sum of balances in S to be at least K times the sum of n times the list length and a times the combined sizes of D and S. For each member of F on which h never exceeds t require a times the sum of its prices to be at least Kn. Suppose n,a,t are natural numbers, the given data pass these tests and every member of F is a nonempty subset of S. Append some list L. The extended list passes the same test with the same scale, prices and promotions and with each voter balance increased by its price times its L multiplicity. Moreover the extended list itself gives each demand a t+1 witness when every eligible voter receives the ordinary JR hit, and fits the clipped budget in this pattern.
-/

namespace EJRPrepaid
open EJRThree Finset
set_option maxHeartbeats 1500000

lemma spend {K c r u h t z : ℕ} (cp : c≤K) (lo : r≤K*(1+h))
    (up : r+c*(t+1-h-u)+K*u≤K*(1+t)) (space : z≤t+1-(h+u)) :
    r+c*z ≤ K*(1+(h+z)) ∧ r+c*z+c*(t+1-(h+z)-u)+K*u≤K*(1+t) := by
  constructor
  · linarith only [lo,Nat.mul_le_mul_right z cp]
  have e : z+(t+1-(h+z)-u)=t+1-h-u := by omega
  linarith only [up,congrArg (fun b => c*b) e]

end EJRPrepaid
open EJRPrepaid EJRThree Finset

theorem ejr_prepaid_full_pattern {n a t K : ℕ} {S D : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} {M : Blocks n} {c r : Fin n → ℕ}
    (h : ∀ G ∈ F, G ⊆ S ∧ G.Nonempty) (test : scheme S D F P a t K M c r) :
    ∃ L : Blocks n, scheme S D F P a t K (M++L) c (fun i => r i + c i*deg L i) ∧
      works S D (rest S D P) F P a t (M++L) := by
  obtain ⟨kp,p,pr,m,mp,loc,bal,fee⟩ := test
  let J := rest S D P
  let b := fun i => initial D M i + jr J i
  obtain ⟨L,l,un,cap,meet⟩ := walk h t b
  have sub : J ⊆ S := fun i hi => (mem_sdiff.mp (mem_sdiff.mp hi).1).1
  have it : inside F (M++L) := by
    intro G g
    rcases List.mem_append.mp g with u|u
    · exact m G u
    exact l G u
  have uses (G) (g : G ∈ P) : G ∈ M++L := List.mem_append.mpr (.inl (mp G g))
  have plusI (i : Fin n) : initial D (M++L) i = initial D M i+deg L i := by
    rw [initial,plus,initial,add_assoc]
  have eq (i : Fin n) : start D J i + deg (M++L) i = b i + deg L i := by
    have d (hi : i ∈ J) := (mem_sdiff.mp (mem_sdiff.mp hi).1).2
    by_cases y : i ∈ J
    · simp only [start,plus,b,initial,bonus,jr,if_neg (d y),if_pos y]; omega
    simp only [start,plus,b,initial,bonus,jr,if_neg y]; split_ifs <;> omega
  have v := priceSum (a:=a) (S:=S) L c (K*n) (by
    intro G g
    refine ⟨(h G (l G g)).1,fee G (l G g) ?_⟩
    intro i ig
    have := un G g i ig
    unfold b at this
    omega)
  have paid : K*((M++L).length*n+(D.card+S.card)*a) ≤
      (∑ i ∈ S, (r i+c i*deg L i))*a := by
    rw [sum_add_distrib,List.length_append]
    linarith only [v,bal]
  refine ⟨L,⟨kp,p,pr,it,uses,?_,paid,?_⟩,it,uses,?_,?_⟩
  · intro i hi
    obtain ⟨cp,lo,up⟩ := loc i hi
    dsimp only
    rw [plusI]
    exact ⟨cp,spend cp lo up (cap i hi)⟩
  · intro G g x
    apply fee G g
    intro i ig
    have e := x i ig
    rw [plusI] at e
    omega
  · have one (i) (hi : i ∈ S) :
        (r i + c i*deg L i) + K*jr J i ≤
        K*(1+min t (start D J i + deg (M++L) i)) := by
      rw [eq]
      obtain ⟨cp,lo,up⟩ := loc i hi
      exact localBound cp lo up le_rfl (cap i hi)
    have all := sum_le_sum one
    simp only [sum_add_distrib,← mul_sum,sumJ sub,sum_const,smul_eq_mul,mul_one] at all
    rw [sum_add_distrib] at paid
    change (M++L).length*n+(D.card+J.card)*a ≤
      ∑ i ∈ S, min t (start D J i + deg (M++L) i)*a
    rw [← sum_mul]
    apply Nat.le_of_mul_le_mul_left _ kp
    linarith only [Nat.mul_le_mul_right a all,paid]
  intro G g
  obtain ⟨i,ig,w⟩ := meet G g
  refine ⟨i,ig,?_⟩
  change t+1 ≤ start D J i + deg (M++L) i
  rwa [eq]
