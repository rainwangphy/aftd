import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_adaptive

Topic: social_choice   Node: 97462d8830de

Provenance: helper lemma. IN-3506, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Price reduction towards ejr_adaptive_high_purchases. The budget conditions on a prepaid list can be checked without enumerating subsequent patterns of ordinary JR hits. Reuses the list incidence summation from ejr_adaptive_linked_repairs.

Take a set S among n voters, seed D and a family F of voter sets. Give each voter in D two initial hits. Choose promotions P in F whose union in S outside D has cardinality times a at least n times the size of P. A prepaid list M in F must contain every promotion and may repeat members. Write h for initial hits plus memberships in M, u for the indicator of voters in S outside D and the promotions. For some positive integer K assign natural prices c and balances r. On S require c≤K, r≤K(1+h) and r+c max(0,t+1−h−u)+Ku≤K(1+t). Require a times the sum of balances in S to be at least K times the sum of n times the list length and a times the combined sizes of D and S. For each member of F on which h never exceeds t require a times the sum of its prices to be at least Kn. For natural n,a,t assume these data exist and every member of F is a nonempty subset of S. Then the promotions are affordable as above and the following holds. For every subset J of S outside D and the promotions, one hit is added on J. A list from F containing all promotions can then be chosen so that initial, J and list hits give each demand a voter with at least t+1 total hits. The sum of total hits truncated at t on S and multiplied by a must pay n times the length of this list and a times the combined sizes of D and J.
-/

namespace EJRPrepaid
open Finset EJRThree
set_option maxHeartbeats 1500000
variable {n a t K : ℕ} {S D J : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M L : Blocks n}

def bonus (D : Finset (Fin n)) (i : Fin n) := if i ∈ D then 2 else 0
def jr (J : Finset (Fin n)) (i : Fin n) := if i ∈ J then 1 else 0
def initial (D : Finset (Fin n)) (M : Blocks n) (i : Fin n) := bonus D i + deg M i
def rest (S D : Finset (Fin n)) (P : Finset (Finset (Fin n))) :=
  (S \ D) \ P.biUnion id
def afford (S D : Finset (Fin n)) (a : ℕ) (P : Finset (Finset (Fin n))) :=
  P.card*n + (rest S D P).card*a ≤ (S \ D).card*a

def works (S D J : Finset (Fin n)) (F P : Finset (Finset (Fin n))) (a t : ℕ) (L : Blocks n) :=
  (∀ G ∈ L, G ∈ F) ∧ (∀ G ∈ P, G ∈ L) ∧
    let v := fun i => (if i ∈ D then 2 else if i ∈ J then 1 else 0) +
      (L.filter fun G => decide (i ∈ G)).length
    L.length*n + (D.card+J.card)*a ≤ ∑ i ∈ S, min t (v i)*a ∧
    ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ v i

def scheme (S D : Finset (Fin n)) (F P : Finset (Finset (Fin n)))
    (a t K : ℕ) (M : Blocks n) (c r : Fin n → ℕ) :=
  0<K ∧ P ⊆ F ∧ afford S D a P ∧ inside F M ∧ (∀ G ∈ P, G ∈ M) ∧
    (∀ i ∈ S, let h := initial D M i
              let u := jr (rest S D P) i
              c i≤K ∧ r i≤K*(1+h) ∧
                r i + c i*(t+1-h-u) + K*u ≤ K*(1+t)) ∧
    K*(M.length*n+(D.card+S.card)*a) ≤ (∑ i ∈ S, r i)*a ∧
    ∀ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) → K*n ≤ (∑ i ∈ G, c i)*a

lemma localBound {h j u c r z : ℕ} (cp : c≤K) (low : r≤K*(1+h))
    (high : r+c*(t+1-h-u)+K*u ≤ K*(1+t)) (ju : j≤u) (free : z≤t+1-(h+j)) :
    r + c*z + K*j ≤ K*(1+min t (h+j+z)) := by
  rw [mul_add,mul_one,mul_min_of_nonneg _ _ (Nat.zero_le K),← min_add_add_left]
  apply le_min
  · have b : z+j≤t+1-h-u+u := by omega
    have e := Nat.mul_le_mul_left c b
    have w := Nat.mul_le_mul_right (u-j) cp
    have v := Nat.sub_add_cancel ju
    linarith only [high,e,w,congrArg (fun x => K*x) v,congrArg (fun x => c*x) v]
  linarith only [low,Nat.mul_le_mul_right z cp]

lemma walk (h : ∀ G ∈ F, G ⊆ S ∧ G.Nonempty) (t : ℕ) (b : Fin n → ℕ) :
    ∃ L : Blocks n, inside F L ∧
      (∀ G ∈ L, ∀ i ∈ G, b i ≤ t) ∧ (∀ i ∈ S, deg L i ≤ t+1-b i) ∧
      ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ b i+deg L i := by
  let ok (L : Blocks n) := inside F L ∧
    (∀ G ∈ L, ∀ i ∈ G, b i ≤ t) ∧ (∀ i ∈ S, deg L i ≤ t+1-b i)
  let left (L : Blocks n) := ∑ i ∈ S, (t+1-(b i+deg L i))
  have go (k : ℕ) (L : Blocks n) (l : ok L) (bd : left L ≤ k) :
      ∃ R : Blocks n, ok R ∧ ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ b i+deg R i := by
    induction k using Nat.strong_induction_on generalizing L with
    | h k ih =>
      by_cases v : ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ b i+deg L i
      · exact ⟨L,l,v⟩
      push Not at v
      obtain ⟨G,g,up⟩ := v
      have grow : ok (G::L) := by
        refine ⟨?_,?_,?_⟩
        · intro H m
          rcases List.mem_cons.mp m with e|e
          · exact e.symm ▸ g
          exact l.1 H e
        · intro H m
          rcases List.mem_cons.mp m with e|e
          · subst H
            intro i ig
            have := up i ig
            omega
          exact l.2.1 H e
        intro i hi
        have := l.2.2 i hi
        rw [more]
        split
        next ig => have := up i ig; omega
        next => omega
      have less : left (G::L) < left L := by
        apply sum_lt_sum
        · intro i hi
          rw [more]
          omega
        obtain ⟨i,ig⟩ := (h G g).2
        refine ⟨i,(h G g).1 ig,?_⟩
        have := up i ig
        rw [more,if_pos ig]
        omega
      exact ih _ (less.trans_le bd) _ grow le_rfl
  obtain ⟨L,⟨x,y,z⟩,e⟩ := go _ [] (by simp [ok,inside,EJRThree.nil]) le_rfl
  exact ⟨L,x,y,z,e⟩

lemma sumJ (js : J ⊆ S) : ∑ i ∈ S, jr J i = J.card := by
  have e : S.filter (fun i => i ∈ J) = J := by
    ext i
    exact mem_filter.trans ⟨And.right,fun j => ⟨js j,j⟩⟩
  unfold jr
  rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]

end EJRPrepaid
open EJRPrepaid EJRThree Finset

theorem ejr_prepaid_adaptive {n a t K : ℕ} {S D : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} {M : Blocks n} {c r : Fin n → ℕ}
    (h : ∀ G ∈ F, G ⊆ S ∧ G.Nonempty) (test : scheme S D F P a t K M c r) :
    P ⊆ F ∧ afford S D a P ∧ ∀ J ⊆ rest S D P, ∃ L, works S D J F P a t L := by
  obtain ⟨kp,p,pr,m,mp,loc,bal,fee⟩ := test
  refine ⟨p,pr,?_⟩
  intro J js
  let b := fun i => initial D M i + jr J i
  obtain ⟨L,l,un,cap,meet⟩ := walk h t b
  have sub : J ⊆ S := fun i hi => (mem_sdiff.mp (mem_sdiff.mp (js hi)).1).1
  have eq (i : Fin n) : start D J i + deg (M++L) i = b i + deg L i := by
    have d (hi : i ∈ J) := (mem_sdiff.mp (mem_sdiff.mp (js hi)).1).2
    by_cases y : i ∈ J
    · simp only [start,plus,b,initial,bonus,jr,if_neg (d y),if_pos y]; omega
    simp only [start,plus,b,initial,bonus,jr,if_neg y]; split_ifs <;> omega
  refine ⟨M++L,?_,?_,?_,?_⟩
  · intro G g
    rcases List.mem_append.mp g with u|u
    · exact m G u
    exact l G u
  · intro G g
    exact List.mem_append.mpr (.inl (mp G g))
  · have v := priceSum (a:=a) (S:=S) L c (K*n) (by
      intro G g
      refine ⟨(h G (l G g)).1,fee G (l G g) ?_⟩
      intro i ig
      have := un G g i ig
      unfold b at this
      omega)
    have one (i) (hi : i ∈ S) :
        r i + c i*deg L i + K*jr J i ≤ K*(1+min t (start D J i + deg (M++L) i)) := by
      rw [eq]
      obtain ⟨cp,lo,up⟩ := loc i hi
      have le : jr J i≤jr (rest S D P) i := by
        by_cases y : i ∈ J
        · simp [jr,y,js y]
        simp [jr,y]
      exact localBound cp lo up le (cap i hi)
    have all := sum_le_sum one
    simp only [sum_add_distrib,← mul_sum,sumJ sub,sum_const,smul_eq_mul,mul_one] at all
    change (M++L).length*n+(D.card+J.card)*a ≤
      ∑ i ∈ S, min t (start D J i + deg (M++L) i)*a
    rw [List.length_append,← sum_mul]
    apply Nat.le_of_mul_le_mul_left _ kp
    linarith only [Nat.mul_le_mul_right a all,v,bal]
  intro G g
  obtain ⟨i,ig,w⟩ := meet G g
  refine ⟨i,ig,?_⟩
  change t+1 ≤ start D J i + deg (M++L) i
  rwa [eq]
