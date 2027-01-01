import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_binary_half_obstruction

Topic: social_choice   Node: 999c7d0f7351

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Binary X-rays. Compare arXiv:2608.01442 §5, in particular Proposition 5.4, https://arxiv.org/pdf/2608.01442#page=15. Experiments 101013, 101031, 101041, 101049, 101054 and 101065. Refutes an attempted deletion induction even with fractional feasibility in place of the prefix inequalities. Both full interval marginals remain open.

For the explicit functions target and stock the following four conditions hold simultaneously. The 196 targets indexed by Fin 196 are strictly increasing. At each rank r in 0 through 260 the stock is two or it is one and r is at most target 0. There is a solution in halves with two binary marginals, witnessed by a table listing two consecutive copies of each target in increasing order and realizing twice each marginal, as in Fractional. There is no integral pairing of the pooled stock, even allowing free redistribution between the two columns, as in the negation of Integral.
-/

open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace RankHalf

def target (i : ℕ) := if i = 0 then 157 else if i < 4 then 161+i
    else if i < 109 then 162+i else 236+i

def stock (r : ℕ) := if r ≤ 51 ∨ r = 79 ∨ 81 ≤ r ∧ r ≤ 157 then 1 else 2

def full (P : ℕ → Bool) := ((List.range 261).filter P).flatMap fun r => [r,r]

def Fractional :=
  ∃ (P Q : ℕ → Bool) (table : List (ℕ × ℕ)),
    (∀ r : Fin 261, (P r.val).toNat + (Q r.val).toNat = stock r.val) ∧
    (table.map Prod.fst).Perm (full P) ∧
    (table.map Prod.snd).Perm (full Q) ∧
    table.map (fun (a,b) => a+b) = (List.range 196).flatMap fun i => [target i,target i]

def Integral :=
  ∃ A B : Fin 196 → Fin 261, (∀ i, (A i).val + (B i).val = target i.val) ∧
    ∀ f : ℕ → ℕ, (∑ i, (f (A i).val + f (B i).val)) = ∑ r ∈ range 261, stock r * f r

private def P (r : ℕ) := Nat.testBit 3705346855594118253554271520277965933470918732452263137267036334898027516168528 r
private def Q (r : ℕ) := Nat.testBit 3705346855594118253554271520277694793729027560419182041863458695771842932340399 r

private def table : List (ℕ × ℕ) := [
  (78,79),(78,79),(80,82),(84,78),(80,83),(81,82),(81,83),(84,80),
  (86,80),(88,78),(90,77),(90,77),(93,75),(93,75),(75,94),(75,94),
  (96,74),(96,74),(99,72),(99,72),(72,100),(72,100),(102,71),(102,71),
  (115,59),(115,59),(74,101),(74,101),(103,73),(103,73),(71,106),(71,106),
  (73,105),(73,105),(109,70),(109,70),(70,110),(70,110),(112,69),(112,69),
  (69,113),(69,113),(116,67),(116,67),(118,66),(118,66),(117,68),(117,68),
  (67,119),(67,119),(66,121),(66,121),(68,120),(68,120),(124,65),(124,65),
  (65,125),(65,125),(129,62),(129,62),(128,64),(128,64),(165,28),(165,28),
  (64,130),(64,130),(175,20),(175,20),(163,33),(163,33),(136,61),(136,61),
  (35,163),(35,163),(199,0),(199,0),(25,175),(25,175),(141,60),(141,60),
  (195,7),(195,7),(200,3),(200,3),(4,200),(4,200),(186,19),(186,19),
  (158,48),(158,48),(8,199),(8,199),(47,161),(47,161),(196,13),(196,13),
  (134,76),(134,76),(201,10),(201,10),(11,201),(11,201),(76,137),(76,137),
  (202,12),(202,12),(77,138),(77,138),(207,9),(207,9),(187,30),(187,30),
  (31,187),(31,187),(60,159),(60,159),(206,14),(206,14),(189,32),(189,32),
  (15,207),(15,207),(221,2),(221,2),(219,5),(219,5),(6,219),(6,219),
  (225,1),(225,1),(210,17),(210,17),(62,166),(62,166),(39,190),(39,190),
  (18,212),(18,212),(181,50),(181,50),(59,173),(59,173),(217,16),(217,16),
  (211,23),(211,23),(209,26),(209,26),(27,209),(27,209),(55,182),(55,182),
  (61,177),(61,177),(183,56),(183,56),(57,183),(57,183),(184,57),(184,57),
  (58,184),(58,184),(185,58),(185,58),(215,29),(215,29),(56,189),(56,189),
  (191,55),(191,55),(54,193),(54,193),(38,210),(38,210),(34,215),(34,215),
  (197,53),(197,53),(53,198),(53,198),(198,54),(198,54),(213,40),(213,40),
  (218,36),(218,36),(37,218),(37,218),(235,21),(235,21),(233,24),(233,24),
  (52,206),(52,206),(214,45),(214,45),(43,217),(43,217),(220,41),(220,41),
  (49,213),(49,213),(42,221),(42,221),(212,52),(212,52),(51,214),(51,214),
  (203,63),(203,63),(63,204),(63,204),(224,44),(224,44),(46,223),(46,223),
  (248,22),(248,22),(260,85),(260,85),(86,260),(87,259),(87,260),(88,259),
  (259,89),(259,89),(258,91),(258,91),(92,258),(92,258),(253,98),(253,98),
  (257,95),(257,95),(249,104),(249,104),(97,257),(97,257),(107,248),(107,248),
  (161,195),(161,195),(111,246),(111,246),(244,114),(244,114),(237,122),(237,122),
  (123,237),(123,237),(108,253),(108,253),(131,231),(131,231),(139,224),(139,224),
  (232,132),(232,132),(222,143),(222,143),(226,140),(226,140),(234,133),(234,133),
  (182,186),(182,186),(227,142),(227,142),(127,243),(127,243),(146,225),(146,225),
  (145,227),(145,227),(147,226),(147,226),(193,181),(193,181),(135,240),(135,240),
  (148,228),(148,228),(251,126),(251,126),(144,234),(144,234),(157,222),(157,222),
  (230,150),(230,150),(151,230),(151,230),(188,194),(188,194),(167,216),(167,216),
  (192,192),(192,192),(153,232),(153,232),(190,196),(190,196),(208,179),(208,179),
  (180,208),(180,208),(154,235),(154,235),(179,211),(179,211),(236,155),(236,155),
  (172,220),(172,220),(205,188),(205,188),(156,238),(156,238),(228,167),(228,167),
  (216,180),(216,180),(194,203),(194,203),(240,158),(240,158),(223,176),(223,176),
  (159,241),(159,241),(162,239),(162,239),(242,160),(242,160),(149,254),(149,254),
  (160,244),(160,244),(176,229),(176,229),(173,233),(173,233),(245,162),(245,162),
  (152,256),(152,256),(204,205),(204,205),(246,164),(246,164),(164,247),(164,247),
  (247,165),(247,165),(171,242),(171,242),(178,236),(178,236),(243,172),(243,172),
  (166,250),(166,250),(168,249),(168,249),(250,168),(250,168),(241,178),(241,178),
  (169,251),(169,251),(252,169),(252,169),(177,245),(177,245),(238,185),(238,185),
  (254,170),(254,170),(170,255),(170,255),(174,252),(174,252),(256,171),(256,171),
  (231,197),(231,197),(255,174),(255,174),(239,191),(239,191),(229,202),(229,202)]

lemma half : Fractional := by
  refine ⟨P,Q,table,by decide +kernel,?_,?_,by decide +kernel⟩
  · have h : (table.map Prod.fst).insertionSort (· ≤ ·) = full P := by decide +kernel
    exact (List.perm_insertionSort _ _).symm.trans (List.Perm.of_eq h)
  · have h : (table.map Prod.snd).insertionSort (· ≤ ·) = full Q := by decide +kernel
    exact (List.perm_insertionSort _ _).symm.trans (List.Perm.of_eq h)

end RankHalf

open Finset
namespace RankHalf

def price (r : ℕ) :=
  3 * (if r ≤ 81 then 102-2*(r-78)
       else if r ≤ 88 then 3+2*(88-r)
       else if r = 260 then 0 else 2)
  + (if 82 ≤ r ∧ r ≤ 84 then 1 else 0) - (if r = 79 then 1 else 0)

def cap (t : ℕ) :=
  3 * (if t = 157 then 202 else if t ≤ 270 then 104+(333-2*t) else 4+(695-2*t))
  + (if 162 ≤ t ∧ t ≤ 164 then 1 else 0) - (if t = 157 then 1 else 0)

private lemma values (r : ℕ) (h : r ≤ 260) :
    (r ≤ 78 ∧ price r = 306) ∨ (r = 79 ∧ price r = 299) ∨
    (80 ≤ r ∧ r ≤ 81 ∧ price r + 6*r = 774) ∨
    (82 ≤ r ∧ r ≤ 84 ∧ price r + 6*r = 538) ∨
    (85 ≤ r ∧ r ≤ 88 ∧ price r + 6*r = 537) ∨
    (89 ≤ r ∧ r < 260 ∧ price r = 6) ∨ (r = 260 ∧ price r = 0) := by
  unfold price
  split_ifs <;> omega

private lemma charge {a b t : ℕ} (le : a ≤ b) (hi : b ≤ 260) (s : a+b=t)
    (ok : t = 157 ∨ 162 ≤ t ∧ t ≤ 164 ∨ 166 ≤ t ∧ t ≤ 270 ∨ 345 ≤ t)
    (single : a = 81 → b ≠ 81) : price a + price b ≤ cap t := by
  have x := values a (by omega)
  have y := values b hi
  rcases ok with e|e|e|e
  · subst t
    rw [show cap (a+b) = 605 by rw [show a+b = 157 by omega]; decide]
    omega
  · have z : cap t + 6*t = 1312 := by unfold cap; split_ifs <;> omega
    omega
  · have z : 312 ≤ cap t ∧ 1311 ≤ cap t + 6*t := by unfold cap; split_ifs <;> omega
    omega
  · have z : 12 ≤ cap t ∧ 2097 ≤ cap t + 6*t := by unfold cap; split_ifs <;> omega
    omega

private lemma pairBound {A B : Fin 196 → Fin 261}
    (inv : ∀ f : ℕ → ℕ, (∑ i, (f (A i).val + f (B i).val)) = ∑ r ∈ range 261, stock r * f r)
    (D : Finset (Fin 196)) (u : ℕ) (hu : u < 261) :
    (∑ i ∈ D, ((if (A i).val = u then 1 else 0) + (if (B i).val = u then 1 else 0))) ≤ stock u := by
  have s := inv (fun r => if r = u then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range,hu,if_true] at s
  exact (sum_le_sum_of_subset (subset_univ D)).trans_eq s

private lemma core (A B : Fin 196 → Fin 261)
    (ord : ∀ i, (A i).val ≤ (B i).val)
    (row : ∀ i, (A i).val + (B i).val = target i.val)
    (inv : ∀ f : ℕ → ℕ, (∑ i, (f (A i).val + f (B i).val)) = ∑ r ∈ range 261, stock r * f r) :
    False := by
  have small (i) : price (A i).val + price (B i).val ≤ cap (target i.val) := by
    apply charge (ord i) (by omega) (row i)
    · unfold target; split_ifs <;> omega
    · intro a b
      have h := pairBound inv {i} 81 (by decide)
      simp [stock,a,b] at h
  have exactSum : (∑ i, (price (A i).val + price (B i).val)) =
      ∑ i : Fin 196, cap (target i.val) := by
    rw [inv]
    decide +kernel
  have tight (i) := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => small i)).mp exactSum i (mem_univ i)
  have data (i) := And.intro (row i) (And.intro (tight i) (And.intro (ord i)
    (And.intro (values (A i).val (by omega)) (values (B i).val (by omega)))))
  have c1 : ((A 1).val = 78 ∧ (B 1).val = 84) ∨ ((A 1).val = 80 ∧ (B 1).val = 82) := by
    have d := data 1
    rw [show target (1:Fin 196).val = 162 by decide,show cap 162 = 340 by decide] at d
    omega
  have c2 : ((A 2).val = 80 ∧ (B 2).val = 83) ∨ ((A 2).val = 81 ∧ (B 2).val = 82) := by
    have d := data 2
    rw [show target (2:Fin 196).val = 163 by decide,show cap 163 = 334 by decide] at d
    omega
  have c3 : ((A 3).val = 80 ∧ (B 3).val = 84) ∨ ((A 3).val = 81 ∧ (B 3).val = 83) := by
    have d := data 3
    rw [show target (3:Fin 196).val = 164 by decide,show cap 164 = 328 by decide] at d
    omega
  have h80 := pairBound inv {1,2,3} 80 (by decide)
  have h81 := pairBound inv {1,2,3} 81 (by decide)
  have h82 := pairBound inv {1,2,3} 82 (by decide)
  have h83 := pairBound inv {1,2,3} 83 (by decide)
  have h84 := pairBound inv {1,2,3} 84 (by decide)
  rcases c1 with ⟨a,b⟩|⟨a,b⟩ <;> rcases c2 with ⟨c,d⟩|⟨c,d⟩ <;> rcases c3 with ⟨e,f⟩|⟨e,f⟩ <;>
    simp [a,b,c,d,e,f,stock,Finset.sum_insert] at h80 h81 h82 h83 h84

lemma impossible : ¬Integral := by
  rintro ⟨A,B,s,inv⟩
  apply core (fun i => min (A i) (B i)) (fun i => max (A i) (B i))
  · intro i; simp
  · intro i
    rcases le_total (A i) (B i) with h|h
    · simpa [min_eq_left h,max_eq_right h] using s i
    · simpa [min_eq_right h,max_eq_left h,add_comm] using s i
  · intro f
    rw [← inv]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (A i) (B i) with h|h
    · simp [min_eq_left h,max_eq_right h]
    · simp [min_eq_right h,max_eq_left h,add_comm]

end RankHalf
open RankHalf

theorem rank_pair_binary_half_obstruction :
    StrictMono (fun i : Fin 196 => target i.val) ∧
    (∀ r : Fin 261, stock r.val = 2 ∨ stock r.val = 1 ∧ r.val ≤ target 0) ∧
    Fractional ∧ ¬ Integral := by
  refine ⟨?_,?_,half,impossible⟩
  · intro i j lt
    dsimp only [target]; split_ifs <;> omega
  · intro r
    rw [show target 0 = 157 by decide]
    unfold stock; split <;> omega
