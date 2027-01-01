import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_outside_mark_separation

Topic: fair_division   Node: dc15604262c9

Provenance: original. Related work: OP-7, IN-3824, experiment 98911. Counterexamples to a local collision inference in the outside-seat step of the campaign on arXiv:2208.08782 §4.1 Open Problem 2, after cancellation of common dominant goods as in efx_common_dominant_extension. They do not refute EFX existence.

For every natural s ≤ 1 and k equal to 2 or 5 set n=s+4, m=n+k. There are positive integer additive values u on n agents and m+n goods, an assignment σ of the goods to the agents, a natural threshold d_i per agent, and four pairwise distinct agents e,a,b,c with the following properties. Write Y_j for j's bundle in σ and A_i(S) for the sum of u_i on S. Let H consist of the n goods with indices at least m. Every agent values each item in H at 128 and the whole complement at less than 128. Each bundle contains exactly one item of H. For all i,j and every x in Y_j, A_i(Y_j minus x) ≤ d_i. Every i other than e satisfies d_i ≤ A_i(Y_i), and d_a ≤ A_a(Y_e) with A_a(Y_e) different from A_a(Y_a). The bound d_e is attained by a deletion from Y_b and all deletions from other bundles are strictly below d_e for e. Likewise d_b is attained by a deletion from Y_c with strict inequality for b on every deletion from any other bundle. Some deletion from Y_c attains d_c. For every j outside {b,c} the three inequalities A_i(Y_j)<d_i hold for i=e,b,c. Let P be the union of Y_e and Y_a with H removed. If k=2 then A_e(P)+128<d_e. If k=5 then for a subset C of P put L(C)=C union (Y_e intersect H), R(C)=(P minus C) union (Y_a intersect H). There is exactly one C with d_e ≤ A_e(L(C)) and A_a(L(C)) ≤ A_a(R(C)). For that C, A_a(L(C)) is at most both A_a(Y_e) and A_a(Y_a), d_a ≤ A_a(R(C)), every one-item deletion from R(C) is worth at most A_e(L(C)) in row e, and some one-item deletion from R(C) is worth strictly more than A_b(Y_b) in row b.
-/

set_option maxHeartbeats 600000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 220

namespace EfxSepCert
lemma unique {m : ℕ} (S : Finset (Fin m)) (p : Finset (Fin m) → Prop)
    [DecidablePred p] (C : Finset (Fin m)) (h : S.powerset.filter p ⊆ {C}) :
    ∀ T ∈ S.powerset, p T → T = C := by
  intro T t u
  exact Finset.mem_singleton.mp (h (Finset.mem_filter.mpr ⟨t,u⟩))

def rowcase42 : Fin 4 → Fin 10 → ℕ :=
  ![![1,2,8,4,3,1,128,128,128,128],
    ![9,8,1,2,3,4,128,128,128,128],
    ![1,2,5,4,8,3,128,128,128,128],
    ![1,2,4,3,8,5,128,128,128,128]]
def seatscase42 : Fin 4 → Finset (Fin 10) := ![{0,6},{1,7},{2,3,8},{4,5,9}]
def assigncase42 : Fin 10 → Fin 4 := ![0,1,2,2,3,3,0,1,2,3]
def pricescase42 : Fin 4 → ℕ := ![136,132,136,136]
lemma yscase42 : bundle_of assigncase42 = seatscase42 := by
  funext i; fin_cases i <;> decide +kernel
lemma hscase42 :
    (Finset.univ.filter fun x : Fin 10 => 6 ≤ x.val) = {6,7,8,9} := by decide +kernel

def rowcase45 : Fin 4 → Fin 13 → ℕ :=
  ![![7,1,7,1,1,12,1,1,1,128,128,128,128],
    ![4,6,4,4,3,1,1,1,1,128,128,128,128],
    ![1,7,1,7,1,6,6,10,1,128,128,128,128],
    ![1,1,1,1,1,3,1,10,2,128,128,128,128]]
def seatscase45 : Fin 4 → Finset (Fin 13) := ![{0,1,9},{2,3,4,10},{5,6,11},{7,8,12}]
def assigncase45 : Fin 13 → Fin 4 := ![0,0,1,1,1,2,2,3,3,0,1,2,3]
def pricescase45 : Fin 4 → ℕ := ![140,136,138,138]
lemma yscase45 : bundle_of assigncase45 = seatscase45 := by
  funext i; fin_cases i <;> decide +kernel
lemma hscase45 :
    (Finset.univ.filter fun x : Fin 13 => 9 ≤ x.val) = {9,10,11,12} := by decide +kernel

def rowcase52 : Fin 5 → Fin 12 → ℕ :=
  ![![1,2,8,4,3,1,1,128,128,128,128,128],
    ![9,8,1,2,3,4,1,128,128,128,128,128],
    ![1,2,5,4,8,3,1,128,128,128,128,128],
    ![1,2,4,3,8,5,1,128,128,128,128,128],
    ![1,1,1,1,1,1,20,128,128,128,128,128]]
def seatscase52 : Fin 5 → Finset (Fin 12) := ![{0,7},{1,8},{2,3,9},{4,5,10},{6,11}]
def assigncase52 : Fin 12 → Fin 5 := ![0,1,2,2,3,3,4,0,1,2,3,4]
def pricescase52 : Fin 5 → ℕ := ![136,132,136,136,129]
lemma yscase52 : bundle_of assigncase52 = seatscase52 := by
  funext i; fin_cases i <;> decide +kernel
lemma hscase52 :
    (Finset.univ.filter fun x : Fin 12 => 7 ≤ x.val) = {7,8,9,10,11} := by decide +kernel

def rowcase55 : Fin 5 → Fin 15 → ℕ :=
  ![![7,1,7,1,1,12,1,1,1,1,128,128,128,128,128],
    ![4,6,4,4,3,1,1,1,1,1,128,128,128,128,128],
    ![1,7,1,7,1,6,6,10,1,1,128,128,128,128,128],
    ![1,1,1,1,1,3,1,10,2,1,128,128,128,128,128],
    ![1,1,1,1,1,1,1,1,1,20,128,128,128,128,128]]
def seatscase55 : Fin 5 → Finset (Fin 15) := ![{0,1,10},{2,3,4,11},{5,6,12},{7,8,13},{9,14}]
def assigncase55 : Fin 15 → Fin 5 := ![0,0,1,1,1,2,2,3,3,4,0,1,2,3,4]
def pricescase55 : Fin 5 → ℕ := ![140,136,138,138,130]
lemma yscase55 : bundle_of assigncase55 = seatscase55 := by
  funext i; fin_cases i <;> decide +kernel
lemma hscase55 :
    (Finset.univ.filter fun x : Fin 15 => 10 ≤ x.val) = {10,11,12,13,14} := by decide +kernel

end EfxSepCert
open EfxSepCert

theorem efx_outside_mark_separation (s k : ℕ) (hs : s ≤ 1) (hk : k = 2 ∨ k = 5) :
    let n := s+4
    let m := n+k
    ∃ (u : Fin n → Fin (m+n) → ℕ) (σ : Fin (m+n) → Fin n)
      (d : Fin n → ℕ) (e a b c : Fin n),
      let Y := bundle_of σ
      let A := fun i (S : Finset (Fin (m+n))) => ∑ x ∈ S, u i x
      let H := Finset.univ.filter (fun x : Fin (m+n) => m ≤ x.val)
      let pool := (Y e ∪ Y a) \ H
      let mark := fun i j => (∃ x ∈ Y j, A i ((Y j).erase x) = d i) ∧
        ∀ l, l ≠ j → ∀ x ∈ Y l, A i ((Y l).erase x) < d i
      let left := fun C => C ∪ (Y e ∩ H)
      let right := fun C => (pool \ C) ∪ (Y a ∩ H)
      let cheap := fun C => d e ≤ A e (left C) ∧ A a (left C) ≤ A a (right C)
      e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ i x, 0 < u i x) ∧ (∀ i, (∑ x ∈ Finset.univ \ H, u i x) < 128) ∧
      (∀ i, ∀ x ∈ H, u i x = 128) ∧ (∀ j, (Y j ∩ H).card = 1) ∧
      (∀ i j, ∀ x ∈ Y j, A i ((Y j).erase x) ≤ d i) ∧
      (∀ i, i ≠ e → d i ≤ A i (Y i)) ∧ d a ≤ A a (Y e) ∧ A a (Y e) ≠ A a (Y a) ∧
      mark e b ∧ mark b c ∧ (∃ x ∈ Y c, A c ((Y c).erase x) = d c) ∧
      (∀ j, j ≠ b → j ≠ c → A e (Y j) < d e ∧ A b (Y j) < d b ∧ A c (Y j) < d c) ∧
      (k = 2 → A e pool + 128 < d e) ∧
      (k = 5 → ∃ C ∈ pool.powerset, cheap C ∧
        (∀ T ∈ pool.powerset, cheap T → T = C) ∧
        A a (left C) ≤ A a (Y e) ∧ A a (left C) ≤ A a (Y a) ∧
        d a ≤ A a (right C) ∧
        (∀ x ∈ right C, A e ((right C).erase x) ≤ A e (left C)) ∧
        (∃ x ∈ right C, A b (Y b) < A b ((right C).erase x))) := by
  interval_cases s <;> rcases hk with rfl | rfl
  · refine ⟨rowcase42,assigncase42,pricescase42,0,1,2,3,?_⟩
    rw [yscase42]
    have g : (Finset.univ.filter fun x : Fin (0+4+2+(0+4)) => 0+4+2 ≤ x.val) = {6,7,8,9} := hscase42
    rw [g]
    dsimp only
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 19
    · intro eq; omega
    all_goals decide +kernel
  · refine ⟨rowcase45,assigncase45,pricescase45,0,1,2,3,?_⟩
    rw [yscase45]
    have g : (Finset.univ.filter fun x : Fin (0+4+5+(0+4)) => 0+4+5 ≤ x.val) = {9,10,11,12} := hscase45
    rw [g]
    dsimp only
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 19
    · intro _
      refine ⟨{0,2},?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 2
      · apply EfxSepCert.unique
        decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  · refine ⟨rowcase52,assigncase52,pricescase52,0,1,2,3,?_⟩
    rw [yscase52]
    have g : (Finset.univ.filter fun x : Fin (1+4+2+(1+4)) => 1+4+2 ≤ x.val) = {7,8,9,10,11} := hscase52
    rw [g]
    dsimp only
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 19
    · intro eq; omega
    all_goals decide +kernel
  · refine ⟨rowcase55,assigncase55,pricescase55,0,1,2,3,?_⟩
    rw [yscase55]
    have g : (Finset.univ.filter fun x : Fin (1+4+5+(1+4)) => 1+4+5 ≤ x.val) = {10,11,12,13,14} := hscase55
    rw [g]
    dsimp only
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 19
    · intro _
      refine ⟨{0,2},?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 2
      · apply EfxSepCert.unique
        decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
