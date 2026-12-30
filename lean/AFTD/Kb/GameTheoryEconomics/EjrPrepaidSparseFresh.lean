import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_sparse_fresh

Topic: social_choice   Node: ba37c7fe4655

Provenance: helper lemma. IN-3549, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Prepaid list route via repairs. Uses EJRPrepaid.walk, EJRThree.valid and the incidence method of ejr_three_purchase_lists. Applies in particular to the voter incidence pattern of the dense price obstruction.

Let n be positive, a natural and t an integer at least four. Among n voters suppose D⊆S. Each demand in F is a subset of S with size times ta at least (t+1)n and with at least n/a voters outside D, in the sense that a times this latter count is at least n. For each voter in S outside D, twice the number of demands containing the voter is less than t. Then some promotions, purchase list and balances give an EJRPrepaid.scheme at unit scale with every price zero.
-/

namespace EJRRepair
open Finset EJRPrepaid EJRThree
variable {n : ℕ}
def run (M L : Blocks n) (t : ℕ) : Blocks n := copies M (t-1) ++ L
def spill (M L : Blocks n) (D : Finset (Fin n)) (t : ℕ) (i : Fin n) : ℕ :=
  if i ∈ D ∨ 0 < deg M i then 0 else deg L i+1-t
def takeIn (M L : Blocks n) (D : Finset (Fin n)) (t : ℕ) (i : Fin n) : ℕ :=
  min (initial D (run M L t) i) (t-jr (rest univ D M.toFinset) i)
def sound (S D : Finset (Fin n)) (M L : Blocks n) (t : ℕ) : Prop :=
  ∀ i ∈ S, deg M i ≤ 1 ∧ deg L i ≤ t+1-initial D (copies M (t-1)) i
def cheap (S D : Finset (Fin n)) (M L : Blocks n) (a t : ℕ) : Prop :=
  L.length ≤ 2*M.length ∨
   t*(∑ i ∈ S, spill M L D t i)*a + 2*M.length*n ≤ L.length*n
end EJRRepair

namespace EJRRepair
open Finset EJRPrepaid EJRThree

lemma chooseMarks {n a : ℕ} {S D : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hn : 0<n) (h : ∀ G ∈ F, G ⊆ S ∧ n ≤ (G \ D).card*a) :
    ∃ M : Blocks n, inside F M ∧ afford S D a M.toFinset ∧
      (∀ i ∈ S, deg M i ≤ 1) ∧ ∀ G ∈ F, ∃ i ∈ G, 0 < deg M i := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨H,hH⟩
    · exact ⟨[],by simp [inside],by simp [afford,rest],by simp [deg],by simp⟩
    obtain ⟨hs,hq⟩ := h H hH
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le hq))
    let B := F.filter (fun G => Disjoint G H)
    have bf : B ⊂ F := by
      refine ⟨filter_subset _ _, fun sub => ?_⟩
      have m := (mem_sdiff.mp hj).1
      exact disjoint_left.mp (mem_filter.mp (sub hH)).2 m m
    obtain ⟨M,ins,pay,dis,hit⟩ := ih B bf (fun G g => h G (bf.1 g))
    have sep (G) (g : G ∈ M) : Disjoint G H := (mem_filter.mp (ins G g)).2
    refine ⟨H :: M,?_,?_,?_,?_⟩
    · intro G g
      rcases List.mem_cons.mp g with rfl|m
      · exact hH
      exact bf.1 (ins G m)
    · have sub : H \ D ⊆ rest S D M.toFinset := by
        intro i hi
        obtain ⟨m,d⟩ := mem_sdiff.mp hi
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs m,d⟩,?_⟩
        intro u
        obtain ⟨G,g,ig⟩ := mem_biUnion.mp u
        exact disjoint_left.mp (sep G (List.mem_toFinset.mp g)) ig m
      have eq : rest S D (H :: M).toFinset = rest S D M.toFinset \ (H \ D) := by
        ext i
        simp [rest]
        tauto
      unfold afford at pay ⊢
      rw [eq,List.toFinset_cons]
      have count := congrArg (· * a) (card_sdiff_add_card_eq_card sub)
      have cost := Nat.mul_le_mul_right n (card_insert_le H M.toFinset)
      rw [Nat.add_mul] at count
      rw [Nat.add_mul,one_mul] at cost
      omega
    · intro i si
      by_cases m : i ∈ H
      · have z : M.filter (fun G => decide (i ∈ G)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro G g
          simpa using (disjoint_right.mp (sep G g) m)
        simp [deg,List.filter_cons,m,z]
      simpa [deg,List.filter_cons,m] using dis i si
    · intro G g
      by_cases d : Disjoint G H
      · obtain ⟨i,ig,p⟩ := hit G (mem_filter.mpr ⟨g,d⟩)
        exact ⟨i,ig,by simpa [deg,List.filter_cons,disjoint_left.mp d ig] using p⟩
      obtain ⟨i,ig,m⟩ := not_disjoint_iff.mp d
      exact ⟨i,ig,by simp [deg,List.filter_cons,m]⟩

end EJRRepair

namespace EJRRepair
open Finset EJRPrepaid EJRThree

lemma repairBound {n t : ℕ} {S D : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    {M L : Blocks n} (ht : 4≤t) (h : ∀ G ∈ F, G ⊆ S)
    (tr : ∀ G ∈ F, ∃ i ∈ G, 0 < deg M i)
    (mult : ∀ i ∈ S, i ∉ D → deg M i = 0 → 2*(F.filter (fun G => i ∈ G)).card < t)
    (insideL : inside F L) (s : sound S D M L t) (i : Fin n) (is : i ∈ S) :
    spill M L D t i = 0 := by
  unfold spill
  split
  · rfl
  rename_i ext
  obtain ⟨out, idle⟩ := not_or.mp ext
  have few := mult i is out (Nat.eq_zero_of_not_pos idle)
  have twice (G : Finset (Fin n)) (hf : G ∈ F) : L.count G ≤ 2 := by
    obtain ⟨j,hj,p⟩ := tr G hf
    obtain ⟨one,lim⟩ := s j (h G hf hj)
    have eq : deg M j = 1 := by omega
    rw [initial, often, eq, mul_one] at lim
    have card : L.count G ≤ deg L j := by
      unfold deg
      rw [← List.count_filter (p:=fun H => decide (j ∈ H)) (a:=G) (by simp [hj])]
      exact List.count_le_length
    omega
  let X := L.filter fun G => decide (i ∈ G)
  have sub : X.toFinset ⊆ F.filter (fun G => i ∈ G) := by
    intro G hg
    obtain ⟨hl,hi⟩ := List.mem_filter.mp (List.mem_toFinset.mp hg)
    exact mem_filter.mpr ⟨insideL G hl, of_decide_eq_true hi⟩
  have bound : deg L i ≤ 2*(F.filter (fun G => i ∈ G)).card := calc
    deg L i = ∑ G ∈ X.toFinset, X.count G := (List.sum_toFinset_count_eq_length X).symm
    _ ≤ ∑ _G ∈ X.toFinset, 2 := by
      apply sum_le_sum
      intro G hg
      obtain ⟨hf,hi⟩ := mem_filter.mp (sub hg)
      unfold X
      rw [List.count_filter (by simp [hi])]
      exact twice G hf
    _ = 2*X.toFinset.card := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)
  omega

end EJRRepair

namespace EJRRepair
open Finset EJRPrepaid EJRThree

lemma localSum {n t : ℕ} {S D : Finset (Fin n)} {M L : Blocks n}
    (ht : 4≤t) (ds : D ⊆ S) (h : sound S D M L t) :
    (2*D.card + 2*(t-1)*(∑ i ∈ S, deg M i) + (∑ i ∈ S, deg L i) ≤
      2*(∑ i ∈ S, takeIn M L D t i)) ∧
    (D.card + (t-2)*(∑ i ∈ S, deg M i) + (∑ i ∈ S, deg L i) ≤
      (∑ i ∈ S, takeIn M L D t i) + (∑ i ∈ S, spill M L D t i)) := by
  have hits (B : Blocks n) (i : Fin n) : i ∈ B.toFinset.biUnion id ↔ 0 < deg B i := by
    induction B with
    | nil => simp [nil]
    | cons G B ih =>
      simp only [List.toFinset_cons,biUnion_insert,mem_union,id_eq,ih,more]
      split <;> simp_all
  have one (i : Fin n) (hi : i ∈ S) :
      (2*jr D i + 2*(t-1)*deg M i + deg L i ≤ 2*takeIn M L D t i) ∧
      (jr D i + (t-2)*deg M i + deg L i ≤ takeIn M L D t i + spill M L D t i) := by
    obtain ⟨hm,hl⟩ := h i hi
    rcases (show deg M i = 0 ∨ deg M i = 1 by omega) with e|e <;>
      by_cases d : i ∈ D <;>
      simp [takeIn,run,initial,bonus,plus,often,spill,jr,rest,hits,e,d] at hl ⊢ <;>
      omega
  have a := sum_le_sum (s := S) (fun i hi => (one i hi).1)
  have b := sum_le_sum (s := S) (fun i hi => (one i hi).2)
  simp only [sum_add_distrib, ← mul_sum, sumJ ds] at a b
  exact ⟨a,b⟩

end EJRRepair

namespace EJRRepair
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1500000
variable {n a t : ℕ} {S D : Finset (Fin n)} {M L : Blocks n}
  {F : Finset (Finset (Fin n))}

lemma finance {d m k x y v w : ℕ} (ht : 4≤t)
    (mx : (t+1)*m*n ≤ t*x*a) (ky : (t+1)*k*n ≤ t*y*a)
    (low : 2*d+2*(t-1)*x+y ≤ 2*v)
    (high : d+(t-2)*x+y ≤ v+w)
    (cash : k ≤ 2*m ∨ t*w*a + 2*m*n ≤ k*n) :
    ((t-1)*m+k)*n + d*a ≤ v*a := by
  have sub : t-1+1=t := by omega
  have sub' : t-2+2=t := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
  rcases cash with small|large
  · have t1 := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (t-1) small)
    have t2 := Nat.mul_le_mul_left (t-1) mx
    have t3 := Nat.mul_le_mul_right a (Nat.mul_le_mul_left t low)
    have t4 := congrArg (fun z : ℕ => z*k*n) sub
    linarith only [ky,t1,t2,t3,t4]
  have t2 := Nat.mul_le_mul_left (t-2) mx
  have t3 := Nat.mul_le_mul_right a (Nat.mul_le_mul_left t high)
  have t4 := congrArg (fun z : ℕ => z*t*m*n) sub
  have t5 := congrArg (fun z : ℕ => z*t*m*n) sub'
  have t6 := congrArg (fun z : ℕ => z*m*n) sub'
  linarith only [ky,t2,t3,t4,t5,t6,large]
end EJRRepair

namespace EJRRepair
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1500000
variable {n a t : ℕ} {S D : Finset (Fin n)} {M L : Blocks n}
  {F : Finset (Finset (Fin n))}
lemma settle (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (hm : inside F M) (af : afford S D a M.toFinset) (hl : inside F L)
    (s : sound S D M L t)
    (win : ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ initial D (copies M (t-1)) i + deg L i)
    (q : cheap S D M L a t) :
    scheme S D F M.toFinset a t 1 (run M L t) (fun _ => 0)
      (fun i => 1+takeIn M L D t i) := by
  refine ⟨one_pos, fun G g => hm G (List.mem_toFinset.mp g),af,?_,?_,?_,?_,?_⟩
  · intro G g
    rcases List.mem_append.mp g with x|x
    · exact hm _ ((EJRThree.mem M _ _).mp x).2
    exact hl G x
  · intro G g
    exact List.mem_append.mpr (Or.inl ((EJRThree.mem M _ _).mpr ⟨by omega,List.mem_toFinset.mp g⟩))
  · intro i hi
    have eq : jr (rest S D M.toFinset) i = jr (rest univ D M.toFinset) i := by
      simp [jr,rest,hi]
    simp only [takeIn,eq,one_mul,zero_mul,add_zero]
    unfold jr
    split <;> omega
  · obtain ⟨b,c⟩ := localSum ht ds s
    have e := finance ht (valid h hm) (valid h hl) b c q
    simp only [run,List.length_append,long,one_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    rw [add_mul D.card,add_mul S.card]
    omega
  intro G g v
  obtain ⟨i,hi,b⟩ := win G g
  have z := v i hi
  simp only [initial,run,plus,← add_assoc] at z
  unfold initial at b
  omega

lemma greedy (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (hm : inside F M) (af : afford S D a M.toFinset) (inc : ∀ i ∈ S, deg M i ≤ 1)
    (test : ∀ L : Blocks n, inside F L → sound S D M L t →
      (∀ G ∈ F, ∃ i ∈ G, t+1 ≤ initial D (copies M (t-1)) i + deg L i) → cheap S D M L a t) :
    ∃ P L r, scheme S D F P a t 1 L (fun _ => 0) r := by
  have ne (G) (g : G ∈ F) : G ⊆ S ∧ G.Nonempty := by
    refine ⟨(h G g).1,card_pos.mp (Nat.pos_of_mul_pos_right (b:=t*a) ?_)⟩
    exact lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos t) hn) (h G g).2
  obtain ⟨L,hl,_,size,win⟩ := walk ne t (initial D (copies M (t-1)))
  have s : sound S D M L t := fun i j => ⟨inc i j,size i j⟩
  exact ⟨_,_,_,settle ht ds h hm af hl s win (test L hl s win)⟩
end EJRRepair

open EJRRepair EJRPrepaid EJRThree Finset

theorem ejr_prepaid_sparse_fresh {n a t : ℕ} (hn : 0<n) (ht : 4≤t)
    (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (big : ∀ G ∈ F, n ≤ (G \ D).card*a)
    (mult : ∀ i ∈ S, i ∉ D → 2*(F.filter (fun G => i ∈ G)).card < t) :
    ∃ P L r, scheme S D F P a t 1 L (fun _ => 0) r := by
  obtain ⟨M,hm,af,inc,tr⟩ := chooseMarks hn (fun G g => ⟨(h G g).1,big G g⟩)
  refine greedy hn ht ds h hm af inc ?_
  intro L hl s _
  rcases le_total L.length (2*M.length) with e|e
  · exact Or.inl e
  apply Or.inr
  have z : ∑ i ∈ S, spill M L D t i = 0 :=
    sum_eq_zero (fun i is => repairBound ht (fun G g => (h G g).1) tr
      (fun j js v _ => mult j js v) hl s i is)
  rw [z,mul_zero,zero_mul,zero_add]
  exact Nat.mul_le_mul_right _ e
