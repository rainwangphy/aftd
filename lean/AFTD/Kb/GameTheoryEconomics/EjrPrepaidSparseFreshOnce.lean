import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSparseFresh
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_sparse_fresh_once

Topic: social_choice   Node: 8aa0766b2ba8

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. Extension of the repair method for the prepaid test. Experiments 94867, 94879 and 94883.

Let t be at least four. If every claim has at least one quota of fresh voters and each fresh voter appears in fewer than t claims, a prepaid scheme exists with zero prices. Seeds may overlap arbitrarily.
-/

namespace EJRRepair
open EJRPrepaid EJRThree Finset
variable {n a t : ℕ} {S D : Finset (Fin n)} {M L : Blocks n}
    {F : Finset (Finset (Fin n))}

/-- After t copies of each mark, a repair fills a marked voter.
Consequently a demand can occur at most once in the repair list. -/
lemma wave_limit (ht : 4 ≤ t) (h : ∀ G ∈ F, G ⊆ S)
    (inc : ∀ i ∈ S, deg M i ≤ 1)
    (tr : ∀ G ∈ F, ∃ i ∈ G, 0 < deg M i)
    (mult : ∀ i ∈ S, i ∉ D → deg M i = 0 → (F.filter (fun G => i ∈ G)).card < t)
    (hl : inside F L)
    (cap : ∀ i ∈ S, deg L i ≤ t+1-initial D (copies M t) i)
    (i : Fin n) (si : i ∈ S) : deg L i < t := by
  have marked (j : Fin n) (sj : j ∈ S) (pos : 0 < deg M j) : deg L j ≤ 1 := by
    have one := inc j sj
    have eq : deg M j = 1 := by omega
    have lim := cap j sj
    rw [initial, often, eq, mul_one] at lim
    omega
  by_cases seed : i ∈ D
  · have lim := cap i si
    simp [initial, bonus, seed] at lim
    omega
  by_cases pos : 0 < deg M i
  · exact lt_of_le_of_lt (marked i si pos) (by omega)
  have once (G : Finset (Fin n)) (hf : G ∈ F) : L.count G ≤ 1 := by
    obtain ⟨j,hj,p⟩ := tr G hf
    have count : L.count G ≤ deg L j := by
      unfold deg
      rw [← List.count_filter (p:=fun H => decide (j ∈ H)) (a:=G) (by simp [hj])]
      exact List.count_le_length
    exact count.trans (marked j (h G hf hj) p)
  let X := L.filter fun G => decide (i ∈ G)
  have sub : X.toFinset ⊆ F.filter (fun G => i ∈ G) := by
    intro G hg
    obtain ⟨g,v⟩ := List.mem_filter.mp (List.mem_toFinset.mp hg)
    exact mem_filter.mpr ⟨hl G g, of_decide_eq_true v⟩
  calc
    deg L i = ∑ G ∈ X.toFinset, X.count G := (List.sum_toFinset_count_eq_length X).symm
    _ ≤ ∑ _G ∈ X.toFinset, 1 := by
      refine sum_le_sum fun G hg => ?_
      obtain ⟨hf,hi⟩ := mem_filter.mp (sub hg)
      unfold X
      rw [List.count_filter (by simp [hi])]
      exact once G hf
    _ = X.toFinset.card := by simp
    _ ≤ (F.filter (fun G => i ∈ G)).card := card_le_card sub
    _ < t := mult i si seed (Nat.eq_zero_of_not_pos pos)

/-- Double the repairs when there are at most as many repairs as marks.
Otherwise buy the extra copy of each mark. -/
def wave (M L : Blocks n) (t : ℕ) : Blocks n :=
  if L.length ≤ M.length then copies M (t-1) ++ (L ++ L)
  else copies M t ++ L

def waveCredit (M L : Blocks n) (D : Finset (Fin n)) (t : ℕ) (i : Fin n) : ℕ :=
  jr D i + (t-1)*deg M i + deg L i

lemma wave_mem (M L : Blocks n) (ht : 4 ≤ t) (G : Finset (Fin n)) :
    G ∈ wave M L t ↔ G ∈ M ∨ G ∈ L := by
  unfold wave
  split <;> simp [EJRThree.mem, show 0 < t-1 by omega, show 0 < t by omega]

lemma wave_length (M L : Blocks n) (ht : 4 ≤ t) :
    (wave M L t).length = (t-1)*M.length + L.length + min M.length L.length := by
  have eq := congrArg (fun j : ℕ => j * M.length) (show t-1+1=t by omega)
  rw [add_mul,one_mul] at eq
  by_cases short : L.length ≤ M.length
  · simp only [wave, if_pos short, List.length_append, long, min_eq_right short]
    omega
  · have le : M.length ≤ L.length := by omega
    simp only [wave, if_neg short, List.length_append, long, min_eq_left le]
    omega

/-- The same per-voter credit works for either choice of list. -/
lemma wave_local (ht : 4 ≤ t) (i : Fin n) (si : i ∈ S)
    (inc : deg M i ≤ 1) (few : deg L i < t)
    (cap : deg L i ≤ t+1-initial D (copies M t) i) :
    (waveCredit M L D t i ≤ initial D (wave M L t) i) ∧
    (waveCredit M L D t i + jr (rest S D M.toFinset) i ≤ t) ∧
    (t+1 ≤ initial D (copies M t) i + deg L i →
      t+1 ≤ initial D (wave M L t) i) := by
  have hits (B : Blocks n) (j : Fin n) : j ∈ B.toFinset.biUnion id ↔ 0 < deg B j := by
    induction B with
    | nil => simp [EJRThree.nil]
    | cons G B ih =>
      simp only [List.toFinset_cons,biUnion_insert,mem_union,id_eq,ih,more]
      split <;> simp_all
  rcases (show deg M i = 0 ∨ deg M i = 1 by omega) with e|e <;>
    by_cases seed : i ∈ D <;> by_cases short : L.length ≤ M.length <;>
      simp [waveCredit,wave,short,initial,bonus,plus,often,jr,rest,hits,si,e,seed] at cap ⊢ <;>
      omega

lemma wave_budget {m k x y z : ℕ} (ht : 4 ≤ t)
    (mx : (t+1)*m*n ≤ t*x*a) (ky : (t+1)*k*n ≤ t*y*a)
    (len : z = (t-1)*m + k + min m k) :
    z*n ≤ ((t-1)*x + y)*a := by
  rw [len]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
  have m1 := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (t-1) (min_le_left m k))
  have k1 := Nat.mul_le_mul_right n (min_le_right m k)
  have extra := congrArg (fun j : ℕ => j * min m k * n) (show t-1+1=t by omega)
  linarith only [Nat.mul_le_mul_left (t-1) mx, ky, m1, k1, extra]

lemma wave_settle (ht : 4 ≤ t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (hm : inside F M) (af : afford S D a M.toFinset)
    (hl : inside F L) (inc : ∀ i ∈ S, deg M i ≤ 1)
    (few : ∀ i ∈ S, deg L i < t)
    (cap : ∀ i ∈ S, deg L i ≤ t+1-initial D (copies M t) i)
    (win : ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ initial D (copies M t) i + deg L i) :
    scheme S D F M.toFinset a t 1 (wave M L t) (fun _ => 0)
      (fun i => 1 + waveCredit M L D t i) := by
  have loc (i : Fin n) (si : i ∈ S) := wave_local ht i si (inc i si) (few i si) (cap i si)
  refine ⟨one_pos,fun G g => hm G (List.mem_toFinset.mp g),af,?_,?_,?_,?_,?_⟩
  · intro G g
    rcases (wave_mem M L ht G).mp g with m|l
    · exact hm G m
    exact hl G l
  · intro G g
    exact (wave_mem M L ht G).mpr (.inl (List.mem_toFinset.mp g))
  · intro i si
    obtain ⟨lo,hi,_⟩ := loc i si
    simp only [one_mul,zero_mul,add_zero]
    omega
  · have cash := wave_budget ht (valid h hm) (valid h hl) (wave_length M L ht)
    have total : (∑ i ∈ S, (1 + waveCredit M L D t i)) =
        S.card + (D.card + (t-1)*(∑ i ∈ S, deg M i) + (∑ i ∈ S, deg L i)) := by
      simp only [waveCredit,sum_add_distrib,← mul_sum,sumJ ds,sum_const,smul_eq_mul,mul_one]
    rw [one_mul,total]
    linarith only [cash]
  intro G g v
  obtain ⟨i,ig,b⟩ := win G g
  have big := (loc i ((h G g).1 ig)).2.2 b
  have small := v i ig
  omega

end EJRRepair

open EJRRepair EJRPrepaid EJRThree Finset

theorem ejr_prepaid_sparse_fresh_once {n a t : ℕ} (hn : 0<n) (ht : 4≤t)
    (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (big : ∀ G ∈ F, n ≤ (G \ D).card*a)
    (mult : ∀ i ∈ S, i ∉ D → (F.filter (fun G => i ∈ G)).card < t) :
    ∃ P L r, scheme S D F P a t 1 L (fun _ => 0) r := by
  obtain ⟨M,hm,af,inc,tr⟩ := chooseMarks hn (fun G g => ⟨(h G g).1,big G g⟩)
  have ne (G) (g : G ∈ F) : G ⊆ S ∧ G.Nonempty := by
    refine ⟨(h G g).1,card_pos.mp (Nat.pos_of_mul_pos_right (b:=t*a) ?_)⟩
    exact lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos t) hn) (h G g).2
  obtain ⟨L,hl,_,cap,win⟩ := walk ne t (initial D (copies M t))
  have few := wave_limit ht (fun G g => (h G g).1) inc tr
    (fun i si d _ => mult i si d) hl cap
  exact ⟨_,_,_,wave_settle ht ds h hm af hl inc few cap win⟩
