import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPunctureBlocks
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.Tcs.StableCompressionOneFreeDichotomy
import AFTD.Kb.Tcs.StableCompressionOneFreeClique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.C

/-!
# stable_compression_one_exceptional_puncture

Topic: learning   Node: 78e4229dd4a6

Provenance: original. Related work: OP-3800, arXiv:2612.23478 Lemma 39 and Theorem 2 and arXiv:2612.21318 Proposition 2. Remove the exceptional direction and use the tournament exclusion to pack the neighbors of words with zero incoming directions. Count how often the exceptional direction is retained to force a lower bound on the number of those words.

Let X be a finite set of 2p+1 coordinates with p≥2. Let H be a set of binary words on X and f one distinguished coordinate. Suppose flipping any coordinate other than f in any word outside H gives a word in H. If H has a stable learner of size p then p times 2^(2p+1) is at most (p+1) times |H|. A stable learner of size k predicts a total binary function extending each sample consistent with some member of the class. Some subset of at most k labeled examples preserves this prediction under every deletion of other examples. The prediction may lie outside the class.
-/

open Finset StablePuncture
namespace OneFree
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {f : X} {p : ℕ} {A : Learner X} {H : Set (Word X)}

def blank (A : Learner X) (f : X) (w : Word X) : ℕ := if win A f w=∅ then 1 else 0
def touches (A : Learner X) (f : X) (w : Word X) :=
  (axes f).filter fun i => win A f (StablePuncture.flip i w)=∅
lemma at_most (hn : Fintype.card X=2*p+1) (hp : 2≤p) (a : Sat A f p)
    (h : Complete H f) (g : ∀ w ∈ H, Full A p w) (w : Word X) :
    (touches A f w).card ≤ if w ∈ H then 1 else 0 := by
  have q (v : Word X) {i : X} (hi : i∈touches A f v) : v∈H ∧ i∈win A f v := by
    obtain ⟨m,t⟩ := mem_filter.mp hi
    constructor
    · by_contra nv
      exact (stable_compression_one_free_clique hn hp a h g _ (h v i m nv)).1.ne_empty t
    by_contra e
    have v' := (opp a _ m).mpr e
    rw [t] at v'
    exact notMem_empty _ v'
  by_cases hw : w∈H
  · rw [if_pos hw,card_le_one]
    intro i hi j hj
    have r (v : Word X) (e : i∈touches A f v) (e' : j∈touches A f v) : onPair A v i j=v :=
      (stable_compression_one_free_clique hn hp a h g v (q v e).1).2 i (q v e).2 j (q v e').2
    have z := r (StablePuncture.flip i (StablePuncture.flip j w)) (mem_filter.mpr ⟨(mem_filter.mp hi).1,
      by simpa only [twice] using (mem_filter.mp hj).2⟩) (mem_filter.mpr ⟨(mem_filter.mp hj).1,
      by rw [commute w i j];simpa only [twice] using (mem_filter.mp hi).2⟩)
    unfold onPair at z
    rw [cut_flip (StablePuncture.flip j w) (show i ∈ ({i,j}:Finset X) by simp),
      cut_flip w (show j ∈ ({i,j}:Finset X) by simp)] at z
    have v := congrFun ((r w hi hj).symm.trans z) i
    by_contra ne
    rw [same,other ne] at v
    cases e : w i <;> simp [e] at v
  have m : touches A f w=∅ := eq_empty_of_forall_notMem fun _ e => hw (q w e).1
  simp [m]

def weight (A : Learner X) (f : X) (w : Word X) :=
  ((win A f w).filter fun i => f∉block A w i).card
lemma pointwise (a : Sat A f p) (w : Word X) :
    weight A f w+p*(p+1) ≤ (win A f w).card*(p+1)+blank A f w*p*(p+1) := by
  have q : weight A f w ≤ (win A f w).card := card_filter_le _ _
  by_cases m : win A f w=∅
  · simp [weight,blank,m]
  have l := nonzero a w (nonempty_iff_ne_empty.mpr m)
  rw [blank,if_neg m]
  by_cases e : weight A f w=0
  · rw [e];simpa using Nat.mul_le_mul_right (p+1) l
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
  obtain ⟨mi,ki⟩ := mem_filter.mp hi
  have b := card_le_card (show row A f w i ⊆ win A f w from fun _ hj => (join a w mi hj).1)
  rw [row,erase_eq_of_notMem ki,a.size w i (win_sub w mi)] at b
  nlinarith

lemma sum_weight (hn : Fintype.card X=2*p+1) (a : Sat A f p) :
    2*(∑ w,weight A f w)=Fintype.card (Word X)*p := by
  have localCount (i : X) (hi : i∈axes f) :
      4*(∑ w : Word X, if i∈win A f w ∧ f∉block A w i then 1 else 0)=Fintype.card (Word X) := by
    let b (w : Word X) : ℕ := if f∉block A w i then 1 else 0
    let d (w : Word X) : ℕ := if i∈win A f w ∧ f∉block A w i then 1 else 0
    have first : 2*(∑ w,d w)=∑ w,b w := by
      rw [two_mul]
      conv_lhs => rhs;rw [←flip_sum i d]
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro w _
      have e : onPair A (StablePuncture.flip i w) i f=onPair A w i f := by
        unfold onPair;rw [cut_flip _ (show i∈({i,f}:Finset X) by simp)]
      unfold d b
      simp only [opp a _ hi,mem_block,e,other ((mem_axes _ _).mp hi).symm]
      by_cases y : i∈win A f w <;> simp only [y,not_false_eq_true,not_true_eq_false,true_and,false_and,ite_false,add_zero,zero_add]
    have second : 2*(∑ w,b w)=Fintype.card (Word X) := by
      rw [two_mul]
      conv_lhs => rhs;rw [←flip_sum f b]
      rw [←sum_add_distrib,←card_univ,card_eq_sum_ones]
      apply sum_congr rfl
      intro w _
      have e : onPair A (StablePuncture.flip f w) i f=onPair A w i f := by
        unfold onPair;rw [cut_flip _ (show f∈({i,f}:Finset X) by simp)]
      unfold b
      simp only [mem_block,e,same,((mem_axes _ _).mp hi),false_or]
      cases w f <;> cases onPair A w i f f <;> decide
    change 4*(∑ w,d w)=_
    rw [show 4=2*2 from rfl,mul_assoc,first,second]
  have e (w : Word X) : weight A f w = ∑ i∈axes f,
      if i∈win A f w ∧ f∉block A w i then 1 else 0 := by
    rw [←card_filter,weight]
    congr 1
    ext i
    simp only [mem_filter]
    exact ⟨fun m => ⟨win_sub w m.1,m⟩,fun m => m.2⟩
  simp_rw [e]
  rw [sum_comm]
  apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
  rw [←mul_assoc,show 2*2=4 from rfl,mul_sum,sum_const_nat localCount,size_axes hn]
  ring

lemma mass (hn : Fintype.card X=2*p+1) (a : Sat A f p) :
    (∑ w,(win A f w).card)=Fintype.card (Word X)*p := by
  have u := total (win A f) (fun i => if i∈axes f then 1 else 0) (by
    intro w i
    by_cases m : i∈axes f
    · by_cases e : i∈win A f w <;> simp only [opp a _ m,e,m,not_false_eq_true,not_true_eq_false,ite_true,ite_false,add_zero,zero_add]
    have r (v : Word X) : i ∉ win A f v := fun h => m (win_sub v h)
    simp only [m,r,ite_false,add_zero])
  have c : (∑ i, if i∈axes f then 1 else 0)=2*p := by rw [←card_filter,filter_mem_eq_inter,univ_inter,size_axes hn]
  rw [c] at u
  linarith only [u]

lemma count (hn : Fintype.card X=2*p+1) (hp : 2≤p) (a : Sat A f p)
    (h : Complete H f) (g : ∀ w ∈ H, Full A p w) :
    p*Fintype.card (Word X) ≤ (p+1)*H.ncard := by
  have upper : (∑ v,(touches A f v).card) ≤ H.ncard := by
    have u := sum_le_sum (s:=univ) (fun v _ => at_most hn hp a h g v)
    rw [←card_filter] at u
    have eq : (univ.filter fun v => v∈H)=H.toFinset := by ext; simp
    rwa [eq,←Set.ncard_coe_finset,Set.coe_toFinset] at u
  have eq : (∑ v,(touches A f v).card)=2*p*(∑ v,blank A f v) := by
    simp only [touches,card_filter]
    change (∑ v,∑ i∈axes f,blank A f (StablePuncture.flip i v))=_
    rw [sum_comm]
    simp_rw [flip_sum]
    rw [sum_const,smul_eq_mul,size_axes hn]
  rw [eq] at upper
  have lo := sum_le_sum (s:=univ) (fun v _ => pointwise a v)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,sum_add_distrib,
    ←sum_mul,←sum_mul,←sum_mul,mass hn a] at lo
  linarith only [lo,sum_weight hn a,Nat.mul_le_mul_right (p+1) upper]
end
end OneFree

open StablePuncture in

theorem stable_compression_one_exceptional_puncture {X : Type*} [Fintype X] (H : Set (X → Bool))
    (p : ℕ) (hn : Fintype.card X=2*p+1) (hp : 2≤p) (f : X)
    (h : ∀ w : X → Bool, w ∉ H → ∀ i : X, i≠f → StablePuncture.flip i w ∈ H)
    (hs : has_stable_sample_compression H p) :
    p*2^(2*p+1) ≤ (p+1)*H.ncard := by
  classical
  have c : OneFree.Complete H f := fun w i hi hw => h w hw i ((OneFree.mem_axes _ _).mp hi)
  obtain ⟨A,a,g⟩ := OneFree.sat_of_stable hn c hs
  have u := OneFree.count hn hp a c g
  simpa [Word,Fintype.card_fun,hn] using u
