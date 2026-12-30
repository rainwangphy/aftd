import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_reduction

Topic: social_choice   Node: 38157968e999

Provenance: helper lemma. IN-3549, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Reduction of ejr_prepaid_schemes_exist for the integral ratio high-demand problem. Uses the prices and list operations of ejr_prepaid_adaptive.

In ejr_prepaid_schemes_exist it suffices to solve instances satisfying all three restrictions below. Use mass a/n per voter. Some demand has fresh mass over one. For every H the part of H outside the union of demands avoiding its seeds has mass below one. For every H of fresh mass at least one, t times its mass plus the mass of seeds outside H in no demand disjoint from H is strictly less than t+1 plus its seed mass.
-/

namespace EJRStrip
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1400000
variable {n a t : ℕ} {S D U H : Finset (Fin n)} {F : Finset (Finset (Fin n))}

lemma base (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (low : ∀ G ∈ F, (G \ D).card*a ≤ n) :
    possible S D F a t := by
  let U := S \ D
  refine ⟨∅,t,[],price t U,fun i => t*(1+jr D i),by omega,empty_subset _,?_,?_,?_,?_,?_,?_⟩
  · simp [afford,rest]
  · simp [inside]
  · simp
  · intro i hi
    by_cases x : i ∈ D
    · simp [initial,bonus,price,rest,U,jr,hi,x,nil,show t+1-2=t-1 by omega]
      rw [← mul_add]
      exact ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega)⟩
    · simp [initial,bonus,price,rest,U,jr,hi,x,nil]
      all_goals try omega
      all_goals nlinarith [congrArg (t * ·) (Nat.sub_add_cancel (show 1 ≤ t by omega))]
  · simp only [List.length_nil,zero_mul,zero_add,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
      sumJ ds,mul_one]
    exact le_of_eq (by ring)
  intro G g _
  have j : G ∩ U = G \ D := by
    ext i
    simp only [mem_inter,U,mem_sdiff]
    exact ⟨fun x => ⟨x.1,x.2.2⟩,fun x => ⟨x.1,(h G g).1 x.1,x.2⟩⟩
  have k := EJRThree.funded (U:=U) (R:=[G]) ht h
    (by simpa [inside] using g) (by simpa [j] using low G g)
  unfold pay at k
  have eq : (∑ i ∈ S, price t U i*deg [G] i) = ∑ i ∈ G, price t U i := by
    have e : S.filter (fun i => i ∈ G)=G := by
      ext i
      simp only [mem_filter]
      exact ⟨And.right,fun x => ⟨(h G g).1 x,x⟩⟩
    simp_rw [more,nil,zero_add,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,e]
  simpa only [eq,List.length_singleton,mul_one] using k

def block (H : Finset (Fin n)) (k : ℕ) := copies [H] k

lemma block_in (g : H ∈ F) (k) : inside F (block H k) := by
  intro G h
  obtain rfl : G=H := List.mem_singleton.mp ((EJRThree.mem _ k G).mp h).2
  exact g

lemma hits (D : Finset (Fin n)) (k) {i} (h : i ∈ H) :
    initial D (block H k) i = bonus D i + k := by
  simp [initial,block,often,more,nil,h]

lemma partStep (ht : 4≤t) (g : H ∈ F) (hs : H ⊆ S)
    (uh : U ⊆ H) (pay : n ≤ U.card*a)
    (touch : ∀ G ∈ F, ¬Disjoint G U → ¬Disjoint G (H ∩ D))
    (ok : possible (S \ U) (D \ U) (avoid F U) a t) :
    possible S D F a t := by
  refine ejr_prepaid_strip (P:=∅) (uh.trans hs) (empty_subset _)
    (block_in g (t-1)) (by simp) (by simp [afford,rest]) ?_
    (fun i => t+jr (D ∩ U) i) ?_ ?_ ok
  · intro G e v
    obtain ⟨i,z,y⟩ := not_disjoint_iff.mp (touch G e v)
    refine ⟨i,z,?_⟩
    rw [hits D _ (mem_inter.mp y).1,bonus,if_pos (mem_inter.mp y).2]
    omega
  · intro i iu
    rw [hits D _ (uh iu)]
    by_cases x : i ∈ D <;> simp [jr,bonus,rest,x,iu] <;> omega
  · simp only [block,long,List.length_singleton,mul_one,sum_add_distrib,sum_const,
      smul_eq_mul,sumJ (show D ∩ U ⊆ U from inter_subset_right)]
    linarith only [Nat.mul_le_mul_left (t-1) pay,
      congrArg (fun j => j*U.card*a) (Nat.sub_add_cancel (show 1 ≤ t by omega))]

lemma fullStep (ht : 4≤t) (g : H ∈ F)
    (hu : H ⊆ U) (us : U ⊆ S) (outside : U \ H ⊆ D)
    (fresh : n ≤ (H \ D).card*a)
    (pay : (t+1)*n+(D ∩ H).card*a ≤ (t*H.card+(U \ H).card)*a)
    (touch : ∀ G ∈ F, ¬Disjoint G U → ¬Disjoint G H)
    (ok : possible (S \ U) (D \ U) (avoid F U) a t) :
    possible S D F a t := by
  have e : rest U (D ∩ U) {H} = ∅ := by
    ext i
    simp only [rest,mem_sdiff,mem_inter,mem_biUnion,mem_singleton,id_eq,exists_eq_left,
      notMem_empty,iff_false]
    exact fun ⟨⟨iu,x⟩,y⟩ => x ⟨outside (mem_sdiff.mpr ⟨iu,y⟩),iu⟩
  refine ejr_prepaid_strip (P:={H}) us (singleton_subset_iff.mpr g)
    (block_in g (t+1)) (by simp [block,EJRThree.mem]) ?_ ?_
    (fun i => if i ∈ H then 1+t else 3) ?_ ?_ ok
  · rw [afford,e,card_empty,zero_mul,add_zero,card_singleton,one_mul]
    apply fresh.trans
    apply Nat.mul_le_mul_right
    apply card_le_card
    exact sdiff_subset_sdiff hu inter_subset_left
  · intro G f x
    obtain ⟨i,z,y⟩ := not_disjoint_iff.mp (touch G f x)
    exact ⟨i,z,by rw [hits D _ y]; omega⟩
  · intro i iu
    rw [e]
    by_cases x : i ∈ H
    · rw [hits D _ x]; simp [jr,x]; omega
    have d := outside (mem_sdiff.mpr ⟨iu,x⟩)
    simp [initial,bonus,jr,x,d]
    all_goals omega
  · have dk : (D ∩ U) \ H = U \ H := by
      ext i
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨outside (mem_sdiff.mpr h),h.1⟩,h.2⟩⟩
    have dh : D ∩ U ∩ H = D ∩ H := by
      ext i
      simp only [mem_inter]
      exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,hu q.2⟩,q.2⟩⟩
    have du := card_sdiff_add_card_inter (D ∩ U) H
    rw [dk,dh] at du
    have s : (∑ i ∈ U, if i ∈ H then 1+t else 3) =
        H.card*(1+t)+(U \ H).card*3 := by
      rw [partition_sum hu]
      have l : (∑ i ∈ H, if i ∈ H then 1+t else 3) = ∑ _i ∈ H, (1+t) :=
        by apply sum_congr rfl; intro i hi; rw [if_pos hi]
      have r : (∑ i ∈ U \ H, if i ∈ H then 1+t else 3) = ∑ _i ∈ U \ H, 3 :=
        by apply sum_congr rfl; intro i hi; rw [if_neg (mem_sdiff.mp hi).2]
      rw [l,r,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    simp only [block,long,List.length_singleton,mul_one,s]
    linarith only [pay,congrArg (· * a) du,congrArg (· * a) (card_sdiff_add_card_eq_card hu)]
end EJRStrip
namespace EJRStrip
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1200000
variable {n a t : ℕ} {S D H : Finset (Fin n)} {F : Finset (Finset (Fin n))}

def exposed (D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (H : Finset (Fin n)) :=
  H \ (avoid F (H ∩ D)).biUnion id

def freeSeeds (D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (H : Finset (Fin n)) :=
  (D \ H) \ (avoid F H).biUnion id

def tough (D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (a t : ℕ) :=
  (∃ H ∈ F, n < (H \ D).card*a) ∧
  (∀ H ∈ F, (exposed D F H).card*a < n) ∧
  ∀ H ∈ F, n ≤ (H \ D).card*a →
    (t*H.card+(freeSeeds D F H).card)*a < (t+1)*n+(D ∩ H).card*a

lemma free_hit {G : Finset (Fin n)} (g : G ∈ F)
    (z : ¬Disjoint G (H ∪ freeSeeds D F H)) : ¬Disjoint G H := by
  intro u
  obtain ⟨i,ig,h⟩ := not_disjoint_iff.mp z
  rcases mem_union.mp h with m|m
  · exact disjoint_left.mp u ig m
  exact (mem_sdiff.mp m).2 (mem_biUnion.mpr ⟨G,mem_filter.mpr ⟨g,u⟩,ig⟩)

lemma core (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (bad : ¬possible S D F a t)
    (min : ∀ U ⊆ S, U.Nonempty → possible (S \ U) (D \ U) (avoid F U) a t) :
    tough D F a t := by
  refine ⟨?_,?_,?_⟩
  · by_contra! small
    exact bad (base ht ds h small)
  · intro H g
    by_contra! p
    have sub : exposed D F H ⊆ H := sdiff_subset
    refine bad (partStep ht g (h H g).1 sub p ?_
      (min _ (sub.trans (h H g).1) (card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le p)))))
    intro G a' overlap disj
    obtain ⟨i,ig,u⟩ := not_disjoint_iff.mp overlap
    exact (mem_sdiff.mp u).2 (mem_biUnion.mpr ⟨G,mem_filter.mpr ⟨a',disj⟩,ig⟩)
  · intro H g fresh
    by_contra! p
    let U := H ∪ freeSeeds D F H
    have us : U ⊆ S := union_subset (h H g).1 (fun _ b =>
      ds (mem_sdiff.mp (mem_sdiff.mp b).1).1)
    have e : U \ H = freeSeeds D F H := by
      ext i
      simp only [U,mem_sdiff,mem_union]
      exact ⟨fun y => y.1.resolve_left y.2, fun y => ⟨Or.inr y,(mem_sdiff.mp (mem_sdiff.mp y).1).2⟩⟩
    have hu : H ⊆ U := subset_union_left
    refine bad (fullStep ht g hu us ?_ fresh (by rwa [e])
      (fun _ k => free_hit k) (min U us ?_))
    · rw [e]
      exact (sdiff_subset.trans sdiff_subset)
    exact (card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le fresh))).mono (sdiff_subset.trans hu)

lemma minimum (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (bad : ¬possible S D F a t) :
    ∃ (V E : Finset (Fin n)) (L : Finset (Finset (Fin n))),
      V ⊆ S ∧ E = D ∩ V ∧ L ⊆ F ∧ E ⊆ V ∧ (∀ G ∈ L, G ⊆ V ∧ (t+1)*n ≤ G.card*(t*a)) ∧ tough E L a t ∧ ¬possible V E L a t := by
  classical
  let faulty (j : ℕ) := ∃ (V E : Finset (Fin n)) (L : Finset (Finset (Fin n))),
    V.card = j ∧ V ⊆ S ∧ E = D ∩ V ∧ L ⊆ F ∧ E ⊆ V ∧ (∀ G ∈ L, G ⊆ V ∧ (t+1)*n ≤ G.card*(t*a)) ∧ ¬possible V E L a t
  have any : ∃ j, faulty j := ⟨_,S,D,F,rfl,Subset.refl _,(inter_eq_left.mpr ds).symm,Subset.refl _,ds,h,bad⟩
  obtain ⟨V,E,L,eq,vs,ed,lf,ev,hL,no⟩ := Nat.find_spec any
  refine ⟨V,E,L,vs,ed,lf,ev,hL,core hn ht ev hL no ?_,no⟩
  intro U uv pos
  by_contra no'
  apply Nat.find_min any (show (V \ U).card < Nat.find any by
    have w := card_sdiff_add_card_eq_card uv
    have := card_pos.mpr pos
    omega)
  refine ⟨V \ U,E \ U,avoid L U,rfl,sdiff_subset.trans vs,?_,(filter_subset _ _).trans lf,sdiff_subset_sdiff ev (Subset.refl _),?_,no'⟩
  · rw [ed]; ext i; simp only [mem_sdiff,mem_inter]; tauto
  intro G g
  obtain ⟨f,d⟩ := mem_filter.mp g
  exact ⟨fun i ig => mem_sdiff.mpr ⟨(hL G f).1 ig,disjoint_left.mp d ig⟩,(hL G f).2⟩

end EJRStrip
open EJRStrip EJRPrepaid EJRThree Finset

theorem ejr_prepaid_reduction (solve :
    ∀ (n a t : ℕ), 0<n → 0<a → 4≤t →
    ∀ (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))), D ⊆ S →
      (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) → tough D F a t → possible S D F a t) :
    ∀ (n a t : ℕ), 0<n → 0<a → 4≤t →
    ∀ (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))), D ⊆ S →
      (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) →
      ∃ (P : Finset (Finset (Fin n))) (K : ℕ) (M : List (Finset (Fin n))) (c r : Fin n → ℕ),
        EJRPrepaid.scheme S D F P a t K M c r := by
  intro n a t hn ha ht S D F ds h
  change possible S D F a t
  by_contra bad
  obtain ⟨V,E,L,_,_,_,ev,ok,hard,no⟩ := EJRStrip.minimum hn ht ds h bad
  exact no (solve n a t hn ha ht V E L ev ok hard)
