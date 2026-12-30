import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_dense_reduction

Topic: social_choice   Node: 2fdf81fe4e4e

Provenance: helper lemma. IN-3549, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Strengthening of ejr_prepaid_schemes_exist using the deletion and extension argument of IN-3506. Applies the greedy walk and endpoint budgets of ejr_prepaid_adaptive without requiring tight demands.

The following assertion suffices to prove ejr_prepaid_schemes_exist. Give each voter mass a/n. Assume positive n,a, an integer t at least four, a set S among n voters, seeds D contained in S and a finite family F of subsets of S. Each demand has mass at least 1+1/t, more than one quota of mass outside D, and at least one seed. For every proper subfamily B, the number of demands in B plus the mass of voters in S outside both D and the union of B is strictly smaller than for F. Then F has an EJRPrepaid.scheme at scale t with prices at least t−1 on S and exactly t on D.
-/

namespace EJRReserve
open Finset EJRThree EJRPrepaid
set_option maxHeartbeats 1600000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F B P Q : Finset (Finset (Fin n))}
variable {M L : Blocks n} {c r : Fin n → ℕ}

def fixed (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (a t : ℕ) : Prop :=
  ∃ P M c r, scheme S D F P a t t M c r ∧
    ∀ i ∈ S, t-1 ≤ c i ∧ (i ∈ D → c i=t)

def gained (S D : Finset (Fin n)) (P : Finset (Finset (Fin n))) (L : Blocks n) :=
  rest S D P ∩ L.toFinset.biUnion id

lemma extra {h k r c u : ℕ} (ht : 4≤t) (kc : 0<k) (space : h+k ≤ t+1)
    (uc : u≤1) (cl : t-1≤c) (ch : c≤t)
    (l : r ≤ t*(1+h)) (z : r+c*(t+1-h-u)+t*u ≤ t*(1+t)) :
    r+(t-1)*k+u ≤ t*(1+(h+k)) ∧
    r+(t-1)*k+u+c*(t+1-(h+k)) ≤ t*(1+t) := by
  have a : (t-1)*k+k = t*k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ t by omega)]
  have b := congrArg (c * ·) (show t+1-h-u+u = t+1-(h+k)+k by omega)
  rw [mul_add,mul_add c (t+1-(h+k))] at b
  constructor
  · rw [← add_assoc 1 h k,mul_add]; omega
  rcases (show c=t-1 ∨ c=t by omega) with e|e
  · subst c
    have o := congrArg (· * u) (Nat.sub_add_cancel (show 1 ≤ t by omega))
    rw [add_mul,one_mul] at o
    omega
  · subst c
    omega

lemma pos_hits {i : Fin n} :
    i ∈ L.toFinset.biUnion id ↔ 0 < deg L i := by
  induction L with
  | nil => simp [nil]
  | cons G L ih =>
    simp only [List.toFinset_cons,biUnion_insert,mem_union,id_eq,ih,more]
    split <;> simp_all

lemma lift (ht : 4≤t) (bf : B ⊆ F)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (old : scheme S D B P a t t M c r)
    (rate : ∀ i ∈ S, t-1 ≤ c i ∧ (i ∈ D → c i=t))
    (l : inside F L)
    (room : ∀ i ∈ S, 0 < deg L i → initial D M i + deg L i ≤ t+1)
    (new : ∀ G ∈ F, G ∉ B → ∃ i ∈ G, t+1 ≤ initial D M i + deg L i)
    (money : L.toFinset.card*n ≤ (gained S D P L).card*a)
    (fund : L.length*n ≤ t*((gained S D P L).card*a)) :
    fixed S D F a t := by
  let U := gained S D P L
  have us : U ⊆ S := inter_subset_left.trans (sdiff_subset.trans sdiff_subset)
  obtain ⟨tp,pf,af,m,pm,fees,bal,ok⟩ := old
  have restEq : rest S D (P ∪ L.toFinset) = rest S D P \ L.toFinset.biUnion id := by
    ext i
    simp only [rest,union_biUnion,mem_sdiff,mem_union]
    tauto
  have hits (i) : initial D (M++L) i = initial D M i + deg L i := by
    rw [initial,initial,plus,add_assoc]
  let R := fun i => r i+(t-1)*deg L i+jr U i
  refine ⟨P ∪ L.toFinset,M++L,c,R,⟨tp,union_subset (pf.trans bf)
    (fun G g => l G (List.mem_toFinset.mp g)),?_,?_,?_,?_,?_,?_⟩,rate⟩
  · have d := card_sdiff_add_card_inter (rest S D P) (L.toFinset.biUnion id)
    have up := Nat.mul_le_mul_right n (card_union_le P L.toFinset)
    unfold afford at *
    rw [restEq]
    unfold gained at money
    linarith only [up,af,money,congrArg (· * a) d]
  · intro G g
    exact (List.mem_append.mp g).elim (fun x => bf (m G x)) (l G)
  · intro G g
    exact List.mem_append.mpr ((mem_union.mp g).imp (pm G) List.mem_toFinset.mp)
  · intro i hi
    obtain ⟨ch,o,z⟩ := fees i hi
    rw [hits,restEq]
    refine ⟨ch,?_⟩
    by_cases v : i ∈ L.toFinset.biUnion id
    · have a := extra ht (pos_hits.mp v) (room i hi (pos_hits.mp v))
        (show jr (rest S D P) i≤1 by unfold jr; split <;> omega) (rate i hi).1 ch o z
      simpa only [R,jr,U,gained,mem_inter,mem_sdiff,v,and_true,not_true_eq_false,and_false,if_false,Nat.sub_zero,mul_zero,add_zero] using a
    have e : deg L i = 0 := Nat.eq_zero_of_not_pos (mt pos_hits.mpr v)
    simpa only [R,jr,U,gained,mem_inter,mem_sdiff,v,not_false_eq_true,and_true,and_false,if_false,e,mul_zero,add_zero] using And.intro o z
  · have good := valid h l
    unfold claim at good
    have y : L.length*n ≤ t*(U.card*a) := fund
    have cost : t*L.length*n ≤ (t-1)*(∑ i ∈ S, deg L i)*a+U.card*a := by
      apply Nat.le_of_mul_le_mul_left _ tp
      have eq := congrArg (fun j => j*(t+1)*L.length*n) (Nat.sub_add_cancel (show 1≤t by omega))
      linarith only [Nat.mul_le_mul_left (t-1) good,eq,y]
    simp only [R,sum_add_distrib,← mul_sum,sumJ us,List.length_append]
    linarith only [cost,bal]
  · intro G g low
    by_cases b : G ∈ B
    · refine ok G b ?_
      intro i ig
      have := low i ig
      rw [hits] at this
      omega
    obtain ⟨i,ig,z⟩ := new G g b
    have := low i ig
    rw [hits] at this
    omega

end EJRReserve
namespace EJRReserve
open Finset EJRThree EJRPrepaid
set_option maxHeartbeats 1400000
variable {n a t : ℕ} {S D H : Finset (Fin n)} {F B P T : Finset (Finset (Fin n))}
variable {M L : Blocks n} {c r : Fin n → ℕ}

def count (G : Finset (Fin n)) (L : Blocks n) : ℕ :=
  (L.filter fun H => decide (G=H)).length

lemma cnt_cons (G H : Finset (Fin n)) (L : Blocks n) :
    count G (H::L) = count G L + if G=H then 1 else 0 := by
  by_cases h : G=H <;> simp [count,h]

lemma cntDeg {G : Finset (Fin n)} {i} (hi : i ∈ G) :
    count G L ≤ deg L i := by
  induction L with
  | nil => simp [count,nil]
  | cons H L ih =>
    rw [cnt_cons,more]
    apply Nat.add_le_add ih
    by_cases h : G=H
    · subst H; simp [hi]
    simp [h]

lemma cntLen (l : inside F L) : ∑ G ∈ F, count G L = L.length := by
  induction L with
  | nil => simp [count]
  | cons H L ih =>
    simp only [cnt_cons,sum_add_distrib,ih (fun G g => l G (List.mem_cons_of_mem _ g)),
      List.length_cons,sum_ite_eq',if_pos (l H List.mem_cons_self)]

def own (S D : Finset (Fin n)) (B T : Finset (Finset (Fin n))) :=
  rest S D B ∩ T.biUnion id

lemma seeded (ht : 4≤t) (bf : B ⊆ F)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (sd : ∀ G ∈ F, ∃ i ∈ G, i ∈ D)
    (good : fixed S D B a t)
    (hall : ∀ T ⊆ F \ B, T.card*n ≤ (own S D B T).card*a) :
    fixed S D F a t := by
  obtain ⟨P,M,c,r,z,rate⟩ := good
  have hh : ∀ G ∈ F \ B, G ⊆ S ∧ G.Nonempty := by
    intro G g
    have f := (mem_sdiff.mp g).1
    obtain ⟨i,ig,_⟩ := sd G f
    exact ⟨(h G f).1,i,ig⟩
  obtain ⟨L,l,_,bd,win⟩ := walk hh t (initial D M)
  have sub : L.toFinset ⊆ F \ B := fun G g => l G (List.mem_toFinset.mp g)
  have cover : own S D B L.toFinset ⊆ gained S D P L := by
    intro i hi
    obtain ⟨x,y⟩ := mem_inter.mp hi
    obtain ⟨m,n⟩ := mem_sdiff.mp x
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨m,?_⟩,y⟩
    intro bad
    obtain ⟨G,g,w⟩ := mem_biUnion.mp bad
    exact n (mem_biUnion.mpr ⟨G,z.2.1 g,w⟩)
  have pay := (hall _ sub).trans (Nat.mul_le_mul_right a (card_le_card cover))
  refine lift ht bf h z rate (fun G g => (mem_sdiff.mp (l G g)).1)
    (fun i hi pos => by have := bd i hi; omega)
    (fun G g ng => win G (mem_sdiff.mpr ⟨g,ng⟩)) pay ?_
  have v : L.length ≤ L.toFinset.card*t := by
    rw [← cntLen (F:=L.toFinset) (L:=L) (fun _ g => List.mem_toFinset.mpr g)]
    apply (sum_le_sum (g:=fun _ => t) ?_).trans (by rw [sum_const,smul_eq_mul])
    intro G g
    have f := (mem_sdiff.mp (sub g)).1
    obtain ⟨i,ig,id⟩ := sd G f
    refine (cntDeg ig).trans ((bd i ((h G f).1 ig)).trans ?_)
    rw [initial,bonus,if_pos id]
    omega
  linarith only [Nat.mul_le_mul_right n v,Nat.mul_le_mul_left t pay]

lemma pure (ht : 4≤t) (f : H ∈ F) (no : Disjoint H D)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (good : fixed S D (F.filter fun G => Disjoint G H) a t) :
    fixed S D F a t := by
  obtain ⟨P,M,c,r,z,rate⟩ := good
  let L := copies [H] (t+1)
  have disj : ∀ i ∈ H, initial D M i = 0 ∧ i ∈ rest S D P := by
    intro i hi
    have d := disjoint_left.mp no hi
    have x : deg M i = 0 := by
      by_contra! b
      obtain ⟨G,g,y⟩ := mem_biUnion.mp (pos_hits.mpr (Nat.pos_of_ne_zero b))
      exact disjoint_left.mp (mem_filter.mp (z.2.2.2.1 G (List.mem_toFinset.mp g))).2 y hi
    refine ⟨by simp [initial,bonus,d,x],mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(h H f).1 hi,d⟩,?_⟩⟩
    intro bad
    obtain ⟨G,g,y⟩ := mem_biUnion.mp bad
    exact disjoint_left.mp (mem_filter.mp (z.2.1 g)).2 y hi
  have eq : L.toFinset = {H} := by ext G; simp [L,EJRThree.mem]
  have g : gained S D P L = H := by
    unfold gained
    rw [eq, singleton_biUnion]
    exact inter_eq_right.mpr fun i h => (disj i h).2
  have dd (i) : deg L i = if i ∈ H then t+1 else 0 := by
    by_cases x : i ∈ H <;> simp [L,often,more,nil,x]
  refine lift (L:=L) ht (filter_subset _ _) h z rate ?_ ?_ ?_ ?_ ?_
  · intro G y
    have : G ∈ L.toFinset := List.mem_toFinset.mpr y
    rw [eq,mem_singleton] at this
    subst G; exact f
  · intro i hi pos
    by_cases x : i ∈ H
    · rw [(disj i x).1,dd,if_pos x,zero_add]
    simp [dd,x] at pos
  · intro G y a'
    obtain ⟨i,w,v⟩ := not_disjoint_iff.mp (fun r => a' (mem_filter.mpr ⟨y,r⟩))
    exact ⟨i,w,by rw [dd,if_pos v]; omega⟩
  · rw [g,eq,card_singleton,one_mul]
    apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
    linarith [(h H f).2]
  · rw [g]
    simp only [L,long,List.length_singleton,mul_one]
    linarith only [(h H f).2]
end EJRReserve
namespace EJRReserve
open Finset EJRThree EJRPrepaid
set_option maxHeartbeats 1600000
variable {n a t : ℕ} {S D : Finset (Fin n)} {F B : Finset (Finset (Fin n))}

def score (S D : Finset (Fin n)) (a : ℕ) (B : Finset (Finset (Fin n))) :=
  B.card*n+(rest S D B).card*a

def dense (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (a : ℕ) :=
  ∀ B ⊂ F, score S D a B < score S D a F

lemma sparse (no : ¬dense S D F a) :
    ∃ B ⊂ F, ∀ T ⊆ F \ B, T.card*n ≤ (own S D B T).card*a := by
  unfold dense at no
  push Not at no
  obtain ⟨A,f,p⟩ := no
  let U := F.powerset.filter (fun B => B ⊂ F)
  obtain ⟨B,b,z⟩ := exists_max_image U (score S D a)
    (show U.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr f.1,f⟩⟩)
  have bf := (mem_filter.mp b).2
  refine ⟨B,bf,?_⟩
  intro T ts
  have u : B ∪ T ⊆ F := union_subset bf.1 (ts.trans sdiff_subset)
  have up : score S D a (B ∪ T) ≤ score S D a B := by
    rcases eq_or_ssubset_of_subset u with e|g
    · rw [e]
      exact p.trans (z A (mem_filter.mpr ⟨mem_powerset.mpr f.1,f⟩))
    exact z _ (mem_filter.mpr ⟨mem_powerset.mpr u,g⟩)
  have e : rest S D (B ∪ T) = rest S D B \ T.biUnion id := by
    ext i
    simp only [rest,union_biUnion,mem_sdiff,mem_union]
    tauto
  have d : Disjoint B T := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (ts y)).2 x
  unfold score at up
  rw [e,card_union_of_disjoint d] at up
  unfold own
  linarith only [up,congrArg (· * a) (card_sdiff_add_card_inter (rest S D B) (T.biUnion id))]

lemma solveLarge (ht : 4≤t)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (big : ∀ G ∈ F, n < (G \ D).card*a)
    (finish : ∀ B ⊆ F, dense S D B a → (∀ G ∈ B, ∃ i ∈ G, i ∈ D) → fixed S D B a t) :
    fixed S D F a t := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have smaller (B) (b : B ⊂ F) : fixed S D B a t :=
      ih B b (fun G g => h G (b.1 g)) (fun G g => big G (b.1 g))
        (fun U u => finish U (u.trans b.1))
    by_cases s : ∀ G ∈ F, ∃ i ∈ G, i ∈ D
    · by_cases tight : dense S D F a
      · exact finish F (Subset.refl _) tight s
      obtain ⟨B,b,z⟩ := sparse tight
      exact seeded ht b.1 h s (smaller B b) z
    push Not at s
    obtain ⟨H,f,no⟩ := s
    refine pure ht f (disjoint_left.mpr no) h (smaller _ ⟨filter_subset _ _,?_⟩)
    intro all
    have dis := (mem_filter.mp (all f)).2
    obtain ⟨i,ig⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (big H f)))
    exact disjoint_left.mp dis (mem_sdiff.mp ig).1 (mem_sdiff.mp ig).1

end EJRReserve
open Finset EJRReserve EJRThree EJRPrepaid
set_option maxHeartbeats 1500000

theorem ejr_prepaid_dense_reduction (solve :
    ∀ (n a t : ℕ), 0<n → 0<a → 4≤t →
    ∀ (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))), D ⊆ S →
    (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) →
    (∀ G ∈ F, n < (G \ D).card*a) → (∀ G ∈ F, ∃ i ∈ G, i ∈ D) →
    dense S D F a → fixed S D F a t) :
    ∀ (n a t : ℕ), 0<n → 0<a → 4≤t →
    ∀ (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))), D ⊆ S →
    (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) →
      ∃ (P : Finset (Finset (Fin n))) (K : ℕ) (M : List (Finset (Fin n))) (c r : Fin n → ℕ),
        EJRPrepaid.scheme S D F P a t K M c r := by
  intro n a t hn ha ht S D F ds h
  let B := F.filter (fun G => n < (G \ D).card*a)
  have bf : B ⊆ F := filter_subset _ _
  have big : ∀ G ∈ B, n < (G \ D).card*a := fun _ g => (mem_filter.mp g).2
  have good := solveLarge ht (fun G g => h G (bf g)) big
    (fun U u d s => solve n a t hn ha ht S D U ds
      (fun G g => h G (bf (u g))) (fun G g => big G (u g)) s d)
  obtain ⟨P,M,c,r,⟨tp,pf,af,m,pm,rate,cash,fee⟩,strong⟩ := good
  refine ⟨P,t,M,c,r,tp,pf.trans bf,af,(fun G g => bf (m G g)),pm,rate,cash,?_⟩
  intro G g low
  by_cases b : n < (G \ D).card*a
  · exact fee G (mem_filter.mpr ⟨g,b⟩) low
  have l : (∑ _i ∈ G, t) ≤ ∑ i ∈ G, (c i+jr (G \ D) i) := by
    apply sum_le_sum
    intro i ig
    obtain ⟨x,y⟩ := strong i ((h G g).1 ig)
    by_cases e : i ∈ D
    · rw [y e]; exact Nat.le_add_right _ _
    rw [jr, if_pos (mem_sdiff.mpr ⟨ig,e⟩)]
    omega
  rw [sum_const,smul_eq_mul,sum_add_distrib,sumJ sdiff_subset] at l
  linarith only [Nat.mul_le_mul_right a l,le_of_not_gt b,(h G g).2]
