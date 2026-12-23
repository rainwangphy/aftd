import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankProductLottery
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinningSet

/-!
# condorcet_four_opposition_lt_4997_of_le_twenty_eight

Topic: social_choice   Node: 76f68b370b51

Provenance: original. Related work: OP-4157, IN-2651. Original partial result. Four-seat opposition as in https://hexagonmath.org/pdf/2611.00898v1 and the lottery approach in https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/product_lottery.md.

For any natural numbers n and m with 0 < n and m ≤ 28 and any profile P assigning each voter in Fin n a permutation of Fin m giving positions with position zero best, there exists a finite set S of candidates of cardinality at most four such that S is a Condorcet winning set for P and for every candidate a outside S, 10000 times the number of voters v satisfying P v a < P v b for every b in S is strictly less than 4997 times n.
-/

open Finset
namespace SeatMeasure
noncomputable section
set_option maxHeartbeats 1200000
variable {m : ℕ} {w : Vector m} {A : Finset (Fin m)} {i j : Fin m}
def es (w : Vector m) (A : Finset (Fin m)) (k : ℕ) :=
  ∑ S ∈ A.powersetCard k, wt w S

lemma es_nn (p : ∀ i, 0 < w i) (A : Finset (Fin m)) (k : ℕ) : 0 ≤ es w A k :=
  sum_nonneg fun S _ => nn (fun i => (p i).le) S
lemma es_pos (p : ∀ i, 0 < w i) {k : ℕ} (hk : k ≤ A.card) : 0 < es w A k :=
  sum_pos (fun S _ => prod_pos fun i _ => p i) (powersetCard_nonempty.mpr hk)
lemma es_zero (w : Vector m) {k : ℕ} (hk : A.card < k) : es w A k = 0 := by
  unfold es
  exact sum_eq_zero (fun S hS => False.elim (hk.not_ge
    ((mem_powersetCard.mp hS).2 ▸ card_le_card (mem_powersetCard.mp hS).1)))
lemma empty (w : Vector m) (A : Finset (Fin m)) : es w A 0 = 1 := by
  simp [es,wt]

lemma deleted (w : Vector m) (A : Finset (Fin m)) (i : Fin m) (k : ℕ) :
    es w (A.erase i) k = ∑ S ∈ A.powersetCard k, if i ∈ S then 0 else wt w S := by
  have a : (A.erase i).powersetCard k = (A.powersetCard k).filter (fun S => i ∉ S) := by
    ext S
    simp only [mem_powersetCard,mem_filter,subset_erase]
    tauto
  rw [es,a,sum_filter]
  simp

lemma selected (w : Vector m) (hi : i ∈ A) (k : ℕ) :
    w i*es w (A.erase i) k = ∑ S ∈ A.powersetCard (k+1), if i ∈ S then wt w S else 0 := by
  rw [es,mul_sum,← sum_filter]
  refine sum_bij' (fun S _ => insert i S) (fun S _ => S.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨a,b⟩ := mem_powersetCard.mp hS
    have ne : i ∉ S := fun u => notMem_erase _ _ (a u)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hi (a.trans (erase_subset _ _)),by rw [card_insert_of_notMem ne,b]⟩,mem_insert_self _ _⟩
  · intro S hS
    obtain ⟨a,b⟩ := mem_filter.mp hS
    obtain ⟨u,v⟩ := mem_powersetCard.mp a
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ u,by rw [card_erase_of_mem b,v];omega⟩
  · intro S hS
    exact erase_insert (fun e => notMem_erase _ _ ((mem_powersetCard.mp hS).1 e))
  · exact fun S hS => insert_erase (mem_filter.mp hS).2
  intro S hS
  have ne : i ∉ S := fun u => notMem_erase _ _ ((mem_powersetCard.mp hS).1 u)
  rw [wt,wt,prod_insert ne]

lemma es_split (w : Vector m) (hi : i ∈ A) (k : ℕ) :
    es w A (k+1)=es w (A.erase i) (k+1)+w i*es w (A.erase i) k := by
  rw [deleted,selected w hi,← sum_add_distrib]
  exact sum_congr rfl fun S _ => by split <;> simp

lemma es_sum (w : Vector m) (A : Finset (Fin m)) (k : ℕ) :
    ∑ i ∈ A, es w (A.erase i) k = ((A.card:ℝ)-k)*es w A k := by
  simp_rw [deleted]
  rw [sum_comm,es,mul_sum]
  apply sum_congr rfl
  intro S hS
  obtain ⟨a,b⟩ := mem_powersetCard.mp hS
  have u : (∑ i ∈ A, if i ∈ S then (0:ℝ) else wt w S) =
      ∑ _i ∈ A \ S, wt w S := by
    rw [sdiff_eq_filter,sum_filter];simp
  rw [u,sum_const,nsmul_eq_mul,card_sdiff_of_subset a,Nat.cast_sub (card_le_card a),b]

lemma es_pick (w : Vector m) (A : Finset (Fin m)) (k : ℕ) :
    ∑ i ∈ A, w i*es w (A.erase i) k = ((k:ℝ)+1)*es w A (k+1) := by
  rw [sum_congr rfl (fun i hi => selected w hi k),sum_comm,es,mul_sum]
  apply sum_congr rfl
  intro S hS
  obtain ⟨a,b⟩ := mem_powersetCard.mp hS
  rw [← sum_filter,show A.filter (fun i => i ∈ S)=S by ext; simp;exact fun h => a h,
    sum_const,nsmul_eq_mul,b,Nat.cast_add,Nat.cast_one]

lemma negative (w a b : Fin m → ℝ) (A : Finset (Fin m))
    (rev : ∀ i ∈ A, ∀ j ∈ A, (w i-w j)*(b i*a j-a i*b j) ≤ 0) :
    (∑ i ∈ A, w i*b i)*(∑ i ∈ A, a i) ≤ (∑ i ∈ A,w i*a i)*(∑ i ∈ A,b i) := by
  have v : ∑ i ∈ A, ∑ j ∈ A, (w i*b i*a j+w j*b j*a i - w i*a i*b j-w j*a j*b i) ≤ 0 := by
    exact sum_nonpos fun i hi => sum_nonpos fun j hj => by linarith only [rev i hi j hj]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul] at v
  linarith only [v]

lemma newton (p : ∀ i, 0 < w i) (k : ℕ) (A : Finset (Fin m)) (hk : k+1 ≤ A.card) :
    (k+2:ℝ)*es w A (k+2)*((A.card:ℝ)-k)*es w A k ≤
      (k+1:ℝ)*es w A (k+1)*((A.card:ℝ)-k-1)*es w A (k+1) := by
  induction k generalizing A with
  | zero =>
    have r : ∀ i ∈ A, ∀ j ∈ A,
        (w i-w j)*(es w (A.erase i) 1*es w (A.erase j) 0 -
          es w (A.erase i) 0*es w (A.erase j) 1) ≤ 0 := by
      intro i hi j hj
      by_cases ij : i=j
      · simp [ij]
      rw [es_split w (mem_erase.mpr ⟨Ne.symm ij,hj⟩) 0,es_split w (mem_erase.mpr ⟨ij,hi⟩) 0,
        erase_right_comm (a:=i) (b:=j)]
      simp only [empty]
      linarith only [sq_nonneg (w i-w j)]
    have v := negative w (fun i => es w (A.erase i) 0) (fun i => es w (A.erase i) 1) A r
    rw [es_pick,es_sum,es_pick,es_sum] at v
    push_cast at v ⊢
    linarith only [v]
  | succ k ih =>
    have r : ∀ i ∈ A, ∀ j ∈ A,
        (w i-w j)*(es w (A.erase i) (k+2)*es w (A.erase j) (k+1) -
          es w (A.erase i) (k+1)*es w (A.erase j) (k+2)) ≤ 0 := by
      intro i hi j hj
      by_cases ij : i=j
      · simp [ij]
      let B := (A.erase j).erase i
      have b : es w B (k+2)*es w B k ≤ (es w B (k+1))^2 := by
        by_cases h : B.card < k+2
        · rw [es_zero w h,zero_mul]; exact sq_nonneg _
        have m1 : 0 < (B.card:ℝ)-k := by
          have : (k:ℝ)<B.card := by exact_mod_cast (by omega : k<B.card)
          linarith
        have a := ih B (by omega)
        have u : 0 < (k+2:ℝ)*((B.card:ℝ)-k) := mul_pos (by positivity) m1
        apply le_of_mul_le_mul_left _ u
        linarith only [a,mul_nonneg (show (0:ℝ)≤B.card+1 by positivity) (sq_nonneg (es w B (k+1)))]
      have jt : j ∈ A.erase i := mem_erase.mpr ⟨Ne.symm ij,hj⟩
      have it : i ∈ A.erase j := mem_erase.mpr ⟨ij,hi⟩
      rw [es_split w jt (k+1),es_split w it (k+1),es_split w jt k,es_split w it k,
        erase_right_comm (a:=i) (b:=j)]
      unfold B at b
      linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (w i-w j))]
    have v := negative w (fun i => es w (A.erase i) (k+1)) (fun i => es w (A.erase i) (k+2)) A r
    rw [es_pick,es_sum,es_pick,es_sum] at v
    push_cast at v ⊢
    linarith only [v]

lemma padded (p : ∀ i, 0 < w i) (k n : ℕ) (A : Finset (Fin m))
    (big : A.card ≤ n) (nk : k+2 ≤ n) :
    (k+2:ℝ)*((n:ℝ)-k)*(es w A (k+2)*es w A k) ≤
      (k+1:ℝ)*((n:ℝ)-k-1)*(es w A (k+1))^2 := by
  by_cases h : A.card < k+2
  · rw [es_zero w h,zero_mul,mul_zero]
    have a : (0:ℝ) ≤ (n:ℝ)-k-1 := by
      have : (k:ℝ)+2 ≤ n := by exact_mod_cast nk
      linarith
    exact mul_nonneg (mul_nonneg (by positivity) a) (sq_nonneg _)
  have u := newton p k A (by omega)
  have ms : 0 < (A.card:ℝ)-k := by
    have : (k:ℝ)<A.card := by exact_mod_cast (by omega : k<A.card)
    linarith
  have ns : 0 ≤ (n:ℝ)-k := by
    have : (k:ℝ)+2 ≤ n := by exact_mod_cast nk
    linarith
  apply le_of_mul_le_mul_left _ ms
  linarith only [mul_le_mul_of_nonneg_left u ns,
    mul_nonneg (sub_nonneg.mpr ((Nat.cast_le (α:=ℝ)).mpr big))
      (mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sq_nonneg (es w A (k+1))))]

end
end SeatMeasure
open Finset
namespace SeatMeasure
noncomputable section
set_option maxHeartbeats 2000000
def all5 (P : ℕ → ℝ) := ∑ j ∈ range 5, P j
def low5 (P : ℕ → ℝ) := ∑ j ∈ range 5, ((4:ℝ)-j)*P j

lemma downturn {x y z : ℝ} (decr : y ≤ x) (h : x*z ≤ y^2)
    (yp : 0 ≤ y) (zp : 0 ≤ z) (gap : y=0 → z=0) : z ≤ y := by
  rcases yp.eq_or_lt with a|a
  · rw [gap a.symm,a]
  apply le_of_mul_le_mul_left _ a
  linarith only [h,mul_le_mul_of_nonneg_right decr zp]

lemma compare5 (P Q : ℕ → ℝ) (p : ∀ i<5, 0 ≤ P i) (q : ∀ i<5, 0 < Q i)
    (gap : ∀ i<4, P i=0 → P (i+1)=0)
    (logc : ∀ i<3, (P i/Q i)*(P (i+2)/Q (i+2)) ≤ (P (i+1)/Q (i+1))^2)
    (t : ℝ) (bal : all5 P=t*all5 Q) (hi : low5 P < t*low5 Q) :
    P 0 < t*Q 0 := by
  by_contra! big
  let z := fun j => P j/Q j
  have zp (i : ℕ) (h : i<5) : 0 ≤ z i := div_nonneg (p i h) (q i h).le
  have go (i : ℕ) (h : i<3) (a : z (i+1) ≤ z i) : z (i+2) ≤ z (i+1) := by
    refine downturn a (logc i h) (zp _ (by omega)) (zp _ (by omega)) ?_
    intro he
    have e := (div_eq_zero_iff.mp he).resolve_right (q (i+1) (by omega)).ne'
    exact div_eq_zero_iff.mpr (Or.inl (gap _ (by omega) e))
  have z0 : t ≤ z 0 := (le_div_iff₀ (q 0 (by decide))).mpr big
  have high (i : ℕ) (h : i<5) (g : t ≤ z i) : t*Q i ≤ P i :=
    (le_div_iff₀ (q i h)).mp g
  have low (i : ℕ) (h : i<5) (g : z i ≤ t) : P i ≤ t*Q i :=
    (div_le_iff₀ (q i h)).mp g
  norm_num [low5,all5,sum_range_succ] at bal hi
  rcases le_total (z 1) t with a|a
  · have b := go 0 (by decide) (a.trans z0)
    have c := go 1 (by decide) b
    have d := go 2 (by decide) c
    linarith only [hi,bal,big,low 2 (by decide) (b.trans a),
      low 3 (by decide) (c.trans (b.trans a)),low 4 (by decide) (d.trans (c.trans (b.trans a)))]
  have h1 := high 1 (by decide) a
  rcases le_total (z 2) t with b|b
  · have c := go 1 (by decide) (b.trans a)
    have d := go 2 (by decide) c
    linarith only [hi,bal,big,h1,low 3 (by decide) (c.trans b),low 4 (by decide) (d.trans (c.trans b))]
  have h2 := high 2 (by decide) b
  rcases le_total (z 3) t with c|c
  · have d := go 2 (by decide) (c.trans b)
    linarith only [hi,bal,big,h1,h2,low 4 (by decide) (d.trans c)]
  linarith only [hi,big,h1,h2,high 3 (by decide) c]

def scale := 1000000
def caps : List ℕ := [0,500350,500350,500350,500350,525230,544450,560073,573299,584868,
  595269,604839,613827,622425,630794,639073,647395,655893,664711,674013,683996,
  694902,707031,720740,736374,753907,785014,846180,990327]
def odds : List ℕ := [0,0,0,0,9500986,7179519,5755732,4772588,4044131,3478175,3023138,
  2647543,2331007,2059654,1823702,1615991,1431166,1265098,1114534,976836,849788,
  731420,619821,512855,407621,436156,515590,794947]
def lim (a : ℕ) := caps[a]?.getD 0
def cap (a : ℕ) : ℝ := (lim a:ℝ)/1000000
def outer (a : ℕ) := max 4 (28-a)
def test (a j : ℕ) := Nat.choose a (4-j) * Nat.choose (outer a) j *
  (odds[a]?.getD 0)^(4-j) * scale^j
def refLaw (a j : ℕ) : ℝ := test a j
def topC (a j : ℕ) := (j+2)*(outer a-j)*(4-j)*(a-(2-j))
def botC (a j : ℕ) := (j+1)*(outer a-j-1)*(3-j)*(a-(2-j)-1)

def Checks (a : ℕ) : Prop :=
  let Q := test a
  let tot := Q 0 + Q 1 + Q 2 + Q 3 + Q 4
  (∀ j : Fin 5, 0 < Q j) ∧
  (∀ j : Fin 3, 0 < topC a j ∧ topC a j*(Q j*Q (j.val+2)) = botC a j*Q (j.val+1)^2) ∧
  4*lim a*tot < scale*(4*Q 0+3*Q 1+2*Q 2+Q 3) ∧
  scale*Q 0+500350*tot ≤ lim (a+1)*tot

instance (a : ℕ) : Decidable (Checks a) := by unfold Checks; dsimp only;infer_instance
lemma table : ∀ i : Fin 28, 4 ≤ i.val → Checks i := by decide +kernel
lemma under : ∀ i : Fin 29, lim i < 1000000 := by decide +kernel
lemma first : ∀ i : Fin 4, lim (i.val+1)=500350 := by decide +kernel

lemma read_table {a : ℕ} (ha : 4 ≤ a) (ua : a<28) :
    (∀ j<5, 0 < refLaw a j) ∧
    (∀ j<3, 0 < (topC a j:ℝ) ∧ (topC a j:ℝ)*(refLaw a j*refLaw a (j+2)) =
      (botC a j:ℝ)*refLaw a (j+1)^2) ∧
    4*cap a*all5 (refLaw a) < low5 (refLaw a) ∧
    refLaw a 0 + 50035/100000*all5 (refLaw a) ≤ cap (a+1)*all5 (refLaw a) := by
  obtain ⟨p,q,g,m⟩ := table ⟨a,ua⟩ ha
  refine ⟨fun j hj => Nat.cast_pos.mpr (p ⟨j,hj⟩),?_,?_,?_⟩
  · intro j hj
    obtain ⟨u,v⟩ := q ⟨j,hj⟩
    exact ⟨Nat.cast_pos.mpr u,by unfold refLaw;exact_mod_cast v⟩
  · have h := (Nat.cast_lt (α:=ℝ)).mpr g
    unfold scale at h
    push_cast at h
    norm_num [cap,low5,all5,sum_range_succ,refLaw]
    linarith only [h]
  · have h := (Nat.cast_le (α:=ℝ)).mpr m
    unfold scale at h
    push_cast at h
    norm_num [cap,all5,sum_range_succ,refLaw]
    linarith only [h]

lemma divide {x y z u v w a b : ℝ}
    (pu : 0<u) (pv : 0<v) (pw : 0 < w) (pa : 0 < a)
    (eq : a*(u*w)=b*v^2) (le : a*(x*z) ≤ b*y^2) :
    x/u * (z/w) ≤ (y/v)^2 := by
  field_simp
  apply le_of_mul_le_mul_left _ pa
  linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg v),congrArg (fun t : ℝ => t*y^2) eq]

variable {m : ℕ} {w : Vector m} {A : Finset (Fin m)}
def law (w : Vector m) (A : Finset (Fin m)) (j : ℕ) :=
  es w A (4-j) * es w (univ \ A) j

lemma law_nn (p : ∀ i, 0 < w i) (A : Finset (Fin m)) (j : ℕ) :
    0 ≤ law w A j := mul_nonneg (es_nn p _ _) (es_nn p _ _)
lemma nohole (p : ∀ i, 0 < w i) (ha : 4 ≤ A.card) (j : ℕ) (hj : j<4)
    (z : law w A j=0) : law w A (j+1)=0 := by
  have pos : 0 < es w A (4-j) := es_pos p (by omega)
  have b : (univ \ A).card < j := by
    by_contra! q
    exact (mul_pos pos (es_pos p q)).ne' z
  rw [law,es_zero w (by omega : (univ \ A).card < j+1),mul_zero]

lemma law_log (p : ∀ i, 0 < w i) (hm : m≤28) (ha : 4 ≤ A.card)
    (j : ℕ) (hj : j<3) :
    (topC A.card j:ℝ)*(law w A j*law w A (j+2)) ≤
      (botC A.card j:ℝ)*law w A (j+1)^2 := by
  let b := outer A.card
  have b4 : 4 ≤ b := le_max_left _ _
  have br : (univ \ A).card ≤ b := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact le_trans (by omega : m-A.card ≤ 28-A.card) (le_max_right _ _)
  have left := padded p (2-j) A.card A le_rfl (by omega)
  have right := padded p j b (univ \ A) br (by omega)
  have l0 := es_nn p A (2-j)
  have l2 := es_nn p A (2-j+2)
  have h : 0 ≤ (A.card:ℝ)-↑(2-j) := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
  have g : 0 ≤ (b:ℝ)-j-1 := by
    have h : (j:ℝ)+1 ≤ b := by exact_mod_cast (show j+1≤b by omega)
    linarith
  have v := mul_le_mul right left (by positivity) (by positivity)
  rw [show 2-j+2=4-j by omega,show 2-j+1=4-(j+1) by omega] at v
  unfold topC botC law
  rw [show 4-(j+2)=2-j by omega,show 4-j=2-j+2 by omega]
  change (((j+2)*(b-j)*(2-j+2)*(A.card-(2-j)):ℕ):ℝ) * _ ≤
    (((j+1)*(b-j-1)*(3-j)*(A.card-(2-j)-1):ℕ):ℝ)*_
  rw [show 3-j=2-j+1 by omega]
  push_cast [show j≤b by omega,show 1≤b-j by omega,show 2-j ≤ A.card by omega,
    show 1≤A.card-(2-j) by omega]
  rw [show 2-j+2=4-j by omega]
  rw [show 4-(j+1)=3-j by omega] at v
  linarith only [v]

lemma price (p : ∀ i, 0 < w i) (hm : m≤28) (ha : 4 ≤ A.card) (ua : A.card < 28)
    (le : low5 (law w A) ≤ 4*cap A.card*all5 (law w A)) :
    law w A 0 + 50035/100000*all5 (law w A) ≤ cap (A.card+1)*all5 (law w A) := by
  obtain ⟨q,r,g,h⟩ := read_table ha ua
  let Q := refLaw A.card
  let P := law w A
  have qp : 0 < all5 Q := sum_pos (fun i hi => q i (mem_range.mp hi)) (by simp)
  have pp : 0 < all5 P := by
    apply sum_pos' (fun i _ => law_nn p A i)
    refine ⟨0,by simp,?_⟩
    exact mul_pos (es_pos p ha) (es_pos p (Nat.zero_le _))
  let t := all5 P / all5 Q
  have a : all5 P=t*all5 Q := (div_mul_cancel₀ _ qp.ne').symm
  have tp : 0 < t := div_pos pp qp
  have hi : low5 P < t*low5 Q := by
    refine lt_of_le_of_lt le ?_
    change 4*cap A.card*all5 P < _
    rw [a]
    linarith only [mul_lt_mul_of_pos_left g tp]
  have z := compare5 P Q (fun j _ => law_nn p A j) q (nohole p ha)
    (fun i b => divide (q i (by omega)) (q (i+1) (by omega)) (q (i+2) (by omega))
      (r i b).1 (r i b).2 (law_log p hm ha i b)) t a hi
  change P 0 + 50035/100000*all5 P ≤ cap (A.card+1)*all5 P
  change Q 0+50035/100000*all5 Q ≤ cap (A.card+1)*all5 Q at h
  rw [a]
  linarith only [z,mul_le_mul_of_nonneg_left h tp.le]
end
end SeatMeasure
open Finset
namespace SeatMeasure
noncomputable section
set_option maxHeartbeats 1300000
variable {m : ℕ} {w : Vector m} {A : Finset (Fin m)}

lemma parts (w : Vector m) (A : Finset (Fin m)) (j : ℕ) (hj : j<5) :
    law w A j = ∑ S ∈ family m, if (S \ A).card=j then wt w S else 0 := by
  unfold law es
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product',← sum_filter]
  refine sum_bij' (fun sts _ => sts.1 ∪ sts.2) (fun S _ => (S ∩ A,S \ A)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,T⟩ h
    obtain ⟨u,v⟩ := mem_product.mp h
    obtain ⟨a,b⟩ := mem_powersetCard.mp u
    obtain ⟨c,d⟩ := mem_powersetCard.mp v
    have dj : Disjoint S T := disjoint_left.mpr (fun i l r => (Finset.mem_sdiff.mp (c r)).2 (a l))
    have eq : (S ∪ T) \ A = T := by
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_union]
      have e : i ∈ T → i ∉ A := fun r => (Finset.mem_sdiff.mp (c r)).2
      have f : i ∈ S → i ∈ A := fun l => a l
      tauto
    exact mem_filter.mpr ⟨mem.mpr (by rw [card_union_of_disjoint dj,b,d];omega),(congrArg Finset.card eq).trans d⟩
  · intro S h
    obtain ⟨a,b⟩ := mem_filter.mp h
    have hc := card_inter_add_card_sdiff S A
    rw [mem.mp a,b] at hc
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,by change (S ∩ A).card=4-j;omega⟩,
      mem_powersetCard.mpr ⟨fun i hi => Finset.mem_sdiff.mpr ⟨mem_univ _,(Finset.mem_sdiff.mp hi).2⟩,b⟩⟩
  · rintro ⟨S,T⟩ h
    obtain ⟨u,v⟩ := mem_product.mp h
    have a := (mem_powersetCard.mp u).1
    have c := (mem_powersetCard.mp v).1
    apply Prod.ext <;> ext i <;> simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union] <;>
      have e : i ∈ T → i ∉ A := fun r => (Finset.mem_sdiff.mp (c r)).2
    all_goals
      have f : i ∈ S → i ∈ A := fun l => a l
      tauto
  · intro S _
    exact (union_comm _ _).trans (sdiff_union_inter _ _)
  rintro ⟨S,T⟩ h
  obtain ⟨u,v⟩ := mem_product.mp h
  have a := (mem_powersetCard.mp u).1
  have c := (mem_powersetCard.mp v).1
  have dj : Disjoint S T := disjoint_left.mpr (fun i l r => (Finset.mem_sdiff.mp (c r)).2 (a l))
  exact (prod_union dj).symm

lemma sum_law (w : Vector m) (A : Finset (Fin m)) : all5 (law w A)=total w := by
  unfold all5 total
  rw [sum_congr rfl (fun j hj => parts w A j (mem_range.mp hj)),sum_comm]
  apply sum_congr rfl
  intro S hS
  have a : (S \ A).card<5 := by
    have b := card_le_card (show S \ A ⊆ S from sdiff_subset)
    rw [mem.mp hS] at b
    omega
  simp [a]

lemma mean_law (w : Vector m) (A : Finset (Fin m)) :
    low5 (law w A) = ∑ i ∈ A, inc w i := by
  unfold low5 inc
  rw [sum_congr rfl (fun (j : ℕ) hj => congrArg (fun r : ℝ => (4-(j:ℝ))*r)
    (parts w A j (mem_range.mp hj)))]
  simp_rw [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  have a := card_inter_add_card_sdiff S A
  rw [mem.mp hS] at a
  have z : (S \ A).card<5 := by omega
  have b : A.filter (fun i => i ∈ S)=S ∩ A := by ext;simp [and_comm]
  have e : (4:ℝ)-↑(S \ A).card=↑(S ∩ A).card := by
    have q := congrArg (fun t : ℕ => (t:ℝ)) a
    push_cast at q
    linarith
  conv_rhs => rw [← sum_filter,b,sum_const,nsmul_eq_mul]
  simp [z,e]

lemma end_law (w : Vector m) (A : Finset (Fin m)) :
    law w A 0=∑ S ∈ family m, if S ⊆ A then wt w S else 0 := by
  rw [parts w A 0 (by decide)]
  simp [sdiff_eq_empty_iff_subset]

lemma next_cut (p : ∀ i, 0 < w i) (hm : m≤28) (ha : A.card < m)
    (le : (∑ i ∈ A, inc w i) ≤ 4*cap A.card*total w) :
    (∑ S ∈ family m, if S ⊆ A then wt w S else 0) + 50035/100000*total w ≤
      cap (A.card+1)*total w := by
  rw [← end_law]
  by_cases q : A.card < 4
  · have z : law w A 0 = 0 := by rw [law,es_zero w (by simpa using q : A.card < 4-0),zero_mul]
    have h : lim (A.card+1)=500350 := first ⟨A.card,q⟩
    rw [z,cap,h]
    norm_num
  have l := price p hm (not_lt.mp q) (ha.trans_le hm)
  rw [mean_law,sum_law] at l
  exact l le
end
end SeatMeasure
open Finset
namespace SeatMeasure
noncomputable section
set_option maxHeartbeats 1200000

variable {m : ℕ} {w : Vector m}
def bottom (R : Equiv.Perm (Fin m)) (j : ℕ) := univ.filter fun i => m ≤ (R i).val + j
lemma in_bottom (R : Equiv.Perm (Fin m)) (i : Fin m) (j : ℕ) :
    i ∈ bottom R j ↔ m ≤ (R i).val + j := by simp [bottom]
lemma count (R : Equiv.Perm (Fin m)) (j : ℕ) (hj : j ≤ m) : (bottom R j).card=j := by
  let f : Fin m → ℕ := fun i => (R i).val
  have inj : Function.Injective f := fun i k h => R.injective (Fin.ext h)
  have eq : (bottom R j).image f=Ico (m-j) m := by
    ext b
    rw [mem_image,mem_Ico]
    constructor
    · rintro ⟨i,a,rfl⟩
      rw [in_bottom] at a
      exact ⟨by unfold f;omega,(R i).isLt⟩
    rintro ⟨a,bm⟩
    refine ⟨R.symm ⟨b,bm⟩,?_,?_⟩
    · rw [in_bottom,R.apply_symm_apply]
      dsimp
      omega
    simp [f]
  rw [← card_image_of_injective _ inj,eq,Nat.card_Ico]
  omega

def credit (w : Vector m) (g : Rival m) (R : Equiv.Perm (Fin m)) :=
  ∑ S ∈ family m, if ∀ b ∈ S, R (g S) < R b then wt w S else 0

lemma loss (p : ∀ i, 0 < w i) (g : Rival m) (R : Equiv.Perm (Fin m)) (j : ℕ) :
    credit w g R + (∑ i ∈ bottom R (j+1), resp g w i) ≤
      total w + ∑ S ∈ family m, if S ⊆ bottom R j then wt w S else 0 := by
  unfold credit resp total
  rw [sum_comm (s:=bottom R (j+1)),← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro S _
  have u := nn (fun i => (p i).le) S
  have v : ∀ b ∈ S, R (g S) < R b → g S ∈ bottom R (j+1) → b ∈ bottom R j := by
    intro b _ hb
    rw [in_bottom,in_bottom]
    omega
  rw [sum_ite_eq]
  split_ifs with a b d <;> try linarith only [u]
  exact (d (fun i hi => v i hi (a i hi) b)).elim

lemma each (p : ∀ i, 0 < w i) (g : Rival m) (hm : 4 ≤ m) (um : m≤28)
    (lottery : ∀ A : Finset (Fin m), (∑ i ∈ A, inc w i) ≤
      4*(∑ i ∈ A, resp g w i)+total w/10000) (R : Equiv.Perm (Fin m)) :
    10000*credit w g R < 4997*total w := by
  by_contra! large
  have z := total_pos p hm
  have claim (j : ℕ) (hj : j ≤ m) :
      (∑ i ∈ bottom R j, inc w i) ≤ 4*cap j*total w := by
    induction j with
    | zero =>
      have h : bottom R 0=∅ := card_eq_zero.mp (count R 0 (by omega))
      rw [h,sum_empty]
      exact mul_nonneg (mul_nonneg (by norm_num) (by unfold cap; positivity)) z.le
    | succ j ih =>
      have a := count R j (by omega)
      have b := next_cut (A:=bottom R j) p um (by omega) (by rw [a];exact ih (by omega))
      rw [a] at b
      linarith only [large,z,b,loss p g R j,lottery (bottom R (j+1))]
  have last := claim m le_rfl
  have all : bottom R m=univ := by ext i; simp [in_bottom]
  have s : (∑ i, inc w i)=4*total w := by
    unfold inc total
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [← sum_filter,show univ.filter (fun i => i ∈ S)=S by ext; simp,sum_const,nsmul_eq_mul,
      mem.mp hS]
    norm_num
  rw [all,s] at last
  have a : cap m < 1 := by
    have c : lim m < 1000000 := under ⟨m,by omega⟩
    unfold cap
    have b := (Nat.cast_lt (α:=ℝ)).mpr c
    push_cast at b
    linarith
  linarith only [last,mul_lt_mul_of_pos_right a z]
end
end SeatMeasure

open SeatMeasure
set_option maxHeartbeats 1400000

theorem condorcet_four_opposition_lt_4997_of_le_twenty_eight
    (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)) (hn : 0 < n) (hm : m≤28) :
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧ is_condorcet_winning_set P S ∧
      ∀ a ∉ S, 10000*(Finset.univ.filter fun v => ∀ b ∈ S, P v a < P v b).card < 4997*n := by
  classical
  suffices bound : ∃ S : Finset (Fin m), S.card ≤ 4 ∧
      ∀ a ∉ S, 10000*(Finset.univ.filter fun v => ∀ b ∈ S, P v a < P v b).card < 4997*n by
    obtain ⟨S,hS,a⟩ := bound
    exact ⟨S,hS,fun i hi => by have h := a i hi;omega,a⟩
  by_cases small : m≤4
  · refine ⟨univ,by simpa using small,fun i hi => (hi (mem_univ i)).elim⟩
  by_contra! bad
  have mp : 0 < m := by omega
  have pick (S : Finset (Fin m)) : ∃ a, S ∈ SeatMeasure.family m →
      a ∉ S ∧ 4997*n ≤ 10000*(univ.filter fun v => ∀ b ∈ S, P v a < P v b).card := by
    by_cases hS : S ∈ SeatMeasure.family m
    · have b := bad S (SeatMeasure.mem.mp hS).le
      obtain ⟨a,e,t⟩ := b
      exact ⟨a,fun _ => ⟨e,t⟩⟩
    exact ⟨⟨0,mp⟩,fun a => (hS a).elim⟩
  choose g hg using pick
  have four : 4 ≤ m := by omega
  obtain ⟨w,p,r⟩ := condorcet_rank_product_lottery m four g (fun S h => (hg S h).1)
  have a : ∑ v, 10000*SeatMeasure.credit w g (P v) < ∑ _v : Fin n, 4997*SeatMeasure.total w := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact sum_lt_sum_of_nonempty univ_nonempty (fun v _ => SeatMeasure.each p g four hm r (P v))
  apply a.not_ge
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_comm (n:ℝ) 4997,SeatMeasure.total,← mul_sum,mul_sum]
  unfold SeatMeasure.credit
  conv_rhs => rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro S hS
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  have b := (hg S hS).2
  apply mul_le_mul_of_nonneg_right _ (SeatMeasure.nn (fun i => (p i).le) S)
  exact_mod_cast b
