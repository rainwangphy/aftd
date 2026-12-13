import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt

/-!
# planar_large_multiplicities_admit_positive_weights_with_near_unit_gap

Topic: elementary_number_theory   Node: 8b091bd1128a

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 of the paper gives the exact three-site maximum. This step concerns the reduction to a primitive triangle with no fixed upper limit on the number of sites.

Fix any finite index type, a natural number h, and a rational ε with 0 < ε ≤ 1/3. There is a natural threshold N with the following property. Let m be any positive natural number. Let P,Q,x be integer arrays on the index type with both |Pᵢ|, |Qᵢ| at most m and all xᵢ strictly greater than N. Assume ∑xᵢ ≥ m² and both |∑Pᵢxᵢ| and |∑Qᵢxᵢ| are at most hm. Assume the only integer vector y satisfying both ∑Pᵢyᵢ=0 and ∑Qᵢyᵢ=0 and satisfying 0 ≤ yᵢ < xᵢ at every index is zero. Then some strictly positive rational weights wᵢ have the property that every integer vector y with ∑Pᵢyᵢ = ∑Qᵢyᵢ = 0 and ∑wᵢyᵢ > 0 has ∑wᵢyᵢ > (1−ε)∑wᵢxᵢ.
-/

open scoped BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

namespace BoxThin
variable {ι : Type*} [Fintype ι]
private def steps : ℕ → ℕ → ℕ
  | 0,K => K
  | n+1,K => steps n (4*K*K)

private theorem room (n K : ℕ) (kp : 0<K) : K ≤ steps n K := by
  induction n generalizing K with
  | zero => exact le_rfl
  | succ n ih =>
    rw [steps]
    exact le_trans (by nlinarith : K ≤ 4*K*K) (ih _ (by positivity))

private def Close (x y : ι → ℤ) (K : ℕ) : Prop :=
  ∃ t : ℚ, |t|≤1/2 ∧ ∀ i, |(y i:ℚ)-t*x i| ≤ K

private theorem close_bound {x y : ι → ℤ} {K : ℕ} (p : ∀ i, (4:ℤ)*K<x i)
    (h : Close x y K) (i : ι) : |y i|<x i := by
  obtain ⟨t,ht,e⟩:=h
  have hi : (4:ℚ)*K<x i:=by exact_mod_cast p i
  have hx : 0≤(x i:ℚ):=by linarith
  have b:=abs_add_le ((y i:ℚ)-t*x i) (t*x i)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg hx] at b
  have lt : |(y i:ℚ)|<x i:=by linarith [e i,mul_le_mul_of_nonneg_right ht hx]
  exact_mod_cast lt

private theorem close_grow {x y : ι → ℤ} {K : ℕ} (kp : 0<K)
    (h : Close x y K) : Close x y (4*K*K) := by
  obtain ⟨t,ht,e⟩:=h
  exact ⟨t,ht,fun i=>(e i).trans (by exact_mod_cast (show K≤4*K*K by nlinarith))⟩

private theorem close_mix {x u v : ι → ℤ} {K : ℕ} {j : ι}
    (size : (4:ℤ)*(4*(K:ℤ)*K)<x j)
    (U : Close x u K) (V : Close x v K)
    (up : 0<u j) (vn : v j<0)
    (ub : u j≤2*(K:ℤ)) (vb : -v j≤2*(K:ℤ)) :
    Close x ((-v j) • u + (u j) • v) (4*K*K) := by
  obtain ⟨s,_,a⟩:=U
  obtain ⟨t,_,b⟩:=V
  let w : ι → ℤ := (-v j) • u + (u j) • v
  let r : ℚ := -(v j:ℚ)*s+(u j:ℚ)*t
  have close (i : ι) : |(w i:ℚ)-r*x i|≤((4*K*K:ℕ):ℚ) := by
    have lin : (w i:ℚ)-r*x i= -(v j:ℚ)*(u i-s*x i)+(u j:ℚ)*(v i-t*x i) := by
      simp only [w,r,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      push_cast;ring
    have vu : -(v j:ℚ)≤2*(K:ℚ):=by exact_mod_cast vb
    have uu : (u j:ℚ)≤2*(K:ℚ):=by exact_mod_cast ub
    have vp : 0≤ -(v j:ℚ):=by exact_mod_cast (by omega : 0≤ -v j)
    have up' : 0≤(u j:ℚ):=by exact_mod_cast up.le
    rw [lin]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg vp,abs_of_nonneg up']
    push_cast
    nlinarith only [mul_le_mul vu (a i) (abs_nonneg _) (by positivity),
      mul_le_mul uu (b i) (abs_nonneg _) (by positivity)]
  refine ⟨r,?_,close⟩
  have eq : w j = 0:=by simp [w,mul_comm]
  have large : (4:ℚ)*(4*K*K)<x j:=by exact_mod_cast size
  have xp : 0<(x j:ℚ):=by linarith [show 0≤(4:ℚ)*K*K by positivity]
  have d:=close j
  rw [eq,Int.cast_zero,zero_sub,abs_neg,abs_mul,abs_of_pos xp] at d
  push_cast at d
  apply le_of_mul_le_mul_right _ xp
  linarith

private theorem small_at_least {x u : ι → ℤ} {K : ℕ} {j i : ι}
    (hj : 0<x j) (le : x j≤x i) (U : Close x u K) (s : u i≤0) :
    u j≤2*(K:ℤ) := by
  obtain ⟨t,_,e⟩:=U
  have pos : 0≤(x j:ℚ):=by exact_mod_cast hj.le
  have ip : (u i:ℚ)≤0:=by exact_mod_cast s
  have v : t*x j≤(K:ℚ) := by
    rcases le_total 0 t with h|h
    · have b:=mul_le_mul_of_nonneg_left (show (x j:ℚ)≤x i by exact_mod_cast le) h
      linarith [(abs_le.mp (e i)).1]
    · exact (mul_nonpos_of_nonpos_of_nonneg h pos).trans (by positivity)
  have z : (u j:ℚ)≤2*K:= by linarith [(abs_le.mp (e j)).2]
  exact_mod_cast z

private def cost (a : ι → ℚ) (y : ι → ℤ) := ∑ i, a i * y i
private theorem cost_mix (a : ι → ℚ) (u v : ι → ℤ) (j : ι) :
    cost a ((-v j) • u + (u j) • v) = -(v j:ℚ)*cost a u+(u j:ℚ)*cost a v := by
  simp only [cost,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  push_cast; ring

private theorem raise_price (j : ι) (G : Finset (ι → ℤ)) (a : ι → ℚ)
    (ap : ∀ i,1≤a i)
    (ok : ∀ u∈G,0≤u j → cost a u≤0)
    (mix : ∀ u∈G,∀ v∈G,0<u j → 0<cost a v → cost a ((-v j) • u + (u j) • v)≤0) :
    ∃ b : ι → ℚ,(∀ i,1≤b i) ∧ (∀ i,i≠j → b i=a i) ∧ ∀ y∈G,cost b y≤0 := by
  classical
  let T:=G.filter (fun v=>0<cost a v)
  have neg (v : ι → ℤ) (hv : v∈T) : (v j:ℚ)<0 := by
    obtain ⟨mem,bad⟩:=Finset.mem_filter.mp hv
    have n : v j<0:=lt_of_not_ge (fun nn=>(ok v mem nn).not_gt bad)
    exact_mod_cast n
  by_cases h : T.Nonempty
  · let f (v : ι → ℤ) := cost a v / -(v j:ℚ)
    obtain ⟨v,hv,best⟩:=T.exists_max_image f h
    obtain ⟨mem,bad⟩:=Finset.mem_filter.mp hv
    have vp : 0< -(v j:ℚ):=neg_pos.mpr (neg v hv)
    have fp : 0<f v:=div_pos bad vp
    let b:=fun i=>a i + (if i=j then f v else 0)
    have ev (y : ι → ℤ) : cost b y=cost a y+f v*y j:=by
      simp [cost,b,add_mul,Finset.sum_add_distrib,ite_mul]
    refine ⟨b,fun i=>(ap i).trans (le_add_of_nonneg_right (by split <;> linarith)),
      fun i hi=>by simp [b,hi],?_⟩
    intro y hy
    rw [ev]
    by_cases pos : 0<cost a y
    · have hh : y∈T:=Finset.mem_filter.mpr ⟨hy,pos⟩
      have q:=(div_le_iff₀ (neg_pos.mpr (neg y hh))).mp (best y hh)
      linarith
    rcases lt_or_ge 0 (y j) with p|p
    · have z:=mix y hy v mem p bad
      rw [cost_mix] at z
      have eq : f v * (-(v j:ℚ))=cost a v:=div_mul_cancel₀ _ vp.ne'
      apply le_of_mul_le_mul_right _ vp
      rw [zero_mul]
      linear_combination z + (y j:ℚ)*eq
    · exact add_nonpos (not_lt.mp pos) (mul_nonpos_of_nonneg_of_nonpos fp.le (by exact_mod_cast p))
  · exact ⟨a,ap,fun _ _=>rfl,fun y hy=>le_of_not_gt fun p=>h ⟨y,Finset.mem_filter.mpr ⟨hy,p⟩⟩⟩

private def raised [DecidableEq ι] (S : Finset ι) (x : ι → ℤ) (a : ι → ℚ) (i : ι) :=
  if i∈S then (1+∑ k,(x k:ℚ))*a i else 1

private theorem raised_le [DecidableEq ι] (S : Finset ι) (x u : ι → ℤ) (a : ι → ℚ)
    (xp : ∀ i,0<x i) (outside : ∀ i,i∉S → a i=1) (nn : ∀ i,i∉S → 0≤u i)
    (raw : cost a u≤0) : cost (raised S x a) u≤0 := by
  let F : ℚ:=1+∑ k,(x k:ℚ)
  have fp : 1≤F:=le_add_of_nonneg_right (Finset.sum_nonneg (fun k _=> by exact_mod_cast (xp k).le))
  refine le_trans (b:=F*cost a u) ?_ (mul_nonpos_of_nonneg_of_nonpos (by linarith) raw)
  unfold cost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i∈S
  · simp [raised,h,F,mul_assoc]
  · rw [outside i h]
    simp only [raised,if_neg h,one_mul]
    exact le_mul_of_one_le_left (by exact_mod_cast nn i h) fp

private theorem raised_bad [DecidableEq ι] (S : Finset ι) (x v : ι → ℤ) (a : ι → ℚ)
    (xp : ∀ i,0<x i) (ap : ∀ i,1≤a i) (bounded : ∀ i,|v i|<x i)
    (ne : S.Nonempty) (bad : 0<cost (raised S x a) v) :
    ∃ i∈S,0≤v i := by
  by_contra! n
  obtain ⟨k,km⟩:=ne
  let F : ℚ:=1+∑ i,(x i:ℚ)
  have fp : 1≤F:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=> by exact_mod_cast (xp i).le))
  have low (i : ι) (hi : i∈S) : raised S x a i*v i≤ -F := by
    have va : (v i:ℚ)≤ -1:=by exact_mod_cast (show v i≤ -1 by have:=n i hi;omega)
    have ai : F≤raised S x a i:=by
      rw [raised,if_pos hi]
      exact le_mul_of_one_le_right (by linarith : 0≤F) (ap i)
    nlinarith only [ai,fp,mul_le_mul_of_nonneg_left va (by linarith : 0≤raised S x a i)]
  have le : cost (raised S x a) v ≤ ∑ i, ((x i:ℚ) - if i=k then F else 0) := by
    apply Finset.sum_le_sum
    intro i _
    have pos : (0:ℚ)<x i:=by exact_mod_cast xp i
    by_cases eq : i=k
    · subst i; rw [if_pos rfl];linarith [low k km]
    rw [if_neg eq,sub_zero]
    by_cases is : i∈S
    · linarith [low i is]
    · simp only [raised,if_neg is,one_mul]
      exact_mod_cast (le_abs_self _).trans (bounded i).le
  rw [Finset.sum_sub_distrib] at le
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at le
  dsimp [F] at le
  linarith

private theorem find_weights (A : AddSubgroup (ι → ℤ)) (x : ι → ℤ)
    (avoid : ∀ y∈A,(∀ i,0≤y i ∧ y i<x i) → y=0)
    (S : Finset ι) (K : ℕ) (kp : 0<K)
    (large : ∀ i,(4:ℤ)*steps S.card K<x i) :
    ∃ a : ι → ℚ,(∀ i,1≤a i) ∧ (∀ i,i∉S → a i=1) ∧
      ∀ y∈A,Close x y K → (∀ i,i∉S → 0≤y i) → cost a y≤0 := by
  classical
  induction S using Finset.strongInductionOn generalizing K with
  | _ S ih =>
    have p (i : ι) : 4*(K:ℤ)<x i:=by
      have sz : (K:ℤ)≤ steps S.card K:=by exact_mod_cast room S.card K kp
      have:=large i;omega
    have xp (i : ι) : 0<x i:=by have:=p i;omega
    by_cases ne : S.Nonempty
    · obtain ⟨j,hj,least⟩:=S.exists_min_image x ne
      let T:=S.erase j
      have card : S.card=T.card+1:=(Finset.card_erase_add_one hj).symm
      rw [card] at large
      simp only [steps] at large
      obtain ⟨a,ap,ao,raw⟩:=ih T (Finset.erase_ssubset hj) (4*K*K) (by positivity) large
      let G := (Finset.Icc (-x) x).filter (fun u=>u∈A ∧ Close x u K ∧ ∀ i,i∉S → 0≤u i)
      have mem (u : ι → ℤ) : u∈G ↔ u∈A ∧ Close x u K ∧ ∀ i,i∉S → 0≤u i := by
        simp only [G,Finset.mem_filter,Finset.mem_Icc]
        refine ⟨fun e=>e.2,fun h=>⟨⟨?_,?_⟩,h⟩⟩
        · intro i;exact (abs_lt.mp (close_bound p h.2.1 i)).1.le
        · intro i;exact (abs_lt.mp (close_bound p h.2.1 i)).2.le
      let r:=raised T x a
      have rp (i : ι) : 1≤r i := by
        dsimp [r,raised];split
        · exact one_le_mul_of_one_le_of_one_le
            (le_add_of_nonneg_right (Finset.sum_nonneg (fun k _=> by exact_mod_cast (xp k).le))) (ap i)
        · exact le_rfl
      have ok (y : ι → ℤ) (hy : y∈G) (nj : 0≤y j) : cost r y≤0 := by
        obtain ⟨ya,yc,yn⟩:=(mem y).mp hy
        have outside (i) (hi : i∉T) : 0≤y i := by
          by_cases e : i=j
          · exact e.symm ▸ nj
          · exact yn i (fun is=>hi (Finset.mem_erase.mpr ⟨e,is⟩))
        exact raised_le T x y a xp ao outside (raw _ ya (close_grow kp yc) outside)
      have mix (u : ι → ℤ) (hu : u∈G) (v : ι → ℤ) (hv : v∈G) (up : 0<u j)
          (bad : 0<cost r v) : cost r ((-v j) • u+(u j) • v)≤0 := by
        have vn : v j<0:=lt_of_not_ge (fun h=>(ok v hv h).not_gt bad)
        obtain ⟨ua,uc,un⟩:=(mem u).mp hu
        obtain ⟨va,vc,vn'⟩:=(mem v).mp hv
        obtain ⟨i,it,neg⟩ : ∃ i∈T,u i<0:=by
          by_contra! no
          have z:=avoid u ua (fun i=>⟨by
            by_cases e : i=j
            · exact e.symm ▸ up.le
            by_cases h : i∈S
            · exact no i (Finset.mem_erase.mpr ⟨e,h⟩)
            exact un i h,(abs_lt.mp (close_bound p uc i)).2⟩)
          rw [z] at up;exact lt_irrefl 0 up
        have ub:=small_at_least (xp j) (least i (Finset.mem_of_mem_erase it)) uc neg.le
        obtain ⟨k,kt,pos⟩:=raised_bad T x v a xp ap (close_bound p vc) ⟨i,it⟩ bad
        have nc : Close x (-v) K := by
          obtain ⟨t,ht,d⟩:=vc
          refine ⟨-t,by rwa [abs_neg],fun i=>?_⟩
          simp only [Pi.neg_apply,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm (t*(x i:ℚ))]
          exact d i
        have vb:=small_at_least (xp j) (least k (Finset.mem_of_mem_erase kt)) nc
          (show (-v) k≤0 by simp [pos])
        have l : (4:ℤ)*(4*(K:ℤ)*K)<x j:=by
          have d:=room T.card (4*K*K) (by positivity)
          have b : (4:ℤ)*K*K ≤ steps T.card (4*K*K):=by exact_mod_cast d
          have:=large j;omega
        have mc:=close_mix l uc vc up vn ub vb
        have ma:=A.add_mem (A.zsmul_mem ua (-v j)) (A.zsmul_mem va (u j))
        have mn (k) (h : k∉T) : 0≤((-v j) • u + (u j) • v) k:=by
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          by_cases e : k=j
          · subst k; simp [mul_comm]
          have ns : k∉S:=fun g=>h (Finset.mem_erase.mpr ⟨e,g⟩)
          exact add_nonneg (mul_nonneg (by omega) (un k ns)) (mul_nonneg up.le (vn' k ns))
        exact raised_le T x _ a xp ao mn (raw _ ma mc mn)
      obtain ⟨b,bp,bo,bc⟩:=raise_price j G r rp ok mix
      refine ⟨b,bp,fun i hi=>?_,fun y ya yc yn=>bc y ((mem y).mpr ⟨ya,yc,yn⟩)⟩
      rw [bo i (by rintro rfl;contradiction)]
      simp [r,raised,T,hi]
    · refine ⟨fun _=>1,fun _=>le_rfl,fun _ _=>rfl,?_⟩
      intro y ya yc yn
      have z:=avoid y ya (fun i=>⟨yn i (fun m=>ne ⟨i,m⟩),(abs_lt.mp (close_bound p yc i)).2⟩)
      simp [cost,z]

private theorem tube_separator (K : ℕ) (kp : 0<K) :
    ∃ N : ℕ,∀ (A : AddSubgroup (ι → ℤ)) (x : ι → ℤ),(∀ i,(N:ℤ)<x i) →
      (∀ y∈A,(∀ i,0≤y i ∧ y i<x i) → y=0) →
      ∃ a : ι → ℚ,(∀ i,0<a i) ∧ ∀ y∈A,(∃ t : ℚ,|t|≤1/2 ∧
        ∀ i, |(y i:ℚ)-t*x i|≤K) → (∑ i,a i*y i)=0 := by
  refine ⟨4*steps (Fintype.card ι) K,fun A x hx avoid=>?_⟩
  obtain ⟨a,ap,_,h⟩:=find_weights A x avoid Finset.univ K kp (by simpa using hx)
  refine ⟨a,fun i=>lt_of_lt_of_le zero_lt_one (ap i),?_⟩
  intro y hy cy
  have low:=h y hy cy (by simp)
  obtain ⟨t,ht,d⟩:=cy
  have nc : Close x (-y) K := by
    refine ⟨-t,by rwa [abs_neg],fun i=>?_⟩
    simp only [Pi.neg_apply,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm (t*(x i:ℚ))]
    exact d i
  have high:=h (-y) (A.neg_mem hy) nc (by simp)
  simp only [cost,Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib,neg_nonpos] at high
  exact le_antisymm low high

end BoxThin

open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace BoxGrid
variable {ι : Type*} [Fintype ι]
private def dot (P y : ι → ℤ) : ℤ := ∑ i,P i*y i
private def qdot (P : ι → ℤ) (d : ι → ℚ) : ℚ := ∑ i,(P i:ℚ)*d i
private def grid (x : ι → ℤ) (d : ι → ℚ) (a t : ℚ) (i : ι) : ℤ := ⌊a*d i+t*x i⌋

private theorem dot_sub (P y v : ι → ℤ) : dot P (y-v) = dot P y-dot P v := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

private theorem image (x P : ι → ℤ) (d : ι → ℚ) (a t : ℚ) (m r : ℕ)
    (pp : ∀ i, |P i|≤ m) (sx : |dot P x|≤ r) (sd : |qdot P d|≤ r)
    (ab : |a|≤1) (tb : |t|≤1) :
    |dot P (grid x d a t)|≤ ((Fintype.card ι*m+2*r:ℕ):ℤ) := by
  let e:=fun i=>(grid x d a t i:ℚ)-(a*d i+t*x i)
  have h (i : ι) : |e i|≤1 := by
    dsimp [e,grid]
    have f:=Int.floor_le (a*d i+t*x i)
    have g:=Int.lt_floor_add_one (a*d i+t*x i)
    rw [abs_le];constructor <;> linarith
  have z : (dot P (grid x d a t):ℚ) = (∑ i,(P i:ℚ)*e i)+a*qdot P d+t*(dot P x:ℚ) := by
    unfold dot qdot
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [e];ring
  have cap : |∑ i,(P i:ℚ)*e i|≤(Fintype.card ι:ℚ)*m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : ι,(m:ℚ) := by
        apply Finset.sum_le_sum;intro i _
        rw [abs_mul]
        simpa using mul_le_mul (by exact_mod_cast pp i : |(P i:ℚ)|≤ m) (h i) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have s : |(dot P x:ℚ)|≤ r:=by exact_mod_cast sx
  have k : |(dot P (grid x d a t):ℚ)|≤ ((Fintype.card ι*m+2*r:ℕ):ℚ) := by
    rw [z]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul]
    push_cast
    linarith only [cap,mul_le_mul ab sd (abs_nonneg _) zero_le_one,mul_le_mul tb s (abs_nonneg _) zero_le_one]
  exact_mod_cast k

private theorem same (x P Q : ι → ℤ) (d : ι → ℚ) (j : ι) (xp : ∀ i,2≤ x i)
    (minimal : ∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) → dot P y=0 → dot Q y=0 → y=0)
    (a t s : ℚ) (lt : s< t) (lo : 0≤ s) (hi : t≤1/2) (sep : 1≤ (t-s)*x j)
    (eq : dot P (grid x d a t)=dot P (grid x d a s))
    (eq' : dot Q (grid x d a t)=dot Q (grid x d a s)) : False := by
  let y:=grid x d a t-grid x d a s
  have bound (i : ι) : 0≤ y i ∧ y i< x i := by
    have p : (2:ℚ)≤ x i:=by exact_mod_cast xp i
    have h:=Int.floor_le (a*d i+t*x i)
    have k:=Int.lt_floor_add_one (a*d i+s*x i)
    change 0≤⌊a*d i+t*x i⌋-⌊a*d i+s*x i⌋ ∧ ⌊a*d i+t*x i⌋-⌊a*d i+s*x i⌋< x i
    constructor
    · exact sub_nonneg.mpr (Int.floor_mono (by nlinarith))
    · have le : (⌊a*d i+t*x i⌋:ℚ)-(⌊a*d i+s*x i⌋:ℚ)< x i:=by nlinarith
      exact_mod_cast le
  have e:=minimal y bound (by dsimp [y];rw [dot_sub,eq,sub_self])
    (by dsimp [y];rw [dot_sub,eq',sub_self])
  have v : ⌊a*d j+t*x j⌋-⌊a*d j+s*x j⌋=(0:ℤ):=congrFun e j
  have l:=sub_eq_zero.mp v
  have k:=Int.lt_floor_add_one (a*d j+t*x j)
  rw [l] at k
  nlinarith [Int.floor_le (a*d j+s*x j)]

private theorem collision (x P Q : ι → ℤ) (d : ι → ℚ) (j : ι) (xp : ∀ i,2≤ x i)
    (minimal : ∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) → dot P y=0 → dot Q y=0 → y=0)
    (m r B J : ℕ) (b : 0< B) (slots : 2*(J:ℤ)≤ x j)
    (many : (2*(Fintype.card ι*m+2*r)+1)^2 < B*J)
    (pp : ∀ i, |P i|≤ m) (qq : ∀ i, |Q i|≤ m)
    (px : |dot P x|≤ r) (qx : |dot Q x|≤ r)
    (pd : |qdot P d|≤ r) (qd : |qdot Q d|≤ r) :
    ∃ (y : ι → ℤ) (a t : ℚ), dot P y=0 ∧ dot Q y=0 ∧ 1≤ a*B ∧ a≤1 ∧ |t|≤1/2 ∧
      ∀ i, |(y i:ℚ)-(a*d i+t*x i)|<1 := by
  classical
  let W:=Fintype.card ι*m+2*r
  let D:=Fin B × Fin J
  let u:=fun h : D=>(h.1.val:ℚ)/B
  let v:=fun h : D=>(h.2.val:ℚ)/x j
  let y:=fun h=> grid x d (u h) (v h)
  have bp : (0:ℚ)< B:=by exact_mod_cast b
  have xj : (0:ℚ)< x j:=by exact_mod_cast (by have:=xp j;omega : 0< x j)
  have ub (h : D) : 0≤ u h ∧ u h≤1:=by
    refine ⟨div_nonneg (by positivity) bp.le,(div_le_iff₀ bp).mpr ?_⟩
    rw [one_mul];exact_mod_cast h.1.isLt.le
  have vb (h : D) : 0≤ v h ∧ v h≤1/2:=by
    refine ⟨div_nonneg (by positivity) xj.le,(div_le_iff₀ xj).mpr ?_⟩
    have le : (2:ℚ)*h.2.val≤ x j:=by exact_mod_cast (by have:=h.2.isLt;omega : 2*(h.2.val:ℤ)≤ x j)
    linarith
  let I:=Finset.Icc (-(W:ℤ)) W
  have bound (h : D) (A : ι → ℤ) (p : ∀ i,|A i|≤ m) (e : |dot A x|≤ r)
      (s : |qdot A d|≤ r) : dot A (y h)∈I := by
    apply Finset.mem_Icc.mpr
    exact abs_le.mp (image x A d (u h) (v h) m r p e s
      (by rw [abs_of_nonneg (ub h).1];exact (ub h).2)
      (by rw [abs_of_nonneg (vb h).1];linarith [(vb h).2]))
  let f : D → ↥I × ↥I:=fun h=> (⟨dot P (y h),bound h P pp px pd⟩,⟨dot Q (y h),bound h Q qq qx qd⟩)
  have size : I.card=2*W+1:=by rw [show I=Finset.Icc (-(W:ℤ)) W from rfl,Int.card_Icc];omega
  have card : Fintype.card (↥I × ↥I)< Fintype.card D:=by
    simp only [D,Fintype.card_prod,Fintype.card_coe,size,Fintype.card_fin,←pow_two]
    exact many
  have forbid (h k : D) (lt : k.2.val< h.2.val) (eq : k.1=h.1) (fe : f h=f k) : False := by
    have pp' : dot P (y h)=dot P (y k):=congrArg (fun z : ↥I × ↥I=> z.1.val) fe
    have qq' : dot Q (y h)=dot Q (y k):=congrArg (fun z : ↥I × ↥I=> z.2.val) fe
    have he : u k=u h:=by dsimp [u];rw [eq]
    change dot P (grid x d (u h) (v h))=dot P (grid x d (u k) (v k)) at pp'
    change dot Q (grid x d (u h) (v h))=dot Q (grid x d (u k) (v k)) at qq'
    rw [he] at pp' qq'
    have sep : 1≤(v h-v k)*x j:=by
      dsimp [v];rw [←sub_div,div_mul_cancel₀ _ xj.ne']
      linarith [show (k.2.val:ℚ)+1≤ h.2.val by exact_mod_cast (show k.2.val+1≤ h.2.val from lt)]
    exact same x P Q d j xp minimal (u h) (v h) (v k)
      (div_lt_div_of_pos_right (by exact_mod_cast lt) xj) (vb k).1 (vb h).2 sep pp' qq'
  obtain ⟨h,k,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt f card
  have diff : h.1≠k.1:=by
    intro e
    rcases lt_trichotomy h.2.val k.2.val with l|q|l
    · exact forbid k h l e eq.symm
    · exact ne (Prod.ext e (Fin.ext q))
    · exact forbid h k l e.symm eq
  obtain ⟨h,k,lt,fe⟩ : ∃ h k : D,k.1.val< h.1.val ∧ f h=f k:=by
    rcases lt_or_gt_of_ne diff with l|l
    · exact ⟨k,h,l,eq.symm⟩
    · exact ⟨h,k,l,eq⟩
  have pe : dot P (y h)=dot P (y k):=congrArg (fun z : ↥I × ↥I=> z.1.val) fe
  have qe : dot Q (y h)=dot Q (y k):=congrArg (fun z : ↥I × ↥I=> z.2.val) fe
  refine ⟨y h-y k,u h-u k,v h-v k,by rw [dot_sub,pe,sub_self],by rw [dot_sub,qe,sub_self],
    ?_,by linarith [(ub h).2,(ub k).1],?_,?_⟩
  · dsimp [u];rw [←sub_div,div_mul_cancel₀ _ bp.ne']
    linarith [show (k.1.val:ℚ)+1≤ h.1.val by exact_mod_cast (show k.1.val+1≤ h.1.val from lt)]
  · rw [abs_le];constructor <;> linarith [(vb h).1,(vb h).2,(vb k).1,(vb k).2]
  · intro i
    let H:=u h*d i+v h*x i
    let K:=u k*d i+v k*x i
    have ee : (u h-u k)*d i+(v h-v k)*x i=H-K:=by dsimp [H,K];ring
    rw [ee,Pi.sub_apply,Int.cast_sub]
    change |(⌊H⌋:ℚ)-(⌊K⌋:ℚ)-(H-K)|<1
    rw [abs_lt]
    constructor <;> linarith [Int.floor_le H,Int.floor_le K,Int.lt_floor_add_one H,Int.lt_floor_add_one K]

end BoxGrid

open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

namespace BoxGrid
variable {ι : Type*} [Fintype ι]

private def value (w : ι → ℚ) (y : ι → ℤ) := ∑ i, w i*y i

private theorem distance {x y : ι → ℤ} {w : ι → ℚ} {t D : ℚ} (wp : ∀ i,0< w i)
    (e : ∀ i, |(y i:ℚ)-t*x i|≤ D) :
    |value w y-t*value w x|≤ D*∑ i,w i := by
  have eq : value w y-t*value w x = ∑ i,w i*((y i:ℚ)-t*x i):=by
    simp only [value,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (by intros;ring)
  rw [eq,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_pos (wp i),mul_comm D]
  exact mul_le_mul_of_nonneg_left (e i) (wp i).le

private theorem basic_bounds {B : ℕ} {ε t D : ℚ} {w : ι → ℚ} {x y : ι → ℤ}
    (bp : 0< B) (ep : 0<ε) (el : ε≤1)
    (wp : ∀ i,0< w i) (X : 0< value w x) (large : ∀ i,(12:ℚ)*B<ε*x i)
    (lo : ε*value w x ≤ value w y) (hi : value w y ≤ (1-ε)*value w x)
    (e : ∀ i,|(y i:ℚ)-t*x i|≤ D) :
    (D≤4*B → ∀ i, 0≤ y i ∧ y i< x i) ∧
    (4*B< D → |2*(B:ℚ)/D*t|≤1) := by
  have bq : (0:ℚ)< B:=by exact_mod_cast bp
  have wt : 12*(B:ℚ)*(∑ i,w i) ≤ ε*value w x:=by
    simp only [value,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right (large i).le (wp i).le]
  have p : 0≤∑ i,w i:=Finset.sum_nonneg (fun i _=>(wp i).le)
  have abs:=abs_le.mp (distance wp e)
  constructor
  · intro h i
    have tx : (ε/2)≤ t ∧ t≤1-ε/2 := by
      have g:=mul_le_mul_of_nonneg_right h p
      constructor
      · apply le_of_mul_le_mul_right _ X; linarith
      · apply le_of_mul_le_mul_right _ X; linarith
    have xi : 0<(x i:ℚ):=pos_of_mul_pos_right (by linarith [large i] : 0<ε*x i) ep.le
    have d:=abs_le.mp (e i)
    have z : 0≤(y i:ℚ) ∧ (y i:ℚ)< x i := by
      constructor <;> linarith [large i,mul_le_mul_of_nonneg_right tx.1 xi.le,
        mul_le_mul_of_nonneg_right tx.2 xi.le]
    exact_mod_cast z
  · intro h
    have dp : 0< D:=by linarith
    have wle : 12*(B:ℚ)*(∑ i,w i)≤ value w x:=wt.trans (mul_le_of_le_one_left X.le el)
    have z :=mul_le_mul_of_nonneg_left wle dp.le
    have dx:=mul_lt_mul_of_pos_right h X
    rw [div_mul_eq_mul_div,abs_div,abs_of_pos dp,div_le_iff₀ dp,one_mul,abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ X
      linarith only [z,mul_le_mul_of_nonneg_left abs.2 bq.le,mul_le_mul_of_nonneg_left
        ((mul_nonneg ep.le X.le).trans lo) bq.le,mul_pos dp X]
    · apply le_of_mul_le_mul_right _ X
      have h' : value w y≤ value w x:=hi.trans (mul_le_of_le_one_left X.le (by linarith))
      linarith only [z,dx,mul_pos dp X,mul_le_mul_of_nonneg_left abs.1 bq.le,mul_le_mul_of_nonneg_left h' bq.le]

private theorem descent (x P Q : ι → ℤ) (j : ι) (xp : ∀ i,2≤ x i)
    (minimal : ∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) → dot P y=0 → dot Q y=0 → y=0)
    (m r B J : ℕ) (b : 0< B) (slots : 2*(J:ℤ)≤ x j)
    (many : (2*(Fintype.card ι*m+2*r)+1)^2 < B*J)
    (pp : ∀ i, |P i|≤ m) (qq : ∀ i, |Q i|≤ m)
    (px : |dot P x|≤ r) (qx : |dot Q x|≤ r)
    (ε : ℚ) (ep : 0<ε) (el : ε≤1) (large : ∀ i,(12:ℚ)*B<ε*x i)
    (w : ι → ℚ) (wp : ∀ i,0< w i)
    (ann : ∀ y : ι → ℤ,dot P y=0 → dot Q y=0 → ∀ t : ℚ,|t|≤1/2 →
      (∀ i,|(y i:ℚ)-t*x i|≤((2*B+1:ℕ):ℚ)) → value w y=0) :
    ∀ y : ι → ℤ,dot P y=0 → dot Q y=0 → ε*value w x ≤ value w y →
        (1-ε)*value w x < value w y := by
  classical
  haveI : Nonempty ι:=⟨j⟩
  have X : 0< value w x:=Finset.sum_pos (fun i _=> mul_pos (wp i)
    (by exact_mod_cast (by have:=xp i;omega : 0< x i))) Finset.univ_nonempty
  intro y yp yq lo
  by_contra! hi
  let Good (D : ℕ) := ∃ (v : ι → ℤ) (t : ℚ), dot P v=0 ∧ dot Q v=0 ∧ value w v=value w y ∧
    ∀ i, |(v i:ℚ)-t*x i|≤ D
  have ex : ∃ D,Good D := by
    obtain ⟨i,_,best⟩:=Finset.univ.exists_max_image (fun i=> |(y i:ℚ)|) Finset.univ_nonempty
    obtain ⟨D,hD⟩:=exists_nat_gt |(y i:ℚ)|
    refine ⟨D,y,0,yp,yq,rfl,fun k=>?_⟩
    rw [zero_mul,sub_zero];exact (best k (Finset.mem_univ _)).trans hD.le
  let D:=Nat.find ex
  obtain ⟨v,t,vp,vq,vy,e⟩:=show Good D from Nat.find_spec ex
  obtain ⟨small,big⟩:=basic_bounds b ep el wp X large (by rw [vy];exact lo : ε*value w x≤ value w v)
    (by rw [vy];exact hi) e
  rcases le_or_gt (D:ℚ) (4*B) with le|lt
  · have z:=minimal v (small le) vp vq
    have zy : value w y=0:=by rw [←vy,z];simp [value]
    exact (mul_pos ep X).not_ge (zy ▸ lo)
  have bp : (0:ℚ)< B:=by exact_mod_cast b
  have dp : (0:ℚ)< D:=by linarith
  let k:=2*(B:ℚ)/D
  let d:=fun i=> k*((v i:ℚ)-t*x i)
  have eq : k*D=2*(B:ℚ):=div_mul_cancel₀ _ dp.ne'
  have kp : 0< k:=by dsimp [k];positivity
  have id (A : ι → ℤ) (av : dot A v=0) (ax : |dot A x|≤ r) : |qdot A d|≤ r := by
    have hh : qdot A d = k*(dot A v:ℚ)-k*t*(dot A x:ℚ) := by
      unfold qdot dot;push_cast
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl;intro i _;dsimp [d];ring
    rw [hh,av,Int.cast_zero,mul_zero,zero_sub,abs_neg,abs_mul]
    simpa using mul_le_mul (show |k*t|≤1 from big lt) (show |(dot A x:ℚ)|≤ r by exact_mod_cast ax)
      (abs_nonneg _) zero_le_one
  obtain ⟨z,a,s,zp,zq,ab,al,sl,err⟩:=collision x P Q d j xp minimal m r B J b slots many pp qq
    px qx (id P vp px) (id Q vq qx)
  have ap : 0≤ a:=by by_contra! neg; linarith only [mul_neg_of_neg_of_pos neg bp,ab]
  have db (i : ι) : |a*d i|≤2*(B:ℚ):=by
    rw [abs_mul,abs_of_nonneg ap]
    apply (mul_le_of_le_one_left (abs_nonneg _) al).trans
    rw [show d i=k*_ from rfl,abs_mul,abs_of_pos kp,←eq]
    exact mul_le_mul_of_nonneg_left (e i) kp.le
  have zw : value w z=0:=by
    apply ann z zp zq s sl
    intro i
    push_cast
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp (err i),abs_le.mp (db i)]
  have smaller : Good (D-1):=by
    refine ⟨v-z,t-s,by rw [dot_sub,vp,zp,sub_zero],by rw [dot_sub,vq,zq,sub_zero],?_,?_⟩
    · have sub : value w (v-z)=value w v-value w z:=by simp [value,mul_sub,Finset.sum_sub_distrib]
      rw [sub,zw,sub_zero,vy]
    intro i
    have nn : 0≤1-a*k:=by
      have k1 : k≤1:=by apply le_of_mul_le_mul_right _ dp;linarith only [eq,lt,dp]
      linarith only [mul_le_mul_of_nonneg_right al kp.le,k1]
    have bound :=mul_le_mul_of_nonneg_left (e i) nn
    have l : (1-a*k)*D≤(D:ℚ)-2:=by
      linear_combination -a*eq+2*ab
    have id' : ((v-z) i:ℚ)-(t-s)*x i =
        (1-a*k)*((v i:ℚ)-t*x i)-((z i:ℚ)-(a*d i+s*x i)):=by
      dsimp [d];push_cast;ring
    have D1 : 1≤ D:=Nat.succ_le_of_lt (by exact_mod_cast dp)
    rw [Nat.cast_sub D1,Nat.cast_one,id']
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg nn]
    linarith only [err i,bound,l]
  have p:=Nat.find_min' ex smaller
  have nz : 0< D:=by exact_mod_cast dp
  change D≤ D-1 at p
  omega

end BoxGrid

open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace BoxGrid
variable {ι : Type*} [Fintype ι]

private theorem mult_gap (P Q : ι → ℤ) (w : ι → ℚ) (M ε : ℚ) (ep : 0<ε) (el : 3*ε≤1)
    (mp : 0< M)
    (miss : ∀ y : ι → ℤ,dot P y=0 → dot Q y=0 → ε*M ≤ value w y → (1-ε)*M < value w y)
    (y : ι → ℤ) (p : dot P y=0) (q : dot Q y=0) (pos : 0< value w y) :
    (1-ε)*M < value w y := by
  by_cases large : ε*M ≤ value w y
  · exact miss y p q large
  let k:=⌈ε*M/value w y⌉
  have lb : ε*M≤ k*value w y:=(div_le_iff₀ pos).mp (Int.le_ceil _)
  have ub : ((k:ℚ)-1)*value w y<ε*M:=(lt_div_iff₀ pos).mp (Int.ceil_lt_add_one (ε*M/value w y) |> fun h=> by dsimp [k];linarith)
  have mul (A : ι → ℤ) (e : dot A y=0) : dot A (k • y)=0:=by
    rw [show dot A (k • y)=k*dot A y from ?_,e,mul_zero]
    unfold dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (by intro i _;simp [mul_left_comm])
  have v : value w (k • y)=(k:ℚ)*value w y:=by
    unfold value
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (by intro i _;simp [mul_left_comm])
  have h:=miss _ (mul P p) (mul Q q) (by rw [v];exact lb)
  rw [v] at h
  exfalso
  linarith [mul_le_mul_of_nonneg_right el mp.le]

private def kernel (P Q : ι → ℤ) : AddSubgroup (ι → ℤ) where
  carrier:={y|dot P y=0 ∧ dot Q y=0}
  zero_mem':=by simp [dot]
  add_mem':=by
    rintro y z ⟨p,q⟩ ⟨r,s⟩
    have add (A : ι → ℤ) : dot A (y+z)=dot A y+dot A z:=by simp [dot,mul_add,Finset.sum_add_distrib]
    exact ⟨by rw [add,p,r,add_zero],by rw [add,q,s,add_zero]⟩
  neg_mem':=by
    rintro y ⟨p,q⟩
    have neg (A : ι → ℤ) : dot A (-y)= -dot A y:=by simp [dot,Finset.sum_neg_distrib]
    exact ⟨by rw [neg,p,neg_zero],by rw [neg,q,neg_zero]⟩

private theorem count_grid (n h m J : ℕ) (mp : 0< m) (big : m^2≤ n*(3*J)) (jp : 0< J) :
    (2*(n*m+2*(h*m))+1)^2 < ((3*n+1)*(2*(n+2*h)+1)^2)*J := by
  have cmp : 2*(n*m+2*(h*m))+1≤(2*(n+2*h)+1)*m:=by nlinarith
  have w:=Nat.pow_le_pow_left cmp 2
  rw [mul_pow] at w
  refine w.trans_lt ?_
  have d : m^2 < (3*n+1)*J:=by nlinarith
  nlinarith only [Nat.mul_lt_mul_of_pos_left d (show 0<(2*(n+2*h)+1)^2 by positivity)]

end BoxGrid
open scoped BigOperators
open BoxGrid
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem planar_large_multiplicities_admit_positive_weights_with_near_unit_gap
    {ι : Type*} [Fintype ι] (h : ℕ) (ε : ℚ) (ep : 0<ε) (el : 3*ε≤1) :
    ∃ N : ℕ,∀ (m : ℕ) (P Q x : ι → ℤ), 0< m →
      (∀ i,|P i|≤ m ∧ |Q i|≤ m) → (∀ i,(N:ℤ)< x i) →
      (m:ℤ)^2≤∑ i,x i → |∑ i,P i*x i|≤ (h:ℤ)*m → |∑ i,Q i*x i|≤ (h:ℤ)*m →
      (∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) →
        (∑ i,P i*y i)=0 → (∑ i,Q i*y i)=0 → y=0) →
      ∃ w : ι → ℚ,(∀ i,0< w i) ∧ ∀ y : ι → ℤ,
        (∑ i,P i*y i)=0 → (∑ i,Q i*y i)=0 →
        0 < ∑ i,w i*y i → (1-ε)*(∑ i,w i*x i)<∑ i,w i*y i := by
  classical
  let n:=Fintype.card ι
  let B:=(3*n+1)*(2*(n+2*h)+1)^2
  have b : 0< B:=by dsimp [B];positivity
  obtain ⟨C,sep⟩:=BoxThin.tube_separator (ι:=ι) (2*B+1) (by positivity)
  obtain ⟨R,hr⟩:=exists_nat_gt (12*(B:ℚ)/ε)
  refine ⟨C+R+2,?_⟩
  intro m P Q x mp box size long sx sy avoid
  have xp (i) : 2≤ x i:=by have:=size i;omega
  haveI : Nonempty ι := by
    by_contra! none
    simp at long
    have : (0:ℤ)< m:=by exact_mod_cast mp
    nlinarith
  obtain ⟨j,_,best⟩:=Finset.univ.exists_max_image x Finset.univ_nonempty
  have L : (m:ℤ)^2 ≤ (n:ℤ)*x j:=by
    apply long.trans
    simpa [n] using Finset.sum_le_sum (s:=Finset.univ) (fun i hi=> best i hi)
  let J:=(x j).toNat/2
  have slots : 2*(J:ℤ)≤ x j:=by dsimp [J];have:=xp j;omega
  have bound : x j≤3*(J:ℤ):=by dsimp [J];have:=xp j;omega
  have jp : 0< J:=by dsimp [J];have:=xp j;omega
  have many:=count_grid n h m J mp (by
    have g:=L.trans (mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg n))
    exact_mod_cast g) jp
  obtain ⟨w,wp,ann⟩:=sep (kernel P Q) x (fun i=> by have:=size i;omega)
    (fun y hy e=> avoid y e hy.1 hy.2)
  refine ⟨w,wp,?_⟩
  have X : 0< value w x:=Finset.sum_pos (fun i _=> mul_pos (wp i)
    (by exact_mod_cast (by have:=xp i;omega : 0< x i))) Finset.univ_nonempty
  have large (i) : (12:ℚ)*B<ε*x i:=by
    rw [mul_comm ε]
    apply (div_lt_iff₀ ep).mp
    exact hr.trans (by exact_mod_cast (by have:=size i;omega : (R:ℤ)< x i))
  have miss:=descent x P Q j xp avoid m (h*m) B J b slots many (fun i=>(box i).1)
    (fun i=>(box i).2) (by simpa [dot] using sx) (by simpa [dot] using sy)
    ε ep (by linarith) large w wp (fun y p q t tt e=> ann y ⟨p,q⟩ ⟨t,tt,e⟩)
  exact mult_gap P Q w _ ε ep el X miss
