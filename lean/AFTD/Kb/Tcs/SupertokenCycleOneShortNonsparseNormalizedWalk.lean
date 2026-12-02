import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.CyclicOneShortNonsparseProfile
import AFTD.Kb.Tcs.SupertokenWalkExchangeAfterMeeting
import AFTD.Kb.Tcs.SupertokenCycleEvenOffsetMeeting
import AFTD.Kb.Tcs.SupertokenCycleEvenOffsetShortWalk
import AFTD.Kb.Tcs.SupertokenCycleOddOffsetInteriorMeeting
import AFTD.Kb.Tcs.SupertokenCycleOddOffsetBoundaryRouting
import AFTD.Kb.Tcs.SupertokenCycleAllOffsetsShortWalk
import AFTD.Kb.Tcs.SupertokenCycleOddBoundaryShiftToSparseClasses
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting

/-!
# supertoken_cycle_one_short_nonsparse_normalized_walk

Topic: graphs   Node: 92f6342f87f5

Provenance: helper lemma. step towards supertoken_cycle_one_short_nonsparse_direction_walk

At capacity two and one vacancy on the odd cycle, if the exceptional label starts at 0 with clockwise direction and neither direction is sparse, the configurations can be connected by a walk of length at most km.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace OneShortProfile
variable {n k : ℕ} [NeZero n]
theorem vacancy (x : C n k 2) (vac : k+1=2*n) :
    ∃ h, ∀ v, pop univ x.val v+(if v=h then 1 else 0)=2 := by
  classical
  have total : (∑ v, pop univ x.val v)=k := by simp [TokenCycleLayers.sumPop]
  have hole : ∃ h, pop univ x.val h < 2 := by
    by_contra! none
    have z := sum_le_sum (fun v (_ : v∈(univ : Finset (Fin n))) => none v)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,total] at z; norm_num at z; omega
  obtain ⟨h,hh⟩ := hole
  let f (v : Fin n) := pop univ x.val v+(if v=h then 1 else 0)
  have major : ∀ v∈univ, f v≤2 := by
    intro v _; by_cases eq : v=h
    · subst v; simp [f]; omega
    · simpa [f,eq] using x.property v
  have sumEq : (∑ v, f v)=∑ _ : Fin n, 2 := by simp [f,sum_add_distrib,total]; omega
  exact ⟨h,fun v => (sum_eq_sum_iff_of_le major).mp sumEq v (mem_univ v)⟩

def perm (x : C n k 2) (π : Equiv.Perm (Fin k)) : C n k 2 :=
  ⟨fun i => x.val (π i),fun v => by
    apply le_trans _ (x.property v)
    apply card_le_card_of_injOn (f:=fun i => π i)
    · intro i hi; simpa using hi
    · exact π.injective.injOn⟩

theorem arc {m : ℕ} (h v : Fin (2*m+1)) (D : ℕ) (small : D<2*m+1) :
    (0<(v-h).val ∧ (v-h).val≤D) ↔ ¬ (h-v).val ≤ 2*m-D := by
  by_cases same : v=h
  · subst v; simp
  · have neq : v-h≠0 := sub_ne_zero.mpr same
    have pos : (v-h).val≠0 := fun eq => neq (Fin.ext eq)
    rw [show h-v= -(v-h) by abel,Fin.val_neg,if_neg neq]
    have := (v-h).isLt
    omega

end OneShortProfile
open OneShortProfile BoundaryIntervalShift

open Fin.CommRing in
/-- Solves the normalized nonsparse one-short displacement problem on an odd cycle at capacity two with one vacancy within km steps. -/
theorem supertoken_cycle_one_short_nonsparse_normalized_walk (m k : ℕ) (hm : 2 ≤ m) (vac : k+1=2*(2*m+1))
    (x y : {f : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => f i=v).card ≤ 2})
    (e : Fin k) (d : Fin k→Bool) (he : d e = true) (hx : x.val e = 0)
    (goal : ∀ i,
      let t : Fin (2*m+1) := ((if i=e then m-1 else m : ℕ) : Fin (2*m+1))
      y.val i=if d i then x.val i+t else x.val i-t)
    (nonsparse : ∀ b : Bool, ¬ ((∀ i j,d i=b → d j=b → x.val i=x.val j → i=j) ∧
      ∀ i j,d i=b → d j=b → y.val i=y.val j → i=j)) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk x y, p.length ≤ k*m := by
  classical
  let S := univ.filter (fun i => d i=true)
  let P := S.erase e
  let Q := univ \ S
  have sMem (i) : i∈S ↔ d i=true := by simp [S]
  have qMem (i) : i∈Q ↔ d i=false := by cases di : d i <;> simp [Q,S,di]
  have es : e∈S := (sMem e).mpr he
  have ep : e∉P := notMem_erase _ _
  have qe : e∉Q := by simp [Q,es]
  have ye : y.val e=(m:Fin (2*m+1))-1 := by
    have := goal e
    simpa [he,hx,Nat.cast_sub (by omega : 1 ≤ m)] using this
  have py (i) (pi : i∈P) : y.val i=x.val i+(m:Fin (2*m+1)) := by
    obtain ⟨ie,si⟩ := mem_erase.mp pi
    simpa [ie,(sMem i).mp si] using goal i
  have qy (i) (qi : i∈Q) : y.val i=x.val i-(m:Fin (2*m+1)) := by
    have di := (qMem i).mp qi
    have ie : i≠e := fun eq => qe (eq ▸ qi)
    simpa [di,ie] using goal i
  let M : Fin (2*m+1) := m
  have opp : -M=M+1 := oddshift m
  let t (v : Fin (2*m+1)) := v+M+1
  have tp (v) : pop P y.val (t v)=pop P x.val (v+1) := by
    rw [TokenCycleLayers.transport P x.val y.val M py]
    have a : t v-M=v+1 := by dsimp [t]; abel
    rw [a]
  have tq (v) : pop Q y.val (t v)=pop Q x.val v := by
    rw [TokenCycleLayers.transport Q x.val y.val (-M) (by intro i hi; simpa [sub_eq_add_neg] using qy i hi)]
    congr 1; dsimp [t]; rw [opp]; abel
  have xy (X : C (2*m+1) k 2) (v) :
      pop P X.val v+pop Q X.val v+(if X.val e=v then 1 else 0)=pop univ X.val v := by
    have a := erase_count S X.val e es v
    have b := splitPop univ S (subset_univ _) X.val v
    change pop (S.erase e) X.val v+pop (univ \ S) X.val v+_=_
    omega
  obtain ⟨h,holeX⟩ := vacancy x vac
  obtain ⟨u,holeY⟩ := vacancy y vac
  let g := u-M-1
  have row (v) : pop P x.val v+pop Q x.val v+(if v=0 then 1 else 0)+(if v=h then 1 else 0)=2 := by
    have z := xy x v
    simp only [hx,eq_comm (a:=(0:Fin (2*m+1))) (b:=v)] at z
    rw [z,holeX]
  have col (v) : pop P x.val (v+1)+pop Q x.val v+(if v+1= -1 then 1 else 0)+(if v=g then 1 else 0)=2 := by
    have z := xy y (t v)
    have epos : y.val e=t v ↔ v+1= -1 := by rw [ye]; dsimp [t,M]; constructor <;> intro a <;> linear_combination -a
    have gh : t v=u ↔ v=g := by dsimp [t,g]; constructor <;> intro a <;> linear_combination a
    simp only [epos,tp,tq] at z
    have b := holeY (t v)
    simp only [gh] at b
    rw [z,b]
  have lowQ : ∃ v, 2 ≤ pop Q x.val v := by
    by_contra! no
    have inj := injOfPop Q x.val (fun v => by have := no v; omega)
    apply nonsparse false
    constructor
    · intro i j di dj; exact inj i ((qMem i).mpr di) j ((qMem j).mpr dj)
    · intro i j di dj eq
      have qi := (qMem i).mpr di; have qj := (qMem j).mpr dj
      rw [qy i qi,qy j qj,sub_left_inj] at eq
      exact inj i qi j qj eq
  have lowP : ∃ v, 2≤pop P x.val v+(if v=0 then 1 else 0) ∨ 2≤pop P x.val v+(if v= -1 then 1 else 0) := by
    by_contra! no
    have si (v) : pop S x.val v≤1 := by
      have a := erase_count S x.val e es v
      have b := (no v).1
      change pop P x.val v+_= _ at a
      simp only [hx,eq_comm (a:=(0:Fin (2*m+1))) (b:=v)] at a; omega
    have ti (w) : pop S y.val w≤1 := by
      let v := w-M
      have wv : w=v+M := by dsimp [v]; abel
      have a := erase_count S y.val e es w
      change pop P y.val w+_= _ at a
      have pcount := TokenCycleLayers.transport P x.val y.val M py w
      have iffE : y.val e=w ↔ v= -1 := by rw [ye]; dsimp [v,M]; constructor <;> intro a <;> linear_combination -a
      simp only [iffE,pcount] at a
      have b := (no v).2
      change pop P x.val v+_ = pop S y.val w at a; omega
    exact nonsparse true ⟨fun i j di dj => injOfPop S x.val si i ((sMem i).mpr di) j ((sMem j).mpr dj),
      fun i j di dj => injOfPop S y.val ti i ((sMem i).mpr di) j ((sMem j).mpr dj)⟩
  obtain ⟨qTwo,dpos,drange,arcProfile⟩ := cyclic_one_short_nonsparse_profile (pop P x.val) (pop Q x.val) h g row col lowP lowQ
  obtain ⟨f,ff⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) qTwo.ge)
  obtain ⟨fq,fx⟩ := mem_filter.mp ff
  have fs : f∉S := (mem_sdiff.mp fq).2
  have fe : f≠e := fun eq => fs (eq ▸ es)
  let Y := perm y (Equiv.swap e f)
  let A := insert f S
  have ea : e∈A := mem_insert_of_mem es
  have fa : f∈A := mem_insert_self _ _
  have yy (i) : Y.val i=y.val (Equiv.swap e f i) := rfl
  have apos (i) (hi : i∈A) : Y.val i=x.val i+M := by
    rw [yy]
    by_cases ie : i=e
    · subst i; rw [Equiv.swap_apply_left,qy f fq,hx,fx]; change -1-M=0+M; rw [sub_eq_add_neg,opp]; abel
    by_cases jf : i=f
    · subst i; rw [Equiv.swap_apply_right,ye,fx]; dsimp [M]; abel
    rw [Equiv.swap_apply_of_ne_of_ne ie jf]
    exact py i (mem_erase.mpr ⟨ie,(mem_insert.mp hi).resolve_left jf⟩)
  have aneg (i) (hi : i∉A) : Y.val i=x.val i-M := by
    have si : i∉S := fun h => hi (mem_insert_of_mem h)
    have jf : i≠f := fun eq => hi (eq ▸ fa)
    have ie : i≠e := fun eq => hi (eq ▸ ea)
    rw [yy,Equiv.swap_apply_of_ne_of_ne ie jf]; exact qy i (mem_sdiff.mpr ⟨mem_univ _,si⟩)
  let D := (g-h).val
  let L := 2*m-D
  have Dlt : D<2*m+1 := (g-h).isLt
  have Tlast : (-1:Fin (2*m+1))=Fin.last (2*m) := by apply add_right_cancel (b:=(1:Fin (2*m+1))); simp
  rw [Tlast,Fin.sub_val_of_le (Fin.le_last _),Fin.val_last] at drange
  have hl : h.val<L := by dsimp only [L,D]; omega
  have bound : L+2 ≤ 2*m+1 := by dsimp only [L,D]; omega
  have prof (v) : pop A x.val v=if ((h.val:Fin (2*m+1))-v).val ≤ L then 1 else 2 := by
    have p := (arcProfile v).1
    have a := erase_count S x.val e es v
    have b := ins S x.val f fs v
    change pop P x.val v+_ = pop S x.val v at a
    change pop A x.val v=_ at b
    simp only [hx,eq_comm (a:=(0:Fin (2*m+1))) (b:=v)] at a
    simp only [fx,eq_comm (a:=(-1:Fin (2*m+1))) (b:=v)] at b
    have eqv := arc h v D Dlt
    rw [Fin.natCast_eq_mk]
    change _ = if (h-v).val ≤ L then 1 else 2
    change _ = if (h-v).val ≤ 2*m-D then 1 else 2
    change pop P x.val v+(if v=0 then 1 else 0)+(if v= -1 then 1 else 0) = 1+(if 0<(v-h).val ∧ (v-h).val≤D then 1 else 0) at p
    rw [←a,p] at b
    rw [b]
    split_ifs <;> omega
  exact supertoken_cycle_all_offsets_short_walk m k L h.val hm hl bound x Y y (by omega) A e f ea fa hx fx apos aneg
    (fun i => by rw [yy,Equiv.swap_apply_self]) prof
