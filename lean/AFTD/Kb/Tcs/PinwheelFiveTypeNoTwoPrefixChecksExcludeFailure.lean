import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixVerificationSuffices
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.PinwheelSevenCoreThresholdGap
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# pinwheel_five_type_no_two_prefix_checks_exclude_failure

Topic: algorithms   Node: 485562fbc968

Provenance: helper lemma. Route to Conjecture 8.1, arXiv:2612.00099. Finite prefix certificates and labelled family transfers in campaign IN-1471.

Five strictly increasing periods of at least three cannot reach density 869/720 while avoiding the seven-slot core and simultaneously failing every proper-subfamily and one-team fold density test.
-/

section
set_option autoImplicit false
set_option Elab.async false
namespace FiveTree2742
export SixTree2742 (Team Fr plus times diff less lim sum rate q fracAfter others distinct gain Row row
    core top Pos val Good good_period rate_pos q_pos plus_pos times_pos val_nonneg plus_val times_val
    less_iff lim_pos sum_pos sum_val gain_pos gain_strict weighted distinct_card mapped_set)

def target := lim 5
def pass (raw : Fr) (m : ℕ) (r : Row) : Bool :=
  let g := gain r.pivot m
  less r.fixed r.cap && less (plus target (times g r.fixed)) (plus raw (times g r.cap))

theorem lim_val (n : ℕ) (h : n ≤ 5) : val (lim n)=PinwheelGap.C n :=
  SixTree2742.lim_val _ (by omega)
theorem lim_mono {i j : ℕ} (h : i ≤ j) (ub : j ≤ 5) : val (lim i) ≤ val (lim j) :=
  SixTree2742.lim_mono h (by omega)

def walk : ℕ → List Team → Bool
  | 0,ts => less (sum rate ts) target ||
      ts.any (fun a => let rr:=row 0 a ts; !less rr.fixed rr.cap)
  | r+1,ts =>
      let raw:=sum rate ts
      let rows:=ts.map (fun z=>row (r+1) z ts)
      let low:=top ts+1
      !less raw (lim ts.length) || ts==core ||
          (!rows.all (pass raw low) ||
           (!(rows.all (pass raw 25)) &&
               (List.range (25-low)).all fun k =>
                  !rows.all (pass raw (low+k)) ||
                  (List.range (low+k-1)).all fun j=>walk r ((low+k,j+1)::ts)))
def root (p : ℕ) := (List.range (p-1)).all fun j=>walk 4 [(p,j+1)]
abbrev I := Fin 5
def ix (n : ℕ) : I := ⟨n%5,Nat.mod_lt _ (by decide)⟩
def inds : ℕ → List I
  | 0 => []
  | n+1 => ix n :: inds n
def teams (p x : I → ℕ) (i : I) : Team := (p i,x i)
def pref (p x : I → ℕ) (n : ℕ) := (inds n).map (teams p x)
theorem inds_len (n : ℕ) : (inds n).length=n := by induction n <;> simp_all [inds]
theorem inds_exact (n : ℕ) (h : n ≤ 5) : (inds n).Nodup ∧ (∀ j : I, j∈inds n ↔ j.val < n) := by
  interval_cases n <;> decide +kernel
theorem set_exact (n : ℕ) (h : n ≤ 5) (j : I) : j∈(inds n).toFinset ↔ j.val < n := by
  rw [List.mem_toFinset]; exact (inds_exact n h).2 j
theorem sum_indices (f : Team→Fr) (T : I→Team) {l : List I} (hl : l.Nodup)
    (ok : ∀j∈l,Pos (f (T j))) :
    val (sum f (l.map T)) = ∑ j∈l.toFinset,val (f (T j)) := by
  rw [sum_val f _ (by simpa using ok),List.sum_toFinset _ hl,List.map_map]
  rfl
theorem others_eq (p x : I→ℕ) (mon : StrictMono p) (i : I) (l : List I) :
    others (teams p x i) (l.map (teams p x)) = (l.filter (fun j=> j != i)).map (teams p x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a=i
    · subst a; simpa [others,teams] using ih
    · have h' : p a≠p i := fun eq=>h (mon.injective eq)
      simpa [others,teams,h,h'] using congrArg (List.cons (teams p x a)) ih
theorem erased (i : I) (l : List I) : (l.filter (· != i)).toFinset=l.toFinset.erase i := by
  ext j; simp [and_comm]
structure Hyp (p x : I→ℕ) : Prop where
  mon : StrictMono p
  two : ∀i,3 ≤ p i
  pos : ∀i,0 < x i ∧ x i < p i
  total : (869:ℝ)/720 ≤ ∑i,(x i:ℝ)/p i
  noncore : ¬ (p 0=3 ∧ x 0=1 ∧ p 1=5 ∧ x 1=3)
  proper : ∀s : Finset I,s.Nonempty → s≠Finset.univ →
    (∑i∈s,(x i:ℝ)/p i) < PinwheelGap.C s.card
  failed : ∀i : I, let s := Finset.univ.erase i
                     let f := fun j=>pinwheel_team_fold_period (p i) (x i) (p j)
                     (∑j∈s,(x j:ℝ)/f j) < PinwheelGap.C (s.image f).card

variable {p x : I→ℕ}
theorem good (F : Hyp p x) (i : I) : Good (teams p x i) := F.pos i
theorem raw_pos (F : Hyp p x) (l : List I) : Pos (sum rate (l.map (teams p x))) :=
  sum_pos _ _ (by simpa using (fun (i : I) (_ : i∈l) => rate_pos (good F i)))
theorem row_facts (F : Hyp p x) {l : List I} (hl : l.Nodup) (i : I) (r : ℕ) :
    let t := teams p x
    let f := fun j => q (t i) (t j)
    let s := l.toFinset.erase i
    let row := row r (t i) (l.map t)
    Pos row.fixed ∧ val row.fixed = ∑j∈s,(x j:ℝ)/f j ∧ row.cap=lim (r+(s.image f).card) := by
  dsimp only
  rw [row,others_eq _ _ F.mon]
  have hgood (j : I) (_ : j∈l.filter (· != i)) : Pos (fracAfter (teams p x i) (teams p x j)) :=
    q_pos (good F i) (good F j)
  refine ⟨sum_pos _ _ (by intro t hit; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit; exact hgood j hj),?_,?_⟩
  · rw [sum_indices _ _ (hl.filter _) hgood,erased]; rfl
  · rw [List.map_map,distinct_card,mapped_set,erased]; rfl

theorem prefix_pass (F : Hyp p x) {l : List I} (hl : l.Nodup) {i : I} (hi : i∈l)
    {m : ℕ} (hm : 0 < m) (lower : ∀ j : I,j∉l → m ≤ p j) :
    pass (sum rate (l.map (teams p x))) m (row (5-l.length) (teams p x i) (l.map (teams p x)))=true := by
  classical
  let t := teams p x
  let pivot := t i
  let S := l.toFinset
  let U := Finset.univ \ S
  let A := S.erase i
  let B := Finset.univ.erase i
  let f := fun j=>q pivot (t j)
  let raw := sum rate (l.map t)
  let r := row (5-l.length) pivot (l.map t)
  let g := gain pivot m
  let d (j : I) := (x j:ℝ)/p j
  let e (j : I) := (x j:ℝ)/f j
  have inS : i∈S := List.mem_toFinset.mpr hi
  have hcard : S.card=l.length := List.toFinset_card_of_nodup hl
  have ucard : U.card=5-l.length := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    change (Finset.univ \ S).card=5-l.length
    simp only [Finset.card_univ,Fintype.card_fin,hcard] at h; omega
  have comb : A∪U=B := by ext j; simp [A,U,B]; by_cases h : j=i <;> by_cases k : j∈S <;> aesop
  have dis : Disjoint A U := by apply Finset.disjoint_left.mpr; intro j ja ju; exact (Finset.mem_sdiff.mp ju).2 (Finset.mem_erase.mp ja).2
  have part : S∪U=Finset.univ := by ext j; simp [U]
  have dis0 : Disjoint S U := by apply Finset.disjoint_left.mpr; intro j js ju; exact (Finset.mem_sdiff.mp ju).2 js
  have hcap : (B.image f).card ≤ (5-l.length)+(A.image f).card := by
    rw [←comb,Finset.image_union,←ucard]
    have h := Finset.card_union_le (A.image f) (U.image f)
    have h' : (U.image f).card ≤ U.card := Finset.card_image_le
    omega
  obtain ⟨frpos,frval,rcap⟩ := row_facts F hl i (5-l.length)
  change Pos r.fixed at frpos
  change val r.fixed=∑j∈A,e j at frval
  change r.cap=lim (5-l.length+(A.image f).card) at rcap
  have images : (A.image f).card ≤ l.length := by
    calc
      _ ≤ A.card:=Finset.card_image_le
      _ ≤ S.card:=Finset.card_le_card (Finset.erase_subset _ _)
      _=l.length:=hcard
  have len : l.length ≤ 5 := by rw [←hcard]; simpa using Finset.card_le_univ S
  have capped : 5-l.length+(A.image f).card ≤ 5 := by omega
  have upper : (∑j∈B,e j) < val r.cap := by
    have ff := F.failed i
    change (∑j∈B,e j) < PinwheelGap.C (B.image f).card at ff
    rw [←lim_val _ (hcap.trans capped)] at ff
    rw [rcap]; exact ff.trans_le (lim_mono hcap capped)
  have upper' : val r.fixed+(∑j∈U,e j) < val r.cap := by
    rw [frval,←Finset.sum_union dis,comb]; exact upper
  have rv : val raw=∑j∈S,d j := sum_indices _ _ hl (fun j _=>rate_pos (good F j))
  have total : val target ≤ val raw+(∑j∈U,d j) := by
    rw [rv,←Finset.sum_union dis0,part]; exact F.total
  have ww : (∑j∈U,d j) ≤ val g*(∑j∈U,e j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact weighted (good F i) (good F j) hm (lower j fun mem=>(Finset.mem_sdiff.mp hj).2 (List.mem_toFinset.mpr mem))
  have kg : 0 < val g := gain_strict (good F i) hm
  have spare : val r.fixed < val r.cap := by
    have hz : 0 ≤ ∑j∈U,e j := Finset.sum_nonneg (fun j _=>by dsimp [e]; positivity)
    linarith only [hz,upper']
  have strict := mul_lt_mul_of_pos_left upper' kg
  change (less r.fixed r.cap && less (plus target (times g r.fixed)) (plus raw (times g r.cap))) = true
  have gp : Pos g := gain_pos (good F i) hm
  have rp : Pos r.cap := rcap ▸ lim_pos _
  have dp : Pos raw := raw_pos F l
  have tp : Pos target := lim_pos 5
  rw [Bool.and_eq_true,less_iff frpos rp,
      less_iff (plus_pos tp (times_pos gp frpos)) (plus_pos dp (times_pos gp rp)),
      plus_val tp (times_pos gp frpos),plus_val dp (times_pos gp rp),times_val,times_val]
  exact ⟨spare,by nlinarith only [strict,total,ww]⟩
theorem first_small (F : Hyp p x) : p 0 < 25 := by
  by_contra! big
  let a := teams p x 0
  have ga := good F 0
  have h := prefix_pass F (l:=[(0:I)]) (i:=0) (by simp) (by simp) (m:=25) (by decide)
     (fun j _=>big.trans (F.mon.monotone (Fin.zero_le j)))
  change pass (plus (rate a) ⟨0,1⟩) 25 (row 4 a [a])=true at h
  have re : row 4 a [a] = ⟨a,⟨0,1⟩,lim 4⟩ := by simp [row,others,sum,distinct]
  rw [re] at h
  let g:=gain a 25
  have gp : Pos g := gain_pos ga (by decide)
  have rp : Pos (rate a) := rate_pos ga
  have zz : Pos ⟨0,1⟩ := by decide
  unfold pass at h
  have up := (Bool.and_eq_true_iff.mp h).2
  change less (plus target (times g ⟨0,1⟩)) (plus (plus (rate a) ⟨0,1⟩) (times g (lim 4)))=true at up
  have tp : Pos target := lim_pos 5
  rw [less_iff (plus_pos tp (times_pos gp zz))
    (plus_pos (plus_pos rp zz) (times_pos gp (lim_pos 4))),
    plus_val tp (times_pos gp zz),plus_val (plus_pos rp zz) (times_pos gp (lim_pos 4)),
    plus_val rp zz,times_val,times_val] at up
  have gp0 := good_period ga
  have den : (0:ℝ) < a.1 := by exact_mod_cast gp0
  have aa : 1 ≤ a.1 := good_period (t:=a) ga
  have xx : a.2 ≤ a.1 := ga.2.le
  have le : val g ≤ 1-val (rate a)+1/25 := by
    dsimp [g,gain,val,rate]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub xx,Nat.cast_sub aa]
    push_cast; field_simp; linarith
  have nneg := val_nonneg (rate a)
  rw [show val target=(869:ℝ)/720 by norm_num [val,target,lim],
    show val (lim 4)=(139:ℝ)/120 by norm_num [val,lim],
    show val ⟨0,1⟩=0 by norm_num [val]] at up
  linarith only [up,le,nneg]

theorem not_core (F : Hyp p x) {n : ℕ} (hn : n ≤ 5) : pref p x n ≠ core := by
  intro eq
  have len := congrArg List.length eq
  simp [pref,core,inds_len] at len
  subst n
  change [teams p x 1,teams p x 0]=[(5,3),(3,1)] at eq
  simp only [List.cons.injEq,teams,Prod.mk.injEq,and_true] at eq
  exact F.noncore ⟨eq.2.1,eq.2.2,eq.1.1,eq.1.2⟩

end FiveTree2742
end

section
set_option autoImplicit false
set_option Elab.async false
namespace FiveTree2742
variable {p x : I→ℕ}
theorem ix_value {n : ℕ} (h : n < 5) : (ix n).val=n := Nat.mod_eq_of_lt h
theorem top_lt (p x : I→ℕ) (mon : StrictMono p) {n : ℕ} (hn : 0 < n) (hn' : n < 5) :
    top (pref p x n) < p (ix n) := by
  cases n with
  | zero => omega
  | succ n =>
    change p (ix n) < p (ix (n+1))
    apply mon
    change (ix n).val < (ix (n+1)).val
    rw [ix_value (by omega : n < 5),ix_value hn']; omega
theorem impossible_walk (F : Hyp p x) (r n : ℕ) (size : n+r=5) (positive : 0 < n) :
    walk r (pref p x n)=true → False := by
  classical
  induction r generalizing n with
  | zero =>
    have en : n=5 := by omega
    subst n
    let l:=inds 5
    let T:=teams p x
    let ts:=l.map T
    have nd : l.Nodup := (inds_exact 5 (by decide)).1
    have full : l.toFinset=Finset.univ := by decide
    have dl : less (sum rate ts) target=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have v := (less_iff (raw_pos F l) (b:=target) (lim_pos 5)).mp h
      rw [sum_indices _ _ nd (fun j _=>rate_pos (good F j)),full] at v
      exact (not_lt_of_ge F.total) v
    have foldok : (ts.any (fun a=>let rr:=row 0 a ts; !less rr.fixed rr.cap))=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨a,hm,vi⟩:=List.any_eq_true.mp h
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hm
      have hh:=prefix_pass F nd hi (m:=1) (by decide) (fun j _ => (by have := F.two j; omega))
      change pass _ 1 (row 0 (T i) ts)=true at hh
      have ss:= (Bool.and_eq_true_iff.mp hh).1
      change (!less (row 0 (T i) ts).fixed (row 0 (T i) ts).cap)=true at vi
      simp [ss] at vi
    intro yes
    change (less (sum rate ts) target || ts.any (fun a => let rr:=row 0 a ts; !less rr.fixed rr.cap))=true at yes
    simp only [dl,foldok,Bool.false_or,Bool.false_eq_true] at yes
  | succ r ih =>
    have nn : n < 5 := by omega
    let l:=inds n
    let T:=teams p x
    let ts:=l.map T
    let v:=sum rate ts
    let rows:=ts.map (fun z=>row (r+1) z ts)
    let b : ℕ := 25
    let low:=top ts+1
    let i:=ix n
    have nd : l.Nodup := (inds_exact n nn.le).1
    have llen : l.length=n := inds_len n
    have card : l.toFinset.card=n := (List.toFinset_card_of_nodup nd).trans llen
    have ne : l.toFinset≠Finset.univ := by intro eq; rw [eq] at card; simp at card; omega
    have rawlt : less v (lim ts.length)=true := by
      apply (less_iff (raw_pos F l) (lim_pos _)).mpr
      have nh : l.toFinset.Nonempty := Finset.card_pos.mp (card ▸ positive)
      have h:=F.proper l.toFinset nh ne
      rw [sum_indices _ _ nd (fun j _=>rate_pos (good F j))]
      have tl : ts.length=n := by simp [ts,llen]
      rw [tl,lim_val _ nn.le,←card]; exact h
    have ncore : (ts==core)=false := by change (pref p x n == core)=false; simpa using not_core F nn.le
    have ll : low ≤ p i := top_lt p x F.mon positive nn
    have allAt (m : ℕ) (hm : 0 < m) (sm : m ≤ p i) : rows.all (pass v m)=true := by
      apply List.all_eq_true.mpr
      intro rr hit
      obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hit
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ht
      have eq : 5-l.length=r+1 := by omega
      rw [←eq]
      apply prefix_pass F nd hj hm
      intro k hk
      have kk := (inds_exact n nn.le).2 k
      have le : i ≤ k := by change (ix n).val ≤ k.val; rw [ix_value nn]; by_contra! h; exact hk (kk.mpr h)
      exact sm.trans (F.mon.monotone le)
    intro yes
    rw [walk] at yes
    change ((!less v (lim ts.length) || ts==core) ||
      (!rows.all (pass v low) || (!(rows.all (pass v b)) && (List.range (b-low)).all fun k =>
        !rows.all (pass v (low+k)) || (List.range (low+k-1)).all fun j=>walk r ((low+k,j+1)::ts))))=true at yes
    have lowOk:=allAt low (Nat.zero_lt_succ _) ll
    simp only [rawlt,ncore,lowOk,Bool.not_true,Bool.false_or,Bool.and_eq_true] at yes
    have pb : p i < b := by
      by_contra! large
      have each:=allAt b (by decide : 0 < b) large
      simp [each] at yes
    have klt : p i-low < b-low := by omega
    have yy:=List.all_eq_true.mp yes.2 _ (List.mem_range.mpr klt)
    have plus : low+(p i-low)=p i := by omega
    rw [plus] at yy
    have atI:=allAt (p i) (by have h:=F.two i;omega) le_rfl
    simp only [atI,Bool.not_true,Bool.false_or] at yy
    have bounds:=F.pos i
    have jlt : x i-1 < p i-1 := by omega
    have child:=List.all_eq_true.mp yy _ (List.mem_range.mpr jlt)
    rw [show x i-1+1=x i by omega] at child
    exact ih (n+1) (by omega) (by omega) child

theorem conclusion (F : Hyp p x) (cert : ∀z,3 ≤ z → z < 25 → root z=true) : False := by
  have no:=impossible_walk F 4 1 (by decide) (by decide)
  have rr:=cert _ (F.two 0) (first_small F)
  have hx:=F.pos 0
  have jlt : x 0-1 < p 0-1 := by omega
  have check:=List.all_eq_true.mp rr _ (List.mem_range.mpr jlt)
  rw [show x 0-1+1=x 0 by omega] at check
  exact no check
end FiveTree2742
end

section
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
namespace FiveTree2742
theorem row3 : root 3=true := by decide +kernel
theorem row4 : root 4=true := by decide +kernel
theorem row5 : root 5=true := by decide +kernel
theorem row6 : root 6=true := by decide +kernel
theorem row7 : root 7=true := by decide +kernel
theorem row8 : root 8=true := by decide +kernel
theorem row9 : root 9=true := by decide +kernel
theorem row10 : root 10=true := by decide +kernel
theorem row11 : root 11=true := by decide +kernel
theorem row12 : root 12=true := by decide +kernel
theorem row13 : root 13=true := by decide +kernel
theorem row14 : root 14=true := by decide +kernel
theorem row15 : root 15=true := by decide +kernel
theorem row16 : root 16=true := by decide +kernel
theorem row17 : root 17=true := by decide +kernel
theorem row18 : root 18=true := by decide +kernel
theorem row19 : root 19=true := by decide +kernel
theorem row20 : root 20=true := by decide +kernel
theorem row21 : root 21=true := by decide +kernel
theorem row22 : root 22=true := by decide +kernel
theorem row23 : root 23=true := by decide +kernel
theorem row24 : root 24=true := by decide +kernel
theorem all_five (z : ℕ) (h : 3 ≤ z) (u : z < 25) : root z=true := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  match i with
  | 0 => exact row3
  | 1 => exact row4
  | 2 => exact row5
  | 3 => exact row6
  | 4 => exact row7
  | 5 => exact row8
  | 6 => exact row9
  | 7 => exact row10
  | 8 => exact row11
  | 9 => exact row12
  | 10 => exact row13
  | 11 => exact row14
  | 12 => exact row15
  | 13 => exact row16
  | 14 => exact row17
  | 15 => exact row18
  | 16 => exact row19
  | 17 => exact row20
  | 18 => exact row21
  | 19 => exact row22
  | 20 => exact row23
  | 21 => exact row24
  | i+22 => omega
end FiveTree2742
end

theorem pinwheel_five_type_no_two_prefix_checks_exclude_failure {p x : Fin 5→ℕ} (h : FiveTree2742.Hyp p x) : False := by exact FiveTree2742.conclusion h FiveTree2742.all_five
